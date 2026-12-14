import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridVertex

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

-- Deterministic 3rd point on a triple line join a b.
noncomputable def thirdOnTriple {P : Finset RP2} {a b : ↥P} (hab : a ≠ b)
    (hcard : (linePoints P (join a.1 b.1)).card = 3) : ↥P :=
  Classical.choose (exists_third_on_triple hab hcard)

lemma thirdOnTriple_spec {P : Finset RP2} {a b : ↥P} (hab : a ≠ b)
    (hcard : (linePoints P (join a.1 b.1)).card = 3) :
    let d := thirdOnTriple hab hcard
    d ≠ a ∧ d ≠ b ∧ incident d.1 (join a.1 b.1) ∧
      ∀ x : ↥P, incident x.1 (join a.1 b.1) → x = a ∨ x = b ∨ x = d :=
  Classical.choose_spec (exists_third_on_triple hab hcard)

-- Flipping wall a of a good chamber σ with walls {a, b, c} gives walls {a, d_ab, d_ac}.
lemma walls_of_flipSign {P : Finset RP2} {σ : ↥P → Bool} (hgood : IsGoodChamber P σ)
    {a b c : ↥P} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : IsWall P σ a) (hb : IsWall P σ b) (hc : IsWall P σ c) :
    ∃ dab dac : ↥P,
      dab ≠ a ∧ dab ≠ b ∧ incident dab.1 (join a.1 b.1) ∧
      (∀ x : ↥P, incident x.1 (join a.1 b.1) → x = a ∨ x = b ∨ x = dab) ∧
      dac ≠ a ∧ dac ≠ c ∧ incident dac.1 (join a.1 c.1) ∧
      (∀ x : ↥P, incident x.1 (join a.1 c.1) → x = a ∨ x = c ∨ x = dac) ∧
      dab ≠ dac ∧
      IsWall P (flipSign σ a) a ∧ IsWall P (flipSign σ a) dab ∧ IsWall P (flipSign σ a) dac := by
  obtain ⟨dab, hdab_a, hdab_b, hdab_inc, hdab_tr, hwa1, hwdab, _, _, _, _, _, _, _, _⟩ :=
    chamber_around_triple_vertex hgood hab ha hb
  obtain ⟨dac, hdac_a, hdac_c, hdac_inc, hdac_tr, _, hwdac, _, _, _, _, _, _, _, _⟩ :=
    chamber_around_triple_vertex hgood hca.symm ha hc
  have hdab_ne_dac : dab ≠ dac := by
    intro heq
    subst heq
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have hac' : a.1 ≠ c.1 := fun h => hca (Subtype.ext h.symm)
    have hda' : dab.1 ≠ a.1 := fun h => hdab_a (Subtype.ext h)
    have hj1 : join a.1 b.1 = join a.1 dab.1 :=
      join_unique hda'.symm (incident_join_left hab') hdab_inc
    have hj2 : join a.1 c.1 = join a.1 dab.1 :=
      join_unique hda'.symm (incident_join_left hac') hdac_inc
    have hc_on : incident c.1 (join a.1 b.1) := by
      rw [hj1, ← hj2]; exact incident_join_right hac'
    have hdet := triangle_walls_linIndep hgood.1.1 hab hbc hca ha hb hc
    have hdot0 : dot3 (repVec c.1) (cross3 (repVec a.1) (repVec b.1)) = 0 := by
      have hab_mk : mkRP2 (repVec a.1) (repVec_ne_zero a.1) ≠ mkRP2 (repVec b.1) (repVec_ne_zero b.1) := by
        rw [mkRP2_repVec, mkRP2_repVec]; exact hab'
      have hcross_ne : cross3 (repVec a.1) (repVec b.1) ≠ (0, 0, 0) :=
        cross3_ne_zero_of_ne (repVec_ne_zero a.1) (repVec_ne_zero b.1) hab_mk
      have hjoin : join a.1 b.1 = mkRP2 (cross3 (repVec a.1) (repVec b.1)) hcross_ne := by
        conv_lhs => rw [← mkRP2_repVec a.1, ← mkRP2_repVec b.1]
        exact join_mkRP2 (repVec_ne_zero a.1) (repVec_ne_zero b.1) hcross_ne
      rw [hjoin] at hc_on
      have hrep := mkRP2_repVec (mkRP2 (cross3 (repVec a.1) (repVec b.1)) hcross_ne)
      rw [mkRP2_eq_iff (repVec_ne_zero _) hcross_ne] at hrep
      obtain ⟨t, _, hteq⟩ := hrep
      have h0 := (incident_iff_dot3_repVec c.1 _).mp hc_on
      rw [hteq, dot3_smul_right, h0, mul_zero]
    have hdet0 : det3 (repVec a.1) (repVec b.1) (repVec c.1) = 0 := by
      have hcomm : det3 (repVec a.1) (repVec b.1) (repVec c.1) =
          dot3 (repVec c.1) (cross3 (repVec a.1) (repVec b.1)) := by
        unfold det3; simp only [dot3]; ring
      rw [hcomm, hdot0]
    exact hdet hdet0
  exact ⟨dab, dac, hdab_a, hdab_b, hdab_inc, hdab_tr, hdac_a, hdac_c, hdac_inc, hdac_tr,
    hdab_ne_dac, hwa1, hwdab, hwdac⟩

-- Helper: 2D Cramer's rule in h⊥.
private lemma cramer_perp {h u v w : Vec3} (hh : h ≠ (0, 0, 0))
    (hu : dot3 h u = 0) (hv : dot3 h v = 0) (hw : dot3 h w = 0)
    (hD : 0 < det3 h u v) :
    let D := det3 h u v
    w = add3 (smul3 (det3 h w v / D) u) (smul3 (det3 h u w / D) v) := by
  intro D
  have hDne : D ≠ 0 := ne_of_gt hD
  have hcram :
      D * w.1 = det3 h w v * u.1 + det3 h u w * v.1 + det3 u v w * h.1 ∧
      D * w.2.1 = det3 h w v * u.2.1 + det3 h u w * v.2.1 + det3 u v w * h.2.1 ∧
      D * w.2.2 = det3 h w v * u.2.2 + det3 h u w * v.2.2 + det3 u v w * h.2.2 := by
    rcases h with ⟨h1, h2, h3⟩; rcases u with ⟨u1, u2, u3⟩
    rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
    simp only [D, det3, dot3, cross3]
    exact ⟨by ring, by ring, by ring⟩
  have huvw : det3 u v w = 0 := by
    have hcross_ne : cross3 u v ≠ (0, 0, 0) := by
      intro h0; apply hDne
      have : det3 h u v = dot3 h (cross3 u v) := by unfold det3; simp only [dot3, cross3]; ring
      dsimp only [D]; rw [this, h0]; simp [dot3]
    have hprop : cross3 (cross3 u v) h = (0, 0, 0) := by
      have hid : cross3 (cross3 u v) h =
          add3 (smul3 (dot3 u h) v) (smul3 (-dot3 v h) u) := by
        simp only [cross3, dot3, add3, smul3]; ext <;> ring
      have hu' : dot3 u h = 0 := by simp only [dot3] at hu ⊢; linarith only [hu]
      have hv' : dot3 v h = 0 := by simp only [dot3] at hv ⊢; linarith only [hv]
      rw [hid, hu', hv']; simp [smul3, add3]
    obtain ⟨c, hc, hheq⟩ := (cross3_eq_zero_iff hcross_ne hh).mp hprop
    have hdot : dot3 (cross3 u v) w * c = dot3 h w := by
      rw [hheq]; simp only [dot3, smul3]; ring
    rw [hw] at hdot
    have h0 := (mul_eq_zero.mp hdot).resolve_right hc
    simpa only [det3] using h0
  obtain ⟨h1, h2, h3⟩ := hcram
  rw [huvw, zero_mul, add_zero] at h1 h2 h3
  have hcancel : ∀ a b : ℝ, D * (a / D * b) = a * b := fun a b => by
    rw [← mul_assoc, mul_div_cancel₀ _ hDne]
  ext
  · apply mul_left_cancel₀ hDne; simp only [add3, smul3]; rw [mul_add, hcancel, hcancel]; exact h1
  · apply mul_left_cancel₀ hDne; simp only [add3, smul3]; rw [mul_add, hcancel, hcancel]; exact h2
  · apply mul_left_cancel₀ hDne; simp only [add3, smul3]; rw [mul_add, hcancel, hcancel]; exact h3

-- Non-wrapping lemma along a wall h: a monotone walk of t steps through triple vertices
-- along wall h cannot repeat a vertex if 2 * t + 3 ≤ P.card.
theorem no_wrap_along_wall {P : Finset RP2} {t : ℕ} (ht : 2 * t + 3 ≤ P.card)
    (h : ↥P) (σ : Fin (t + 1) → (↥P → Bool))
    (a b : Fin (t + 1) → ↥P) (u : Fin (t + 1) → Vec3)
    (_hu_ne : ∀ i, u i ≠ (0, 0, 0))
    (hu_h : ∀ i, dot3 (repVec h.1) (u i) = 0)
    (_hu_a : ∀ i, dot3 (repVec (a i).1) (u i) = 0)
    (hu_nonneg : ∀ i (g : ↥P), 0 ≤ signVal (σ i g) * dot3 (repVec g.1) (u i))
    (hu_prev_nonneg : ∀ (i : ℕ) (hi : i + 1 < t + 1) (g : ↥P),
      0 ≤ signVal (σ ⟨i + 1, hi⟩ g) * dot3 (repVec g.1) (u ⟨i, by omega⟩))
    (hstep_flip : ∀ (i : ℕ) (hi : i + 1 < t + 1) (g : ↥P),
      g ≠ a ⟨i, by omega⟩ → g ≠ b ⟨i + 1, hi⟩ → σ ⟨i + 1, hi⟩ g = σ ⟨i, by omega⟩ g)
    (htriple_u : ∀ (i : Fin (t + 1)) (hi : i.1 + 1 < t + 1) (g : ↥P), dot3 (repVec g.1) (u i) = 0 →
      g = h ∨ g = a i ∨ g = b ⟨i.1 + 1, hi⟩)
    (hstep_det_pos : ∀ (i : ℕ) (hi : i + 1 < t + 1),
      0 < det3 (repVec h.1) (u ⟨i, by omega⟩) (u ⟨i + 1, hi⟩)) :
    ∀ (s r : Fin (t + 1)), s < r → cross3 (u s) (u r) ≠ (0, 0, 0) := by
  intro s r hsr hcross0
  -- Find minimal r' > s with det3 (repVec h) (u s) (u r') ≤ 0
  have hex_r' : ∃ k : ℕ, ∃ hk : k < t + 1, s.1 < k ∧ det3 (repVec h.1) (u s) (u ⟨k, hk⟩) ≤ 0 := by
    refine ⟨r.1, r.2, hsr, ?_⟩
    have h0 : det3 (repVec h.1) (u s) (u r) = 0 := by
      have : det3 (repVec h.1) (u s) (u r) = dot3 (repVec h.1) (cross3 (u s) (u r)) := by
        unfold det3; simp only [dot3, cross3]; ring
      rw [this, hcross0]; simp [dot3]
    exact le_of_eq h0
  let k0 := Nat.find hex_r'
  obtain ⟨hk0_lt, hk0_gt, hk0_le⟩ := Nat.find_spec hex_r'
  have hk0_ge : s.1 + 2 ≤ k0 := by
    by_contra hlt
    have heq : k0 = s.1 + 1 := by omega
    have hpos := hstep_det_pos s.1 (by omega)
    have hle' : det3 (repVec h.1) (u ⟨s.1, by omega⟩) (u ⟨s.1 + 1, by omega⟩) ≤ 0 := by
      have hfeq : (⟨s.1 + 1, by omega⟩ : Fin (t + 1)) = ⟨k0, hk0_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hfeq]; exact hk0_le
    linarith only [hpos, hle']
  have hprev_pos : 0 < det3 (repVec h.1) (u s) (u ⟨k0 - 1, by omega⟩) := by
    by_contra hle; push Not at hle
    have hmin := Nat.find_min hex_r' (m := k0 - 1) (by omega)
    exact hmin ⟨by omega, by omega, hle⟩
  have hfin_k0 : (⟨(k0 - 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨k0, hk0_lt⟩ := Fin.ext (by dsimp; omega)
  have hstep_pos : 0 < det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩) := by
    rw [← hfin_k0]; exact hstep_det_pos (k0 - 1) (by omega)
  -- Express -u s as nonnegative combination of u (k0 - 1) and u k0
  let neg_us := smul3 (-1) (u s)
  have hneg_h : dot3 (repVec h.1) neg_us = 0 := by
    simp only [neg_us, dot3_smul_right, hu_h s, mul_zero]
  have hcram := cramer_perp (repVec_ne_zero h.1) (hu_h ⟨k0 - 1, by omega⟩) (hu_h ⟨k0, hk0_lt⟩)
    hneg_h hstep_pos
  have hα_nonneg : 0 ≤ det3 (repVec h.1) neg_us (u ⟨k0, hk0_lt⟩) /
      det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩) := by
    apply div_nonneg _ (le_of_lt hstep_pos)
    have heq : det3 (repVec h.1) neg_us (u ⟨k0, hk0_lt⟩) =
        -det3 (repVec h.1) (u s) (u ⟨k0, hk0_lt⟩) := by
      simp only [neg_us, det3, dot3, cross3, smul3]; ring
    linarith only [heq, hk0_le]
  have hβ_pos : 0 < det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) neg_us /
      det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩) := by
    apply div_pos _ hstep_pos
    have heq : det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) neg_us =
        det3 (repVec h.1) (u s) (u ⟨k0 - 1, by omega⟩) := by
      simp only [neg_us, det3, dot3, cross3, smul3]; ring
    linarith only [heq, hprev_pos]
  -- Every g ∈ P must belong to {h} ∪ {a i | i < t} ∪ {b (i+1) | i < t}
  -- Actually bound via Finset of size ≤ 1 + 2 * t:
  let S_small : Finset ↥P :=
    {h} ∪ ((Finset.range t).attach.image (fun i => a ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩))
        ∪ ((Finset.range t).attach.image (fun i => b ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩))
  have hcover : ∀ g : ↥P, g ∈ S_small := by
    intro g
    by_cases h0 : dot3 (repVec g.1) (u s) = 0
    · rcases htriple_u s (by omega) g h0 with rfl | rfl | rfl
      · simp [S_small]
      · simp only [S_small, Finset.mem_union, Finset.mem_image]
        left; right; refine ⟨⟨s.1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [S_small, Finset.mem_union, Finset.mem_image]
        right; refine ⟨⟨s.1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩
    · -- Since dot3 g (u s) ≠ 0, sign of g must differ between σ (s+1) and σ k0!
      have hpos1 : 0 ≤ signVal (σ ⟨s.1 + 1, by omega⟩ g) * dot3 (repVec g.1) (u s) :=
        hu_prev_nonneg s.1 (by omega) g
      have hneg2 : 0 ≤ signVal (σ ⟨k0, hk0_lt⟩ g) * dot3 (repVec g.1) neg_us := by
        rw [hcram, dot3_add_right, dot3_smul_right, dot3_smul_right]
        have h1' : 0 ≤ signVal (σ ⟨k0, hk0_lt⟩ g) * dot3 (repVec g.1) (u ⟨k0 - 1, by omega⟩) := by
          rw [← hfin_k0]; exact hu_prev_nonneg (k0 - 1) (by omega) g
        have h2 := hu_nonneg ⟨k0, hk0_lt⟩ g
        have hexp : signVal (σ ⟨k0, hk0_lt⟩ g) *
            (det3 (repVec h.1) neg_us (u ⟨k0, hk0_lt⟩) /
              det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩) *
              dot3 (repVec g.1) (u ⟨k0 - 1, by omega⟩) +
            det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) neg_us /
              det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩) *
              dot3 (repVec g.1) (u ⟨k0, hk0_lt⟩)) =
            (det3 (repVec h.1) neg_us (u ⟨k0, hk0_lt⟩) /
              det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩)) *
              (signVal (σ ⟨k0, hk0_lt⟩ g) * dot3 (repVec g.1) (u ⟨k0 - 1, by omega⟩)) +
            (det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) neg_us /
              det3 (repVec h.1) (u ⟨k0 - 1, by omega⟩) (u ⟨k0, hk0_lt⟩)) *
              (signVal (σ ⟨k0, hk0_lt⟩ g) * dot3 (repVec g.1) (u ⟨k0, hk0_lt⟩)) := by ring
        rw [hexp]
        exact add_nonneg (mul_nonneg hα_nonneg h1') (mul_nonneg (le_of_lt hβ_pos) h2)
      have hne_sign : σ ⟨s.1 + 1, by omega⟩ g ≠ σ ⟨k0, hk0_lt⟩ g := by
        intro heq
        rw [heq] at hpos1
        have hneg2' : signVal (σ ⟨k0, hk0_lt⟩ g) * dot3 (repVec g.1) (u s) ≤ 0 := by
          have : dot3 (repVec g.1) neg_us = -dot3 (repVec g.1) (u s) := by
            simp only [neg_us, dot3_smul_right]; ring
          rw [this] at hneg2; linarith only [hneg2]
        have hmul0 : signVal (σ ⟨k0, hk0_lt⟩ g) * dot3 (repVec g.1) (u s) = 0 :=
          le_antisymm hneg2' hpos1
        exact (mul_ne_zero (signVal_ne_zero _) h0) hmul0
      -- By induction on j ∈ [s+1, k0], some step flipped g!
      by_contra hnot
      have hconst : ∀ j : ℕ, ∀ hj : j < t + 1, s.1 + 1 ≤ j → j ≤ k0 →
          σ ⟨j, hj⟩ g = σ ⟨s.1 + 1, by omega⟩ g := by
        intro j hj hj1 hj2
        induction j with
        | zero => omega
        | succ m ihm =>
          by_cases hm : m = s.1
          · subst hm; rfl
          · have hprev := ihm (by omega) (by omega) (by omega)
            have hna : g ≠ a ⟨m, by omega⟩ := by
              intro hga; apply hnot
              simp only [S_small, Finset.mem_union, Finset.mem_image]
              left; right; refine ⟨⟨m, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, hga.symm⟩
            have hnb : g ≠ b ⟨m + 1, hj⟩ := by
              intro hgb; apply hnot
              simp only [S_small, Finset.mem_union, Finset.mem_image]
              right; refine ⟨⟨m, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, hgb.symm⟩
            rw [hstep_flip m hj g hna hnb, hprev]
      exact hne_sign (hconst k0 hk0_lt (by omega) le_rfl).symm
  have hcard_univ : (Finset.univ : Finset ↥P).card ≤ S_small.card :=
    Finset.card_le_card (fun g _ => hcover g)
  have hcard_S : S_small.card ≤ 1 + t + t := by
    have h1 := Finset.card_union_le
      ({h} ∪ ((Finset.range t).attach.image (fun i => a ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩)))
      ((Finset.range t).attach.image (fun i => b ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩))
    have h2 := Finset.card_union_le ({h} : Finset ↥P)
      ((Finset.range t).attach.image (fun i => a ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩))
    have h3 : ((Finset.range t).attach.image (fun i => a ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩)).card ≤ t := by
      calc _ ≤ (Finset.range t).attach.card := Finset.card_image_le
        _ = t := by simp
    have h4 : ((Finset.range t).attach.image (fun i => b ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩)).card ≤ t := by
      calc _ ≤ (Finset.range t).attach.card := Finset.card_image_le
        _ = t := by simp
    have h5 : ({h} : Finset ↥P).card = 1 := Finset.card_singleton h
    dsimp only [S_small]; omega
  have hPcard : (Finset.univ : Finset ↥P).card = P.card := Fintype.card_coe P
  omega

end Conjectures.Goldbach.GreenTao2013
