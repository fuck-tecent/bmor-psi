import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridVec

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

-- 6-sector theorem around a triple vertex join a b of a good chamber σ.
theorem chamber_around_triple_vertex {P : Finset RP2} {σ : ↥P → Bool}
    (hgood : IsGoodChamber P σ) {a b : ↥P} (hab : a ≠ b)
    (ha : IsWall P σ a) (hb : IsWall P σ b) :
    ∃ d : ↥P, d ≠ a ∧ d ≠ b ∧ incident d.1 (join a.1 b.1) ∧
      (∀ x : ↥P, incident x.1 (join a.1 b.1) → x = a ∨ x = b ∨ x = d) ∧
      IsWall P (flipSign σ a) a ∧
      IsWall P (flipSign σ a) d ∧
      IsWall P (flipSign (flipSign σ a) d) d ∧
      IsWall P (flipSign (flipSign σ a) d) b ∧
      IsWall P (flipSign (flipSign (flipSign σ a) d) b) b ∧
      IsWall P (flipSign (flipSign (flipSign σ a) d) b) a ∧
      IsWall P (flipSign σ b) b ∧
      IsWall P (flipSign σ b) d ∧
      IsWall P (flipSign (flipSign σ b) d) d ∧
      IsWall P (flipSign (flipSign σ b) d) a := by
  have hcard3 : (linePoints P (join a.1 b.1)).card = 3 := hgood.2 a b hab ha hb
  obtain ⟨d, hda, hdb, hd_inc, htriple⟩ := exists_third_on_triple hab hcard3
  obtain ⟨c, hca, hcb, hc⟩ := triangle_has_three_walls hgood.1 hab ha hb
  obtain ⟨v, hv_ne, hv_eq, hva, hvb, _, hnonneg⟩ :=
    triangle_vertex_nonneg hgood.1 hab hcb.symm hca ha hb hc
  have hvd : dot3 (repVec d.1) v = 0 := by
    have hinc' : incident d.1 (mkRP2 v hv_ne) := by rw [hv_eq]; exact hd_inc
    have hdot := (incident_iff_dot3_repVec d.1 (mkRP2 v hv_ne)).mp hinc'
    have hrep := mkRP2_repVec (mkRP2 v hv_ne)
    rw [mkRP2_eq_iff (repVec_ne_zero _) hv_ne] at hrep
    obtain ⟨t, ht, hteq⟩ := hrep
    rw [hteq, dot3_smul_right, hdot, mul_zero]
  let ua := smul3 (signVal (σ a)) (repVec a.1)
  let ub := smul3 (signVal (σ b)) (repVec b.1)
  let ud := smul3 (signVal (σ d)) (repVec d.1)
  have hua_v : dot3 ua v = 0 := by simp only [ua, dot3_smul_left, hva, mul_zero]
  have hub_v : dot3 ub v = 0 := by simp only [ub, dot3_smul_left, hvb, mul_zero]
  have hud_v : dot3 ud v = 0 := by simp only [ud, dot3_smul_left, hvd, mul_zero]
  have hab_cross : cross3 ua ub ≠ (0, 0, 0) := by
    simp only [ua, ub, cross3_smul_left, cross3_smul_right]
    intro h0
    have hcross0 : cross3 (repVec a.1) (repVec b.1) = (0, 0, 0) := by
      rw [smul3_smul3] at h0
      have hne : signVal (σ b) * signVal (σ a) ≠ 0 :=
        mul_ne_zero (signVal_ne_zero _) (signVal_ne_zero _)
      have h1 := congrArg (smul3 (signVal (σ b) * signVal (σ a))⁻¹) h0
      rw [smul3_smul3, inv_mul_cancel₀ hne, smul3_one] at h1
      simpa [smul3] using h1
    have heq := (mkRP2_eq_iff (repVec_ne_zero a.1) (repVec_ne_zero b.1)).mpr
      ((cross3_eq_zero_iff (repVec_ne_zero a.1) (repVec_ne_zero b.1)).mp hcross0)
    rw [mkRP2_repVec, mkRP2_repVec] at heq
    exact hab (Subtype.ext heq)
  obtain ⟨α, β, hud_eq⟩ := vec_in_span_two hv_ne hua_v hub_v hud_v hab_cross
  -- Show α > 0 and β > 0 using witnesses for σ, flipSign σ a, flipSign σ b
  have hα_pos : 0 < α := by
    obtain ⟨x0, hx0⟩ := hgood.1.1
    obtain ⟨xb, hxb⟩ := hb
    have hxa0 : 0 < dot3 ua x0 := by simpa [ua, dot3_smul_left] using hx0 a
    have hxb0 : 0 < dot3 ub x0 := by simpa [ub, dot3_smul_left] using hx0 b
    have hxd0 : 0 < dot3 ud x0 := by simpa [ud, dot3_smul_left] using hx0 d
    have hxab : 0 < dot3 ua xb := by
      have := hxb a; simp only [Function.update_of_ne hab] at this
      simpa [ua, dot3_smul_left] using this
    have hxbb : dot3 ub xb < 0 := by
      have := hxb b; simp only [Function.update_self, signVal_not] at this
      have : -(signVal (σ b) * dot3 (repVec b.1) xb) > 0 := by linarith only [this]
      simp only [ub, dot3_smul_left]; linarith only [this]
    have hxdb : 0 < dot3 ud xb := by
      have := hxb d; simp only [Function.update_of_ne hdb] at this
      simpa [ud, dot3_smul_left] using this
    let y := add3 (smul3 (-dot3 ub xb) x0) (smul3 (dot3 ub x0) xb)
    have hya : 0 < dot3 ua y := by
      simp only [y, dot3_add_right, dot3_smul_right]; nlinarith only [hxa0, hxb0, hxab, hxbb]
    have hyb : dot3 ub y = 0 := by
      simp only [y, dot3_add_right, dot3_smul_right]; ring
    have hyd : 0 < dot3 ud y := by
      simp only [y, dot3_add_right, dot3_smul_right]; nlinarith only [hxd0, hxb0, hxdb, hxbb]
    have hyd_exp : dot3 ud y = α * dot3 ua y + β * dot3 ub y := by
      rw [hud_eq]; simp only [dot3, add3, smul3]; ring
    rw [hyb, mul_zero, add_zero] at hyd_exp
    nlinarith only [hya, hyd, hyd_exp]
  have hβ_pos : 0 < β := by
    obtain ⟨x0, hx0⟩ := hgood.1.1
    obtain ⟨xa, hxa⟩ := ha
    have hxa0 : 0 < dot3 ua x0 := by simpa [ua, dot3_smul_left] using hx0 a
    have hxb0 : 0 < dot3 ub x0 := by simpa [ub, dot3_smul_left] using hx0 b
    have hxd0 : 0 < dot3 ud x0 := by simpa [ud, dot3_smul_left] using hx0 d
    have hxaa : dot3 ua xa < 0 := by
      have := hxa a; simp only [Function.update_self, signVal_not] at this
      have : -(signVal (σ a) * dot3 (repVec a.1) xa) > 0 := by linarith only [this]
      simp only [ua, dot3_smul_left]; linarith only [this]
    have hxba : 0 < dot3 ub xa := by
      have := hxa b; simp only [Function.update_of_ne hab.symm] at this
      simpa [ub, dot3_smul_left] using this
    have hxda : 0 < dot3 ud xa := by
      have := hxa d; simp only [Function.update_of_ne hda] at this
      simpa [ud, dot3_smul_left] using this
    let y := add3 (smul3 (-dot3 ua xa) x0) (smul3 (dot3 ua x0) xa)
    have hya : dot3 ua y = 0 := by
      simp only [y, dot3_add_right, dot3_smul_right]; ring
    have hyb : 0 < dot3 ub y := by
      simp only [y, dot3_add_right, dot3_smul_right]; nlinarith only [hxb0, hxa0, hxba, hxaa]
    have hyd : 0 < dot3 ud y := by
      simp only [y, dot3_add_right, dot3_smul_right]; nlinarith only [hxd0, hxa0, hxda, hxaa]
    have hyd_exp : dot3 ud y = α * dot3 ua y + β * dot3 ub y := by
      rw [hud_eq]; simp only [dot3, add3, smul3]; ring
    rw [hya, mul_zero, zero_add] at hyd_exp
    nlinarith only [hyb, hyd, hyd_exp]
  -- Helper: any (sa, sb, sd) realizable by some w ∈ ℝ³ with dot3 ua w * sa > 0 etc.
  -- gives Realizable P of the corresponding sign vector via v + ε w!
  have hreal_from_w : ∀ (sa sb sd : Bool) (w : Vec3),
      0 < signVal sa * dot3 ua w → 0 < signVal sb * dot3 ub w → 0 < signVal sd * dot3 ud w →
      Realizable P (fun k => if k = a then (if sa then σ a else !(σ a))
        else if k = b then (if sb then σ b else !(σ b))
        else if k = d then (if sd then σ d else !(σ d))
        else σ k) := by
    intro sa sb sd w hwa hwb hwd
    let S := Finset.univ.filter (fun k : ↥P => k ≠ a ∧ k ≠ b ∧ k ≠ d)
    obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb_subset' S
      (fun k => smul3 (signVal (σ k)) (repVec k.1))
      (fun k hk => by
        have hk' := (Finset.mem_filter.mp hk).2
        have hni : ¬ incident k.1 (join a.1 b.1) := by
          intro hinc; rcases htriple k hinc with rfl | rfl | rfl
          · exact hk'.1 rfl
          · exact hk'.2.1 rfl
          · exact hk'.2.2 rfl
        have hdot_ne : dot3 (repVec k.1) v ≠ 0 := by
          intro h0
          have hrep := mkRP2_repVec (join a.1 b.1)
          rw [← hv_eq, mkRP2_eq_iff (repVec_ne_zero _) hv_ne] at hrep
          obtain ⟨t, ht, hteq⟩ := hrep
          have h0' : dot3 (repVec k.1) (repVec (join a.1 b.1)) = 0 := by
            have : t * dot3 (repVec k.1) (repVec (join a.1 b.1)) = dot3 (repVec k.1) v := by
              rw [hteq, dot3_smul_right, hv_eq]
            rw [h0] at this; exact (mul_eq_zero.mp this).resolve_left ht
          exact hni ((incident_iff_dot3_repVec _ _).mpr h0')
        have hge := hnonneg k
        have hpos : 0 < signVal (σ k) * dot3 (repVec k.1) v :=
          lt_of_le_of_ne hge (Ne.symm (mul_ne_zero (signVal_ne_zero _) hdot_ne))
        simpa [dot3_smul_left] using hpos)
      w
    refine ⟨add3 v (smul3 ε w), fun k => ?_⟩
    by_cases hka : k = a
    · subst hka; simp only [↓reduceIte]
      have hsign : signVal (if sa then σ k else !(σ k)) = signVal sa * signVal (σ k) := by
        cases sa <;> cases σ k <;> simp [signVal]
      rw [hsign, dot3_add_right, dot3_smul_right, hva, zero_add]
      have heq : signVal sa * signVal (σ k) * (ε * dot3 (repVec k.1) w) =
          ε * (signVal sa * dot3 ua w) := by simp only [ua, dot3_smul_left]; ring
      rw [heq]; exact mul_pos hε hwa
    · by_cases hkb : k = b
      · subst hkb; simp only [hka, ↓reduceIte]
        have hsign : signVal (if sb then σ k else !(σ k)) = signVal sb * signVal (σ k) := by
          cases sb <;> cases σ k <;> simp [signVal]
        rw [hsign, dot3_add_right, dot3_smul_right, hvb, zero_add]
        have heq : signVal sb * signVal (σ k) * (ε * dot3 (repVec k.1) w) =
            ε * (signVal sb * dot3 ub w) := by simp only [ub, dot3_smul_left]; ring
        rw [heq]; exact mul_pos hε hwb
      · by_cases hkd : k = d
        · subst hkd; simp only [hka, hkb, ↓reduceIte]
          have hsign : signVal (if sd then σ k else !(σ k)) = signVal sd * signVal (σ k) := by
            cases sd <;> cases σ k <;> simp [signVal]
          rw [hsign, dot3_add_right, dot3_smul_right, hvd, zero_add]
          have heq : signVal sd * signVal (σ k) * (ε * dot3 (repVec k.1) w) =
              ε * (signVal sd * dot3 ud w) := by simp only [ud, dot3_smul_left]; ring
          rw [heq]; exact mul_pos hε hwd
        · simp only [hka, hkb, hkd, ↓reduceIte]
          have hp := hpert k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb, hkd⟩)
          simpa [dot3_smul_left] using hp
  -- Construct basis vectors e1, e2 in v⊥ with dot3 ua e1 = 1, dot3 ub e1 = 0, dot3 ua e2 = 0, dot3 ub e2 = 1
  have hD : det3 ua ub v ≠ 0 := det3_cross3_ne_zero hv_ne hua_v hub_v hab_cross
  have hex_w : ∀ r1 r2 : ℝ, ∃ w : Vec3, dot3 ua w = r1 ∧ dot3 ub w = r2 :=
    exists_vec_with_dots hD
  have hreal_pattern : ∀ sa sb sd : Bool, ∀ r1 r2 : ℝ,
      0 < signVal sa * r1 → 0 < signVal sb * r2 → 0 < signVal sd * (α * r1 + β * r2) →
      Realizable P (fun k => if k = a then (if sa then σ a else !(σ a))
        else if k = b then (if sb then σ b else !(σ b))
        else if k = d then (if sd then σ d else !(σ d))
        else σ k) := by
    intro sa sb sd r1 r2 h1 h2 h3
    obtain ⟨w, hw1, hw2⟩ := hex_w r1 r2
    have hw3 : dot3 ud w = α * r1 + β * r2 := by
      rw [hud_eq, ← hw1, ← hw2]; simp only [dot3, add3, smul3]; ring
    exact hreal_from_w sa sb sd w (by rw [hw1]; exact h1) (by rw [hw2]; exact h2) (by rw [hw3]; exact h3)
  -- Helper to equate flipSign compositions with the explicit pattern
  have heq_f_t_f : flipSign (flipSign σ a) d =
      (fun k => if k = a then !(σ a) else if k = b then σ b else if k = d then !(σ d) else σ k) := by
    funext k; simp only [flipSign, Function.update]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb]
    · by_cases hka : k = a
      · subst hka; simp [hkd]
      · by_cases hkb : k = b
        · subst hkb; simp [hka, hkd]
        · simp [hka, hkb, hkd]
  have heq_f_f_f : flipSign (flipSign (flipSign σ a) d) b =
      (fun k => if k = a then !(σ a) else if k = b then !(σ b) else if k = d then !(σ d) else σ k) := by
    funext k; simp only [flipSign, Function.update]
    by_cases hkb : k = b
    · subst hkb; simp [hab.symm, hdb.symm]
    · by_cases hkd : k = d
      · subst hkd; simp [hda, hkb]
      · by_cases hka : k = a
        · subst hka; simp [hkb, hkd]
        · simp [hka, hkb, hkd]
  have heq_t_f_f : flipSign (flipSign σ b) d =
      (fun k => if k = a then σ a else if k = b then !(σ b) else if k = d then !(σ d) else σ k) := by
    funext k; simp only [flipSign, Function.update]
    by_cases hkd : k = d
    · subst hkd; simp [hda, hdb]
    · by_cases hkb : k = b
      · subst hkb; simp [hab.symm, hkd]
      · by_cases hka : k = a
        · subst hka; simp [hkb, hkd]
        · simp [hka, hkb, hkd]
  have hR_ftf : Realizable P (flipSign (flipSign σ a) d) := by
    rw [heq_f_t_f]
    have h := hreal_pattern false true false (-2 * β) α
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith only [hβ_pos])
      (by simp only [signVal, ↓reduceIte]; linarith only [hα_pos])
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; nlinarith only [hα_pos, hβ_pos])
    simpa only [Bool.false_eq_true, ↓reduceIte] using h
  have hR_fff : Realizable P (flipSign (flipSign (flipSign σ a) d) b) := by
    rw [heq_f_f_f]
    have h := hreal_pattern false false false (-1) (-1)
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; norm_num)
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; norm_num)
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith only [hα_pos, hβ_pos])
    simpa only [Bool.false_eq_true, ↓reduceIte] using h
  have hR_tff : Realizable P (flipSign (flipSign σ b) d) := by
    rw [heq_t_f_f]
    have h := hreal_pattern true false false β (-2 * α)
      (by simp only [signVal, ↓reduceIte]; linarith only [hβ_pos])
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith only [hα_pos])
      (by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; nlinarith only [hα_pos, hβ_pos])
    simpa only [Bool.false_eq_true, ↓reduceIte] using h
  have hcomm_fff : flipSign (flipSign (flipSign σ b) d) a =
      flipSign (flipSign (flipSign σ a) d) b := by
    rw [flipSign_comm (flipSign σ b) d a, flipSign_comm σ b a, flipSign_comm (flipSign σ a) b d]
  refine ⟨d, hda, hdb, hd_inc, htriple,
    isWall_flipSign_self hgood.1.1,
    hR_ftf,
    isWall_flipSign_self ha,
    hR_fff,
    isWall_flipSign_self hR_ftf,
    ?_,
    isWall_flipSign_self hgood.1.1,
    hR_tff,
    isWall_flipSign_self hb,
    ?_⟩
  · change Realizable P (flipSign (flipSign (flipSign (flipSign σ a) d) b) a)
    rw [← hcomm_fff, flipSign_self]; exact hR_tff
  · change Realizable P (flipSign (flipSign (flipSign σ b) d) a)
    rw [hcomm_fff]; exact hR_fff

end Conjectures.Goldbach.GreenTao2013
