import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.EulerFormula

namespace Conjectures.Goldbach.GreenTao2013

def IsWall (L : Finset RP2) (σ : ↥L → Bool) (h : ↥L) : Prop :=
  Realizable L (Function.update σ h (!σ h))

lemma exists_orth_ne_zero (u : Vec3) : ∃ v : Vec3, v ≠ (0, 0, 0) ∧ dot3 u v = 0 := by
  by_cases h1 : u.1 ≠ 0
  · refine ⟨(-u.2.1, u.1, 0), ?_, ?_⟩
    · intro h; exact h1 (congrArg (fun p => p.2.1) h)
    · simp only [dot3]; ring
  · push Not at h1
    refine ⟨(1, 0, 0), unit_x_ne_zero, ?_⟩
    simp only [dot3, h1]; ring

lemma exists_pos_perturb_subset {α : Type*} (T : Finset α) (u : α → Vec3) {x v : Vec3}
    (hx : ∀ a ∈ T, 0 < dot3 (u a) x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ T, 0 < dot3 (u a) (add3 x (smul3 ε v)) := by
  classical
  let f : α → ℝ := fun a =>
    if dot3 (u a) v < 0 then (dot3 (u a) x) / (-2 * dot3 (u a) v) else 1
  have hf_pos : ∀ a ∈ T, 0 < f a := by
    intro a ha; dsimp only [f]
    split_ifs with hb
    · exact div_pos (hx a ha) (by linarith)
    · exact one_pos
  by_cases hne : T.Nonempty
  · obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image T f hne
    refine ⟨f a0, hf_pos a0 ha0, fun a ha => ?_⟩
    have hle : f a0 ≤ f a := hmin a ha
    rw [dot3_add_right, dot3_smul_right]
    by_cases hb : dot3 (u a) v < 0
    · have hfa : f a = (dot3 (u a) x) / (-2 * dot3 (u a) v) := by simp only [f, hb, ↓reduceIte]
      rw [hfa] at hle
      have h1 : f a0 * (-2 * dot3 (u a) v) ≤ dot3 (u a) x := (le_div_iff₀ (by linarith)).mp hle
      linarith [hx a ha]
    · push Not at hb
      have : 0 ≤ f a0 * dot3 (u a) v := mul_nonneg (le_of_lt (hf_pos a0 ha0)) hb
      linarith [hx a ha]
  · refine ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ hne⟩

lemma exists_onPlane_avoiding {L : Finset RP2} {h : RP2} :
    ∃ v : Vec3, dot3 (repVec h) v = 0 ∧ ∀ l ∈ L, l ≠ h → dot3 (repVec l) v ≠ 0 := by
  classical
  obtain ⟨e1, he1_ne, he1_orth⟩ := exists_orth_ne_zero (repVec h)
  let e2 := cross3 (repVec h) e1
  have he2_orth : dot3 (repVec h) e2 = 0 := dot3_cross3_left (repVec h) e1
  have hcross_e1_e2 : cross3 e1 e2 ≠ (0, 0, 0) := by
    intro hz
    have hdot : dot3 (repVec h) (cross3 e1 e2) = 0 := by rw [hz]; simp [dot3]
    have hid : dot3 (repVec h) (cross3 e1 (cross3 (repVec h) e1)) =
        dot3 (repVec h) (repVec h) * dot3 e1 e1 - (dot3 (repVec h) e1) ^ 2 := by
      simp only [dot3, cross3]; ring
    dsimp only [e2] at hdot
    rw [hid, he1_orth] at hdot
    have hp1 := dot3_self_pos (repVec_ne_zero h)
    have hp2 := dot3_self_pos he1_ne
    nlinarith
  have hnot_both : ∀ l ∈ L, l ≠ h → dot3 (repVec l) e1 ≠ 0 ∨ dot3 (repVec l) e2 ≠ 0 := by
    intro l _ hlh
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hinc_h1 : incident (mkRP2 e1 he1_ne) h := by
      rw [← mkRP2_repVec h, incident_mkRP2, dot3_comm]; exact he1_orth
    have he2_ne : e2 ≠ (0, 0, 0) := by
      intro hz; apply hcross_e1_e2; rw [hz]; simp [cross3]
    have hinc_h2 : incident (mkRP2 e2 he2_ne) h := by
      rw [← mkRP2_repVec h, incident_mkRP2, dot3_comm]; exact he2_orth
    have hinc_l1 : incident (mkRP2 e1 he1_ne) l := by
      rw [← mkRP2_repVec l, incident_mkRP2, dot3_comm]; exact h1
    have hinc_l2 : incident (mkRP2 e2 he2_ne) l := by
      rw [← mkRP2_repVec l, incident_mkRP2, dot3_comm]; exact h2
    have he12_ne : mkRP2 e1 he1_ne ≠ mkRP2 e2 he2_ne := by
      intro heq
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff he1_ne he2_ne).mp heq
      apply hcross_e1_e2
      rw [hc, cross3_smul_right]; simp only [cross3, smul3]; ext <;> ring
    have hEq : l = h := by
      rw [join_unique he12_ne hinc_l1 hinc_l2, join_unique he12_ne hinc_h1 hinc_h2]
    exact hlh hEq
  let bad : Finset ℝ := L.image (fun l => -(dot3 (repVec l) e1) / (dot3 (repVec l) e2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨add3 e1 (smul3 t e2), ?_, ?_⟩
  · rw [dot3_add_right, dot3_smul_right, he1_orth, he2_orth]; ring
  · intro l hlL hlh hz
    rw [dot3_add_right, dot3_smul_right] at hz
    by_cases h2 : dot3 (repVec l) e2 = 0
    · rw [h2, mul_zero, add_zero] at hz
      exact (hnot_both l hlL hlh).elim (fun h1 => h1 hz) (fun hn => hn h2)
    · apply ht
      refine Finset.mem_image.mpr ⟨l, hlL, ?_⟩
      field_simp; linarith

lemma exists_Ioo_notMem_finset {ε0 : ℝ} (hε0 : 0 < ε0) (S : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε0 ∧ ε ∉ S := by
  have hinf : (Set.Ioo (0 : ℝ) ε0).Infinite := Set.Ioo_infinite hε0
  obtain ⟨ε, hε_mem, hε_not⟩ := hinf.exists_notMem_finset S
  exact ⟨ε, hε_mem.1, hε_mem.2, hε_not⟩

lemma three_le_wallCount {L : Finset RP2}
    (hnc : ∀ p : RP2, ∃ l ∈ L, ¬ incident p l)
    {σ : ↥L → Bool} (hσ : Realizable L σ) :
    3 ≤ (@Finset.filter _ (IsWall L σ) (Classical.decPred _) Finset.univ).card := by
  classical
  let u : ↥L → Vec3 := fun l => smul3 (signVal (σ l)) (repVec l.1)
  have hu_dot : ∀ l x, dot3 (u l) x = signVal (σ l) * dot3 (repVec l.1) x := fun l x =>
    dot3_smul_left _ _ _
  let DefinesCone (S : Finset ↥L) : Prop :=
    ∀ x : Vec3, (∀ h ∈ S, 0 < dot3 (u h) x) → ∀ l : ↥L, 0 < dot3 (u l) x
  let C := Finset.univ.powerset.filter DefinesCone
  have hC_ne : C.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, ?_⟩⟩
    intro x hx l; exact hx l (Finset.mem_univ l)
  obtain ⟨S, hSC, hSmin⟩ := Finset.exists_min_image C Finset.card hC_ne
  have hSdef : DefinesCone S := (Finset.mem_filter.mp hSC).2
  have hS3 : 3 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hv : ∃ v : Vec3, v ≠ (0, 0, 0) ∧ ∀ h ∈ S, dot3 (repVec h.1) v = 0 := by
      have hle2 : S.card ≤ 2 := by omega
      interval_cases hSc : S.card
      · refine ⟨(1, 0, 0), unit_x_ne_zero, fun h hh => ?_⟩
        rw [Finset.card_eq_zero.mp hSc] at hh; exact absurd hh (Finset.notMem_empty h)
      · obtain ⟨h1, rfl⟩ := Finset.card_eq_one.mp hSc
        obtain ⟨v, hv0, hv1⟩ := exists_orth_ne_zero (repVec h1.1)
        exact ⟨v, hv0, fun h hh => by rw [Finset.mem_singleton.mp hh]; exact hv1⟩
      · obtain ⟨h1, h2, h12, rfl⟩ := Finset.card_eq_two.mp hSc
        have hne : h1.1 ≠ h2.1 := fun heq => h12 (Subtype.ext heq)
        have hne_mk : mkRP2 (repVec h1.1) (repVec_ne_zero h1.1) ≠
            mkRP2 (repVec h2.1) (repVec_ne_zero h2.1) := by
          rw [mkRP2_repVec, mkRP2_repVec]; exact hne
        refine ⟨cross3 (repVec h1.1) (repVec h2.1),
          cross3_ne_zero_of_ne (repVec_ne_zero h1.1) (repVec_ne_zero h2.1) hne_mk, ?_⟩
        intro h hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact dot3_cross3_left _ _
        · exact dot3_cross3_right _ _
    obtain ⟨v, hv_ne, hv_orth⟩ := hv
    obtain ⟨x0, hx0⟩ := hσ
    have hall : ∀ l : ↥L, dot3 (repVec l.1) v = 0 := by
      intro l
      by_contra hnz
      let b := dot3 (u l) v
      have hb : b ≠ 0 := by
        dsimp only [b]; rw [hu_dot]; exact mul_ne_zero (signVal_ne_zero (σ l)) hnz
      let t := -(dot3 (u l) x0) / b
      have hpos := hSdef (add3 x0 (smul3 t v)) (fun h hh => by
        rw [dot3_add_right, dot3_smul_right, hu_dot, hu_dot, hv_orth h hh, mul_zero, mul_zero, add_zero]; exact hx0 h) l
      rw [dot3_add_right, dot3_smul_right] at hpos
      have hcancel : t * dot3 (u l) v = -(dot3 (u l) x0) := by
        dsimp only [t, b]; exact div_mul_cancel₀ _ hb
      linarith
    obtain ⟨l, hlL, hnot⟩ := hnc (mkRP2 v hv_ne)
    apply hnot
    rw [← mkRP2_repVec l, incident_mkRP2, dot3_comm]
    exact hall ⟨l, hlL⟩
  have hSsub : S ⊆ @Finset.filter _ (IsWall L σ) (Classical.decPred _) Finset.univ := by
    intro h hhS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
    have hnot_def : ¬ DefinesCone (S.erase h) := by
      intro hd
      have hmem : S.erase h ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hd⟩
      have hle := hSmin (S.erase h) hmem
      have hlt := Finset.card_erase_lt_of_mem hhS
      omega
    dsimp only [DefinesCone] at hnot_def
    push Not at hnot_def
    obtain ⟨y, hyS, l0, hyl0⟩ := hnot_def
    have hyh : dot3 (u h) y ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hall : ∀ h' ∈ S, 0 < dot3 (u h') y := by
        intro h' hh'
        by_cases heq : h' = h
        · rw [heq]; exact hpos
        · exact hyS h' (Finset.mem_erase.mpr ⟨heq, hh'⟩)
      exact absurd (hSdef y hall l0) (not_lt.mpr hyl0)
    obtain ⟨x0, hx0⟩ := hσ
    let a := dot3 (u h) x0
    let b := -(dot3 (u h) y)
    have ha : 0 < a := by dsimp [a]; rw [hu_dot]; exact hx0 h
    have hb : 0 ≤ b := by dsimp [b]; linarith
    let x1 := add3 (smul3 b x0) (smul3 a y)
    have hx1h : dot3 (repVec h.1) x1 = 0 := by
      have h0 : dot3 (u h) x1 = 0 := by
        dsimp only [x1]; rw [dot3_add_right, dot3_smul_right, dot3_smul_right]; dsimp [a, b]; ring
      rw [hu_dot] at h0
      exact (mul_eq_zero.mp h0).resolve_left (signVal_ne_zero (σ h))
    have hx1S : ∀ h' ∈ S.erase h, 0 < dot3 (u h') x1 := by
      intro h' hh'
      dsimp only [x1]; rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
      have h0' : 0 < dot3 (u h') x0 := by rw [hu_dot]; exact hx0 h'
      exact add_pos_of_nonneg_of_pos (mul_nonneg hb (le_of_lt h0')) (mul_pos ha (hyS h' hh'))
    obtain ⟨v, hvh, hv_ne⟩ := exists_onPlane_avoiding (L := L) (h := h.1)
    obtain ⟨ε0, hε0, hpert0⟩ := exists_pos_perturb_subset (S.erase h) u (v := v) hx1S
    let bad : Finset ℝ := L.image (fun l => -(dot3 (repVec l) x1) / (dot3 (repVec l) v))
    obtain ⟨ε, hε_pos, hε_lt, hε_not⟩ := exists_Ioo_notMem_finset hε0 bad
    let z := add3 x1 (smul3 ε v)
    have hzh : dot3 (repVec h.1) z = 0 := by
      dsimp only [z]; rw [dot3_add_right, dot3_smul_right, hx1h, hvh]; ring
    have hzS : ∀ h' ∈ S.erase h, 0 < dot3 (u h') z := by
      intro h' hh'
      have h0 := hpert0 h' hh'
      have hbase := hx1S h' hh'
      dsimp only [z]
      rw [dot3_add_right, dot3_smul_right] at h0 ⊢
      have hmul : ε * dot3 (u h') v = (ε / ε0) * (ε0 * dot3 (u h') v) := by field_simp
      rw [hmul]
      have hratio1 : 0 < ε / ε0 := div_pos hε_pos hε0
      have hratio2 : ε / ε0 < 1 := (div_lt_one hε0).mpr hε_lt
      nlinarith
    have hz_ne : ∀ l : ↥L, l ≠ h → dot3 (repVec l.1) z ≠ 0 := by
      intro l hlh hz0
      dsimp only [z] at hz0; rw [dot3_add_right, dot3_smul_right] at hz0
      have hl1 : l.1 ≠ h.1 := fun heq => hlh (Subtype.ext heq)
      have hlv : dot3 (repVec l.1) v ≠ 0 := hv_ne l.1 l.2 hl1
      apply hε_not
      refine Finset.mem_image.mpr ⟨l.1, l.2, ?_⟩
      field_simp; linarith
    have hzL : ∀ l : ↥L, l ≠ h → 0 < dot3 (u l) z := by
      intro l hlh
      by_contra hle
      push Not at hle
      have hlt : dot3 (u l) z < 0 := by
        refine lt_of_le_of_ne hle ?_
        rw [hu_dot]; exact mul_ne_zero (signVal_ne_zero (σ l)) (hz_ne l hlh)
      let u2 : ↥L → Vec3 := fun k => if k = l then smul3 (-1) (u k) else u k
      have hT : ∀ k ∈ insert l (S.erase h), 0 < dot3 (u2 k) z := by
        intro k hk
        by_cases hkl : k = l
        · subst hkl; simp only [u2, ↓reduceIte, dot3_smul_left]; linarith
        · simp only [u2, hkl, ↓reduceIte]
          exact hzS k ((Finset.mem_insert.mp hk).resolve_left hkl)
      obtain ⟨δ, hδ, hpert2⟩ := exists_pos_perturb_subset (insert l (S.erase h)) u2 (v := u h) hT
      let z' := add3 z (smul3 δ (u h))
      have hz'S : ∀ h' ∈ S, 0 < dot3 (u h') z' := by
        intro h' hh'
        by_cases heq : h' = h
        · subst heq
          dsimp only [z']
          rw [dot3_add_right, dot3_smul_right, hu_dot, hzh, mul_zero, zero_add]
          have hpos : 0 < dot3 (u h') (u h') := by
            refine dot3_self_pos ?_
            intro hz
            have := congrArg (smul3 (signVal (σ h'))⁻¹) hz
            dsimp only [u] at this
            rw [smul3_smul3, inv_mul_cancel₀ (signVal_ne_zero _), smul3_one] at this
            apply repVec_ne_zero h'.1; simpa [smul3] using this
          exact mul_pos hδ hpos
        · have hp := hpert2 h' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hh'⟩))
          by_cases hkl : h' = l
          · subst hkl; linarith [hzS h' (Finset.mem_erase.mpr ⟨heq, hh'⟩)]
          · simpa only [u2, hkl, ↓reduceIte] using hp
      have hcontra := hSdef z' hz'S l
      have hpl := hpert2 l (Finset.mem_insert_self l _)
      simp only [u2, ↓reduceIte, dot3_smul_left] at hpl
      linarith
    obtain ⟨δ, hδ, hpert_neg⟩ := exists_pos_perturb_subset (Finset.univ.erase h) u
      (v := smul3 (-1) (u h)) (fun k hk => hzL k (Finset.mem_erase.mp hk).1)
    refine ⟨add3 z (smul3 δ (smul3 (-1) (u h))), fun l => ?_⟩
    by_cases hlh : l = h
    · subst hlh
      rw [Function.update_self, signVal_not, dot3_add_right, dot3_smul_right, dot3_smul_right,
        hzh, zero_add]
      have hpos : 0 < dot3 (repVec l.1) (u l) * signVal (σ l) := by
        rw [dot3_comm, hu_dot]
        have hs1 : signVal (σ l) * signVal (σ l) = 1 := by cases σ l <;> simp [signVal]
        have : signVal (σ l) * dot3 (repVec l.1) (repVec l.1) * signVal (σ l) =
            (signVal (σ l) * signVal (σ l)) * dot3 (repVec l.1) (repVec l.1) := by ring
        rw [this, hs1, one_mul]; exact dot3_self_pos (repVec_ne_zero l.1)
      have hEq : (-signVal (σ l)) * (δ * (-1 * dot3 (repVec l.1) (u l))) =
          δ * (dot3 (repVec l.1) (u l) * signVal (σ l)) := by ring
      rw [hEq]; exact mul_pos hδ hpos
    · rw [Function.update_of_ne hlh, ← hu_dot]
      exact hpert_neg l (Finset.mem_erase.mpr ⟨hlh, Finset.mem_univ l⟩)
  exact le_trans hS3 (Finset.card_le_card hSsub)

lemma wallCount_for_line {L : Finset RP2} (h : ↥L) :
    (@Finset.filter _ (fun σ => IsWall L σ h) (Classical.decPred _)
      (@Finset.filter _ (Realizable L) (Classical.decPred _) Finset.univ)).card =
      2 * onPlaneChamberCount (L.erase h.1) h.1 := by
  classical
  have hh_not : h.1 ∉ L.erase h.1 := Finset.notMem_erase h.1 L
  have hins : insert h.1 (L.erase h.1) = L := Finset.insert_erase h.2
  unfold onPlaneChamberCount
  let rest (σ : ↥L → Bool) : ↥(L.erase h.1) → Bool :=
    fun x => σ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  let S := @Finset.filter _ (fun σ => IsWall L σ h) (Classical.decPred _)
    (@Finset.filter _ (Realizable L) (Classical.decPred _) Finset.univ)
  let P := @Finset.filter _ (OnPlaneRealizable (L.erase h.1) h.1) (Classical.decPred _) Finset.univ
  have hbij : S.card = (P ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun σ _ => (rest σ, σ h)) ?_ ?_ ?_
    · intro σ hσ
      have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have hW := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hboth : Realizable (insert h.1 (L.erase h.1))
          (fun x => if hx : x.1 = h.1 then true else rest σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) ∧
        Realizable (insert h.1 (L.erase h.1))
          (fun x => if hx : x.1 = h.1 then false else rest σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) := by
        cases hsh : σ h
        · constructor
          · obtain ⟨x, hx⟩ := hW
            refine ⟨x, fun l => ?_⟩
            have hlL : l.1 ∈ L := (Finset.mem_insert.mp l.2).elim (fun he => he.symm ▸ h.2) Finset.mem_of_mem_erase
            by_cases hl : l.1 = h.1
            · simp only [hl, ↓reduceDIte]
              have h1 := hx h; rw [Function.update_self, hsh] at h1; exact h1
            · simp only [hl, ↓reduceDIte, rest]
              have hne : (⟨l.1, hlL⟩ : ↥L) ≠ h := fun heq => hl (congrArg Subtype.val heq)
              have h1 := hx ⟨l.1, hlL⟩; rwa [Function.update_of_ne hne] at h1
          · obtain ⟨x, hx⟩ := hR
            refine ⟨x, fun l => ?_⟩
            have hlL : l.1 ∈ L := (Finset.mem_insert.mp l.2).elim (fun he => he.symm ▸ h.2) Finset.mem_of_mem_erase
            by_cases hl : l.1 = h.1
            · simp only [hl, ↓reduceDIte]; have h1 := hx h; rwa [hsh] at h1
            · simp only [hl, ↓reduceDIte, rest]; exact hx ⟨l.1, hlL⟩
        · constructor
          · obtain ⟨x, hx⟩ := hR
            refine ⟨x, fun l => ?_⟩
            have hlL : l.1 ∈ L := (Finset.mem_insert.mp l.2).elim (fun he => he.symm ▸ h.2) Finset.mem_of_mem_erase
            by_cases hl : l.1 = h.1
            · simp only [hl, ↓reduceDIte]; have h1 := hx h; rwa [hsh] at h1
            · simp only [hl, ↓reduceDIte, rest]; exact hx ⟨l.1, hlL⟩
          · obtain ⟨x, hx⟩ := hW
            refine ⟨x, fun l => ?_⟩
            have hlL : l.1 ∈ L := (Finset.mem_insert.mp l.2).elim (fun he => he.symm ▸ h.2) Finset.mem_of_mem_erase
            by_cases hl : l.1 = h.1
            · simp only [hl, ↓reduceDIte]
              have h1 := hx h; rw [Function.update_self, hsh] at h1; exact h1
            · simp only [hl, ↓reduceDIte, rest]
              have hne : (⟨l.1, hlL⟩ : ↥L) ≠ h := fun heq => hl (congrArg Subtype.val heq)
              have h1 := hx ⟨l.1, hlL⟩; rwa [Function.update_of_ne hne] at h1
      exact (realizable_ext_iff hh_not (rest σ)).mp hboth
    · intro σ1 _ σ2 _ heq
      have h1 : rest σ1 = rest σ2 := congrArg Prod.fst heq
      have h2 : σ1 h = σ2 h := congrArg Prod.snd heq
      funext l
      by_cases hl : l = h
      · rw [hl, h2]
      · exact congrFun h1 ⟨l.1, Finset.mem_erase.mpr ⟨fun he => hl (Subtype.ext he), l.2⟩⟩
    · rintro ⟨τ, b⟩ hpair
      have hP := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).1).2
      have hboth := (realizable_ext_iff hh_not τ).mpr hP
      let σ : ↥L → Bool := fun l =>
        if hl : l.1 = h.1 then b else τ ⟨l.1, Finset.mem_erase.mpr ⟨hl, l.2⟩⟩
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · cases b
        · obtain ⟨x, hx⟩ := hboth.2
          refine ⟨x, fun l => ?_⟩
          by_cases hl : l.1 = h.1
          · simp only [σ, hl, ↓reduceDIte]
            simpa using hx ⟨h.1, Finset.mem_insert_self h.1 _⟩
          · simp only [σ, hl, ↓reduceDIte]
            simpa [hl] using hx ⟨l.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hl, l.2⟩)⟩
        · obtain ⟨x, hx⟩ := hboth.1
          refine ⟨x, fun l => ?_⟩
          by_cases hl : l.1 = h.1
          · simp only [σ, hl, ↓reduceDIte]
            simpa using hx ⟨h.1, Finset.mem_insert_self h.1 _⟩
          · simp only [σ, hl, ↓reduceDIte]
            simpa [hl] using hx ⟨l.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hl, l.2⟩)⟩
      · cases b
        · obtain ⟨x, hx⟩ := hboth.1
          refine ⟨x, fun l => ?_⟩
          by_cases hl : l = h
          · subst hl; rw [Function.update_self]; simp only [σ, ↓reduceDIte]
            simpa using hx ⟨l.1, Finset.mem_insert_self l.1 _⟩
          · rw [Function.update_of_ne hl]
            have hl1 : l.1 ≠ h.1 := fun he => hl (Subtype.ext he)
            simp only [σ, hl1, ↓reduceDIte]
            simpa [hl1] using hx ⟨l.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hl1, l.2⟩)⟩
        · obtain ⟨x, hx⟩ := hboth.2
          refine ⟨x, fun l => ?_⟩
          by_cases hl : l = h
          · subst hl; rw [Function.update_self]; simp only [σ, ↓reduceDIte]
            simpa using hx ⟨l.1, Finset.mem_insert_self l.1 _⟩
          · rw [Function.update_of_ne hl]
            have hl1 : l.1 ≠ h.1 := fun he => hl (Subtype.ext he)
            simp only [σ, hl1, ↓reduceDIte]
            simpa [hl1] using hx ⟨l.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hl1, l.2⟩)⟩
      · refine Prod.ext ?_ ?_
        · funext l
          have hl1 : l.1 ≠ h.1 := (Finset.mem_erase.mp l.2).1
          simp only [rest, σ, hl1, ↓reduceDIte]
        · simp [σ]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

lemma three_le_card_of_noncollinear {P : Finset RP2}
    (hnc : ∀ l : RP2, linePoints P l ≠ P) : 3 ≤ P.card := by
  by_contra hlt
  push Not at hlt
  have hle2 : P.card ≤ 2 := by omega
  interval_cases hc : P.card
  · rw [Finset.card_eq_zero.mp hc] at hnc
    exact hnc (mkRP2 (1, 0, 0) unit_x_ne_zero) (by simp [linePoints])
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    obtain ⟨v, hv_ne, hv_orth⟩ := exists_orth_ne_zero (repVec p)
    apply hnc (mkRP2 v hv_ne)
    rw [hp]; ext x
    simp only [linePoints, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    intro hxp; rw [hxp, ← mkRP2_repVec p, incident_mkRP2]; exact hv_orth
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc
    apply hnc (join p q)
    rw [hpq_eq]; ext x
    simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact incident_join_left hpq
    · exact incident_join_right hpq

theorem melchior_inequality (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P) :
    3 + ∑ l ∈ linesOf P, (linePoints P l).card ≤ 3 * (linesOf P).card := by
  classical
  have hcard3 : 3 ≤ P.card := three_le_card_of_noncollinear hnc
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hnc' : ∀ p : RP2, ∃ l ∈ P, ¬ incident p l := by
    intro p
    have hneq := hnc p
    by_contra hall
    push Not at hall
    apply hneq
    ext x
    simp only [linePoints, Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; exact (incident_comm _ _).mp (hall x hx)
  let R := @Finset.filter _ (Realizable P) (Classical.decPred _) Finset.univ
  have hlow : 3 * chamberCount P ≤
      ∑ σ ∈ R, (@Finset.filter _ (IsWall P σ) (Classical.decPred _) Finset.univ).card := by
    have : 3 * chamberCount P = ∑ _σ ∈ R, 3 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    rw [this]
    refine Finset.sum_le_sum fun σ hσ => three_le_wallCount hnc' (Finset.mem_filter.mp hσ).2
  have hdouble : ∑ σ ∈ R, (@Finset.filter _ (IsWall P σ) (Classical.decPred _) Finset.univ).card =
      4 * ∑ l ∈ linesOf P, (linePoints P l).card := by
    have hswap : ∑ σ ∈ R, (@Finset.filter _ (IsWall P σ) (Classical.decPred _) Finset.univ).card =
        ∑ h : ↥P, (@Finset.filter _ (fun σ => IsWall P σ h) (Classical.decPred _) R).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ h : ↥P,
        (@Finset.filter _ (fun σ => IsWall P σ h) (Classical.decPred _) R).card =
        4 * ((P.erase h.1).image (fun l => meet l h.1)).card := by
      intro h
      rw [wallCount_for_line h]
      have her_ne : (P.erase h.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem h.2]; omega
      rw [onPlaneChamberCount_eq (P.erase h.1) h.1 her_ne (Finset.notMem_erase h.1 P)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_coe_sort P (fun h => ((P.erase h).image (fun l => meet l h)).card)]
    exact sum_meet_card_eq P
  have heuler := chamberCount_eq_euler P hP_ne
  have hsum_sub : (∑ l ∈ linesOf P, ((linePoints P l).card - 1)) + (linesOf P).card =
      ∑ l ∈ linesOf P, (linePoints P l).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := two_le_card_linePoints hl
    omega
  omega

theorem melchior_t2_bound (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P) :
    3 + ∑ l ∈ (linesOf P).filter (fun l => 4 ≤ (linePoints P l).card),
        ((linePoints P l).card - 3) ≤ (ordinaryLines P).card := by
  classical
  have hmel := melchior_inequality P hnc
  have hsplit : ∑ l ∈ linesOf P, (linePoints P l).card + (ordinaryLines P).card =
      3 * (linesOf P).card +
        ∑ l ∈ (linesOf P).filter (fun l => 4 ≤ (linePoints P l).card),
          ((linePoints P l).card - 3) := by
    have hL : (ordinaryLines P).card =
        ∑ l ∈ linesOf P, if (linePoints P l).card = 2 then 1 else 0 := by
      simp only [ordinaryLines, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hR1 : 3 * (linesOf P).card = ∑ _l ∈ linesOf P, 3 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hR2 : ∑ l ∈ (linesOf P).filter (fun l => 4 ≤ (linePoints P l).card),
        ((linePoints P l).card - 3) =
        ∑ l ∈ linesOf P, if 4 ≤ (linePoints P l).card then (linePoints P l).card - 3 else 0 := by
      rw [Finset.sum_filter]
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hge2 := two_le_card_linePoints hl
    split_ifs <;> omega
  omega

end Conjectures.Goldbach.GreenTao2013
