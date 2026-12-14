import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Arrangements

namespace Conjectures.Goldbach.GreenTao2013

lemma dot3_cross3_double (h a : Vec3) :
    dot3 a (cross3 h (cross3 h a)) = -dot3 (cross3 h a) (cross3 h a) := by
  simp only [dot3, cross3]; ring

lemma exists_onPlane_perturb {L : Finset RP2} {h : RP2} {σ : ↥L → Bool} {x v : Vec3}
    (hx0 : dot3 (repVec h) x = 0) (hv0 : dot3 (repVec h) v = 0)
    (hx : ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) x) :
    ∃ ε : ℝ, 0 < ε ∧ dot3 (repVec h) (add3 x (smul3 ε v)) = 0 ∧
      ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) (add3 x (smul3 ε v)) := by
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb (v := v) hx
  refine ⟨ε, hε, ?_, hpert⟩
  rw [dot3_add_right, dot3_smul_right, hx0, hv0, mul_zero, add_zero]

lemma onPlaneRealizable_singleton {a h : RP2} (hne : a ≠ h) (σ : ↥({a} : Finset RP2) → Bool) :
    OnPlaneRealizable {a} h σ := by
  let v0 := cross3 (repVec h) (repVec a)
  have hv0 : v0 ≠ (0, 0, 0) := by
    have hha : mkRP2 (repVec h) (repVec_ne_zero h) ≠ mkRP2 (repVec a) (repVec_ne_zero a) := by
      rw [mkRP2_repVec, mkRP2_repVec]; exact hne.symm
    exact cross3_ne_zero_of_ne (repVec_ne_zero h) (repVec_ne_zero a) hha
  let w := cross3 (repVec h) v0
  have hwh : dot3 (repVec h) w = 0 := dot3_cross3_left (repVec h) v0
  have hwa : dot3 (repVec a) w < 0 := by
    dsimp only [w, v0]; rw [dot3_cross3_double]; linarith [dot3_self_pos hv0]
  refine ⟨smul3 (-signVal (σ ⟨a, Finset.mem_singleton_self a⟩)) w, ?_, ?_⟩
  · rw [dot3_smul_right, hwh, mul_zero]
  · intro l
    have hl : l = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp l.2)
    subst hl
    rw [dot3_smul_right]
    have hsq : signVal (σ ⟨a, Finset.mem_singleton_self a⟩) *
        (-signVal (σ ⟨a, Finset.mem_singleton_self a⟩)) = -1 := by
      cases σ ⟨a, Finset.mem_singleton_self a⟩ <;> simp [signVal]
    have : signVal (σ ⟨a, Finset.mem_singleton_self a⟩) *
        ((-signVal (σ ⟨a, Finset.mem_singleton_self a⟩)) * dot3 (repVec a) w) =
        -dot3 (repVec a) w := by rw [← mul_assoc, hsq]; ring
    rw [this]; linarith

lemma onPlaneChamberCount_singleton {a h : RP2} (hne : a ≠ h) :
    onPlaneChamberCount ({a} : Finset RP2) h = 2 := by
  unfold onPlaneChamberCount
  have hEq : @Finset.filter _ (OnPlaneRealizable {a} h) (Classical.decPred _) Finset.univ =
      Finset.univ := by
    ext σ; simp [onPlaneRealizable_singleton hne σ]
  rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_singleton]
  norm_num

lemma proportional_on_plane {a b h : RP2} (hah : a ≠ h) (hbh : b ≠ h)
    (hmeet : meet a h = meet b h) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : Vec3, dot3 (repVec h) x = 0 →
      dot3 (repVec a) x = c * dot3 (repVec b) x := by
  have ha_ne : cross3 (repVec a) (repVec h) ≠ (0, 0, 0) := by
    have : mkRP2 (repVec a) (repVec_ne_zero a) ≠ mkRP2 (repVec h) (repVec_ne_zero h) := by
      rw [mkRP2_repVec, mkRP2_repVec]; exact hah
    exact cross3_ne_zero_of_ne (repVec_ne_zero a) (repVec_ne_zero h) this
  have hb_ne : cross3 (repVec b) (repVec h) ≠ (0, 0, 0) := by
    have : mkRP2 (repVec b) (repVec_ne_zero b) ≠ mkRP2 (repVec h) (repVec_ne_zero h) := by
      rw [mkRP2_repVec, mkRP2_repVec]; exact hbh
    exact cross3_ne_zero_of_ne (repVec_ne_zero b) (repVec_ne_zero h) this
  have hmk : mkRP2 (cross3 (repVec b) (repVec h)) hb_ne =
      mkRP2 (cross3 (repVec a) (repVec h)) ha_ne := by
    have h1 : meet a h = mkRP2 (cross3 (repVec a) (repVec h)) ha_ne := by
      conv_lhs => rw [meet, ← mkRP2_repVec a, ← mkRP2_repVec h]
      exact join_mkRP2 _ _ ha_ne
    have h2 : meet b h = mkRP2 (cross3 (repVec b) (repVec h)) hb_ne := by
      conv_lhs => rw [meet, ← mkRP2_repVec b, ← mkRP2_repVec h]
      exact join_mkRP2 _ _ hb_ne
    rw [← h1, ← h2, hmeet]
  obtain ⟨c, hc, hcross⟩ := (mkRP2_eq_iff hb_ne ha_ne).mp hmk
  refine ⟨c, hc, ?_⟩
  intro x hx
  let d : Vec3 := add3 (repVec a) (smul3 (-c) (repVec b))
  have hcd : cross3 d (repVec h) = (0, 0, 0) := by
    have h1 := congrArg Prod.fst hcross
    have h2 := congrArg (fun v => v.2.1) hcross
    have h3 := congrArg (fun v => v.2.2) hcross
    simp only [cross3, smul3] at h1 h2 h3
    simp only [cross3, d, add3, smul3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith
  by_cases hd : d = (0, 0, 0)
  · have hdx : dot3 d x = 0 := by rw [hd]; simp [dot3]
    have hexp : dot3 d x = dot3 (repVec a) x - c * dot3 (repVec b) x := by
      simp only [d, dot3, add3, smul3]; ring
    linarith
  · obtain ⟨k, hk0, hk⟩ := (cross3_eq_zero_iff hd (repVec_ne_zero h)).mp hcd
    have hdx : dot3 d x = 0 := by
      have : dot3 (repVec h) x = k * dot3 d x := by rw [hk, dot3_smul_left]
      rw [hx] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hk0
    have hexp : dot3 d x = dot3 (repVec a) x - c * dot3 (repVec b) x := by
      simp only [d, dot3, add3, smul3]; ring
    linarith

lemma onPlaneRealizable_ext_iff {L : Finset RP2} {a h : RP2} (ha : a ∉ L) (hah : a ≠ h)
    (σ : ↥L → Bool) :
    (OnPlaneRealizable (insert a L) h
      (fun x => if hx : x.1 = a then true else σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) ∧
     OnPlaneRealizable (insert a L) h
      (fun x => if hx : x.1 = a then false else σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)) ↔
    (∃ x : Vec3, dot3 (repVec h) x = 0 ∧ dot3 (repVec a) x = 0 ∧
      ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) x) := by
  constructor
  · rintro ⟨⟨x1, hx1h, hx1⟩, ⟨x2, hx2h, hx2⟩⟩
    have ha1 : 0 < dot3 (repVec a) x1 := by
      simpa [signVal] using hx1 ⟨a, Finset.mem_insert_self a L⟩
    have ha2 : dot3 (repVec a) x2 < 0 := by
      have := hx2 ⟨a, Finset.mem_insert_self a L⟩
      simp only [↓reduceDIte, signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at this
      linarith
    let c1 := -dot3 (repVec a) x2
    let c2 := dot3 (repVec a) x1
    have hc1 : 0 < c1 := by dsimp [c1]; linarith
    have hc2 : 0 < c2 := ha1
    refine ⟨add3 (smul3 c1 x1) (smul3 c2 x2), ?_, ?_, ?_⟩
    · rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hx1h, hx2h]; ring
    · rw [dot3_add_right, dot3_smul_right, dot3_smul_right]; dsimp [c1, c2]; ring
    · intro l
      have hne : l.1 ≠ a := fun heq => ha (heq ▸ l.2)
      have h1 : 0 < signVal (σ l) * dot3 (repVec l.1) x1 := by
        simpa [hne] using hx1 ⟨l.1, Finset.mem_insert_of_mem l.2⟩
      have h2 : 0 < signVal (σ l) * dot3 (repVec l.1) x2 := by
        simpa [hne] using hx2 ⟨l.1, Finset.mem_insert_of_mem l.2⟩
      rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
      have : signVal (σ l) * (c1 * dot3 (repVec l.1) x1 + c2 * dot3 (repVec l.1) x2) =
          c1 * (signVal (σ l) * dot3 (repVec l.1) x1) +
          c2 * (signVal (σ l) * dot3 (repVec l.1) x2) := by ring
      rw [this]
      exact add_pos (mul_pos hc1 h1) (mul_pos hc2 h2)
  · rintro ⟨x0, hx0h, hx0a, hL⟩
    let v0 := cross3 (repVec h) (repVec a)
    have hv0 : v0 ≠ (0, 0, 0) := by
      have : mkRP2 (repVec h) (repVec_ne_zero h) ≠ mkRP2 (repVec a) (repVec_ne_zero a) := by
        rw [mkRP2_repVec, mkRP2_repVec]; exact hah.symm
      exact cross3_ne_zero_of_ne (repVec_ne_zero h) (repVec_ne_zero a) this
    let w := cross3 (repVec h) v0
    have hwh : dot3 (repVec h) w = 0 := dot3_cross3_left (repVec h) v0
    have hwa : dot3 (repVec a) w < 0 := by
      dsimp only [w, v0]; rw [dot3_cross3_double]; linarith [dot3_self_pos hv0]
    constructor
    · obtain ⟨ε, hε, hxh, hpert⟩ := exists_onPlane_perturb hx0h (by rw [dot3_smul_right, hwh, mul_zero]) hL (v := smul3 (-1) w)
      refine ⟨add3 x0 (smul3 ε (smul3 (-1) w)), hxh, ?_⟩
      intro l
      by_cases hl : l.1 = a
      · simp only [hl, ↓reduceDIte, signVal, ↓reduceIte, one_mul]
        rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hx0a, zero_add]; nlinarith
      · simp only [hl, ↓reduceDIte]
        exact hpert ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
    · obtain ⟨ε, hε, hxh, hpert⟩ := exists_onPlane_perturb hx0h hwh hL (v := w)
      refine ⟨add3 x0 (smul3 ε w), hxh, ?_⟩
      intro l
      by_cases hl : l.1 = a
      · simp only [hl, ↓reduceDIte, signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        rw [dot3_add_right, dot3_smul_right, hx0a, zero_add]; nlinarith
      · simp only [hl, ↓reduceDIte]
        exact hpert ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩

lemma onPlaneChamberCount_insert_old {L : Finset RP2} {a h : RP2} (ha : a ∉ L) (hah : a ≠ h)
    (hh : h ∉ L) (hm : meet a h ∈ L.image (fun l => meet l h)) :
    onPlaneChamberCount (insert a L) h = onPlaneChamberCount L h := by
  classical
  obtain ⟨b, hbL, hmeet⟩ := Finset.mem_image.mp hm
  have hbh : b ≠ h := fun heq => hh (heq ▸ hbL)
  obtain ⟨c, hc, hprop⟩ := proportional_on_plane hah hbh hmeet.symm
  unfold onPlaneChamberCount
  let rest (τ : ↥(insert a L) → Bool) : ↥L → Bool :=
    fun x => τ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  refine Finset.card_bij (fun τ _ => rest τ) ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨x, hxh, hx⟩ := (Finset.mem_filter.mp hτ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxh, fun l => hx ⟨l.1, Finset.mem_insert_of_mem l.2⟩⟩⟩
  · intro τ1 hτ1 τ2 hτ2 heq
    obtain ⟨x1, hx1h, hx1⟩ := (Finset.mem_filter.mp hτ1).2
    obtain ⟨x2, hx2h, hx2⟩ := (Finset.mem_filter.mp hτ2).2
    funext l
    by_cases hl : l.1 = a
    · have hl_eq : l = ⟨a, Finset.mem_insert_self a L⟩ := Subtype.ext hl
      subst hl_eq
      have hb1 := hx1 ⟨b, Finset.mem_insert_of_mem hbL⟩
      have hb2 := hx2 ⟨b, Finset.mem_insert_of_mem hbL⟩
      have ha1 := hx1 ⟨a, Finset.mem_insert_self a L⟩
      have ha2 := hx2 ⟨a, Finset.mem_insert_self a L⟩
      rw [hprop x1 hx1h] at ha1; rw [hprop x2 hx2h] at ha2
      have hbeq : τ1 ⟨b, Finset.mem_insert_of_mem hbL⟩ = τ2 ⟨b, Finset.mem_insert_of_mem hbL⟩ :=
        congrFun heq ⟨b, hbL⟩
      rw [← hbeq] at hb2
      by_contra hne
      cases ht1 : τ1 ⟨a, Finset.mem_insert_self a L⟩ <;>
        cases ht2 : τ2 ⟨a, Finset.mem_insert_self a L⟩ <;>
        simp [ht1, ht2] at hne ha1 ha2
      · cases htb : τ1 ⟨b, Finset.mem_insert_of_mem hbL⟩ <;> simp [htb, signVal] at hb1 hb2 ha1 ha2 <;> nlinarith
      · cases htb : τ1 ⟨b, Finset.mem_insert_of_mem hbL⟩ <;> simp [htb, signVal] at hb1 hb2 ha1 ha2 <;> nlinarith
    · exact congrFun heq ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
  · intro σ hσ
    obtain ⟨x, hxh, hx⟩ := (Finset.mem_filter.mp hσ).2
    let ba : Bool := decide (0 < dot3 (repVec a) x)
    let τ : ↥(insert a L) → Bool :=
      fun l => if hl : l.1 = a then ba else σ ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxh, ?_⟩⟩, ?_⟩
    · intro l
      by_cases hl : l.1 = a
      · simp only [τ, hl, ↓reduceDIte]
        have hbx : dot3 (repVec b) x ≠ 0 := by
          have := hx ⟨b, hbL⟩
          intro hz; rw [hz, mul_zero] at this; exact lt_irrefl 0 this
        have hax : dot3 (repVec a) x ≠ 0 := by
          rw [hprop x hxh]; exact mul_ne_zero hc hbx
        rcases lt_or_gt_of_ne hax with hlt | hgt
        · have : ba = false := by simp [ba, not_lt.mpr (le_of_lt hlt)]
          rw [this]; simp [signVal]; linarith
        · have : ba = true := by simp [ba, hgt]
          rw [this]; simp [signVal]; exact hgt
      · simp only [τ, hl, ↓reduceDIte]; exact hx ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
    · funext l
      have hne : l.1 ≠ a := fun heq => ha (heq ▸ l.2)
      simp [rest, τ, hne]

lemma onPlaneChamberCount_insert_new {L : Finset RP2} {a h : RP2} (ha : a ∉ L) (hah : a ≠ h)
    (hh : h ∉ L) (hneL : L.Nonempty) (hm : meet a h ∉ L.image (fun l => meet l h)) :
    onPlaneChamberCount (insert a L) h = onPlaneChamberCount L h + 2 := by
  classical
  unfold onPlaneChamberCount
  let ext (σ : ↥L → Bool) (b : Bool) : ↥(insert a L) → Bool :=
    fun x => if hx : x.1 = a then b else σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
  let rest (τ : ↥(insert a L) → Bool) : ↥L → Bool :=
    fun x => τ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  have hrest_ext : ∀ σ b, rest (ext σ b) = σ := by
    intro σ b; funext x; have hne : x.1 ≠ a := fun heq => ha (heq ▸ x.2); simp [rest, ext, hne]
  have hext_rest : ∀ τ, ext (rest τ) (τ ⟨a, Finset.mem_insert_self a L⟩) = τ := by
    intro τ; funext x
    by_cases hx : x.1 = a
    · simp only [ext, hx, ↓reduceDIte]; congr 1; exact Subtype.ext hx.symm
    · simp only [ext, rest, hx, ↓reduceDIte]
  let v0 := cross3 (repVec h) (repVec a)
  have hv0 : v0 ≠ (0, 0, 0) := by
    have : mkRP2 (repVec h) (repVec_ne_zero h) ≠ mkRP2 (repVec a) (repVec_ne_zero a) := by
      rw [mkRP2_repVec, mkRP2_repVec]; exact hah.symm
    exact cross3_ne_zero_of_ne (repVec_ne_zero h) (repVec_ne_zero a) this
  have hv0_ne : ∀ l : ↥L, dot3 (repVec l.1) v0 ≠ 0 := by
    intro l hz; apply hm; refine Finset.mem_image.mpr ⟨l.1, l.2, ?_⟩
    have hinc_a : incident (mkRP2 v0 hv0) a := by
      rw [← mkRP2_repVec a, incident_mkRP2, dot3_comm]; exact dot3_cross3_right _ _
    have hinc_h : incident (mkRP2 v0 hv0) h := by
      rw [← mkRP2_repVec h, incident_mkRP2, dot3_comm]; exact dot3_cross3_left _ _
    have hinc_l : incident (mkRP2 v0 hv0) l.1 := by
      rw [← mkRP2_repVec l.1, incident_mkRP2, dot3_comm]; exact hz
    have hlh : l.1 ≠ h := fun heq => hh (heq ▸ l.2)
    rw [← meet_unique hlh hinc_l hinc_h, ← meet_unique hah hinc_a hinc_h]
  let σp : ↥L → Bool := fun l => decide (0 < dot3 (repVec l.1) v0)
  let σn : ↥L → Bool := fun l => !(σp l)
  have hσ_ne : σp ≠ σn := by
    obtain ⟨l0, hl0⟩ := hneL
    intro heq
    have := congrFun heq ⟨l0, hl0⟩
    cases h : σp ⟨l0, hl0⟩ <;> simp [σn, h] at this
  have hσ_both : ∀ σ : ↥L → Bool,
      (∃ x : Vec3, dot3 (repVec h) x = 0 ∧ dot3 (repVec a) x = 0 ∧
        ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) x) ↔ (σ = σp ∨ σ = σn) := by
    intro σ; constructor
    · rintro ⟨x, hxh, hxa, hx⟩
      obtain ⟨l0, hl0⟩ := hneL
      have hx_ne : x ≠ (0, 0, 0) := by
        intro h0; have := hx ⟨l0, hl0⟩; rw [h0] at this; simp [dot3] at this
      have hinc_h : incident (mkRP2 x hx_ne) h := by
        rw [← mkRP2_repVec h, incident_mkRP2, dot3_comm]; exact hxh
      have hinc_a : incident (mkRP2 x hx_ne) a := by
        rw [← mkRP2_repVec a, incident_mkRP2, dot3_comm]; exact hxa
      have hv0_h : incident (mkRP2 v0 hv0) h := by
        rw [← mkRP2_repVec h, incident_mkRP2, dot3_comm]; exact dot3_cross3_left _ _
      have hv0_a : incident (mkRP2 v0 hv0) a := by
        rw [← mkRP2_repVec a, incident_mkRP2, dot3_comm]; exact dot3_cross3_right _ _
      have hmk : mkRP2 v0 hv0 = mkRP2 x hx_ne := by
        rw [meet_unique hah.symm hv0_h hv0_a, meet_unique hah.symm hinc_h hinc_a]
      obtain ⟨t, ht, hxt⟩ := (mkRP2_eq_iff hv0 hx_ne).mp hmk
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · right; funext l
        have hlx := hx l; rw [hxt, dot3_smul_right] at hlx
        rcases lt_or_gt_of_ne (hv0_ne l) with h1 | h1
        · have hp : σp l = false := by simp [σp, not_lt.mpr (le_of_lt h1)]
          cases hσl : σ l <;> simp [σn, hp, hσl, signVal] at hlx ⊢; nlinarith
        · have hp : σp l = true := by simp [σp, h1]
          cases hσl : σ l <;> simp [σn, hp, hσl, signVal] at hlx ⊢; nlinarith
      · left; funext l
        have hlx := hx l; rw [hxt, dot3_smul_right] at hlx
        rcases lt_or_gt_of_ne (hv0_ne l) with h1 | h1
        · have hp : σp l = false := by simp [σp, not_lt.mpr (le_of_lt h1)]
          cases hσl : σ l <;> simp [hp, hσl, signVal] at hlx ⊢; nlinarith
        · have hp : σp l = true := by simp [σp, h1]
          cases hσl : σ l <;> simp [hp, hσl, signVal] at hlx ⊢; nlinarith
    · rintro (rfl | rfl)
      · refine ⟨v0, dot3_cross3_left _ _, dot3_cross3_right _ _, fun l => ?_⟩
        rcases lt_or_gt_of_ne (hv0_ne l) with h1 | h1
        · have : σp l = false := by simp [σp, not_lt.mpr (le_of_lt h1)]
          rw [this]; simp [signVal]; linarith
        · have : σp l = true := by simp [σp, h1]
          rw [this]; simp [signVal]; exact h1
      · refine ⟨smul3 (-1) v0, by rw [dot3_smul_right, dot3_cross3_left, mul_zero],
          by rw [dot3_smul_right, dot3_cross3_right, mul_zero], fun l => ?_⟩
        rw [dot3_smul_right]
        rcases lt_or_gt_of_ne (hv0_ne l) with h1 | h1
        · have : σp l = false := by simp [σp, not_lt.mpr (le_of_lt h1)]
          simp [σn, this, signVal]; linarith
        · have : σp l = true := by simp [σp, h1]
          simp [σn, this, signVal]; linarith
  let S := @Finset.filter _ (OnPlaneRealizable (insert a L) h) (Classical.decPred _) Finset.univ
  let R := @Finset.filter _ (OnPlaneRealizable L h) (Classical.decPred _) Finset.univ
  have h1_ext : ∀ σ, OnPlaneRealizable L h σ →
      OnPlaneRealizable (insert a L) h (ext σ true) ∨ OnPlaneRealizable (insert a L) h (ext σ false) := by
    rintro σ ⟨x, hxh, hx⟩
    by_cases h0 : dot3 (repVec a) x = 0
    · left; exact ((onPlaneRealizable_ext_iff ha hah σ).mpr ⟨x, hxh, h0, hx⟩).1
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · right; refine ⟨x, hxh, fun l => ?_⟩
        by_cases hl : l.1 = a
        · simp only [ext, hl, ↓reduceDIte, signVal, Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [ext, hl, ↓reduceDIte]; exact hx ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
      · left; refine ⟨x, hxh, fun l => ?_⟩
        by_cases hl : l.1 = a
        · simp only [ext, hl, ↓reduceDIte, signVal, ↓reduceIte, one_mul]; exact hgt
        · simp only [ext, hl, ↓reduceDIte]; exact hx ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
  have hsub : ∀ τ, OnPlaneRealizable (insert a L) h τ → OnPlaneRealizable L h (rest τ) := by
    rintro τ ⟨x, hxh, hx⟩; exact ⟨x, hxh, fun l => hx ⟨l.1, Finset.mem_insert_of_mem l.2⟩⟩
  have hfiber : ∀ σ : ↥L → Bool,
      (S.filter (fun τ => rest τ = σ)).card =
        (if OnPlaneRealizable L h σ then 1 else 0) + (if σ = σp ∨ σ = σn then 1 else 0) := by
    intro σ
    have hsub_pair : S.filter (fun τ => rest τ = σ) ⊆ {ext σ true, ext σ false} := by
      intro τ hτ
      have hreq := (Finset.mem_filter.mp hτ).2
      have hτeq := hext_rest τ; rw [hreq] at hτeq
      cases hb : τ ⟨a, Finset.mem_insert_self a L⟩ <;> (rw [hb] at hτeq; rw [← hτeq]; simp)
    have hne_tf : ext σ true ≠ ext σ false := by
      intro heq; have := congrFun heq ⟨a, Finset.mem_insert_self a L⟩; simp [ext] at this
    have hmem_t : ext σ true ∈ S.filter (fun τ => rest τ = σ) ↔ OnPlaneRealizable (insert a L) h (ext σ true) := by
      simp [S, hrest_ext]
    have hmem_f : ext σ false ∈ S.filter (fun τ => rest τ = σ) ↔ OnPlaneRealizable (insert a L) h (ext σ false) := by
      simp [S, hrest_ext]
    have hboth_iff : (OnPlaneRealizable (insert a L) h (ext σ true) ∧
        OnPlaneRealizable (insert a L) h (ext σ false)) ↔ (σ = σp ∨ σ = σn) :=
      (onPlaneRealizable_ext_iff ha hah σ).trans (hσ_both σ)
    by_cases ht : OnPlaneRealizable (insert a L) h (ext σ true) <;>
      by_cases hf : OnPlaneRealizable (insert a L) h (ext σ false)
    · have hEq : S.filter (fun τ => rest τ = σ) = {ext σ true, ext σ false} := by
        ext τ; constructor
        · exact fun h => hsub_pair h
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact hmem_t.mpr ht
          · exact hmem_f.mpr hf
      have hR : OnPlaneRealizable L h σ := by simpa [hrest_ext] using hsub _ ht
      have hB : σ = σp ∨ σ = σn := hboth_iff.mp ⟨ht, hf⟩
      rw [hEq, Finset.card_pair hne_tf, ite_eq_left_iff.mpr (fun hn => absurd hR hn),
        ite_eq_left_iff.mpr (fun hn => absurd hB hn)]
    · have hEq : S.filter (fun τ => rest τ = σ) = {ext σ true} := by
        ext τ; constructor
        · intro h; have := hsub_pair h
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_right (fun heq => hf (hmem_f.mp (heq ▸ h)))
        · intro h; rw [Finset.mem_singleton.mp h]; exact hmem_t.mpr ht
      have hR : OnPlaneRealizable L h σ := by simpa [hrest_ext] using hsub _ ht
      have hB : ¬(σ = σp ∨ σ = σn) := fun hb => hf (hboth_iff.mpr hb).2
      rw [hEq, Finset.card_singleton, ite_eq_left_iff.mpr (fun hn => absurd hR hn),
        ite_eq_right_iff.mpr (fun hb => absurd hb hB)]
    · have hEq : S.filter (fun τ => rest τ = σ) = {ext σ false} := by
        ext τ; constructor
        · intro h; have := hsub_pair h
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_left (fun heq => ht (hmem_t.mp (heq ▸ h)))
        · intro h; rw [Finset.mem_singleton.mp h]; exact hmem_f.mpr hf
      have hR : OnPlaneRealizable L h σ := by simpa [hrest_ext] using hsub _ hf
      have hB : ¬(σ = σp ∨ σ = σn) := fun hb => ht (hboth_iff.mpr hb).1
      rw [hEq, Finset.card_singleton, ite_eq_left_iff.mpr (fun hn => absurd hR hn),
        ite_eq_right_iff.mpr (fun hb => absurd hb hB)]
    · have hEq : S.filter (fun τ => rest τ = σ) = ∅ := by
        ext τ; simp only [Finset.notMem_empty, iff_false]
        intro h; have := hsub_pair h
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact ht (hmem_t.mp h)
        · exact hf (hmem_f.mp h)
      have hR : ¬ OnPlaneRealizable L h σ := fun hr => (h1_ext σ hr).elim ht hf
      have hB : ¬(σ = σp ∨ σ = σn) := fun hb => ht (hboth_iff.mpr hb).1
      rw [hEq, Finset.card_empty, ite_eq_right_iff.mpr (fun hr => absurd hr hR),
        ite_eq_right_iff.mpr (fun hb => absurd hb hB)]
  change S.card = R.card + 2
  have hpart : S.card = ∑ σ ∈ (Finset.univ : Finset (↥L → Bool)), (S.filter (fun τ => rest τ = σ)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rest) (t := Finset.univ)]
    intro τ _; exact Finset.mem_univ _
  rw [hpart]
  simp_rw [hfiber, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hpair_eq : (Finset.univ.filter (fun σ : ↥L → Bool => σ = σp ∨ σ = σn)) = {σp, σn} := by
    ext σ; simp
  rw [hpair_eq, Finset.card_pair hσ_ne]

theorem onPlaneChamberCount_eq (L : Finset RP2) (h : RP2) (hne : L.Nonempty) (hh : h ∉ L) :
    onPlaneChamberCount L h = 2 * (L.image (fun l => meet l h)).card := by
  induction L using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a L ha ih =>
    have hah : a ≠ h := fun heq => hh (heq ▸ Finset.mem_insert_self a L)
    have hhL : h ∉ L := fun hm => hh (Finset.mem_insert_of_mem hm)
    by_cases hL : L.Nonempty
    · by_cases hm : meet a h ∈ L.image (fun l => meet l h)
      · rw [onPlaneChamberCount_insert_old ha hah hhL hm, ih hL hhL, Finset.image_insert,
          Finset.insert_eq_of_mem hm]
      · rw [onPlaneChamberCount_insert_new ha hah hhL hL hm, ih hL hhL, Finset.image_insert,
          Finset.card_insert_of_notMem hm]
        ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      subst hL
      change onPlaneChamberCount {a} h = 2 * (({a} : Finset RP2).image (fun l => meet l h)).card
      rw [onPlaneChamberCount_singleton hah, Finset.image_singleton, Finset.card_singleton]

end Conjectures.Goldbach.GreenTao2013
