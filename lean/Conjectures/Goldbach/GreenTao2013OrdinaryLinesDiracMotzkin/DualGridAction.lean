import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGridWalk

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

-- A labeled good triangle chamber (σ, a, b, c).
structure GoodTri (P : Finset RP2) where
  σ : ↥P → Bool
  a : ↥P
  b : ↥P
  c : ↥P
  hab : a ≠ b
  hbc : b ≠ c
  hca : c ≠ a
  ha : IsWall P σ a
  hb : IsWall P σ b
  hc : IsWall P σ c

lemma GoodTri.ext_walls {P : Finset RP2} {T1 T2 : GoodTri P}
    (hσ : T1.σ = T2.σ) (ha : T1.a = T2.a) (hb : T1.b = T2.b) (hc : T1.c = T2.c) :
    T1 = T2 := by
  cases T1; cases T2; simp only at hσ ha hb hc; subst hσ ha hb hc; rfl

lemma GoodTri.ext_two_walls {P : Finset RP2} {T1 T2 : GoodTri P}
    (htri : IsTriangle P T1.σ)
    (hσ : T1.σ = T2.σ) (ha : T1.a = T2.a) (hb : T1.b = T2.b) :
    T1 = T2 := by
  apply GoodTri.ext_walls hσ ha hb
  have hc2 : IsWall P T1.σ T2.c := by rw [hσ]; exact T2.hc
  rcases wall_eq_of_triangle htri T1.hab T1.hbc T1.hca T1.ha T1.hb T1.hc hc2 with h | h | h
  · exact (T2.hca (h.trans ha)).elim
  · exact (T2.hbc (hb.symm.trans h.symm)).elim
  · exact h.symm

lemma thirdOnTriple_symm {P : Finset RP2} {x y : ↥P} (hxy : x ≠ y)
    (hc1 : (linePoints P (join x.1 y.1)).card = 3)
    (hc2 : (linePoints P (join y.1 x.1)).card = 3) :
    thirdOnTriple hxy hc1 = thirdOnTriple hxy.symm hc2 := by
  have h1 := thirdOnTriple_spec hxy hc1
  have h2 := thirdOnTriple_spec hxy.symm hc2
  have hinc : incident (thirdOnTriple hxy.symm hc2).1 (join x.1 y.1) := by
    rw [join_comm]; exact h2.2.2.1
  rcases h1.2.2.2 _ hinc with heq | heq | heq
  · exact (h2.2.1 heq).elim
  · exact (h2.1 heq).elim
  · exact heq.symm

lemma thirdOnTriple_inv_left {P : Finset RP2} {x y : ↥P} (hxy : x ≠ y)
    (hc1 : (linePoints P (join x.1 y.1)).card = 3)
    (hc2 : (linePoints P (join (thirdOnTriple hxy hc1).1 x.1)).card = 3) :
    thirdOnTriple (thirdOnTriple_spec hxy hc1).1 hc2 = y := by
  have h1 := thirdOnTriple_spec hxy hc1
  have h2 := thirdOnTriple_spec h1.1 hc2
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hdx' : (thirdOnTriple hxy hc1).1 ≠ x.1 := fun h => h1.1 (Subtype.ext h)
  have hj : join (thirdOnTriple hxy hc1).1 x.1 = join x.1 y.1 :=
    (join_unique hdx' h1.2.2.1 (incident_join_left hxy')).symm
  have hy_inc : incident y.1 (join (thirdOnTriple hxy hc1).1 x.1) := by
    rw [hj]; exact incident_join_right hxy'
  rcases h2.2.2.2 y hy_inc with heq | heq | heq
  · exact (h1.2.1 heq.symm).elim
  · exact (hxy heq.symm).elim
  · exact heq.symm

lemma thirdOnTriple_inv_right {P : Finset RP2} {x y : ↥P} (hxy : x ≠ y)
    (hc1 : (linePoints P (join x.1 y.1)).card = 3)
    (hc2 : (linePoints P (join (thirdOnTriple hxy hc1).1 y.1)).card = 3) :
    thirdOnTriple (thirdOnTriple_spec hxy hc1).2.1 hc2 = x := by
  have h1 := thirdOnTriple_spec hxy hc1
  have h2 := thirdOnTriple_spec h1.2.1 hc2
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hdy' : (thirdOnTriple hxy hc1).1 ≠ y.1 := fun h => h1.2.1 (Subtype.ext h)
  have hj : join (thirdOnTriple hxy hc1).1 y.1 = join x.1 y.1 :=
    (join_unique hdy' h1.2.2.1 (incident_join_right hxy')).symm
  have hx_inc : incident x.1 (join (thirdOnTriple hxy hc1).1 y.1) := by
    rw [hj]; exact incident_join_left hxy'
  rcases h2.2.2.2 x hx_inc with heq | heq | heq
  · exact (h1.1 heq.symm).elim
  · exact (hxy heq).elim
  · exact heq.symm

-- Flip across wall c of a good triangle T = (σ, a, b, c) -> D = (flipSign σ c, a', b', c).
lemma flipC_walls {P : Finset RP2} (T : GoodTri P) (hg : IsGoodChamber P T.σ) :
    let a' := thirdOnTriple T.hbc.symm (hg.2 T.c T.b T.hbc.symm T.hc T.hb)
    let b' := thirdOnTriple T.hca (hg.2 T.c T.a T.hca T.hc T.ha)
    a' ≠ b' ∧ b' ≠ T.c ∧ T.c ≠ a' ∧
    IsWall P (flipSign T.σ T.c) a' ∧ IsWall P (flipSign T.σ T.c) b' ∧
    IsWall P (flipSign T.σ T.c) T.c := by
  obtain ⟨dab, dac, hdab_a, hdab_b, hdab_inc, _, hdac_a, hdac_c, hdac_inc, _, hdab_ne,
    hwc, hwdab, hwdac⟩ :=
    walls_of_flipSign hg T.hbc.symm T.hab.symm T.hca.symm T.hc T.hb T.ha
  have ha'_eq : thirdOnTriple T.hbc.symm (hg.2 T.c T.b T.hbc.symm T.hc T.hb) = dab := by
    rcases (thirdOnTriple_spec T.hbc.symm (hg.2 T.c T.b T.hbc.symm T.hc T.hb)).2.2.2 dab hdab_inc
      with h | h | h
    · exact (hdab_a h).elim
    · exact (hdab_b h).elim
    · exact h.symm
  have hb'_eq : thirdOnTriple T.hca (hg.2 T.c T.a T.hca T.hc T.ha) = dac := by
    rcases (thirdOnTriple_spec T.hca (hg.2 T.c T.a T.hca T.hc T.ha)).2.2.2 dac hdac_inc
      with h | h | h
    · exact (hdac_a h).elim
    · exact (hdac_c h).elim
    · exact h.symm
  dsimp only
  rw [ha'_eq, hb'_eq]
  exact ⟨hdab_ne, hdac_a, hdab_a.symm, hwdab, hwdac, hwc⟩

lemma flipA_walls {P : Finset RP2} (T : GoodTri P) (hg : IsGoodChamber P T.σ) :
    let b' := thirdOnTriple T.hca.symm (hg.2 T.a T.c T.hca.symm T.ha T.hc)
    let c' := thirdOnTriple T.hab (hg.2 T.a T.b T.hab T.ha T.hb)
    T.a ≠ b' ∧ b' ≠ c' ∧ c' ≠ T.a ∧
    IsWall P (flipSign T.σ T.a) T.a ∧ IsWall P (flipSign T.σ T.a) b' ∧
    IsWall P (flipSign T.σ T.a) c' := by
  let T' : GoodTri P := ⟨T.σ, T.b, T.c, T.a, T.hbc, T.hca, T.hab, T.hb, T.hc, T.ha⟩
  have h := flipC_walls T' hg
  exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩

lemma flipB_walls {P : Finset RP2} (T : GoodTri P) (hg : IsGoodChamber P T.σ) :
    let a' := thirdOnTriple T.hbc (hg.2 T.b T.c T.hbc T.hb T.hc)
    let c' := thirdOnTriple T.hab.symm (hg.2 T.b T.a T.hab.symm T.hb T.ha)
    a' ≠ T.b ∧ T.b ≠ c' ∧ c' ≠ a' ∧
    IsWall P (flipSign T.σ T.b) a' ∧ IsWall P (flipSign T.σ T.b) T.b ∧
    IsWall P (flipSign T.σ T.b) c' := by
  let T' : GoodTri P := ⟨T.σ, T.a, T.c, T.b, T.hca.symm, T.hbc.symm, T.hab.symm, T.ha, T.hc, T.hb⟩
  have h := flipC_walls T' hg
  exact ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

-- Step +I: U(i, j) -> U(i+1, j), preserving wall b, using 2 flips (flip c, then flip a').
noncomputable def stepI {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) : GoodTri P :=
  let hg0 := isLGood_isGood h2
  let hfc := flipC_walls T hg0
  let a' := thirdOnTriple T.hbc.symm (hg0.2 T.c T.b T.hbc.symm T.hc T.hb)
  let b' := thirdOnTriple T.hca (hg0.2 T.c T.a T.hca T.hc T.ha)
  let D : GoodTri P := ⟨flipSign T.σ T.c, a', b', T.c, hfc.1, hfc.2.1, hfc.2.2.1,
    hfc.2.2.2.1, hfc.2.2.2.2.1, hfc.2.2.2.2.2⟩
  let hg1 := isLGood_isGood (h2.2 T.c T.hc)
  let hfa := flipA_walls D hg1
  ⟨flipSign D.σ D.a, D.a,
    thirdOnTriple D.hca.symm (hg1.2 D.a D.c D.hca.symm D.ha D.hc),
    thirdOnTriple D.hab (hg1.2 D.a D.b D.hab D.ha D.hb),
    hfa.1, hfa.2.1, hfa.2.2.1, hfa.2.2.2.1, hfa.2.2.2.2.1, hfa.2.2.2.2.2⟩

lemma stepI_good {P : Finset RP2} (T : GoodTri P) {L : ℕ} (hL : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepI T (isLGood_mono (by omega) hL)).σ := by
  have h1 : IsLGood P (L + 1) (flipSign T.σ T.c) := hL.2 T.c T.hc
  exact h1.2 _ (flipC_walls T (isLGood_isGood hL)).2.2.2.1

lemma stepI_b {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) :
    (stepI T h2).b = T.b := by
  dsimp only [stepI]
  exact thirdOnTriple_inv_left T.hbc.symm _ _

-- Step +J: U(i, j) -> U(i, j+1), preserving wall a, using 2 flips (flip c, then flip b').
noncomputable def stepJ {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) : GoodTri P :=
  let hg0 := isLGood_isGood h2
  let hfc := flipC_walls T hg0
  let a' := thirdOnTriple T.hbc.symm (hg0.2 T.c T.b T.hbc.symm T.hc T.hb)
  let b' := thirdOnTriple T.hca (hg0.2 T.c T.a T.hca T.hc T.ha)
  let D : GoodTri P := ⟨flipSign T.σ T.c, a', b', T.c, hfc.1, hfc.2.1, hfc.2.2.1,
    hfc.2.2.2.1, hfc.2.2.2.2.1, hfc.2.2.2.2.2⟩
  let hg1 := isLGood_isGood (h2.2 T.c T.hc)
  let hfb := flipB_walls D hg1
  ⟨flipSign D.σ D.b,
    thirdOnTriple D.hbc (hg1.2 D.b D.c D.hbc D.hb D.hc),
    D.b,
    thirdOnTriple D.hab.symm (hg1.2 D.b D.a D.hab.symm D.hb D.ha),
    hfb.1, hfb.2.1, hfb.2.2.1, hfb.2.2.2.1, hfb.2.2.2.2.1, hfb.2.2.2.2.2⟩

lemma stepJ_good {P : Finset RP2} (T : GoodTri P) {L : ℕ} (hL : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepJ T (isLGood_mono (by omega) hL)).σ := by
  have h1 : IsLGood P (L + 1) (flipSign T.σ T.c) := hL.2 T.c T.hc
  exact h1.2 _ (flipC_walls T (isLGood_isGood hL)).2.2.2.2.1

lemma stepJ_a {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) :
    (stepJ T h2).a = T.a := by
  dsimp only [stepJ]
  exact thirdOnTriple_inv_left T.hca _ _

-- Step -I: U(i, j) -> U(i-1, j), preserving wall b, using 2 flips (flip a, then flip c').
noncomputable def stepIInv {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) : GoodTri P :=
  let hg0 := isLGood_isGood h2
  let hfa := flipA_walls T hg0
  let b' := thirdOnTriple T.hca.symm (hg0.2 T.a T.c T.hca.symm T.ha T.hc)
  let c' := thirdOnTriple T.hab (hg0.2 T.a T.b T.hab T.ha T.hb)
  let D : GoodTri P := ⟨flipSign T.σ T.a, T.a, b', c', hfa.1, hfa.2.1, hfa.2.2.1,
    hfa.2.2.2.1, hfa.2.2.2.2.1, hfa.2.2.2.2.2⟩
  let hg1 := isLGood_isGood (h2.2 T.a T.ha)
  let hfc := flipC_walls D hg1
  ⟨flipSign D.σ D.c,
    thirdOnTriple D.hbc.symm (hg1.2 D.c D.b D.hbc.symm D.hc D.hb),
    thirdOnTriple D.hca (hg1.2 D.c D.a D.hca D.hc D.ha),
    D.c,
    hfc.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2.1, hfc.2.2.2.2.1, hfc.2.2.2.2.2⟩

lemma stepIInv_good {P : Finset RP2} (T : GoodTri P) {L : ℕ} (hL : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepIInv T (isLGood_mono (by omega) hL)).σ := by
  have h1 : IsLGood P (L + 1) (flipSign T.σ T.a) := hL.2 T.a T.ha
  exact h1.2 _ (flipA_walls T (isLGood_isGood hL)).2.2.2.2.2

lemma stepIInv_b {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) :
    (stepIInv T h2).b = T.b := by
  dsimp only [stepIInv]
  exact thirdOnTriple_inv_left T.hab _ _

-- Step -J: U(i, j) -> U(i, j-1), preserving wall a, using 2 flips (flip b, then flip c').
noncomputable def stepJInv {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) : GoodTri P :=
  let hg0 := isLGood_isGood h2
  let hfb := flipB_walls T hg0
  let a' := thirdOnTriple T.hbc (hg0.2 T.b T.c T.hbc T.hb T.hc)
  let c' := thirdOnTriple T.hab.symm (hg0.2 T.b T.a T.hab.symm T.hb T.ha)
  let D : GoodTri P := ⟨flipSign T.σ T.b, a', T.b, c', hfb.1, hfb.2.1, hfb.2.2.1,
    hfb.2.2.2.1, hfb.2.2.2.2.1, hfb.2.2.2.2.2⟩
  let hg1 := isLGood_isGood (h2.2 T.b T.hb)
  let hfc := flipC_walls D hg1
  ⟨flipSign D.σ D.c,
    thirdOnTriple D.hbc.symm (hg1.2 D.c D.b D.hbc.symm D.hc D.hb),
    thirdOnTriple D.hca (hg1.2 D.c D.a D.hca D.hc D.ha),
    D.c,
    hfc.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2.1, hfc.2.2.2.2.1, hfc.2.2.2.2.2⟩

lemma stepJInv_good {P : Finset RP2} (T : GoodTri P) {L : ℕ} (hL : IsLGood P (L + 2) T.σ) :
    IsLGood P L (stepJInv T (isLGood_mono (by omega) hL)).σ := by
  have h1 : IsLGood P (L + 1) (flipSign T.σ T.b) := hL.2 T.b T.hb
  exact h1.2 _ (flipB_walls T (isLGood_isGood hL)).2.2.2.2.2

lemma stepJInv_a {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) :
    (stepJInv T h2).a = T.a := by
  dsimp only [stepJInv]
  exact thirdOnTriple_inv_left T.hab.symm _ _

-- Key algebraic relations: stepI and stepJ commute, and stepIInv/stepJInv are their inverses!
lemma stepI_c_eq_stepJ_c {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) :
    (stepI T h2).c = (stepJ T h2).c := by
  dsimp only [stepI, stepJ]
  exact thirdOnTriple_symm _ _ _

lemma stepIInv_c_eq_stepJInv_c {P : Finset RP2} (T : GoodTri P) (h2 : IsLGood P 2 T.σ) :
    (stepIInv T h2).c = (stepJInv T h2).c := by
  dsimp only [stepIInv, stepJInv]
  exact thirdOnTriple_symm _ _ _

lemma stepI_stepJ_comm {P : Finset RP2} (T : GoodTri P) (h4 : IsLGood P 4 T.σ) :
    stepJ (stepI T (isLGood_mono (by omega) h4)) (stepI_good T h4) =
    stepI (stepJ T (isLGood_mono (by omega) h4)) (stepJ_good T h4) := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h4
  set TI := stepI T h2
  set TJ := stepJ T h2
  have hTI2 : IsLGood P 2 TI.σ := stepI_good T h4
  have hTJ2 : IsLGood P 2 TJ.σ := stepJ_good T h4
  have hc_eq : TI.c = TJ.c := stepI_c_eq_stepJ_c T h2
  have hb'_eq : (stepJ TI hTI2).b = TJ.b := by
    dsimp only [stepJ, TI, stepI]
    exact thirdOnTriple_inv_left (flipC_walls T (isLGood_isGood h2)).1 _ _
  have ha'_eq : (stepI TJ hTJ2).a = TI.a := by
    dsimp only [stepI, TJ, stepJ]
    exact thirdOnTriple_inv_left (flipC_walls T (isLGood_isGood h2)).1.symm _ _
  have hσ_eq : (stepJ TI hTI2).σ = (stepI TJ hTJ2).σ := by
    have h1 : (stepJ TI hTI2).σ = flipSign (flipSign TI.σ TI.c) TJ.b := by
      rw [← hb'_eq]; rfl
    have h2' : (stepI TJ hTJ2).σ = flipSign (flipSign TJ.σ TJ.c) TI.a := by
      rw [← ha'_eq]; rfl
    rw [h1, h2', hc_eq]
    change flipSign (flipSign (flipSign (flipSign T.σ T.c) TI.a) TJ.c) TJ.b =
           flipSign (flipSign (flipSign (flipSign T.σ T.c) TJ.b) TJ.c) TI.a
    rw [flipSign_comm (flipSign (flipSign T.σ T.c) TI.a) TJ.c TJ.b,
        flipSign_comm (flipSign T.σ T.c) TI.a TJ.b,
        flipSign_comm (flipSign (flipSign T.σ T.c) TJ.b) TI.a TJ.c]
  have htri : IsTriangle P (stepJ TI hTI2).σ :=
    (isLGood_isGood (stepJ_good TI hTI2)).1
  apply GoodTri.ext_two_walls htri hσ_eq
  · rw [stepJ_a, ha'_eq]
  · rw [hb'_eq, stepI_b]

lemma stepIInv_stepI {P : Finset RP2} (T : GoodTri P) (h4 : IsLGood P 4 T.σ) :
    stepIInv (stepI T (isLGood_mono (by omega) h4)) (stepI_good T h4) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h4
  set TI := stepI T h2
  have hTI2 : IsLGood P 2 TI.σ := stepI_good T h4
  have hc'_eq : (stepIInv TI hTI2).c = T.c := by
    have hTIb : TI.b = T.b := stepI_b T h2
    have h1 := thirdOnTriple_spec T.hbc.symm ((isLGood_isGood h2).2 T.c T.b T.hbc.symm T.hc T.hb)
    have h2' := thirdOnTriple_spec TI.hab ((isLGood_isGood hTI2).2 TI.a TI.b TI.hab TI.ha TI.hb)
    have hcb' : T.c.1 ≠ T.b.1 := fun h => T.hbc.symm (Subtype.ext h)
    have hab' : TI.a.1 ≠ T.b.1 := fun h => TI.hab (Subtype.ext (by rw [hTIb]; exact h))
    have hinc_a : incident TI.a.1 (join T.c.1 T.b.1) := h1.2.2.1
    have hj : join TI.a.1 TI.b.1 = join T.c.1 T.b.1 := by
      rw [hTIb]; exact (join_unique hab' hinc_a (incident_join_right hcb')).symm
    have hinc : incident T.c.1 (join TI.a.1 TI.b.1) := by rw [hj]; exact incident_join_left hcb'
    change thirdOnTriple TI.hab ((isLGood_isGood hTI2).2 TI.a TI.b TI.hab TI.ha TI.hb) = T.c
    rcases h2'.2.2.2 T.c hinc with heq | heq | heq
    · exact (h1.1 heq.symm).elim
    · exact (T.hbc (hTIb.symm.trans heq.symm)).elim
    · exact heq.symm
  have hσ_eq : (stepIInv TI hTI2).σ = T.σ := by
    have h1 : (stepIInv TI hTI2).σ = flipSign (flipSign TI.σ TI.a) T.c := by
      rw [← hc'_eq]; rfl
    rw [h1]
    change flipSign (flipSign (flipSign (flipSign T.σ T.c) TI.a) TI.a) T.c = T.σ
    rw [flipSign_self, flipSign_self]
  have htri : IsTriangle P (stepIInv TI hTI2).σ := (isLGood_isGood (stepIInv_good TI hTI2)).1
  have hb_eq : (stepIInv TI hTI2).b = T.b := by rw [stepIInv_b, stepI_b]
  apply GoodTri.ext_walls hσ_eq _ hb_eq hc'_eq
  have ha_wall : IsWall P (stepIInv TI hTI2).σ T.a := by rw [hσ_eq]; exact T.ha
  rcases wall_eq_of_triangle htri (stepIInv TI hTI2).hab (stepIInv TI hTI2).hbc
      (stepIInv TI hTI2).hca (stepIInv TI hTI2).ha (stepIInv TI hTI2).hb
      (stepIInv TI hTI2).hc ha_wall with h | h | h
  · exact h.symm
  · exact (T.hab (h.trans hb_eq)).elim
  · exact (T.hca (hc'_eq.symm.trans h.symm)).elim

lemma stepJInv_stepJ {P : Finset RP2} (T : GoodTri P) (h4 : IsLGood P 4 T.σ) :
    stepJInv (stepJ T (isLGood_mono (by omega) h4)) (stepJ_good T h4) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h4
  set TJ := stepJ T h2
  have hTJ2 : IsLGood P 2 TJ.σ := stepJ_good T h4
  have hc'_eq : (stepJInv TJ hTJ2).c = T.c := by
    have hTJa : TJ.a = T.a := stepJ_a T h2
    have h1 := thirdOnTriple_spec T.hca ((isLGood_isGood h2).2 T.c T.a T.hca T.hc T.ha)
    have h2' := thirdOnTriple_spec TJ.hab.symm ((isLGood_isGood hTJ2).2 TJ.b TJ.a TJ.hab.symm TJ.hb TJ.ha)
    have hca' : T.c.1 ≠ T.a.1 := fun h => T.hca (Subtype.ext h)
    have hba' : TJ.b.1 ≠ T.a.1 := fun h => TJ.hab.symm (Subtype.ext (by rw [hTJa]; exact h))
    have hinc_b : incident TJ.b.1 (join T.c.1 T.a.1) := h1.2.2.1
    have hj : join TJ.b.1 TJ.a.1 = join T.c.1 T.a.1 := by
      rw [hTJa]; exact (join_unique hba' hinc_b (incident_join_right hca')).symm
    have hinc : incident T.c.1 (join TJ.b.1 TJ.a.1) := by rw [hj]; exact incident_join_left hca'
    change thirdOnTriple TJ.hab.symm ((isLGood_isGood hTJ2).2 TJ.b TJ.a TJ.hab.symm TJ.hb TJ.ha) = T.c
    rcases h2'.2.2.2 T.c hinc with heq | heq | heq
    · exact (h1.1 heq.symm).elim
    · exact (T.hca (heq.trans hTJa)).elim
    · exact heq.symm
  have hσ_eq : (stepJInv TJ hTJ2).σ = T.σ := by
    have h1 : (stepJInv TJ hTJ2).σ = flipSign (flipSign TJ.σ TJ.b) T.c := by
      rw [← hc'_eq]; rfl
    rw [h1]
    change flipSign (flipSign (flipSign (flipSign T.σ T.c) TJ.b) TJ.b) T.c = T.σ
    rw [flipSign_self, flipSign_self]
  have htri : IsTriangle P (stepJInv TJ hTJ2).σ := (isLGood_isGood (stepJInv_good TJ hTJ2)).1
  have ha_eq : (stepJInv TJ hTJ2).a = T.a := by rw [stepJInv_a, stepJ_a]
  apply GoodTri.ext_walls hσ_eq ha_eq _ hc'_eq
  have hb_wall : IsWall P (stepJInv TJ hTJ2).σ T.b := by rw [hσ_eq]; exact T.hb
  rcases wall_eq_of_triangle htri (stepJInv TJ hTJ2).hab (stepJInv TJ hTJ2).hbc
      (stepJInv TJ hTJ2).hca (stepJInv TJ hTJ2).ha (stepJInv TJ hTJ2).hb
      (stepJInv TJ hTJ2).hc hb_wall with h | h | h
  · exact (T.hab (ha_eq.symm.trans h.symm)).elim
  · exact h.symm
  · exact (T.hbc (h.trans hc'_eq)).elim

lemma stepI_stepIInv {P : Finset RP2} (T : GoodTri P) (h4 : IsLGood P 4 T.σ) :
    stepI (stepIInv T (isLGood_mono (by omega) h4)) (stepIInv_good T h4) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h4
  set T' := stepIInv T h2
  have hT'2 : IsLGood P 2 T'.σ := stepIInv_good T h4
  have ha'_eq : (stepI T' hT'2).a = T.a := by
    have hT'b : T'.b = T.b := stepIInv_b T h2
    have h1 := thirdOnTriple_spec T.hab ((isLGood_isGood h2).2 T.a T.b T.hab T.ha T.hb)
    have h2' := thirdOnTriple_spec T'.hbc.symm ((isLGood_isGood hT'2).2 T'.c T'.b T'.hbc.symm T'.hc T'.hb)
    have hab' : T.a.1 ≠ T.b.1 := fun h => T.hab (Subtype.ext h)
    have hcb' : T'.c.1 ≠ T.b.1 := fun h => T'.hbc.symm (Subtype.ext (by rw [hT'b]; exact h))
    have hj : join T'.c.1 T'.b.1 = join T.a.1 T.b.1 := by
      rw [hT'b]; exact (join_unique hcb' h1.2.2.1 (incident_join_right hab')).symm
    have hinc : incident T.a.1 (join T'.c.1 T'.b.1) := by rw [hj]; exact incident_join_left hab'
    change thirdOnTriple T'.hbc.symm ((isLGood_isGood hT'2).2 T'.c T'.b T'.hbc.symm T'.hc T'.hb) = T.a
    rcases h2'.2.2.2 T.a hinc with heq | heq | heq
    · exact (h1.1 heq.symm).elim
    · exact (T.hab (heq.trans hT'b)).elim
    · exact heq.symm
  have hσ_eq : (stepI T' hT'2).σ = T.σ := by
    have h1 : (stepI T' hT'2).σ = flipSign (flipSign T'.σ T'.c) T.a := by rw [← ha'_eq]; rfl
    rw [h1]
    change flipSign (flipSign (flipSign (flipSign T.σ T.a) T'.c) T'.c) T.a = T.σ
    rw [flipSign_self, flipSign_self]
  have htri : IsTriangle P (stepI T' hT'2).σ := (isLGood_isGood (stepI_good T' hT'2)).1
  have hb_eq : (stepI T' hT'2).b = T.b := by rw [stepI_b, stepIInv_b]
  exact GoodTri.ext_two_walls htri hσ_eq ha'_eq hb_eq

lemma stepJ_stepJInv {P : Finset RP2} (T : GoodTri P) (h4 : IsLGood P 4 T.σ) :
    stepJ (stepJInv T (isLGood_mono (by omega) h4)) (stepJInv_good T h4) = T := by
  have h2 : IsLGood P 2 T.σ := isLGood_mono (by omega) h4
  set T' := stepJInv T h2
  have hT'2 : IsLGood P 2 T'.σ := stepJInv_good T h4
  have hb'_eq : (stepJ T' hT'2).b = T.b := by
    have hT'a : T'.a = T.a := stepJInv_a T h2
    have h1 := thirdOnTriple_spec T.hab.symm ((isLGood_isGood h2).2 T.b T.a T.hab.symm T.hb T.ha)
    have h2' := thirdOnTriple_spec T'.hca ((isLGood_isGood hT'2).2 T'.c T'.a T'.hca T'.hc T'.ha)
    have hba' : T.b.1 ≠ T.a.1 := fun h => T.hab.symm (Subtype.ext h)
    have hca' : T'.c.1 ≠ T.a.1 := fun h => T'.hca (Subtype.ext (by rw [hT'a]; exact h))
    have hj : join T'.c.1 T'.a.1 = join T.b.1 T.a.1 := by
      rw [hT'a]; exact (join_unique hca' h1.2.2.1 (incident_join_right hba')).symm
    have hinc : incident T.b.1 (join T'.c.1 T'.a.1) := by rw [hj]; exact incident_join_left hba'
    change thirdOnTriple T'.hca ((isLGood_isGood hT'2).2 T'.c T'.a T'.hca T'.hc T'.ha) = T.b
    rcases h2'.2.2.2 T.b hinc with heq | heq | heq
    · exact (h1.1 heq.symm).elim
    · exact (T.hab (hT'a.symm.trans heq.symm)).elim
    · exact heq.symm
  have hσ_eq : (stepJ T' hT'2).σ = T.σ := by
    have h1 : (stepJ T' hT'2).σ = flipSign (flipSign T'.σ T'.c) T.b := by rw [← hb'_eq]; rfl
    rw [h1]
    change flipSign (flipSign (flipSign (flipSign T.σ T.b) T'.c) T'.c) T.b = T.σ
    rw [flipSign_self, flipSign_self]
  have htri : IsTriangle P (stepJ T' hT'2).σ := (isLGood_isGood (stepJ_good T' hT'2)).1
  have ha_eq : (stepJ T' hT'2).a = T.a := by rw [stepJ_a, stepJInv_a]
  exact GoodTri.ext_two_walls htri hσ_eq ha_eq hb'_eq

end Conjectures.Goldbach.GreenTao2013
