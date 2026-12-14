import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.ProjPlane

namespace Conjectures.Goldbach.GreenTao2013

noncomputable def repVec (p : RP2) : Vec3 :=
  (Quotient.out p).1

lemma repVec_ne_zero (p : RP2) : repVec p ≠ (0, 0, 0) :=
  (Quotient.out p).2

lemma mkRP2_repVec (p : RP2) : mkRP2 (repVec p) (repVec_ne_zero p) = p :=
  Quotient.out_eq p

lemma incident_iff_dot3_repVec (p l : RP2) :
    incident p l ↔ dot3 (repVec p) (repVec l) = 0 := by
  have hp := mkRP2_repVec p
  have hl := mkRP2_repVec l
  conv_lhs => rw [← hp, ← hl]
  exact incident_mkRP2 (repVec_ne_zero p) (repVec_ne_zero l)

lemma dot3_self_pos {v : Vec3} (hv : v ≠ (0, 0, 0)) : 0 < dot3 v v := by
  simp only [dot3]
  have h1 : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
  have h2 : 0 ≤ v.2.1 * v.2.1 := mul_self_nonneg v.2.1
  have h3 : 0 ≤ v.2.2 * v.2.2 := mul_self_nonneg v.2.2
  by_contra hle
  push Not at hle
  have hz1 : v.1 * v.1 = 0 := by linarith
  have hz2 : v.2.1 * v.2.1 = 0 := by linarith
  have hz3 : v.2.2 * v.2.2 = 0 := by linarith
  exact hv (Prod.ext (mul_self_eq_zero.mp hz1)
    (Prod.ext (mul_self_eq_zero.mp hz2) (mul_self_eq_zero.mp hz3)))

def add3 (u v : Vec3) : Vec3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

lemma dot3_add_right (u v w : Vec3) : dot3 u (add3 v w) = dot3 u v + dot3 u w := by
  simp only [dot3, add3]; ring

def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> simp [signVal]

lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal]

def Realizable (L : Finset RP2) (σ : ↥L → Bool) : Prop :=
  ∃ x : Vec3, ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) x

def OnPlaneRealizable (L : Finset RP2) (h : RP2) (σ : ↥L → Bool) : Prop :=
  ∃ x : Vec3, dot3 (repVec h) x = 0 ∧ ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) x

noncomputable def chamberCount (L : Finset RP2) : ℕ :=
  letI := Classical.decPred (Realizable L)
  (Finset.univ.filter (Realizable L)).card

noncomputable def onPlaneChamberCount (L : Finset RP2) (h : RP2) : ℕ :=
  letI := Classical.decPred (OnPlaneRealizable L h)
  (Finset.univ.filter (OnPlaneRealizable L h)).card

lemma exists_pos_perturb {L : Finset RP2} {σ : ↥L → Bool} {x v : Vec3}
    (hx : ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : ↥L, 0 < signVal (σ l) * dot3 (repVec l.1) (add3 x (smul3 ε v)) := by
  classical
  let f : ↥L → ℝ := fun l =>
    let a := signVal (σ l) * dot3 (repVec l.1) x
    let b := signVal (σ l) * dot3 (repVec l.1) v
    if b < 0 then a / (-2 * b) else 1
  have hf_pos : ∀ l : ↥L, 0 < f l := by
    intro l
    dsimp only [f]
    split_ifs with hb
    · exact div_pos (hx l) (by linarith)
    · exact one_pos
  by_cases hne : (Finset.univ : Finset ↥L).Nonempty
  · obtain ⟨l0, -, hl0⟩ := Finset.exists_min_image Finset.univ f hne
    refine ⟨f l0, hf_pos l0, ?_⟩
    intro l
    have hle : f l0 ≤ f l := hl0 l (Finset.mem_univ l)
    rw [dot3_add_right, dot3_smul_right, mul_add]
    have hmul : signVal (σ l) * (f l0 * dot3 (repVec l.1) v) =
        f l0 * (signVal (σ l) * dot3 (repVec l.1) v) := by ring
    rw [hmul]
    by_cases hb : signVal (σ l) * dot3 (repVec l.1) v < 0
    · have hfl : f l = (signVal (σ l) * dot3 (repVec l.1) x) /
          (-2 * (signVal (σ l) * dot3 (repVec l.1) v)) := by
        simp only [f, hb, ↓reduceIte]
      rw [hfl] at hle
      have h1 : f l0 * (-2 * (signVal (σ l) * dot3 (repVec l.1) v)) ≤
          signVal (σ l) * dot3 (repVec l.1) x :=
        (le_div_iff₀ (by linarith)).mp hle
      linarith [hx l]
    · push Not at hb
      have : 0 ≤ f l0 * (signVal (σ l) * dot3 (repVec l.1) v) :=
        mul_nonneg (le_of_lt (hf_pos l0)) hb
      linarith [hx l]
  · refine ⟨1, one_pos, ?_⟩
    intro l
    exact absurd ⟨l, Finset.mem_univ l⟩ hne

lemma realizable_ext_iff {L : Finset RP2} {h : RP2} (hh : h ∉ L) (σ : ↥L → Bool) :
    (Realizable (insert h L) (fun x => if hx : x.1 = h then true else σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) ∧
     Realizable (insert h L) (fun x => if hx : x.1 = h then false else σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)) ↔
    OnPlaneRealizable L h σ := by
  constructor
  · rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
    have hh1 : 0 < dot3 (repVec h) x1 := by
      have := hx1 ⟨h, Finset.mem_insert_self h L⟩
      simpa [signVal] using this
    have hh2 : dot3 (repVec h) x2 < 0 := by
      have := hx2 ⟨h, Finset.mem_insert_self h L⟩
      simp only [↓reduceDIte, signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at this
      linarith
    let a := -dot3 (repVec h) x2
    let b := dot3 (repVec h) x1
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := hh1
    refine ⟨add3 (smul3 a x1) (smul3 b x2), ?_, ?_⟩
    · rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
      dsimp [a, b]; ring
    · intro l
      have hne : l.1 ≠ h := fun heq => hh (heq ▸ l.2)
      have h1 : 0 < signVal (σ l) * dot3 (repVec l.1) x1 := by
        have := hx1 ⟨l.1, Finset.mem_insert_of_mem l.2⟩
        simpa [hne] using this
      have h2 : 0 < signVal (σ l) * dot3 (repVec l.1) x2 := by
        have := hx2 ⟨l.1, Finset.mem_insert_of_mem l.2⟩
        simpa [hne] using this
      rw [dot3_add_right, dot3_smul_right, dot3_smul_right]
      have : signVal (σ l) * (a * dot3 (repVec l.1) x1 + b * dot3 (repVec l.1) x2) =
          a * (signVal (σ l) * dot3 (repVec l.1) x1) +
          b * (signVal (σ l) * dot3 (repVec l.1) x2) := by ring
      rw [this]
      exact add_pos (mul_pos ha h1) (mul_pos hb h2)
  · rintro ⟨x0, hx0, hL⟩
    constructor
    · obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb (v := repVec h) hL
      refine ⟨add3 x0 (smul3 ε (repVec h)), ?_⟩
      intro l
      by_cases hl : l.1 = h
      · simp only [hl, ↓reduceDIte, signVal, ↓reduceIte, one_mul]
        rw [dot3_add_right, dot3_smul_right, hx0, zero_add]
        exact mul_pos hε (dot3_self_pos (repVec_ne_zero h))
      · simp only [hl, ↓reduceDIte]
        exact hpert ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
    · obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb (v := smul3 (-1) (repVec h)) hL
      refine ⟨add3 x0 (smul3 ε (smul3 (-1) (repVec h))), ?_⟩
      intro l
      by_cases hl : l.1 = h
      · simp only [hl, ↓reduceDIte, signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        rw [dot3_add_right, dot3_smul_right, dot3_smul_right, hx0, zero_add]
        have hpos := dot3_self_pos (repVec_ne_zero h)
        nlinarith
      · simp only [hl, ↓reduceDIte]
        exact hpert ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩

lemma chamberCount_insert {L : Finset RP2} {h : RP2} (hh : h ∉ L) :
    chamberCount (insert h L) = chamberCount L + onPlaneChamberCount L h := by
  classical
  unfold chamberCount onPlaneChamberCount
  let ext (σ : ↥L → Bool) (b : Bool) : ↥(insert h L) → Bool :=
    fun x => if hx : x.1 = h then b else σ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
  let rest (τ : ↥(insert h L) → Bool) : ↥L → Bool :=
    fun x => τ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  have hrest_ext : ∀ σ b, rest (ext σ b) = σ := by
    intro σ b; funext x
    have hne : x.1 ≠ h := fun heq => hh (heq ▸ x.2)
    simp [rest, ext, hne]
  have hext_rest : ∀ τ, ext (rest τ) (τ ⟨h, Finset.mem_insert_self h L⟩) = τ := by
    intro τ; funext x
    by_cases hx : x.1 = h
    · simp only [ext, hx, ↓reduceDIte]; congr 1; exact Subtype.ext hx.symm
    · simp only [ext, rest, hx, ↓reduceDIte]
  have h1_ext : ∀ σ, Realizable L σ →
      Realizable (insert h L) (ext σ true) ∨ Realizable (insert h L) (ext σ false) := by
    rintro σ ⟨x, hx⟩
    by_cases h0 : dot3 (repVec h) x = 0
    · left
      exact ((realizable_ext_iff hh σ).mpr ⟨x, h0, hx⟩).1
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · right
        refine ⟨x, fun l => ?_⟩
        by_cases hl : l.1 = h
        · simp only [ext, hl, ↓reduceDIte, signVal, Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [ext, hl, ↓reduceDIte]; exact hx ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
      · left
        refine ⟨x, fun l => ?_⟩
        by_cases hl : l.1 = h
        · simp only [ext, hl, ↓reduceDIte, signVal, ↓reduceIte, one_mul]; exact hgt
        · simp only [ext, hl, ↓reduceDIte]; exact hx ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
  have hsub : ∀ τ, Realizable (insert h L) τ → Realizable L (rest τ) := by
    rintro τ ⟨x, hx⟩
    exact ⟨x, fun l => hx ⟨l.1, Finset.mem_insert_of_mem l.2⟩⟩
  let S := @Finset.filter _ (Realizable (insert h L)) (Classical.decPred _) Finset.univ
  let R := @Finset.filter _ (Realizable L) (Classical.decPred _) Finset.univ
  let P := @Finset.filter _ (OnPlaneRealizable L h) (Classical.decPred _) Finset.univ
  have hfiber : ∀ σ : ↥L → Bool,
      (S.filter (fun τ => rest τ = σ)).card =
        (if Realizable L σ then 1 else 0) + (if OnPlaneRealizable L h σ then 1 else 0) := by
    intro σ
    have hsub_pair : S.filter (fun τ => rest τ = σ) ⊆ {ext σ true, ext σ false} := by
      intro τ hτ
      have hreq := (Finset.mem_filter.mp hτ).2
      have hτeq := hext_rest τ
      rw [hreq] at hτeq
      cases hb : τ ⟨h, Finset.mem_insert_self h L⟩
      · rw [hb] at hτeq; rw [← hτeq]; simp
      · rw [hb] at hτeq; rw [← hτeq]; simp
    have hne_tf : ext σ true ≠ ext σ false := by
      intro heq
      have := congrFun heq ⟨h, Finset.mem_insert_self h L⟩
      simp [ext] at this
    have hmem_t : ext σ true ∈ S.filter (fun τ => rest τ = σ) ↔ Realizable (insert h L) (ext σ true) := by
      simp [S, hrest_ext]
    have hmem_f : ext σ false ∈ S.filter (fun τ => rest τ = σ) ↔ Realizable (insert h L) (ext σ false) := by
      simp [S, hrest_ext]
    by_cases ht : Realizable (insert h L) (ext σ true) <;>
      by_cases hf : Realizable (insert h L) (ext σ false)
    · have hEq : S.filter (fun τ => rest τ = σ) = {ext σ true, ext σ false} := by
        ext τ; constructor
        · exact fun h => hsub_pair h
        · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact hmem_t.mpr ht
          · exact hmem_f.mpr hf
      have hR : Realizable L σ := by simpa [hrest_ext] using hsub _ ht
      have hP : OnPlaneRealizable L h σ := (realizable_ext_iff hh σ).mp ⟨ht, hf⟩
      rw [hEq, Finset.card_pair hne_tf, ite_eq_left_iff.mpr (fun hn => absurd hR hn),
        ite_eq_left_iff.mpr (fun hn => absurd hP hn)]
    · have hEq : S.filter (fun τ => rest τ = σ) = {ext σ true} := by
        ext τ; constructor
        · intro h; have := hsub_pair h
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_right (fun heq => hf (hmem_f.mp (heq ▸ h)))
        · intro h; rw [Finset.mem_singleton.mp h]; exact hmem_t.mpr ht
      have hR : Realizable L σ := by simpa [hrest_ext] using hsub _ ht
      have hP : ¬ OnPlaneRealizable L h σ := fun hp => hf ((realizable_ext_iff hh σ).mpr hp).2
      rw [hEq, Finset.card_singleton, ite_eq_left_iff.mpr (fun hn => absurd hR hn),
        ite_eq_right_iff.mpr (fun hp => absurd hp hP)]
    · have hEq : S.filter (fun τ => rest τ = σ) = {ext σ false} := by
        ext τ; constructor
        · intro h; have := hsub_pair h
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_left (fun heq => ht (hmem_t.mp (heq ▸ h)))
        · intro h; rw [Finset.mem_singleton.mp h]; exact hmem_f.mpr hf
      have hR : Realizable L σ := by simpa [hrest_ext] using hsub _ hf
      have hP : ¬ OnPlaneRealizable L h σ := fun hp => ht ((realizable_ext_iff hh σ).mpr hp).1
      rw [hEq, Finset.card_singleton, ite_eq_left_iff.mpr (fun hn => absurd hR hn),
        ite_eq_right_iff.mpr (fun hp => absurd hp hP)]
    · have hEq : S.filter (fun τ => rest τ = σ) = ∅ := by
        ext τ; simp only [Finset.notMem_empty, iff_false]
        intro h; have := hsub_pair h
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact ht (hmem_t.mp h)
        · exact hf (hmem_f.mp h)
      have hR : ¬ Realizable L σ := fun hr => (h1_ext σ hr).elim ht hf
      have hP : ¬ OnPlaneRealizable L h σ := fun hp => ht ((realizable_ext_iff hh σ).mpr hp).1
      rw [hEq, Finset.card_empty, ite_eq_right_iff.mpr (fun hr => absurd hr hR),
        ite_eq_right_iff.mpr (fun hp => absurd hp hP)]
  change S.card = R.card + P.card
  have hpart : S.card = ∑ σ ∈ (Finset.univ : Finset (↥L → Bool)), (S.filter (fun τ => rest τ = σ)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rest) (t := Finset.univ)]
    intro τ _; exact Finset.mem_univ _
  rw [hpart]
  simp_rw [hfiber, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  congr 1

lemma chamberCount_singleton (h : RP2) : chamberCount ({h} : Finset RP2) = 2 := by
  unfold chamberCount
  have h1 : ∀ σ : ↥({h} : Finset RP2) → Bool, Realizable {h} σ := by
    intro σ
    refine ⟨smul3 (signVal (σ ⟨h, Finset.mem_singleton_self h⟩)) (repVec h), ?_⟩
    intro l
    have hl : l = ⟨h, Finset.mem_singleton_self h⟩ := Subtype.ext (Finset.mem_singleton.mp l.2)
    subst hl
    rw [dot3_smul_right, ← mul_assoc]
    have hsq : signVal (σ ⟨h, Finset.mem_singleton_self h⟩) *
        signVal (σ ⟨h, Finset.mem_singleton_self h⟩) = 1 := by
      cases σ ⟨h, Finset.mem_singleton_self h⟩ <;> simp [signVal]
    rw [hsq, one_mul]
    exact dot3_self_pos (repVec_ne_zero h)
  have hEq : @Finset.filter _ (Realizable {h}) (Classical.decPred _) Finset.univ = Finset.univ := by
    ext σ; simp [h1 σ]
  rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_singleton]
  norm_num

end Conjectures.Goldbach.GreenTao2013
