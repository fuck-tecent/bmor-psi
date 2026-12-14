import Mathlib

namespace Conjectures.Goldbach.GreenTao2013

abbrev Vec3 := ℝ × ℝ × ℝ

def smul3 (c : ℝ) (v : Vec3) : Vec3 :=
  (c * v.1, c * v.2.1, c * v.2.2)

def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def det3 (u v w : Vec3) : ℝ :=
  dot3 (cross3 u v) w

lemma smul3_one (v : Vec3) : smul3 1 v = v := by
  ext <;> simp [smul3]

lemma smul3_smul3 (a b : ℝ) (v : Vec3) : smul3 a (smul3 b v) = smul3 (a * b) v := by
  simp only [smul3]; ext <;> ring

lemma dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_smul_left (c : ℝ) (u v : Vec3) : dot3 (smul3 c u) v = c * dot3 u v := by
  simp only [dot3, smul3]; ring

lemma dot3_smul_right (c : ℝ) (u v : Vec3) : dot3 u (smul3 c v) = c * dot3 u v := by
  simp only [dot3, smul3]; ring

lemma cross3_antisymm (u v : Vec3) : cross3 u v = smul3 (-1) (cross3 v u) := by
  simp only [cross3, smul3]; ext <;> ring

lemma cross3_smul_left (c : ℝ) (u v : Vec3) : cross3 (smul3 c u) v = smul3 c (cross3 u v) := by
  simp only [cross3, smul3]; ext <;> ring

lemma cross3_smul_right (c : ℝ) (u v : Vec3) : cross3 u (smul3 c v) = smul3 c (cross3 u v) := by
  simp only [cross3, smul3]; ext <;> ring

lemma dot3_cross3_left (u v : Vec3) : dot3 u (cross3 u v) = 0 := by
  simp only [dot3, cross3]; ring

lemma dot3_cross3_right (u v : Vec3) : dot3 v (cross3 u v) = 0 := by
  simp only [dot3, cross3]; ring

lemma cross3_cross3_eq (u v w : Vec3) :
    cross3 (cross3 u v) (cross3 u w) = smul3 (det3 u v w) u := by
  simp only [cross3, det3, dot3, smul3]; ext <;> ring

lemma det3_cyclic (u v w : Vec3) : det3 u v w = det3 v w u := by
  simp only [det3, dot3, cross3]; ring

lemma det3_swap12 (u v w : Vec3) : det3 u v w = -det3 v u w := by
  simp only [det3, dot3, cross3]; ring

lemma cross3_eq_zero_iff {u v : Vec3} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0)) :
    cross3 u v = (0, 0, 0) ↔ ∃ c : ℝ, c ≠ 0 ∧ v = smul3 c u := by
  constructor
  · intro h
    have h1 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 := congrArg Prod.fst h
    have h2 : u.2.2 * v.1 - u.1 * v.2.2 = 0 := congrArg (fun p => p.2.1) h
    have h3 : u.1 * v.2.1 - u.2.1 * v.1 = 0 := congrArg (fun p => p.2.2) h
    by_cases hx : u.1 ≠ 0
    · refine ⟨v.1 / u.1, ?_, ?_⟩
      · intro hc
        have hv1 : v.1 = 0 := (div_eq_zero_iff.mp hc).resolve_right hx
        rw [hv1, mul_zero, zero_sub, neg_eq_zero] at h2
        rw [hv1, mul_zero, sub_zero] at h3
        exact hv (Prod.ext hv1 (Prod.ext
          ((mul_eq_zero.mp h3).resolve_left hx)
          ((mul_eq_zero.mp h2).resolve_left hx)))
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [smul3]; field_simp
        · simp only [smul3]; field_simp; linarith
        · simp only [smul3]; field_simp; linarith
    · push Not at hx
      by_cases hy : u.2.1 ≠ 0
      · refine ⟨v.2.1 / u.2.1, ?_, ?_⟩
        · intro hc
          have hv2 : v.2.1 = 0 := (div_eq_zero_iff.mp hc).resolve_right hy
          rw [hv2, mul_zero, sub_zero] at h1
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at h3
          exact hv (Prod.ext
            ((mul_eq_zero.mp h3).resolve_left hy)
            (Prod.ext hv2 ((mul_eq_zero.mp h1).resolve_left hy)))
        · refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [smul3, hx, mul_zero]
            rw [hx, zero_mul, zero_sub, neg_eq_zero] at h3
            exact (mul_eq_zero.mp h3).resolve_left hy
          · simp only [smul3]; field_simp
          · simp only [smul3]; field_simp; linarith
      · push Not at hy
        have hz : u.2.2 ≠ 0 := fun hz => hu (Prod.ext hx (Prod.ext hy hz))
        refine ⟨v.2.2 / u.2.2, ?_, ?_⟩
        · intro hc
          have hv3 : v.2.2 = 0 := (div_eq_zero_iff.mp hc).resolve_right hz
          rw [hx, zero_mul, sub_zero] at h2
          rw [hy, zero_mul, zero_sub, neg_eq_zero] at h1
          exact hv (Prod.ext
            ((mul_eq_zero.mp h2).resolve_left hz)
            (Prod.ext ((mul_eq_zero.mp h1).resolve_left hz) hv3))
        · refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [smul3, hx, mul_zero]
            rw [hx, zero_mul, sub_zero] at h2
            exact (mul_eq_zero.mp h2).resolve_left hz
          · simp only [smul3, hy, mul_zero]
            rw [hy, zero_mul, zero_sub, neg_eq_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left hz
          · simp only [smul3]; field_simp
  · rintro ⟨c, -, rfl⟩
    simp only [cross3, smul3]; ext <;> ring

abbrev NZVec3 := { v : Vec3 // v ≠ (0, 0, 0) }

def rp2Rel (u v : NZVec3) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ v.1 = smul3 c u.1

def rp2Setoid : Setoid NZVec3 where
  r := rp2Rel
  iseqv := {
    refl := fun u => ⟨1, one_ne_zero, (smul3_one u.1).symm⟩
    symm := by
      rintro u v ⟨c, hc, h⟩
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [h, smul3_smul3, inv_mul_cancel₀ hc, smul3_one]
    trans := by
      rintro u v w ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
      refine ⟨c2 * c1, mul_ne_zero hc2 hc1, ?_⟩
      rw [h2, h1, smul3_smul3]
  }

def RP2 : Type := Quotient rp2Setoid

noncomputable instance : DecidableEq RP2 := Classical.decEq RP2

def mkRP2 (v : Vec3) (hv : v ≠ (0, 0, 0)) : RP2 :=
  Quotient.mk rp2Setoid ⟨v, hv⟩

lemma mkRP2_eq_iff {u v : Vec3} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0)) :
    mkRP2 u hu = mkRP2 v hv ↔ ∃ c : ℝ, c ≠ 0 ∧ v = smul3 c u :=
  Quotient.eq

def incident (p l : RP2) : Prop :=
  Quotient.lift₂ (fun u v : NZVec3 => dot3 u.1 v.1 = 0)
    (by
      rintro u1 v1 u2 v2 ⟨c1, hc1, hu⟩ ⟨c2, hc2, hv⟩
      apply propext
      rw [hu, hv, dot3_smul_left, dot3_smul_right]
      simp [hc1, hc2]) p l

lemma incident_mkRP2 {u v : Vec3} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0)) :
    incident (mkRP2 u hu) (mkRP2 v hv) ↔ dot3 u v = 0 := Iff.rfl

lemma incident_comm (p l : RP2) : incident p l ↔ incident l p := by
  induction p using Quotient.ind with
  | _ u =>
    induction l using Quotient.ind with
    | _ v =>
      change dot3 u.1 v.1 = 0 ↔ dot3 v.1 u.1 = 0
      rw [dot3_comm]

lemma unit_x_ne_zero : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ (0, 0, 0) :=
  fun h => one_ne_zero (congrArg Prod.fst h)

noncomputable def join (p q : RP2) : RP2 :=
  Quotient.liftOn₂ p q
    (fun u v =>
      if h : cross3 u.1 v.1 = (0, 0, 0) then
        mkRP2 (1, 0, 0) unit_x_ne_zero
      else
        mkRP2 (cross3 u.1 v.1) h)
    (by
      rintro u1 v1 u2 v2 ⟨c1, hc1, hu⟩ ⟨c2, hc2, hv⟩
      have hcross : cross3 u2.1 v2.1 = smul3 (c1 * c2) (cross3 u1.1 v1.1) := by
        rw [hu, hv, cross3_smul_left, cross3_smul_right, smul3_smul3]
      have hc : c1 * c2 ≠ 0 := mul_ne_zero hc1 hc2
      by_cases h1 : cross3 u1.1 v1.1 = (0, 0, 0)
      · have h2 : cross3 u2.1 v2.1 = (0, 0, 0) := by
          rw [hcross, h1]; simp [smul3]
        simp [h1, h2]
      · have h2 : cross3 u2.1 v2.1 ≠ (0, 0, 0) := by
          intro hz
          apply h1
          have := congrArg (smul3 (c1 * c2)⁻¹) hz
          rw [hcross, smul3_smul3, inv_mul_cancel₀ hc, smul3_one] at this
          simpa [smul3] using this
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact (mkRP2_eq_iff h1 h2).mpr ⟨c1 * c2, hc, hcross⟩)

lemma join_mkRP2 {u v : Vec3} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0))
    (h : cross3 u v ≠ (0, 0, 0)) :
    join (mkRP2 u hu) (mkRP2 v hv) = mkRP2 (cross3 u v) h := by
  change (if h' : cross3 u v = (0, 0, 0) then _ else mkRP2 (cross3 u v) h') = _
  rw [dite_eq_right_of_eq_false (eq_false h)]

lemma cross3_ne_zero_of_ne {u v : Vec3} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0))
    (hne : mkRP2 u hu ≠ mkRP2 v hv) : cross3 u v ≠ (0, 0, 0) :=
  fun hz => hne ((mkRP2_eq_iff hu hv).mpr ((cross3_eq_zero_iff hu hv).mp hz))

lemma join_comm (p q : RP2) : join p q = join q p := by
  induction p using Quotient.ind with
  | _ u =>
    induction q using Quotient.ind with
    | _ v =>
      change (if h : cross3 u.1 v.1 = (0, 0, 0) then _ else _) =
        (if h : cross3 v.1 u.1 = (0, 0, 0) then _ else _)
      by_cases h1 : cross3 u.1 v.1 = (0, 0, 0)
      · have h2 : cross3 v.1 u.1 = (0, 0, 0) := by
          have := cross3_antisymm v.1 u.1; rw [h1] at this; simpa [smul3] using this
        simp [h1, h2]
      · have h2 : cross3 v.1 u.1 ≠ (0, 0, 0) := by
          intro hz; apply h1
          have := cross3_antisymm u.1 v.1; rw [hz] at this; simpa [smul3] using this
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        exact (mkRP2_eq_iff h1 h2).mpr ⟨-1, by norm_num, cross3_antisymm v.1 u.1⟩

lemma incident_join_left {p q : RP2} (hne : p ≠ q) : incident p (join p q) := by
  induction p using Quotient.ind with
  | _ u =>
    induction q using Quotient.ind with
    | _ v =>
      have hc : cross3 u.1 v.1 ≠ (0, 0, 0) := cross3_ne_zero_of_ne u.2 v.2 hne
      change incident (mkRP2 u.1 u.2) (join (mkRP2 u.1 u.2) (mkRP2 v.1 v.2))
      rw [join_mkRP2 u.2 v.2 hc, incident_mkRP2]
      exact dot3_cross3_left u.1 v.1

lemma incident_join_right {p q : RP2} (hne : p ≠ q) : incident q (join p q) := by
  rw [join_comm]; exact incident_join_left hne.symm

lemma join_unique {p q l : RP2} (hne : p ≠ q) (hp : incident p l) (hq : incident q l) :
    l = join p q := by
  induction p using Quotient.ind with
  | _ u =>
    induction q using Quotient.ind with
    | _ v =>
      induction l using Quotient.ind with
      | _ w =>
        have hc : cross3 u.1 v.1 ≠ (0, 0, 0) := cross3_ne_zero_of_ne u.2 v.2 hne
        change mkRP2 w.1 w.2 = join (mkRP2 u.1 u.2) (mkRP2 v.1 v.2)
        rw [join_mkRP2 u.2 v.2 hc, mkRP2_eq_iff]
        have h1 : dot3 u.1 w.1 = 0 := hp
        have h2 : dot3 v.1 w.1 = 0 := hq
        have hcw : cross3 w.1 (cross3 u.1 v.1) = (0, 0, 0) := by
          simp only [dot3] at h1 h2
          simp only [cross3]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · linear_combination u.1.1 * h2 - v.1.1 * h1
          · linear_combination u.1.2.1 * h2 - v.1.2.1 * h1
          · linear_combination u.1.2.2 * h2 - v.1.2.2 * h1
        exact (cross3_eq_zero_iff w.2 hc).mp hcw

noncomputable def meet (l1 l2 : RP2) : RP2 := join l1 l2

lemma incident_meet_left {l1 l2 : RP2} (hne : l1 ≠ l2) : incident (meet l1 l2) l1 :=
  (incident_comm _ _).mp (incident_join_left hne)

lemma incident_meet_right {l1 l2 : RP2} (hne : l1 ≠ l2) : incident (meet l1 l2) l2 :=
  (incident_comm _ _).mp (incident_join_right hne)

lemma meet_unique {l1 l2 p : RP2} (hne : l1 ≠ l2) (h1 : incident p l1) (h2 : incident p l2) :
    p = meet l1 l2 :=
  join_unique hne ((incident_comm _ _).mp h1) ((incident_comm _ _).mp h2)

def affineVec (p : ℝ × ℝ) : Vec3 := (p.1, p.2, 1)

lemma affineVec_ne_zero (p : ℝ × ℝ) : affineVec p ≠ (0, 0, 0) :=
  fun h => one_ne_zero (congrArg (fun v => v.2.2) h)

def affineToRP2 (p : ℝ × ℝ) : RP2 :=
  mkRP2 (affineVec p) (affineVec_ne_zero p)

lemma affineToRP2_injective : Function.Injective affineToRP2 := by
  intro p q h
  obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h
  have hceq : c = 1 := by
    have : (1 : ℝ) = c * 1 := congrArg (fun v => v.2.2) hc
    linarith
  have hx : q.1 = c * p.1 := congrArg Prod.fst hc
  have hy : q.2 = c * p.2 := congrArg (fun v => v.2.1) hc
  rw [hceq, one_mul] at hx hy
  exact Prod.ext hx.symm hy.symm

lemma det3_affine (p q r : ℝ × ℝ) :
    det3 (affineVec p) (affineVec q) (affineVec r) =
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := by
  simp only [det3, dot3, cross3, affineVec]; ring

lemma incident_join_affine_iff {p q : ℝ × ℝ} (hpq : p ≠ q) (r : ℝ × ℝ) :
    incident (affineToRP2 r) (join (affineToRP2 p) (affineToRP2 q)) ↔
      (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) := by
  have hne : affineToRP2 p ≠ affineToRP2 q := fun h => hpq (affineToRP2_injective h)
  have hc : cross3 (affineVec p) (affineVec q) ≠ (0, 0, 0) :=
    cross3_ne_zero_of_ne (affineVec_ne_zero p) (affineVec_ne_zero q) hne
  rw [affineToRP2, affineToRP2, affineToRP2, join_mkRP2 _ _ hc, incident_mkRP2, dot3_comm]
  change det3 (affineVec p) (affineVec q) (affineVec r) = 0 ↔ _
  rw [det3_affine, sub_eq_zero]

noncomputable def linePoints (P : Finset RP2) (l : RP2) : Finset RP2 :=
  letI := Classical.propDecidable
  P.filter (fun p => incident p l)

noncomputable def linesOf (P : Finset RP2) : Finset RP2 :=
  P.offDiag.image (fun pq => join pq.1 pq.2)

noncomputable def ordinaryLines (P : Finset RP2) : Finset RP2 :=
  (linesOf P).filter (fun l => (linePoints P l).card = 2)

theorem affine_ordinary_lines_card_eq (P : Finset (ℝ × ℝ)) :
    (letI := Classical.propDecidable;
     ((P.offDiag.image (fun pq =>
        P.filter (fun r => (pq.2.1 - pq.1.1) * (r.2 - pq.1.2) =
          (pq.2.2 - pq.1.2) * (r.1 - pq.1.1)))).filter (fun l => l.card = 2)).card) =
    (ordinaryLines (P.image affineToRP2)).card := by
  classical
  let lineOf (p q : ℝ × ℝ) : Finset (ℝ × ℝ) :=
    P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1))
  let Q : Finset RP2 := P.image affineToRP2
  have hline_img : ∀ l : RP2,
      linePoints Q l = (P.filter (fun r => incident (affineToRP2 r) l)).image affineToRP2 := by
    intro l; ext x
    simp only [linePoints, Q, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨r, hr, hx⟩, hinc⟩ => ⟨r, ⟨hr, hx ▸ hinc⟩, hx⟩,
           fun ⟨r, ⟨hr, hinc⟩, hx⟩ => ⟨⟨r, hr, hx⟩, hx ▸ hinc⟩⟩
  have hline_eq : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      P.filter (fun r => incident (affineToRP2 r) (join (affineToRP2 p) (affineToRP2 q))) =
        lineOf p q := by
    intro p _ q _ hpq; ext r
    simp only [lineOf, Finset.mem_filter, incident_join_affine_iff hpq]
  symm
  refine Finset.card_bij (fun l _ => P.filter (fun r => incident (affineToRP2 r) l)) ?_ ?_ ?_
  · intro l hl
    simp only [ordinaryLines, linesOf, Finset.mem_filter, Finset.mem_image,
      Finset.mem_offDiag] at hl
    rcases hl with ⟨⟨⟨a, b⟩, ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hab⟩, rfl⟩, hcard⟩
    have hpq : p ≠ q := fun h => hab (congrArg affineToRP2 h)
    have hcard' : (P.filter (fun r => incident (affineToRP2 r)
        (join (affineToRP2 p) (affineToRP2 q)))).card = 2 := by
      rwa [hline_img, Finset.card_image_of_injective _ affineToRP2_injective] at hcard
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag]
    exact ⟨⟨(p, q), ⟨hp, hq, hpq⟩, (hline_eq p hp q hq hpq).symm⟩, hcard'⟩
  · intro l1 hl1 l2 hl2 heq
    simp only [ordinaryLines, Finset.mem_filter] at hl1 hl2
    have hcard1 : (P.filter (fun r => incident (affineToRP2 r) l1)).card = 2 := by
      have := hl1.2
      rwa [hline_img, Finset.card_image_of_injective _ affineToRP2_injective] at this
    obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp hcard1
    have hp1 : incident (affineToRP2 p) l1 := by
      have hm : p ∈ P.filter (fun r => incident (affineToRP2 r) l1) := by
        rw [hpair]; exact Finset.mem_insert_self p {q}
      exact (Finset.mem_filter.mp hm).2
    have hq1 : incident (affineToRP2 q) l1 := by
      have hm : q ∈ P.filter (fun r => incident (affineToRP2 r) l1) := by
        rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      exact (Finset.mem_filter.mp hm).2
    have hp2 : incident (affineToRP2 p) l2 := by
      have hm : p ∈ P.filter (fun r => incident (affineToRP2 r) l2) := by
        rw [← heq, hpair]; exact Finset.mem_insert_self p {q}
      exact (Finset.mem_filter.mp hm).2
    have hq2 : incident (affineToRP2 q) l2 := by
      have hm : q ∈ P.filter (fun r => incident (affineToRP2 r) l2) := by
        rw [← heq, hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      exact (Finset.mem_filter.mp hm).2
    have hne : affineToRP2 p ≠ affineToRP2 q := fun h => hpq (affineToRP2_injective h)
    rw [join_unique hne hp1 hq1, join_unique hne hp2 hq2]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag] at hA
    rcases hA with ⟨⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩, hcard⟩
    refine ⟨join (affineToRP2 p) (affineToRP2 q), ?_, hline_eq p hp q hq hpq⟩
    simp only [ordinaryLines, linesOf, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag]
    refine ⟨⟨(affineToRP2 p, affineToRP2 q),
      ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, fun h => hpq (affineToRP2_injective h)⟩, rfl⟩, ?_⟩
    rw [hline_img, Finset.card_image_of_injective _ affineToRP2_injective, hline_eq p hp q hq hpq]
    exact hcard

theorem affine_noncollinear_to_RP2 (P : Finset (ℝ × ℝ)) (hcard : 2 ≤ P.card)
    (hnc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)) ≠ P) :
    ∀ l : RP2, linePoints (P.image affineToRP2) l ≠ P.image affineToRP2 := by
  classical
  intro l hEq
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hp_inc : incident (affineToRP2 p) l := by
    have : affineToRP2 p ∈ linePoints (P.image affineToRP2) l := by
      rw [hEq]; exact Finset.mem_image_of_mem _ hp
    exact (Finset.mem_filter.mp this).2
  have hq_inc : incident (affineToRP2 q) l := by
    have : affineToRP2 q ∈ linePoints (P.image affineToRP2) l := by
      rw [hEq]; exact Finset.mem_image_of_mem _ hq
    exact (Finset.mem_filter.mp this).2
  have hl : l = join (affineToRP2 p) (affineToRP2 q) :=
    join_unique (fun h => hpq (affineToRP2_injective h)) hp_inc hq_inc
  apply hnc p hp q hq hpq
  ext r
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hr
  have hr_mem : affineToRP2 r ∈ linePoints (P.image affineToRP2) l := by
    rw [hEq]; exact Finset.mem_image_of_mem _ hr
  have hr_inc : incident (affineToRP2 r) (join (affineToRP2 p) (affineToRP2 q)) := by
    rw [← hl]; exact (Finset.mem_filter.mp hr_mem).2
  exact (incident_join_affine_iff hpq r).mp hr_inc

end Conjectures.Goldbach.GreenTao2013
