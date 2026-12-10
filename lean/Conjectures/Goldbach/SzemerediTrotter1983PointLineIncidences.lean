import Mathlib

namespace SZT

noncomputable def pointSlope (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (e.2.2 - e.1.2) / (e.2.1 - e.1.1)

noncomputable def pointHeight (e : (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ) : ℝ :=
  e.1.2 + pointSlope e * (x - e.1.1)

@[simp] theorem pointHeight_left (e : (ℝ × ℝ) × (ℝ × ℝ)) :
    pointHeight e e.1.1 = e.1.2 := by
  simp [pointHeight]

theorem pointHeight_right (e : (ℝ × ℝ) × (ℝ × ℝ)) (he : e.1.1 < e.2.1) :
    pointHeight e e.2.1 = e.2.2 := by
  unfold pointHeight pointSlope
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr he.ne.symm)]
  ring

theorem point_openSegment_iff {e : (ℝ × ℝ) × (ℝ × ℝ)} {v : ℝ × ℝ}
    (he : e.1.1 < e.2.1) :
    v ∈ openSegment ℝ e.1 e.2 ↔
      e.1.1 < v.1 ∧ v.1 < e.2.1 ∧ v.2 = pointHeight e v.1 := by
  have hd : 0 < e.2.1 - e.1.1 := sub_pos.mpr he
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    have hx : a * e.1.1 + b * e.2.1 = v.1 := congrArg Prod.fst h
    have hy : a * e.1.2 + b * e.2.2 = v.2 := congrArg Prod.snd h
    have hxb : v.1 - e.1.1 = b * (e.2.1 - e.1.1) := by
      nlinarith [congrArg (fun t : ℝ => t * e.1.1) hab]
    have hxa : e.2.1 - v.1 = a * (e.2.1 - e.1.1) := by
      nlinarith [congrArg (fun t : ℝ => t * e.2.1) hab]
    have hyb : v.2 - e.1.2 = b * (e.2.2 - e.1.2) := by
      nlinarith [congrArg (fun t : ℝ => t * e.1.2) hab]
    refine ⟨sub_pos.mp (hxb ▸ mul_pos hb hd), sub_pos.mp (hxa ▸ mul_pos ha hd), ?_⟩
    unfold pointHeight pointSlope
    rw [hxb, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hd.ne.symm]
    linarith
  · rintro ⟨hx₁, hx₂, hy⟩
    let b : ℝ := (v.1 - e.1.1) / (e.2.1 - e.1.1)
    have hb : 0 < b := div_pos (sub_pos.mpr hx₁) hd
    have ha : 0 < 1 - b := by
      apply sub_pos.mpr
      apply (div_lt_one hd).2
      linarith
    refine ⟨1 - b, b, ha, hb, by ring, Prod.ext ?_ ?_⟩
    · change (1 - b) * e.1.1 + b * e.2.1 = v.1
      have h : b * (e.2.1 - e.1.1) = v.1 - e.1.1 :=
        div_mul_cancel₀ _ hd.ne.symm
      linarith only [h]
    · change (1 - b) * e.1.2 + b * e.2.2 = v.2
      have h : pointHeight e v.1 = e.1.2 + b * (e.2.2 - e.1.2) := by
        unfold pointHeight pointSlope b
        ring
      linarith only [hy, h]

end SZT

namespace SZT

private abbrev SweepPoint := ℝ × ℝ
private abbrev SweepEdge := SweepPoint × SweepPoint

private def Active (e : SweepEdge) (x : ℝ) : Prop :=
  e.1.1 < x ∧ x < e.2.1

private def ClosedDomain (e : SweepEdge) (x : ℝ) : Prop :=
  e.1.1 ≤ x ∧ x ≤ e.2.1

private theorem Active.closedDomain {e : SweepEdge} {x : ℝ} (h : Active e x) :
    ClosedDomain e x :=
  ⟨h.1.le, h.2.le⟩

private theorem height_ne {e f : SweepEdge} {x : ℝ}
    (he : Active e x) (hf : Active f x)
    (hd : Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2)) :
    pointHeight e x ≠ pointHeight f x := by
  intro hh
  exact Set.disjoint_left.mp hd
    ((point_openSegment_iff (he.1.trans he.2)).mpr ⟨he.1, he.2, rfl⟩ :
      (x, pointHeight e x) ∈ openSegment ℝ e.1 e.2)
    ((point_openSegment_iff (hf.1.trans hf.2)).mpr ⟨hf.1, hf.2, hh⟩)

private theorem height_mix (e : SweepEdge) (x y t : ℝ) :
    pointHeight e ((1 - t) * x + t * y) =
      (1 - t) * pointHeight e x + t * pointHeight e y := by
  unfold pointHeight
  ring

-- An affine combination of an interior point and a closed point is interior.
private theorem active_mix {e : SweepEdge} {x y t : ℝ}
    (hx : Active e x) (hy : ClosedDomain e y) (ht : 0 ≤ t) (ht' : t < 1) :
    Active e ((1 - t) * x + t * y) := by
  have hw := sub_pos.mpr ht'
  exact ⟨by nlinarith only [mul_pos hw (sub_pos.mpr hx.1),
    mul_nonneg ht (sub_nonneg.mpr hy.1)],
    by nlinarith only [mul_pos hw (sub_pos.mpr hx.2),
      mul_nonneg ht (sub_nonneg.mpr hy.2)]⟩

-- The height order at one interior abscissa persists on the common closed domain.
private theorem height_order {e f : SweepEdge} {x y : ℝ}
    (he : Active e x) (hf : Active f x) (hey : ClosedDomain e y) (hfy : ClosedDomain f y)
    (hd : Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2))
    (hx : pointHeight e x < pointHeight f x) :
    pointHeight e y ≤ pointHeight f y := by
  by_contra! hy
  let a := pointHeight f x - pointHeight e x
  let b := pointHeight e y - pointHeight f y
  have ha : 0 < a := sub_pos.mpr hx
  have hb : 0 < b := sub_pos.mpr hy
  have hab : 0 < a + b := by positivity
  let t := a / (a + b)
  have ht : 0 ≤ t := (div_pos ha hab).le
  have ht' : t < 1 := (div_lt_one hab).mpr (by linarith)
  have hta : t * (a + b) = a := div_mul_cancel₀ a hab.ne'
  apply height_ne (active_mix he hey ht ht') (active_mix hf hfy ht ht') hd
  rw [height_mix, height_mix]
  have hdiff :
      ((1 - t) * pointHeight f x + t * pointHeight f y) -
        ((1 - t) * pointHeight e x + t * pointHeight e y) =
      a - t * (a + b) := by
    unfold a b
    ring
  linarith only [hdiff, hta]

private theorem height_lt_of_slope {e f : SweepEdge} {x : ℝ}
    (hs : f.1 = e.1) (hx : e.1.1 < x) (hl : pointSlope e < pointSlope f) :
    pointHeight e x < pointHeight f x := by
  unfold pointHeight
  rw [hs]
  gcongr

private theorem slope_lt_of_height {e f : SweepEdge} {x : ℝ}
    (hs : f.1 = e.1) (hx : e.1.1 < x) (hl : pointHeight e x < pointHeight f x) :
    pointSlope e < pointSlope f := by
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx.le)
  unfold pointHeight at hl
  rw [hs] at hl
  linarith only [hl, hmul]

private structure SweepGap (E : Finset SweepEdge) (e f : SweepEdge) : Prop where
  lower_mem : e ∈ E
  upper_mem : f ∈ E
  same_left : f.1 = e.1
  slope_lt : pointSlope e < pointSlope f
  consecutive : ∀ g ∈ E, g.1 = e.1 → pointSlope e < pointSlope g →
    pointSlope f ≤ pointSlope g

private def InClosedGap (e f : SweepEdge) (v : SweepPoint) : Prop :=
  e.1.1 < v.1 ∧ v.1 ≤ e.2.1 ∧ v.1 ≤ f.2.1 ∧
    pointHeight e v.1 ≤ v.2 ∧ v.2 ≤ pointHeight f v.1

private structure SweepEnd (V : Finset SweepPoint) (e f : SweepEdge) (v : SweepPoint) :
    Prop where
  mem : v ∈ V
  in_gap : InClosedGap e f v
  first : ∀ w ∈ V, InClosedGap e f w → v.1 ≤ w.1

private theorem exists_gap_above (E : Finset SweepEdge) {e : SweepEdge} (he : e ∈ E)
    (h : ∃ f ∈ E, f.1 = e.1 ∧ pointSlope e < pointSlope f) :
    ∃ f, SweepGap E e f := by
  classical
  let U := E.filter (fun f => f.1 = e.1 ∧ pointSlope e < pointSlope f)
  have hU : U.Nonempty := by
    obtain ⟨f, hf, hp⟩ := h
    exact ⟨f, Finset.mem_filter.mpr ⟨hf, hp⟩⟩
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image U pointSlope hU
  have hfm := Finset.mem_filter.mp hf
  exact ⟨f, he, hfm.1, hfm.2.1, hfm.2.2,
    fun g hg hge hgt => hmin g (Finset.mem_filter.mpr ⟨hg, hge, hgt⟩)⟩

private theorem exists_sweep_end {V : Finset SweepPoint} {E : Finset SweepEdge}
    {e f : SweepEdge} (hgap : SweepGap E e f)
    (hE : ∀ g ∈ E, g.1 ∈ V ∧ g.2 ∈ V ∧ g.1.1 < g.2.1) :
    ∃ v, SweepEnd V e f v := by
  classical
  have he := hE e hgap.lower_mem
  have hf := hE f hgap.upper_mem
  let U := V.filter (InClosedGap e f)
  have hU : U.Nonempty := by
    rcases le_total e.2.1 f.2.1 with h | h
    · refine ⟨e.2, Finset.mem_filter.mpr ⟨he.2.1, he.2.2, le_rfl, h, ?_, ?_⟩⟩
      · exact (pointHeight_right e he.2.2).le
      · rw [← pointHeight_right e he.2.2]
        exact (height_lt_of_slope hgap.same_left he.2.2 hgap.slope_lt).le
    · have hleft : e.1.1 < f.2.1 := by simpa [hgap.same_left] using hf.2.2
      refine ⟨f.2, Finset.mem_filter.mpr ⟨hf.2.1, hleft, h, le_rfl, ?_, ?_⟩⟩
      · rw [← pointHeight_right f hf.2.2]
        exact (height_lt_of_slope hgap.same_left hleft hgap.slope_lt).le
      · exact (pointHeight_right f hf.2.2).ge
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image U Prod.fst hU
  exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2,
    fun w hw h => hmin w (Finset.mem_filter.mpr ⟨hw, h⟩)⟩

-- Before its first vertex a gap between consecutive outgoing edges stays empty.
private theorem gap_empty_before {V : Finset SweepPoint} {E : Finset SweepEdge}
    {e f g : SweepEdge} {b : SweepPoint} {x : ℝ}
    (hgap : SweepGap E e f) (hb : SweepEnd V e f b)
    (hE : ∀ g ∈ E, g.1 ∈ V ∧ g.2 ∈ V ∧ g.1.1 < g.2.1)
    (hV : ∀ g ∈ E, ∀ v ∈ V, v ∉ openSegment ℝ g.1 g.2)
    (hD : ∀ g ∈ E, ∀ k ∈ E, g ≠ k →
      Disjoint (openSegment ℝ g.1 g.2) (openSegment ℝ k.1 k.2))
    (hex : Active e x) (hfx : Active f x)
    (hg : g ∈ E) (hgx : Active g x) (hx : x < b.1) :
    ¬ (pointHeight e x < pointHeight g x ∧ pointHeight g x < pointHeight f x) := by
  rintro ⟨hlo, hhi⟩
  have heg : e ≠ g := by
    rintro rfl
    exact (lt_irrefl _ hlo)
  have hgf : g ≠ f := by
    rintro rfl
    exact (lt_irrefl _ hhi)
  let a := max e.1.1 g.1.1
  have hax : a < x := max_lt hex.1 hgx.1
  have hea : ClosedDomain e a := ⟨le_max_left _ _, (hax.trans hex.2).le⟩
  have hfa : ClosedDomain f a :=
    ⟨by rw [hgap.same_left]; exact le_max_left _ _, (hax.trans hfx.2).le⟩
  have hga : ClosedDomain g a := ⟨le_max_right _ _, (hax.trans hgx.2).le⟩
  have hla := height_order hex hgx hea hga (hD e hgap.lower_mem g hg heg) hlo
  have hha := height_order hgx hfx hga hfa (hD g hg f hgap.upper_mem hgf) hhi
  rcases lt_trichotomy g.1.1 e.1.1 with hleft | hsame | hright
  · have ha : a = e.1.1 := max_eq_left hleft.le
    rw [ha, pointHeight_left] at hla
    rw [ha, ← congrArg Prod.fst hgap.same_left, pointHeight_left, hgap.same_left] at hha
    exact hV g hg e.1 (hE e hgap.lower_mem).1
      ((point_openSegment_iff (hE g hg).2.2).mpr
        ⟨hleft, hex.1.trans hgx.2, le_antisymm hla hha⟩)
  · have ha : a = e.1.1 := max_eq_left hsame.le
    rw [ha, pointHeight_left, ← hsame, pointHeight_left] at hla
    rw [ha, ← congrArg Prod.fst hgap.same_left, pointHeight_left, hgap.same_left,
      ← hsame, pointHeight_left] at hha
    have hstart : g.1 = e.1 := Prod.ext hsame (le_antisymm hha hla)
    have hlow := slope_lt_of_height hstart hex.1 hlo
    have hhigh := slope_lt_of_height (hgap.same_left.trans hstart.symm) hgx.1 hhi
    exact (not_lt_of_ge (hgap.consecutive g hg hstart hlow)) hhigh
  · have ha : a = g.1.1 := max_eq_right hright.le
    rw [ha, pointHeight_left] at hla hha
    have hw : InClosedGap e f g.1 :=
      ⟨hright, (hgx.1.trans hex.2).le, (hgx.1.trans hfx.2).le, hla, hha⟩
    exact (not_lt_of_ge (hb.first g.1 (hE g hg).1 hw)) (hgx.1.trans hx)

private theorem equal_of_active_height_eq {E : Finset SweepEdge} {e f : SweepEdge} {x : ℝ}
    (hD : ∀ g ∈ E, ∀ k ∈ E, g ≠ k →
      Disjoint (openSegment ℝ g.1 g.2) (openSegment ℝ k.1 k.2))
    (he : e ∈ E) (hf : f ∈ E) (hex : Active e x) (hfx : Active f x)
    (h : pointHeight e x = pointHeight f x) : e = f := by
  by_contra hne
  exact height_ne hex hfx (hD e he f hf hne) h

private theorem slope_inj_same_left {E : Finset SweepEdge} {e f : SweepEdge}
    (hE : ∀ g ∈ E, g.1.1 < g.2.1)
    (hD : ∀ g ∈ E, ∀ k ∈ E, g ≠ k →
      Disjoint (openSegment ℝ g.1 g.2) (openSegment ℝ k.1 k.2))
    (he : e ∈ E) (hf : f ∈ E) (hs : f.1 = e.1) (hm : pointSlope e = pointSlope f) :
    e = f := by
  have hf' : e.1.1 < f.2.1 := by simpa only [hs] using hE f hf
  obtain ⟨x, hxl, hxr⟩ := exists_between (lt_min (hE e he) hf')
  refine equal_of_active_height_eq hD he hf
    ⟨hxl, hxr.trans_le (min_le_left _ _)⟩
    ⟨by simpa only [hs] using hxl, hxr.trans_le (min_le_right _ _)⟩ ?_
  unfold pointHeight
  rw [hs, hm]

-- Distinct first-hit gaps at the same vertex can be separated by their upper heights.
private theorem first_hit_unique {V : Finset SweepPoint} {E : Finset SweepEdge}
    {e f g k : SweepEdge} {b : SweepPoint}
    (hef : SweepGap E e f) (hgk : SweepGap E g k)
    (hbef : SweepEnd V e f b) (hbgk : SweepEnd V g k b)
    (hE : ∀ q ∈ E, q.1 ∈ V ∧ q.2 ∈ V ∧ q.1.1 < q.2.1)
    (hV : ∀ q ∈ E, ∀ v ∈ V, v ∉ openSegment ℝ q.1 q.2)
    (hD : ∀ q ∈ E, ∀ r ∈ E, q ≠ r →
      Disjoint (openSegment ℝ q.1 q.2) (openSegment ℝ r.1 r.2))
    (hsame : (pointHeight f b.1 = b.2) ↔ (pointHeight k b.1 = b.2)) :
    e = g := by
  rcases hbef.in_gap with ⟨hbe, hber, hbfr, hbel, hbfu⟩
  rcases hbgk.in_gap with ⟨hbg, hbgr, hbkr, hbgl, hbku⟩
  obtain ⟨x, hxl, hxr⟩ := exists_between (max_lt hbe hbg)
  have hex : Active e x := ⟨(le_max_left _ _).trans_lt hxl, hxr.trans_le hber⟩
  have hfx : Active f x := ⟨by rw [hef.same_left]; exact hex.1, hxr.trans_le hbfr⟩
  have hgx : Active g x := ⟨(le_max_right _ _).trans_lt hxl, hxr.trans_le hbgr⟩
  have hkx : Active k x := ⟨by rw [hgk.same_left]; exact hgx.1, hxr.trans_le hbkr⟩
  have hef_b := height_lt_of_slope hef.same_left hbe hef.slope_lt
  have hgk_b := height_lt_of_slope hgk.same_left hbg hgk.slope_lt
  have hfg : pointHeight e x < pointHeight g x → pointHeight f b.1 ≤ pointHeight g b.1 := by
    intro h
    have hfxg : pointHeight f x ≤ pointHeight g x :=
      le_of_not_gt fun h' => gap_empty_before hef hbef hE hV hD hex hfx
        hgk.lower_mem hgx hxr ⟨h, h'⟩
    by_cases hne : f = g
    · rw [hne]
    have hstrict : pointHeight f x < pointHeight g x :=
      lt_of_le_of_ne hfxg (height_ne hfx hgx (hD f hef.upper_mem g hgk.lower_mem hne))
    exact height_order hfx hgx ⟨(hfx.1.trans hxr).le, hbfr⟩ ⟨hbg.le, hbgr⟩
      (hD f hef.upper_mem g hgk.lower_mem hne) hstrict
  have hke : pointHeight g x < pointHeight e x → pointHeight k b.1 ≤ pointHeight e b.1 := by
    intro h
    have hkxe : pointHeight k x ≤ pointHeight e x :=
      le_of_not_gt fun h' => gap_empty_before hgk hbgk hE hV hD hgx hkx
        hef.lower_mem hex hxr ⟨h, h'⟩
    by_cases hne : k = e
    · rw [hne]
    have hstrict : pointHeight k x < pointHeight e x :=
      lt_of_le_of_ne hkxe (height_ne hkx hex (hD k hgk.upper_mem e hef.lower_mem hne))
    exact height_order hkx hex ⟨(hkx.1.trans hxr).le, hbkr⟩ ⟨hbe.le, hber⟩
      (hD k hgk.upper_mem e hef.lower_mem hne) hstrict
  apply equal_of_active_height_eq hD hef.lower_mem hgk.lower_mem hex hgx
  rcases lt_trichotomy (pointHeight e x) (pointHeight g x) with hl | hl | hl
  · have hh := hfg hl
    by_cases hhf : pointHeight f b.1 = b.2
    · have hhk := hsame.mp hhf
      linarith only [hh, hgk_b, hhf, hhk]
    · exact False.elim (hhf (le_antisymm (hh.trans hbgl) hbfu))
  · exact hl
  · have hh := hke hl
    by_cases hhk : pointHeight k b.1 = b.2
    · have hhf := hsame.mpr hhk
      linarith only [hh, hef_b, hhf, hhk]
    · exact False.elim (hhk (le_antisymm (hh.trans hbel) hbku))

-- Each vertex receives one top outgoing edge and at most two first-hit gaps.
private theorem noncrossing_sweep (V : Finset SweepPoint) (E : Finset SweepEdge)
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1)
    (hV : ∀ e ∈ E, ∀ v ∈ V, v ∉ openSegment ℝ e.1 e.2)
    (hD : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2)) :
    E.card ≤ 3 * V.card := by
  classical
  let above (e : SweepEdge) := ∃ f ∈ E, f.1 = e.1 ∧ pointSlope e < pointSlope f
  let upper (e : E) (h : above e) := (exists_gap_above E e.property h).choose
  have upper_spec (e : E) (h : above e) : SweepGap E e (upper e h) :=
    (exists_gap_above E e.property h).choose_spec
  let hit (e : E) (h : above e) := (exists_sweep_end (upper_spec e h) hE).choose
  have hit_spec (e : E) (h : above e) : SweepEnd V e (upper e h) (hit e h) :=
    (exists_sweep_end (upper_spec e h) hE).choose_spec
  let label (e : E) (h : above e) : Fin 3 :=
    if pointHeight (upper e h) (hit e h).1 = (hit e h).2 then 1 else 2
  let charge (e : E) : V × Fin 3 :=
    if h : above e then (⟨hit e h, (hit_spec e h).mem⟩, label e h)
    else (⟨e.1.1, (hE e e.property).1⟩, 0)
  have label_ne (e : E) (h : above e) : label e h ≠ 0 := by
    unfold label
    split <;> decide
  have hinj : Function.Injective charge := by
    intro e g h
    apply Subtype.ext
    by_cases he : above e
    · by_cases hg : above g
      · have hh := congrArg Prod.fst h
        have hl := congrArg Prod.snd h
        simp only [charge, dite_eq_left he, dite_eq_left hg, Subtype.mk.injEq] at hh hl
        have htag :
            (pointHeight (upper e he) (hit e he).1 = (hit e he).2) ↔
              (pointHeight (upper g hg) (hit g hg).1 = (hit g hg).2) := by
          unfold label at hl
          by_cases ht₁ : pointHeight (upper e he) (hit e he).1 = (hit e he).2 <;>
            by_cases ht₂ : pointHeight (upper g hg) (hit g hg).1 = (hit g hg).2 <;>
            simp [ht₁, ht₂] at hl ⊢
        have hhg := hit_spec g hg
        rw [← hh] at hhg htag
        exact first_hit_unique (upper_spec e he) (upper_spec g hg) (hit_spec e he)
          hhg hE hV hD htag
      · have hl := congrArg Prod.snd h
        simp only [charge, dite_eq_left he, dite_eq_right hg] at hl
        exact False.elim (label_ne e he hl)
    · by_cases hg : above g
      · have hl := congrArg Prod.snd h
        simp only [charge, dite_eq_right he, dite_eq_left hg] at hl
        exact False.elim (label_ne g hg hl.symm)
      · have hl := congrArg Prod.fst h
        simp only [charge, dite_eq_right he, dite_eq_right hg, Subtype.mk.injEq] at hl
        have hf : pointSlope e = pointSlope g := by
          apply le_antisymm
          · exact le_of_not_gt fun hs => hg ⟨e, e.property, hl, hs⟩
          · exact le_of_not_gt fun hs => he ⟨g, g.property, hl.symm, hs⟩
        exact slope_inj_same_left (fun q hq => (hE q hq).2.2) hD e.property g.property
          hl.symm hf
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective charge hinj

private def sweepCoordinates (r : ℝ) : SweepPoint →ₗ[ℝ] SweepPoint where
  toFun p := (r * p.1 + p.2, p.1)
  map_add' p q := by
    apply Prod.ext
    · change r * (p.1 + q.1) + (p.2 + q.2) = (r * p.1 + p.2) + (r * q.1 + q.2)
      ring
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · change r * (a * p.1) + a * p.2 = a * (r * p.1 + p.2)
      ring
    · rfl

private theorem sweepCoordinates_injective (r : ℝ) :
    Function.Injective (sweepCoordinates r) := by
  intro p q h
  have hx : p.1 = q.1 := congrArg Prod.snd h
  have hy : r * p.1 + p.2 = r * q.1 + q.2 := congrArg Prod.fst h
  rw [hx] at hy
  exact Prod.ext hx (by linarith only [hy])

-- An edge is stored with its lexicographically earlier endpoint first.
theorem nonCrossing_bound (V : Finset SweepPoint) (E : Finset SweepEdge)
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧
      (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)))
    (hV : ∀ e ∈ E, ∀ v ∈ V, v ∉ openSegment ℝ e.1 e.2)
    (hD : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2)) :
    E.card ≤ 3 * V.card := by
  classical
  let ratio (e : SweepEdge) := (e.1.2 - e.2.2) / (e.2.1 - e.1.1)
  let R := insert 0 (E.image ratio)
  obtain ⟨M, _, hM⟩ := Finset.exists_max_image R id ⟨0, Finset.mem_insert_self _ _⟩
  let r := M + 1
  let T : SweepPoint ↪ SweepPoint := ⟨sweepCoordinates r, sweepCoordinates_injective r⟩
  let U := T.prodMap T
  have hproj (e : SweepEdge) (he : e ∈ E) : (T e.1).1 < (T e.2).1 := by
    change r * e.1.1 + e.1.2 < r * e.2.1 + e.2.2
    rcases (hE e he).2.2 with hx | ⟨hx, hy⟩
    · have hle : ratio e ≤ M := hM _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem ratio he))
      have hlt : ratio e < r := by dsimp [r]; linarith only [hle]
      have hmul := (div_lt_iff₀ (sub_pos.mpr hx)).mp hlt
      nlinarith only [hmul]
    · rw [hx]
      gcongr
  have himg (p q : SweepPoint) :
      T '' openSegment ℝ p q = openSegment ℝ (T p) (T q) :=
    image_openSegment ℝ (sweepCoordinates r).toAffineMap p q
  have h := noncrossing_sweep (V.map T) (E.map U) ?_ ?_ ?_
  · simpa using h
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    exact ⟨Finset.mem_map_of_mem T (hE e he).1, Finset.mem_map_of_mem T (hE e he).2.1,
      hproj e he⟩
  · intro e' he' v' hv' hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
    change T v ∈ openSegment ℝ (T e.1) (T e.2) at hz
    rw [← himg] at hz
    obtain ⟨w, hw, hwv⟩ := hz
    exact hV e he v hv (T.injective hwv ▸ hw)
  · intro e' he' f' hf' hne
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hf'
    change Disjoint (openSegment ℝ (T e.1) (T e.2)) (openSegment ℝ (T f.1) (T f.2))
    rw [← himg, ← himg]
    exact Set.disjoint_image_of_injective T.injective (hD e he f hf (hne ∘ congrArg U))

end SZT

namespace SZT

open scoped Classical

private def edgeKey (e : SweepEdge) : (ℝ ×ₗ ℝ) ×ₗ (ℝ ×ₗ ℝ) :=
  toLex (toLex e.1, toLex e.2)

private theorem edgeKey_injective : Function.Injective edgeKey := by
  intro e f h
  let unkey (k : (ℝ ×ₗ ℝ) ×ₗ (ℝ ×ₗ ℝ)) : SweepEdge :=
    (ofLex (ofLex k).1, ofLex (ofLex k).2)
  exact congrArg unkey h

-- The lexicographic order counts each crossing pair once.
noncomputable def pointCrossings (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    Finset (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
  (E.product E).filter fun q =>
    edgeKey q.1 < edgeKey q.2 ∧
      (openSegment ℝ q.1.1 q.1.2 ∩ openSegment ℝ q.2.1 q.2.2).Nonempty

private theorem mem_pointCrossings {E : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    {q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))} :
    q ∈ pointCrossings E ↔ q.1 ∈ E ∧ q.2 ∈ E ∧ edgeKey q.1 < edgeKey q.2 ∧
      (openSegment ℝ q.1.1 q.1.2 ∩ openSegment ℝ q.2.1 q.2.2).Nonempty := by
  simp only [pointCrossings, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, and_assoc]

theorem exists_ordered_crossings (E : Finset SweepEdge) :
    ∃ X : Finset (SweepEdge × SweepEdge), X.card = 2 * (pointCrossings E).card ∧
      ∀ q ∈ X, q.1 ∈ E ∧ q.2 ∈ E ∧ q.1 ≠ q.2 ∧
        (openSegment ℝ q.1.1 q.1.2 ∩ openSegment ℝ q.2.1 q.2.2).Nonempty := by
  let X := pointCrossings E
  let swap : (SweepEdge × SweepEdge) ↪ (SweepEdge × SweepEdge) :=
    (Equiv.prodComm SweepEdge SweepEdge).toEmbedding
  have hdis : Disjoint X (X.map swap) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hrev
    obtain ⟨p, hp, hpq⟩ := Finset.mem_map.mp hrev
    have hqp : q = (p.2, p.1) := hpq.symm
    have hltq := (mem_pointCrossings.mp hq).2.2.1
    have hltp := (mem_pointCrossings.mp hp).2.2.1
    rw [hqp] at hltq
    exact lt_asymm hltq hltp
  refine ⟨X.disjUnion (X.map swap) hdis, ?_, ?_⟩
  · rw [Finset.card_disjUnion, Finset.card_map, two_mul]
  · intro q hq
    rcases Finset.mem_disjUnion.mp hq with hq | hq
    · obtain ⟨he, hf, hlt, hnp⟩ := mem_pointCrossings.mp hq
      exact ⟨he, hf, fun h => hlt.ne (congrArg edgeKey h), hnp⟩
    · obtain ⟨p, hp, hpq⟩ := Finset.mem_map.mp hq
      have hqp : q = (p.2, p.1) := hpq.symm
      obtain ⟨he, hf, hlt, z, hze, hzf⟩ := mem_pointCrossings.mp hp
      rw [hqp]
      exact ⟨hf, he, fun h => hlt.ne (congrArg edgeKey h.symm), z, hzf, hze⟩

noncomputable def pointInduced (E : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (S : Finset (ℝ × ℝ)) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

theorem pointCrossings_filter (E : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (S : Finset (ℝ × ℝ)) :
    pointCrossings (pointInduced E S) = (pointCrossings E).filter
      (fun q => q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S) := by
  ext q
  simp only [pointInduced, Finset.mem_filter, mem_pointCrossings]
  tauto

theorem point_bound_with_crossings (V : Finset (ℝ × ℝ))
    (E : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (hB : ∀ F ⊆ E, (∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2)) →
      F.card ≤ 3 * V.card) :
    E.card ≤ 3 * V.card + (pointCrossings E).card := by
  let R := (pointCrossings E).image Prod.fst
  have hR : R ⊆ E := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    exact (mem_pointCrossings.mp hq).1
  let F := E \ R
  have hF : F ⊆ E := Finset.sdiff_subset
  have hD : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2) := by
    intro e he f hf hne
    refine Set.disjoint_left.mpr fun z hze hzf => ?_
    rcases lt_or_gt_of_ne (fun h => hne (edgeKey_injective h)) with h | h
    · exact (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr
        ⟨(e, f), mem_pointCrossings.mpr ⟨hF he, hF hf, h, z, hze, hzf⟩, rfl⟩)
    · exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_image.mpr
        ⟨(f, e), mem_pointCrossings.mpr ⟨hF hf, hF he, h, z, hzf, hze⟩, rfl⟩)
  have hsum : F.card + R.card = E.card := Finset.card_sdiff_add_card_eq_card hR
  have hbound := hB F hF hD
  have hRcard : R.card ≤ (pointCrossings E).card := Finset.card_image_le
  omega

theorem point_induced_bound (V : Finset (ℝ × ℝ))
    (E : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (hV : ∀ e ∈ E, ∀ v ∈ V, v ∉ openSegment ℝ e.1 e.2)
    (hE : ∀ e ∈ E, e.1.1 < e.2.1)
    (S : Finset (ℝ × ℝ)) (hS : S ⊆ V) :
    (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card ≤ 3 * S.card +
      ((pointCrossings E).filter
        (fun q => q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S)).card := by
  change (pointInduced E S).card ≤ _
  rw [← pointCrossings_filter]
  apply point_bound_with_crossings
  intro F hF hD
  have hmem : ∀ e ∈ F, e ∈ E ∧ e.1 ∈ S ∧ e.2 ∈ S :=
    fun e he => Finset.mem_filter.mp (hF he)
  exact nonCrossing_bound S F
    (fun e he => ⟨(hmem e he).2.1, (hmem e he).2.2, Or.inl (hE e (hmem e he).1)⟩)
    (fun e he v hv => hV e (hmem e he).1 v (hS hv)) hD

private theorem pointHeight_eq_of_two {e f : (ℝ × ℝ) × (ℝ × ℝ)} {s t : ℝ}
    (hst : s ≠ t) (hs : pointHeight e s = pointHeight f s)
    (ht : pointHeight e t = pointHeight f t) (x : ℝ) :
    pointHeight e x = pointHeight f x := by
  unfold pointHeight at hs ht ⊢
  have hprod : (pointSlope e - pointSlope f) * (s - t) = 0 := by
    linarith only [hs, ht]
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hst))
  rw [hm] at hs ⊢
  linarith only [hs]

private theorem height_eq_at_shared_endpoint {e f : (ℝ × ℝ) × (ℝ × ℝ)}
    {a b : ℝ × ℝ} (h : a = b)
    (ha : pointHeight e a.1 = a.2) (hb : pointHeight f b.1 = b.2) :
    pointHeight e a.1 = pointHeight f a.1 := by
  subst b
  exact ha.trans hb.symm

private theorem point_not_between_of_height {e : (ℝ × ℝ) × (ℝ × ℝ)} {v : ℝ × ℝ}
    (he : e.1.1 < e.2.1) (hn : v ∉ openSegment ℝ e.1 e.2)
    (hh : pointHeight e v.1 = v.2) :
    ¬ (e.1.1 < v.1 ∧ v.1 < e.2.1) :=
  fun h => hn ((point_openSegment_iff he).2 ⟨h.1, h.2, hh.symm⟩)

theorem point_crossing_support (V : Finset (ℝ × ℝ))
    (E : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1)
    (hV : ∀ e ∈ E, ∀ v ∈ V, v ∉ openSegment ℝ e.1 e.2)
    (q : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))
    (hq : q ∈ pointCrossings E) :
    q.1.1 ∈ V ∧ q.1.2 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2 ∈ V ∧
      ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (ℝ × ℝ)).card = 4 := by
  rcases q with ⟨e, f⟩
  rcases mem_pointCrossings.mp hq with ⟨he, hf, hlt, z, hze, hzf⟩
  have hne : e ≠ f := fun h => hlt.ne (congrArg edgeKey h)
  rcases hE e he with ⟨hel, her, hex⟩
  rcases hE f hf with ⟨hfl, hfr, hfx⟩
  rcases (point_openSegment_iff hex).1 hze with ⟨hzel, hzer, hzey⟩
  rcases (point_openSegment_iff hfx).1 hzf with ⟨hzfl, hzfr, hzfy⟩
  have hzl : pointHeight e z.1 = pointHeight f z.1 := hzey.symm.trans hzfy
  have helh := pointHeight_left e
  have herh := pointHeight_right e hex
  have hflh := pointHeight_left f
  have hfrh := pointHeight_right f hfx
  have hshare : ¬ (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) := by
    intro h
    have hs : ∃ s, s ≠ z.1 ∧ pointHeight e s = pointHeight f s := by
      rcases h with h | h | h | h
      · exact ⟨_, hzel.ne, height_eq_at_shared_endpoint h helh hflh⟩
      · exact ⟨_, hzel.ne, height_eq_at_shared_endpoint h helh hfrh⟩
      · exact ⟨_, hzer.ne.symm, height_eq_at_shared_endpoint h herh hflh⟩
      · exact ⟨_, hzer.ne.symm, height_eq_at_shared_endpoint h herh hfrh⟩
    obtain ⟨s, hs, hsy⟩ := hs
    have hh := pointHeight_eq_of_two hs hsy hzl
    have heln := point_not_between_of_height hfx (hV f hf e.1 hel)
      ((hh e.1.1).symm.trans helh)
    have hern := point_not_between_of_height hfx (hV f hf e.2 her)
      ((hh e.2.1).symm.trans herh)
    have hfln := point_not_between_of_height hex (hV e he f.1 hfl)
      ((hh f.1.1).trans hflh)
    have hfrn := point_not_between_of_height hex (hV e he f.2 hfr)
      ((hh f.2.1).trans hfrh)
    have hl : e.1.1 = f.1.1 := by
      rcases lt_trichotomy e.1.1 f.1.1 with h | h | h
      · exact False.elim (hfln ⟨h, hzfl.trans hzer⟩)
      · exact h
      · exact False.elim (heln ⟨h, hzel.trans hzfr⟩)
    have hr : e.2.1 = f.2.1 := by
      rcases lt_trichotomy e.2.1 f.2.1 with h | h | h
      · exact False.elim (hern ⟨hzfl.trans hzer, h⟩)
      · exact h
      · exact False.elim (hfrn ⟨hzel.trans hzfr, h⟩)
    have hly : e.1.2 = f.1.2 := by
      rw [← helh, ← hflh, hh, hl]
    have hry : e.2.2 = f.2.2 := by
      rw [← herh, ← hfrh, hh, hr]
    exact hne (Prod.ext (Prod.ext hl hly) (Prod.ext hr hry))
  have h₁ : e.1 ≠ e.2 := fun h => hex.ne (congrArg Prod.fst h)
  have h₂ : f.1 ≠ f.2 := fun h => hfx.ne (congrArg Prod.fst h)
  have h₃ : e.1 ≠ f.1 := fun h => hshare (Or.inl h)
  have h₄ : e.1 ≠ f.2 := fun h => hshare (Or.inr (Or.inl h))
  have h₅ : e.2 ≠ f.1 := fun h => hshare (Or.inr (Or.inr (Or.inl h)))
  have h₆ : e.2 ≠ f.2 := fun h => hshare (Or.inr (Or.inr (Or.inr h)))
  refine ⟨hel, her, hfl, hfr, ?_⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h₂]
  · simp [h₅, h₆]
  · simp [h₁, h₃, h₄]

end SZT

namespace STCrossing

open scoped BigOperators

variable {α β : Type*} [DecidableEq α]

private noncomputable def weight (p : ℝ) (V S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (V \ S).card

-- Summing over all samples containing T leaves one factor p per element of T.
private lemma sum_weight_support (p : ℝ) (V T : Finset α) (hT : T ⊆ V) :
    ∑ S ∈ V.powerset, (if T ⊆ S then weight p V S else 0) = p ^ T.card := by
  calc
    _ = ∑ S ∈ V.powerset,
        (∏ _a ∈ S, p) * ∏ a ∈ V \ S, (if a ∈ T then 0 else 1 - p) := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : T ⊆ S
      · rw [ite_eq_left h]
        have hprod : (∏ a ∈ V \ S, (if a ∈ T then 0 else 1 - p)) =
            ∏ _a ∈ V \ S, (1 - p) := by
          apply Finset.prod_congr rfl
          intro a ha
          exact ite_eq_right (fun hat => (Finset.mem_sdiff.mp ha).2 (h hat))
        simp only [hprod, weight, Finset.prod_const]
      · obtain ⟨a, haT, haS⟩ := Finset.not_subset.mp h
        have hzero : (∏ b ∈ V \ S, (if b ∈ T then 0 else 1 - p)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hT haT, haS⟩) (ite_eq_left haT)
        rw [ite_eq_right h, hzero, mul_zero]
    _ = ∏ a ∈ V, (p + if a ∈ T then 0 else 1 - p) :=
      (Finset.prod_add (fun _ => p) (fun a => if a ∈ T then 0 else 1 - p) V).symm
    _ = ∏ a ∈ V, (if a ∈ T then p else 1) := by
      apply Finset.prod_congr rfl
      intro a _
      by_cases ha : a ∈ T
      · simp [ha]
      · simp [ha]
    _ = p ^ T.card := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
      simp

private lemma weighted_card (p : ℝ) (V : Finset α) (A : Finset β)
    (support : β → Finset α) (k : ℕ)
    (hA : ∀ a ∈ A, support a ⊆ V ∧ (support a).card = k) :
    ∑ S ∈ V.powerset, weight p V S * ((A.filter (fun a => support a ⊆ S)).card : ℝ) =
      p ^ k * (A.card : ℝ) := by
  calc
    _ = ∑ S ∈ V.powerset, ∑ a ∈ A, (if support a ⊆ S then weight p V S else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = ∑ a ∈ A, ∑ S ∈ V.powerset, (if support a ⊆ S then weight p V S else 0) :=
      Finset.sum_comm
    _ = ∑ _a ∈ A, p ^ k := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [sum_weight_support p V (support a) (hA a ha).1, (hA a ha).2]
    _ = _ := by simp [mul_comm]

private lemma weighted_points (p : ℝ) (V : Finset α) :
    ∑ S ∈ V.powerset, weight p V S * (S.card : ℝ) = p * (V.card : ℝ) := by
  have h := weighted_card p V V (fun a => {a}) 1
    (fun a ha => ⟨Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a⟩)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hEq : V.filter (fun a => ({a} : Finset α) ⊆ S) = S := by
      ext a
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      exact ⟨And.right, fun ha => ⟨Finset.mem_powerset.mp hS ha, ha⟩⟩
    rw [hEq]
  · rw [pow_one]

private lemma weighted_edges (p : ℝ) (V : Finset α) (E : Finset (α × α))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∑ S ∈ V.powerset, weight p V S *
      ((E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card : ℝ) = p ^ 2 * (E.card : ℝ) := by
  have h := weighted_card p V E (fun e => {e.1, e.2}) 2 (by
    intro e he
    obtain ⟨h1, h2, hne⟩ := hE e he
    simp [Finset.insert_subset_iff, h1, h2, hne])
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using h

private lemma weighted_pairs (p : ℝ) (V : Finset α) (X : Finset ((α × α) × (α × α)))
    (hX : ∀ q ∈ X, q.1.1 ∈ V ∧ q.1.2 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2 ∈ V ∧
      ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset α).card = 4) :
    ∑ S ∈ V.powerset, weight p V S *
      ((X.filter (fun q => q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S)).card : ℝ) =
      p ^ 4 * (X.card : ℝ) := by
  have h := weighted_card p V X (fun q => {q.1.1, q.1.2, q.2.1, q.2.2}) 4 (by
    intro q hq
    obtain ⟨h1, h2, h3, h4, hc⟩ := hX q hq
    simp [Finset.insert_subset_iff, h1, h2, h3, h4, hc])
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using h

private lemma sampled_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (V : Finset α) (E : Finset (α × α)) (X : Finset ((α × α) × (α × α)))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (hX : ∀ q ∈ X, q.1.1 ∈ V ∧ q.1.2 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2 ∈ V ∧
      ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset α).card = 4)
    (hS : ∀ S ⊆ V, (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card ≤
      3 * S.card + (X.filter (fun q => q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S)).card) :
    p ^ 2 * (E.card : ℝ) ≤ 3 * (p * (V.card : ℝ)) + p ^ 4 * (X.card : ℝ) := by
  rw [← weighted_edges p V E hE, ← weighted_points p V, ← weighted_pairs p V X hX,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S hSV
  have h := hS S (Finset.mem_powerset.mp hSV)
  have hw : 0 ≤ weight p V S := by
    unfold weight
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hr : ((E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card : ℝ) ≤
      3 * (S.card : ℝ) +
        ((X.filter (fun q => q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S)).card : ℝ) := by
    exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left hr hw).trans_eq (by ring)

lemma cube_le (V : Finset α) (E : Finset (α × α)) (X : Finset ((α × α) × (α × α)))
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (hX : ∀ q ∈ X, q.1.1 ∈ V ∧ q.1.2 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2 ∈ V ∧
      ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset α).card = 4)
    (hS : ∀ S ⊆ V, (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card ≤
      3 * S.card + (X.filter (fun q => q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S)).card)
    (hdense : 4 * V.card ≤ E.card) :
    (E.card : ℝ) ^ 3 ≤ 64 * (V.card : ℝ) ^ 2 * (X.card : ℝ) := by
  by_cases hV : V = ∅
  · have hEmpty : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e he => by
      simpa [hV] using (hE e he).1)
    simp [hV, hEmpty]
  let n : ℝ := V.card
  let m : ℝ := E.card
  let x : ℝ := X.card
  change m ^ 3 ≤ 64 * n ^ 2 * x
  have hn : 0 < n := by
    change 0 < (V.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hV)
  have hd : 4 * n ≤ m := by
    change 4 * (V.card : ℝ) ≤ (E.card : ℝ)
    exact_mod_cast hdense
  have hm : 0 < m := by linarith
  let p := 4 * n / m
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using hd)
  have h := sampled_bound p hp0 hp1 V E X hE hX hS
  change p ^ 2 * m ≤ 3 * (p * n) + p ^ 4 * x at h
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ m ^ 4 by positivity)
  rw [add_mul] at hmul
  have hLeft : p ^ 2 * m * m ^ 4 = 16 * n ^ 2 * m ^ 3 := by
    dsimp [p]
    field_simp
    ring
  have hPoint : 3 * (p * n) * m ^ 4 = 12 * n ^ 2 * m ^ 3 := by
    dsimp [p]
    field_simp
    ring
  have hCross : p ^ 4 * x * m ^ 4 = 256 * n ^ 4 * x := by
    dsimp [p]
    field_simp
    ring
  rw [hLeft, hPoint, hCross] at hmul
  apply (mul_le_mul_iff_of_pos_left (show 0 < 4 * n ^ 2 by positivity)).mp
  linarith only [hmul]

end STCrossing

namespace STIncidences

abbrev Point := ℝ × ℝ
abbrev Edge := Point × Point

def OnLine (l p : Point) : Prop := p.2 = l.1 * p.1 + l.2

private theorem point_eq_of_x {l p q : Point} (hp : OnLine l p) (hq : OnLine l q)
    (hx : p.1 = q.1) : p = q := by
  refine Prod.ext hx ?_
  exact hp.trans (by rw [hx]; exact hq.symm)

private theorem line_eq_of_points {l k p q : Point} (hp : OnLine l p) (hq : OnLine l q)
    (hp' : OnLine k p) (hq' : OnLine k q) (hx : p.1 ≠ q.1) : l = k := by
  unfold OnLine at hp hq hp' hq'
  have h : (l.1 - k.1) * (q.1 - p.1) = 0 := by
    linear_combination hp - hq - hp' + hq'
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx.symm))
  refine Prod.ext hs ?_
  rw [hs] at hp
  linarith

private theorem intersection_eq {l k p q : Point} (hlk : l ≠ k)
    (hp : OnLine l p) (hp' : OnLine k p) (hq : OnLine l q) (hq' : OnLine k q) : p = q := by
  by_cases hx : p.1 = q.1
  · exact point_eq_of_x hp hq hx
  · exact (hlk (line_eq_of_points hp hq hp' hq' hx)).elim

private structure Consecutive (P : Finset Point) (l : Point) (e : Edge) : Prop where
  left_mem : e.1 ∈ P
  right_mem : e.2 ∈ P
  left_line : OnLine l e.1
  right_line : OnLine l e.2
  increasing : e.1.1 < e.2.1
  no_between : ∀ p ∈ P, OnLine l p → ¬ (e.1.1 < p.1 ∧ p.1 < e.2.1)

noncomputable def edges (P L : Finset Point) : Finset Edge := by
  classical
  exact (P.product P).filter fun e => ∃ l ∈ L, Consecutive P l e

private theorem mem_edges {P L : Finset Point} {e : Edge} :
    e ∈ edges P L ↔ ∃ l ∈ L, Consecutive P l e := by
  classical
  constructor
  · exact fun he => (Finset.mem_filter.mp he).2
  · rintro ⟨l, hl, he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he.left_mem, he.right_mem⟩, l, hl, he⟩

theorem edge_geometry {P L : Finset Point} {e : Edge} (he : e ∈ edges P L) :
    e.1 ∈ P ∧ e.2 ∈ P ∧ e.1.1 < e.2.1 := by
  obtain ⟨l, hl, h⟩ := mem_edges.mp he
  exact ⟨h.left_mem, h.right_mem, h.increasing⟩

private theorem x_between_of_segment {p q r : Point} (hpq : p.1 < q.1)
    (hr : r ∈ openSegment ℝ p q) : p.1 < r.1 ∧ r.1 < q.1 := by
  obtain ⟨hl, hu, _⟩ := (SZT.point_openSegment_iff (e := (p, q)) hpq).mp hr
  exact ⟨hl, hu⟩

private theorem onLine_of_segment {l p q r : Point} (hp : OnLine l p) (hq : OnLine l q)
    (hr : r ∈ openSegment ℝ p q) : OnLine l r := by
  obtain ⟨a, b, ha, hb, hab, hr⟩ := hr
  have hx : a * p.1 + b * q.1 = r.1 := congrArg Prod.fst hr
  have hy : a * p.2 + b * q.2 = r.2 := congrArg Prod.snd hr
  unfold OnLine at hp hq ⊢
  rw [← hx, ← hy, hp, hq]
  calc
    _ = l.1 * (a * p.1 + b * q.1) + (a + b) * l.2 := by ring
    _ = _ := by rw [hab, one_mul]

theorem edge_no_vertex {P L : Finset Point} {e : Edge} (he : e ∈ edges P L)
    {v : Point} (hv : v ∈ P) : v ∉ openSegment ℝ e.1 e.2 := by
  obtain ⟨l, hl, h⟩ := mem_edges.mp he
  intro hs
  exact h.no_between v hv (onLine_of_segment h.left_line h.right_line hs)
    (x_between_of_segment h.increasing hs)

private def HasNext (P : Finset Point) (a : Point × Point) : Prop :=
  ∃ q ∈ P, OnLine a.2 q ∧ a.1.1 < q.1

private theorem exists_consecutive {P : Finset Point} {a : Point × Point}
    (hp : a.1 ∈ P) (hl : OnLine a.2 a.1) (h : HasNext P a) :
    ∃ q, Consecutive P a.2 (a.1, q) := by
  classical
  let s := P.filter fun q => OnLine a.2 q ∧ a.1.1 < q.1
  have hs : s.Nonempty := by
    obtain ⟨q, hq, hline, hx⟩ := h
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hline, hx⟩⟩
  obtain ⟨q, hq, hmin⟩ := s.exists_min_image Prod.fst hs
  obtain ⟨hmem, hline, hx⟩ := Finset.mem_filter.mp hq
  refine ⟨q, hp, hmem, hl, hline, hx, ?_⟩
  intro r hr hrl hxr
  exact (not_lt_of_ge (hmin r (Finset.mem_filter.mpr ⟨hr, hrl, hxr.1⟩))) hxr.2

theorem incidence_le {P L : Finset Point} : (letI := Classical.propDecidable;
    ((P.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card ≤
      (edges P L).card + L.card) := by
  classical
  let I := (P.product L).filter (fun a => OnLine a.2 a.1)
  change I.card ≤ (edges P L).card + L.card
  -- An incidence with a successor determines an edge. Each line has at most one last incidence.
  let next (a : Point × Point) := Classical.epsilon fun q => Consecutive P a.2 (a.1, q)
  have hn : ∀ a ∈ I.filter (HasNext P), Consecutive P a.2 (a.1, next a) := by
    intro a ha
    obtain ⟨ha, hnext⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha, hline⟩ := Finset.mem_filter.mp ha
    exact Classical.epsilon_spec (exists_consecutive (Finset.mem_product.mp ha).1 hline hnext)
  have hcontinue : (I.filter (HasNext P)).card ≤ (edges P L).card := by
    apply Finset.card_le_card_of_injOn (fun a => (a.1, next a))
    · intro a ha
      have he := hn a ha
      have haL := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      exact mem_edges.mpr ⟨a.2, haL, he⟩
    · intro a ha b hb hab
      have ⟨hx, hq⟩ : a.1 = b.1 ∧ next a = next b := Prod.mk.inj hab
      refine Prod.ext hx ?_
      have hna := hn a ha
      have hnb := hn b hb
      have hbl : OnLine b.2 a.1 := hx ▸ hnb.left_line
      have hbr : OnLine b.2 (next a) := hq ▸ hnb.right_line
      exact line_eq_of_points hna.left_line hna.right_line hbl hbr (ne_of_lt hna.increasing)
  have hterminal : (I.filter (fun a => ¬ HasNext P a)).card ≤ L.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro a ha
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    · intro a ha b hb hab
      obtain ⟨ha, hna⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hnb⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha, hal⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hbl⟩ := Finset.mem_filter.mp hb
      have hbl' : OnLine a.2 b.1 := hab ▸ hbl
      refine Prod.ext (point_eq_of_x hal hbl' ?_) hab
      apply le_antisymm
      · exact le_of_not_gt fun hx => hnb ⟨a.1, (Finset.mem_product.mp ha).1, hab ▸ hal, hx⟩
      · exact le_of_not_gt fun hx => hna ⟨b.1, (Finset.mem_product.mp hb).1, hbl', hx⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := I) (p := HasNext P)
  omega

private theorem consecutive_eq_of_crossing {P : Finset Point} {l : Point} {e f : Edge}
    (he : Consecutive P l e) (hf : Consecutive P l f) {p : Point}
    (hpe : p ∈ openSegment ℝ e.1 e.2) (hpf : p ∈ openSegment ℝ f.1 f.2) : e = f := by
  have hxe := x_between_of_segment he.increasing hpe
  have hxf := x_between_of_segment hf.increasing hpf
  apply Prod.ext
  · apply point_eq_of_x he.left_line hf.left_line
    apply le_antisymm
    · exact le_of_not_gt fun h => hf.no_between e.1 he.left_mem he.left_line
        ⟨h, hxe.1.trans hxf.2⟩
    · exact le_of_not_gt fun h => he.no_between f.1 hf.left_mem hf.left_line
        ⟨h, hxf.1.trans hxe.2⟩
  · apply point_eq_of_x he.right_line hf.right_line
    apply le_antisymm
    · exact le_of_not_gt fun h => he.no_between f.2 hf.right_mem hf.right_line
        ⟨hxe.1.trans hxf.2, h⟩
    · exact le_of_not_gt fun h => hf.no_between e.2 he.right_mem he.right_line
        ⟨hxf.1.trans hxe.2, h⟩

theorem crossing_card_le {P L : Finset Point} {X : Finset (Edge × Edge)}
    (hX : ∀ c ∈ X, c.1 ∈ edges P L ∧ c.2 ∈ edges P L ∧ c.1 ≠ c.2 ∧
      (openSegment ℝ c.1.1 c.1.2 ∩ openSegment ℝ c.2.1 c.2.2).Nonempty) :
    X.card ≤ L.card ^ 2 := by
  classical
  let line (e : Edge) : Point := Classical.epsilon fun l => l ∈ L ∧ Consecutive P l e
  have hline : ∀ e ∈ edges P L, line e ∈ L ∧ Consecutive P (line e) e := by
    intro e he
    exact Classical.epsilon_spec (mem_edges.mp he)
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun c => (line c.1, line c.2))
  · intro c hc
    obtain ⟨he, hf, _, _⟩ := hX c hc
    exact Finset.mem_product.mpr ⟨(hline _ he).1, (hline _ hf).1⟩
  · intro c hc d hd hcd
    obtain ⟨hc₁, hc₂, hcne, p, hpc₁, hpc₂⟩ := hX c hc
    obtain ⟨hd₁, hd₂, _, q, hqd₁, hqd₂⟩ := hX d hd
    have h₁ : line c.1 = line d.1 := congrArg Prod.fst hcd
    have h₂ : line c.2 = line d.2 := congrArg Prod.snd hcd
    have hcl := (hline _ hc₁).2
    have hcr := (hline _ hc₂).2
    have hdl : Consecutive P (line c.1) d.1 := h₁ ▸ (hline _ hd₁).2
    have hdr : Consecutive P (line c.2) d.2 := h₂ ▸ (hline _ hd₂).2
    have hne : line c.1 ≠ line c.2 := by
      intro h
      have hcr' : Consecutive P (line c.1) c.2 := h ▸ hcr
      exact hcne (consecutive_eq_of_crossing hcl hcr' hpc₁ hpc₂)
    have hpq : p = q := intersection_eq hne
      (onLine_of_segment hcl.left_line hcl.right_line hpc₁)
      (onLine_of_segment hcr.left_line hcr.right_line hpc₂)
      (onLine_of_segment hdl.left_line hdl.right_line hqd₁)
      (onLine_of_segment hdr.left_line hdr.right_line hqd₂)
    subst q
    exact Prod.ext (consecutive_eq_of_crossing hcl hdl hpc₁ hqd₁)
      (consecutive_eq_of_crossing hcr hdr hpc₂ hqd₂)

end STIncidences

namespace STIncidences

private theorem rpow_two_thirds_cube {r : ℝ} (hr : 0 ≤ r) :
    (r ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = r ^ (2 : ℕ) := by
  calc
    _ = (r ^ ((2 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ = r ^ (((2 : ℝ) / 3) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hr _ _).symm
    _ = r ^ ((2 : ℕ) : ℝ) := by norm_num
    _ = _ := Real.rpow_natCast _ _

theorem incidence_real_bound {i v l e c : ℝ} (hv : 0 ≤ v) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hi : i ≤ e + l) (hc : 2 * c ≤ l ^ (2 : ℕ))
    (hlarge : 4 * v ≤ e → e ^ (3 : ℕ) ≤ 64 * v ^ (2 : ℕ) * c) :
    i ≤ 4 * (v ^ ((2 : ℝ) / 3) * l ^ ((2 : ℝ) / 3) + v + l) := by
  let t := v ^ ((2 : ℝ) / 3) * l ^ ((2 : ℝ) / 3)
  have ht : 0 ≤ t := mul_nonneg (Real.rpow_nonneg hv _) (Real.rpow_nonneg hl _)
  change i ≤ 4 * (t + v + l)
  by_cases h : 4 * v ≤ e
  · have hcub : e ^ (3 : ℕ) ≤ (4 * t) ^ (3 : ℕ) := by
      calc
        _ ≤ 64 * v ^ (2 : ℕ) * c := hlarge h
        _ ≤ 64 * v ^ (2 : ℕ) * l ^ (2 : ℕ) := by
          have hc' : c ≤ l ^ (2 : ℕ) := by linarith only [hc, sq_nonneg l]
          gcongr
        _ = _ := by
          dsimp [t]
          simp only [mul_pow, rpow_two_thirds_cube hv, rpow_two_thirds_cube hl]
          ring
    have ht4 : 0 ≤ 4 * t := by positivity
    have hb := (pow_le_pow_iff_left₀ he ht4 (by decide)).mp hcub
    linarith
  · linarith

end STIncidences

theorem Conjectures.Goldbach.SzemerediTrotter1983PointLineIncidences : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ P L : Finset (ℝ × ℝ),
    (((P.product L).filter (fun pl => pl.1.2 = pl.2.1 * pl.1.1 + pl.2.2)).card : ℝ) ≤
      C * (((P.card : ℝ) ^ ((2 : ℝ) / 3)) * ((L.card : ℝ) ^ ((2 : ℝ) / 3)) +
        (P.card : ℝ) + (L.card : ℝ))) := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro P L
  let E := STIncidences.edges P L
  let X := SZT.pointCrossings E
  have hE : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ e.1.1 < e.2.1 :=
    fun _ he => STIncidences.edge_geometry he
  have hV : ∀ e ∈ E, ∀ v ∈ P, v ∉ openSegment ℝ e.1 e.2 :=
    fun _ he _ hv => STIncidences.edge_no_vertex he hv
  have hI := STIncidences.incidence_le (P := P) (L := L)
  have hX : 2 * X.card ≤ L.card ^ 2 := by
    obtain ⟨Y, hY, hmem⟩ := SZT.exists_ordered_crossings E
    rw [← hY]
    exact STIncidences.crossing_card_le hmem
  apply STIncidences.incidence_real_bound
    (e := (E.card : ℝ)) (c := (X.card : ℝ)) (by positivity) (by positivity) (by positivity)
  · exact_mod_cast hI
  · exact_mod_cast hX
  · intro hdense
    exact STCrossing.cube_le P E X
      (fun e he => ⟨(hE e he).1, (hE e he).2.1,
        fun h => (hE e he).2.2.ne (congrArg Prod.fst h)⟩)
      (SZT.point_crossing_support P E hE hV)
      (SZT.point_induced_bound P E hV (fun e he => (hE e he).2.2))
      (by exact_mod_cast hdense)
