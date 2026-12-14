import Mathlib

section CousinGaugePart

open Filter MeasureTheory BoxIntegral
open BoxIntegral.IntegrationParams

namespace LegendreFloor.Sieve
noncomputable section

private theorem interval_box_integral {I : Box Unit} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (I.lower ()) (I.upper ())) :
    BoxIntegral.HasIntegral I Henstock (fun x => g (x ())) BoxAdditiveMap.volume
      (∫ x in I.lower ()..I.upper (), g x) := by
  let e := MeasurableEquiv.funUnique Unit ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique Unit ℝ
  have hpre : e ⁻¹' Set.Ioc (I.lower ()) (I.upper ()) = (I : Set (Unit → ℝ)) := by
    ext x
    change x () ∈ Set.Ioc _ _ ↔ ∀ j : Unit, x j ∈ Set.Ioc (I.lower j) (I.upper j)
    exact ⟨fun h j => by cases j; exact h, fun h => h ()⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (I.lower_le_upper ())] at hg
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hg
  rw [hpre] at hi
  rw [intervalIntegral.integral_of_le (I.lower_le_upper ()),
    ← he.setIntegral_preimage_emb e.measurableEmbedding, hpre]
  exact hi.hasBoxIntegral Henstock rfl

private theorem length_le_diam (J : Box Unit) :
    J.upper () - J.lower () ≤ Metric.diam (Box.Icc J) := by
  calc
    _ ≤ dist (J.upper ()) (J.lower ()) := by rw [Real.dist_eq]; exact le_abs_self _
    _ ≤ dist J.upper J.lower := dist_le_pi_dist _ _ _
    _ ≤ _ := Metric.dist_le_diam_of_mem J.isCompact_Icc.isBounded J.upper_mem_Icc J.lower_mem_Icc

theorem gauge_partition {I : Box Unit} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (I.lower ()) (I.upper ()))
    (δ : ℝ → ℝ) (hδ : ∀ x, 0 < δ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : TaggedPrepartition I, π.IsPartition ∧ π.IsHenstock ∧
      (∀ J ∈ π.boxes, J.upper () - J.lower () < δ (π.tag J ())) ∧
      (∑ J ∈ π.boxes, (J.upper () - J.lower ()) * g (π.tag J ())) ≤
        (∫ x in I.lower ()..I.upper (), g x) + ε := by
  obtain ⟨r,_,hr⟩ := BoxIntegral.hasIntegral_iff.mp (interval_box_integral hg) ε hε
  let c := I.distortion
  let R : (Unit → ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨min (r c x : ℝ) (δ (x ()) / 3),
      lt_min (r c x).2 (div_pos (hδ (x ())) (show (0:ℝ) < 3 by norm_num))⟩
  obtain ⟨π,hπ,hp⟩ := Henstock.exists_memBaseSet_isPartition I (le_refl c) R
  refine ⟨π,hp,hπ.isHenstock rfl,?_,?_⟩
  · intro J hJ
    refine ((length_le_diam J).trans (hπ.isSubordinate.diam_le hJ)).trans_lt ?_
    have hm : (R (π.tag J) : ℝ) ≤ δ (π.tag J ()) / 3 := min_le_right _ _
    linarith [hδ (π.tag J ())]
  · have hr' : Henstock.MemBaseSet I c (r c) π :=
      hπ.mono I le_rfl le_rfl (r₁ := R) (fun x _ =>
        show min (r c x : ℝ) (δ (x ()) / 3) ≤ (r c x : ℝ) from min_le_left _ _)
    have hs := hr c π hr' hp
    rw [Real.dist_eq, abs_le] at hs
    have heq : BoxIntegral.integralSum (fun x : Unit → ℝ => g (x ())) BoxAdditiveMap.volume π =
        ∑ J ∈ π.boxes, (J.upper () - J.lower ()) * g (π.tag J ()) := by
      simp only [BoxIntegral.integralSum, BoxAdditiveMap.volume_apply, Fintype.prod_unique,
        smul_eq_mul]
    rw [← heq]
    linarith only [hs.2]

end
end LegendreFloor.Sieve

end CousinGaugePart

section CousinTelescopingPart

open BoxIntegral

namespace LegendreFloor.Sieve

theorem partition_telescope {I : Box Unit} {π : TaggedPrepartition I}
    (hπ : π.IsPartition) (f : ℝ → ℝ) :
    (∑ J ∈ π.boxes, (f (J.upper ()) - f (J.lower ()))) =
      f (I.upper ()) - f (I.lower ()) := by
  classical
  let g := BoxAdditiveMap.ofMapSplitAdd
    (fun J : Box Unit => f (J.upper ()) - f (J.lower ())) ⊤ (by
      intro J _ i x hx
      cases i
      simp only [Box.splitLower_def hx, Box.splitUpper_def hx, Function.update_self,
        ← WithBot.some_eq_coe, Option.elim']
      abel)
  exact g.sum_partition_boxes le_top hπ

end LegendreFloor.Sieve

end CousinTelescopingPart

section CousinPart

open Filter MeasureTheory BoxIntegral

namespace LegendreFloor.Sieve

theorem slope_integral {α : Type*} {l : Filter α} {F : α → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : ℝ, a ≤ u → u ≤ x → x ≤ v → v ≤ b → v-u < δ →
        ∀ᶠ i in l, F i v - F i u ≤ (g x + ε) * (v-u) + ε * (v-u))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, F i b - F i a ≤ (∫ x in a..b, g x) + ε := by
  rcases hab.eq_or_lt with rfl | hab
  · exact Eventually.of_forall (fun _ => by simpa using hε.le)
  let η := ε / (4 * (b-a))
  have hw : 0 < b-a := sub_pos.mpr hab
  have hη : 0 < η := by unfold η; positivity
  have herr : 2 * η * (b-a) = ε / 2 := by unfold η; field_simp; ring
  have hex (x : ℝ) : ∃ r : ℝ, 0 < r ∧
      ∀ u v : ℝ, a ≤ u → u ≤ x → x ≤ v → v ≤ b → v-u < r →
        ∀ᶠ i in l, F i v - F i u ≤ (g x + η) * (v-u) + η * (v-u) := by
    by_cases hx : x ∈ Set.Icc a b
    · exact h x hx η hη
    · exact ⟨1,one_pos,fun _ _ ha hu hv hb _ =>
        (hx ⟨ha.trans hu,hv.trans hb⟩).elim⟩
  choose δ hδ hd using hex
  let I : Box Unit := ⟨fun _ => a,fun _ => b,fun _ => hab⟩
  obtain ⟨π,hπ,hH,hs,ht⟩ := gauge_partition (I := I) hg δ hδ (half_pos hε)
  have he : ∀ᶠ i in l, ∀ J ∈ π.boxes,
      F i (J.upper ()) - F i (J.lower ()) ≤
        (J.upper () - J.lower ()) * g (π.tag J ()) +
          2 * η * (J.upper () - J.lower ()) := by
    apply (eventually_all_finset π.boxes).mpr
    intro J hJ
    obtain ⟨hu,hv⟩ := Box.le_iff_bounds.mp (π.le_of_mem' J hJ)
    obtain ⟨hl,hr⟩ := hH J hJ
    filter_upwards [hd (π.tag J ()) (J.lower ()) (J.upper ()) (hu ()) (hl ()) (hr ())
      (hv ()) (hs J hJ)] with i hi
    linarith only [hi]
  filter_upwards [he] with i hi
  have hsum := Finset.sum_le_sum hi
  rw [partition_telescope hπ (F i), Finset.sum_add_distrib, ← Finset.mul_sum,
    partition_telescope hπ (fun x => x)] at hsum
  change F i b - F i a ≤ _ + 2 * η * (b-a) at hsum
  change _ ≤ (∫ x in a..b, g x) + ε / 2 at ht
  linarith only [hsum,ht,herr]

end LegendreFloor.Sieve

end CousinPart
