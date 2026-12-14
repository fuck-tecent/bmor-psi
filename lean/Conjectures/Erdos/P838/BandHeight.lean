import Conjectures.Erdos.P838.BandSelect

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem band_height_le {P S T : Finset Pt} (hP : Regular P) (hSP : S ⊆ P) (hTS : T ⊆ S)
    {u v w ell : ℝ} (hu : PathWidth P S u w) (hv : PathWidth P S v w)
    (hell : 0 < ell) (hw : w < ell) {p : Pt} (hp : p ∈ S) {k : ℕ}
    (hKX : capBudget P p u v w / ell < k) (hKY : cupBudget P p u v w / ell < k)
    (hG : ∀ a ∈ S, ∀ b ∈ S, x a < x b → ell ≤ minGap P a b)
    (hT : ∀ a ∈ T, ∀ b ∈ T, x a < x b → OnBand P u v a b) :
    T.card ≤ 2^(k*k) := by
  let loX := pathX P p u - w
  let hiX := pathX P p v + w
  let loY := pathY P p u - w
  let hiY := pathY P p v + w
  let bin := fun (lo z : ℝ) => ⌊(z - lo)/ell⌋₊
  let D := fun a b => (bin loX (capCoord P a (eventTime a b)),
    bin loY (cupCoord P a (eventTime a b)))
  let C := fun a => (T.erase a).image (D a)
  let Grid := (range k) ×ˢ (range k)
  have hX : (hiX-loX)/ell < k := by
    convert hKX using 2 <;> unfold hiX loX capBudget <;> ring
  have hY : (hiY-loY)/ell < k := by
    convert hKY using 2 <;> unfold hiY loY cupBudget <;> ring
  have hs : ∀ {a b : Pt}, x a < x b → eventTime a b = time true a b ∧
      eventTime b a = time true a b := by
    intro a b hab
    simp [eventTime, hab, hab.not_gt]
  have bounds : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (loX ≤ capCoord P a (eventTime a b) ∧ capCoord P a (eventTime a b) ≤ hiX) ∧
      (loY ≤ cupCoord P a (eventTime a b) ∧ cupCoord P a (eventTime a b) ≤ hiY) := by
    intro a ha b hb hn
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · rw [(hs h).1]
      exact event_coords_window hSP hu hv hp (hTS ha) (hT a ha b hb h).2.1 (hT a ha b hb h).2.2
    · exact (hn (hP.inj (hSP (hTS ha)) (hSP (hTS hb)) h)).elim
    · rw [(hs h).2]
      have hg := hG b (hTS hb) a (hTS ha) h
      have hh := onBand_right hSP hu hv (hTS hb) (hTS ha) (hT b hb a ha h)
        (hw.trans_le (hg.trans (min_le_left _ _))) (hw.trans_le (hg.trans (min_le_right _ _)))
      exact event_coords_window hSP hu hv hp (hTS ha) hh.1 hh.2
  have bin_mem {lo hi z : ℝ} (hhi : (hi-lo)/ell < k) (hl : lo ≤ z) (hu' : z ≤ hi) :
      bin lo z ∈ range k :=
    mem_range.mpr ((Nat.floor_lt (div_nonneg (sub_nonneg.mpr hl) hell.le)).2
      ((div_le_div_of_nonneg_right (sub_le_sub_right hu' _) hell.le).trans_lt hhi))
  have hGrid : ∀ a ∈ T, C a ∈ Grid.powerset := by
    intro a ha
    apply mem_powerset.mpr
    intro cell hcell
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hcell
    obtain ⟨hba, hb⟩ := mem_erase.mp hb
    have h := bounds a ha b hb hba.symm
    exact mem_product.mpr ⟨bin_mem hX h.1.1 h.1.2, bin_mem hY h.2.1 h.2.2⟩
  have hcomp : ∀ a ∈ T, ∀ i ∈ C a, ∀ j ∈ C a,
      (i.1 ≤ j.1 ∧ i.2 ≤ j.2) ∨ (j.1 ≤ i.1 ∧ j.2 ≤ i.2) := by
    intro a ha i hi j hj
    obtain ⟨b, _, rfl⟩ := mem_image.mp hi
    obtain ⟨c, _, rfl⟩ := mem_image.mp hj
    have H : ∀ {b c}, eventTime a b ≤ eventTime a c →
        (D a b).1 ≤ (D a c).1 ∧ (D a b).2 ≤ (D a c).2 := by
      intro b c ht
      exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right
          (sub_le_sub_right (capCoord_mono (hSP (hTS ha)) ht) _) hell.le),
        Nat.floor_mono (div_le_div_of_nonneg_right
          (sub_le_sub_right (cupCoord_mono (hSP (hTS ha)) ht) _) hell.le)⟩
    exact (le_total (eventTime a b) (eventTime a c)).imp H H
  have bin_strict : ∀ {lo z z' : ℝ}, lo ≤ z → lo ≤ z' → ell ≤ z' - z → bin lo z < bin lo z' := by
    intro lo z z' hlo hlo' hdist
    refine lt_of_le_of_ne (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (by linarith) _) hell.le)) ?_
    intro heq
    exact ((le_abs_self (z'-z)).not_gt ((floor_bin_dist hell hlo hlo' heq).trans_le hdist))
  have hdiv : ∀ a ∈ T, ∀ b ∈ T, x a < x b → C a ≠ C b := by
    intro a ha b hb hab heq
    have hab' : a ≠ b := ne_of_apply_ne x hab.ne
    have hA := bounds a ha b hb hab'
    have hB := bounds b hb a ha hab'.symm
    have hG' := hG a (hTS ha) b (hTS hb) hab
    have hx : (D a b).1 < (D b a).1 := by
      apply bin_strict hA.1.1 hB.1.1
      rw [(hs hab).1, (hs hab).2, ← cap_gap_eq_coord]
      exact hG'.trans (min_le_left _ _)
    have hy : (D b a).2 < (D a b).2 := by
      apply bin_strict hB.2.1 hA.2.1
      rw [(hs hab).1, (hs hab).2, ← cup_gap_eq_coord]
      exact hG'.trans (min_le_right _ _)
    have hi : D a b ∈ C a := mem_image_of_mem _ (mem_erase.mpr ⟨hab'.symm, hb⟩)
    have hj : D b a ∈ C a := by
      rw [heq]; exact mem_image_of_mem _ (mem_erase.mpr ⟨hab', ha⟩)
    rcases hcomp a ha _ hi _ hj with h | h
    · exact hy.not_ge h.2
    · exact hx.not_ge h.1
  have hInj : Set.InjOn C T := by
    intro a ha b hb heq
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · exact (hdiv a ha b hb h heq).elim
    · exact hP.inj (hSP (hTS ha)) (hSP (hTS hb)) h
    · exact (hdiv b hb a ha h heq.symm).elim
  have hcard := card_le_card_of_injOn C hGrid hInj
  simpa [Grid] using hcard

end Erdos838
