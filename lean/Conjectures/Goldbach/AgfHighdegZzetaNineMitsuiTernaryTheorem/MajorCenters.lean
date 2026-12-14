import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MajorStatement
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torsion

open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine.MajorMethod

variable {K : Type} [Field K] [NumberField K]

/-- The rational frequencies of positive order at most Q. -/
def centers (K : Type) [Field K] [NumberField K] (Q : ℕ) : Finset (Fr K) :=
  (Finset.Icc 1 Q).biUnion (tors K)

lemma mem_centers {Q : ℕ} {r : Fr K} :
    r ∈ centers K Q ↔ 0 < addOrderOf r ∧ addOrderOf r ≤ Q := by
  rw [centers, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
    have hd := (mem_tors_iff_dvd hq0).mp hr
    exact ⟨Nat.pos_of_dvd_of_pos hd hq0, (Nat.le_of_dvd hq0 hd).trans hqQ⟩
  · rintro ⟨hr0, hrQ⟩
    exact ⟨addOrderOf r, Finset.mem_Icc.mpr ⟨hr0, hrQ⟩, (mem_tors_iff_dvd hr0).mpr dvd_rfl⟩

lemma zero_mem_centers (K : Type) [Field K] [NumberField K] {Q : ℕ} (hQ : 0 < Q) :
    (0 : Fr K) ∈ centers K Q := by
  rw [mem_centers, addOrderOf_zero]
  exact ⟨one_pos, hQ⟩

lemma centers_card_le (K : Type) [Field K] [NumberField K] (Q : ℕ) :
    (centers K Q).card ≤ Q ^ (deg K + 1) := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (tors K q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q ^ deg K := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
      rw [card_tors K hq0]
      exact Nat.pow_le_pow_left hqQ (deg K)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, pow_succ']

lemma center_mem_tors {P Q : ℕ} {r : Fr K} (hP : 0 < P) (hdiv : Q.factorial ∣ P)
    (hr : r ∈ centers K Q) : r ∈ tors K P := by
  obtain ⟨hr0, hrQ⟩ := mem_centers.mp hr
  exact (mem_tors_iff_dvd hP).mpr ((Nat.dvd_factorial hr0 hrQ).trans hdiv)

/-- Two distinct centers cannot share a point in their translated neighborhoods. -/
lemma centers_unique {Q X : ℕ} (hX : 0 < X) (hsep : 2 * (Q : ℝ) ^ 3 < (X : ℝ))
    {r s h k : Fr K} (hr : r ∈ centers K Q) (hs : s ∈ centers K Q)
    (hh : near Q X h) (hk : near Q X k) (he : r + h = s + k) : r = s := by
  by_contra hne
  obtain ⟨hr0, hrQ⟩ := mem_centers.mp hr
  obtain ⟨hs0, hsQ⟩ := mem_centers.mp hs
  let m := addOrderOf r * addOrderOf s
  have hm : 0 < m := Nat.mul_pos hr0 hs0
  have hmQ : (m : ℝ) ≤ (Q : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hrQ hsQ
  have hkill : m • (r - s) = 0 := by
    rw [smul_sub, addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _),
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left _ _), sub_zero]
  have heq : r - s = k - h := sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have hw : width (r - s) ≤ 2 * (Q : ℝ) / X := by
    rw [heq, mul_div_assoc, two_mul]
    exact (width_sub_le k h).trans (add_le_add hk hh)
  have hle : 1 ≤ (Q : ℝ) ^ 2 * (2 * (Q : ℝ) / X) :=
    (order_mul_width (sub_ne_zero.mpr hne) hm hkill).trans
      (mul_le_mul hmQ hw (width_nonneg _) (sq_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hle
  linarith only [hle, hsep]

/-- On a compatible finite grid the major part is an exact sum of translates. -/
lemma major_sum (f : Fr K → ℂ) {P Q X : ℕ}
    (hP : 0 < P) (hdiv : Q.factorial ∣ P) (hX : 0 < X)
    (hsep : 2 * (Q : ℝ) ^ 3 < (X : ℝ)) :
    ∑ t ∈ (tors K P).filter (major Q X), f t =
      ∑ r ∈ centers K Q, ∑ h ∈ (tors K P).filter (near Q X), f (r + h) := by
  let H := (tors K P).filter (near Q X)
  let g : Fr K × Fr K → Fr K := fun p => p.1 + p.2
  have hinj : Set.InjOn g ↑(centers K Q ×ˢ H) := by
    rintro ⟨r, h⟩ hr ⟨s, k⟩ hs he
    obtain ⟨hr, hh⟩ := Finset.mem_product.mp hr
    obtain ⟨hs, hk⟩ := Finset.mem_product.mp hs
    change r + h = s + k at he
    have hrs : r = s := centers_unique hX hsep hr hs (Finset.mem_filter.mp hh).2
      (Finset.mem_filter.mp hk).2 he
    subst s
    exact Prod.ext rfl (add_left_cancel he)
  have himg : (tors K P).filter (major Q X) = (centers K Q ×ˢ H).image g := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ht, r, hr0, hrQ, hw⟩
      have hr := mem_centers.mpr ⟨hr0, hrQ⟩
      have hh := sub_mem_tors ht (center_mem_tors hP hdiv hr)
      exact ⟨(r, t - r), Finset.mem_product.mpr ⟨hr, Finset.mem_filter.mpr ⟨hh, hw⟩⟩,
        by dsimp [g]; abel⟩
    · rintro ⟨⟨r, h⟩, hm, rfl⟩
      obtain ⟨hr, hh⟩ := Finset.mem_product.mp hm
      obtain ⟨hhP, hhQ⟩ := Finset.mem_filter.mp hh
      obtain ⟨hr0, hrQ⟩ := mem_centers.mp hr
      refine ⟨add_mem_tors (center_mem_tors hP hdiv hr) hhP, r, hr0, hrQ, ?_⟩
      change width (r + h - r) ≤ _
      rw [add_sub_cancel_left]
      exact hhQ
  rw [himg, Finset.sum_image hinj, Finset.sum_product]

lemma shifted_square_sum {P : ℕ} {r : Fr K} (hr : r ∈ tors K P)
    (f : Fr K → ℂ) {H : Finset (Fr K)} (hsub : H ⊆ tors K P) :
    ∑ h ∈ H, ‖f (r + h)‖ ^ 2 ≤ ∑ t ∈ tors K P, ‖f t‖ ^ 2 := by
  have hmem : H.image (r + ·) ⊆ tors K P := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
    exact add_mem_tors hr (hsub hh)
  calc
    _ = ∑ t ∈ H.image (r + ·), ‖f t‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmem (fun _ _ _ => sq_nonneg _)

/-- Approximation to a prime sum on the translate of a major neighborhood. -/
def model (κ : ℝ) (c : ℤ) (X : ℕ) (r h : Fr K) : ℂ :=
  (κ : ℂ) * ram r * uSum c X h

lemma model_factor (κ : ℝ) (c : ℤ) (X : ℕ) (z : 𝓞 K) (S H : Finset (Fr K)) :
    (∑ r ∈ S, ∑ h ∈ H,
      model κ c X r h ^ 2 * model κ (-2*c) X r h * wave (r + h) (-z)) =
    (κ : ℂ) ^ 3 * (∑ r ∈ S, ram r ^ 3 * wave r (-z)) *
      (∑ h ∈ H, uSum c X h ^ 2 * uSum (-2*c) X h * wave h (-z)) := by
  rw [Finset.mul_sum S, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [wave_add_left]
  unfold model
  ring

end CMGoldNine.MajorMethod
end
