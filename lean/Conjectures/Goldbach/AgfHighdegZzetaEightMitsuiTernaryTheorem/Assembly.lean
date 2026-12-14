import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Boxes
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.BoxOrbit
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torsion
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Coordinates
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Geometry
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Generators
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Arithmetic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.MinorScale
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Singular

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MajorBounds (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.MajorMethod

/-! Bounds for replacing the three factors of a Fourier sum.
Only the first prime sum and the two model sums need square mean estimates. -/

lemma product_error {v w a b e : ℂ} {E : ℝ}
    (hv : ‖v - a‖ ≤ E) (hw : ‖w - b‖ ≤ E) (he : ‖e‖ = 1) :
    ‖v ^ 2 * w * e - a ^ 2 * b * e‖ ≤ E * (2 * ‖v‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hE := (norm_nonneg _).trans hv
  rw [← sub_mul, norm_mul, he, mul_one]
  rw [show v ^ 2 * w - a ^ 2 * b = v ^ 2 * (w - b) + (v - a) * (v + a) * b by ring]
  calc
    _ ≤ ‖v ^ 2 * (w - b)‖ + ‖(v - a) * (v + a) * b‖ := norm_add_le _ _
    _ ≤ ‖v‖ ^ 2 * E + E * (‖v‖ + ‖a‖) * ‖b‖ := by
      simp only [norm_mul, norm_pow]
      gcongr
      exact norm_add_le _ _
    _ = E * (‖v‖ ^ 2 + (‖v‖ + ‖a‖) * ‖b‖) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hE
      nlinarith only [sq_nonneg (‖v‖ - ‖b‖), sq_nonneg (‖a‖ - ‖b‖),
        sq_nonneg ‖v‖, sq_nonneg ‖a‖]

lemma sum_product_error {ι : Type} (H : Finset ι) (v w a b e : ι → ℂ) {E D : ℝ}
    (hE : 0 ≤ E)
    (hv : ∀ i ∈ H, ‖v i - a i‖ ≤ E) (hw : ∀ i ∈ H, ‖w i - b i‖ ≤ E)
    (he : ∀ i ∈ H, ‖e i‖ = 1)
    (hv2 : ∑ i ∈ H, ‖v i‖ ^ 2 ≤ D)
    (ha2 : ∑ i ∈ H, ‖a i‖ ^ 2 ≤ D)
    (hb2 : ∑ i ∈ H, ‖b i‖ ^ 2 ≤ D) :
    ‖(∑ i ∈ H, v i ^ 2 * w i * e i) - ∑ i ∈ H, a i ^ 2 * b i * e i‖ ≤
      4 * E * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ H, ‖v i ^ 2 * w i * e i - a i ^ 2 * b i * e i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ H, E * (2 * ‖v i‖ ^ 2 + ‖a i‖ ^ 2 + ‖b i‖ ^ 2) :=
      Finset.sum_le_sum fun i hi => product_error (hv i hi) (hw i hi) (he i hi)
    _ ≤ E * (4 * D) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hv2, ha2, hb2]) hE
    _ = _ := by ring

lemma sum_minor_bound {ι : Type} (H : Finset ι) (v w e : ι → ℂ) {E D : ℝ}
    (hE : 0 ≤ E)
    (hw : ∀ i ∈ H, ‖w i‖ ≤ E)
    (he : ∀ i ∈ H, ‖e i‖ = 1)
    (hv2 : ∑ i ∈ H, ‖v i‖ ^ 2 ≤ D) :
    ‖∑ i ∈ H, v i ^ 2 * w i * e i‖ ≤ E * D := by
  calc
    _ ≤ ∑ i ∈ H, ‖v i ^ 2 * w i * e i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ H, E * ‖v i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_mul, norm_pow, he i hi, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hv2 hE

lemma scaled_square_sum {ι : Type} {H T : Finset ι} (f : ι → ℂ) {a : ℂ} {κ D : ℝ}
    (hsub : H ⊆ T) (ha : ‖a‖ ≤ κ) (hf : ∑ i ∈ T, ‖f i‖ ^ 2 ≤ D) :
    ∑ i ∈ H, ‖a * f i‖ ^ 2 ≤ κ ^ 2 * D := by
  calc
    _ ≤ ∑ i ∈ H, κ ^ 2 * ‖f i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg ‖f i‖)).trans hf

variable {K : Type} [Field K] [NumberField K]

/-- Error term for removing higher prime powers. -/
def PrimePowerBound (K : Type) [Field K] [NumberField K] (c : ℤ) : Prop :=
  ∀ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ t : Fr K, ‖pSum c X t - vSum c X t‖ ≤ skipBound K B X

lemma eventually_log_ge (R : ℝ) :
    ∀ᶠ X : ℕ in atTop, R ≤ Real.log (X : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R)

lemma scale_le {A X : ℕ} (hL : 1 ≤ Real.log (X : ℝ)) :
    (scale A X : ℝ) ≤ (Real.log (X : ℝ)) ^ A :=
  Nat.floor_le (pow_nonneg (zero_le_one.trans hL) A)

lemma scale_pos {A X : ℕ} (hL : 1 ≤ Real.log (X : ℝ)) :
    0 < scale A X := by
  apply Nat.succ_le_iff.mp
  apply Nat.le_floor
  simpa only [Nat.succ_eq_add_one, zero_add, Nat.cast_one] using one_le_pow₀ (n := A) hL

lemma skip_nonneg (K : Type) [Field K] [NumberField K] (B : ℕ) {X : ℕ}
    (hL : 1 ≤ Real.log (X : ℝ)) : 0 ≤ skipBound K B X :=
  div_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hL) B)

lemma scale_separated (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, 2 * (scale A X : ℝ) ^ 3 < (X : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((A * 3 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_log_ge 1,
    eventually_ge_atTop 1] with X hX hL hpos
  have hp : (0 : ℝ) < X := by exact_mod_cast hpos
  change ‖Real.log (X : ℝ) ^ ((A * 3 : ℕ) : ℝ)‖ ≤ 1 / 4 * ‖(X : ℝ) ^ (1 : ℝ)‖ at hX
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hL) _), pow_mul] at hX
  linarith only [hX, hp, pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_le (A := A) hL) 3]

lemma scale_skip (K : Type) [Field K] [NumberField K] (A D : ℕ) {X : ℕ}
    (hL : 1 ≤ Real.log (X : ℝ)) :
    (scale A X : ℝ) ^ D * skipBound K (A * D + 4) X ≤ skipBound K 4 X := by
  have hpos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hL
  calc
    _ ≤ (Real.log (X : ℝ) ^ A) ^ D * skipBound K (A * D + 4) X :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_le hL) D) (skip_nonneg K _ hL)
    _ = _ := by
      unfold skipBound
      rw [pow_add, pow_mul]
      field_simp

lemma eventual_small_error (K : Type) [Field K] [NumberField K] (C : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 0 < P →
      10 * skipBound K 4 X *
          (C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2) <
        δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 := by
  filter_upwards [eventually_log_ge 1, eventually_log_ge (10 * C / δ + 1),
    eventually_ge_atTop 1] with X hL hlarge hX
  intro P hP
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hL' := zero_lt_one.trans_le hL
  have hcoef : 10 * C / Real.log (X : ℝ) ^ 2 < δ := by
    rw [div_lt_iff₀ (sq_pos_of_pos hL'), mul_comm δ]
    apply (div_lt_iff₀ hδ).mp
    nlinarith only [hlarge, hL]
  calc
    _ = (10 * C / Real.log (X : ℝ) ^ 2) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 := by
      unfold skipBound
      field_simp
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcoef (by positivity)) (by positivity)

lemma minor_for_primes {c : ℤ} (hm : MinorEstimate K c) (hp : PrimePowerBound K c) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ t : Fr K,
      ¬ major (scale A X) X t → ‖pSum c X t‖ ≤ 2 * skipBound K 4 X := by
  obtain ⟨A, hA⟩ := hm 4
  refine ⟨A + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [hA, hp 4, eventually_log_ge 1] with X hv hvp hL
  intro t ht
  have hsmall : ¬ major (scale A X) X t := by
    rintro ⟨r, hr, hq, hw⟩
    have hle : scale A X ≤ scale (A + 1) X :=
      Nat.floor_mono (pow_le_pow_right₀ hL (Nat.le_succ A))
    exact ht ⟨r, hr, hq.trans hle, hw.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _))⟩
  calc
    _ = ‖(pSum c X t - vSum c X t) + vSum c X t‖ := by rw [sub_add_cancel]
    _ ≤ ‖pSum c X t - vSum c X t‖ + ‖vSum c X t‖ := norm_add_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hvp t) (hv t hsmall)

end CMGold.MajorMethod
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MajorCenters (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold.MajorMethod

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

end CMGold.MajorMethod
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Major (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.MajorMethod

variable {K : Type} [Field K] [NumberField K]

/-- The three prime sums on a finite grid, with the target phase included. -/
def primeTriple (c : ℤ) (X : ℕ) (z : 𝓞 K) (t : Fr K) : ℂ :=
  pSum c X t ^ 2 * pSum (-2*c) X t * wave t (-z)

def seriesPart (Q : ℕ) (z : 𝓞 K) : ℂ :=
  ∑ r ∈ centers K Q, ram r ^ 3 * wave r (-z)

def integralPart (c : ℤ) (X P Q : ℕ) (z : 𝓞 K) : ℂ :=
  ∑ t ∈ (tors K P).filter (near Q X), uSum c X t ^ 2 * uSum (-2*c) X t * wave t (-z)

def mainTerm (κ : ℝ) (c : ℤ) (X P Q : ℕ) (z : 𝓞 K) : ℂ :=
  (κ : ℂ) ^ 3 * seriesPart Q z * integralPart c X P Q z

/-- Only the squared prime factor needs a square mean bound. -/
def SquareBounds (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) (X P : ℕ) (D : ℝ) : Prop :=
  (∑ t ∈ tors K P, ‖pSum c X t‖ ^ 2) ≤ D ∧
  κ ^ 2 * (∑ t ∈ tors K P, ‖uSum c X t‖ ^ 2) ≤ D ∧
  κ ^ 2 * (∑ t ∈ tors K P, ‖uSum (-2*c) X t‖ ^ 2) ≤ D

def PrimeApprox (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) (X Q : ℕ) (E : ℝ) : Prop :=
  ∀ r ∈ centers K Q, ∀ h : Fr K, near Q X h →
    ‖pSum c X (r + h) - model κ c X r h‖ ≤ E

lemma eventual_prime_approx {c : ℤ} {κ : ℝ}
    (hmain : MajorEstimate K c κ) (hpow : PrimePowerBound K c) (A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, PrimeApprox K c κ X (scale A X) (2 * skipBound K B X) := by
  filter_upwards [hmain A B, hpow B] with X hm hp
  intro r hr h hh
  obtain ⟨hr0, hrQ⟩ := mem_centers.mp hr
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (vSum c X (r + h)) _).trans
    (add_le_add (hp _) (hm r h hr0 hrQ hh))

lemma single_arc_error {c : ℤ} {κ E D : ℝ} {X P Q : ℕ}
    (hk : 0 < κ) (hE : 0 ≤ E)
    (hf : PrimeApprox K c κ X Q E) (hg : PrimeApprox K (-2*c) κ X Q E)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K)
    {r : Fr K} (hr : r ∈ centers K Q) (hrP : r ∈ tors K P) :
    ‖(∑ h ∈ (tors K P).filter (near Q X), primeTriple c X z (r + h)) -
      ∑ h ∈ (tors K P).filter (near Q X),
        model κ c X r h ^ 2 * model κ (-2*c) X r h * wave (r + h) (-z)‖ ≤ 4 * E * D := by
  let H := (tors K P).filter (near Q X)
  have hsub : H ⊆ tors K P := Finset.filter_subset _ _
  have hram : ‖(κ : ℂ) * ram r‖ ≤ κ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact mul_le_of_le_one_right hk.le (norm_ram_le_one r (mem_centers.mp hr).1)
  refine sum_product_error H (fun h => pSum c X (r + h)) (fun h => pSum (-2*c) X (r + h))
    (model κ c X r) (model κ (-2*c) X r) (fun h => wave (r + h) (-z)) hE
    (fun h hh => hf r hr h (Finset.mem_filter.mp hh).2)
    (fun h hh => hg r hr h (Finset.mem_filter.mp hh).2)
    (fun h _ => norm_wave _ _)
    ((shifted_square_sum hrP (pSum c X) hsub).trans hsq.1) ?_ ?_
  · exact (scaled_square_sum (uSum c X) hsub hram le_rfl).trans hsq.2.1
  · exact (scaled_square_sum (uSum (-2*c) X) hsub hram le_rfl).trans hsq.2.2

lemma major_error {c : ℤ} {κ E D : ℝ} {X P Q : ℕ}
    (hk : 0 < κ) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hP : 0 < P) (hdiv : Q.factorial ∣ P) (hX : 0 < X)
    (hsep : 2 * (Q : ℝ) ^ 3 < (X : ℝ))
    (hf : PrimeApprox K c κ X Q E) (hg : PrimeApprox K (-2*c) κ X Q E)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K) :
    ‖(∑ t ∈ (tors K P).filter (major Q X), primeTriple c X z t) - mainTerm κ c X P Q z‖ ≤
      (Q : ℝ) ^ (deg K + 1) * (4 * E * D) := by
  unfold mainTerm seriesPart integralPart
  rw [major_sum _ hP hdiv hX hsep, ← model_factor, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ centers K Q, 4 * E * D :=
      Finset.sum_le_sum fun r hr =>
        single_arc_error hk hE hf hg hsq z hr (center_mem_tors hP hdiv hr)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast centers_card_le K Q) (by positivity)

lemma minor_error {c : ℤ} {κ E D : ℝ} {X P Q : ℕ} (hE : 0 ≤ E)
    (hm : ∀ t : Fr K, ¬ major Q X t → ‖pSum (-2*c) X t‖ ≤ E)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K) :
    ‖∑ t ∈ (tors K P).filter (fun t => ¬ major Q X t), primeTriple c X z t‖ ≤ E * D := by
  refine sum_minor_bound _ (pSum c X) (pSum (-2*c) X) (fun t => wave t (-z)) hE
    (fun t ht => hm t (Finset.mem_filter.mp ht).2) (fun t _ => norm_wave _ _) ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => sq_nonneg ‖pSum c X t‖)).trans hsq.1

/-- Choose the major estimate exponent to absorb all rational centers.
The minor estimate has the fixed exponent four. -/
theorem total_error {c : ℤ} {κ D : ℝ} {X P A : ℕ}
    (hk : 0 < κ) (hD : 0 ≤ D) (hP : 0 < P) (hdiv : (scale A X).factorial ∣ P)
    (hX : 0 < X) (hL : 1 ≤ Real.log (X : ℝ))
    (hsep : 2 * (scale A X : ℝ) ^ 3 < (X : ℝ))
    (hf : PrimeApprox K c κ X (scale A X) (2 * skipBound K (A * (deg K + 1) + 4) X))
    (hg : PrimeApprox K (-2*c) κ X (scale A X) (2 * skipBound K (A * (deg K + 1) + 4) X))
    (hm : ∀ t : Fr K, ¬ major (scale A X) X t → ‖pSum (-2*c) X t‖ ≤ 2 * skipBound K 4 X)
    (hsq : SquareBounds K c κ X P D) (z : 𝓞 K) :
    ‖(∑ t ∈ tors K P, primeTriple c X z t) - mainTerm κ c X P (scale A X) z‖ ≤
      10 * skipBound K 4 X * D := by
  have hb := major_error hk (mul_nonneg (by norm_num) (skip_nonneg K _ hL))
    hD hP hdiv hX hsep hf hg hsq z
  have hs := minor_error (mul_nonneg (by norm_num) (skip_nonneg K _ hL)) hm hsq z
  rw [← Finset.sum_filter_add_sum_filter_not (tors K P) (major (scale A X) X)
    (primeTriple c X z), add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hb hs).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (scale_skip K A (deg K + 1) hL) hD]

lemma main_lower {κ δ : ℝ} {c : ℤ} {X P Q : ℕ} {z : 𝓞 K} (hk : 0 < κ) (hδ : 0 < δ)
    (hs : (1/20 : ℝ) ≤ (seriesPart Q z).re)
    (hi : δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤ (integralPart c X P Q z).re)
    (him : (integralPart c X P Q z).im = 0) :
    (κ ^ 3 * (1/20) * δ) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤
      (mainTerm κ c X P Q z).re := by
  simp only [mainTerm, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, him, zero_mul, mul_zero, sub_zero]
  have h1 := mul_le_mul_of_nonneg_left hs (pow_nonneg hk.le 3)
  have h2 := mul_le_mul h1 hi (by positivity)
    ((show 0 ≤ κ ^ 3 * (1 / 20 : ℝ) by positivity).trans h1)
  linarith only [h2]

/-- Combine the three Parseval estimates, allowing the logarithmic loss only once. -/
lemma eventual_square_bounds (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖pSum c X t‖ ^ 2) ≤
        C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2)
    (hu : ∀ b : ℤ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖uSum b X t‖ ^ 2) ≤
        C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      SquareBounds K c κ X P (C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2) := by
  obtain ⟨Cp, hCp, hpep⟩ := hp
  obtain ⟨Cu, hCu, huep⟩ := hu c
  obtain ⟨Cv, hCv, hvep⟩ := hu (-2*c)
  let C := Cp + κ ^ 2 * Cu + κ ^ 2 * Cv
  have hC : 0 < C := by unfold C; positivity
  have hCp' : Cp ≤ C := by
    unfold C
    linarith only [mul_nonneg (sq_nonneg κ) hCu.le, mul_nonneg (sq_nonneg κ) hCv.le]
  have hCu' : κ ^ 2 * Cu ≤ C := by
    unfold C
    linarith only [hCp, mul_nonneg (sq_nonneg κ) hCv.le]
  have hCv' : κ ^ 2 * Cv ≤ C := by
    unfold C
    linarith only [hCp, mul_nonneg (sq_nonneg κ) hCu.le]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpep, huep, hvep, eventually_log_ge 1] with X hpX huX hvX hL
  intro P hP
  have hupp (u : ℝ) (hle : κ ^ 2 * u ≤ C) :
      κ ^ 2 * (u * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K) ≤
        C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2 := by
    rw [← mul_assoc, ← mul_assoc]
    exact le_trans (show κ ^ 2 * u * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K ≤
      C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K by gcongr)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  exact ⟨(hpX P hP).trans (by gcongr),
    (mul_le_mul_of_nonneg_left (huX P hP) (sq_nonneg κ)).trans (hupp Cu hCu'),
    (mul_le_mul_of_nonneg_left (hvX P hP) (sq_nonneg κ)).trans (hupp Cv hCv')⟩

/-- A uniform positive lower bound for the singular series and a positive
centered lattice count imply eventual positivity of the weighted prime count. -/
theorem positive_circle {c : ℤ} {κ : ℝ} (hk : 0 < κ)
    (hf : MajorEstimate K c κ) (hg : MajorEstimate K (-2*c) κ)
    (hm : MinorEstimate K (-2*c))
    (hpc : PrimePowerBound K c) (hpd : PrimePowerBound K (-2*c))
    (hsq : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      SquareBounds K c κ X P (C * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * Real.log (X : ℝ) ^ 2))
    (z : 𝓞 K)
    (hseries : ∀ Q : ℕ, 0 < Q → (1/20 : ℝ) ≤ (seriesPart Q z).re)
    (hintegral : ∀ A : ℕ, 0 < A → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
        δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤
          (integralPart c X P (scale A X) z).re ∧ (integralPart c X P (scale A X) z).im = 0) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (scale A X).factorial ∣ P → 0 < (∑ t ∈ tors K P, primeTriple c X z t).re := by
  obtain ⟨A, ha, hminor⟩ := minor_for_primes hm hpd
  obtain ⟨C, hC, hD⟩ := hsq
  obtain ⟨δ, hδ, hI⟩ := hintegral A ha
  let B := A * (deg K + 1) + 4
  have hcoeff : 0 < κ ^ 3 * (1/20 : ℝ) * δ := by positivity
  refine ⟨A, ha, ?_⟩
  filter_upwards [hminor, hD, hI, eventual_prime_approx hf hpc A B,
    eventual_prime_approx hg hpd A B, scale_separated A, eventually_log_ge 1,
    eventually_gt_atTop 0, eventual_small_error K C hcoeff] with X hmi hs hi hfc hgc hsep hL hX herr
  intro P hP hdiv
  have hP0 : 0 < P := by omega
  have hdiff := total_error hk (by positivity) hP0 hdiv hX hL hsep hfc hgc hmi (hs P hP) z
  have hmain := main_lower hk hδ (hseries _ (scale_pos hL)) (hi P hP).1 (hi P hP).2
  have hsmall := hdiff.trans_lt ((herr P hP0).trans_le hmain)
  have hreal := (Complex.abs_re_le_norm _).trans_lt hsmall
  rw [Complex.sub_re] at hreal
  linarith only [(abs_lt.mp hreal).1]

/-- Choose a grid containing all rational centers, with no aliasing of the target. -/
theorem triple_of_positive_circle {c : ℤ} {z : 𝓞 K}
    (hpos : ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (scale A X).factorial ∣ P → 0 < (∑ t ∈ tors K P, primeTriple c X z t).re)
    (hrep : ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      0 < (∑ t ∈ tors K P, primeTriple c X z t).re →
      ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  obtain ⟨A, _, ha⟩ := hpos
  obtain ⟨X, hX, hrepX⟩ := (ha.and hrep).exists
  have hP := Nat.le_mul_of_pos_left (10 * X) (Nat.factorial_pos (scale A X))
  exact hrepX _ hP (hX _ hP (dvd_mul_right _ _))

end CMGold.MajorMethod
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Orthogonality (Apache-2.0). -/

/- Orthogonality on the finite grid, including the exact ternary identity. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem sum_tors_add {P : ℕ} {u : Fr K} (hu : u ∈ tors K P)
    {G : Type*} [AddCommMonoid G] (f : Fr K → G) :
    (∑ t ∈ tors K P, f (t + u)) = ∑ t ∈ tors K P, f t := by
  exact Finset.sum_bij' (fun t _ => t + u) (fun t _ => t - u)
    (fun _ ht => add_mem_tors ht hu) (fun _ ht => sub_mem_tors ht hu)
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)

/-- Characters of the grid separate the origin from any other point
whose coordinates have absolute value less than the period. -/
theorem exists_tors_wave_ne_one {P : ℕ} {x : 𝓞 K} (hP : 0 < P)
    (hx : ht x < P) (hx0 : x ≠ 0) :
    ∃ u ∈ tors K P, wave u x ≠ 1 := by
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨i, hi⟩ : ∃ i, coord x i ≠ 0 := by
    by_contra! h
    exact hx0 (coord_ext (fun j => (h j).trans (coord_zero j).symm))
  let u : Fr K := ZMod.toAddCircle.comp ((Int.castAddHom (ZMod P)).comp
    ((RingOfIntegers.basis K).coord i).toAddMonoidHom)
  have hu (y : 𝓞 K) : u y = ZMod.toAddCircle (coord y i : ZMod P) := rfl
  refine ⟨u, (mem_tors hP).mpr ?_, ?_⟩
  · ext y
    rw [AddMonoidHom.nsmul_apply, hu, ← map_nsmul, nsmul_eq_mul]
    simp
  · rw [Ne, wave_eq_one_iff, hu, ZMod.toAddCircle_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have hlt : |coord x i| < (P : ℤ) := by
      exact_mod_cast (abs_coord_le_ht x i).trans_lt hx
    apply hi
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
    exact hlt

theorem sum_wave_tors {P : ℕ} {x : 𝓞 K} (hP : 0 < P) (hx : ht x < P) :
    (∑ t ∈ tors K P, wave t x) = if x = 0 then (P : ℂ) ^ deg K else 0 := by
  by_cases h : x = 0
  · simp [h, wave_zero, card_tors K hP]
  obtain ⟨u, hu, hne⟩ := exists_tors_wave_ne_one hP hx h
  rw [ite_eq_right h]
  have he := sum_tors_add hu (fun t => wave t x)
  simp only [wave_add_left, ← Finset.sum_mul] at he
  apply (mul_eq_zero.mp (show (∑ t ∈ tors K P, wave t x) * (wave u x - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right
  exact sub_ne_zero.mpr hne

theorem sum_norm_sq_wave {P : ℕ} (hP : 0 < P) (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ht (x - y) < P) :
    (∑ t ∈ tors K P, ‖∑ x ∈ S, f x * wave t x‖ ^ 2) =
      (P : ℝ) ^ deg K * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  have hxy (y : 𝓞 K) (hy : y ∈ S) :
      (∑ t ∈ tors K P, f x * wave t x * (starRingEnd ℂ) (f y * wave t y)) =
        f x * (starRingEnd ℂ) (f y) * (if x = y then (P : ℂ) ^ deg K else 0) := by
    rw [← sub_eq_zero (a := x) (b := y), ← sum_wave_tors hP (hs x hx y hy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, wave_sub, Complex.star_def]
    ring
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [hxy x hx, ite_eq_left rfl, mul_comm]
  · intro y hy hne
    rw [hxy y hy, ite_eq_right (Ne.symm hne), mul_zero]

theorem expSum_parseval {P X : ℕ} (hP : 2 * X < P) (f : 𝓞 K → ℝ) (c : ℤ) :
    (∑ t ∈ tors K P, ‖expSum f c X t‖ ^ 2) =
      (P : ℝ) ^ deg K * ∑ x ∈ box K c X, (f x * bump c X x) ^ 2 := by
  have hs (x : 𝓞 K) (hx : x ∈ box K c X) (y : 𝓞 K) (hy : y ∈ box K c X) :
      ht (x - y) < P := by
    have hp : 2 * (X : ℝ) < P := by exact_mod_cast hP
    have h := ht_sub_le (x - center K c X) (y - center K c X)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, mem_box.mp hx, mem_box.mp hy, hp]
  simpa only [expSum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    sum_norm_sq_wave (by omega : 0 < P) (box K c X) (fun x => ((f x * bump c X x : ℝ) : ℂ)) hs

/-- The sum of three weights after eliminating the last variable by the
additive relation. A weight on the third set must vanish off it. -/
theorem sum_tors_triple {P : ℕ} (hP : 0 < P) (S D : Finset (𝓞 K)) (f g : 𝓞 K → ℂ)
    (z : 𝓞 K) (hg : ∀ w ∉ D, g w = 0)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ D, ht (x + y + w - z) < P) :
    (∑ t ∈ tors K P, (∑ x ∈ S, f x * wave t x) ^ 2 *
      (∑ w ∈ D, g w * wave t w) * wave t (-z)) =
      (P : ℂ) ^ deg K * ∑ x ∈ S, ∑ y ∈ S, f x * f y * g (z - (x + y)) := by
  have hterm (t : Fr K) :
      (∑ x ∈ S, f x * wave t x) ^ 2 * (∑ w ∈ D, g w * wave t w) * wave t (-z) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ D, f x * f y * g w * wave t (x + y + w - z) := by
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    simp only [sub_eq_add_neg, wave_add]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ w ∈ D, if w = z - (x + y) then (P : ℂ) ^ deg K * (f x * f y * g w) else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.mul_sum, sum_wave_tors hP (hs x hx y hy w hw)]
      have h : x + y + w - z = 0 ↔ w = z - (x + y) := by
        rw [sub_eq_zero, eq_sub_iff_add_eq, add_comm w]
      rw [h]
      split <;> ring
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hn
        rw [hg _ hn, mul_zero, mul_zero]

theorem center_cancel (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) :
    center K c X + center K c X + center K (-2 * c) X = 0 := by
  unfold center
  push_cast
  ring

theorem box_triple_ht {c : ℤ} {X : ℕ} {x y w : 𝓞 K}
    (hx : x ∈ box K c X) (hy : y ∈ box K c X) (hw : w ∈ box K (-2 * c) X) :
    ht (x + y + w) ≤ 3 * X := by
  let a := center K c X
  let b := center K (-2 * c) X
  have he : x + y + w = (x - a) + (y - a) + (w - b) := by
    have hab : a + a + b = 0 := center_cancel K c X
    linear_combination hab
  rw [he]
  exact (ht_add_le _ _).trans ((add_le_add
    ((ht_add_le _ _).trans (add_le_add (mem_box.mp hx) (mem_box.mp hy)))
      (mem_box.mp hw)).trans (by linarith))

theorem expSum_triple {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (f : 𝓞 K → ℝ) (c : ℤ) (z : 𝓞 K) (hz : ht z ≤ X) :
    (∑ t ∈ tors K P, (expSum f c X t) ^ 2 * expSum f (-2 * c) X t * wave t (-z)) =
      (((P : ℝ) ^ deg K * ∑ x ∈ box K c X, ∑ y ∈ box K c X,
      (f x * bump c X x) * (f y * bump c X y) *
        (f (z - (x + y)) * bump (-2 * c) X (z - (x + y))) : ℝ) : ℂ) := by
  refine (sum_tors_triple (by omega : 0 < P) (box K c X) (box K (-2 * c) X)
    (fun x => ((f x * bump c X x : ℝ) : ℂ))
    (fun x => ((f x * bump (-2 * c) X x : ℝ) : ℂ)) z ?_ ?_).trans ?_
  · intro w hw
    rw [bump_eq_zero_of_notMem_box hX hw]
    simp
  · intro x hx y hy w hw
    have hp : 10 * (X : ℝ) ≤ P := by exact_mod_cast hP
    have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    exact (ht_sub_le _ _).trans_lt (by linarith only [box_triple_ht hx hy hw, hz, hp, hpos])
  · simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Parseval (Apache-2.0). -/

/- Second moments of lattice sums and the passage to primes. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem primes_of_pSum_pos (c : ℤ) (z : 𝓞 K) :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      0 < (∑ t ∈ tors K P, (pSum c X t)^2 * pSum (-2*c) X t * wave t (-z)).re →
      ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ht z))] with X hX hz
  intro P hP h
  by_contra hno
  have hzero (x y : 𝓞 K) :
      (pwt x * bump c X x) * (pwt y * bump c X y) *
        (pwt (z - (x + y)) * bump (-2 * c) X (z - (x + y))) = 0 := by
    by_cases hx : Prime x
    · by_cases hy : Prime y
      · have hw : ¬ Prime (z - (x + y)) := fun hw =>
          hno ⟨x, y, z - (x + y), hx, hy, hw, add_sub_cancel _ _⟩
        simp [pwt, hw]
      · simp [pwt, hy]
    · simp [pwt, hx]
  unfold pSum at h
  rw [expSum_triple hX hP pwt c z hz] at h
  simp only [hzero, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero, Complex.zero_re,
    lt_self_iff_false] at h

theorem card_box_le_volume (K : Type) [Field K] [NumberField K] (c : ℤ) {X : ℕ}
    (hX : 0 < X) : ((box K c X).card : ℝ) ≤ 3 ^ deg K * (X : ℝ) ^ deg K := by
  rw [card_box, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * X + 1 ≤ 3 * X) (deg K)

theorem expSum_parseval_le {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (f : 𝓞 K → ℝ) (c : ℤ) {B : ℝ} (hB : ∀ x ∈ box K c X, |f x| ≤ B) :
    (∑ t ∈ tors K P, ‖expSum f c X t‖ ^ 2) ≤
      3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K * B ^ 2 := by
  rw [expSum_parseval (by omega : 2 * X < P)]
  have hsum :
      (∑ x ∈ box K c X, (f x * bump c X x) ^ 2) ≤ ((box K c X).card : ℝ) * B ^ 2 := by
    have hterm (x : 𝓞 K) (hx : x ∈ box K c X) : (f x * bump c X x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (bump_nonneg c X x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bump_le_one c X x)).trans (hB x hx)
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have h := hsum.trans (mul_le_mul_of_nonneg_right (card_box_le_volume K c hX) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (P : ℝ) ^ deg K)).trans (by ring_nf; exact le_rfl)

theorem uSum_parseval_le {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (K : Type) [Field K] [NumberField K] (c : ℤ) :
    (∑ t ∈ tors K P, ‖uSum c X t‖ ^ 2) ≤
      3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K := by
  simpa only [uSum, one_pow, mul_one] using
    expSum_parseval_le hX hP (fun _ : 𝓞 K => (1 : ℝ)) c (B := 1) (by simp)

theorem uSum_parseval_bound (K : Type) [Field K] [NumberField K] (c : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖uSum c X t‖^2) ≤
        C * (P : ℝ)^deg K * (X : ℝ)^deg K := by
  refine ⟨3 ^ deg K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with X hX P hP
  exact uSum_parseval_le hX hP K c

theorem pwt_box_bound (K : Type) [Field K] [NumberField K] (c : ℤ) :
    ∀ᶠ X : ℕ in atTop, ∀ x ∈ box K c X, |pwt x| ≤ 2 * (deg K : ℝ) * Real.log X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (geoConst K * (1 + |(c : ℝ)| * ht (1 : 𝓞 K))))] with X hX x hx
  have hlog := Real.log_natCast_nonneg X
  unfold pwt
  split
  · rename_i hp
    have hpos : (0 : ℝ) < nrm x := by
      exact_mod_cast Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hp.ne_zero)
    have hnorm : (nrm x : ℝ) ≤ ((X : ℝ) ^ 2) ^ deg K := by
      refine (nrm_le_ht x).trans (pow_le_pow_left₀
        (mul_nonneg (geoConst_pos K).le (ht_nonneg _)) ?_ _)
      rw [sq]
      have hb := mul_le_mul_of_nonneg_left (ht_le_of_mem_box hx) (geoConst_pos K).le
      rw [← mul_assoc] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg X))
    have h := Real.log_le_log hpos hnorm
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    linarith
  · rw [abs_zero]
    positivity

theorem pSum_parseval_bound (K : Type) [Field K] [NumberField K] (c : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K P, ‖pSum c X t‖^2) ≤
        C * (P : ℝ)^deg K * (X : ℝ)^deg K * (Real.log (X : ℝ))^2 := by
  have hd : (0 : ℝ) < deg K := Nat.cast_pos.mpr (deg_pos K)
  refine ⟨3 ^ deg K * (2 * (deg K : ℝ)) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, pwt_box_bound K c] with X hX hB P hP
  exact (expSum_parseval_le hX hP pwt c hB).trans (by ring_nf; exact le_rfl)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.PrimePowers (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- For a principal ideal the two notions of primality agree,
including the zero case. -/
theorem prime_spanI_iff {x : 𝓞 K} : Prime (spanI x) ↔ Prime x := by
  by_cases hx : x = 0
  · rw [spanI_eq_zero.mpr hx, hx]
    exact ⟨fun h => (h.ne_zero rfl).elim, fun h => (h.ne_zero rfl).elim⟩
  · exact (Ideal.prime_iff_isPrime (show spanI x ≠ 0 from mt spanI_eq_zero.mp hx)).trans
      (Ideal.span_singleton_prime hx)

theorem pwt_eq_wt_of_prime {x : 𝓞 K} (hx : Prime x) : pwt x = wt x := by
  rw [pwt, ite_eq_left hx, wt, vm_prime (prime_spanI_iff.mpr hx), absNorm_spanI]

theorem abs_pwt_sub_wt (x : 𝓞 K) : |pwt x - wt x| ≤ Real.log (nrm x : ℝ) := by
  by_cases hx : Prime x
  · rw [pwt_eq_wt_of_prime hx, sub_self, abs_zero]
    exact Real.log_natCast_nonneg _
  · rw [pwt, ite_eq_right hx, zero_sub, abs_neg, wt, abs_of_nonneg (vm_nonneg _)]
    exact (vm_le_log_absNorm _).trans_eq (by rw [absNorm_spanI])

/-- Every discrepancy between the two weights comes from a proper power.
The base ideal and the exponent have separate bounds. -/
theorem proper_power_of_pwt_ne_wt {x : 𝓞 K} (hx : pwt x ≠ wt x) {Y : ℕ}
    (hn : nrm x ≤ Y) :
    ∃ (P : Ideal (𝓞 K)) (k : ℕ), Prime P ∧ 2 ≤ k ∧
      P ∈ idealBall K Y.sqrt ∧ k ≤ Nat.log 2 Y ∧ P ^ k = spanI x := by
  have hp : ¬ Prime x := fun h => hx (pwt_eq_wt_of_prime h)
  have hpow : IsPrimePow (spanI x) := by
    by_contra h
    apply hx
    rw [pwt, ite_eq_right hp, wt, vm, dite_eq_right h]
  obtain ⟨P, k, hP, hk, he⟩ := hpow
  have hk2 : 2 ≤ k := by
    have hne : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hp (prime_spanI_iff.mp (he ▸ hP))
    omega
  have hp2 := two_le_absNorm_of_prime hP
  have hpn : Ideal.absNorm P ^ k ≤ Y := by
    rw [← map_pow, he, absNorm_spanI]
    exact hn
  refine ⟨P, k, hP, hk2, mem_idealBall.mpr ⟨hP.ne_zero, ?_⟩, ?_, he⟩
  · rw [Nat.le_sqrt, ← sq]
    exact (Nat.pow_le_pow_right (absNorm_pos hP.ne_zero) hk2).trans hpn
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp2 k).trans hpn)

private theorem card_power_support_nat {c : ℤ} {X Y M : ℕ}
    (hf : ∀ I : Ideal (𝓞 K), ((box K c X).filter fun x => spanI x = I).card ≤ M)
    (hn : ∀ x ∈ box K c X, nrm x ≤ Y) :
    ((box K c X).filter fun x => pwt x ≠ wt x).card ≤
      ((idealBall K Y.sqrt).card * (Nat.log 2 Y + 1)) * M := by
  let s := (box K c X).filter fun x => pwt x ≠ wt x
  let T := ((idealBall K Y.sqrt) ×ˢ Finset.range (Nat.log 2 Y + 1)).image
    (fun p => p.1 ^ p.2)
  have hmap : Set.MapsTo spanI (s : Set (𝓞 K)) (T : Set (Ideal (𝓞 K))) := by
    intro x hx
    obtain ⟨hx', hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨P, k, _, _, hP, hk, he⟩ := proper_power_of_pwt_ne_wt hd (hn x hx')
    exact Finset.mem_image.mpr ⟨(P, k), Finset.mem_product.mpr
      ⟨hP, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, he⟩
  have hT : T.card ≤ (idealBall K Y.sqrt).card * (Nat.log 2 Y + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  calc
    s.card = ∑ I ∈ T, (s.filter fun x => spanI x = I).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _ ∈ T, M := by
      refine Finset.sum_le_sum (fun I _ => le_trans (Finset.card_le_card ?_) (hf I))
      intro x hx
      obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, he⟩
    _ = T.card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right M hT

variable [IsPrincipalIdealRing (𝓞 K)]

/-- A proper prime power in the box lies above an ideal of norm at most
the square root of the common norm bound. The only further losses come
from the exponent and the bounded number of associates. -/
theorem card_power_support {c : ℤ} (hc : geoConst K < |(c : ℝ)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℕ), 0 < X → (∀ x ∈ box K c X, nrm x ≤ Y) →
      (((box K c X).filter fun x => pwt x ≠ wt x).card : ℝ) ≤
        C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := card_box_fiber_le K hc
  obtain ⟨D, hD, hball⟩ := card_idealBall_le K
  refine ⟨D * M, by positivity, fun X Y hX hn => ?_⟩
  have hs : (Y.sqrt : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le Y
  have hb := (hball Y.sqrt).trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hD))
  calc
    _ ≤ (((idealBall K Y.sqrt).card : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      exact_mod_cast card_power_support_nat (hM X hX) hn
    _ ≤ (D * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      gcongr
    _ = _ := by ring

omit [IsPrincipalIdealRing (𝓞 K)] in
private theorem norm_sum_power_support (c : ℤ) (X : ℕ) (t : Fr K) {L : ℝ}
    (h : ∀ x ∈ box K c X, Real.log (nrm x : ℝ) ≤ L) :
    ‖pSum c X t - vSum c X t‖ ≤
      (((box K c X).filter fun x => pwt x ≠ wt x).card : ℝ) * L := by
  let f (x : 𝓞 K) := ((pwt x * bump c X x : ℝ) : ℂ) * wave t x -
    ((wt x * bump c X x : ℝ) : ℂ) * wave t x
  let s := (box K c X).filter fun x => pwt x ≠ wt x
  have he : pSum c X t - vSum c X t = ∑ x ∈ s, f x := by
    rw [pSum, vSum, expSum, expSum, ← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_filter_of_ne
    intro x _ hx hxe
    exact hx (by simp [f, hxe])
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x hx
  have hxx := (Finset.mem_filter.mp hx).1
  dsimp only [f]
  rw [← sub_mul, ← Complex.ofReal_sub, ← sub_mul, norm_mul, norm_wave, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bump_le_one _ _ _)).trans
    ((abs_pwt_sub_wt x).trans (h x hxx))

omit [IsPrincipalIdealRing (𝓞 K)] in
private theorem root_log_absorption (K : Type) [Field K] [NumberField K] (B : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * Real.sqrt ((X : ℝ) ^ deg K) * Real.log (X : ℝ) ^ 5 ≤
      skipBound K B X := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have h := ((isLittleO_log_rpow_rpow_atTop ((5 + B : ℕ) : ℝ)
    (show 0 < (deg K : ℝ) * (1 / 2) by positivity)).const_mul_left C).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, Minor.log_ge 1] with X hx hlog
  change ‖C * Real.log (X : ℝ) ^ ((5 + B : ℕ) : ℝ)‖ ≤
    1 * ‖(X : ℝ) ^ ((deg K : ℝ) * (1 / 2))‖ at hx
  rw [Real.rpow_natCast, Real.rpow_natCast_mul (by positivity), ← Real.sqrt_eq_rpow, one_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hx
  have hL := zero_lt_one.trans_le hlog
  apply (le_div_iff₀ (pow_pos hL B)).mpr
  calc
    _ = Real.sqrt ((X : ℝ) ^ deg K) * (C * Real.log (X : ℝ) ^ (5 + B)) := by
      rw [pow_add]
      ring
    _ ≤ Real.sqrt ((X : ℝ) ^ deg K) * Real.sqrt ((X : ℝ) ^ deg K) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

/-- Uniform replacement of the von Mangoldt sum by the prime sum in a
box separated from every coordinate hyperplane. -/
theorem prime_power_estimate {c : ℤ} (hc : geoConst K < |(c : ℝ)|) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : Fr K,
      ‖pSum c X t - vSum c X t‖ ≤ skipBound K B X := by
  let H := (|(c : ℝ)| + geoConst K) ^ deg K
  have hH : 1 ≤ H :=
    one_le_pow₀ ((one_le_geoConst K).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨C, hC, hs⟩ := card_power_support hc
  filter_upwards [eventually_gt_atTop 0, Minor.log_bound (deg K) hH,
    Minor.dyadic_count (deg K) hH, root_log_absorption K B (C * Real.sqrt H)]
    with X hX hlog hdyad hroot
  let Y := ⌊H * (X : ℝ) ^ deg K⌋₊
  have hY : (Y : ℝ) ≤ H * (X : ℝ) ^ deg K := Nat.floor_le (by positivity)
  have hn (x : 𝓞 K) (hx : x ∈ box K c X) : nrm x ≤ Y := by
    apply Nat.le_floor
    unfold H
    rw [← mul_pow]
    exact nrm_upper_of_emb_le
      (mul_nonneg (add_nonneg (abs_nonneg _) (geoConst_pos K).le) (Nat.cast_nonneg _))
      (fun v => (norm_emb_box_bounds hx v).2)
  have hL (x : 𝓞 K) (hx : x ∈ box K c X) :
      Real.log (nrm x : ℝ) ≤ Real.log (X : ℝ) ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (hlog _ ((Nat.cast_le.mpr (hn x hx)).trans hY))
  have hY' : Real.sqrt (Y : ℝ) ≤ Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K) := by
    rw [← Real.sqrt_mul (zero_le_one.trans hH)]
    exact Real.sqrt_le_sqrt hY
  intro t
  refine (norm_sum_power_support c X t hL).trans ?_
  calc
    _ ≤ C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) * Real.log (X : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (hs X Y hX hn) (sq_nonneg _)
    _ ≤ C * (Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K)) *
        Real.log (X : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by
      have hYlog := hdyad Y hY
      gcongr
    _ = C * Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K) * Real.log (X : ℝ) ^ 5 := by ring
    _ ≤ _ := hroot

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SingularIntegral (Apache-2.0). -/

/- Lower bound for the contribution of the neighborhood of zero. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- Translation by a basis element changes the weight by at most one
over the radius on the union of two translates of the box. -/
theorem uSum_shift_bound (c : ℤ) {X : ℕ} (hX : 0 < X) (t : Fr K) (e : 𝓞 K) (he : ht e = 1) :
    ‖wave t e - 1‖ * ‖uSum c X t‖ ≤ 2 * ((box K c X).card : ℝ) / X := by
  let B := box K c X
  let D := B.image (fun x => x + e)
  let T := B ∪ D
  have hB : B ⊆ T := Finset.subset_union_left
  have hD : D ⊆ T := Finset.subset_union_right
  have H : uSum c X t = ∑ x ∈ B, (bump c X x : ℂ) * wave t x := by
    simp only [uSum, expSum, one_mul, B]
  have H₀ : uSum c X t = ∑ x ∈ T, (bump c X x : ℂ) * wave t x := by
    rw [H]
    refine Finset.sum_subset hB fun x _ hx => ?_
    rw [bump_eq_zero_of_notMem_box hX hx, Complex.ofReal_zero, zero_mul]
  have H₁ : wave t e * uSum c X t = ∑ x ∈ T, (bump c X (x - e) : ℂ) * wave t x := by
    have hs : (∑ x ∈ D, (bump c X (x - e) : ℂ) * wave t x) =
        ∑ x ∈ T, (bump c X (x - e) : ℂ) * wave t x := by
      refine Finset.sum_subset hD fun x _ hx => ?_
      have hn : x - e ∉ B := fun h => hx (Finset.mem_image.mpr ⟨_, h, sub_add_cancel x e⟩)
      rw [bump_eq_zero_of_notMem_box hX hn, Complex.ofReal_zero, zero_mul]
    rw [H, ← hs, Finset.mul_sum]
    unfold D
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_right, wave_add]
    ring
  have ht : (T.card : ℝ) ≤ 2 * (B.card : ℝ) := by
    have hcard : D.card ≤ B.card := Finset.card_image_le
    have hle : T.card ≤ 2 * B.card := by
      have h := Finset.card_union_le B D
      dsimp [T]
      omega
    exact_mod_cast hle
  rw [← norm_mul, sub_mul, one_mul, H₁, H₀, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ T, (1 : ℝ) / X := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← sub_mul, norm_mul, norm_wave, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have h := bump_lipschitz c X (x - e) x
      rwa [show x - e - x = -e by abel, ht_neg, he] at h
    _ = (T.card : ℝ) / X := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

theorem norm_uSum_le_of_not_near (c : ℤ) {X Q : ℕ} {t : Fr K} (hX : 0 < X)
    (hQ : 0 < Q) (ht : ¬ near Q X t) :
    ‖uSum c X t‖ ≤ 3 ^ deg K * (X : ℝ) ^ deg K / Q := by
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [near, width_le_iff (by positivity)] at ht
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  let e := RingOfIntegers.basis K i
  have he : ht e = 1 := ht_basis i
  have h₁ : (Q : ℝ) / X < ‖t e‖ := hi
  have h₂ := norm_wave_sub_one_ge t e
  have h₃ : 2 * ((Q : ℝ) / X) ≤ ‖wave t e - 1‖ := by
    linarith only [h₁, h₂, norm_nonneg (t e)]
  have h₄ := (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (uSum c X t))).trans
    (uSum_shift_bound c hX t e he)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hX'] at h₄
  rw [le_div_iff₀ hQ']
  linarith only [h₄, card_box_le_volume K c hX]

theorem uSum_tail_le (c : ℤ) (z : 𝓞 K) {X Q P : ℕ}
    (hX : 0 < X) (hQ : 0 < Q) (hP : 10 * X ≤ P) :
    ‖∑ t ∈ (tors K P).filter (fun t => ¬ near Q X t),
        (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)‖ ≤
      (3 ^ deg K) ^ 2 / (Q : ℝ) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 := by
  let T := (tors K P).filter (fun t => ¬ near Q X t)
  let U := 3 ^ deg K * (X : ℝ) ^ deg K / Q
  have hU : 0 ≤ U := by unfold U; positivity
  have hs : (∑ t ∈ T, ‖uSum c X t‖ ^ 2) ≤ 3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K := by
    refine le_trans ?_ (uSum_parseval_le hX hP K c)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ t ∈ T, ‖uSum c X t‖ ^ 2 * U := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [norm_mul, norm_wave, mul_one, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (norm_uSum_le_of_not_near _ hX hQ (Finset.mem_filter.mp ht).2) (sq_nonneg _)
    _ = (∑ t ∈ T, ‖uSum c X t‖ ^ 2) * U := (Finset.sum_mul _ _ _).symm
    _ ≤ (3 ^ deg K * (P : ℝ) ^ deg K * (X : ℝ) ^ deg K) * U :=
      mul_le_mul_of_nonneg_right hs hU
    _ = _ := by unfold U; ring

theorem expSum_neg (f : 𝓞 K → ℝ) (c : ℤ) (X : ℕ) (t : Fr K) :
    expSum f c X (-t) = star (expSum f c X t) := by
  simp only [expSum, wave_neg_left, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]

theorem near_uSum_im_eq_zero (c : ℤ) (z : 𝓞 K) (Q X P : ℕ) :
    (∑ t ∈ (tors K P).filter (near Q X),
      (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)).im = 0 := by
  let T := (tors K P).filter (near Q X)
  let F : Fr K → ℂ := fun t => (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)
  have hs (t : Fr K) (ht : t ∈ T) : -t ∈ T := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨neg_mem_tors h₁, by simpa only [near, width_neg] using h₂⟩
  have hf : (starRingEnd ℂ) (∑ t ∈ T, F t) = ∑ t ∈ T, F t := by
    rw [map_sum]
    refine Finset.sum_bij' (fun t _ => -t) (fun t _ => -t) hs hs
      (fun t _ => neg_neg t) (fun t _ => neg_neg t) ?_
    intro t _
    simp only [F, uSum, expSum_neg, wave_neg_left, Complex.star_def, map_mul, map_pow]
  have hi := congrArg Complex.im hf
  rw [Complex.conj_im] at hi
  change (∑ t ∈ T, F t).im = 0
  linarith

private theorem bump_half {c : ℤ} {X : ℕ} {x : 𝓞 K} (hX : 0 < X)
    (hx : ht (x - center K c X) ≤ (X : ℝ) / 2) : 1 / 2 ≤ bump c X x := by
  have h : ht (x - center K c X) / X ≤ (1 : ℝ) / 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hX)).mpr (by linarith)
  exact (show (1 : ℝ) / 2 ≤ 1 - ht (x - center K c X) / X by linarith).trans (le_max_right _ _)

/-- Restrict the first two coordinates to the translates of cubes of
radius one eighth of X. The third coordinate then has weight at least
one half for X large compared with the fixed target. -/
theorem bump_triple_lower (c : ℤ) (z : 𝓞 K) {X : ℕ} (hX : 0 < X) (hz : 4 * ht z ≤ X) :
    ((X : ℝ) ^ deg K / 8 ^ deg K) ^ 2 / 8 ≤
      ∑ x ∈ box K c X, ∑ y ∈ box K c X,
        bump c X x * bump c X y * bump (-2 * c) X (z - (x + y)) := by
  let I := (cube K (X / 8)).image (fun x => center K c X + x)
  have hrad : ((X / 8 : ℕ) : ℝ) ≤ (X : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (by omega : X / 8 * 8 ≤ X)
  have hmem (x : 𝓞 K) (hx : x ∈ I) : ht (x - center K c X) ≤ (X : ℝ) / 8 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [add_sub_cancel_left]
    exact (mem_cube.mp hu).trans hrad
  have hsub : I ⊆ box K c X := by
    intro x hx
    exact mem_box.mpr (by linarith [hmem x hx, Nat.cast_nonneg (α := ℝ) X])
  have hcard : (X : ℝ) ^ deg K / 8 ^ deg K ≤ (I.card : ℝ) := by
    unfold I
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_cube,
      div_le_iff₀ (by positivity), Nat.cast_pow, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega : X ≤ (2 * (X / 8) + 1) * 8) (deg K)
  let F := fun x y => bump c X x * bump c X y * bump (-2 * c) X (z - (x + y))
  have hf (x y : 𝓞 K) : 0 ≤ F x y :=
    mul_nonneg (mul_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _)) (bump_nonneg _ _ _)
  have hw (x : 𝓞 K) (hx : x ∈ I) (y : 𝓞 K) (hy : y ∈ I) : 1 / 8 ≤ F x y := by
    have hxp := hmem x hx
    have hyp := hmem y hy
    have hpos : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have hxw := bump_half (x := x) (c := c) hX (by linarith only [hxp, hpos])
    have hyw := bump_half (x := y) (c := c) hX (by linarith only [hyp, hpos])
    have he : z - (x + y) - center K (-2 * c) X =
        z - ((x - center K c X) + (y - center K c X)) := by
      linear_combination -center_cancel K c X
    have hww : 1 / 2 ≤ bump (-2 * c) X (z - (x + y)) := by
      apply bump_half hX
      rw [he]
      have hxy := ht_add_le (x - center K c X) (y - center K c X)
      exact (ht_sub_le _ _).trans (by linarith only [hxp, hyp, hz, hxy])
    rw [show (1 : ℝ) / 8 = (1 / 2) * (1 / 2) * (1 / 2) by norm_num]
    exact mul_le_mul (mul_le_mul hxw hyw (by norm_num) (bump_nonneg _ _ _))
      hww (by norm_num) (mul_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _))
  calc
    _ ≤ (I.card : ℝ) ^ 2 / 8 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard _) (by norm_num)
    _ = ∑ _ ∈ I, ∑ _ ∈ I, (1 : ℝ) / 8 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, F x y :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hw x hx y hy
    _ ≤ ∑ x ∈ I, ∑ y ∈ box K c X, F x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf x y
    _ ≤ ∑ x ∈ box K c X, ∑ y ∈ box K c X, F x y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
        Finset.sum_nonneg fun y _ => hf x y

theorem uSum_full_lower (c : ℤ) (z : 𝓞 K) {X P : ℕ} (hX : 0 < X)
    (hz : 4 * ht z ≤ X) (hP : 10 * X ≤ P) :
    (1 / (8 * (8 ^ deg K) ^ 2)) * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤
      (∑ t ∈ tors K P, (uSum c X t) ^ 2 * uSum (-2 * c) X t * wave t (-z)).re := by
  unfold uSum
  rw [expSum_triple hX hP _ c z (by linarith [ht_nonneg z]), Complex.ofReal_re]
  simp only [one_mul]
  have h := mul_le_mul_of_nonneg_left (bump_triple_lower c z hX hz)
    (by positivity : 0 ≤ (P : ℝ) ^ deg K)
  exact le_trans (by ring_nf; exact le_rfl) h

theorem near_uSum_lower (c : ℤ) (z : 𝓞 K) (A : ℕ) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      let I := ∑ t ∈ (tors K P).filter (near (scale A X) X),
        (uSum c X t)^2 * uSum (-2*c) X t * wave t (-z)
      δ * (P : ℝ)^deg K * ((X : ℝ)^deg K)^2 ≤ I.re ∧ I.im = 0 := by
  let δ : ℝ := (1 / (8 * (8 ^ deg K) ^ 2)) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  let M : ℝ := (3 ^ deg K) ^ 2 / δ
  have hM : 0 < M := by unfold M; positivity
  refine ⟨δ, hδ, ?_⟩
  have hlog : ∀ᶠ X : ℕ in atTop, M + 1 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (M + 1))
  filter_upwards [eventually_gt_atTop 0, hlog,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * ht z))]
    with X hX hL hz P hP
  refine ⟨?_, near_uSum_im_eq_zero c z _ _ _⟩
  have hQ : M ≤ (scale A X : ℝ) := by
    have h₁ : 1 ≤ Real.log (X : ℝ) := by linarith only [hL, hM]
    have h₂ : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ A := by
      simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ A from hA)
    have h₃ : Real.log (X : ℝ) ^ A < (scale A X : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hL, h₂, h₃]
  have hQpos : (0 : ℝ) < scale A X := hM.trans_le hQ
  have hsmall : (3 ^ deg K) ^ 2 / (scale A X : ℝ) ≤ δ := by
    rw [div_le_iff₀ hQpos, mul_comm]
    exact (div_le_iff₀ hδ).mp hQ
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (P : ℝ) ^ deg K))
    (sq_nonneg ((X : ℝ) ^ deg K))
  have htail := (Complex.re_le_norm _).trans
    ((uSum_tail_le c z hX (Nat.cast_pos.mp hQpos) hP).trans hs)
  have hfull := uSum_full_lower c z hX hz hP
  rw [← Finset.sum_filter_add_sum_filter_not _ (near (scale A X) X), Complex.add_re] at hfull
  unfold δ at htail ⊢
  linarith only [htail, hfull]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Assembly (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold
open MajorMethod

variable {K : Type} [Field K] [NumberField K]

/-- The three boxes have centers that add to zero. Letting their scale grow
produces a representation for each fixed target, including zero. -/
theorem ternary_of_fourier_bounds [IsPrincipalIdealRing (𝓞 K)]
    {c : ℤ} {κ : ℝ} (hk : 0 < κ) (hc : geoConst K < |(c : ℝ)|)
    (hf : MajorEstimate K c κ) (hg : MajorEstimate K (-2*c) κ)
    (hm : MinorEstimate K (-2*c))
    (z : 𝓞 K)
    (hseries : ∀ S : Finset (Fr K), 0 ∈ S → (∀ r ∈ S, 0 < addOrderOf r) →
      (1/20 : ℝ) ≤ (∑ r ∈ S, ram r ^ 3 * wave r (-z)).re)
    (hintegral : ∀ A : ℕ, 0 < A → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
        let I := ∑ t ∈ (tors K P).filter (near (scale A X) X),
          uSum c X t ^ 2 * uSum (-2*c) X t * wave t (-z)
        δ * (P : ℝ) ^ deg K * ((X : ℝ) ^ deg K) ^ 2 ≤ I.re ∧ I.im = 0) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z := by
  have hc' : geoConst K < |((-2*c : ℤ) : ℝ)| := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hc, abs_nonneg (c : ℝ)]
  have hpc : PrimePowerBound K c := prime_power_estimate hc
  have hpd : PrimePowerBound K (-2*c) := prime_power_estimate hc'
  have hsq := eventual_square_bounds K c κ (pSum_parseval_bound K c) (uSum_parseval_bound K)
  refine triple_of_positive_circle (positive_circle hk hf hg hm hpc hpd hsq z ?_ hintegral)
    (primes_of_pSum_pos c z)
  intro Q hQ
  exact hseries (centers K Q) (zero_mem_centers K hQ) (fun _ hr => (mem_centers.mp hr).1)

theorem ternary_of_estimates {p : ℕ} [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] (hp : p = 8)
    {c : ℤ} {κ : ℝ} (hk : 0 < κ) (hc : geoConst K < |(c : ℝ)|)
    (hmajor : MajorEstimate K c κ) (hmajor' : MajorEstimate K (-2*c) κ)
    (hminor : MinorEstimate K (-2*c)) (z : 𝓞 K) (f : 𝓞 K →+* ZMod 2) (hz : f z = 1) :
    ∃ p q r : 𝓞 K, Prime p ∧ Prime q ∧ Prime r ∧ p + q + r = z :=
  ternary_of_fourier_bounds hk hc hmajor hmajor' hminor z
    (fun S hS hord => singular_lower hp S hS hord z f hz) (near_uSum_lower c z)

end CMGold
end

end
