import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.BoxPNT
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.VaughanMinor
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Singular

/-! Circle-method assembly for a fixed totally-positive center pair `(a₁, a₃) : 𝓞 K7 × 𝓞 K7`:
finite-grid orthogonality, Parseval, uniform singular integral for all targets `z` within
height `X / 2` of `(2 * a₁ + a₃) * X`, and `pair_ternary` yielding strictly totally-positive
primes `p₁ + p₂ + p₃ = z` uniformly for `X ≥ X₀`. -/

open NumberField Filter CMGold CMGold.MajorMethod
open scoped Classical

noncomputable section

namespace Shanks7

/-! ### Finite-grid orthogonality and Parseval for `boxA a X` -/

private lemma sum_tors_add7 {P : ℕ} {u : Fr K7} (hu : u ∈ tors K7 P)
    {G : Type*} [AddCommMonoid G] (f : Fr K7 → G) :
    (∑ t ∈ tors K7 P, f (t + u)) = ∑ t ∈ tors K7 P, f t :=
  Finset.sum_bij' (fun t _ => t + u) (fun t _ => t - u)
    (fun _ ht => add_mem_tors ht hu) (fun _ ht => sub_mem_tors ht hu)
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)

private lemma exists_tors_wave_ne_one7 {P : ℕ} {x : 𝓞 K7} (hP : 0 < P)
    (hx : ht x < P) (hx0 : x ≠ 0) :
    ∃ u ∈ tors K7 P, wave u x ≠ 1 := by
  let _ : NeZero P := ⟨hP.ne'⟩
  obtain ⟨i, hi⟩ : ∃ i, coord x i ≠ 0 := by
    by_contra! h
    exact hx0 (coord_ext (fun j => (h j).trans (coord_zero j).symm))
  let u : Fr K7 := ZMod.toAddCircle.comp ((Int.castAddHom (ZMod P)).comp
    ((RingOfIntegers.basis K7).coord i).toAddMonoidHom)
  have hu (y : 𝓞 K7) : u y = ZMod.toAddCircle (coord y i : ZMod P) := rfl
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

private lemma sum_wave_tors7 {P : ℕ} {x : 𝓞 K7} (hP : 0 < P) (hx : ht x < P) :
    (∑ t ∈ tors K7 P, wave t x) = if x = 0 then (P : ℂ) ^ deg K7 else 0 := by
  by_cases h : x = 0
  · simp [h, wave_zero, card_tors K7 hP]
  obtain ⟨u, hu, hne⟩ := exists_tors_wave_ne_one7 hP hx h
  rw [ite_eq_right h]
  have he := sum_tors_add7 hu (fun t => wave t x)
  simp only [wave_add_left, ← Finset.sum_mul] at he
  apply (mul_eq_zero.mp (show (∑ t ∈ tors K7 P, wave t x) * (wave u x - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right
  exact sub_ne_zero.mpr hne

private lemma sum_norm_sq_wave7 {P : ℕ} (hP : 0 < P) (S : Finset (𝓞 K7)) (f : 𝓞 K7 → ℂ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ht (x - y) < P) :
    (∑ t ∈ tors K7 P, ‖∑ x ∈ S, f x * wave t x‖ ^ 2) =
      (P : ℝ) ^ deg K7 * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  have hxy (y : 𝓞 K7) (hy : y ∈ S) :
      (∑ t ∈ tors K7 P, f x * wave t x * (starRingEnd ℂ) (f y * wave t y)) =
        f x * (starRingEnd ℂ) (f y) * (if x = y then (P : ℂ) ^ deg K7 else 0) := by
    rw [← sub_eq_zero (a := x) (b := y), ← sum_wave_tors7 hP (hs x hx y hy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, wave_sub, Complex.star_def]; ring
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [hxy x hx, ite_eq_left rfl, mul_comm]
  · intro y hy hne
    rw [hxy y hy, ite_eq_right (Ne.symm hne), mul_zero]

private lemma expSumA_parseval {P X : ℕ} (hP : 2 * X < P) (f : 𝓞 K7 → ℝ) (a : 𝓞 K7) :
    (∑ t ∈ tors K7 P, ‖expSumA f a X t‖ ^ 2) =
      (P : ℝ) ^ deg K7 * ∑ x ∈ boxA a X, (f x * bumpA a X x) ^ 2 := by
  have hs (x : 𝓞 K7) (hx : x ∈ boxA a X) (y : 𝓞 K7) (hy : y ∈ boxA a X) : ht (x - y) < P := by
    have hp : 2 * (X : ℝ) < P := by exact_mod_cast hP
    have h := ht_sub_le (x - centerA a X) (y - centerA a X)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, mem_boxA.mp hx, mem_boxA.mp hy, hp]
  simpa only [expSumA, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    sum_norm_sq_wave7 (by omega : 0 < P) (boxA a X) (fun x => ((f x * bumpA a X x : ℝ) : ℂ)) hs

private lemma sum_tors_triple7 {P : ℕ} (hP : 0 < P) (S D : Finset (𝓞 K7)) (f g : 𝓞 K7 → ℂ)
    (z : 𝓞 K7) (hg : ∀ w ∉ D, g w = 0)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ D, ht (x + y + w - z) < P) :
    (∑ t ∈ tors K7 P, (∑ x ∈ S, f x * wave t x) ^ 2 *
      (∑ w ∈ D, g w * wave t w) * wave t (-z)) =
      (P : ℂ) ^ deg K7 * ∑ x ∈ S, ∑ y ∈ S, f x * f y * g (z - (x + y)) := by
  have hterm (t : Fr K7) :
      (∑ x ∈ S, f x * wave t x) ^ 2 * (∑ w ∈ D, g w * wave t w) * wave t (-z) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ D, f x * f y * g w * wave t (x + y + w - z) := by
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    simp only [sub_eq_add_neg, wave_add]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ w ∈ D, if w = z - (x + y) then (P : ℂ) ^ deg K7 * (f x * f y * g w) else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.mul_sum, sum_wave_tors7 hP (hs x hx y hy w hw)]
      have h : x + y + w - z = 0 ↔ w = z - (x + y) := by
        rw [sub_eq_zero, eq_sub_iff_add_eq, add_comm w]
      rw [h]; split <;> ring
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hn; rw [hg _ hn, mul_zero, mul_zero]

private lemma expSumA_triple {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (f : 𝓞 K7 → ℝ) (a₁ a₃ z : 𝓞 K7)
    (hz : ht (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2) :
    (∑ t ∈ tors K7 P, (expSumA f a₁ X t) ^ 2 * expSumA f a₃ X t * wave t (-z)) =
      (((P : ℝ) ^ deg K7 * ∑ x ∈ boxA a₁ X, ∑ y ∈ boxA a₁ X,
      (f x * bumpA a₁ X x) * (f y * bumpA a₁ X y) *
        (f (z - (x + y)) * bumpA a₃ X (z - (x + y))) : ℝ) : ℂ) := by
  refine (sum_tors_triple7 (by omega : 0 < P) (boxA a₁ X) (boxA a₃ X)
    (fun x => ((f x * bumpA a₁ X x : ℝ) : ℂ))
    (fun x => ((f x * bumpA a₃ X x : ℝ) : ℂ)) z ?_ ?_).trans ?_
  · intro w hw
    rw [bumpA_eq_zero_of_notMem_boxA hX hw]; simp
  · intro x hx y hy w hw
    have hp : 10 * (X : ℝ) ≤ P := by exact_mod_cast hP
    have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    have heq : x + y + w - z =
        ((x - centerA a₁ X) + (y - centerA a₁ X) + (w - centerA a₃ X)) -
          (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) := by
      unfold centerA; ring
    rw [heq]
    have h1 := ht_add_le (x - centerA a₁ X) (y - centerA a₁ X)
    have h2 := ht_add_le ((x - centerA a₁ X) + (y - centerA a₁ X)) (w - centerA a₃ X)
    have h3 := ht_sub_le ((x - centerA a₁ X) + (y - centerA a₁ X) + (w - centerA a₃ X))
      (z - (2 * a₁ + a₃) * (X : 𝓞 K7))
    linarith only [h1, h2, h3, mem_boxA.mp hx, mem_boxA.mp hy, mem_boxA.mp hw, hz, hp, hpos]
  · simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma expSumA_parseval_le {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (f : 𝓞 K7 → ℝ) (a : 𝓞 K7) {B : ℝ} (hB : ∀ x ∈ boxA a X, |f x| ≤ B) :
    (∑ t ∈ tors K7 P, ‖expSumA f a X t‖ ^ 2) ≤
      3 ^ deg K7 * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 * B ^ 2 := by
  rw [expSumA_parseval (by omega : 2 * X < P)]
  have hsum :
      (∑ x ∈ boxA a X, (f x * bumpA a X x) ^ 2) ≤ ((boxA a X).card : ℝ) * B ^ 2 := by
    have hterm (x : 𝓞 K7) (hx : x ∈ boxA a X) : (f x * bumpA a X x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (bumpA_nonneg a X x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bumpA_le_one a X x)).trans (hB x hx)
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have h := hsum.trans (mul_le_mul_of_nonneg_right (card_boxA_le_volume a hX) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (P : ℝ) ^ deg K7)).trans
    (by ring_nf; exact le_rfl)

private lemma uSumA_parseval_le {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P) (a : 𝓞 K7) :
    (∑ t ∈ tors K7 P, ‖uSumA a X t‖ ^ 2) ≤
      3 ^ deg K7 * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 := by
  simpa only [uSumA, one_pow, mul_one] using
    expSumA_parseval_le hX hP (fun _ : 𝓞 K7 => (1 : ℝ)) a (B := 1) (by simp)

private lemma pwt_boxA_bound (a : 𝓞 K7) :
    ∀ᶠ X : ℕ in atTop, ∀ x ∈ boxA a X, |pwt x| ≤ 2 * (deg K7 : ℝ) * Real.log X := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (geoConst K7 * (1 + ht a)))] with X hX x hx
  have hlog := Real.log_natCast_nonneg X
  unfold pwt
  split
  · rename_i hp
    have hpos : (0 : ℝ) < nrm x := by
      exact_mod_cast Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hp.ne_zero)
    have hnorm : (nrm x : ℝ) ≤ ((X : ℝ) ^ 2) ^ deg K7 := by
      refine (nrm_le_ht x).trans (pow_le_pow_left₀
        (mul_nonneg (geoConst_pos K7).le (ht_nonneg _)) ?_ _)
      rw [sq]
      have hb := mul_le_mul_of_nonneg_left (ht_le_of_mem_boxA hx) (geoConst_pos K7).le
      rw [← mul_assoc] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg X))
    have h := Real.log_le_log hpos hnorm
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    linarith
  · rw [abs_zero]; positivity

private lemma pSumA_parseval_bound (a : 𝓞 K7) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      (∑ t ∈ tors K7 P, ‖pSumA a X t‖ ^ 2) ≤
        C * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 * (Real.log (X : ℝ)) ^ 2 := by
  have hd : (0 : ℝ) < deg K7 := Nat.cast_pos.mpr (deg_pos K7)
  refine ⟨3 ^ deg K7 * (2 * (deg K7 : ℝ)) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, pwt_boxA_bound a] with X hX hB P hP
  exact (expSumA_parseval_le hX hP pwt a hB).trans (by ring_nf; exact le_rfl)

/-! ### Uniform singular integral on `(tors K7 P).filter (near Q X)` -/

private lemma uSumA_shift_bound (a : 𝓞 K7) {X : ℕ} (hX : 0 < X) (t : Fr K7) (e : 𝓞 K7)
    (he : ht e = 1) :
    ‖wave t e - 1‖ * ‖uSumA a X t‖ ≤ 2 * ((boxA a X).card : ℝ) / X := by
  let B := boxA a X
  let D := B.image (fun x => x + e)
  let T := B ∪ D
  have hB : B ⊆ T := Finset.subset_union_left
  have hD : D ⊆ T := Finset.subset_union_right
  have H : uSumA a X t = ∑ x ∈ B, (bumpA a X x : ℂ) * wave t x := by
    simp only [uSumA, expSumA, one_mul, B]
  have H₀ : uSumA a X t = ∑ x ∈ T, (bumpA a X x : ℂ) * wave t x := by
    rw [H]
    refine Finset.sum_subset hB fun x _ hx => ?_
    rw [bumpA_eq_zero_of_notMem_boxA hX hx, Complex.ofReal_zero, zero_mul]
  have H₁ : wave t e * uSumA a X t = ∑ x ∈ T, (bumpA a X (x - e) : ℂ) * wave t x := by
    have hs : (∑ x ∈ D, (bumpA a X (x - e) : ℂ) * wave t x) =
        ∑ x ∈ T, (bumpA a X (x - e) : ℂ) * wave t x := by
      refine Finset.sum_subset hD fun x _ hx => ?_
      have hn : x - e ∉ B := fun h => hx (Finset.mem_image.mpr ⟨_, h, sub_add_cancel x e⟩)
      rw [bumpA_eq_zero_of_notMem_boxA hX hn, Complex.ofReal_zero, zero_mul]
    rw [H, ← hs, Finset.mul_sum]
    unfold D
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_right, wave_add]; ring
  have ht' : (T.card : ℝ) ≤ 2 * (B.card : ℝ) := by
    have hcard : D.card ≤ B.card := Finset.card_image_le
    have hle : T.card ≤ 2 * B.card := by
      have h := Finset.card_union_le B D; dsimp [T]; omega
    exact_mod_cast hle
  rw [← norm_mul, sub_mul, one_mul, H₁, H₀, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ T, (1 : ℝ) / X := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← sub_mul, norm_mul, norm_wave, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have h := bumpA_lipschitz a X (x - e) x
      rwa [show x - e - x = -e by abel, ht_neg, he] at h
    _ = (T.card : ℝ) / X := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right ht' (Nat.cast_nonneg _)

private lemma norm_uSumA_le_of_not_near (a : 𝓞 K7) {X Q : ℕ} {t : Fr K7} (hX : 0 < X)
    (hQ : 0 < Q) (ht : ¬ near Q X t) :
    ‖uSumA a X t‖ ≤ 3 ^ deg K7 * (X : ℝ) ^ deg K7 / Q := by
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [near, width_le_iff (by positivity)] at ht
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  let e := RingOfIntegers.basis K7 i
  have he : ht e = 1 := ht_basis i
  have h₂ := norm_wave_sub_one_ge t e
  have h₃ : 2 * ((Q : ℝ) / X) ≤ ‖wave t e - 1‖ := by linarith only [hi, h₂, norm_nonneg (t e)]
  have h₄ := (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (uSumA a X t))).trans
    (uSumA_shift_bound a hX t e he)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hX'] at h₄
  rw [le_div_iff₀ hQ']
  linarith only [h₄, card_boxA_le_volume a hX]

private lemma uSumA_tail_le (a₁ a₃ z : 𝓞 K7) {X Q P : ℕ}
    (hX : 0 < X) (hQ : 0 < Q) (hP : 10 * X ≤ P) :
    ‖∑ t ∈ (tors K7 P).filter (fun t => ¬ near Q X t),
        (uSumA a₁ X t) ^ 2 * uSumA a₃ X t * wave t (-z)‖ ≤
      (3 ^ deg K7) ^ 2 / (Q : ℝ) * (P : ℝ) ^ deg K7 * ((X : ℝ) ^ deg K7) ^ 2 := by
  let T := (tors K7 P).filter (fun t => ¬ near Q X t)
  let U := 3 ^ deg K7 * (X : ℝ) ^ deg K7 / Q
  have hU : 0 ≤ U := by unfold U; positivity
  have hs : (∑ t ∈ T, ‖uSumA a₁ X t‖ ^ 2) ≤ 3 ^ deg K7 * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 := by
    refine le_trans ?_ (uSumA_parseval_le hX hP a₁)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ t ∈ T, ‖uSumA a₁ X t‖ ^ 2 * U := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [norm_mul, norm_wave, mul_one, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (norm_uSumA_le_of_not_near a₃ hX hQ (Finset.mem_filter.mp ht).2) (sq_nonneg _)
    _ = (∑ t ∈ T, ‖uSumA a₁ X t‖ ^ 2) * U := (Finset.sum_mul _ _ _).symm
    _ ≤ (3 ^ deg K7 * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) * U :=
      mul_le_mul_of_nonneg_right hs hU
    _ = _ := by unfold U; ring

private lemma expSumA_neg (f : 𝓞 K7 → ℝ) (a : 𝓞 K7) (X : ℕ) (t : Fr K7) :
    expSumA f a X (-t) = star (expSumA f a X t) := by
  simp only [expSumA, wave_neg_left, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]

private lemma near_uSumA_im_eq_zero (a₁ a₃ z : 𝓞 K7) (Q X P : ℕ) :
    (∑ t ∈ (tors K7 P).filter (near Q X),
      (uSumA a₁ X t) ^ 2 * uSumA a₃ X t * wave t (-z)).im = 0 := by
  let T := (tors K7 P).filter (near Q X)
  let F : Fr K7 → ℂ := fun t => (uSumA a₁ X t) ^ 2 * uSumA a₃ X t * wave t (-z)
  have hs (t : Fr K7) (ht : t ∈ T) : -t ∈ T := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨neg_mem_tors h₁, by simpa only [near, width_neg] using h₂⟩
  have hf : (starRingEnd ℂ) (∑ t ∈ T, F t) = ∑ t ∈ T, F t := by
    rw [map_sum]
    refine Finset.sum_bij' (fun t _ => -t) (fun t _ => -t) hs hs
      (fun t _ => neg_neg t) (fun t _ => neg_neg t) ?_
    intro t _
    simp only [F, uSumA, expSumA_neg, wave_neg_left, Complex.star_def, map_mul, map_pow]
  have hi := congrArg Complex.im hf
  rw [Complex.conj_im] at hi
  change (∑ t ∈ T, F t).im = 0
  linarith

private lemma bumpA_quarter {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7} (hX : 0 < X)
    (hx : ht (x - centerA a X) ≤ (3 / 4 : ℝ) * X) : 1 / 4 ≤ bumpA a X x := by
  have h : ht (x - centerA a X) / X ≤ (3 : ℝ) / 4 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hX)).mpr (by linarith)
  exact (show (1 : ℝ) / 4 ≤ 1 - ht (x - centerA a X) / X by linarith).trans (le_max_right _ _)

private lemma bumpA_triple_lower (a₁ a₃ z : 𝓞 K7) {X : ℕ} (hX : 0 < X)
    (hz : ht (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2) :
    ((X : ℝ) ^ deg K7 / 8 ^ deg K7) ^ 2 / 64 ≤
      ∑ x ∈ boxA a₁ X, ∑ y ∈ boxA a₁ X,
        bumpA a₁ X x * bumpA a₁ X y * bumpA a₃ X (z - (x + y)) := by
  let I := (cube K7 (X / 8)).image (fun x => centerA a₁ X + x)
  have hrad : ((X / 8 : ℕ) : ℝ) ≤ (X : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (by omega : X / 8 * 8 ≤ X)
  have hmem (x : 𝓞 K7) (hx : x ∈ I) : ht (x - centerA a₁ X) ≤ (X : ℝ) / 8 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [add_sub_cancel_left]
    exact (mem_cube.mp hu).trans hrad
  have hsub : I ⊆ boxA a₁ X := fun x hx =>
    mem_boxA.mpr (by linarith [hmem x hx, Nat.cast_nonneg (α := ℝ) X])
  have hcard : (X : ℝ) ^ deg K7 / 8 ^ deg K7 ≤ (I.card : ℝ) := by
    unfold I
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_cube,
      div_le_iff₀ (by positivity), Nat.cast_pow, ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega : X ≤ (2 * (X / 8) + 1) * 8) (deg K7)
  let F := fun x y => bumpA a₁ X x * bumpA a₁ X y * bumpA a₃ X (z - (x + y))
  have hf (x y : 𝓞 K7) : 0 ≤ F x y :=
    mul_nonneg (mul_nonneg (bumpA_nonneg _ _ _) (bumpA_nonneg _ _ _)) (bumpA_nonneg _ _ _)
  have hw (x : 𝓞 K7) (hx : x ∈ I) (y : 𝓞 K7) (hy : y ∈ I) : 1 / 64 ≤ F x y := by
    have hxp := hmem x hx
    have hyp := hmem y hy
    have hpos : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have hxw := bumpA_quarter (x := x) (a := a₁) hX (by linarith only [hxp, hpos])
    have hyw := bumpA_quarter (x := y) (a := a₁) hX (by linarith only [hyp, hpos])
    have he : z - (x + y) - centerA a₃ X =
        (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) - ((x - centerA a₁ X) + (y - centerA a₁ X)) := by
      unfold centerA; ring
    have hww : 1 / 4 ≤ bumpA a₃ X (z - (x + y)) := by
      apply bumpA_quarter hX
      rw [he]
      have hxy := ht_add_le (x - centerA a₁ X) (y - centerA a₁ X)
      exact (ht_sub_le _ _).trans (by linarith only [hxp, hyp, hz, hxy])
    rw [show (1 : ℝ) / 64 = (1 / 4) * (1 / 4) * (1 / 4) by norm_num]
    exact mul_le_mul (mul_le_mul hxw hyw (by norm_num) (bumpA_nonneg _ _ _))
      hww (by norm_num) (mul_nonneg (bumpA_nonneg _ _ _) (bumpA_nonneg _ _ _))
  calc
    _ ≤ (I.card : ℝ) ^ 2 / 64 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard _) (by norm_num)
    _ = ∑ _ ∈ I, ∑ _ ∈ I, (1 : ℝ) / 64 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, F x y :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hw x hx y hy
    _ ≤ ∑ x ∈ I, ∑ y ∈ boxA a₁ X, F x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf x y
    _ ≤ ∑ x ∈ boxA a₁ X, ∑ y ∈ boxA a₁ X, F x y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => Finset.sum_nonneg fun y _ => hf x y

private lemma near_uSumA_lower_uniform (a₁ a₃ : 𝓞 K7) (A : ℕ) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ (P : ℕ) (z : 𝓞 K7), 10 * X ≤ P →
      ht (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2 →
      let I := ∑ t ∈ (tors K7 P).filter (near (scale A X) X),
        (uSumA a₁ X t) ^ 2 * uSumA a₃ X t * wave t (-z)
      δ * (P : ℝ) ^ deg K7 * ((X : ℝ) ^ deg K7) ^ 2 ≤ I.re ∧ I.im = 0 := by
  let δ : ℝ := (1 / (64 * (8 ^ deg K7) ^ 2)) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  let M : ℝ := (3 ^ deg K7) ^ 2 / δ
  have hM : 0 < M := by unfold M; positivity
  refine ⟨δ, hδ, ?_⟩
  have hlog : ∀ᶠ X : ℕ in atTop, M + 1 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (M + 1))
  filter_upwards [eventually_gt_atTop 0, hlog] with X hX hL P z hP hz
  refine ⟨?_, near_uSumA_im_eq_zero a₁ a₃ z _ _ _⟩
  have hQ : M ≤ (scale A X : ℝ) := by
    have h₁ : 1 ≤ Real.log (X : ℝ) := by linarith only [hL, hM]
    have h₂ : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ A := by
      simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ A from hA)
    have h₃ : Real.log (X : ℝ) ^ A < (scale A X : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hL, h₂, h₃]
  have hQpos : (0 : ℝ) < scale A X := hM.trans_le hQ
  have hsmall : (3 ^ deg K7) ^ 2 / (scale A X : ℝ) ≤ δ := by
    rw [div_le_iff₀ hQpos, mul_comm]
    exact (div_le_iff₀ hδ).mp hQ
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (P : ℝ) ^ deg K7))
    (sq_nonneg ((X : ℝ) ^ deg K7))
  have htail := (Complex.re_le_norm _).trans
    ((uSumA_tail_le a₁ a₃ z hX (Nat.cast_pos.mp hQpos) hP).trans hs)
  have hfull : (1 / (64 * (8 ^ deg K7) ^ 2)) * (P : ℝ) ^ deg K7 * ((X : ℝ) ^ deg K7) ^ 2 ≤
      (∑ t ∈ tors K7 P, (uSumA a₁ X t) ^ 2 * uSumA a₃ X t * wave t (-z)).re := by
    unfold uSumA
    rw [expSumA_triple hX hP _ a₁ a₃ z hz, Complex.ofReal_re]
    simp only [one_mul]
    have h := mul_le_mul_of_nonneg_left (bumpA_triple_lower a₁ a₃ z hX hz)
      (by positivity : 0 ≤ (P : ℝ) ^ deg K7)
    exact le_trans (by ring_nf; exact le_rfl) h
  rw [← Finset.sum_filter_add_sum_filter_not _ (near (scale A X) X), Complex.add_re] at hfull
  unfold δ at htail ⊢
  linarith only [htail, hfull]

/-! ### Rational centers and major/minor assembly -/

private def centers7 (Q : ℕ) : Finset (Fr K7) :=
  (Finset.Icc 1 Q).biUnion (tors K7)

private lemma mem_centers7 {Q : ℕ} {r : Fr K7} :
    r ∈ centers7 Q ↔ 0 < addOrderOf r ∧ addOrderOf r ≤ Q := by
  rw [centers7, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
    have hd := (mem_tors_iff_dvd hq0).mp hr
    exact ⟨Nat.pos_of_dvd_of_pos hd hq0, (Nat.le_of_dvd hq0 hd).trans hqQ⟩
  · rintro ⟨hr0, hrQ⟩
    exact ⟨addOrderOf r, Finset.mem_Icc.mpr ⟨hr0, hrQ⟩, (mem_tors_iff_dvd hr0).mpr dvd_rfl⟩

private lemma zero_mem_centers7 {Q : ℕ} (hQ : 0 < Q) : (0 : Fr K7) ∈ centers7 Q := by
  rw [mem_centers7, addOrderOf_zero]; exact ⟨one_pos, hQ⟩

private lemma centers7_card_le (Q : ℕ) : (centers7 Q).card ≤ Q ^ (deg K7 + 1) := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (tors K7 q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q ^ deg K7 := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
      rw [card_tors K7 hq0]
      exact Nat.pow_le_pow_left hqQ (deg K7)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, pow_succ']

private lemma center7_mem_tors {P Q : ℕ} {r : Fr K7} (hP : 0 < P) (hdiv : Q.factorial ∣ P)
    (hr : r ∈ centers7 Q) : r ∈ tors K7 P := by
  obtain ⟨hr0, hrQ⟩ := mem_centers7.mp hr
  exact (mem_tors_iff_dvd hP).mpr ((Nat.dvd_factorial hr0 hrQ).trans hdiv)

private lemma centers7_unique {Q X : ℕ} (hX : 0 < X) (hsep : 2 * (Q : ℝ) ^ 3 < (X : ℝ))
    {r s h k : Fr K7} (hr : r ∈ centers7 Q) (hs : s ∈ centers7 Q)
    (hh : near Q X h) (hk : near Q X k) (he : r + h = s + k) : r = s := by
  by_contra hne
  obtain ⟨hr0, hrQ⟩ := mem_centers7.mp hr
  obtain ⟨hs0, hsQ⟩ := mem_centers7.mp hs
  let m := addOrderOf r * addOrderOf s
  have hm : 0 < m := Nat.mul_pos hr0 hs0
  have hmQ : (m : ℝ) ≤ (Q : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul hrQ hsQ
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

private lemma major_sum7 (f : Fr K7 → ℂ) {P Q X : ℕ}
    (hP : 0 < P) (hdiv : Q.factorial ∣ P) (hX : 0 < X)
    (hsep : 2 * (Q : ℝ) ^ 3 < (X : ℝ)) :
    ∑ t ∈ (tors K7 P).filter (major Q X), f t =
      ∑ r ∈ centers7 Q, ∑ h ∈ (tors K7 P).filter (near Q X), f (r + h) := by
  let H := (tors K7 P).filter (near Q X)
  let g : Fr K7 × Fr K7 → Fr K7 := fun p => p.1 + p.2
  have hinj : Set.InjOn g ↑(centers7 Q ×ˢ H) := by
    rintro ⟨r, h⟩ hr ⟨s, k⟩ hs he
    obtain ⟨hr, hh⟩ := Finset.mem_product.mp hr
    obtain ⟨hs, hk⟩ := Finset.mem_product.mp hs
    change r + h = s + k at he
    have hrs : r = s := centers7_unique hX hsep hr hs (Finset.mem_filter.mp hh).2
      (Finset.mem_filter.mp hk).2 he
    subst s
    exact Prod.ext rfl (add_left_cancel he)
  have himg : (tors K7 P).filter (major Q X) = (centers7 Q ×ˢ H).image g := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ht, r, hr0, hrQ, hw⟩
      have hr := mem_centers7.mpr ⟨hr0, hrQ⟩
      have hh := sub_mem_tors ht (center7_mem_tors hP hdiv hr)
      exact ⟨(r, t - r), Finset.mem_product.mpr ⟨hr, Finset.mem_filter.mpr ⟨hh, hw⟩⟩,
        by dsimp [g]; abel⟩
    · rintro ⟨⟨r, h⟩, hm, rfl⟩
      obtain ⟨hr, hh⟩ := Finset.mem_product.mp hm
      obtain ⟨hhP, hhQ⟩ := Finset.mem_filter.mp hh
      obtain ⟨hr0, hrQ⟩ := mem_centers7.mp hr
      refine ⟨add_mem_tors (center7_mem_tors hP hdiv hr) hhP, r, hr0, hrQ, ?_⟩
      change width (r + h - r) ≤ _
      rw [add_sub_cancel_left]
      exact hhQ
  rw [himg, Finset.sum_image hinj, Finset.sum_product]

private lemma shifted_square_sum7 {P : ℕ} {r : Fr K7} (hr : r ∈ tors K7 P)
    (f : Fr K7 → ℂ) {H : Finset (Fr K7)} (hsub : H ⊆ tors K7 P) :
    ∑ h ∈ H, ‖f (r + h)‖ ^ 2 ≤ ∑ t ∈ tors K7 P, ‖f t‖ ^ 2 := by
  have hmem : H.image (r + ·) ⊆ tors K7 P := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
    exact add_mem_tors hr (hsub hh)
  calc
    _ = ∑ t ∈ H.image (r + ·), ‖f t‖ ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmem (fun _ _ _ => sq_nonneg _)

private def modelA (κ : ℝ) (a : 𝓞 K7) (X : ℕ) (r h : Fr K7) : ℂ :=
  (κ : ℂ) * ram r * uSumA a X h

private def primeTripleA (a₁ a₃ : 𝓞 K7) (X : ℕ) (z : 𝓞 K7) (t : Fr K7) : ℂ :=
  pSumA a₁ X t ^ 2 * pSumA a₃ X t * wave t (-z)

private def seriesPart7 (Q : ℕ) (z : 𝓞 K7) : ℂ :=
  ∑ r ∈ centers7 Q, ram r ^ 3 * wave r (-z)

private def integralPartA (a₁ a₃ : 𝓞 K7) (X P Q : ℕ) (z : 𝓞 K7) : ℂ :=
  ∑ t ∈ (tors K7 P).filter (near Q X), uSumA a₁ X t ^ 2 * uSumA a₃ X t * wave t (-z)

private def mainTermA (κ : ℝ) (a₁ a₃ : 𝓞 K7) (X P Q : ℕ) (z : 𝓞 K7) : ℂ :=
  (κ : ℂ) ^ 3 * seriesPart7 Q z * integralPartA a₁ a₃ X P Q z

private def SquareBoundsA (a₁ a₃ : 𝓞 K7) (κ : ℝ) (X P : ℕ) (D : ℝ) : Prop :=
  (∑ t ∈ tors K7 P, ‖pSumA a₁ X t‖ ^ 2) ≤ D ∧
  κ ^ 2 * (∑ t ∈ tors K7 P, ‖uSumA a₁ X t‖ ^ 2) ≤ D ∧
  κ ^ 2 * (∑ t ∈ tors K7 P, ‖uSumA a₃ X t‖ ^ 2) ≤ D

private def PrimeApproxA (a : 𝓞 K7) (κ : ℝ) (X Q : ℕ) (E : ℝ) : Prop :=
  ∀ r ∈ centers7 Q, ∀ h : Fr K7, near Q X h →
    ‖pSumA a X (r + h) - modelA κ a X r h‖ ≤ E

private lemma minor_for_primesA {a : 𝓞 K7} (hm : MinorEstimateA a) (hp : PrimePowerBoundA a) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ t : Fr K7,
      ¬ major (scale A X) X t → ‖pSumA a X t‖ ≤ 2 * skipBound K7 4 X := by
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
    _ = ‖(pSumA a X t - vSumA a X t) + vSumA a X t‖ := by rw [sub_add_cancel]
    _ ≤ ‖pSumA a X t - vSumA a X t‖ + ‖vSumA a X t‖ := norm_add_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hvp t) (hv t hsmall)

/-- Uniform ternary Goldbach theorem for any fixed totally-positive center pair `(a₁, a₃)`:
all targets `z` within height `X / 2` of `(2 * a₁ + a₃) * X` are sums of three strictly
totally-positive primes `p₁, p₂ ∈ boxA a₁ X`, `p₃ ∈ boxA a₃ X`, for all `X ≥ X₀`. -/
theorem pair_ternary (a₁ a₃ : 𝓞 K7)
    (h1 : ∀ v, geoConst K7 + 2 ≤ realVal a₁ v)
    (h3 : ∀ v, geoConst K7 + 2 ≤ realVal a₃ v) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ z : 𝓞 K7,
      ht (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2 →
      ∃ p₁ p₂ p₃ : 𝓞 K7,
        (∀ v, 0 < realVal p₁ v) ∧ (∀ v, 0 < realVal p₂ v) ∧ (∀ v, 0 < realVal p₃ v) ∧
        Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ p₁ + p₂ + p₃ = z := by
  have h1' : ∀ v, geoConst K7 + 1 ≤ realVal a₁ v := fun v => by linarith [h1 v]
  have h3' : ∀ v, geoConst K7 + 1 ≤ realVal a₃ v := fun v => by linarith [h3 v]
  let κ : ℝ := (dedekindZeta_residue K7)⁻¹
  have hk : 0 < κ := inv_pos.mpr (dedekindZeta_residue_pos K7)
  have hf : MajorEstimateA a₁ κ := box_major_estimateA h1
  have hg : MajorEstimateA a₃ κ := box_major_estimateA h3
  have hm : MinorEstimateA a₃ := minor_estimateA h3'
  have hpc : PrimePowerBoundA a₁ := prime_power_estimateA h1'
  have hpd : PrimePowerBoundA a₃ := prime_power_estimateA h3'
  obtain ⟨A, hA, hminor⟩ := minor_for_primesA hm hpd
  obtain ⟨Cp, hCp, hpep⟩ := pSumA_parseval_bound a₁
  let Cu : ℝ := 3 ^ deg K7
  let C : ℝ := Cp + κ ^ 2 * Cu + κ ^ 2 * Cu
  have hC : 0 < C := by unfold C Cu; positivity
  obtain ⟨δ, hδ, hI⟩ := near_uSumA_lower_uniform a₁ a₃ A hA
  let B := A * (deg K7 + 1) + 4
  have hcoeff : 0 < κ ^ 3 * (1 / 20 : ℝ) * δ := by positivity
  have hev_sq : ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 10 * X ≤ P →
      SquareBoundsA a₁ a₃ κ X P (C * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 * Real.log (X : ℝ) ^ 2) := by
    filter_upwards [hpep, eventually_gt_atTop 0, eventually_log_ge 1] with X hpX hX hL P hP
    have hCp' : Cp ≤ C := by unfold C Cu; linarith [mul_nonneg (sq_nonneg κ) (by positivity : (0 : ℝ) ≤ 3 ^ deg K7)]
    have hCu' : κ ^ 2 * Cu ≤ C := by unfold C Cu; linarith [hCp, mul_nonneg (sq_nonneg κ) (by positivity : (0 : ℝ) ≤ 3 ^ deg K7)]
    have hupp (u : ℝ) (hle : κ ^ 2 * u ≤ C) :
        κ ^ 2 * (u * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) ≤
          C * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 * Real.log (X : ℝ) ^ 2 := by
      rw [← mul_assoc, ← mul_assoc]
      exact le_trans (show κ ^ 2 * u * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 ≤
        C * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 by gcongr)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
    exact ⟨(hpX P hP).trans (by gcongr),
      (mul_le_mul_of_nonneg_left (uSumA_parseval_le hX hP a₁) (sq_nonneg κ)).trans (hupp Cu hCu'),
      (mul_le_mul_of_nonneg_left (uSumA_parseval_le hX hP a₃) (sq_nonneg κ)).trans (hupp Cu hCu')⟩
  have hev_pf : ∀ᶠ X : ℕ in atTop, PrimeApproxA a₁ κ X (scale A X) (2 * skipBound K7 B X) := by
    filter_upwards [hf A B, hpc B] with X hm' hp' r hr h hh
    obtain ⟨hr0, hrQ⟩ := mem_centers7.mp hr
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (vSumA a₁ X (r + h)) _).trans
      (add_le_add (hp' _) (hm' r h hr0 hrQ hh))
  have hev_pg : ∀ᶠ X : ℕ in atTop, PrimeApproxA a₃ κ X (scale A X) (2 * skipBound K7 B X) := by
    filter_upwards [hg A B, hpd B] with X hm' hp' r hr h hh
    obtain ⟨hr0, hrQ⟩ := mem_centers7.mp hr
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (vSumA a₃ X (r + h)) _).trans
      (add_le_add (hp' _) (hm' r h hr0 hrQ hh))
  have hall : ∀ᶠ X : ℕ in atTop, ∀ z : 𝓞 K7,
      ht (z - (2 * a₁ + a₃) * (X : 𝓞 K7)) ≤ (X : ℝ) / 2 →
      ∃ p₁ p₂ p₃ : 𝓞 K7,
        (∀ v, 0 < realVal p₁ v) ∧ (∀ v, 0 < realVal p₂ v) ∧ (∀ v, 0 < realVal p₃ v) ∧
        Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ p₁ + p₂ + p₃ = z := by
    filter_upwards [hminor, hev_sq, hI, hev_pf, hev_pg, scale_separated A, eventually_log_ge 1,
      eventually_gt_atTop 0, eventual_small_error K7 C hcoeff]
      with X hmi hsq hi hfc hgc hsep hL hX herr
    intro z hz
    let Q := scale A X
    let P := 10 * X * Q.factorial
    have hP : 10 * X ≤ P := Nat.le_mul_of_pos_right (10 * X) (Nat.factorial_pos Q)
    have hP0 : 0 < P := by omega
    have hdiv : Q.factorial ∣ P := dvd_mul_left _ _
    let D := C * (P : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 * Real.log (X : ℝ) ^ 2
    have hD : 0 ≤ D := by unfold D; positivity
    have hsqP := hsq P hP
    have hE_nn : 0 ≤ 2 * skipBound K7 B X := mul_nonneg (by norm_num) (skip_nonneg K7 B hL)
    have hmaj : ‖(∑ t ∈ (tors K7 P).filter (major Q X), primeTripleA a₁ a₃ X z t) -
        mainTermA κ a₁ a₃ X P Q z‖ ≤ (Q : ℝ) ^ (deg K7 + 1) * (4 * (2 * skipBound K7 B X) * D) := by
      unfold mainTermA seriesPart7 integralPartA
      have hfac : (κ : ℂ) ^ 3 * (∑ r ∈ centers7 Q, ram r ^ 3 * wave r (-z)) *
          (∑ h ∈ (tors K7 P).filter (near Q X), uSumA a₁ X h ^ 2 * uSumA a₃ X h * wave h (-z)) =
          ∑ r ∈ centers7 Q, ∑ h ∈ (tors K7 P).filter (near Q X),
            modelA κ a₁ X r h ^ 2 * modelA κ a₃ X r h * wave (r + h) (-z) := by
        rw [Finset.mul_sum (centers7 Q), Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [wave_add_left]; unfold modelA; ring
      rw [major_sum7 _ hP0 hdiv hX hsep, hfac, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _r ∈ centers7 Q, 4 * (2 * skipBound K7 B X) * D := by
          refine Finset.sum_le_sum fun r hr => ?_
          let H := (tors K7 P).filter (near Q X)
          have hsub : H ⊆ tors K7 P := Finset.filter_subset _ _
          have hram : ‖(κ : ℂ) * ram r‖ ≤ κ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
            exact mul_le_of_le_one_right hk.le (norm_ram_le_one r (mem_centers7.mp hr).1)
          refine sum_product_error H (fun h => pSumA a₁ X (r + h)) (fun h => pSumA a₃ X (r + h))
            (modelA κ a₁ X r) (modelA κ a₃ X r) (fun h => wave (r + h) (-z)) hE_nn
            (fun h hh => hfc r hr h (Finset.mem_filter.mp hh).2)
            (fun h hh => hgc r hr h (Finset.mem_filter.mp hh).2)
            (fun h _ => norm_wave _ _)
            ((shifted_square_sum7 (center7_mem_tors hP0 hdiv hr) (pSumA a₁ X) hsub).trans hsqP.1)
            ((scaled_square_sum (uSumA a₁ X) hsub hram le_rfl).trans hsqP.2.1)
            ((scaled_square_sum (uSumA a₃ X) hsub hram le_rfl).trans hsqP.2.2)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast centers7_card_le Q) (by positivity)
    have hmin : ‖∑ t ∈ (tors K7 P).filter (fun t => ¬ major Q X t), primeTripleA a₁ a₃ X z t‖ ≤
        (2 * skipBound K7 4 X) * D := by
      refine sum_minor_bound _ (pSumA a₁ X) (pSumA a₃ X) (fun t => wave t (-z))
        (mul_nonneg (by norm_num) (skip_nonneg K7 4 hL))
        (fun t ht => hmi t (Finset.mem_filter.mp ht).2) (fun t _ => norm_wave _ _) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun t _ _ => sq_nonneg ‖pSumA a₁ X t‖)).trans hsqP.1
    have hdiff : ‖(∑ t ∈ tors K7 P, primeTripleA a₁ a₃ X z t) - mainTermA κ a₁ a₃ X P Q z‖ ≤
        10 * skipBound K7 4 X * D := by
      rw [← Finset.sum_filter_add_sum_filter_not (tors K7 P) (major Q X)
        (primeTripleA a₁ a₃ X z), add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add hmaj hmin).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right (scale_skip K7 A (deg K7 + 1) hL) hD]
    have hser : (1 / 20 : ℝ) ≤ (seriesPart7 Q z).re :=
      singular_lower7 (centers7 Q) (zero_mem_centers7 (scale_pos hL))
        (fun r hr => (mem_centers7.mp hr).1) z
    obtain ⟨hint_re, hint_im⟩ := hi P z hP hz
    have hmain : (κ ^ 3 * (1 / 20) * δ) * (P : ℝ) ^ deg K7 * ((X : ℝ) ^ deg K7) ^ 2 ≤
        (mainTermA κ a₁ a₃ X P Q z).re := by
      simp only [mainTermA, integralPartA, Q, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hint_im, zero_mul, mul_zero, sub_zero]
      have h1_s := mul_le_mul_of_nonneg_left hser (pow_nonneg hk.le 3)
      have h2_s := mul_le_mul h1_s hint_re (by positivity)
        ((show 0 ≤ κ ^ 3 * (1 / 20 : ℝ) by positivity).trans h1_s)
      linarith only [h2_s]
    have hpos : 0 < (∑ t ∈ tors K7 P, primeTripleA a₁ a₃ X z t).re := by
      have hsmall := hdiff.trans_lt ((herr P hP0).trans_le hmain)
      have hreal := (Complex.abs_re_le_norm _).trans_lt hsmall
      rw [Complex.sub_re] at hreal
      linarith only [(abs_lt.mp hreal).1]
    -- Extract a nonzero prime triple from `boxA a₁ X × boxA a₁ X × boxA a₃ X`
    by_contra hno
    have hzero (x : 𝓞 K7) (hxB : x ∈ boxA a₁ X) (y : 𝓞 K7) (hyB : y ∈ boxA a₁ X) :
        (pwt x * bumpA a₁ X x) * (pwt y * bumpA a₁ X y) *
          (pwt (z - (x + y)) * bumpA a₃ X (z - (x + y))) = 0 := by
      by_cases hxP : Prime x
      · by_cases hyP : Prime y
        · by_cases hwP : Prime (z - (x + y))
          · by_cases hwB : z - (x + y) ∈ boxA a₃ X
            · exfalso
              exact hno ⟨x, y, z - (x + y),
                totallyPos_of_mem_boxA h1' hX hxB,
                totallyPos_of_mem_boxA h1' hX hyB,
                totallyPos_of_mem_boxA h3' hX hwB,
                hxP, hyP, hwP, add_sub_cancel _ _⟩
            · simp [bumpA_eq_zero_of_notMem_boxA hX hwB]
          · simp [pwt, hwP]
        · simp [pwt, hyP]
      · simp [pwt, hxP]
    unfold primeTripleA pSumA at hpos
    rw [expSumA_triple hX hP pwt a₁ a₃ z hz, Complex.ofReal_re] at hpos
    have hsum0 : (∑ x ∈ boxA a₁ X, ∑ y ∈ boxA a₁ X,
        (pwt x * bumpA a₁ X x) * (pwt y * bumpA a₁ X y) *
          (pwt (z - (x + y)) * bumpA a₃ X (z - (x + y)))) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => hzero x hx y hy
    rw [hsum0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  exact Filter.eventually_atTop.mp hall

end Shanks7
end
