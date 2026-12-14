import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.RichPlane

/-!
# A common approximation from a two-dimensional family of lifts

The labels need not be primitive. For a pair attaining the largest determinant D,
project onto the two determinants against this pair. The product of a nonzero
horizontal gap and any nonzero vertical gap within a fibre is at least D times
the denominator of the primitive plane.
-/

namespace Worst23.Plane

open Finset WnqmGoldbach19.RichPlane

variable {ι : Type*} {P : Finset ι} {s t j : ι → ℤ}

private lemma spaced (P : Finset ι) (f : ι → ℤ) {d L U : ℤ} (h : L ≤ U + d)
    (hb : ∀ i ∈ P, L ≤ f i ∧ f i ≤ U)
    (hg : ∀ i ∈ P, ∀ k ∈ P, i ≠ k → d ≤ |f i - f k|) :
    (P.card : ℤ) * d ≤ U - L + d := by
  classical
  induction P using Finset.strongInductionOn generalizing U with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl | hp
    · rw [card_empty, Nat.cast_zero, zero_mul]
      omega
    obtain ⟨a, ha, hm⟩ := P.exists_max_image f hp
    have hba := hb a ha
    have hr : ∀ i ∈ P.erase a, L ≤ f i ∧ f i ≤ U - d := by
      intro i hi
      obtain ⟨hne, hip⟩ := mem_erase.mp hi
      have hgap := hg a ha i hip hne.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hm i hip))] at hgap
      exact ⟨(hb i hip).1, by omega⟩
    have hrest := ih (P.erase a) (erase_ssubset ha) (U := U - d) (by omega) hr
      (fun i hi k hk => hg i (mem_of_mem_erase hi) k (mem_of_mem_erase hk))
    rw [← card_erase_add_one ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

private lemma slices (P : Finset ι) (X Y : ι → ℤ) {D q d : ℤ}
    (hq : 0 < q) (hqd : q ≤ d) (hdD : d ≤ D)
    (hx : ∀ i ∈ P, |X i| ≤ D) (hy : ∀ i ∈ P, |Y i| ≤ D)
    (hgap : ∀ i ∈ P, ∀ k ∈ P, X i ≠ X k → d ≤ |X i - X k|)
    (hfibre : ∀ i ∈ P, ∀ k ∈ P, i ≠ k → X i = X k → D * q ≤ d * |Y i - Y k|) :
    (P.card : ℤ) * q ≤ 9 * D := by
  have hd := hq.trans_le hqd
  have hD := hd.trans_le hdD
  have hcols : ((P.image X).card : ℤ) * d ≤ D - -D + d := by
    refine spaced _ id (by omega) ?_ ?_
    · intro x hx'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
      exact abs_le.mp (hx i hi)
    · intro x hx' y hy' hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy'
      exact hgap i hi k hk hne
  have hf (x : ℤ) : ((P.filter fun i => X i = x).card : ℤ) * q ≤ 3 * d := by
    have h := spaced (P.filter fun i => X i = x) (fun i => d * Y i)
      (d := D * q) (L := -(d * D)) (U := d * D)
      (by linarith only [mul_pos hd hD, mul_pos hD hq]) (by
        intro i hi
        apply abs_le.mp
        rw [abs_mul, abs_of_pos hd]
        exact mul_le_mul_of_nonneg_left (hy i (mem_filter.mp hi).1) hd.le) (by
        intro i hi k hk hne
        obtain ⟨hi, hxi⟩ := mem_filter.mp hi
        obtain ⟨hk, hxk⟩ := mem_filter.mp hk
        rw [← mul_sub, abs_mul, abs_of_pos hd]
        exact hfibre i hi k hk hne (hxi.trans hxk.symm))
    apply le_of_mul_le_mul_left _ hD
    linarith only [h, mul_le_mul_of_nonneg_left hqd hD.le]
  have split : P.card = ∑ x ∈ P.image X, (P.filter fun i => X i = x).card :=
    card_eq_sum_card_fiberwise (f := X) fun _ hi => mem_image_of_mem X hi
  rw [split, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ _x ∈ P.image X, 3 * d := sum_le_sum fun x _ => hf x
    _ ≤ 9 * D := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [hcols, hdD]

private lemma dvd_gap {z q : ℤ} (hz : z ≠ 0) (h : q ∣ z) : q ≤ |z| :=
  Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr h)

/-- A largest oriented determinant controls the cardinality even for repeated
directions. Only the label pairs must be distinct. -/
theorem card_det {q : ℤ} (hq : 0 < q)
    (hinj : Set.InjOn (fun i => (s i, t i)) (P : Set ι))
    (hdvd : ∀ i ∈ P, ∀ k ∈ P, q ∣ s i * t k - t i * s k)
    (hpair : ∃ i ∈ P, ∃ k ∈ P, s i * t k - t i * s k ≠ 0) :
    ∃ a ∈ P, ∃ b ∈ P, 0 < s a * t b - t a * s b ∧
      (P.card : ℤ) * q ≤ 9 * (s a * t b - t a * s b) := by
  classical
  let F := fun i k => s i * t k - t i * s k
  obtain ⟨u, hu, v, hv, huv⟩ := hpair
  obtain ⟨⟨a, b⟩, hab, hm⟩ := (P ×ˢ P).exists_max_image (fun p => F p.1 p.2)
    ⟨(u, v), mem_product.mpr ⟨hu, hv⟩⟩
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  let D := F a b
  have hmax (i) (hi : i ∈ P) (k) (hk : k ∈ P) : |F i k| ≤ D := by
    refine abs_le.mpr ⟨?_, hm (i, k) (mem_product.mpr ⟨hi, hk⟩)⟩
    have h : F k i ≤ D := hm (k, i) (mem_product.mpr ⟨hk, hi⟩)
    rw [show F k i = -F i k by unfold F; ring] at h
    omega
  have hD : 0 < D := (abs_pos.mpr huv).trans_le (hmax u hu v hv)
  refine ⟨a, ha, b, hb, hD, ?_⟩
  let X := F a
  let Y := F b
  have hxa : X a = 0 := by unfold X F; ring
  have hne : X b ≠ X a := by rw [hxa]; exact hD.ne'
  let G := (P ×ˢ P).filter fun p => X p.1 ≠ X p.2
  obtain ⟨⟨l, r⟩, hlr, hmin⟩ := G.exists_min_image (fun p => |X p.1 - X p.2|)
    ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hne⟩⟩
  obtain ⟨hlr, hxr⟩ := mem_filter.mp hlr
  obtain ⟨hl, hr⟩ := mem_product.mp hlr
  let d := |X l - X r|
  have gap (i) (hi : i ∈ P) (k) (hk : k ∈ P) (h : X i ≠ X k) : d ≤ |X i - X k| :=
    hmin (i, k) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hk⟩, h⟩)
  have hqd : q ≤ d := dvd_gap (sub_ne_zero.mpr hxr)
    (dvd_sub (hdvd a ha l hl) (hdvd a ha r hr))
  have hdD : d ≤ D := by
    have h := gap b hb a ha hne
    rw [hxa, sub_zero, abs_of_pos (show 0 < X b from hD)] at h
    exact h
  refine slices P X Y hq hqd hdD (hmax a ha) (hmax b hb) gap ?_
  intro i hi k hk hik hx
  have hy : Y i ≠ Y k := by
    intro he
    apply hik
    apply hinj hi hk
    apply Prod.ext
    · change s i = s k
      apply mul_left_cancel₀ hD.ne'
      dsimp only [D, X, Y, F] at hx he ⊢
      linear_combination s b * hx - s a * he
    · change t i = t k
      apply mul_left_cancel₀ hD.ne'
      dsimp only [D, X, Y, F] at hx he ⊢
      linear_combination t b * hx - t a * he
  have hid : (X l - X r) * (Y i - Y k) =
      D * ((F l i - F r i) - (F l k - F r k)) := by
    dsimp only [D, X, Y, F] at hx ⊢
    linear_combination (s b * t l - t b * s l - (s b * t r - t b * s r)) * hx
  have hdiv : D * q ∣ (X l - X r) * (Y i - Y k) := by
    rw [hid]
    exact mul_dvd_mul_left D (dvd_sub (dvd_sub (hdvd l hl i hi) (hdvd r hr i hi))
      (dvd_sub (hdvd l hl k hk) (hdvd r hr k hk)))
  rw [show d = |X l - X r| from rfl, ← abs_mul]
  exact dvd_gap (mul_ne_zero (sub_ne_zero.mpr hxr) (sub_ne_zero.mpr hy)) hdiv

variable {A B x y : ℝ}

private lemma minor_le {a b c d R S : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ S)
    (hc : |c| ≤ R) (hd : |d| ≤ S) : |a * b - c * d| ≤ 2 * R * S := by
  have hr := (abs_nonneg a).trans ha
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) hr)
    (mul_le_mul hc hd (abs_nonneg _) hr)).trans_eq (by ring)

/-- Signed-box version of `WnqmGoldbach19.RichPlane.fine_plane_eq`. -/
private lemma signed_plane_eq (hsmall : 6 * A ^ 2 < B)
    (hs : ∀ i ∈ P, |(s i : ℝ)| ≤ A) (ht : ∀ i ∈ P, |(t i : ℝ)| ≤ A)
    (he : ∀ i ∈ P, |(s i : ℝ) * x - t i * y - j i| ≤ 1 / B)
    {a b c : ι} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    s c * (j a * t b - t a * j b) - t c * (j a * s b - s a * j b) =
      (s a * t b - t a * s b) * j c := by
  have hB : 0 < B := lt_of_le_of_lt (by positivity) hsmall
  let F := fun i k => (s i : ℝ) * t k - t i * s k
  let e := fun i => (s i : ℝ) * x - t i * y - j i
  have term (i) (hi : i ∈ P) (k) (hk : k ∈ P) (l) (hl : l ∈ P) :
      |F i k * e l| < 1 / 3 := by
    have hd : |F i k| ≤ 2 * A ^ 2 :=
      (minor_le (hs i hi) (ht k hk) (ht i hi) (hs k hk)).trans_eq (by ring)
    rw [abs_mul]
    refine (mul_le_mul hd (he l hl) (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ hB]
    linarith only [hsmall]
  let D := s c * (j a * t b - t a * j b) - t c * (j a * s b - s a * j b) -
    (s a * t b - t a * s b) * j c
  have expand : (D : ℝ) = F b c * e a + F c a * e b + F a b * e c := by
    dsimp only [D, F, e]
    push_cast
    ring
  have hD : |(D : ℝ)| < 1 := by
    rw [expand]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [abs_add_le (F b c * e a) (F c a * e b), term b hb c hc a ha,
      term c hc a ha b hb, term a ha b hb c hc]
  have hZ : |D| < 1 := by exact_mod_cast hD
  have hzero : D = 0 := by have := abs_lt.mp hZ; omega
  exact sub_eq_zero.mp hzero

private lemma improve {D q N z : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hD : 0 < D)
    (hn : 0 ≤ N) (hc : N * q ≤ 9 * D) (hz : |D * z| ≤ 2 * A * (q * (1 / B))) :
    N * |z| ≤ 18 * A / B := by
  rw [abs_mul, abs_of_pos hD] at hz
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = N * (D * |z|) := by ring
    _ ≤ N * (2 * A * (q * (1 / B))) := mul_le_mul_of_nonneg_left hz hn
    _ = (N * q) * (2 * A * (1 / B)) := by ring
    _ ≤ (9 * D) * (2 * A * (1 / B)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- The entire centred box lies in one primitive plane. The same pair used in
`card_det` gives both error bounds by elimination, with no coprimality of labels. -/
theorem primitive_approx (hsmall : 6 * A ^ 2 < B)
    (hs : ∀ i ∈ P, |(s i : ℝ)| ≤ A) (ht : ∀ i ∈ P, |(t i : ℝ)| ≤ A)
    (he : ∀ i ∈ P, |(s i : ℝ) * x - t i * y - j i| ≤ 1 / B)
    (hinj : Set.InjOn (fun i => (s i, t i)) (P : Set ι))
    (hpair : ∃ i ∈ P, ∃ k ∈ P, s i * t k - t i * s k ≠ 0) :
    ∃ h u v : ℤ, 0 < h ∧ Primitive h u v ∧ (∀ i ∈ P, s i * u - t i * v = h * j i) ∧
      (P.card : ℝ) * h ≤ 18 * A ^ 2 ∧
      (P.card : ℝ) * |(h : ℝ) * x - u| ≤ 18 * A / B ∧
      (P.card : ℝ) * |(h : ℝ) * y - v| ≤ 18 * A / B := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := hpair
  obtain ⟨h, u, v, hh, hp, hpl⟩ := primitive_plane_of_eq hab
    (fun _ hi => signed_plane_eq hsmall hs ht he ha₀ hb₀ hi)
  obtain ⟨a, ha, b, hb, hD, hc⟩ := card_det hh hinj
    (fun i hi k hk => hp.dvd_det (hpl i hi) (hpl k hk)) ⟨a₀, ha₀, b₀, hb₀, hab⟩
  have hA := (abs_nonneg _).trans (hs a ha)
  have hB : 0 < B := lt_of_le_of_lt (by positivity) hsmall
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  let D := (s a : ℝ) * t b - t a * s b
  have hD' : 0 < D := by unfold D; exact_mod_cast hD
  have hc' : (P.card : ℝ) * h ≤ 9 * D := by unfold D; exact_mod_cast hc
  let e := fun i => (h : ℝ) * (s i * x - t i * y - j i)
  have err (i) (hi : i ∈ P) : |e i| ≤ (h : ℝ) * (1 / B) := by
    rw [show e i = _ from rfl, abs_mul, abs_of_pos hh']
    exact mul_le_mul_of_nonneg_left (he i hi) hh'.le
  have ea : (s a : ℝ) * u - t a * v = h * (j a : ℝ) := by exact_mod_cast hpl a ha
  have eb : (s b : ℝ) * u - t b * v = h * (j b : ℝ) := by exact_mod_cast hpl b hb
  refine ⟨h, u, v, hh, hp, hpl, ?_, ?_, ?_⟩
  · have hminor : |D| ≤ 2 * A * A := minor_le (hs a ha) (ht b hb) (ht a ha) (hs b hb)
    rw [abs_of_pos hD'] at hminor
    linarith only [hc', hminor]
  · apply improve hA hB hD' (Nat.cast_nonneg _) hc'
    rw [show D * ((h : ℝ) * x - u) = (t b : ℝ) * e a - t a * e b by
      dsimp only [D, e]
      linear_combination -(t b : ℝ) * ea + (t a : ℝ) * eb]
    exact minor_le (ht b hb) (err a ha) (ht a ha) (err b hb)
  · apply improve hA hB hD' (Nat.cast_nonneg _) hc'
    rw [show D * ((h : ℝ) * y - v) = (s b : ℝ) * e a - s a * e b by
      dsimp only [D, e]
      linear_combination -(s b : ℝ) * ea + (s a : ℝ) * eb]
    exact minor_le (hs b hb) (err a ha) (hs a ha) (err b hb)

/-- FareyMax (13), also valid with a dyadic lower bound `J` on the number of lifts. -/
theorem simultaneous {J : ℝ} (hJ : 0 < J) (hJP : J ≤ P.card) (hsmall : 6 * A ^ 2 < B)
    (hs : ∀ i ∈ P, |(s i : ℝ)| ≤ A) (ht : ∀ i ∈ P, |(t i : ℝ)| ≤ A)
    (he : ∀ i ∈ P, |(s i : ℝ) * x - t i * y - j i| ≤ 1 / B)
    (hinj : Set.InjOn (fun i => (s i, t i)) (P : Set ι))
    (hpair : ∃ i ∈ P, ∃ k ∈ P, s i * t k - t i * s k ≠ 0) :
    ∃ h u v : ℤ, 0 < h ∧ (h : ℝ) ≤ 18 * A ^ 2 / J ∧
      |(h : ℝ) * x - u| ≤ 18 * A / (B * J) ∧ |(h : ℝ) * y - v| ≤ 18 * A / (B * J) := by
  obtain ⟨h, u, v, hh, _, _, hc, hx, hy⟩ := primitive_approx hsmall hs ht he hinj hpair
  refine ⟨h, u, v, hh, (le_div_iff₀' hJ).mpr ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hJP (by exact_mod_cast hh.le)).trans hc
  · rw [← div_div, le_div_iff₀' hJ]
    exact (mul_le_mul_of_nonneg_right hJP (abs_nonneg _)).trans hx
  · rw [← div_div, le_div_iff₀' hJ]
    exact (mul_le_mul_of_nonneg_right hJP (abs_nonneg _)).trans hy


end Worst23.Plane
