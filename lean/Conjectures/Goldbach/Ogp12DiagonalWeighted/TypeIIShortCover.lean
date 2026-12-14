import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIILongCover

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

-- Section 1: Rational rows (ported from Ogp12FiWeighted/RationalRows.lean;
-- FourthMoment defs/theorems live in TypeIIPhysical, imported via TypeIILongCover)

lemma rat_numerator (r : ℚ) : (r.den : ℝ) * r = r.num := by
  exact_mod_cast r.den_mul_eq_num

lemma rat_denominator {r : ℚ} {d : ℕ} (hd : 0 < d) {a : ℤ}
    (he : (d : ℝ) * r = a) : r.den ∣ d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h : r = Rat.divInt a d := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Int.cast_natCast]
    exact (eq_div_iff hd').mpr ((mul_comm _ _).trans he)
  rw [h]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

lemma rational_lock {r : ℚ} {d : ℕ} {a : ℤ}
    (he : |(d : ℝ) * r - a| * r.den < 1) : (d : ℝ) * r = a := by
  have h : |(d : ℤ) * r.num - a * r.den| < 1 := by
    have he' : |((d : ℝ) * r - a) * r.den| < 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den)]; exact he
    rw [sub_mul, mul_assoc, mul_comm (r : ℝ), rat_numerator] at he'
    exact_mod_cast he'
  have he' : (d : ℝ) * r.num - a * r.den = 0 := by exact_mod_cast Int.abs_lt_one_iff.mp h
  apply mul_right_cancel₀ (show (r.den : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr r.den_ne_zero)
  rw [mul_assoc, mul_comm (r : ℝ), rat_numerator]; exact sub_eq_zero.mp he'

def slopeGood (H : ℕ) (D t : ℝ) (r : ℚ) : Prop :=
  ∃ g : ℕ, 1 ≤ g ∧ g ≤ H ∧ ∃ p : ℤ, |t * (r.den * (g : ℝ)) - p| ≤ 2 * D * (r.den * (g : ℝ))

lemma slope_of_repeat {H : ℕ} {D t b : ℝ} (hd : 0 ≤ D) {i j : ℤ} (hij : i < j)
    (hg : j - i ≤ (H : ℤ)) {r s : ℚ} (he : r.den = s.den)
    (hi : |t * i + b - r| ≤ D) (hj : |t * j + b - s| ≤ D) : slopeGood H D t r := by
  refine ⟨(j - i).toNat, by omega, by omega, s.num - r.num, ?_⟩
  have hg' : ((j - i).toNat : ℝ) = (j : ℝ) - i := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - i)
  have hj' : (r.den : ℝ) * s = s.num := he.symm ▸ rat_numerator s
  have hgap : (1 : ℝ) ≤ (j : ℝ) - i := by exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
  rw [hg', Int.cast_sub, ← hj', ← rat_numerator r,
    show t * (r.den * ((j : ℝ) - i)) - (r.den * (s : ℝ) - r.den * (r : ℝ)) =
      ((t * j + b - s) - (t * i + b - r)) * r.den by ring, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den)]
  have h := (abs_sub _ _).trans (add_le_add hj hi)
  rw [← two_mul] at h
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hgap) (by positivity)

lemma affine_det_bound {D H t b : ℝ} (_hd : 0 ≤ D) {i j k r s u : ℝ}
    (hij : |j - i| ≤ H) (hjk : |j - k| ≤ H) (hki : |k - i| ≤ H)
    (hi : |t * i + b - r| ≤ D) (hj : |t * j + b - s| ≤ D) (hk : |t * k + b - u| ≤ D) :
    |(j - i) * u - ((j - k) * r + (k - i) * s)| ≤ 3 * H * D := by
  have hh := (abs_nonneg _).trans hij
  rw [show (j - i) * u - ((j - k) * r + (k - i) * s) =
    (j - k) * (t * i + b - r) + (k - i) * (t * j + b - s) - (j - i) * (t * k + b - u) by ring]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  exact (add_le_add (add_le_add (mul_le_mul hjk hi (abs_nonneg _) hh)
    (mul_le_mul hki hj (abs_nonneg _) hh)) (mul_le_mul hij hk (abs_nonneg _) hh)).trans_eq (by ring)

theorem shared_denominator {R H : ℕ} {D t b : ℝ} (hd : 0 ≤ D)
    (hsmall : 3 * (H : ℝ) * D * R ^ 3 < 1) {i j k : ℤ} (hij : i < j)
    (h₁ : |j - i| ≤ (H : ℤ)) (h₂ : |j - k| ≤ (H : ℤ)) (h₃ : |k - i| ≤ (H : ℤ))
    {r s u : ℚ} (hr : r.den ≤ R) (hs : s.den ≤ R) (hu : u.den ≤ R)
    (hi : |t * i + b - r| ≤ D) (hj : |t * j + b - s| ≤ D) (hk : |t * k + b - u| ≤ D) :
    u.den ∣ (j - i).toNat * r.den * s.den := by
  let d := (j - i).toNat * r.den * s.den
  let a := (j - k) * r.num * s.den + (k - i) * s.num * r.den
  have hp : 0 < (j - i).toNat := by omega
  have hdet := affine_det_bound (H := H) hd (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by exact_mod_cast h₃) hi hj hk
  have he : (d : ℝ) * u - a =
      (((j : ℝ) - i) * u - ((j - k : ℝ) * r + (k - i : ℝ) * s)) * r.den * s.den := by
    have hcast : ((j - i).toNat : ℝ) = (j : ℝ) - i := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - i)
    unfold d a; push_cast
    rw [hcast, ← rat_numerator r, ← rat_numerator s]; ring
  apply rat_denominator (d := d) (a := a) (Nat.mul_pos (Nat.mul_pos hp r.den_pos) s.den_pos)
  apply rational_lock
  rw [he, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.den),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.den)]
  refine lt_of_le_of_lt ?_ hsmall
  rw [show 3 * (H : ℝ) * D * R ^ 3 = 3 * H * D * R * R * R by ring]
  gcongr

theorem bad_segment {ι : Type*} (S : Finset ι) (x : ι → ℤ) (r : ι → ℚ)
    {R H T : ℕ} {D t b : ℝ} (hd : 0 ≤ D) (hsmall : 3 * (H : ℝ) * D * R ^ 3 < 1)
    (ht : 1 ≤ T) (hdiv : ∀ n : ℕ, 0 < n → n ≤ H * R * R → n.divisors.card ≤ T)
    (hx : Set.InjOn x S) (hg : ∀ i ∈ S, ∀ j ∈ S, |x i - x j| ≤ (H : ℤ))
    (hr : ∀ i ∈ S, (r i).den ≤ R) (he : ∀ i ∈ S, |t * x i + b - r i| ≤ D)
    (hbad : ∀ i ∈ S, ¬ slopeGood H D t (r i)) : S.card ≤ T := by
  rcases le_or_gt S.card 1 with hl | hl
  · exact hl.trans ht
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ S, x i < x j := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hl
    rcases lt_or_gt_of_ne (mt (hx hi hj) hij) with h | h
    · exact ⟨i, hi, j, hj, h⟩
    · exact ⟨j, hj, i, hi, h⟩
  let d := (x j - x i).toNat * (r i).den * (r j).den
  have hp : 0 < d := Nat.mul_pos (Nat.mul_pos (by omega) (r i).den_pos) (r j).den_pos
  have hd' : d ≤ H * R * R := by
    have h := (le_abs_self _).trans (hg j hj i hi)
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (hr i hi)) (hr j hj)
  refine le_trans (card_le_card_of_injOn (fun w => (r w).den) ?_ ?_) (hdiv d hp hd')
  · intro k hk
    exact Nat.mem_divisors.mpr ⟨shared_denominator hd hsmall hij (hg j hj i hi) (hg j hj k hk)
      (hg k hk i hi) (hr i hi) (hr j hj) (hr k hk) (he i hi) (he j hj) (he k hk), hp.ne'⟩
  · intro v hv w hw h
    rcases lt_trichotomy (x v) (x w) with h' | h' | h'
    · exact (hbad v hv (slope_of_repeat hd h' ((le_abs_self _).trans (hg w hw v hv)) h
        (he v hv) (he w hw))).elim
    · exact hx hv hw h'
    · exact (hbad w hw (slope_of_repeat hd h' ((le_abs_self _).trans (hg v hv w hw)) h.symm
        (he w hw) (he v hv))).elim

-- Section 2: Short covering (ported from Ogp12FiWeighted/ShortCover.lean)

def rowBox (B M : ℕ) := range M ×ˢ Icc (-(B : ℤ)) B

lemma rowBox_card (B M : ℕ) : (rowBox B M).card = M * (2 * B + 1) := by
  rw [rowBox, card_product, card_range, Int.card_Icc]; congr 1; omega

lemma cell_gap {B H : ℕ} (hh : 0 < H) {i j : ℤ} (hi : |i| ≤ (B : ℤ)) (hj : |j| ≤ (B : ℤ))
    (he : (i + B).toNat / H = (j + B).toNat / H) : |i - j| ≤ (H : ℤ) := by
  obtain ⟨_, _⟩ := abs_le.mp hi
  obtain ⟨_, _⟩ := abs_le.mp hj
  have h := Nat.mod_add_div (i + B).toNat H
  rw [he] at h
  have h' := Nat.mod_add_div (j + B).toNat H
  have hi' := Nat.mod_lt (i + B).toNat hh
  have hj' := Nat.mod_lt (j + B).toNat hh
  rw [abs_le]; omega

theorem bad_rows {ι : Type*} (S : Finset ι) (x y : ι → ℤ) (r : ι → ℚ)
    {B R H T : ℕ} {D t v : ℝ} (hd : 0 ≤ D) (hsmall : 3 * (H : ℝ) * D * R ^ 3 < 1)
    (hh : 0 < H) (ht : 1 ≤ T) (hdiv : ∀ n : ℕ, 0 < n → n ≤ H * R * R → n.divisors.card ≤ T)
    (hinj : Set.InjOn (fun i => (x i, y i)) S) (hx : ∀ i ∈ S, |x i| ≤ (B : ℤ))
    (hy : ∀ i ∈ S, |y i| ≤ (B : ℤ)) (hr : ∀ i ∈ S, (r i).den ≤ R)
    (he : ∀ i ∈ S, |t * x i + v * y i - r i| ≤ D) (hbad : ∀ i ∈ S, ¬ slopeGood H D t (r i)) :
    S.card ≤ T * ((2 * B / H + 1) * (2 * B + 1)) := by
  let f := fun i => ((x i + B).toNat / H, y i)
  have hm : Set.MapsTo f S (rowBox B (2 * B / H + 1)) := by
    intro i hi
    have hx' := abs_le.mp (hx i hi)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      mem_Icc.mpr (abs_le.mp (hy i hi))⟩
  rw [← rowBox_card, card_eq_sum_card_fiberwise hm, mul_comm T, ← smul_eq_mul _ T, ← sum_const]
  refine sum_le_sum fun row _ => ?_
  let F := S.filter fun i => f i = row
  have hs : F ⊆ S := filter_subset _ _
  have hf (i : ι) (hi : i ∈ F) : f i = row := (mem_filter.mp hi).2
  have hf' (i : ι) (hi : i ∈ F) : y i = row.2 := congrArg Prod.snd (hf i hi)
  apply bad_segment F x r (b := v * row.2) hd hsmall ht hdiv
    _ _ (fun i hi => hr i (hs hi)) _ (fun i hi => hbad i (hs hi))
  · intro i hi j hj hij
    exact hinj (hs hi) (hs hj) (Prod.ext hij ((hf' i hi).trans (hf' j hj).symm))
  · intro i hi j hj
    exact cell_gap hh (hx i (hs hi)) (hx j (hs hj)) (congrArg Prod.fst ((hf i hi).trans (hf j hj).symm))
  · intro i hi; rw [← hf' i hi]; exact he i (hs hi)

lemma common_slope {H : ℕ} {D t v : ℝ} {r : ℚ} (hx : slopeGood H D t r) (hy : slopeGood H D v r) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ r.den * H * H ∧ ∃ a b : ℤ,
      |t - a / (u : ℝ)| ≤ 2 * D ∧ |v - b / (u : ℝ)| ≤ 2 * D := by
  obtain ⟨g, hg, hg', a, ha⟩ := hx
  obtain ⟨k, hk, hk', b, hb⟩ := hy
  have hr := r.den_pos
  refine ⟨r.den * g * k, Nat.mul_pos (Nat.mul_pos hr hg) hk,
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hg') hk', a * k, b * g, ?_, ?_⟩
  · push_cast
    have h : (a : ℝ) * k / ((r.den : ℝ) * g * k) = a / ((r.den : ℝ) * g) := by field_simp
    rw [h, sub_div' (by positivity : (r.den : ℝ) * g ≠ 0), abs_div, abs_of_pos (by positivity : 0 < (r.den : ℝ) * g)]
    exact (div_le_iff₀ (by positivity)).mpr ha
  · push_cast
    have h : (b : ℝ) * g / ((r.den : ℝ) * g * k) = b / ((r.den : ℝ) * k) := by field_simp
    rw [h, sub_div' (by positivity : (r.den : ℝ) * k ≠ 0), abs_div, abs_of_pos (by positivity : 0 < (r.den : ℝ) * k)]
    exact (div_le_iff₀ (by positivity)).mpr hb

lemma lock_plane {D t v : ℝ} {B R U : ℕ} (hd : 0 ≤ D)
    (hclose : ((2 * D) * B + (2 * D) * B + D) * U * R < 1)
    {u : ℕ} (hu : 0 < u) (hu' : u ≤ U) {a b i j : ℤ} {r : ℚ} (hr : r.den ≤ R)
    (hx : |i| ≤ (B : ℤ)) (hy : |j| ≤ (B : ℤ)) (he : |t * i + v * j - r| ≤ D)
    (ha : |t - a / (u : ℝ)| ≤ 2 * D) (hb : |v - b / (u : ℝ)| ≤ 2 * D) :
    (r : ℝ) = a / (u : ℝ) * i + b / (u : ℝ) * j := by
  let z := a * i + b * j
  have hu₀ : 0 < (u : ℝ) := by positivity
  have hz : (z : ℝ) = (a / (u : ℝ) * i + b / (u : ℝ) * j) * u := by
    unfold z; push_cast; field_simp
  have h : |(r : ℝ) - (a / (u : ℝ) * i + b / (u : ℝ) * j)| ≤ 2 * D * B + 2 * D * B + D := by
    rw [show (r : ℝ) - (a / (u : ℝ) * i + b / (u : ℝ) * j) =
      (t - a / (u : ℝ)) * i + (v - b / (u : ℝ)) * j - (t * i + v * j - r) by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) he)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha (by exact_mod_cast hx) (abs_nonneg _) (by positivity))
      (mul_le_mul hb (by exact_mod_cast hy) (abs_nonneg _) (by positivity))
  apply mul_right_cancel₀ hu₀.ne'
  rw [← hz, mul_comm]
  apply rational_lock
  rw [hz, mul_comm (u : ℝ), ← sub_mul, abs_mul, abs_of_pos hu₀]
  refine lt_of_le_of_lt ?_ hclose
  gcongr

lemma sharp_slope {ι : Type*} {S : Finset ι} (x y : ι → ℤ) {B L : ℕ} {D t v : ℝ}
    (hl : 0 < L) (hinj : Set.InjOn (fun i => (x i, y i)) S) (hy : ∀ i ∈ S, |y i| ≤ (B : ℤ))
    (hc : L * (2 * B + 1) < S.card) (he : ∀ i ∈ S, |t * x i + v * y i| ≤ D) :
    |t| * L ≤ 2 * D := by
  let f := fun i => ((x i % (L : ℤ)).toNat, y i)
  have hm : Set.MapsTo f S (rowBox B L) := by
    intro i hi
    have hpos : 0 < (L : ℤ) := by omega
    have hb := Int.emod_lt_of_pos (x i) hpos
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega), mem_Icc.mpr (abs_le.mp (hy i hi))⟩
  rw [← rowBox_card] at hc
  obtain ⟨i, hi, j, hj, hne, hh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have hey : y i = y j := congrArg Prod.snd hh
  have hnx : x i ≠ x j := fun h => hne (hinj hi hj (Prod.ext h hey))
  have hdvd : (L : ℤ) ∣ x i - x j := by
    apply Int.modEq_iff_dvd.mp
    have h' : (x i % (L : ℤ)).toNat = (x j % (L : ℤ)).toNat := congrArg Prod.fst hh
    have hi' := Int.emod_nonneg (x i) (by omega : (L : ℤ) ≠ 0)
    have hj' := Int.emod_nonneg (x j) (by omega : (L : ℤ) ≠ 0)
    unfold Int.ModEq; omega
  have hgap : (L : ℝ) ≤ |(x i : ℝ) - x j| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hnx)) ((dvd_abs _ _).mpr hdvd)
  have h := (abs_sub _ _).trans (add_le_add (he i hi) (he j hj))
  rw [hey, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, ← two_mul] at h
  exact (mul_le_mul_of_nonneg_left hgap (abs_nonneg _)).trans h

theorem direction_covering {ι : Type*} (S : Finset ι) (x y : ι → ℤ) (r : ι → ℚ)
    {B R H T L : ℕ} {D t v : ℝ} (hd : 0 ≤ D) (hsmall : 3 * (H : ℝ) * D * R ^ 3 < 1)
    (hclose : ((2 * D) * B + (2 * D) * B + D) * ↑(R * H * H) * R < 1)
    (hh : 0 < H) (ht : 1 ≤ T) (hdiv : ∀ n : ℕ, 0 < n → n ≤ H * R * R → n.divisors.card ≤ T)
    (hinj : Set.InjOn (fun i => (x i, y i)) S) (hx : ∀ i ∈ S, |x i| ≤ (B : ℤ))
    (hy : ∀ i ∈ S, |y i| ≤ (B : ℤ)) (hr : ∀ i ∈ S, (r i).den ≤ R)
    (he : ∀ i ∈ S, |t * x i + v * y i - r i| ≤ D)
    (hc : 2 * (T * ((2 * B / H + 1) * (2 * B + 1))) < S.card)
    (hl : 0 < L) (hc' : L * (2 * B + 1) < S.card) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ R * H * H ∧ ∃ a b : ℤ,
      |t - a / (u : ℝ)| * L ≤ 2 * D ∧ |v - b / (u : ℝ)| * L ≤ 2 * D ∧
      ∀ i ∈ S, (r i : ℝ) = a / (u : ℝ) * x i + b / (u : ℝ) * y i := by
  classical
  let bad (s : ℝ) := S.filter fun i => ¬ slopeGood H D s (r i)
  have hs (s : ℝ) : bad s ⊆ S := filter_subset _ _
  have hint : Set.InjOn (fun i => (y i, x i)) S := by
    intro i hi j hj heq
    exact hinj hi hj (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  have hbx := bad_rows (bad t) x y r hd hsmall hh ht hdiv (hinj.mono (hs t))
    (fun i hi => hx i (hs t hi)) (fun i hi => hy i (hs t hi)) (fun i hi => hr i (hs t hi))
    (fun i hi => he i (hs t hi)) (fun i hi => (mem_filter.mp hi).2)
  have hby := bad_rows (bad v) y x r (t := v) (v := t) hd hsmall hh ht hdiv (hint.mono (hs v))
    (fun i hi => hy i (hs v hi)) (fun i hi => hx i (hs v hi)) (fun i hi => hr i (hs v hi))
    (fun i hi => by rw [add_comm]; exact he i (hs v hi)) (fun i hi => (mem_filter.mp hi).2)
  have hnot : ¬ S ⊆ bad t ∪ bad v := by
    intro h
    have h' := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨i, hi, hgood⟩ := not_subset.mp hnot
  have hg : slopeGood H D t (r i) ∧ slopeGood H D v (r i) := by
    simpa [bad, hi] using hgood
  obtain ⟨u, hu, hu', a, b, ha, hb⟩ := common_slope hg.1 hg.2
  have hU := hu'.trans (Nat.mul_le_mul_right H (Nat.mul_le_mul_right H (hr i hi)))
  have hlock (j : ι) (hj : j ∈ S) := lock_plane hd hclose hu hU (hr j hj) (hx j hj)
    (hy j hj) (he j hj) ha hb
  have hsharp (j : ι) (hj : j ∈ S) :
      |(t - a / (u : ℝ)) * x j + (v - b / (u : ℝ)) * y j| ≤ D := by
    rw [sub_mul, sub_mul, sub_add_sub_comm, ← hlock j hj]; exact he j hj
  exact ⟨u, hu, hU, a, b, sharp_slope x y hl hinj hy hc' hsharp,
    sharp_slope y x hl hint hx hc' (fun j hj => by rw [add_comm]; exact hsharp j hj), hlock⟩

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
