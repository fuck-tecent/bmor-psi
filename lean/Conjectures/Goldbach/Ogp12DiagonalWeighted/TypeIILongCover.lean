import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIPhysical
import Conjectures.Goldbach.Ogp12DiagonalWeighted.ConicLifts

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter MeasureTheory Matrix
noncomputable section

-- Section 1: Spacing and inverse theorems (ported from Ogp12FiWeighted/Spacing.lean)

lemma scaled_count (S : Finset ℤ) {s A : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ A)
    (hn : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - j| * s ≤ A) : (S.card : ℝ) * s ≤ A + s := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simpa using add_nonneg ha hs
  let a := S.min' h
  let b := S.max' h
  have ha' : a ∈ S := min'_mem _ _
  have hb' : b ∈ S := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb'
  have hsub : S ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have hc : (S.card : ℝ) ≤ (b : ℝ) - a + 1 := by
    have h' := card_le_card hsub
    rw [Int.card_Icc] at h'
    exact_mod_cast (show (S.card : ℤ) ≤ b - a + 1 by omega)
  refine (mul_le_mul_of_nonneg_right hc hs).trans ?_
  have h' := (mul_le_mul_of_nonneg_right (le_abs_self _) hs).trans (hn b hb' a ha')
  linarith

lemma image_span {ι : Type*} (S : Finset ι) (f : ι → ℤ) {A : ℝ} (ha : 0 ≤ A)
    (hn : ∀ i ∈ S, ∀ j ∈ S, |(f i : ℝ) - f j| ≤ A) :
    ((S.image f).card : ℝ) ≤ A + 1 := by
  rw [← mul_one (((S.image f).card : ℝ))]
  apply scaled_count _ zero_le_one ha
  intro a ha' b hb'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha'
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb'
  simpa using hn i hi j hj

lemma separated_count {S : Finset ℤ} {N D : ℝ} (hn : 0 ≤ N) (hd : 0 < D)
    (hs : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - j| ≤ N)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j → D ≤ (j : ℝ) - i) :
    (S.card : ℝ) * D ≤ N + 2 * D := by
  let f (i : ℤ) := ⌊(i : ℝ) / D⌋
  have h₁ (i : ℤ) : (f i : ℝ) * D ≤ i := (le_div_iff₀ hd).mp (Int.floor_le _)
  have h₂ (i : ℤ) : (i : ℝ) < ((f i : ℝ) + 1) * D := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have hmono (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) (h : i < j) : f i ≠ f j := by
    intro he
    have h' := h₂ j
    rw [← he] at h'
    linarith [h₁ i, hg i hi j hj h]
  have hinj : Set.InjOn f S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (hmono i hi j hj h he).elim
    · exact h
    · exact (hmono j hj i hi h he.symm).elim
  rw [← card_image_of_injOn hinj, two_mul, ← add_assoc]
  apply scaled_count _ hd.le (by positivity)
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  rw [← abs_of_pos hd, ← abs_mul, abs_le, abs_of_pos hd]
  obtain ⟨h₃, h₄⟩ := abs_le.mp (hs i hi j hj)
  constructor <;> linarith only [h₁ i, h₁ j, h₂ i, h₂ j, h₃, h₄]

lemma close_pair {S : Finset ℤ} {N P : ℝ} (hp : 1 ≤ P) (hn : 4 * P < N)
    (hs : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - j| ≤ N) (hc : N ≤ P * S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ (j : ℝ) - i ≤ 2 * P := by
  by_contra! h
  have h' := separated_count (by linarith : 0 ≤ N) (by linarith : 0 < 2 * P) hs
    (fun i hi j hj hij => (h i hi j hj hij).le)
  linarith

lemma dense_level_estimate {N P E s M : ℝ} (hn : 0 ≤ N) (hp : 1 ≤ P)
    (he : 0 ≤ E) (hpe : 32 * P * E ≤ 1) (hs : 0 ≤ s) (hm : N ≤ P * M)
    (h : M * s ≤ (2 * N * s + 2 * E + 1) * (3 * E)) : N * s ≤ 12 * P * E := by
  have hp' : 0 ≤ P := by linarith
  have he' : 2 * E ≤ 1 := by nlinarith
  have h₀ := mul_le_mul_of_nonneg_right hm hs
  have h₁ := mul_le_mul_of_nonneg_left h hp'
  have h₂ := mul_le_mul_of_nonneg_right hpe (mul_nonneg hn hs)
  have h₃ := mul_le_mul_of_nonneg_right he' (mul_nonneg hp' he)
  linarith only [h₀, h₁, h₂, h₃, mul_nonneg hn hs]

theorem dense_levels {S : Finset ℤ} {N P E M c b : ℝ} (hn : 0 ≤ N) (hp : 1 ≤ P)
    (he : 0 ≤ E) (hpe : 32 * P * E ≤ 1) (hm : 0 ≤ M) (hs : |c| * M ≤ E)
    (hc : N ≤ P * S.card) (f : ℤ → ℝ) (r : ℤ → ℤ)
    (hlip : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - j| * M ≤ |f i - f j| ∧ |f i - f j| ≤ 2 * N * M)
    (herr : ∀ i ∈ S, |c * f i + b - r i| ≤ E) : N * (|c| * M) ≤ 12 * P * E := by
  let s := |c| * M
  have hs' : 0 ≤ s := by unfold s; positivity
  have hdiff (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) :
      |c * (f i - f j) - ((r i : ℝ) - r j)| ≤ 2 * E := by
    rw [show c * (f i - f j) - ((r i : ℝ) - r j) =
      (c * f i + b - r i) - (c * f j + b - r j) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add (herr i hi) (herr j hj))
  have hcard : ((S.image r).card : ℝ) ≤ 2 * N * s + 2 * E + 1 := by
    refine image_span S r (by positivity) fun i hi j hj => ?_
    have h' : |c * (f i - f j)| ≤ 2 * N * s := by
      rw [abs_mul, show 2 * N * s = |c| * (2 * N * M) by unfold s; ring]
      exact mul_le_mul_of_nonneg_left (hlip i hi j hj).2 (abs_nonneg _)
    exact (abs_sub_le (r i : ℝ) (c * (f i - f j) + r j) (r j : ℝ)).trans (by
      rw [add_sub_cancel_right, abs_sub_comm, show c * (f i - f j) + r j - r i =
        c * (f i - f j) - ((r i : ℝ) - r j) by ring, add_comm]
      exact add_le_add h' (hdiff i hi j hj))
  refine dense_level_estimate hn hp he hpe hs' hc ?_
  rw [card_eq_sum_card_image r S, Nat.cast_sum, sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 3 * E))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => le_trans (scaled_count _ hs' (by positivity : 0 ≤ 2 * E) ?_)
    (by change 2 * E + |c| * M ≤ _; linarith)
  intro i hi j hj
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  have h := hdiff i hi j hj
  rw [hi', hj', sub_self, sub_zero, abs_mul] at h
  rw [show |(i : ℝ) - j| * s = |c| * (|(i : ℝ) - j| * M) by unfold s; ring]
  exact (mul_le_mul_of_nonneg_left (hlip i hi j hj).1 (abs_nonneg _)).trans h

theorem linear_inverse {S : Finset ℤ} {N P D t b : ℝ} (hp : 1 ≤ P) (hn : 4 * P < N)
    (hd : 0 ≤ D) (hpe : 64 * P ^ 2 * D ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - j| ≤ N) (hc : N ≤ P * S.card)
    (r : ℤ → ℤ) (he : ∀ i ∈ S, |t * i + b - r i| ≤ D) :
    ∃ d a : ℤ, 0 < d ∧ (d : ℝ) ≤ 2 * P ∧ N * |d * t - a| ≤ 24 * P ^ 2 * D := by
  have hp' : 0 < P := by linarith
  have hn' : 0 ≤ N := by linarith
  obtain ⟨i, hi, j, hj, h, hg⟩ := close_pair hp hn hs hc
  let d := j - i
  let a := r j - r i
  have hg' : (d : ℝ) ≤ 2 * P := by unfold d; push_cast; exact hg
  have hpos : 0 < d := sub_pos.mpr h
  have hsmall : |d * t - a| * 1 ≤ 2 * P * D := by
    have h' := (abs_sub _ _).trans (add_le_add (he j hj) (he i hi))
    rw [show (d : ℝ) * t - a = (t * j + b - r j) - (t * i + b - r i) by unfold d a; push_cast; ring]
    nlinarith
  refine ⟨d, a, hpos, hg', ?_⟩
  rw [show 24 * P ^ 2 * D = 12 * P * (2 * P * D) by ring, ← mul_one |d * t - a|]
  apply dense_levels (b := d * b) hn' hp (by positivity) (by linarith) zero_le_one hsmall hc
    (fun k => (k : ℝ)) (fun k => d * r k - a * k)
  · intro k hk l hl
    exact ⟨by simp, by linarith [hs k hk l hl]⟩
  · intro k hk
    push_cast
    rw [show ((d : ℝ) * t - a) * k + d * b - (d * (r k : ℝ) - a * (k : ℝ)) =
      d * (t * k + b - r k) by ring, abs_mul, abs_of_pos (show 0 < (d : ℝ) by positivity)]
    exact mul_le_mul hg' (he k hk) (abs_nonneg _) (by positivity)

def gapSites (S : Finset ℤ) (h : ℤ) := S.filter fun i => i + h ∈ S

lemma popular_gap {S : Finset ℤ} {N P : ℝ} (hp : 1 ≤ P) (hn : 8 * P ≤ N)
    (hs : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - j| ≤ N) (hc : N ≤ P * S.card) :
    ∃ h : ℤ, 0 < h ∧ (h : ℝ) ≤ 4 * P ∧ N ≤ 8 * P ^ 2 * (gapSites S h).card := by
  have hp' : 0 < P := by linarith
  let H := Icc (1 : ℤ) ⌊4 * P⌋
  have hf : 1 ≤ ⌊4 * P⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hsize : (H.card : ℝ) ≤ 4 * P := by
    have heq : (H.card : ℤ) = ⌊4 * P⌋ := by unfold H; rw [Int.card_Icc]; omega
    have h := Int.floor_le (4 * P)
    rw [← heq, Int.cast_natCast] at h; exact h
  obtain ⟨h, hh, hmax⟩ := exists_max_image H (fun h => (gapSites S h).card) ⟨1, mem_Icc.mpr ⟨le_rfl, hf⟩⟩
  let T := H.biUnion (gapSites S)
  have hcard : T.card ≤ H.card * (gapSites S h).card := by
    refine (card_biUnion_le).trans ((sum_le_sum hmax).trans_eq (by simp))
  have ht : T ⊆ S := by
    intro i hi
    obtain ⟨m, _, hi⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hi).1
  have hsep (i : ℤ) (hi : i ∈ S \ T) (j : ℤ) (hj : j ∈ S \ T) (hij : i < j) :
      4 * P ≤ (j : ℝ) - i := by
    by_contra! h'
    apply (mem_sdiff.mp hi).2
    refine mem_biUnion.mpr ⟨j - i, mem_Icc.mpr ⟨by omega, Int.le_floor.mpr ?_⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp hi).1, ?_⟩⟩
    · push_cast; exact h'.le
    · rw [add_sub_cancel]; exact (mem_sdiff.mp hj).1
  have hsc := separated_count (by linarith : 0 ≤ N) (by positivity : 0 < 4 * P)
    (fun i hi j hj => hs i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1) hsep
  have hadd : ((S \ T).card : ℝ) + T.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card ht
  have hbound : (T.card : ℝ) ≤ 4 * P * (gapSites S h).card :=
    (Nat.cast_le.mpr hcard).trans (by rw [Nat.cast_mul]; gcongr)
  refine ⟨h, (mem_Icc.mp hh).1, Int.le_floor.mp (mem_Icc.mp hh).2, ?_⟩
  linarith only [hsc, hn, hc, congrArg (fun x : ℝ => x * P) hadd,
    mul_le_mul_of_nonneg_left hbound hp'.le]

lemma quadratic_lipschitz {N x y : ℝ} (hn : 0 ≤ N) (hx : N / 2 ≤ x ∧ x ≤ N)
    (hy : N / 2 ≤ y ∧ y ≤ N) : |x - y| * N ≤ |x ^ 2 - y ^ 2| ∧ |x ^ 2 - y ^ 2| ≤ 2 * N * N := by
  rw [sq_sub_sq, mul_comm (x + y), abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + y)]
  have h : |x - y| ≤ N := by rw [abs_le]; constructor <;> linarith
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _),
    (mul_le_mul h (by linarith : x + y ≤ 2 * N) (by linarith) hn).trans_eq (mul_comm _ _)⟩

theorem quadratic_inverse {S : Finset ℤ} {N P D t : ℝ} (hp : 1 ≤ P) (hn : 32 * P ^ 2 < N)
    (hd : 0 ≤ D) (hpe : 98304 * P ^ 5 * D ≤ 1)
    (hs : ∀ i ∈ S, N / 2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ N) (hc : N ≤ P * S.card)
    (r : ℤ → ℤ) (he : ∀ i ∈ S, |t * (i : ℝ) ^ 2 - r i| ≤ D) :
    ∃ m a : ℤ, 0 < m ∧ (m : ℝ) ≤ 128 * P ^ 3 ∧ N ^ 2 * |m * t - a| ≤ 36864 * P ^ 5 * D := by
  have hp' : 0 < P := by linarith
  have hn' : 0 ≤ N := by nlinarith
  have hdia (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) : |(i : ℝ) - j| ≤ N := by
    rw [abs_le]; constructor <;> linarith [hs i hi, hs j hj]
  obtain ⟨h, hh, hh', hsize⟩ := popular_gap hp (by nlinarith) hdia hc
  let T := gapSites S h
  let K := 8 * P ^ 2
  have hk : 1 ≤ K := by unfold K; nlinarith
  have hkt : 4 * K < N := by unfold K; linarith
  have hke : 64 * K ^ 2 * (2 * D) ≤ 1 := by
    have h0 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide : 4 ≤ (5 : ℕ))) hd
    unfold K; linarith only [hpe, h0, mul_nonneg (by positivity : 0 ≤ P ^ 5) hd]
  have he' (i : ℤ) (hi : i ∈ T) :
      |2 * h * t * i + t * (h : ℝ) ^ 2 - ((r (i + h) - r i : ℤ) : ℝ)| ≤ 2 * D := by
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    have h' := (abs_sub _ _).trans (add_le_add (he _ hi') (he _ hi))
    rw [show 2 * h * t * i + t * (h : ℝ) ^ 2 - ((r (i + h) - r i : ℤ) : ℝ) =
      (t * ((i + h : ℤ) : ℝ) ^ 2 - r (i + h)) - (t * (i : ℝ) ^ 2 - r i) by push_cast; ring, two_mul D]
    exact h'
  obtain ⟨d, a, hdp, hdu, ht⟩ := linear_inverse hk hkt (by positivity) hke
    (fun i hi j hj => hdia i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) hsize
    (fun i => r (i + h) - r i) he'
  let m : ℤ := 2 * h * d
  have hmp : 0 < m := by unfold m; positivity
  have hmu : (m : ℝ) ≤ 128 * P ^ 3 := by
    unfold m; push_cast
    rw [show 128 * P ^ 3 = 2 * (4 * P) * (2 * K) by unfold K; ring]
    gcongr
  let E := 3072 * P ^ 4 * D
  have hE : 0 ≤ E := by unfold E; positivity
  have hpe' : 32 * P * E ≤ 1 := by unfold E; linarith only [hpe]
  have hsmall : |m * t - a| * N ≤ E := by
    rw [mul_comm, show (m : ℝ) * t = d * (2 * h * t) by unfold m; push_cast; ring]
    exact ht.trans_eq (by unfold K E; ring)
  refine ⟨m, a, hmp, hmu, ?_⟩
  rw [show N ^ 2 * |m * t - a| = N * (|m * t - a| * N) by ring,
    show 36864 * P ^ 5 * D = 12 * P * E by unfold E; ring]
  apply dense_levels (b := 0) hn' hp hE hpe' hn' hsmall hc (fun i => (i : ℝ) ^ 2)
    (fun i => m * r i - a * i ^ 2) (fun i hi j hj => quadratic_lipschitz hn' (hs i hi) (hs j hj))
  intro i hi
  push_cast
  rw [show ((m : ℝ) * t - a) * i ^ 2 + 0 - (m * (r i : ℝ) - a * (i : ℝ) ^ 2) =
    m * (t * (i : ℝ) ^ 2 - r i) by ring, abs_mul, abs_of_pos (show 0 < (m : ℝ) by positivity)]
  refine (mul_le_mul hmu (he i hi) (abs_nonneg _) (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hd
  linarith only [pow_le_pow_right₀ hp (by decide : 3 ≤ (4 : ℕ)), (by positivity : 0 ≤ P ^ 4)]

-- Section 2: Disk mass and covering (ported from Ogp12FiWeighted/DiskMass.lean)

def diskSaving (V D Y : ℝ) (f : ℤ × ℤ → ℂ) : Prop :=
  ∀ u : ℕ, 0 < u → (u : ℝ) ≤ V → ∀ a b : ℤ, ∀ x y : ℝ, |x| ≤ D → |y| ≤ D →
    ‖fourier f (a / (u : ℝ) + x) (b / (u : ℝ) + y)‖ ≤ Y

def diskIndices (V : ℝ) := Icc 1 ⌊V⌋₊ ×ˢ (range (⌊V⌋₊ + 1) ×ˢ range (⌊V⌋₊ + 1))

def diskInterval (D : ℝ) (u a : ℕ) : Set ℝ := Set.Icc (a / (u : ℝ) - D) (a / (u : ℝ) + D)

def diskBox (D : ℝ) (i : ℕ × ℕ × ℕ) := diskInterval D i.1 i.2.1 ×ˢ diskInterval D i.1 i.2.2

def diskCover (V D : ℝ) := ⋃ i ∈ diskIndices V, diskBox D i

lemma diskCover_finite (V D : ℝ) : volume (diskCover V D) < ⊤ := by
  apply measure_biUnion_lt_top (diskIndices V).finite_toSet
  intro i _
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

lemma diskCover_measurable (V D : ℝ) : MeasurableSet (diskCover V D) := by
  apply MeasurableSet.biUnion (diskIndices V).countable_toSet
  exact fun _ _ => measurableSet_Icc.prod measurableSet_Icc

lemma diskCover_volume {V D : ℝ} (hv : 1 ≤ V) (hd : 0 ≤ D) :
    volume.real (diskCover V D) ≤ 16 * V ^ 3 * D ^ 2 := by
  have hv' : 0 ≤ V := by linarith
  have hcard : ((diskIndices V).card : ℝ) ≤ V * ((2 * V) * (2 * V)) := by
    simp only [diskIndices, card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hl := Nat.floor_le hv'
    gcongr <;> linarith
  have hi (u a : ℕ) : volume.real (diskInterval D u a) = 2 * D := by
    rw [diskInterval, Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  refine (measureReal_biUnion_finset_le (μ := volume) (diskIndices V) (diskBox D)).trans ?_
  have hb (i : ℕ × ℕ × ℕ) : volume.real (diskBox D i) = (2 * D) * (2 * D) := by
    rw [diskBox, Measure.volume_eq_prod, measureReal_prod_prod, hi, hi]
  simp_rw [hb]
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * D * (2 * D))).trans_eq (by ring)

lemma diskInterval_lift {u : ℕ} (hu : 0 < u) {t D : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a : ℤ} (ha : |t - a / (u : ℝ)| ≤ D) : ∃ b : ℕ, b ≤ u ∧ t ∈ diskInterval D u b := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hd := (abs_nonneg _).trans ha
  rw [abs_le] at ha
  by_cases h₀ : a < 0
  · have hneg := div_nonpos_of_nonpos_of_nonneg (show (a : ℝ) ≤ 0 by exact_mod_cast h₀.le) hu'.le
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [diskInterval, Set.mem_Icc, Nat.cast_zero, zero_div]; constructor <;> linarith
  by_cases h₁ : (u : ℤ) < a
  · have hpos := (one_le_div hu').mpr (show (u : ℝ) ≤ a by exact_mod_cast h₁.le)
    refine ⟨u, le_rfl, ?_⟩
    rw [diskInterval, Set.mem_Icc, div_self hu'.ne']; constructor <;> linarith
  refine ⟨a.toNat, by omega, ?_⟩
  have he : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt h₀)
  rw [diskInterval, Set.mem_Icc, he]; constructor <;> linarith

lemma mem_diskCover {V D : ℝ} {t : ℝ × ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    {u : ℕ} (hu : 0 < u) (hu' : (u : ℝ) ≤ V) {a b : ℤ}
    (hx : |t.1 - a / (u : ℝ)| ≤ D) (hy : |t.2 - b / (u : ℝ)| ≤ D) : t ∈ diskCover V D := by
  obtain ⟨a', ha, hx'⟩ := diskInterval_lift hu ht.1 hx
  obtain ⟨b', hb, hy'⟩ := diskInterval_lift hu ht.2 hy
  have hf := Nat.le_floor hu'
  exact Set.mem_iUnion₂.mpr ⟨(u, a', b'), mem_product.mpr ⟨mem_Icc.mpr ⟨hu, hf⟩, mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩⟩, hx', hy'⟩

lemma diskCover_bound {V D M : ℝ} {f : ℤ × ℤ → ℂ} (hs : diskSaving V D M f)
    {t : ℝ × ℝ} (ht : t ∈ diskCover V D) : ‖fourier f t.1 t.2‖ ≤ M := by
  obtain ⟨⟨u, a, b⟩, hi, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨hu, hu'⟩ := mem_Icc.mp (mem_product.mp hi).1
  change 1 ≤ u at hu
  change u ≤ ⌊V⌋₊ at hu'
  have hv : 0 ≤ V := by
    by_contra! h; rw [Nat.floor_of_nonpos h.le] at hu'; omega
  have h := hs u hu ((Nat.cast_le.mpr hu').trans (Nat.floor_le hv)) a b
    (t.1 - a / (u : ℝ)) (t.2 - b / (u : ℝ))
  simp only [Int.cast_natCast, add_sub_cancel] at h
  change t.1 ∈ diskInterval D u a ∧ t.2 ∈ diskInterval D u b at ht
  simp only [diskInterval, Set.mem_Icc] at ht
  apply h <;> rw [abs_le] <;> constructor <;> linarith

theorem disk_integral_bound {V D M : ℝ} (hv : 1 ≤ V) (hd : 0 ≤ D)
    {f : ℤ × ℤ → ℂ} (hs : diskSaving V D M f) {S : Set (ℝ × ℝ)} (hS : S ⊆ diskCover V D) :
    (∫ t in S, ‖fourier f t.1 t.2‖ ^ 2) ≤ M ^ 2 * (16 * V ^ 3 * D ^ 2) := by
  have hf := diskCover_finite V D
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hS).trans_lt hf) ?_).trans
    (mul_le_mul_of_nonneg_left ((measureReal_mono hS hf.ne).trans (diskCover_volume hv hd)) (sq_nonneg M))
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (diskCover_bound hs (hS ht)) 2

theorem small_disk_integral {E J : ℕ} {Y : ℝ} (hy : 1 < Y) (hl : 16 ≤ Real.log Y)
    {f : ℤ × ℤ → ℂ}
    (hs : diskSaving (Real.log Y ^ E) (Real.log Y ^ E / Real.sqrt Y)
      (Y / Real.log Y ^ (J + 5 * E + 1)) f)
    {S : Set (ℝ × ℝ)}
    (hS : S ⊆ diskCover (Real.log Y ^ E) (Real.log Y ^ E / Real.sqrt Y)) :
    (∫ t in S, ‖fourier f t.1 t.2‖ ^ 2) ≤ Y / Real.log Y ^ J := by
  let k := J + 5 * E + 1
  have hy' : 0 < Y := by linarith
  have hl' : 1 ≤ Real.log Y := by linarith
  have hl'' := Real.log_pos hy
  have hm : Y / Real.log Y ^ k ≤ Y := div_le_self hy'.le (one_le_pow₀ hl')
  refine (disk_integral_bound (one_le_pow₀ hl') (by positivity) hs hS).trans ?_
  rw [sq (Y / _), div_pow, Real.sq_sqrt hy'.le]
  calc
    _ ≤ Y * (Y / Real.log Y ^ k) * (16 * (Real.log Y ^ E) ^ 3 * ((Real.log Y ^ E) ^ 2 / Y)) := by
      gcongr
    _ = 16 / Real.log Y * (Y / Real.log Y ^ J) := by
      rw [show Real.log Y ^ k = Real.log Y ^ J * (Real.log Y ^ E) ^ 5 * Real.log Y by
        rw [← pow_mul, mul_comm E, ← pow_add, ← pow_succ]]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hl'').mpr hl)

-- Section 3: Conic lifts for any reduced positive-definite binary quadratic form

def conicLiftForm (B : Matrix (Fin 2) (Fin 2) ℤ) (q s : ℕ) : Finset (ℕ × ℕ) :=
  (range q ×ˢ range q).filter fun i => Int.ModEq q (quadForm B ![i.1, i.2]) s

lemma mem_conicLiftForm {B : Matrix (Fin 2) (Fin 2) ℤ} {q s : ℕ} {i : ℕ × ℕ} :
    i ∈ conicLiftForm B q s ↔
      (i.1 < q ∧ i.2 < q) ∧ Int.ModEq q (quadForm B ![i.1, i.2]) s := by
  simp only [conicLiftForm, mem_filter, mem_product, mem_range]

lemma prime_lifts_form {a b q s p e : ℕ} (_ha : 0 < a) (_hb : 0 < b)
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : IsReduced a b B)
    (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e) (hs : s.Coprime q) :
    (conicLiftForm B q s).card ≤ q.divisors.card ^ 3 * q := by
  have hq' : 0 < q := hq.symm ▸ pow_pos hp.pos e
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hcard : 1 ≤ q.divisors.card := by
    rw [hq, Nat.divisors_prime_pow hp, card_map, card_range]; omega
  have hcast (x : ℕ) : x.Coprime q ↔ ¬ p ∣ x := by
    rw [hq, Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have hB00 : 0 < B 0 0 := hB.pos
  have hB11 : 0 < B 1 1 := lt_of_lt_of_le hB.pos hB.le_diag
  have hB10 : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) hB.sym
  have hdet : B 0 0 * B 1 1 - B 0 1 ^ 2 = (a : ℤ) * b := by
    have hd := hB.det
    rw [Matrix.det_fin_two, hB10] at hd
    linarith
  set p0 : ℕ := (B 0 0).toNat
  set p1 : ℕ := (B 1 1).toNat
  have hp0_cast : (p0 : ℤ) = B 0 0 := Int.toNat_of_nonneg hB00.le
  have hp1_cast : (p1 : ℤ) = B 1 1 := Int.toNat_of_nonneg hB11.le
  by_cases hdiv0 : ¬ p ∣ p0
  · have hp0_cop : p0.Coprime q := (hcast p0).mpr hdiv0
    let f : ℕ × ℕ → ℕ × ℕ := fun i =>
      (((B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) % (q : ℤ)).toNat, i.2)
    have hcl := conic_lifts (a := 1) (b := a * b) (Nat.coprime_one_left _) hq' (one_dvd q)
      (hp0_cop.mul_left hs) (0, 0)
    rw [mul_one] at hcl
    refine le_trans (card_le_card_of_injOn f ?_ ?_) hcl
    · intro i hi
      obtain ⟨⟨hi1, hi2⟩, hmod⟩ := mem_conicLiftForm.mp hi
      have hrem_nn : 0 ≤ (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) % (q : ℤ) :=
        Int.emod_nonneg _ hq0
      have hrem_lt : (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) % (q : ℤ) < (q : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
      refine mem_conicLift.mpr ⟨⟨by dsimp [f]; omega, hi2⟩, ?_,
        by simp [Nat.ModEq, Nat.mod_one], by simp [Nat.ModEq, Nat.mod_one]⟩
      rw [← Int.natCast_modEq_iff]
      have hrc : (((f i).1 : ℤ)) = (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) % (q : ℤ) :=
        Int.toNat_of_nonneg hrem_nn
      have hmod1 : Int.ModEq q ((f i).1 : ℤ) (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) := by
        rw [hrc]; exact Int.emod_emod _ _
      have hid : (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) ^ 2 + ((a : ℤ) * b) * (i.2 : ℤ) ^ 2 =
          B 0 0 * quadForm B ![i.1, i.2] := by
        rw [quadForm_expand B hB.sym, ← hdet]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hmod2 : Int.ModEq q
          (1 * ((f i).1 : ℤ) ^ 2 + ((a : ℤ) * b) * (i.2 : ℤ) ^ 2)
          (B 0 0 * (s : ℤ)) := by
        have hsq := hmod1.pow 2
        have hstep1 : Int.ModEq q
            (1 * ((f i).1 : ℤ) ^ 2 + ((a : ℤ) * b) * (i.2 : ℤ) ^ 2)
            ((B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) ^ 2 + ((a : ℤ) * b) * (i.2 : ℤ) ^ 2) := by
          simpa [one_mul] using hsq.add_right (((a : ℤ) * b) * (i.2 : ℤ) ^ 2)
        refine hstep1.trans ?_
        rw [hid]
        exact hmod.mul_left (B 0 0)
      simpa [form, f, hp0_cast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hmod2
    · intro i hi j hj heq
      obtain ⟨⟨hi1, hi2⟩, _⟩ := mem_conicLiftForm.mp hi
      obtain ⟨⟨hj1, hj2⟩, _⟩ := mem_conicLiftForm.mp hj
      have hy : i.2 = j.2 := by simpa [f] using congrArg Prod.snd heq
      have hx_toNat : ((B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) % (q : ℤ)).toNat =
          ((B 0 0 * (j.1 : ℤ) + B 0 1 * (j.2 : ℤ)) % (q : ℤ)).toNat := by
        simpa [f] using congrArg Prod.fst heq
      have hx_mod : Int.ModEq q (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ))
          (B 0 0 * (j.1 : ℤ) + B 0 1 * (j.2 : ℤ)) := by
        change _ % (q : ℤ) = _ % (q : ℤ)
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (B 0 0 * (i.1 : ℤ) + B 0 1 * (i.2 : ℤ)) hq0)
        have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (B 0 0 * (j.1 : ℤ) + B 0 1 * (j.2 : ℤ)) hq0)
        rw [← h1, hx_toNat, h2]
      rw [hy] at hx_mod
      have hx_mul : Nat.ModEq q (p0 * i.1) (p0 * j.1) := by
        rw [← Int.natCast_modEq_iff]
        push_cast
        rw [hp0_cast]
        exact Int.ModEq.add_right_cancel' (B 0 1 * (j.2 : ℤ)) hx_mod
      have hx_eq : i.1 = j.1 :=
        (Nat.ModEq.cancel_left_of_coprime hp0_cop.symm hx_mul).eq_of_lt_of_lt hi1 hj1
      exact Prod.ext hx_eq hy
  · by_cases hdiv1 : ¬ p ∣ p1
    · have hp1_cop : p1.Coprime q := (hcast p1).mpr hdiv1
      let f : ℕ × ℕ → ℕ × ℕ := fun i =>
        (((B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) % (q : ℤ)).toNat, i.1)
      have hcl := conic_lifts (a := 1) (b := a * b) (Nat.coprime_one_left _) hq' (one_dvd q)
        (hp1_cop.mul_left hs) (0, 0)
      rw [mul_one] at hcl
      refine le_trans (card_le_card_of_injOn f ?_ ?_) hcl
      · intro i hi
        obtain ⟨⟨hi1, hi2⟩, hmod⟩ := mem_conicLiftForm.mp hi
        have hrem_nn : 0 ≤ (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) % (q : ℤ) :=
          Int.emod_nonneg _ hq0
        have hrem_lt : (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) % (q : ℤ) < (q : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
        refine mem_conicLift.mpr ⟨⟨by dsimp [f]; omega, hi1⟩, ?_,
          by simp [Nat.ModEq, Nat.mod_one], by simp [Nat.ModEq, Nat.mod_one]⟩
        rw [← Int.natCast_modEq_iff]
        have hrc : (((f i).1 : ℤ)) = (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) % (q : ℤ) :=
          Int.toNat_of_nonneg hrem_nn
        have hmod1 : Int.ModEq q ((f i).1 : ℤ) (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) := by
          rw [hrc]; exact Int.emod_emod _ _
        have hid : (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) ^ 2 + ((a : ℤ) * b) * (i.1 : ℤ) ^ 2 =
            B 1 1 * quadForm B ![i.1, i.2] := by
          rw [quadForm_expand B hB.sym, ← hdet]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hmod2 : Int.ModEq q
            (1 * ((f i).1 : ℤ) ^ 2 + ((a : ℤ) * b) * (i.1 : ℤ) ^ 2)
            (B 1 1 * (s : ℤ)) := by
          have hsq := hmod1.pow 2
          have hstep1 : Int.ModEq q
              (1 * ((f i).1 : ℤ) ^ 2 + ((a : ℤ) * b) * (i.1 : ℤ) ^ 2)
              ((B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) ^ 2 + ((a : ℤ) * b) * (i.1 : ℤ) ^ 2) := by
            simpa [one_mul] using hsq.add_right (((a : ℤ) * b) * (i.1 : ℤ) ^ 2)
          refine hstep1.trans ?_
          rw [hid]
          exact hmod.mul_left (B 1 1)
        simpa [form, f, hp1_cast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hmod2
      · intro i hi j hj heq
        obtain ⟨⟨hi1, hi2⟩, _⟩ := mem_conicLiftForm.mp hi
        obtain ⟨⟨hj1, hj2⟩, _⟩ := mem_conicLiftForm.mp hj
        have hx : i.1 = j.1 := by simpa [f] using congrArg Prod.snd heq
        have hy_toNat : ((B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) % (q : ℤ)).toNat =
            ((B 1 1 * (j.2 : ℤ) + B 0 1 * (j.1 : ℤ)) % (q : ℤ)).toNat := by
          simpa [f] using congrArg Prod.fst heq
        have hy_mod : Int.ModEq q (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ))
            (B 1 1 * (j.2 : ℤ) + B 0 1 * (j.1 : ℤ)) := by
          change _ % (q : ℤ) = _ % (q : ℤ)
          have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (B 1 1 * (i.2 : ℤ) + B 0 1 * (i.1 : ℤ)) hq0)
          have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (B 1 1 * (j.2 : ℤ) + B 0 1 * (j.1 : ℤ)) hq0)
          rw [← h1, hy_toNat, h2]
        rw [hx] at hy_mod
        have hy_mul : Nat.ModEq q (p1 * i.2) (p1 * j.2) := by
          rw [← Int.natCast_modEq_iff]
          push_cast
          rw [hp1_cast]
          exact Int.ModEq.add_right_cancel' (B 0 1 * (j.1 : ℤ)) hy_mod
        have hy_eq : i.2 = j.2 :=
          (Nat.ModEq.cancel_left_of_coprime hp1_cop.symm hy_mul).eq_of_lt_of_lt hi2 hj2
        exact Prod.ext hx hy_eq
    · push Not at hdiv0 hdiv1
      have hp_dvd_B00 : (p : ℤ) ∣ B 0 0 := by rw [← hp0_cast]; exact_mod_cast hdiv0
      have hp_dvd_B11 : (p : ℤ) ∣ B 1 1 := by rw [← hp1_cast]; exact_mod_cast hdiv1
      have hcard_le : (conicLiftForm B q s).card ≤ (range q).card := by
        refine card_le_card_of_injOn Prod.snd (fun i hi => mem_range.mpr (mem_conicLiftForm.mp hi).1.2) ?_
        intro i hi j hj hy
        obtain ⟨⟨hi1, hi2⟩, hmodi⟩ := mem_conicLiftForm.mp hi
        obtain ⟨⟨hj1, hj2⟩, hmodj⟩ := mem_conicLiftForm.mp hj
        have hdiff : Int.ModEq q (quadForm B ![i.1, i.2]) (quadForm B ![j.1, j.2]) :=
          hmodi.trans hmodj.symm
        rw [hy] at hdiff
        have hdvd_diff : (q : ℤ) ∣
            ((i.1 : ℤ) - j.1) * (B 0 0 * ((i.1 : ℤ) + j.1) + 2 * B 0 1 * (j.2 : ℤ)) := by
          have hsub := Int.modEq_iff_dvd.mp hdiff.symm
          rw [quadForm_expand B hB.sym, quadForm_expand B hB.sym] at hsub
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
          convert hsub using 1; ring
        set M : ℤ := B 0 0 * ((i.1 : ℤ) + j.1) + 2 * B 0 1 * (j.2 : ℤ)
        have hndvd : ¬ (p : ℤ) ∣ M := by
          intro hpm
          have hp_2r : (p : ℤ) ∣ 2 * B 0 1 * (j.2 : ℤ) := by
            have hsub := dvd_sub hpm (dvd_mul_of_dvd_left hp_dvd_B00 ((i.1 : ℤ) + j.1))
            simpa [M] using hsub
          have hp_qf : (p : ℤ) ∣ quadForm B ![j.1, j.2] := by
            rw [quadForm_expand B hB.sym]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            refine dvd_add (dvd_add (dvd_mul_of_dvd_left hp_dvd_B00 _) ?_)
              (dvd_mul_of_dvd_left hp_dvd_B11 _)
            rw [show 2 * B 0 1 * (j.1 : ℤ) * (j.2 : ℤ) = (2 * B 0 1 * (j.2 : ℤ)) * (j.1 : ℤ) by ring]
            exact dvd_mul_of_dvd_left hp_2r _
          have hp_q : (p : ℤ) ∣ (q : ℤ) := by
            rw [hq]; exact_mod_cast dvd_pow_self p he.ne'
          have hp_s : (p : ℤ) ∣ (s : ℤ) := by
            have hd := hp_q.trans (Int.modEq_iff_dvd.mp hmodj)
            have := dvd_add hd hp_qf
            simpa using this
          exact (hcast s).mp hs (Int.natCast_dvd_natCast.mp hp_s)
        have hcop_M : IsCoprime M (q : ℤ) := by
          rw [hq, Nat.cast_pow]
          apply IsCoprime.pow_right
          have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
        have hdvd_x : (q : ℤ) ∣ (i.1 : ℤ) - j.1 :=
          hcop_M.symm.dvd_of_dvd_mul_right hdvd_diff
        have hx_mod : Nat.ModEq q i.1 j.1 :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_x).symm
        exact Prod.ext (hx_mod.eq_of_lt_of_lt hi1 hj1) hy
      rw [card_range] at hcard_le
      calc
        (conicLiftForm B q s).card ≤ 1 * q := by simpa using hcard_le
        _ ≤ q.divisors.card ^ 3 * q := Nat.mul_le_mul_right q (one_le_pow₀ hcard)

lemma lift_restrict_form {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.transpose = B)
    {q s m : ℕ} (hm : 0 < m) (hd : m ∣ q) {i : ℕ × ℕ}
    (hi : i ∈ conicLiftForm B q s) : residue m i ∈ conicLiftForm B m s := by
  obtain ⟨_, he⟩ := mem_conicLiftForm.mp hi
  have h1 : Int.ModEq m ((i.1 % m : ℕ) : ℤ) (i.1 : ℤ) := by
    rw [Int.natCast_modEq_iff]; exact Nat.mod_mod _ _
  have h2 : Int.ModEq m ((i.2 % m : ℕ) : ℤ) (i.2 : ℤ) := by
    rw [Int.natCast_modEq_iff]; exact Nat.mod_mod _ _
  refine mem_conicLiftForm.mpr ⟨⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩, ?_⟩
  refine Int.ModEq.trans ?_ (he.of_dvd (Int.natCast_dvd_natCast.mpr hd))
  rw [quadForm_expand B hB, quadForm_expand B hB]
  simp only [residue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmid : Int.ModEq m (2 * B 0 1 * ((i.1 % m : ℕ) : ℤ) * ((i.2 % m : ℕ) : ℤ))
      (2 * B 0 1 * (i.1 : ℤ) * (i.2 : ℤ)) := by
    simpa [mul_assoc] using (h1.mul h2).mul_left (2 * B 0 1)
  exact (((h1.pow 2).mul_left (B 0 0)).add hmid).add ((h2.pow 2).mul_left (B 1 1))

theorem conic_lifts_form {a b q s : ℕ} (ha : 0 < a) (hb : 0 < b)
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : IsReduced a b B)
    (hq : 0 < q) (hs : s.Coprime q) :
    (conicLiftForm B q s).card ≤ q.divisors.card ^ 3 * q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    simpa [conicLiftForm] using (card_filter_le (range 1 ×ˢ range 1)
      (fun i => Int.ModEq 1 (quadForm B ![i.1, i.2]) s))
  | prime_pow p e hp he => exact prime_lifts_form ha hb hB hp he rfl hs
  | coprime q₁ q₂ hq₁ hq₂ hq₁₂ ia ib =>
    let A := conicLiftForm B q₁ s
    let C := conicLiftForm B q₂ s
    have hcard : (conicLiftForm B (q₁ * q₂) s).card ≤ (A ×ˢ C).card := by
      refine card_le_card_of_injOn (fun i => (residue q₁ i, residue q₂ i)) ?_ ?_
      · intro i hi
        exact mem_product.mpr ⟨lift_restrict_form hB.sym (by omega) (dvd_mul_right _ _) hi,
          lift_restrict_form hB.sym (by omega) (dvd_mul_left _ _) hi⟩
      · intro i hi j hj he
        have hi' := (mem_conicLiftForm.mp hi).1
        have hj' := (mem_conicLiftForm.mp hj).1
        simp only [residue, Prod.mk.injEq] at he
        exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hq₁₂).mp
          ⟨he.1.1, he.2.1⟩).eq_of_lt_of_lt hi'.1 hj'.1)
          (((Nat.modEq_and_modEq_iff_modEq_mul hq₁₂).mp
          ⟨he.1.2, he.2.2⟩).eq_of_lt_of_lt hi'.2 hj'.2)
    obtain ⟨hs₁, hs₂⟩ := Nat.coprime_mul_iff_right.mp hs
    have h₁ := ia (by omega) hs₁
    have h₂ := ib (by omega) hs₂
    refine hcard.trans ?_
    rw [card_product, hq₁₂.card_divisors_mul, mul_pow, mul_mul_mul_comm (q₁.divisors.card ^ 3)]
    exact Nat.mul_le_mul h₁ h₂

-- Section 4: Long rows and long covering for a reduced form quadruple Q

lemma dense_fiber {ι κ : Type*} [DecidableEq κ] {S : Finset ι} (f : ι → κ)
    {N P V : ℝ} (hn : 0 < N) (hp : 0 < P) (hv : 0 < V)
    (hsize : ((S.image f).card : ℝ) ≤ V) (hc : V * N ≤ P * S.card) :
    ∃ z : κ, N ≤ P * ((S.filter fun i => f i = z).card : ℝ) := by
  have hs : S.Nonempty := by
    by_contra! h
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hc
    exact (mul_pos hv hn).not_ge hc
  obtain ⟨z, _, hmax⟩ := exists_max_image (S.image f)
    (fun z => (S.filter fun i => f i = z).card) (hs.image f)
  have hcard := card_le_mul_card_image (f := f) S _ hmax
  refine ⟨z, (mul_le_mul_iff_right₀ hv).mp (hc.trans ?_)⟩
  rw [mul_left_comm V P, mul_comm V]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (Nat.cast_le.mpr hcard).trans (by rw [Nat.cast_mul]; gcongr)

def remPair (q : ℕ) (x y : ℤ) := ((x % (q : ℤ)).toNat, (y % (q : ℤ)).toNat)

lemma rem_cast {q : ℕ} (hq : 0 < q) (x : ℤ) : ((x % (q : ℤ)).toNat : ℤ) = x % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma rem_conic_form {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.transpose = B)
    {q s : ℕ} (hq : 0 < q) {x y : ℤ} (hs : Int.ModEq q (quadForm B ![x, y]) s) :
    remPair q x y ∈ conicLiftForm B q s := by
  have hx := Int.emod_lt_of_pos x (by omega : 0 < (q : ℤ))
  have hy := Int.emod_lt_of_pos y (by omega : 0 < (q : ℤ))
  refine mem_conicLiftForm.mpr ⟨⟨by dsimp [remPair]; omega, by dsimp [remPair]; omega⟩, ?_⟩
  rw [quadForm_expand B hB]
  simp only [remPair, Matrix.cons_val_zero, Matrix.cons_val_one, rem_cast hq]
  have h1 : Int.ModEq q (x % (q : ℤ)) x := Int.emod_emod _ _
  have h2 : Int.ModEq q (y % (q : ℤ)) y := Int.emod_emod _ _
  have hq' : Int.ModEq q
      (B 0 0 * (x % (q : ℤ)) ^ 2 + 2 * B 0 1 * (x % (q : ℤ)) * (y % (q : ℤ)) +
        B 1 1 * (y % (q : ℤ)) ^ 2)
      (quadForm B ![x, y]) := by
    rw [quadForm_expand B hB]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmid : Int.ModEq q (2 * B 0 1 * (x % (q : ℤ)) * (y % (q : ℤ))) (2 * B 0 1 * x * y) := by
      simpa [mul_assoc] using (h1.mul h2).mul_left (2 * B 0 1)
    exact (((h1.pow 2).mul_left (B 0 0)).add hmid).add ((h2.pow 2).mul_left (B 1 1))
  exact hq'.trans hs

lemma rem_quotient {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (he : (x % (q : ℤ)).toNat = (y % (q : ℤ)).toNat) :
    (x : ℝ) - y = q * (((x / (q : ℤ) : ℤ) : ℝ) - ((y / (q : ℤ) : ℤ) : ℝ)) := by
  have h : x % (q : ℤ) = y % (q : ℤ) := by rw [← rem_cast hq x, he, rem_cast hq]
  have hx := Int.emod_add_mul_ediv x (q : ℤ)
  rw [h] at hx
  have hy := Int.emod_add_mul_ediv y (q : ℤ)
  have h' : x - y = (q : ℤ) * (x / (q : ℤ) - y / (q : ℤ)) := by rw [mul_sub]; omega
  exact_mod_cast h'

lemma remPair_turnQ (C : Matrix (Fin 2) (Fin 2) ℤ) {q : ℕ} (hq : 0 < q) (w : ℤ × ℤ) :
    remPair q (turnQ C w).1 (turnQ C w).2 =
      let T := JMat * C
      let r := remPair q w.1 w.2
      remPair q (T 0 0 * r.1 + T 0 1 * r.2) (T 1 0 * r.1 + T 1 1 * r.2) := by
  set T := JMat * C
  have h1 : (turnQ C w).1 = T 0 0 * w.1 + T 0 1 * w.2 := by
    simp [turnQ, vecToPair, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vec2]
  have h2 : (turnQ C w).2 = T 1 0 * w.1 + T 1 1 * w.2 := by
    simp [turnQ, vecToPair, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vec2]
  have hmod1 : Int.ModEq q (w.1 % (q : ℤ)) w.1 := Int.emod_emod _ _
  have hmod2 : Int.ModEq q (w.2 % (q : ℤ)) w.2 := Int.emod_emod _ _
  have hm1 : (T 0 0 * w.1 + T 0 1 * w.2) % (q : ℤ) =
      (T 0 0 * ((w.1 % (q : ℤ)).toNat : ℤ) + T 0 1 * ((w.2 % (q : ℤ)).toNat : ℤ)) % (q : ℤ) := by
    rw [rem_cast hq, rem_cast hq]
    exact (((hmod1.mul_left (T 0 0)).add (hmod2.mul_left (T 0 1))).symm)
  have hm2 : (T 1 0 * w.1 + T 1 1 * w.2) % (q : ℤ) =
      (T 1 0 * ((w.1 % (q : ℤ)).toNat : ℤ) + T 1 1 * ((w.2 % (q : ℤ)).toNat : ℤ)) % (q : ℤ) := by
    rw [rem_cast hq, rem_cast hq]
    exact (((hmod1.mul_left (T 1 0)).add (hmod2.mul_left (T 1 1))).symm)
  simp only [remPair, h1, h2, hm1, hm2]

lemma long_rows_Q {ι : Type*} (S : Finset ι) (w : ι → ℤ × ℤ) (x y : ι → ℤ)
    {a b q s : ℕ} {B : Matrix (Fin 2) (Fin 2) ℤ} {N : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : IsReduced a b B)
    (hq : 0 < q) (hs : s.Coprime q) (hn : 0 ≤ N)
    (φ : ℕ × ℕ → ℕ × ℕ) (hφ : ∀ i ∈ S, remPair q (x i) (y i) = φ (remPair q (w i).1 (w i).2))
    (hy : ∀ i ∈ S, ∀ j ∈ S, |(y i : ℝ) - y j| ≤ q * N)
    (hm : ∀ i ∈ S, Int.ModEq q (quadForm B (vec2 (w i))) s) :
    ((S.image fun i => (remPair q (x i) (y i), y i)).card : ℝ) ≤ tau q ^ 3 * q * (N + 1) := by
  let T := S.image fun i => (remPair q (x i) (y i), y i)
  let A := (conicLiftForm B q s).image φ
  have hA : (A.card : ℝ) ≤ tau q ^ 3 * q := by
    have ht := (card_image_le (s := conicLiftForm B q s) (f := φ)).trans
      (conic_lifts_form ha hb hB hq hs)
    unfold tau; exact_mod_cast ht
  have hf : Set.MapsTo (fun z : (ℕ × ℕ) × ℤ => z.1) T A := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    rw [hφ i hi]
    exact mem_image_of_mem φ (rem_conic_form hB.sym hq (hm i hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ N + 1))
  change (T.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun δ _ => ?_
  let F := T.filter fun z => z.1 = δ
  let g := fun z : (ℕ × ℕ) × ℤ => z.2 / (q : ℤ)
  have hg {z z' : (ℕ × ℕ) × ℤ} (hz : z ∈ F) (hz' : z' ∈ F) :
      (z.2 : ℝ) - z'.2 = q * ((g z : ℝ) - g z') ∧ |(z.2 : ℝ) - z'.2| ≤ q * N := by
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hz', he'⟩ := mem_filter.mp hz'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz'
    exact ⟨rem_quotient hq (congrArg Prod.snd (he.trans he'.symm)), hy i hi j hj⟩
  have hinj : Set.InjOn g F := by
    intro z hz z' hz' he
    apply Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm)
    have h := (hg hz hz').1
    rw [he, sub_self, mul_zero] at h; exact_mod_cast sub_eq_zero.mp h
  rw [← card_image_of_injOn hinj]
  apply image_span _ _ hn
  intro z hz z' hz'
  obtain ⟨he, hle⟩ := hg hz hz'
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at hle
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq)).mp hle

theorem long_row_inverse_Q {ι : Type*} (S : Finset ι) (w : ι → ℤ × ℤ) (x y : ι → ℤ)
    {a b q s : ℕ} {B : Matrix (Fin 2) (Fin 2) ℤ} {N P D t v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : IsReduced a b B)
    (hq : 0 < q) (hs : s.Coprime q) (hp : 1 ≤ P) (hn : 4 * P < N)
    (hd : 0 ≤ D) (hpe : 64 * P ^ 2 * D ≤ 1)
    (φ : ℕ × ℕ → ℕ × ℕ) (hφ : ∀ i ∈ S, remPair q (x i) (y i) = φ (remPair q (w i).1 (w i).2))
    (hinj : Set.InjOn (fun i => (x i, y i)) S)
    (hx : ∀ i ∈ S, ∀ j ∈ S, |(x i : ℝ) - x j| ≤ q * N)
    (hy : ∀ i ∈ S, ∀ j ∈ S, |(y i : ℝ) - y j| ≤ q * N)
    (hm : ∀ i ∈ S, Int.ModEq q (quadForm B (vec2 (w i))) s)
    (hc : tau q ^ 3 * q * (N + 1) * N ≤ P * S.card)
    (he : ∀ i ∈ S, NearInteger D (q * (t * x i + v * y i))) :
    ∃ d a' : ℤ, 0 < d ∧ (d : ℝ) ≤ 2 * P ∧ N * |d * ((q : ℝ) ^ 2 * t) - a'| ≤ 24 * P ^ 2 * D := by
  classical
  have hn' : 0 < N := by linarith
  have ht : 0 < tau q := lt_of_lt_of_le zero_lt_one (one_le_tau hq)
  obtain ⟨z, hz⟩ := dense_fiber _ hn' (by linarith : 0 < P) (by positivity)
    (long_rows_Q S w x y ha hb hB hq hs hn'.le φ hφ hy hm) hc
  let F := S.filter fun i => (remPair q (x i) (y i), y i) = z
  let g := fun i => x i / (q : ℤ)
  have hf : F ⊆ S := filter_subset _ _
  have hr (i : ι) (hi : i ∈ F) : (x i : ℝ) = z.1.1 + (q : ℝ) * g i ∧ y i = z.2 := by
    have h := (mem_filter.mp hi).2
    refine ⟨?_, congrArg Prod.snd h⟩
    have h' : (x i % (q : ℤ)).toNat = z.1.1 := congrArg (fun z => z.1.1) h
    have h₁ := Int.emod_add_mul_ediv (x i) (q : ℤ)
    rw [← rem_cast hq, h'] at h₁
    exact_mod_cast h₁.symm
  have hg : Set.InjOn g F := by
    intro i hi j hj h
    apply hinj (hf hi) (hf hj)
    refine Prod.ext ?_ ((hr i hi).2.trans (hr j hj).2.symm)
    have h' : (x i : ℝ) = x j := by rw [(hr i hi).1, (hr j hj).1, h]
    exact_mod_cast h'
  let b' := q * (t * z.1.1 + v * z.2)
  have he' : ∀ j ∈ F.image g, ∃ a' : ℤ, |(q : ℝ) ^ 2 * t * j + b' - a'| ≤ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨a', ha'⟩ := he i (hf hi)
    rw [(hr i hi).1, (hr i hi).2] at ha'
    exact ⟨a', by convert ha' using 3; unfold b'; ring⟩
  choose! r hr' using he'
  apply linear_inverse hp hn hd hpe _ _ r hr'
  · intro u hu l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
    have h := hx i (hf hi) j (hf hj)
    rw [(hr i hi).1, (hr j hj).1, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at h
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq)).mp h
  · rw [card_image_of_injOn hg]; exact hz

def closeFraction (U D t : ℝ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ U ∧ ∃ a : ℤ, |t - a / (u : ℝ)| ≤ D

lemma closeFraction_of_mul {U D t : ℝ} {m a : ℤ} (hm : 0 < m) (hu : (m : ℝ) ≤ U)
    (he : |(m : ℝ) * t - a| ≤ D) : closeFraction U D t := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hm'' : (0 : ℝ) < m := by linarith
  have heq : (m.toNat : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm.le
  refine ⟨m.toNat, by omega, heq.trans_le hu, a, ?_⟩
  rw [heq, sub_div' hm''.ne', abs_div, abs_of_pos hm'', mul_comm t]
  exact (div_le_self (abs_nonneg _) hm').trans he

lemma closeFraction_pair {U D x y : ℝ} (hx : closeFraction U D x) (hy : closeFraction U D y) :
    ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ U ^ 2 ∧ ∃ a b : ℤ,
      |x - a / (u : ℝ)| ≤ D ∧ |y - b / (u : ℝ)| ≤ D := by
  obtain ⟨m, hm, hm', a, ha⟩ := hx
  obtain ⟨n, hn, hn', b, hb⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_, a * n, b * m, ?_, ?_⟩
  · rw [sq, Nat.cast_mul]; exact mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')
  · push_cast; rw [mul_div_mul_right _ _ (by positivity : (n : ℝ) ≠ 0)]; exact ha
  · push_cast; rw [mul_comm (m : ℝ), mul_div_mul_right _ _ (by positivity : (m : ℝ) ≠ 0)]; exact hb

lemma quadratic_cluster {Qset : Finset ℕ} {R V M E t : ℝ} (hr : 0 < R) (hv : 0 < V)
    (hm : 1 ≤ M) (hvm : V ≤ M) (he : 0 ≤ E) (hsmall : 98304 * M ^ 5 * E ≤ 1)
    (hrange : ∀ q ∈ Qset, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hc : V * R ≤ M * Qset.card)
    (hw : ∀ q ∈ Qset, ∃ d a : ℤ, 0 < d ∧ (d : ℝ) ≤ V ∧ |d * ((q : ℝ) ^ 2 * t) - a| ≤ E) :
    closeFraction (1024 * M ^ 5) (36864 * M ^ 5 * E / R ^ 2) t := by
  have hm' := hv.trans_le hvm
  have hM := one_le_pow₀ (n := 5) hm
  choose! d a hd hd' ha using hw
  have hi : ((Qset.image d).card : ℝ) ≤ V := by
    have hsub : Qset.image d ⊆ Icc (1 : ℤ) ⌊V⌋ := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨hd q hq, Int.le_floor.mpr (hd' q hq)⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Int.card_Icc, add_sub_cancel_right]
    have hn : (0 : ℤ) ≤ ⌊V⌋ := Int.floor_nonneg.mpr hv.le
    have hcast : (⌊V⌋.toNat : ℝ) = (⌊V⌋ : ℤ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast]; exact Int.floor_le _
  obtain ⟨z, hz⟩ := dense_fiber d hr hm' hv hi hc
  let F := Qset.filter fun q => d q = z
  have hF : F.Nonempty := by
    by_contra! h
    change R ≤ M * F.card at hz
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hz; linarith
  obtain ⟨q, hq⟩ := hF
  obtain ⟨hq', hqz⟩ := mem_filter.mp hq
  have hzp : 0 < z := hqz ▸ hd q hq'
  have hzu : (z : ℝ) ≤ M := by rw [← hqz]; exact (hd' q hq').trans hvm
  have hs : F ⊆ Qset := filter_subset _ _
  rcases le_or_gt R (32 * M ^ 2) with hlow | hhigh
  · have hqpos : (0 : ℝ) < q := by linarith [(hrange q hq').1]
    have hqpos' := Nat.cast_pos.mp hqpos
    refine closeFraction_of_mul (m := z * (q : ℤ) ^ 2) (a := a q) (by positivity) ?_ ?_
    · push_cast
      rw [show 1024 * M ^ 5 = M * (32 * M ^ 2) ^ 2 by ring]
      exact mul_le_mul hzu (pow_le_pow_left₀ hqpos.le ((hrange q hq').2.trans hlow) 2) (sq_nonneg _) hm'.le
    · have he' := ha q hq'
      rw [hqz] at he'
      push_cast; rw [mul_assoc]
      refine he'.trans ((le_div_iff₀ (by positivity)).mpr ?_)
      rw [mul_comm E]
      apply mul_le_mul_of_nonneg_right _ he
      have h₁ := pow_le_pow_left₀ hr.le hlow 2
      have h₂ := pow_le_pow_right₀ hm (by decide : 4 ≤ (5 : ℕ))
      linarith only [h₁, h₂, hM]
  · let S := F.image (fun q : ℕ => (q : ℤ))
    have hS : S.card = F.card := card_image_of_injective _ Nat.cast_injective
    have hr' (i : ℤ) (hi : i ∈ S) : R / 2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ R := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
      rw [Int.cast_natCast]; exact hrange _ (hs hn)
    have hE (i : ℤ) (hi : i ∈ S) : |(z * t) * (i : ℝ) ^ 2 - a i.toNat| ≤ E := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
      rw [Int.cast_natCast, Int.toNat_natCast, ← (mem_filter.mp hn).2, mul_assoc, mul_comm t]
      exact ha _ (hs hn)
    obtain ⟨m, b', hmp, hmu, hb'⟩ := quadratic_inverse hm hhigh he hsmall hr'
      (by rw [hS]; exact hz) (fun i => a i.toNat) hE
    refine closeFraction_of_mul (m := m * z) (a := b') (by positivity) ?_ ?_
    · rw [Int.cast_mul]
      refine (mul_le_mul hmu hzu (by positivity) (by positivity)).trans ?_
      linarith only [pow_le_pow_right₀ hm (by decide : 4 ≤ (5 : ℕ)), hM]
    · rw [Int.cast_mul, mul_assoc, le_div_iff₀ (by positivity), mul_comm]; exact hb'

def longClusterQ (Q : FormQuad) (q : ℕ) (N P D t v : ℝ) : Prop :=
  ∃ s : ℕ, s.Coprime q ∧ ∃ W : Finset (ℤ × ℤ),
    (∀ w ∈ W, ∀ z ∈ W, |((turnQ Q.2.2.2 w).1 : ℝ) - (turnQ Q.2.2.2 z).1| ≤ q * N) ∧
    (∀ w ∈ W, ∀ z ∈ W, |((turnQ Q.2.2.2 w).2 : ℝ) - (turnQ Q.2.2.2 z).2| ≤ q * N) ∧
    (∀ w ∈ W, Int.ModEq q (quadForm Q.2.1 (vec2 w)) s) ∧
    tau q ^ 3 * q * (N + 1) * N ≤ P * W.card ∧
    ∀ w ∈ W, NearInteger D (q * (t * (turnQ Q.2.2.2 w).1 + v * (turnQ Q.2.2.2 w).2))

theorem long_covering_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {Qset : Finset ℕ} {N R P M D E t v : ℝ}
    (hr : 0 < R) (hp : 1 ≤ P) (hn : 4 * P < N) (hm : 2 * P ≤ M)
    (hd : 0 ≤ D) (hpe : 64 * P ^ 2 * D ≤ 1) (he : 24 * P ^ 2 * D ≤ N * E)
    (hsmall : 98304 * M ^ 5 * E ≤ 1)
    (hrange : ∀ q ∈ Qset, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hc : 2 * P * R ≤ M * Qset.card)
    (hw : ∀ q ∈ Qset, longClusterQ Q q N P D t v) :
    ∃ u : ℕ, 1 ≤ u ∧ (u : ℝ) ≤ (1024 * M ^ 5) ^ 2 ∧ ∃ a' b' : ℤ,
      |t - a' / (u : ℝ)| ≤ 36864 * M ^ 5 * E / R ^ 2 ∧
      |v - b' / (u : ℝ)| ≤ 36864 * M ^ 5 * E / R ^ 2 := by
  have hn' : 0 < N := by linarith
  have he' : 0 ≤ E := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 24 * P ^ 2 * D).trans he) hn'
  have hq (q : ℕ) (h : q ∈ Qset) : 0 < q :=
    Nat.cast_pos.mp (by linarith [(hrange q h).1] : (0 : ℝ) < q)
  have hinjT := turnQ_injective ha hb hab hQ
  have h (x : ℝ) := quadratic_cluster (t := x) hr (by linarith : 0 < 2 * P) (by linarith : 1 ≤ M)
    hm he' hsmall hrange hc
  apply closeFraction_pair
  · apply h t
    intro q hq'
    obtain ⟨s, hs, W, hx, hy, hmod, hcard, hnear⟩ := hw q hq'
    let T := JMat * Q.2.2.2
    let φ : ℕ × ℕ → ℕ × ℕ := fun r =>
      remPair q (T 0 0 * r.1 + T 0 1 * r.2) (T 1 0 * r.1 + T 1 1 * r.2)
    obtain ⟨d, a', hd', hd'', ha'⟩ := long_row_inverse_Q W id
      (fun w => (turnQ Q.2.2.2 w).1) (fun w => (turnQ Q.2.2.2 w).2)
      ha hb hB (hq q hq') hs hp hn hd hpe φ
      (fun w _ => remPair_turnQ Q.2.2.2 (hq q hq') w)
      (fun _ _ _ _ heq => hinjT (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
      hx hy hmod hcard hnear
    exact ⟨d, a', hd', hd'', (mul_le_mul_iff_right₀ hn').mp (ha'.trans he)⟩
  · apply h v
    intro q hq'
    obtain ⟨s, hs, W, hx, hy, hmod, hcard, hnear⟩ := hw q hq'
    let T := JMat * Q.2.2.2
    let φ : ℕ × ℕ → ℕ × ℕ := fun r =>
      Prod.swap (remPair q (T 0 0 * r.1 + T 0 1 * r.2) (T 1 0 * r.1 + T 1 1 * r.2))
    obtain ⟨d, a', hd', hd'', ha'⟩ := long_row_inverse_Q W id
      (fun w => (turnQ Q.2.2.2 w).2) (fun w => (turnQ Q.2.2.2 w).1) (t := v) (v := t)
      ha hb hB (hq q hq') hs hp hn hd hpe φ
      (fun w _ => congrArg Prod.swap (remPair_turnQ Q.2.2.2 (hq q hq') w))
      (fun _ _ _ _ heq => hinjT (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)))
      hy hx hmod hcard (fun w hw' => by rw [add_comm]; exact hnear w hw')
    exact ⟨d, a', hd', hd'', (mul_le_mul_iff_right₀ hn').mp (ha'.trans he)⟩

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
