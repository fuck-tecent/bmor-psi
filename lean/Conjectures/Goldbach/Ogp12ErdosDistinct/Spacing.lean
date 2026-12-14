import Mathlib

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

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

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
