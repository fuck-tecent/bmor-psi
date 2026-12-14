import Mathlib

namespace SchmidtDisc

open Finset

/-- Sign of the `i`-th binary digit of `a`. -/
noncomputable def eps (i a : ℕ) : ℝ := if (a / 2 ^ i) % 2 = 0 then 1 else -1

/-- Flip the `i`-th binary digit of `a`. -/
def flip (i a : ℕ) : ℕ := if (a / 2 ^ i) % 2 = 0 then a + 2 ^ i else a - 2 ^ i

lemma succ_quot (i a : ℕ) : (a + 2 ^ i) / 2 ^ i = a / 2 ^ i + 1 :=
  Nat.add_div_right _ (by positivity)

lemma flip_cases (i a : ℕ) :
    ((a / 2 ^ i) % 2 = 0 ∧ flip i a = a + 2 ^ i) ∨
    (∃ a', (a' / 2 ^ i) % 2 = 0 ∧ a = a' + 2 ^ i ∧ flip i a = a') := by
  by_cases h : (a / 2 ^ i) % 2 = 0
  · left
    exact ⟨h, by simp [flip, h]⟩
  · right
    have hpos : 0 < 2 ^ i := by positivity
    have hle : 2 ^ i ≤ a := by
      by_contra hlt
      rw [Nat.div_eq_of_lt (by omega)] at h
      exact h (by norm_num)
    have hq : a / 2 ^ i = (a - 2 ^ i) / 2 ^ i + 1 := by
      rw [← Nat.add_div_right _ hpos, Nat.sub_add_cancel hle]
    refine ⟨a - 2 ^ i, ?_, by omega, by simp [flip, h]⟩
    omega

lemma eps_even (i a : ℕ) (h : (a / 2 ^ i) % 2 = 0) :
    eps i a = 1 ∧ eps i (a + 2 ^ i) = -1 := by
  constructor
  · simp [eps, h]
  · have h2 : (a / 2 ^ i + 1) % 2 = 1 := by omega
    simp [eps, h2]

lemma eps_flip (i a : ℕ) : eps i (flip i a) = - eps i a := by
  rcases flip_cases i a with ⟨h, hf⟩ | ⟨a', h, rfl, hf⟩
  · rw [hf, (eps_even i a h).1, (eps_even i a h).2]
  · rw [hf, (eps_even i a' h).1, (eps_even i a' h).2]
    norm_num

lemma flip_flip (i a : ℕ) : flip i (flip i a) = a := by
  rcases flip_cases i a with ⟨h, hf⟩ | ⟨a', h, rfl, hf⟩
  · rw [hf]
    have h2 : (a / 2 ^ i + 1) % 2 = 1 := by omega
    simp [flip, h2]
  · rw [hf]
    simp [flip, h]

lemma flip_cast (i a : ℕ) : ((flip i a : ℕ) : ℝ) = a + eps i a * 2 ^ i := by
  rcases flip_cases i a with ⟨h, hf⟩ | ⟨a', h, rfl, hf⟩
  · rw [hf, (eps_even i a h).1]
    push_cast
    ring
  · rw [hf, (eps_even i a' h).2]
    push_cast
    ring

lemma shift_div (i t a : ℕ) (hit : i < t) (h : (a / 2 ^ i) % 2 = 0) :
    (a + 2 ^ i) / 2 ^ t = a / 2 ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = i + 1 + s := ⟨t - (i + 1), by omega⟩
  have e : (2 : ℕ) ^ (i + 1 + s) = 2 ^ i * 2 * 2 ^ s := by ring
  rw [e]
  simp only [← Nat.div_div_eq_div_mul]
  rw [succ_quot]
  congr 1
  omega

lemma flip_div (i t a : ℕ) (hit : i < t) : flip i a / 2 ^ t = a / 2 ^ t := by
  rcases flip_cases i a with ⟨h, hf⟩ | ⟨a', h, rfl, hf⟩
  · rw [hf, shift_div i t a hit h]
  · rw [hf, shift_div i t a' hit h]

lemma flip_lt (i m a : ℕ) (hi : i < m) (ha : a < 2 ^ m) : flip i a < 2 ^ m := by
  by_contra hcon
  push Not at hcon
  have h1 : 0 < flip i a / 2 ^ m := Nat.div_pos hcon (by positivity)
  rw [flip_div i m a hi, Nat.div_eq_of_lt ha] at h1
  exact lt_irrefl _ h1

lemma eps_flip_of_lt (i i' a : ℕ) (h : i < i') : eps i' (flip i a) = eps i' a := by
  unfold eps
  rw [flip_div i i' a h]

lemma sum_flip (i m : ℕ) (hi : i < m) (φ : ℕ → ℝ) :
    ∑ a ∈ range (2 ^ m), φ (flip i a) = ∑ a ∈ range (2 ^ m), φ a := by
  apply Finset.sum_nbij' (flip i) (flip i)
  · intro a ha
    rw [mem_range] at *
    exact flip_lt i m a hi ha
  · intro a ha
    rw [mem_range] at *
    exact flip_lt i m a hi ha
  · intro a _
    exact flip_flip i a
  · intro a _
    exact flip_flip i a
  · intro a _
    rfl

lemma eps_sq (i a : ℕ) : eps i a * eps i a = 1 := by
  unfold eps
  split_ifs <;> norm_num

lemma lt_iff_div_lt (d u v : ℕ) (h : u / d ≠ v / d) : u < v ↔ u / d < v / d := by
  constructor
  · intro huv
    exact lt_of_le_of_ne (Nat.div_le_div_right huv.le) h
  · intro hlt
    by_contra hcon
    push Not at hcon
    exact absurd (Nat.div_le_div_right (c := d) hcon) (not_le.mpr hlt)


lemma sum_anti (α m : ℕ) (hα : α < m) (φ : ℕ → ℝ) (h : ∀ a, φ (flip α a) = - φ a) :
    ∑ a ∈ range (2 ^ m), φ a = 0 := by
  have h0 := sum_flip α m hα φ
  simp only [h, Finset.sum_neg_distrib] at h0
  linarith

lemma eps_abs (i a : ℕ) : |eps i a| = 1 := by
  unfold eps
  split_ifs <;> simp

lemma prod_sub_one_top (u : ℕ → ℝ) (k : ℕ) :
    ∏ j ∈ range k, (1 + u j) - 1 = ∑ j ∈ range k, u j * ∏ i ∈ range j, (1 + u i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
    ring

lemma prod_sub_one_bot (u : ℕ → ℝ) (j : ℕ) :
    ∏ i ∈ range j, (1 + u i) - 1
      = ∑ i ∈ range j, u i * ∏ l ∈ Finset.Ico (i + 1) j, (1 + u l) := by
  have h := Finset.sum_range_sub' (fun i => ∏ l ∈ Finset.Ico i j, (1 + u l)) j
  have e0 : ∏ l ∈ Finset.Ico 0 j, (1 + u l) = ∏ i ∈ range j, (1 + u i) := by
    rw [Finset.range_eq_Ico]
  have e1 : ∏ l ∈ Finset.Ico j j, (1 + u l) = 1 := by
    rw [Finset.Ico_self, Finset.prod_empty]
  simp only [e0, e1] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Finset.prod_eq_prod_Ico_succ_bot hi]
  ring

lemma geom_bound (j : ℕ) : ∑ i ∈ range j, ((5 : ℝ) / 8) ^ (j - (i + 1)) ≤ 8 / 3 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ i ∈ range j, ((5 : ℝ) / 8) ^ (j + 1 - (i + 1))
        = 5 / 8 * ∑ i ∈ range j, ((5 : ℝ) / 8) ^ (j - (i + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [← pow_succ']
      congr 1
      omega
    have e2 : j + 1 - (j + 1) = 0 := by omega
    rw [e, e2, pow_zero]
    linarith

lemma swap3 (s A : Finset ℕ) (D : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ A, D a b * ∑ j ∈ s, h j a b
      = ∑ j ∈ s, ∑ a ∈ A, ∑ b ∈ A, D a b * h j a b := by
  simp only [Finset.mul_sum]
  calc ∑ a ∈ A, ∑ b ∈ A, ∑ j ∈ s, D a b * h j a b
      = ∑ a ∈ A, ∑ j ∈ s, ∑ b ∈ A, D a b * h j a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma count_block (d u L : ℕ) (hd : 0 < d) :
    ∑ a ∈ range L, (if u / d = a / d then (1 : ℝ) else 0) ≤ d := by
  rw [Finset.sum_boole]
  have hsub : (range L).filter (fun a => u / d = a / d) ⊆
      Finset.Ico (u / d * d) (u / d * d + d) := by
    intro a ha
    rw [mem_filter] at ha
    rw [Finset.mem_Ico, ha.2]
    exact ⟨Nat.div_mul_le_self a d, Nat.lt_div_mul_add hd⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have h2 : (u / d * d + d - u / d * d) = d := by omega
  rw [h2] at hc
  exact_mod_cast hc

section pts

variable {N : ℕ} (p q : Fin N → ℕ)

noncomputable def cnt (a b : ℕ) : ℝ :=
  ∑ k : Fin N, (if p k < a then (1 : ℝ) else 0) * (if q k < b then (1 : ℝ) else 0)

noncomputable def g (i j a b : ℕ) : ℝ :=
  if ∃ k : Fin N, p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) ∧ q k / 2 ^ (j + 1) = b / 2 ^ (j + 1)
  then 0 else 1

noncomputable def f (i j a b : ℕ) : ℝ := eps i a * eps j b * g p q i j a b

noncomputable def disc (κ : ℝ) (a b : ℕ) : ℝ := cnt p q a b - κ * a * b

lemma g_flip_left (i i' j a b : ℕ) (h : i' ≤ i) :
    g p q i j (flip i' a) b = g p q i j a b := by
  unfold g
  rw [flip_div i' (i + 1) a (Nat.lt_succ_of_le h)]

lemma g_flip_right (i j j' a b : ℕ) (h : j ≤ j') :
    g p q i j' a (flip j b) = g p q i j' a b := by
  unfold g
  rw [flip_div j (j' + 1) b (Nat.lt_succ_of_le h)]

lemma g_sq_le (i j a b : ℕ) : g p q i j a b * g p q i j a b ≤ 1 := by
  unfold g
  split_ifs <;> norm_num

lemma f_sq_le (i j a b : ℕ) : (f p q i j a b) ^ 2 ≤ 1 := by
  have h1 := eps_sq i a
  have h2 := eps_sq j b
  have h3 := g_sq_le p q i j a b
  unfold f
  calc (eps i a * eps j b * g p q i j a b) ^ 2
      = (eps i a * eps i a) * (eps j b * eps j b) * (g p q i j a b * g p q i j a b) := by ring
    _ ≤ 1 := by
        rw [h1, h2]
        linarith

lemma f_abs_le (i j a b : ℕ) : |f p q i j a b| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mp (f_sq_le p q i j a b)

lemma f_zero_of_g (i j a b : ℕ) (h : g p q i j a b = 0) : f p q i j a b = 0 := by
  unfold f
  rw [h, mul_zero]

lemma f_flip_a_self (i j a b : ℕ) : f p q i j (flip i a) b = - f p q i j a b := by
  unfold f
  rw [eps_flip, g_flip_left p q i i j a b le_rfl]
  ring

lemma f_flip_b_self (i j a b : ℕ) : f p q i j a (flip j b) = - f p q i j a b := by
  unfold f
  rw [eps_flip, g_flip_right p q i j j a b le_rfl]
  ring

lemma f_flip_a_lt (i i' j a b : ℕ) (h : i' < i) :
    f p q i j (flip i' a) b = f p q i j a b := by
  unfold f
  rw [eps_flip_of_lt i' i a h, g_flip_left p q i i' j a b h.le]

lemma f_flip_b_lt (i j j' a b : ℕ) (h : j' < j) :
    f p q i j a (flip j' b) = f p q i j a b := by
  unfold f
  rw [eps_flip_of_lt j' j b h, g_flip_right p q i j' j a b h.le]

lemma second_diff (α β j a b : ℕ) (hβ : β ≤ j)
    (hg : ¬ ∃ k : Fin N, p k / 2 ^ (α + 1) = a / 2 ^ (α + 1) ∧
      q k / 2 ^ (j + 1) = b / 2 ^ (j + 1)) :
    cnt p q a b - cnt p q (flip α a) b - cnt p q a (flip β b)
      + cnt p q (flip α a) (flip β b) = 0 := by
  unfold cnt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  push Not at hg
  by_cases h1 : p k / 2 ^ (α + 1) = a / 2 ^ (α + 1)
  · have h2 := hg k h1
    have hfd := flip_div β (j + 1) b (Nat.lt_succ_of_le hβ)
    have e : (q k < flip β b) ↔ (q k < b) := by
      rw [lt_iff_div_lt (2 ^ (j + 1)) (q k) b h2,
        lt_iff_div_lt (2 ^ (j + 1)) (q k) (flip β b) (by rw [hfd]; exact h2), hfd]
    simp only [e]
    ring
  · have hfd := flip_div α (α + 1) a (Nat.lt_succ_self α)
    have e : (p k < flip α a) ↔ (p k < a) := by
      rw [lt_iff_div_lt (2 ^ (α + 1)) (p k) a h1,
        lt_iff_div_lt (2 ^ (α + 1)) (p k) (flip α a) (by rw [hfd]; exact h1), hfd]
    simp only [e]
    ring

lemma pointwise (κ : ℝ) (α β j a b : ℕ) (hβ : β ≤ j) (hg : g p q α j a b ≠ 0) :
    disc p q κ a b - disc p q κ (flip α a) b - disc p q κ a (flip β b)
        + disc p q κ (flip α a) (flip β b)
      = -(κ * 2 ^ α * 2 ^ β) * (eps α a * eps β b) := by
  have hg' : ¬ ∃ k : Fin N, p k / 2 ^ (α + 1) = a / 2 ^ (α + 1) ∧
      q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) := by
    intro hex
    apply hg
    unfold g
    rw [ite_eq_left hex]
  have hs := second_diff p q α β j a b hβ hg'
  unfold disc
  rw [flip_cast, flip_cast]
  linear_combination hs

lemma sum_disc_haar (κ : ℝ) (α β j m : ℕ) (hα : α < m) (hβ : β < m) (hβj : β ≤ j)
    (Φ : ℕ → ℕ → ℝ) (h1 : ∀ a b, Φ (flip α a) b = - Φ a b)
    (h2 : ∀ a b, Φ a (flip β b) = - Φ a b)
    (h3 : ∀ a b, g p q α j a b = 0 → Φ a b = 0) :
    ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * Φ a b
      = -(κ * 2 ^ α * 2 ^ β / 4) *
        ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), Φ a b * (eps α a * eps β b) := by
  have s1 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ (flip α a) b * Φ a b
      = - ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * Φ a b := by
    have h := sum_flip α m hα (fun a => ∑ b ∈ range (2 ^ m), disc p q κ a b * Φ a b)
    simp only [h1, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have s2 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a (flip β b) * Φ a b
      = - ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * Φ a b := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have h := sum_flip β m hβ (fun b => disc p q κ a b * Φ a b)
    simp only [h2, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have s3 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
        disc p q κ (flip α a) (flip β b) * Φ a b
      = ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * Φ a b := by
    have h := sum_flip α m hα
      (fun a => ∑ b ∈ range (2 ^ m), disc p q κ a (flip β b) * Φ a b)
    simp only [h1, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have s4 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), Φ a b *
        (disc p q κ a b - disc p q κ (flip α a) b - disc p q κ a (flip β b)
          + disc p q κ (flip α a) (flip β b))
      = -(κ * 2 ^ α * 2 ^ β) *
        ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), Φ a b * (eps α a * eps β b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hg : g p q α j a b = 0
    · rw [h3 a b hg]
      ring
    · rw [pointwise p q κ α β j a b hβj hg]
      ring
  have s5 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), Φ a b *
        (disc p q κ a b - disc p q κ (flip α a) b - disc p q κ a (flip β b)
          + disc p q κ (flip α a) (flip β b))
      = 4 * ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * Φ a b := by
    have e : ∀ a b, Φ a b *
        (disc p q κ a b - disc p q κ (flip α a) b - disc p q κ a (flip β b)
          + disc p q κ (flip α a) (flip β b))
        = disc p q κ a b * Φ a b - disc p q κ (flip α a) b * Φ a b
          - disc p q κ a (flip β b) * Φ a b + disc p q κ (flip α a) (flip β b) * Φ a b := by
      intro a b
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [s1, s2, s3]
    ring
  rw [s5] at s4
  linear_combination s4 / 4

lemma one_sub_g_le (i j a b : ℕ) :
    1 - g p q i j a b ≤ ∑ k : Fin N,
      (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
      (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0) := by
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤
      (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
      (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0) := by
    intro k _
    split_ifs <;> norm_num
  by_cases hg : ∃ k : Fin N, p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) ∧
      q k / 2 ^ (j + 1) = b / 2 ^ (j + 1)
  · obtain ⟨k, hk1, hk2⟩ := hg
    have h0 : g p q i j a b = 0 := by
      unfold g
      rw [ite_eq_left ⟨k, hk1, hk2⟩]
    have hk := Finset.single_le_sum hnn (Finset.mem_univ k)
    rw [ite_eq_left hk1, ite_eq_left hk2] at hk
    rw [h0]
    linarith
  · have h1 : g p q i j a b = 1 := by
      unfold g
      rw [ite_eq_right hg]
    have hs := Finset.sum_nonneg hnn
    rw [h1]
    linarith

lemma sum_g_ge (i j m : ℕ) :
    ((2 : ℝ) ^ m) ^ 2 - N * 2 ^ (i + 1) * 2 ^ (j + 1) ≤
      ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), g p q i j a b := by
  have h1 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), (1 - g p q i j a b) ≤
      ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), ∑ k : Fin N,
        (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
        (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0) :=
    Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => one_sub_g_le p q i j a b))
  have h2 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), ∑ k : Fin N,
        (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
        (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0)
      = ∑ k : Fin N,
        (∑ a ∈ range (2 ^ m), (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0)) *
        (∑ b ∈ range (2 ^ m), (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0)) := by
    calc ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), ∑ k : Fin N,
          (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
          (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0)
        = ∑ a ∈ range (2 ^ m), ∑ k : Fin N, ∑ b ∈ range (2 ^ m),
          (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
          (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ k : Fin N, ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m),
          (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0) *
          (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul_sum]
  have h3 : ∑ k : Fin N,
        (∑ a ∈ range (2 ^ m), (if p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) then (1 : ℝ) else 0)) *
        (∑ b ∈ range (2 ^ m), (if q k / 2 ^ (j + 1) = b / 2 ^ (j + 1) then (1 : ℝ) else 0))
      ≤ ∑ _k : Fin N, ((2 : ℝ) ^ (i + 1) * 2 ^ (j + 1)) := by
    apply Finset.sum_le_sum
    intro k _
    have c1 := count_block (2 ^ (i + 1)) (p k) (2 ^ m) (by positivity)
    have c2 := count_block (2 ^ (j + 1)) (q k) (2 ^ m) (by positivity)
    push_cast at c1 c2
    apply mul_le_mul c1 c2
    · apply Finset.sum_nonneg
      intro b _
      split_ifs <;> norm_num
    · positivity
  have h4 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), (1 - g p q i j a b)
      = ((2 : ℝ) ^ m) ^ 2 - ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), g p q i j a b := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h5 : ∑ _k : Fin N, ((2 : ℝ) ^ (i + 1) * 2 ^ (j + 1))
      = N * 2 ^ (i + 1) * 2 ^ (j + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- One factor of the Riesz product. -/
noncomputable def w (n j a b : ℕ) : ℝ := 1 + 1 / 4 * f p q (n - j) j a b

lemma w_bounds (n j a b : ℕ) : 0 ≤ w p q n j a b ∧ w p q n j a b ≤ 5 / 4 := by
  have h := abs_le.mp (f_abs_le p q (n - j) j a b)
  unfold w
  constructor <;> linarith [h.1, h.2]

lemma w_flip_a (n j k a b : ℕ) (hjk : j < k) (hk : k ≤ n) :
    w p q n j (flip (n - k) a) b = w p q n j a b := by
  unfold w
  rw [f_flip_a_lt p q (n - j) (n - k) j a b (by omega)]

lemma w_flip_b (n i l a b : ℕ) (h : i < l) :
    w p q n l a (flip i b) = w p q n l a b := by
  unfold w
  rw [f_flip_b_lt p q (n - l) l i a b h]

lemma mean_prod (n k : ℕ) (hk : k ≤ n + 1) :
    ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)), ∏ j ∈ range k, w p q n j a b
      = (2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hz : ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        (∏ j ∈ range k, w p q n j a b) * f p q (n - k) k a b = 0 := by
      apply sum_anti (n - k) (n + 1) (by omega)
      intro a
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      have e1 : ∏ j ∈ range k, w p q n j (flip (n - k) a) b
          = ∏ j ∈ range k, w p q n j a b :=
        Finset.prod_congr rfl
          (fun j hj => w_flip_a p q n j k a b (mem_range.mp hj) (by omega))
      rw [f_flip_a_self, e1]
      ring
    have e : ∀ a b, ∏ j ∈ range (k + 1), w p q n j a b
        = ∏ j ∈ range k, w p q n j a b
          + 1 / 4 * ((∏ j ∈ range k, w p q n j a b) * f p q (n - k) k a b) := by
      intro a b
      rw [Finset.prod_range_succ]
      show _ * (1 + 1 / 4 * f p q (n - k) k a b) = _
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih', hz]
    ring

lemma main_term (n j : ℕ) (hj : j ≤ n) (hN : 2 * N ≤ 2 ^ n) (κ : ℝ)
    (hκ : κ * ((2 : ℝ) ^ (n + 1)) ^ 2 = N) :
    ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * f p q (n - j) j a b ≤ -((N : ℝ) * 2 ^ n / 8) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ n := ⟨_, rfl⟩
  have hTpos : 0 < T := by rw [hT]; positivity
  have hL : ((2 : ℝ) ^ (n + 1)) = 2 * T := by rw [hT, pow_succ]; ring
  have hNT : 2 * (N : ℝ) ≤ T := by rw [hT]; exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [hL] at hκ
  have hκT : κ * T ^ 2 = N / 4 := by linarith
  have hκ0 : 0 ≤ κ := by
    have h4 : 0 ≤ κ * T ^ 2 := by rw [hκT]; positivity
    exact nonneg_of_mul_nonneg_left h4 (by positivity)
  rw [sum_disc_haar p q κ (n - j) j j (n + 1) (by omega) (by omega) le_rfl
    (fun a b => f p q (n - j) j a b) (f_flip_a_self p q (n - j) j)
    (f_flip_b_self p q (n - j) j) (f_zero_of_g p q (n - j) j)]
  have hfg : ∀ a b, f p q (n - j) j a b * (eps (n - j) a * eps j b)
      = g p q (n - j) j a b := by
    intro a b
    have e1 := eps_sq (n - j) a
    have e2 := eps_sq j b
    unfold f
    linear_combination (eps j b * eps j b * g p q (n - j) j a b) * e1
      + g p q (n - j) j a b * e2
  simp only [hfg]
  have hG := sum_g_ge p q (n - j) j (n + 1)
  have e1 : (2 : ℝ) ^ (n - j) * 2 ^ j = T := by
    rw [hT, ← pow_add, Nat.sub_add_cancel hj]
  have e2 : (2 : ℝ) ^ (n - j + 1) * 2 ^ (j + 1) = 4 * T := by
    rw [← e1]
    ring
  rw [hL] at hG
  have hG' : 2 * T ^ 2 ≤ ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
      g p q (n - j) j a b := by
    have e3 : (N : ℝ) * 2 ^ (n - j + 1) * 2 ^ (j + 1) = 4 * N * T := by
      rw [mul_assoc, e2]
      ring
    rw [e3] at hG
    nlinarith
  have e4 : κ * 2 ^ (n - j) * 2 ^ j / 4 = κ * T / 4 := by
    rw [mul_assoc, e1]
  rw [e4, ← hT]
  have hc : 0 ≤ κ * T / 4 := by positivity
  have hm := mul_le_mul_of_nonneg_left hG' hc
  have e5 : κ * T / 4 * (2 * T ^ 2) = N * T / 8 := by
    have e6 : κ * T / 4 * (2 * T ^ 2) = (κ * T ^ 2) * T / 2 := by ring
    rw [e6, hκT]
    ring
  linarith

lemma pair_term (n i j : ℕ) (hij : i < j) (hj : j ≤ n) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (U : ℕ → ℕ → ℝ) (B : ℝ) (hUa : ∀ a b, U (flip (n - j) a) b = U a b)
    (hUb : ∀ a b, U a (flip i b) = U a b) (hUB : ∀ a b, |U a b| ≤ B) :
    |∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (f p q (n - i) i a b * f p q (n - j) j a b * U a b)|
      ≤ κ * 2 ^ (n - j) * 2 ^ i / 4 * (((2 : ℝ) ^ (n + 1)) ^ 2 * B) := by
  rw [sum_disc_haar p q κ (n - j) i j (n + 1) (by omega) (by omega) hij.le
    (fun a b => f p q (n - i) i a b * f p q (n - j) j a b * U a b) ?_ ?_ ?_]
  · have hc : 0 ≤ κ * 2 ^ (n - j) * 2 ^ i / 4 := by positivity
    rw [abs_mul, abs_neg, abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    have hpt : ∀ a b, |f p q (n - i) i a b * f p q (n - j) j a b * U a b
        * (eps (n - j) a * eps i b)| ≤ B := by
      intro a b
      rw [abs_mul, abs_mul, abs_mul, abs_mul, eps_abs, eps_abs]
      have k1 := f_abs_le p q (n - i) i a b
      have k2 := f_abs_le p q (n - j) j a b
      have k3 := hUB a b
      calc |f p q (n - i) i a b| * |f p q (n - j) j a b| * |U a b| * (1 * 1)
          = |f p q (n - i) i a b| * |f p q (n - j) j a b| * |U a b| := by ring
        _ ≤ 1 * 1 * B := by gcongr
        _ = B := by ring
    calc |∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
            f p q (n - i) i a b * f p q (n - j) j a b * U a b * (eps (n - j) a * eps i b)|
        ≤ ∑ a ∈ range (2 ^ (n + 1)), |∑ b ∈ range (2 ^ (n + 1)),
            f p q (n - i) i a b * f p q (n - j) j a b * U a b * (eps (n - j) a * eps i b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ range (2 ^ (n + 1)), ∑ _b ∈ range (2 ^ (n + 1)), B :=
          Finset.sum_le_sum (fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun b _ => hpt a b)))
      _ = ((2 : ℝ) ^ (n + 1)) ^ 2 * B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  · intro a b
    show f p q (n - i) i (flip (n - j) a) b * f p q (n - j) j (flip (n - j) a) b
        * U (flip (n - j) a) b = -(f p q (n - i) i a b * f p q (n - j) j a b * U a b)
    rw [f_flip_a_lt p q (n - i) (n - j) i a b (by omega), f_flip_a_self, hUa]
    ring
  · intro a b
    show f p q (n - i) i a (flip i b) * f p q (n - j) j a (flip i b)
        * U a (flip i b) = -(f p q (n - i) i a b * f p q (n - j) j a b * U a b)
    rw [f_flip_b_lt p q (n - j) j i a b hij, f_flip_b_self, hUb]
    ring
  · intro a b hg
    show f p q (n - i) i a b * f p q (n - j) j a b * U a b = 0
    rw [f_zero_of_g p q (n - j) j a b hg]
    ring

lemma term_j (n j : ℕ) (hj : j ≤ n) (hN : 2 * N ≤ 2 ^ n) (κ : ℝ)
    (hκ : κ * ((2 : ℝ) ^ (n + 1)) ^ 2 = N) :
    ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b)
      ≤ -((N : ℝ) * 2 ^ n / 24) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hκ0 : 0 ≤ κ := by
    have h4 : 0 ≤ κ * ((2 : ℝ) ^ (n + 1)) ^ 2 := by rw [hκ]; exact hN0
    exact nonneg_of_mul_nonneg_left h4 (by positivity)
  have dec : ∀ a b, f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b
      = f p q (n - j) j a b + 1 / 4 * ∑ i ∈ range j,
          (f p q (n - i) i a b * f p q (n - j) j a b
            * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b) := by
    intro a b
    have h : ∏ i ∈ range j, w p q n i a b - 1
        = ∑ i ∈ range j, 1 / 4 * f p q (n - i) i a b
            * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b :=
      prod_sub_one_bot (fun i => 1 / 4 * f p q (n - i) i a b) j
    have h' : ∏ i ∈ range j, w p q n i a b
        = 1 + ∑ i ∈ range j, 1 / 4 * f p q (n - i) i a b
            * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b := by linarith
    rw [h', mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have split : ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b)
      = ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
          disc p q κ a b * f p q (n - j) j a b
        + 1 / 4 * ∑ i ∈ range j, ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
          disc p q κ a b * (f p q (n - i) i a b * f p q (n - j) j a b
            * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b) := by
    rw [← swap3 (range j) (range (2 ^ (n + 1))) (disc p q κ)
      (fun i a b => f p q (n - i) i a b * f p q (n - j) j a b
            * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b)]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [dec a b]
    ring
  have hmain := main_term p q n j hj hN κ hκ
  have hpair : ∀ i ∈ range j, ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (f p q (n - i) i a b * f p q (n - j) j a b
          * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b)
      ≤ (N : ℝ) * 2 ^ n / 8 * ((5 : ℝ) / 8) ^ (j - (i + 1)) := by
    intro i hi
    rw [mem_range] at hi
    have hUB : ∀ a b, |∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b|
        ≤ ((5 : ℝ) / 4) ^ (j - (i + 1)) := by
      intro a b
      rw [abs_of_nonneg (Finset.prod_nonneg (fun l _ => (w_bounds p q n l a b).1))]
      calc ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b
          ≤ ∏ _l ∈ Finset.Ico (i + 1) j, ((5 : ℝ) / 4) :=
            Finset.prod_le_prod₀ (fun l _ => (w_bounds p q n l a b).1)
              (fun l _ => (w_bounds p q n l a b).2)
        _ = ((5 : ℝ) / 4) ^ (j - (i + 1)) := by
            rw [Finset.prod_const, Nat.card_Ico]
    have hpt := pair_term p q n i j hi hj κ hκ0
      (fun a b => ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b) (((5 : ℝ) / 4) ^ (j - (i + 1)))
      (fun a b => Finset.prod_congr rfl (fun l hl =>
        w_flip_a p q n l j a b (Finset.mem_Ico.mp hl).2 hj))
      (fun a b => Finset.prod_congr rfl (fun l hl =>
        w_flip_b p q n i l a b (Finset.mem_Ico.mp hl).1))
      hUB
    have hle := (le_abs_self _).trans hpt
    have e1 : (2 : ℝ) ^ (n - j) * 2 ^ i * 2 ^ (j - (i + 1)) * 2 = 2 ^ n := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      congr 1
      omega
    have e2 : ((5 : ℝ) / 8) ^ (j - (i + 1)) * 2 ^ (j - (i + 1))
        = ((5 : ℝ) / 4) ^ (j - (i + 1)) := by
      rw [← mul_pow]
      norm_num
    have e3 : κ * 2 ^ (n - j) * 2 ^ i / 4 *
        (((2 : ℝ) ^ (n + 1)) ^ 2 * ((5 : ℝ) / 4) ^ (j - (i + 1)))
        = (N : ℝ) * 2 ^ n / 8 * ((5 : ℝ) / 8) ^ (j - (i + 1)) := by
      linear_combination
        (-(κ * ((2 : ℝ) ^ (n + 1)) ^ 2 * ((2 : ℝ) ^ (n - j) * 2 ^ i) / 4)) * e2
        + ((2 : ℝ) ^ (n - j) * 2 ^ i * 2 ^ (j - (i + 1))
            * ((5 : ℝ) / 8) ^ (j - (i + 1)) / 4) * hκ
        + ((N : ℝ) * ((5 : ℝ) / 8) ^ (j - (i + 1)) / 8) * e1
    linarith
  have hsum : ∑ i ∈ range j, ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (f p q (n - i) i a b * f p q (n - j) j a b
          * ∏ l ∈ Finset.Ico (i + 1) j, w p q n l a b)
      ≤ (N : ℝ) * 2 ^ n / 8 * (8 / 3) := by
    calc _ ≤ ∑ i ∈ range j, (N : ℝ) * 2 ^ n / 8 * ((5 : ℝ) / 8) ^ (j - (i + 1)) :=
          Finset.sum_le_sum hpair
      _ = (N : ℝ) * 2 ^ n / 8 * ∑ i ∈ range j, ((5 : ℝ) / 8) ^ (j - (i + 1)) := by
          rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * 2 ^ n / 8 * (8 / 3) :=
          mul_le_mul_of_nonneg_left (geom_bound j) (by positivity)
  rw [split]
  linarith

theorem core2 (n : ℕ) (hN : 2 * N ≤ 2 ^ n) (M : ℝ)
    (hM : ∀ a b : ℕ, a < 2 ^ (n + 1) → b < 2 ^ (n + 1) →
      |cnt p q a b - (N : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ 2 * a * b| ≤ M) :
    ((n : ℝ) + 1) * (N : ℝ) ≤ 768 * M * 2 ^ n := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (N : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ 2 := ⟨_, rfl⟩
  have hLpos : (0 : ℝ) < ((2 : ℝ) ^ (n + 1)) ^ 2 := by positivity
  have hκ : κ * ((2 : ℝ) ^ (n + 1)) ^ 2 = N := by
    rw [hκdef, div_mul_cancel₀ _ hLpos.ne']
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by positivity) (by positivity))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hTpos : (0 : ℝ) < 2 ^ n := by positivity
  -- the decomposition of the Riesz product
  have dec : ∀ a b, ∏ j ∈ range (n + 1), w p q n j a b - 1
      = 1 / 4 * ∑ j ∈ range (n + 1),
          (f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b) := by
    intro a b
    have h : ∏ j ∈ range (n + 1), w p q n j a b - 1
        = ∑ j ∈ range (n + 1), 1 / 4 * f p q (n - j) j a b
            * ∏ i ∈ range j, w p q n i a b :=
      prod_sub_one_top (fun j => 1 / 4 * f p q (n - j) j a b) (n + 1)
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS1 : ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (∏ j ∈ range (n + 1), w p q n j a b - 1)
      = 1 / 4 * ∑ j ∈ range (n + 1), ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
          disc p q κ a b * (f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b) := by
    rw [← swap3 (range (n + 1)) (range (2 ^ (n + 1))) (disc p q κ)
      (fun j a b => f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [dec a b]
    ring
  have hS2 : ∑ j ∈ range (n + 1), ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (f p q (n - j) j a b * ∏ i ∈ range j, w p q n i a b)
      ≤ ∑ _j ∈ range (n + 1), (-((N : ℝ) * 2 ^ n / 24)) :=
    Finset.sum_le_sum (fun j hj => term_j p q n j (by rw [mem_range] at hj; omega) hN κ hκ)
  have hS3 : ∑ _j ∈ range (n + 1), (-((N : ℝ) * 2 ^ n / 24))
      = -(((n : ℝ) + 1) * N * 2 ^ n / 24) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  -- the trivial upper bound
  have hpt : ∀ a ∈ range (2 ^ (n + 1)), ∀ b ∈ range (2 ^ (n + 1)),
      |disc p q κ a b * (∏ j ∈ range (n + 1), w p q n j a b - 1)|
        ≤ M * (∏ j ∈ range (n + 1), w p q n j a b + 1) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    have hd := hM a b ha hb
    rw [← hκdef] at hd
    have hW0 : 0 ≤ ∏ j ∈ range (n + 1), w p q n j a b :=
      Finset.prod_nonneg (fun j _ => (w_bounds p q n j a b).1)
    have hW1 : |∏ j ∈ range (n + 1), w p q n j a b - 1|
        ≤ ∏ j ∈ range (n + 1), w p q n j a b + 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul]
    exact mul_le_mul hd hW1 (abs_nonneg _) hM0
  have hup : |∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (∏ j ∈ range (n + 1), w p q n j a b - 1)|
      ≤ M * (2 * ((2 : ℝ) ^ (n + 1) * 2 ^ (n + 1))) := by
    calc |∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
            disc p q κ a b * (∏ j ∈ range (n + 1), w p q n j a b - 1)|
        ≤ ∑ a ∈ range (2 ^ (n + 1)), |∑ b ∈ range (2 ^ (n + 1)),
            disc p q κ a b * (∏ j ∈ range (n + 1), w p q n j a b - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
            M * (∏ j ∈ range (n + 1), w p q n j a b + 1) :=
          Finset.sum_le_sum (fun a ha => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun b hb => hpt a ha b hb)))
      _ = M * (2 * ((2 : ℝ) ^ (n + 1) * 2 ^ (n + 1))) := by
          have hm := mean_prod p q n (n + 1) le_rfl
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, hm, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hlow := (abs_le.mp hup).1
  rw [hS1] at hlow
  have e : M * (2 * ((2 : ℝ) ^ (n + 1) * 2 ^ (n + 1))) = 8 * M * 2 ^ n * 2 ^ n := by
    rw [pow_succ]
    ring
  rw [e] at hlow
  have hfin : ((n : ℝ) + 1) * N * 2 ^ n ≤ 768 * M * 2 ^ n * 2 ^ n := by linarith
  exact le_of_mul_le_mul_right hfin hTpos

end pts

end SchmidtDisc

theorem Conjectures.Goldbach.Schmidt1972IrregularitiesOfDistribution1d : (
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ (x : ℕ → ℝ) (N : ℕ), 2 ≤ N →
    (∀ k : ℕ, 0 ≤ x k ∧ x k < 1) →
    ∃ (n : ℕ) (t : ℝ), 1 ≤ n ∧ n ≤ N ∧ 0 ≤ t ∧ t ≤ 1 ∧
      c * Real.log (N : ℝ) ≤
        |(((Finset.range n).filter (fun k => x k < t)).card : ℝ) - (n : ℝ) * t|
) := by
  refine ⟨1 / 20000, by norm_num, ?_⟩
  intro x N hN hx
  have hNpos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  by_cases hsmall : Real.log N ≤ 10000
  · refine ⟨1, 1 / 2, le_rfl, by omega, by norm_num, by norm_num, ?_⟩
    have hcard : ∀ s : Finset ℕ, s ⊆ Finset.range 1 →
        |(s.card : ℝ) - ((1 : ℕ) : ℝ) * (1 / 2)| = 1 / 2 := by
      intro s hs
      have hle := Finset.card_le_card hs
      rw [Finset.card_range] at hle
      have h01 : s.card = 0 ∨ s.card = 1 := by omega
      rcases h01 with h | h
      · rw [h, abs_of_neg (by norm_num)]
        norm_num
      · rw [h, abs_of_pos (by norm_num)]
        norm_num
    rw [hcard _ (Finset.filter_subset _ _)]
    linarith
  · by_contra hcon
    push Not at hcon hsmall
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.log 2 N + 2 := ⟨_, rfl⟩
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hN2 : 2 * N ≤ 2 ^ n := by
      rw [hn, pow_succ]
      omega
    have hN4 : 2 ^ n ≤ 4 * N := by
      rw [hn, pow_succ, pow_succ]
      omega
    have hL : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hLn : 0 < 2 ^ (n + 1) := by positivity
    have key := SchmidtDisc.core2 (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊)
      (fun k : Fin N => 2 ^ (n + 1) * (k : ℕ) / N) n hN2
      (1 / 20000 * Real.log N + 1) ?_
    · have hlog : Real.log N ≤ n := by
        have hle : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast (by omega : N ≤ 2 ^ n)
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        calc Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log (by linarith) hle
          _ = n * Real.log 2 := by rw [Real.log_pow]
          _ ≤ n * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n)
          _ = n := mul_one _
      have hle4 : ((2 : ℝ) ^ n) ≤ 4 * N := by exact_mod_cast hN4
      have hM0 : (0 : ℝ) ≤ 768 * (1 / 20000 * Real.log N + 1) := by positivity
      have m1 := mul_le_mul_of_nonneg_left hle4 hM0
      have hfin : ((n : ℝ) + 1) * N ≤ (3072 * (1 / 20000 * Real.log N + 1)) * N := by
        linarith
      have hfin2 := le_of_mul_le_mul_right hfin (by linarith : (0 : ℝ) < N)
      linarith
    · intro a b ha hb
      obtain ⟨nb, hnb⟩ : ∃ nb : ℕ, nb = (b * N + (2 ^ (n + 1) - 1)) / 2 ^ (n + 1) := ⟨_, rfl⟩
      have hchar : ∀ k : ℕ, k < nb ↔ 2 ^ (n + 1) * k < b * N := by
        intro k
        rw [hnb, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hLn]
        have e : (k + 1) * 2 ^ (n + 1) = 2 ^ (n + 1) * k + 2 ^ (n + 1) := by ring
        rw [e]
        omega
      have hbN : b * N ≤ 2 ^ (n + 1) * N := Nat.mul_le_mul_right N hb.le
      have hnbN : nb ≤ N := by
        by_contra hgt
        push Not at hgt
        have h3 := (hchar N).mp hgt
        omega
      have ht0 : 0 ≤ (a : ℝ) / 2 ^ (n + 1) := by positivity
      have ht1 : (a : ℝ) / 2 ^ (n + 1) ≤ 1 := by
        rw [div_le_one hL]
        exact_mod_cast ha.le
      have hc : ∀ s : Finset ℕ,
          (∀ k, k ∈ s ↔ (k < nb ∧ x k < (a : ℝ) / 2 ^ (n + 1))) →
          (s.card : ℝ) = SchmidtDisc.cnt (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊)
            (fun k : Fin N => 2 ^ (n + 1) * (k : ℕ) / N) a b := by
        intro s hs
        have e1 : ∀ k : ℕ, x k < (a : ℝ) / 2 ^ (n + 1) ↔ ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊ < a := by
          intro k
          have h0 : 0 ≤ (2 : ℝ) ^ (n + 1) * x k := mul_nonneg hL.le (hx k).1
          rw [Nat.floor_lt h0, lt_div_iff₀ hL, mul_comm]
        have hs' : s = (Finset.range N).filter (fun k : ℕ =>
            ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊ < a ∧ 2 ^ (n + 1) * k / N < b) := by
          ext k
          rw [hs k, Finset.mem_filter, Finset.mem_range, e1 k,
            Nat.div_lt_iff_lt_mul hNpos, hchar k]
          constructor
          · rintro ⟨k1, k2⟩
            exact ⟨Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le k1 hbN), k2, k1⟩
          · rintro ⟨_, k2, k3⟩
            exact ⟨k3, k2⟩
        have hcnt : SchmidtDisc.cnt (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊)
            (fun k : Fin N => 2 ^ (n + 1) * (k : ℕ) / N) a b
            = ∑ k ∈ Finset.range N, (if ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊ < a then (1 : ℝ) else 0)
              * (if 2 ^ (n + 1) * k / N < b then (1 : ℝ) else 0) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ =>
            (if ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊ < a then (1 : ℝ) else 0)
              * (if 2 ^ (n + 1) * k / N < b then (1 : ℝ) else 0)) N
        rw [hcnt, hs', Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro k _
        by_cases hp : ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊ < a <;>
          by_cases hq : 2 ^ (n + 1) * k / N < b <;> simp [hp, hq]
      have hΔ : |SchmidtDisc.cnt (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊)
            (fun k : Fin N => 2 ^ (n + 1) * (k : ℕ) / N) a b
            - (nb : ℝ) * ((a : ℝ) / 2 ^ (n + 1))| ≤ 1 / 20000 * Real.log N := by
        rcases Nat.eq_zero_or_pos nb with h0 | hpos
        · have h3 := hc ∅ (fun k => by simp [h0])
          rw [← h3, h0]
          simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
          positivity
        · have h3 := hcon nb ((a : ℝ) / 2 ^ (n + 1)) hpos hnbN ht0 ht1
          rw [hc _ (fun k => by simp)] at h3
          exact h3.le
      have hr1 : (b : ℝ) * N ≤ 2 ^ (n + 1) * nb := by
        have h3 : ¬ (2 ^ (n + 1) * nb < b * N) := fun h4 => lt_irrefl nb ((hchar nb).mpr h4)
        push Not at h3
        exact_mod_cast h3
      have hr2 : (2 : ℝ) ^ (n + 1) * nb ≤ b * N + 2 ^ (n + 1) := by
        rcases Nat.eq_zero_or_pos nb with h0 | hpos
        · rw [h0]
          simp only [Nat.cast_zero, mul_zero]
          positivity
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, nb = m + 1 := ⟨nb - 1, by omega⟩
          have h3 := (hchar m).mp (by omega)
          have h4 : 2 ^ (n + 1) * nb ≤ b * N + 2 ^ (n + 1) := by
            rw [hm, Nat.mul_succ]
            omega
          exact_mod_cast h4
      have hδ0 : 0 ≤ (nb : ℝ) - N * b / 2 ^ (n + 1) := by
        rw [sub_nonneg, div_le_iff₀ hL]
        linarith
      have hδ1 : (nb : ℝ) - N * b / 2 ^ (n + 1) ≤ 1 := by
        have h3 : (nb : ℝ) - 1 ≤ N * b / 2 ^ (n + 1) := by
          rw [le_div_iff₀ hL]
          linarith
        linarith
      have e : SchmidtDisc.cnt (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊)
            (fun k : Fin N => 2 ^ (n + 1) * (k : ℕ) / N) a b
            - (N : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ 2 * a * b
          = (SchmidtDisc.cnt (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * x k⌋₊)
            (fun k : Fin N => 2 ^ (n + 1) * (k : ℕ) / N) a b
            - (nb : ℝ) * ((a : ℝ) / 2 ^ (n + 1)))
            + (a : ℝ) / 2 ^ (n + 1) * ((nb : ℝ) - N * b / 2 ^ (n + 1)) := by
        field_simp
        ring
      rw [e]
      have hprod : |(a : ℝ) / 2 ^ (n + 1) * ((nb : ℝ) - N * b / 2 ^ (n + 1))| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg ht0 hδ0)]
        nlinarith
      exact (abs_add_le _ _).trans (by linarith)
