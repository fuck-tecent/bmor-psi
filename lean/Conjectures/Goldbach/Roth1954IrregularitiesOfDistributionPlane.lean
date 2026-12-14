import Mathlib

namespace RothDisc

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

lemma sym1 (i m : ℕ) (hi : i < m) (ψ : ℕ → ℝ) :
    ∑ a ∈ range (2 ^ m), eps i a * ψ a =
      (1 / 2) * ∑ a ∈ range (2 ^ m), eps i a * (ψ a - ψ (flip i a)) := by
  have h := sum_flip i m hi (fun a => eps i a * ψ (flip i a))
  simp only [eps_flip, flip_flip] at h
  have e : ∑ a ∈ range (2 ^ m), eps i a * (ψ a - ψ (flip i a)) =
      ∑ a ∈ range (2 ^ m), eps i a * ψ a - ∑ a ∈ range (2 ^ m), eps i a * ψ (flip i a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h' : ∑ a ∈ range (2 ^ m), eps i a * ψ (flip i a) =
      - ∑ a ∈ range (2 ^ m), eps i a * ψ a := by
    rw [← h]
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [e, h']
  ring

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

lemma sum_sq_orth {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : ι → κ → ℝ)
    (h : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → ∑ b ∈ t, F j b * F j' b = 0) :
    ∑ b ∈ t, (∑ j ∈ s, F j b) ^ 2 = ∑ j ∈ s, ∑ b ∈ t, (F j b) ^ 2 := by
  calc ∑ b ∈ t, (∑ j ∈ s, F j b) ^ 2
      = ∑ b ∈ t, ∑ j ∈ s, ∑ j' ∈ s, F j b * F j' b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ j ∈ s, ∑ j' ∈ s, ∑ b ∈ t, F j b * F j' b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ j ∈ s, ∑ b ∈ t, (F j b) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl
          intro b _
          ring
        · intro j' hj' hne
          exact h j hj j' hj' (Ne.symm hne)
        · intro hj'
          exact absurd hj hj'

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

lemma g_flip_left (i j a b : ℕ) : g p q i j (flip i a) b = g p q i j a b := by
  unfold g
  rw [flip_div i (i + 1) a (Nat.lt_succ_self i)]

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

lemma orth (i i' j j' m a : ℕ) (hj : j < j') (hm : j < m) :
    ∑ b ∈ range (2 ^ m), f p q i j a b * f p q i' j' a b = 0 := by
  have h := sum_flip j m hm (fun b => f p q i j a b * f p q i' j' a b)
  have h2 : ∀ b, f p q i j a (flip j b) * f p q i' j' a (flip j b) =
      -(f p q i j a b * f p q i' j' a b) := by
    intro b
    unfold f
    rw [eps_flip, eps_flip_of_lt j j' b hj, g_flip_right p q i j j a b le_rfl,
      g_flip_right p q i' j j' a b hj.le]
    ring
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

lemma sumF_sq (n a : ℕ) :
    ∑ b ∈ range (2 ^ (n + 1)), (∑ j ∈ range (n + 1), f p q (n - j) j a b) ^ 2
      ≤ ((n : ℝ) + 1) * 2 ^ (n + 1) := by
  rw [sum_sq_orth]
  · calc ∑ j ∈ range (n + 1), ∑ b ∈ range (2 ^ (n + 1)), (f p q (n - j) j a b) ^ 2
        ≤ ∑ j ∈ range (n + 1), ∑ b ∈ range (2 ^ (n + 1)), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro b _
          exact f_sq_le p q _ _ _ _
      _ = ((n : ℝ) + 1) * 2 ^ (n + 1) := by
          simp
  · intro j hj j' hj' hne
    rw [mem_range] at hj hj'
    rcases lt_or_gt_of_ne hne with h | h
    · exact orth p q _ _ j j' (n + 1) a h hj
    · have h0 := orth p q (n - j') (n - j) j' j (n + 1) a h hj'
      rw [← h0]
      apply Finset.sum_congr rfl
      intro b _
      ring

lemma second_diff (i j a b : ℕ)
    (hg : ¬ ∃ k : Fin N, p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) ∧
      q k / 2 ^ (j + 1) = b / 2 ^ (j + 1)) :
    cnt p q a b - cnt p q (flip i a) b - cnt p q a (flip j b)
      + cnt p q (flip i a) (flip j b) = 0 := by
  unfold cnt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  push Not at hg
  by_cases h1 : p k / 2 ^ (i + 1) = a / 2 ^ (i + 1)
  · have h2 := hg k h1
    have hfd := flip_div j (j + 1) b (Nat.lt_succ_self j)
    have e : (q k < flip j b) ↔ (q k < b) := by
      rw [lt_iff_div_lt (2 ^ (j + 1)) (q k) b h2,
        lt_iff_div_lt (2 ^ (j + 1)) (q k) (flip j b) (by rw [hfd]; exact h2), hfd]
    simp only [e]
    ring
  · have hfd := flip_div i (i + 1) a (Nat.lt_succ_self i)
    have e : (p k < flip i a) ↔ (p k < a) := by
      rw [lt_iff_div_lt (2 ^ (i + 1)) (p k) a h1,
        lt_iff_div_lt (2 ^ (i + 1)) (p k) (flip i a) (by rw [hfd]; exact h1), hfd]
    simp only [e]
    ring

lemma pointwise (κ : ℝ) (i j a b : ℕ) :
    g p q i j a b * (eps i a * eps j b * (disc p q κ a b - disc p q κ (flip i a) b
        - disc p q κ a (flip j b) + disc p q κ (flip i a) (flip j b)))
      = g p q i j a b * (-(κ * 2 ^ i * 2 ^ j)) := by
  by_cases hg : ∃ k : Fin N, p k / 2 ^ (i + 1) = a / 2 ^ (i + 1) ∧
      q k / 2 ^ (j + 1) = b / 2 ^ (j + 1)
  · have h0 : g p q i j a b = 0 := by
      unfold g
      rw [ite_eq_left hg]
    rw [h0]
    ring
  · have hs := second_diff p q i j a b hg
    have e1 := eps_sq i a
    have e2 := eps_sq j b
    congr 1
    unfold disc
    rw [flip_cast, flip_cast]
    linear_combination (eps i a * eps j b) * hs
      + (-κ * 2 ^ i * 2 ^ j * eps j b * eps j b) * e1 + (-κ * 2 ^ i * 2 ^ j) * e2

lemma sum_disc_f (κ : ℝ) (i j m : ℕ) (hi : i < m) (hj : j < m) :
    ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * f p q i j a b
      = -(κ * 2 ^ i * 2 ^ j / 4) *
        ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), g p q i j a b := by
  have step1 : ∑ a ∈ range (2 ^ m), ∑ b ∈ range (2 ^ m), disc p q κ a b * f p q i j a b
      = ∑ a ∈ range (2 ^ m), eps i a *
        (∑ b ∈ range (2 ^ m), eps j b * (g p q i j a b * disc p q κ a b)) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    ring
  have step2 : ∀ a, (∑ b ∈ range (2 ^ m), eps j b * (g p q i j a b * disc p q κ a b))
      - (∑ b ∈ range (2 ^ m), eps j b *
          (g p q i j (flip i a) b * disc p q κ (flip i a) b))
      = (1 / 2) * ∑ b ∈ range (2 ^ m), g p q i j a b * (eps j b *
          (disc p q κ a b - disc p q κ (flip i a) b
            - disc p q κ a (flip j b) + disc p q κ (flip i a) (flip j b))) := by
    intro a
    rw [← Finset.sum_sub_distrib]
    have h3 : ∀ b, eps j b * (g p q i j a b * disc p q κ a b)
        - eps j b * (g p q i j (flip i a) b * disc p q κ (flip i a) b)
        = eps j b * (g p q i j a b * (disc p q κ a b - disc p q κ (flip i a) b)) := by
      intro b
      rw [g_flip_left]
      ring
    simp only [h3]
    rw [sym1 j m hj]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [g_flip_right p q i j j a b le_rfl]
    ring
  have step3 : ∀ a, eps i a * ((1 / 2) * ∑ b ∈ range (2 ^ m), g p q i j a b * (eps j b *
          (disc p q κ a b - disc p q κ (flip i a) b
            - disc p q κ a (flip j b) + disc p q κ (flip i a) (flip j b))))
      = (1 / 2) * ∑ b ∈ range (2 ^ m), g p q i j a b * (-(κ * 2 ^ i * 2 ^ j)) := by
    intro a
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [← pointwise p q κ i j a b]
    ring
  rw [step1, sym1 i m hi]
  simp only [step2, step3]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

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

theorem core (n : ℕ) (hN : 2 * N ≤ 2 ^ n) (M : ℝ)
    (hM : ∀ a b : ℕ, a < 2 ^ (n + 1) → b < 2 ^ (n + 1) →
      |cnt p q a b - (N : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ 2 * a * b| ≤ M) :
    ((n : ℝ) + 1) * (N : ℝ) ^ 2 ≤ 1024 * M ^ 2 * 4 ^ n := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ n := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (N : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ 2 := ⟨_, rfl⟩
  have hTpos : 0 < T := by rw [hT]; positivity
  have hL : ((2 : ℝ) ^ (n + 1)) = 2 * T := by rw [hT, pow_succ]; ring
  have hNT : 2 * (N : ℝ) ≤ T := by rw [hT]; exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hκT : κ * T ^ 2 = N / 4 := by
    rw [hκ, hL]
    field_simp
    ring
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have h4n : (4 : ℝ) ^ n = T ^ 2 := by
    rw [hT, ← pow_mul, mul_comm, pow_mul]
    norm_num
  -- the test sum
  have hS1 : ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (∑ j ∈ range (n + 1), f p q (n - j) j a b)
      = ∑ j ∈ range (n + 1), ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * f p q (n - j) j a b := by
    simp only [Finset.mul_sum]
    calc ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)), ∑ j ∈ range (n + 1),
          disc p q κ a b * f p q (n - j) j a b
        = ∑ a ∈ range (2 ^ (n + 1)), ∑ j ∈ range (n + 1), ∑ b ∈ range (2 ^ (n + 1)),
          disc p q κ a b * f p q (n - j) j a b :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hS2 : ∑ j ∈ range (n + 1), ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * f p q (n - j) j a b
      ≤ ∑ _j ∈ range (n + 1), (-((N : ℝ) * T / 8)) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [mem_range] at hj
    rw [sum_disc_f p q κ (n - j) j (n + 1) (by omega) hj]
    have hG := sum_g_ge p q (n - j) j (n + 1)
    have e1 : (2 : ℝ) ^ (n - j) * 2 ^ j = T := by
      rw [hT, ← pow_add, Nat.sub_add_cancel (by omega)]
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
    rw [e4]
    have hc : 0 ≤ κ * T / 4 := by positivity
    have := mul_le_mul_of_nonneg_left hG' hc
    have e5 : κ * T / 4 * (2 * T ^ 2) = N * T / 8 := by
      have : κ * T / 4 * (2 * T ^ 2) = (κ * T ^ 2) * T / 2 := by ring
      rw [this, hκT]
      ring
    linarith
  have hS3 : ∑ _j ∈ range (n + 1), (-((N : ℝ) * T / 8)) = -(((n : ℝ) + 1) * N * T / 8) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  -- Cauchy-Schwarz on the grid
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (range (2 ^ (n + 1)) ×ˢ range (2 ^ (n + 1)))
    (fun x : ℕ × ℕ => disc p q κ x.1 x.2)
    (fun x : ℕ × ℕ => ∑ j ∈ range (n + 1), f p q (n - j) j x.1 x.2)
  simp only [Finset.sum_product] at hCS
  have hD : ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)), (disc p q κ a b) ^ 2
      ≤ ∑ _a ∈ range (2 ^ (n + 1)), ∑ _b ∈ range (2 ^ (n + 1)), M ^ 2 := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    rw [mem_range] at ha hb
    have h := hM a b ha hb
    rw [← hκ] at h
    have h' := abs_le.mp h
    unfold disc
    exact sq_le_sq' h'.1 h'.2
  have hD2 : ∑ _a ∈ range (2 ^ (n + 1)), ∑ _b ∈ range (2 ^ (n + 1)), M ^ 2
      = M ^ 2 * (2 * T) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [hL]
    ring
  have hF : ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        (∑ j ∈ range (n + 1), f p q (n - j) j a b) ^ 2
      ≤ ∑ _a ∈ range (2 ^ (n + 1)), (((n : ℝ) + 1) * 2 ^ (n + 1)) :=
    Finset.sum_le_sum (fun a _ => sumF_sq p q n a)
  have hF2 : ∑ _a ∈ range (2 ^ (n + 1)), (((n : ℝ) + 1) * 2 ^ (n + 1))
      = ((n : ℝ) + 1) * (2 * T) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [hL]
    ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        disc p q κ a b * (∑ j ∈ range (n + 1), f p q (n - j) j a b) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        (disc p q κ a b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ a ∈ range (2 ^ (n + 1)), ∑ b ∈ range (2 ^ (n + 1)),
        (∑ j ∈ range (n + 1), f p q (n - j) j a b) ^ 2 := ⟨_, rfl⟩
  rw [← hS, ← hA, ← hB] at hCS
  rw [← hS] at hS1
  rw [← hA] at hD
  rw [← hB] at hF
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX0 : 0 ≤ ((n : ℝ) + 1) * N * T / 8 := by positivity
  have hSle : S ≤ -(((n : ℝ) + 1) * N * T / 8) := by
    rw [hS1]
    linarith
  have hsq : (((n : ℝ) + 1) * N * T / 8) ^ 2 ≤ S ^ 2 := by nlinarith
  have hAB : A * B ≤ (M ^ 2 * (2 * T) ^ 2) * (((n : ℝ) + 1) * (2 * T) ^ 2) := by
    apply mul_le_mul (by linarith) (by linarith) hB0
    positivity
  have hfin : (((n : ℝ) + 1) * T ^ 2 / 64) * (((n : ℝ) + 1) * (N : ℝ) ^ 2)
      ≤ (((n : ℝ) + 1) * T ^ 2 / 64) * (1024 * M ^ 2 * T ^ 2) := by
    have e1 : (((n : ℝ) + 1) * T ^ 2 / 64) * (((n : ℝ) + 1) * (N : ℝ) ^ 2)
        = (((n : ℝ) + 1) * N * T / 8) ^ 2 := by ring
    have e2 : (((n : ℝ) + 1) * T ^ 2 / 64) * (1024 * M ^ 2 * T ^ 2)
        = (M ^ 2 * (2 * T) ^ 2) * (((n : ℝ) + 1) * (2 * T) ^ 2) := by ring
    rw [e1, e2]
    linarith
  rw [h4n]
  exact le_of_mul_le_mul_left hfin (by positivity)

end pts

end RothDisc

theorem Conjectures.Goldbach.Roth1954IrregularitiesOfDistributionPlane : (
letI := Classical.propDecidable;
∃ c : ℝ, 0 < c ∧
  ∀ (N : ℕ) (P : Fin N → ℝ × ℝ), 2 ≤ N →
    (∀ k : Fin N, 0 ≤ (P k).1 ∧ (P k).1 < 1 ∧ 0 ≤ (P k).2 ∧ (P k).2 < 1) →
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      c * Real.sqrt (Real.log (N : ℝ)) ≤
        |(((Finset.univ.filter (fun k : Fin N => (P k).1 < x ∧ (P k).2 < y)).card : ℝ)) - (N : ℝ) * x * y|
) := by
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro N P hN hP
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.log 2 N + 2 := ⟨_, rfl⟩
  have hNpos : 0 < N := by omega
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hN2 : 2 * N ≤ 2 ^ n := by
    rw [hn, pow_succ]
    omega
  have hN4 : 2 ^ n ≤ 4 * N := by
    rw [hn, pow_succ, pow_succ]
    omega
  have hL : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have key := RothDisc.core (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * (P k).1⌋₊)
    (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * (P k).2⌋₊) n hN2
    (1 / 128 * Real.sqrt (Real.log N)) ?_
  · have hsq : (1 / 128 * Real.sqrt (Real.log N)) ^ 2 = Real.log N / 16384 := by
      rw [mul_pow, Real.sq_sqrt hlog0]
      ring
    rw [hsq] at key
    have hlog : Real.log N ≤ n := by
      have hle : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast (by omega : N ≤ 2 ^ n)
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      calc Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log (by linarith) hle
        _ = n * Real.log 2 := by rw [Real.log_pow]
        _ ≤ n * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n)
        _ = n := mul_one _
    have h4 : (4 : ℝ) ^ n ≤ 16 * (N : ℝ) ^ 2 := by
      have hle : ((2 : ℝ) ^ n) ≤ 4 * N := by exact_mod_cast hN4
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      have e : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e]
      nlinarith
    have hNr : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have m1 := mul_le_mul_of_nonneg_left h4 hlog0
    have m2 := mul_le_mul_of_nonneg_right hlog hNr.le
    nlinarith
  · intro a b ha hb
    have hx0 : 0 ≤ (a : ℝ) / 2 ^ (n + 1) := by positivity
    have hx1 : (a : ℝ) / 2 ^ (n + 1) ≤ 1 := by
      rw [div_le_one hL]
      exact_mod_cast ha.le
    have hy0 : 0 ≤ (b : ℝ) / 2 ^ (n + 1) := by positivity
    have hy1 : (b : ℝ) / 2 ^ (n + 1) ≤ 1 := by
      rw [div_le_one hL]
      exact_mod_cast hb.le
    have h := hcon ((a : ℝ) / 2 ^ (n + 1)) ((b : ℝ) / 2 ^ (n + 1)) hx0 hx1 hy0 hy1
    have hc : ∀ s : Finset (Fin N),
        (∀ k, k ∈ s ↔ ((P k).1 < (a : ℝ) / 2 ^ (n + 1) ∧ (P k).2 < (b : ℝ) / 2 ^ (n + 1))) →
        (s.card : ℝ) = RothDisc.cnt (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * (P k).1⌋₊)
          (fun k : Fin N => ⌊(2 : ℝ) ^ (n + 1) * (P k).2⌋₊) a b := by
      intro s hs
      have e1 : ∀ k, (P k).1 < (a : ℝ) / 2 ^ (n + 1) ↔ ⌊(2 : ℝ) ^ (n + 1) * (P k).1⌋₊ < a := by
        intro k
        have h0 : 0 ≤ (2 : ℝ) ^ (n + 1) * (P k).1 := mul_nonneg hL.le (hP k).1
        rw [Nat.floor_lt h0, lt_div_iff₀ hL, mul_comm]
      have e2 : ∀ k, (P k).2 < (b : ℝ) / 2 ^ (n + 1) ↔ ⌊(2 : ℝ) ^ (n + 1) * (P k).2⌋₊ < b := by
        intro k
        have h0 : 0 ≤ (2 : ℝ) ^ (n + 1) * (P k).2 := mul_nonneg hL.le (hP k).2.2.1
        rw [Nat.floor_lt h0, lt_div_iff₀ hL, mul_comm]
      have hs' : s = Finset.univ.filter (fun k : Fin N =>
          ⌊(2 : ℝ) ^ (n + 1) * (P k).1⌋₊ < a ∧ ⌊(2 : ℝ) ^ (n + 1) * (P k).2⌋₊ < b) := by
        ext k
        rw [hs k, e1 k, e2 k]
        simp
      rw [hs', Finset.card_filter]
      push_cast
      unfold RothDisc.cnt
      apply Finset.sum_congr rfl
      intro k _
      by_cases hp : ⌊(2 : ℝ) ^ (n + 1) * (P k).1⌋₊ < a <;>
        by_cases hq : ⌊(2 : ℝ) ^ (n + 1) * (P k).2⌋₊ < b <;> simp [hp, hq]
    rw [hc _ (fun k => by simp)] at h
    have e : (N : ℝ) * ((a : ℝ) / 2 ^ (n + 1)) * ((b : ℝ) / 2 ^ (n + 1))
        = (N : ℝ) / ((2 : ℝ) ^ (n + 1)) ^ 2 * a * b := by
      field_simp
    rw [e] at h
    exact h.le
