import Conjectures.BenGreen.PyjamaDouble.Part014

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)


















namespace OMA.Port25

open Complex Finset


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (I * ((2 * Real.pi * x : ℝ) : ℂ))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  unfold ex; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_intCast (k : ℤ) : ex k = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_add_intCast (x : ℝ) (k : ℤ) : ex (x + k) = ex x := by
  rw [ex_add, ex_intCast, mul_one]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_zero : ex 0 = 1 := by simpa using ex_intCast 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_nat_mul (a : ℕ) (x : ℝ) : ex (a * x) = ex x ^ a := by
  unfold ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_neg (x : ℝ) : ex (-x) = (starRingEnd ℂ) (ex x) := by
  unfold ex
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_eq_one_iff (x : ℝ) : ex x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (((2 * Real.pi * x : ℝ)) : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by
      have hI : I ≠ 0 := I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hk]; push_cast; ring
    have h3 : 2 * Real.pi * x = 2 * Real.pi * k := by exact_mod_cast h2
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi h3
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_ex_sub_one_ge (x : ℝ) : 4 * |x - round x| ≤ ‖ex x - 1‖ := by
  set y := x - round x with hy
  have hxy : ex x = ex y := by
    rw [hy, sub_eq_add_neg, ← Int.cast_neg, ex_add_intCast]
  rw [hxy]
  have hy1 : |y| ≤ 1 / 2 := by
    rw [hy]; exact abs_sub_round x
  unfold ex
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have hs : 2 * |y| ≤ |Real.sin (2 * Real.pi * y / 2)| := by
    rw [show 2 * Real.pi * y / 2 = Real.pi * y by ring]
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0]
      have h1 : Real.pi * y ≤ Real.pi / 2 := by
        have := abs_of_nonneg h0 ▸ hy1; nlinarith [Real.pi_pos]
      have := Real.mul_le_sin (by positivity) h1
      have hnn : 0 ≤ 2 / Real.pi * (Real.pi * y) := by positivity
      rw [abs_of_nonneg (by linarith)]
      calc 2 * y = 2 / Real.pi * (Real.pi * y) := by field_simp
        _ ≤ Real.sin (Real.pi * y) := this
    · rw [abs_of_neg h0]
      have h1 : Real.pi * (-y) ≤ Real.pi / 2 := by
        have := abs_of_neg h0 ▸ hy1; nlinarith [Real.pi_pos]
      have := Real.mul_le_sin (by nlinarith [Real.pi_pos]) h1
      have hsin : Real.sin (Real.pi * y) = -Real.sin (Real.pi * (-y)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      have hnn : 0 ≤ 2 / Real.pi * (Real.pi * -y) := by
        have : 0 ≤ -y := by linarith
        positivity
      rw [hsin, abs_neg, abs_of_nonneg (by linarith)]
      calc 2 * -y = 2 / Real.pi * (Real.pi * -y) := by field_simp
        _ ≤ Real.sin (Real.pi * -y) := this
  linarith


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_geom_ex_le {x δ : ℝ} (hδ : 0 < δ) (hfar : δ ≤ |x - round x|) (H : ℕ) :
    ‖∑ a ∈ range H, ex (a * x)‖ ≤ 1 / (2 * δ) := by
  have hge := norm_ex_sub_one_ge x
  have hne : ex x ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hge
    linarith
  have hpos : 0 < ‖ex x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  simp_rw [ex_nat_mul]
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖ex x ^ H - 1‖ ≤ 2 := by
    calc ‖ex x ^ H - 1‖ ≤ ‖ex x ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ex, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sum_ex_div (N : ℕ) (hN : 0 < N) (x : ℤ) :
    ∑ u ∈ range N, ex (u * x / N) = if (N : ℤ) ∣ x then (N : ℂ) else 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hterm : ∀ u : ℕ, ex (u * x / N) = ex ((x : ℝ) / N) ^ u := by
    intro u; rw [← ex_nat_mul]; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have : ex ((x : ℝ) / N) = 1 := by
      rw [ex_eq_one_iff]; exact ⟨k, by rw [hk]; push_cast; field_simp⟩
    simp [this]
  · have hne : ex ((x : ℝ) / N) ≠ 1 := by
      rw [Ne, ex_eq_one_iff]
      rintro ⟨k, hk⟩
      apply hdvd
      refine ⟨k, ?_⟩
      have : (x : ℝ) = N * k := by rw [← hk]; field_simp
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have hpow : ex ((x : ℝ) / N) ^ N = 1 := by
      rw [← ex_nat_mul, show (N : ℝ) * ((x : ℝ) / N) = ((x : ℤ) : ℝ) by field_simp, ex_intCast]
    rw [hpow, sub_self, zero_div]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_sum_sq_eq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 = (∑ i ∈ s, ∑ j ∈ s, z i * (starRingEnd ℂ) (z j)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    map_sum, Finset.sum_mul_sum]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ex_mul_conj (a b : ℝ) : ex a * (starRingEnd ℂ) (ex b) = ex (a - b) := by
  rw [← ex_neg, ← ex_add, sub_eq_add_neg]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_filter_dvd_le {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : m ≠ 0) (Y : Finset ℕ)
    (hinj : Set.InjOn (· % N) Y) (y : ℕ) :
    (Y.filter (fun y' : ℕ => (N : ℤ) ∣ m * ((y : ℤ) - (y' : ℤ)))).card ≤ m.natAbs := by
  set S := Y.filter (fun y' : ℕ => (N : ℤ) ∣ m * ((y : ℤ) - (y' : ℤ)))
  set M := m.natAbs with hM
  have hMpos : 0 < M := Int.natAbs_pos.mpr hm
  have hMz : (M : ℤ) = |m| := Int.natCast_natAbs m
  calc S.card ≤ (range M).card := by
        apply Finset.card_le_card_of_injOn (fun y' => (y' % N) * M / N)
        · intro y' _
          simp only [coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hN]
          calc y' % N * M < N * M := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hN) hMpos
            _ = M * N := mul_comm _ _
        · intro y₁ hy₁ y₂ hy₂ hb
          replace hy₁ := Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)
          replace hy₂ := Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)
          by_contra hne
          set r₁ := y₁ % N with hr₁
          set r₂ := y₂ % N with hr₂
          have hr : r₁ ≠ r₂ := fun h => hne (hinj hy₁.1 hy₂.1 h)
          have e1 : (y₁ : ℤ) = (r₁ : ℤ) + (N : ℤ) * ((y₁ / N : ℕ) : ℤ) := by
            have h := Nat.mod_add_div y₁ N
            rw [← hr₁] at h
            exact_mod_cast h.symm
          have e2 : (y₂ : ℤ) = (r₂ : ℤ) + (N : ℤ) * ((y₂ / N : ℕ) : ℤ) := by
            have h := Nat.mod_add_div y₂ N
            rw [← hr₂] at h
            exact_mod_cast h.symm
          
          have hd : (N : ℤ) ∣ m * ((r₁ : ℤ) - (r₂ : ℤ)) := by
            have h1 := dvd_sub hy₂.2 hy₁.2
            have hid : m * ((r₁ : ℤ) - (r₂ : ℤ)) = (m * ((y : ℤ) - y₂) - m * ((y : ℤ) - y₁)) -
                (N : ℤ) * (m * (((y₁ / N : ℕ) : ℤ) - ((y₂ / N : ℕ) : ℤ))) := by
              rw [e1, e2]; ring
            rw [hid]
            exact dvd_sub h1 (dvd_mul_right _ _)
          have hne0 : m * ((r₁ : ℤ) - (r₂ : ℤ)) ≠ 0 := by
            apply mul_ne_zero hm
            intro h0; apply hr; exact_mod_cast sub_eq_zero.mp h0
          have hle := Int.le_of_dvd (abs_pos.mpr hne0) ((dvd_abs _ _).mpr hd)
          
          have hq := Nat.div_add_mod (r₁ * M) N
          have hq2 := Nat.div_add_mod (r₂ * M) N
          simp only at hb
          rw [hb] at hq
          have hm1 := Nat.mod_lt (r₁ * M) hN
          have hm2 := Nat.mod_lt (r₂ * M) hN
          have hq' : (N : ℤ) * ((r₂ * M / N : ℕ) : ℤ) + ((r₁ * M % N : ℕ) : ℤ) = (r₁ : ℤ) * M := by
            exact_mod_cast hq
          have hq2' : (N : ℤ) * ((r₂ * M / N : ℕ) : ℤ) + ((r₂ * M % N : ℕ) : ℤ) = (r₂ : ℤ) * M := by
            exact_mod_cast hq2
          have hm1' : ((r₁ * M % N : ℕ) : ℤ) < N := by exact_mod_cast hm1
          have hm2' : ((r₂ * M % N : ℕ) : ℤ) < N := by exact_mod_cast hm2
          have hm1'' : (0 : ℤ) ≤ ((r₁ * M % N : ℕ) : ℤ) := Int.natCast_nonneg _
          have hm2'' : (0 : ℤ) ≤ ((r₂ * M % N : ℕ) : ℤ) := Int.natCast_nonneg _
          have habs : |(r₁ : ℤ) * M - (r₂ : ℤ) * M| < N := by
            rw [abs_lt]; constructor <;> linarith
          have hEq : |m * ((r₁ : ℤ) - (r₂ : ℤ))| = |(r₁ : ℤ) * M - (r₂ : ℤ) * M| := by
            rw [show (r₁ : ℤ) * M - (r₂ : ℤ) * M = (M : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) by ring,
              abs_mul, abs_mul, hMz, abs_abs]
          linarith
    _ = M := card_range _


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sum_norm_sq_char_le {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : m ≠ 0) (Y : Finset ℕ)
    (hinj : Set.InjOn (· % N) Y) :
    ∑ u ∈ range N, ‖∑ y ∈ Y, ex (m * u * y / N)‖ ^ 2 ≤ N * Y.card * m.natAbs := by
  have hexpand : ∀ u : ℕ, ‖∑ y ∈ Y, ex (m * u * y / N)‖ ^ 2 =
      (∑ y ∈ Y, ∑ y' ∈ Y, ex (u * (m * ((y : ℤ) - (y' : ℤ)) : ℤ) / N)).re := by
    intro u
    rw [norm_sum_sq_eq]
    congr 1
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro y' _
    rw [ex_mul_conj]; congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [← Complex.re_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := range N)]
  simp_rw [sum_ex_div N hN]
  have hcount : ∀ y ∈ Y, (∑ y' ∈ Y, (if (N : ℤ) ∣ m * ((y : ℤ) - (y' : ℤ)) then (N : ℂ) else 0)).re ≤
      N * m.natAbs := by
    intro y _
    rw [← Finset.sum_filter, Complex.re_sum]
    simp only [Complex.natCast_re, Finset.sum_const, nsmul_eq_mul]
    have := card_filter_dvd_le hN hm Y hinj y
    have h2 : ((Y.filter (fun y' : ℕ => (N : ℤ) ∣ m * ((y : ℤ) - (y' : ℤ)))).card : ℝ) ≤ m.natAbs := by
      exact_mod_cast this
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [Complex.re_sum]
  calc ∑ y ∈ Y, (∑ y' ∈ Y, (if (N : ℤ) ∣ m * ((y : ℤ) - (y' : ℤ)) then (N : ℂ) else 0)).re
      ≤ ∑ y ∈ Y, ((N : ℝ) * m.natAbs) := Finset.sum_le_sum hcount
    _ = N * Y.card * m.natAbs := by rw [Finset.sum_const, nsmul_eq_mul]; ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sum_w_norm_sq_le {N S B : ℕ} (hN : 0 < N) {m : ℤ} (hm : m ≠ 0) (Y : Finset ℕ)
    (hinj : Set.InjOn (· % N) Y)
    (hB : Set.InjOn (fun w : ℕ => ((B : ZMod N) ^ w)) (Set.Iio S)) :
    ∑ w ∈ range S, ‖∑ y ∈ Y, ex (m * ((B : ℝ) ^ w) * y / N)‖ ^ 2 ≤ N * Y.card * m.natAbs := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hres : ∀ w : ℕ, ‖∑ y ∈ Y, ex (m * ((B : ℝ) ^ w) * y / N)‖ =
      ‖∑ y ∈ Y, ex (m * ((B ^ w % N : ℕ) : ℝ) * y / N)‖ := by
    intro w
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    have hdiv := Nat.mod_add_div (B ^ w) N
    set q := B ^ w / N with hq
    set r := B ^ w % N with hr
    have h' : ((B : ℝ) ^ w) = (r : ℝ) + N * (q : ℝ) := by
      exact_mod_cast hdiv.symm
    have : (m : ℝ) * ((B : ℝ) ^ w) * y / N = m * (r : ℝ) * y / N + ((m * (q : ℤ) * y : ℤ) : ℝ) := by
      rw [h']; push_cast; field_simp
    rw [this, ex_add_intCast]
  simp_rw [hres]
  set f : ℕ → ℝ := fun u => ‖∑ y ∈ Y, ex (m * (u : ℝ) * y / N)‖ ^ 2 with hf
  have hinjU : Set.InjOn (fun w => B ^ w % N) (range S : Set ℕ) := by
    intro w₁ hw₁ w₂ hw₂ h
    apply hB (by simpa using hw₁) (by simpa using hw₂)
    simp only at h ⊢
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    exact h
  calc ∑ w ∈ range S, f (B ^ w % N)
      = ∑ u ∈ (range S).image (fun w => B ^ w % N), f u := (Finset.sum_image hinjU).symm
    _ ≤ ∑ u ∈ range N, f u := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
        · intro u _ _; positivity
    _ ≤ N * Y.card * m.natAbs := sum_norm_sq_char_le hN hm Y hinj


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_sum_w_le {N S B : ℕ} (hN : 0 < N) (hSN : S ≤ N) {m : ℤ} (hm : m ≠ 0) (Y : Finset ℕ)
    (hinj : Set.InjOn (· % N) Y)
    (hB : Set.InjOn (fun w : ℕ => ((B : ZMod N) ^ w)) (Set.Iio S)) (γ : ℝ) :
    ‖∑ w ∈ range S, ∑ y ∈ Y, ex (m * ((B : ℝ) ^ w * ((y : ℝ) / N + γ)))‖ ≤
      N * Real.sqrt (Y.card * m.natAbs) := by
  have hfac : ∀ w, ‖∑ y ∈ Y, ex (m * ((B : ℝ) ^ w * ((y : ℝ) / N + γ)))‖ =
      ‖∑ y ∈ Y, ex (m * ((B : ℝ) ^ w) * y / N)‖ := by
    intro w
    have : ∑ y ∈ Y, ex (m * ((B : ℝ) ^ w * ((y : ℝ) / N + γ))) =
        ex (m * (B : ℝ) ^ w * γ) * ∑ y ∈ Y, ex (m * ((B : ℝ) ^ w) * y / N) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← ex_add]
      congr 1
      ring
    rw [this, norm_mul, norm_ex, one_mul]
  set a : ℕ → ℝ := fun w => ‖∑ y ∈ Y, ex (m * ((B : ℝ) ^ w) * y / N)‖ with ha
  have hsum : ∑ w ∈ range S, a w ≤ N * Real.sqrt (Y.card * m.natAbs) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := range S) (f := a)
    rw [card_range] at hcs
    have hsq := sum_w_norm_sq_le hN hm Y hinj hB
    have hbound : (∑ w ∈ range S, a w) ^ 2 ≤ ((N : ℝ) * Real.sqrt (Y.card * m.natAbs)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ w ∈ range S, a w) ^ 2 ≤ S * ∑ w ∈ range S, a w ^ 2 := hcs
        _ ≤ N * (N * Y.card * m.natAbs) := by
            apply mul_le_mul (by exact_mod_cast hSN) hsq (by positivity) (by positivity)
        _ = (N : ℝ) ^ 2 * (Y.card * m.natAbs) := by ring
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun w _ => norm_nonneg _) (by positivity)
      two_ne_zero).mp hbound
  calc ‖∑ w ∈ range S, ∑ y ∈ Y, ex (m * ((B : ℝ) ^ w * ((y : ℝ) / N + γ)))‖
      ≤ ∑ w ∈ range S, ‖∑ y ∈ Y, ex (m * ((B : ℝ) ^ w * ((y : ℝ) / N + γ)))‖ := norm_sum_le _ _
    _ = ∑ w ∈ range S, a w := by
        apply Finset.sum_congr rfl; intro w _; rw [hfac]
    _ ≤ N * Real.sqrt (Y.card * m.natAbs) := hsum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sum_comm4 {α β γ δ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → M) :
    ∑ w ∈ A, ∑ y ∈ B, ∑ a ∈ C, ∑ a' ∈ D, f w y a a' =
      ∑ a ∈ C, ∑ a' ∈ D, ∑ w ∈ A, ∑ y ∈ B, f w y a a' := by
  simp_rw [← Finset.sum_product' (s := C) (t := D)]
  rw [Finset.sum_congr rfl (fun w _ => Finset.sum_comm)]
  rw [Finset.sum_comm]



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem discrete_core {p ℓ S H B : ℕ} (hp : 5 ≤ p) (hS : S = (p - 1) * p ^ (ℓ - 1)) (hℓ : 1 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) (hH : 2 ≤ (H : ℝ) * ε ^ 2)
    (hB : Set.InjOn (fun w : ℕ => ((B : ZMod (p ^ ℓ)) ^ w)) (Set.Iio S))
    (γ : ℝ) (Y : Finset ℕ) (hinj : Set.InjOn (· % p ^ ℓ) Y) (hY : 25 * H ^ 3 < 4 * Y.card) :
    ∃ w < S, ∃ y ∈ Y, |(B : ℝ) ^ w * ((y : ℝ) / ((p ^ ℓ : ℕ) : ℝ) + γ) -
      round ((B : ℝ) ^ w * ((y : ℝ) / ((p ^ ℓ : ℕ) : ℝ) + γ))| < ε / 2 := by
  by_contra hcon
  push Not at hcon
  set N := p ^ ℓ with hNdef
  have hN : 0 < N := by positivity
  have hpl : p ^ ℓ = p * p ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
  have hSN : S ≤ N := by
    rw [hS, hNdef, hpl]; exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  have h5S : 4 * N ≤ 5 * S := by
    rw [hS, hNdef, hpl]
    have h4 : 4 * p ≤ 5 * (p - 1) := by omega
    calc 4 * (p * p ^ (ℓ - 1)) = (4 * p) * p ^ (ℓ - 1) := by ring
      _ ≤ (5 * (p - 1)) * p ^ (ℓ - 1) := Nat.mul_le_mul_right _ h4
      _ = 5 * ((p - 1) * p ^ (ℓ - 1)) := by ring
  have hHpos : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0] at hH; simp at hH; linarith
    · exact h0
  have hYpos : 0 < Y.card := by omega
  set t : ℕ → ℕ → ℝ := fun w y => (B : ℝ) ^ w * ((y : ℝ) / N + γ) with ht
  
  have hterm : ∀ w ∈ range S, ∀ y ∈ Y, ‖∑ a ∈ range H, ex (a * t w y)‖ ^ 2 ≤ (1 / ε) ^ 2 := by
    intro w hw y hy
    have hfar := hcon w (Finset.mem_range.mp hw) y hy
    have h := norm_geom_ex_le (x := t w y) (δ := ε / 2) (by positivity) hfar H
    rw [show 1 / (2 * (ε / 2)) = 1 / ε by field_simp] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hup : ∑ w ∈ range S, ∑ y ∈ Y, ‖∑ a ∈ range H, ex (a * t w y)‖ ^ 2 ≤
      S * Y.card * (1 / ε) ^ 2 := by
    calc _ ≤ ∑ w ∈ range S, ∑ y ∈ Y, (1 / ε) ^ 2 :=
          Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun y hy => hterm w hw y hy
      _ = S * Y.card * (1 / ε) ^ 2 := by simp [Finset.sum_const, card_range]; ring
  
  have hexp : ∑ w ∈ range S, ∑ y ∈ Y, ‖∑ a ∈ range H, ex (a * t w y)‖ ^ 2 =
      ∑ a ∈ range H, ∑ a' ∈ range H,
        (∑ w ∈ range S, ∑ y ∈ Y, ex ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * t w y)).re := by
    have h1 : ∀ w y, ‖∑ a ∈ range H, ex (a * t w y)‖ ^ 2 =
        ∑ a ∈ range H, ∑ a' ∈ range H, (ex ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * t w y)).re := by
      intro w y
      rw [norm_sum_sq_eq, Complex.re_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro a' _
      rw [ex_mul_conj]; congr 2; push_cast; ring
    simp_rw [h1]
    rw [sum_comm4]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Complex.re_sum]
  
  set c : ℝ := N * Real.sqrt (Y.card * H) with hc
  have hc0 : 0 ≤ c := by positivity
  have hlow : ∀ a ∈ range H, ∀ a' ∈ range H,
      (if a = a' then (S : ℝ) * Y.card else 0) - c ≤
        (∑ w ∈ range S, ∑ y ∈ Y, ex ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * t w y)).re := by
    intro a ha a' ha'
    by_cases haa : a = a'
    · subst haa
      have hX : (∑ w ∈ range S, ∑ y ∈ Y, ex ((((a : ℤ) - (a : ℤ) : ℤ) : ℝ) * t w y)) =
          (S : ℂ) * Y.card := by
        simp only [sub_self, Int.cast_zero, zero_mul, ex_zero, Finset.sum_const, card_range,
          nsmul_eq_mul, mul_one]
      rw [hX, if_pos rfl]
      have hre : ((S : ℂ) * (Y.card : ℂ)).re = (S : ℝ) * Y.card := by
        rw [← Nat.cast_mul, Complex.natCast_re, Nat.cast_mul]
      rw [hre]; linarith
    · simp only [haa, ite_false, zero_sub]
      set m : ℤ := (a : ℤ) - (a' : ℤ) with hmdef
      have hm : m ≠ 0 := by intro h; apply haa; omega
      have hmH : m.natAbs ≤ H := by
        have h1 := Finset.mem_range.mp ha
        have h2 := Finset.mem_range.mp ha'
        omega
      have hnorm := norm_sum_w_le hN hSN hm Y hinj hB γ
      have h2 : Real.sqrt (Y.card * m.natAbs) ≤ Real.sqrt (Y.card * H) := by
        apply Real.sqrt_le_sqrt
        have : (m.natAbs : ℝ) ≤ H := by exact_mod_cast hmH
        nlinarith [(Nat.cast_nonneg Y.card : (0 : ℝ) ≤ Y.card)]
      have h3 := neg_le_of_abs_le (Complex.abs_re_le_norm
        (∑ w ∈ range S, ∑ y ∈ Y, ex ((m : ℝ) * t w y)))
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      calc -c ≤ -(N * Real.sqrt (Y.card * m.natAbs)) := by
            rw [hc]; nlinarith
        _ ≤ -‖∑ w ∈ range S, ∑ y ∈ Y, ex ((m : ℝ) * t w y)‖ := by
            simp only [ht] at hnorm ⊢; linarith
        _ ≤ _ := h3
  have hinner : ∀ a ∈ range H, ∑ a' ∈ range H, ((if a = a' then (S : ℝ) * Y.card else 0) - c) =
      S * Y.card - H * c := by
    intro a ha
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos ha, Finset.sum_const, card_range,
      nsmul_eq_mul]
  have hsumlow : (H : ℝ) * (S * Y.card) - (H : ℝ) ^ 2 * c ≤
      ∑ a ∈ range H, ∑ a' ∈ range H,
        (∑ w ∈ range S, ∑ y ∈ Y, ex ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * t w y)).re := by
    calc (H : ℝ) * (S * Y.card) - (H : ℝ) ^ 2 * c = ∑ a ∈ range H, ((S : ℝ) * Y.card - H * c) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
      _ = ∑ a ∈ range H, ∑ a' ∈ range H, ((if a = a' then (S : ℝ) * Y.card else 0) - c) := by
          apply Finset.sum_congr rfl; intro a ha; rw [hinner a ha]
      _ ≤ _ := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => hlow a ha a' ha'
  
  have hHε : (1 / ε) ^ 2 ≤ (H : ℝ) / 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hHr : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hYr : (0 : ℝ) < Y.card := by exact_mod_cast hYpos
  have hSr : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmain : (H : ℝ) * (S * Y.card) - (H : ℝ) ^ 2 * c ≤ S * Y.card * ((H : ℝ) / 2) := by
    calc (H : ℝ) * (S * Y.card) - (H : ℝ) ^ 2 * c ≤ S * Y.card * (1 / ε) ^ 2 := by
          rw [← hexp] at hsumlow; linarith
      _ ≤ S * Y.card * ((H : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_left hHε; positivity
  
  have h1 : (S : ℝ) * Y.card ≤ 2 * H * c := by nlinarith
  have hc2 : c ^ 2 = (N : ℝ) ^ 2 * (Y.card * H) := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : ((S : ℝ) * Y.card) ^ 2 ≤ (2 * H * c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  simp only [mul_pow] at h2
  rw [hc2] at h2
  have h3 : (S : ℝ) ^ 2 * Y.card ≤ 4 * (H : ℝ) ^ 3 * N ^ 2 := by
    have : (S : ℝ) ^ 2 * Y.card * Y.card ≤ 4 * (H : ℝ) ^ 3 * N ^ 2 * Y.card := by nlinarith
    exact le_of_mul_le_mul_right this hYr
  have h5 : (4 : ℝ) * N ≤ 5 * S := by exact_mod_cast h5S
  have h5sq : (16 : ℝ) * N ^ 2 ≤ 25 * S ^ 2 := by
    have := mul_le_mul h5 h5 (by positivity) (by positivity)
    nlinarith
  have h6 : (16 : ℝ) * N ^ 2 * Y.card ≤ 25 * S ^ 2 * Y.card :=
    mul_le_mul_of_nonneg_right h5sq hYr.le
  have h7 : (16 : ℝ) * Y.card * N ^ 2 ≤ 100 * (H : ℝ) ^ 3 * N ^ 2 := by nlinarith
  have h8 : (16 : ℝ) * Y.card ≤ 100 * (H : ℝ) ^ 3 :=
    le_of_mul_le_mul_right h7 (by positivity)
  have h9 : (25 : ℝ) * (H : ℝ) ^ 3 < 4 * Y.card := by exact_mod_cast hY
  linarith

end OMA.Port25
