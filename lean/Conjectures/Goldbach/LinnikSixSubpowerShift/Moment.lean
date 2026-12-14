import Mathlib

-- Adapted from ranko-sama, LinnikTripleCenteredEnergy (57de868b0), Apache-2.0.
-- The length L now ranges independently of the target up to the full binary length.
namespace LinnikShort
open Finset Filter

noncomputable def pw (x : ℕ) : ℝ :=
  if Nat.Prime x then Real.log (x : ℝ) else 0

theorem pw_nonneg (x : ℕ) : 0 ≤ pw x := by
  unfold pw
  split_ifs
  · exact Real.log_natCast_nonneg x
  · exact le_refl 0

noncomputable def rr (L m : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
    pw (m - (2 ^ a + 2 ^ b + 2 ^ c))

theorem card_odd_range (n : ℕ) : ((range (2 * n + 1)).filter Odd).card = n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    have h1 : ¬ Odd (2 * k + 1 + 1) := by
      rw [Nat.not_odd_iff_even]
      exact ⟨k + 1, by ring⟩
    have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [e, range_add_one, range_add_one, filter_insert, filter_insert, ite_eq_right h1,
      ite_eq_left h2, card_insert_of_notMem, ih]
    simp

theorem theta_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 - η) * x - C ≤ Chebyshev.theta x := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have hev : ∀ᶠ x in Filter.atTop, 1 - η < Chebyshev.theta x / x :=
    h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max X 1, by positivity, fun x hx => ?_⟩
  have hm1 := le_max_right X 1
  have hmX := le_max_left X 1
  by_cases hxX : max X 1 ≤ x
  · have hx1 : 0 < x := by linarith
    have h1 := hX x (le_trans hmX hxX)
    rw [lt_div_iff₀ hx1] at h1
    linarith
  · rw [not_le] at hxX
    have h0 := Chebyshev.theta_nonneg x
    have h2 : (1 - η) * x ≤ x := by nlinarith
    linarith

theorem theta_sub_le (N s : ℕ) (hs : Even s) :
    Chebyshev.theta ((N - s : ℕ) : ℝ) - Real.log 2 ≤
      ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
  have hθ : Chebyshev.theta ((N - s : ℕ) : ℝ) =
      ∑ p ∈ (Ioc 0 (N - s)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
  rw [hθ, ← sum_filter_add_sum_filter_not ((Ioc 0 (N - s)).filter Nat.Prime) (fun p => p = 2)]
  have hA : ∑ p ∈ ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => p = 2), Real.log (p : ℝ)
      ≤ Real.log 2 := by
    have hsub : ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => p = 2) ⊆ {2} := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_singleton]
      exact hp.2
    have := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
    simpa using this
  have hB : ∑ p ∈ ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => ¬ p = 2), Real.log (p : ℝ)
      ≤ ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
    set T := ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => ¬ p = 2) with hT
    have himg : ∑ p ∈ T, Real.log (p : ℝ) = ∑ m ∈ T.image (fun p => p + s), pw (m - s) := by
      rw [sum_image (fun x _ y _ hxy => by simpa using hxy)]
      refine sum_congr rfl (fun p hp => ?_)
      rw [hT, mem_filter, mem_filter] at hp
      rw [Nat.add_sub_cancel]
      unfold pw
      rw [ite_eq_left hp.1.2]
    rw [himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      rw [hT, mem_filter, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hp0, hpN⟩, hpp⟩, hp2⟩ := hp
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      exact (hpp.eq_two_or_odd'.resolve_left hp2).add_even hs
    · intro m _ _
      exact pw_nonneg _
  linarith

theorem triple_lower (η C : ℝ) (hη1 : η ≤ 1)
    (hC : ∀ x : ℝ, 0 ≤ x → (1 - η) * x - C ≤ Chebyshev.theta x) (N s : ℕ) (hs : Even s) :
    (1 - η) * ((N : ℝ) - s) - C - Real.log 2 ≤
      ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
  have h1 := theta_sub_le N s hs
  have h2 := hC ((N - s : ℕ) : ℝ) (Nat.cast_nonneg _)
  have h3 : ((N : ℝ) - s) ≤ ((N - s : ℕ) : ℝ) := by
    rcases le_total s N with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have : (N : ℝ) ≤ s := by exact_mod_cast h
      linarith
  have h4 : (1 - η) * ((N : ℝ) - s) ≤ (1 - η) * ((N - s : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

theorem triple_sum_eq (I : Finset ℕ) (K B : ℝ) (f : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (K - B * (f a + f b + f c)) =
      (I.card : ℝ) ^ 3 * K - 3 * B * (I.card : ℝ) ^ 2 * ∑ a ∈ I, f a := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  ring

theorem geom_le (L : ℕ) : ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), pow_succ (2 : ℝ) (k + 1)]
    linarith

theorem first_moment_lower (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ N₀ L₀ : ℕ, ∀ N L : ℕ, N₀ ≤ N → L₀ ≤ L → L ≤ Nat.log 2 N →
      (1 - ε₁) * (L : ℝ) ^ 3 * (N : ℝ) ≤
        ∑ m ∈ (range (N + 1)).filter Odd, rr L m := by
  set η : ℝ := min (ε₁ / 3) 1 with hη
  have hη0 : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη3 : η ≤ ε₁ / 3 := min_le_left _ _
  obtain ⟨C, hC0, hC⟩ := theta_lower η hη0
  set C' : ℝ := C + Real.log 2 with hC'
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC'0 : 0 ≤ C' := by linarith
  obtain ⟨K1, hK1⟩ := exists_nat_ge (3 * C' / ε₁)
  obtain ⟨K2, hK2⟩ := exists_nat_ge (18 / ε₁)
  refine ⟨max K1 1,K2,fun N L hN hLK2 hL => ?_⟩
  have hN1 := (le_max_right _ _).trans hN
  have hNK1 := (le_max_left _ _).trans hN
  have h2L : (2 : ℝ)^L ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hL).trans
      (Nat.pow_log_le_self _ (show N ≠ 0 by omega))
  have hswap : ∑ m ∈ (range (N + 1)).filter Odd, rr L m =
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    unfold rr
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    rw [sum_comm]
  have hlow : ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        (((1 - η) * (N : ℝ) - C') - (1 - η) * ((2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c)) ≤
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro c hc
    rw [mem_Icc] at ha hb hc
    have hev : Even (2 ^ a + 2 ^ b + 2 ^ c) :=
      ((Nat.even_pow.mpr ⟨even_two, by omega⟩).add (Nat.even_pow.mpr ⟨even_two, by omega⟩)).add
        (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have := triple_lower η C hη1 hC N (2 ^ a + 2 ^ b + 2 ^ c) hev
    push_cast at this
    linarith
  rw [triple_sum_eq] at hlow
  rw [hswap]
  have hcard : ((Icc 1 L).card : ℝ) = L := by simp
  rw [hcard] at hlow
  have hG := geom_le L
  have hG0 : 0 ≤ ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a := sum_nonneg (fun a _ => by positivity)
  have hG2 : ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ 2 * N := by
    rw [pow_succ] at hG
    linarith
  have hNr : (K1 : ℝ) ≤ N := by exact_mod_cast hNK1
  have hLr : (K2 : ℝ) ≤ L := by exact_mod_cast hLK2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNC : C' ≤ ε₁ / 3 * N := by
    have : 3 * C' / ε₁ ≤ N := le_trans hK1 hNr
    rw [div_le_iff₀ hε₁] at this
    linarith
  have hL18 : 6 ≤ ε₁ / 3 * L := by
    have : 18 / ε₁ ≤ L := le_trans hK2 hLr
    rw [div_le_iff₀ hε₁] at this
    linarith
  have e1 : C' * (L : ℝ) ^ 3 ≤ ε₁ / 3 * N * (L : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hNC (by positivity)
  have e2 : 6 * ((L : ℝ) ^ 2 * N) ≤ ε₁ / 3 * L * ((L : ℝ) ^ 2 * N) :=
    mul_le_mul_of_nonneg_right hL18 (by positivity)
  have e3 : 3 * (1 - η) * (L : ℝ) ^ 2 * ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤
      3 * 1 * (L : ℝ) ^ 2 * (2 * N) := by
    apply mul_le_mul _ hG2 hG0 (by positivity)
    have : (1 - η) ≤ 1 := by linarith
    have : 0 ≤ (L : ℝ) ^ 2 := by positivity
    nlinarith
  have e4 : (1 - ε₁ / 3) * (L : ℝ) ^ 3 * N ≤ (1 - η) * (L : ℝ) ^ 3 * N := by
    apply mul_le_mul_of_nonneg_right _ hN0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  nlinarith

end LinnikShort
