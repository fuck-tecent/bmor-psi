import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part000

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881.Plane

structure RectangleHeights (p : Sextuple) (z T : ℤ) : Prop where
  coordinate_large : ∀ i : Fin 6, 127 < p.coord i
  coordinate_upper : ∀ i : Fin 6, p.coord i ≤ 4000 * z * z * T
  first_order : p.p1 < p.p2
  second_order : p.p3 < p.p4
  third_order : p.p5 < p.p6
  perimeter_le : 508 * p.p5 * p.p6 ≤ 1000000 * z ^ 3 * T ^ 2

private theorem rectangleHeights_of_coordinates
    (p : Sextuple) (α β γ u v t z T : ℤ)
    (hz : 100 ≤ z) (hT : 3 ≤ T)
    (hα : z * z ≤ α) (hα' : α ≤ 2 * (z * z))
    (hβ : z ≤ β) (hβ' : β ≤ 2 * z)
    (hγ : z ≤ γ) (hγ' : γ ≤ 2 * z)
    (hu : T ≤ u) (hu' : u ≤ 2 * T) (hv : 0 ≤ v) (hv' : 100000 * v ≤ T)
    (ht : t = -1 + β * u - γ * v)
    (hp1 : 15 * (p.p1 - t) = -u)
    (hp2 : p.p2 = α * v + 462 * (β * t) + t)
    (hp3 : 31 * (p.p3 - t) = v)
    (hp4 : p.p4 = α * u + 462 * (γ * t) + t)
    (hp5 : p.p5 = t)
    (hp6 : 508 * p.p6 = 15 * (p.p1 + p.p2) + 31 * (p.p3 + p.p4) - 508 * t - 462) :
    RectangleHeights p z T := by
  have hz0 : 0 ≤ z := (by decide : (0 : ℤ) ≤ 100).trans hz
  have hT0 : 0 ≤ T := (by decide : (0 : ℤ) ≤ 3).trans hT
  have hα0 : 0 ≤ α := (mul_nonneg hz0 hz0).trans hα
  have hβ0 : 0 ≤ β := hz0.trans hβ
  have hγ0 : 0 ≤ γ := hz0.trans hγ
  have hu0 : 0 ≤ u := hT0.trans hu
  have hzSq : z ≤ z * z := by
    calc
      z = 1 * z := by ring
      _ ≤ z * z := mul_le_mul_of_nonneg_right (by clear * - hz; omega) hz0
  have hzT_le : z * T ≤ z * z * T := mul_le_mul_of_nonneg_right hzSq hT0
  have hHundredT : 100 * T ≤ z * T := mul_le_mul_of_nonneg_right hz hT0
  have hβu_lo : z * T ≤ β * u := mul_le_mul hβ hu hT0 hβ0
  have hβu_hi : β * u ≤ 4 * (z * T) := by
    calc
      β * u ≤ (2 * z) * (2 * T) := mul_le_mul hβ' hu' hu0 (by clear * - hz0; omega)
      _ = _ := by ring
  have hγv0 : 0 ≤ γ * v := mul_nonneg hγ0 hv
  have hγv_hi : 4 * (γ * v) ≤ z * T := by
    calc
      4 * (γ * v) = γ * (4 * v) := by ring
      _ ≤ (2 * z) * (4 * v) := mul_le_mul_of_nonneg_right hγ' (by clear * - hv; omega)
      _ = z * (8 * v) := by ring
      _ ≤ z * T := mul_le_mul_of_nonneg_left (by clear * - hv hv'; omega) hz0
  have ht_lo : z * T ≤ 2 * t := by
    clear * - ht hβu_lo hγv_hi hHundredT hT
    omega
  have ht_hi : t ≤ 4 * (z * T) := by
    clear * - ht hβu_hi hγv0
    omega
  have hTt : T ≤ t := by
    clear * - ht_lo hHundredT hT
    omega
  have ht0 : 0 ≤ t := hT0.trans hTt
  have ht_hi' : t ≤ 4 * (z * z * T) := by
    clear * - ht_hi hzT_le
    omega
  have hT_hi : T ≤ z * z * T := by
    clear * - hHundredT hzT_le hT0
    omega

  have hp1_lo : t - 2 * T ≤ p.p1 := by
    clear * - hp1 hu' hT0
    omega
  have hp1_hi : p.p1 ≤ t := by
    clear * - hp1 hu hT0
    omega
  have hp3_lo : t ≤ p.p3 := by
    clear * - hp3 hv
    omega
  have hp3_hi : p.p3 ≤ t + T := by
    clear * - hp3 hv' hT0
    omega
  have hp1_large : 127 < p.p1 := by
    clear * - hp1_lo ht_lo hHundredT hT
    omega
  have hp3_large : 127 < p.p3 := by
    clear * - hp3_lo ht_lo hHundredT hT
    omega
  have hp5_large : 127 < p.p5 := by
    clear * - hp5 ht_lo hHundredT hT
    omega

  have hαv0 : 0 ≤ α * v := mul_nonneg hα0 hv
  have hαu0 : 0 ≤ α * u := mul_nonneg hα0 hu0
  have hβt_lo : t ≤ β * t := by
    calc
      t = 1 * t := by ring
      _ ≤ β * t := mul_le_mul_of_nonneg_right (by clear * - hz hβ; omega) ht0
  have hγt_lo : t ≤ γ * t := by
    calc
      t = 1 * t := by ring
      _ ≤ γ * t := mul_le_mul_of_nonneg_right (by clear * - hz hγ; omega) ht0
  have hp2_lo : 463 * t ≤ p.p2 := by
    clear * - hp2 hαv0 hβt_lo
    omega
  have hp4_lo : 463 * t ≤ p.p4 := by
    clear * - hp4 hαu0 hγt_lo
    omega
  have hp12 : p.p1 < p.p2 := by
    clear * - hp2_lo hp1_hi hTt hT
    omega
  have hp34 : p.p3 < p.p4 := by
    clear * - hp4_lo hp3_hi hTt hT
    omega
  have hp2_large : 127 < p.p2 := hp1_large.trans hp12
  have hp4_large : 127 < p.p4 := hp3_large.trans hp34
  have hp56 : p.p5 < p.p6 := by
    clear * - hp5 hp6 hp1_lo hp2_lo hp3_lo hp4_lo hTt hT
    omega
  have hp6_large : 127 < p.p6 := hp5_large.trans hp56

  have hαv_hi : α * v ≤ 2 * (z * z * T) := by
    calc
      α * v ≤ (2 * (z * z)) * T :=
        mul_le_mul hα' (by clear * - hv hv'; omega) hv
          (mul_nonneg (by decide) (mul_self_nonneg z))
      _ = _ := by ring
  have hαu_hi : α * u ≤ 4 * (z * z * T) := by
    calc
      α * u ≤ (2 * (z * z)) * (2 * T) :=
        mul_le_mul hα' hu' hu0 (mul_nonneg (by decide) (mul_self_nonneg z))
      _ = _ := by ring
  have hβt_hi : β * t ≤ 8 * (z * z * T) := by
    calc
      β * t ≤ (2 * z) * (4 * (z * T)) := mul_le_mul hβ' ht_hi ht0 (by clear * - hz0; omega)
      _ = _ := by ring
  have hγt_hi : γ * t ≤ 8 * (z * z * T) := by
    calc
      γ * t ≤ (2 * z) * (4 * (z * T)) := mul_le_mul hγ' ht_hi ht0 (by clear * - hz0; omega)
      _ = _ := by ring
  have hscale_nonneg : 0 ≤ z * z * T := mul_nonneg (mul_nonneg hz0 hz0) hT0
  have hp1_top : p.p1 ≤ 5 * (z * z * T) := by
    clear * - hp1_hi ht_hi' hscale_nonneg
    omega
  have hp2_top : p.p2 ≤ 4000 * (z * z * T) := by
    clear * - hp2 hαv_hi hβt_hi ht_hi' hscale_nonneg
    omega
  have hp3_top : p.p3 ≤ 5 * (z * z * T) := by
    clear * - hp3_hi ht_hi' hT_hi
    omega
  have hp4_top : p.p4 ≤ 4000 * (z * z * T) := by
    clear * - hp4 hαu_hi hγt_hi ht_hi' hscale_nonneg
    omega
  have hp6_top : p.p6 ≤ 400 * (z * z * T) := by
    clear * - hp6 hp1_top hp2_top hp3_top hp4_top ht0 hscale_nonneg
    omega
  have hp5_top : p.p5 ≤ 4 * (z * T) := by
    clear * - hp5 ht_hi
    omega
  refine ⟨?_, ?_, hp12, hp34, hp56, ?_⟩
  · intro i
    fin_cases i
    · simpa [Sextuple.coord] using hp1_large
    · simpa [Sextuple.coord] using hp2_large
    · simpa [Sextuple.coord] using hp3_large
    · simpa [Sextuple.coord] using hp4_large
    · simpa [Sextuple.coord] using hp5_large
    · simpa [Sextuple.coord] using hp6_large
  · intro i
    rw [show (4000 : ℤ) * z * z * T = 4000 * (z * z * T) by ring]
    fin_cases i
    · change p.p1 ≤ 4000 * (z * z * T)
      clear * - hp1_top hscale_nonneg
      omega
    · exact hp2_top
    · change p.p3 ≤ 4000 * (z * z * T)
      clear * - hp3_top hscale_nonneg
      omega
    · exact hp4_top
    · change p.p5 ≤ 4000 * (z * z * T)
      clear * - hp5_top hzT_le hscale_nonneg
      omega
    · change p.p6 ≤ 4000 * (z * z * T)
      clear * - hp6_top hscale_nonneg
      omega
  · calc
      508 * p.p5 * p.p6 ≤ (508 * (4 * (z * T))) * (400 * (z * z * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp5_top (by norm_num))
          hp6_top (by clear * - hp6_large; omega) (by positivity)
      _ = 812800 * (z ^ 3 * T ^ 2) := by ring
      _ ≤ 1000000 * (z ^ 3 * T ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

theorem point_rectangle_heights (a b c n m z T : ℤ)
    (hz : 100 ≤ z) (hT : 3 ≤ T)
    (ha : z * z ≤ W * a) (ha' : W * a ≤ 2 * (z * z))
    (hb : z ≤ W * b) (hb' : W * b ≤ 2 * z)
    (hc : z ≤ W * c) (hc' : W * c ≤ 2 * z)
    (hr : T ≤ -(15 * (508 * n))) (hr' : -(15 * (508 * n)) ≤ 2 * T)
    (hs : 0 ≤ 31 * (3918 + 508 * m)) (hs' : 100000 * (31 * (3918 + 508 * m)) ≤ T) :
    RectangleHeights (point a b c n m) z T := by
  let p := point a b c n m
  let u : ℤ := -(15 * (508 * n))
  let v : ℤ := 31 * (3918 + 508 * m)
  let t := p.p5
  refine rectangleHeights_of_coordinates p (W * a) (W * b) (W * c) u v t z T
    hz hT ha ha' hb hb' hc hc' hr hr' hs hs' ?_ ?_ ?_ ?_ ?_ rfl ?_
  · change -1 - W * b * (15 * (508 * n)) - W * c * v = -1 + W * b * u - W * c * v
    dsimp only [u]
    ring
  · simpa only [p, t, u, neg_neg] using
      congrArg (fun coordinate : ℤ => 15 * coordinate) (point_first_coordinate a b c n m)
  · change W * a * v + 462 * W * b * t + t = W * a * v + 462 * (W * b * t) + t
    ring
  · change 31 * ((point a b c n m).p3 - (point a b c n m).p5) = 31 * (3918 + 508 * m)
    rw [point_second_coordinate]
  · change -(W * a * (15 * (508 * n))) + 462 * W * c * t + t =
      W * a * u + 462 * (W * c * t) + t
    dsimp only [u]
    ring
  · exact point_sixth a b c n m

end Jsp000881.Plane

end

section
namespace Jsp000881

theorem exists_unit_additive_character (p : ℕ) [Fact p.Prime] :
    ∃ χ : ZMod p → ℂ, χ 0 = 1 ∧ (∀ t, ‖χ t‖ = 1) ∧
      (∀ u v, χ (u + v) = χ u * χ v) ∧ (∃ t, χ t ≠ 1) := by
  have hp : p.Prime := Fact.out
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let r : ℝ := 2 * Real.pi / p
  let ζ := Complex.exp ((r : ℂ) * Complex.I)
  have hζp : ζ ^ p = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have he : (p : ℂ) * ((r : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      dsimp [r]
      push_cast
      field_simp [hpC] <;> ring
    rw [he, Complex.exp_two_pi_mul_I]
  have hζ : ζ ≠ 1 := by
    intro h
    have he : ζ = Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (p : ℂ)) := by
      dsimp [ζ, r]
      push_cast
      congr 1
      ring
    exact hp.ne_one (Nat.dvd_one.mp
      ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp.ne_zero).mp (he.symm.trans h)))
  have hnorm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  refine ⟨fun t => ζ ^ t.val, by simp, ?_, ?_, ?_⟩
  · intro t
    simp [norm_pow, hnorm]
  · intro u v
    change ζ ^ (u + v).val = ζ ^ u.val * ζ ^ v.val
    rw [ZMod.val_add, ← pow_eq_pow_mod (u.val + v.val) hζp, pow_add]
  · refine ⟨1, ?_⟩
    change ζ ^ (1 : ZMod p).val ≠ 1
    rwa [ZMod.val_one'' hp.ne_one, pow_one]

end Jsp000881

end

section
namespace Jsp000881

open scoped ArithmeticFunction.sigma

structure PrimeTuple where
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  deriving DecidableEq

def PrimeTuple.solution (s : PrimeTuple) : ℕ × ℕ :=
  (54000 * s.p1 * s.p2, 111600 * s.p3 * s.p4)

def PrimeTuple.LiEquations (s : PrimeTuple) : Prop :=
  (15 * s.p1 * s.p2 + 31 * s.p3 * s.p4 = 508 * s.p5 * s.p6) ∧
  (15 * (s.p1 + s.p2) + 31 * (s.p3 + s.p4) = 508 * (s.p5 + s.p6) + 462)

def PrimeTuple.IsOrderedFresh (s : PrimeTuple) : Prop :=
  s.p1.Prime ∧ s.p2.Prime ∧ s.p3.Prime ∧ s.p4.Prime ∧ s.p5.Prime ∧ s.p6.Prime ∧
  127 < s.p1 ∧ 127 < s.p3 ∧ 127 < s.p5 ∧
  s.p1 < s.p2 ∧ s.p3 < s.p4 ∧ s.p5 < s.p6

private theorem sigma_mul {a b : ℕ} (h : a.Coprime b) : σ 1 (a * b) = σ 1 a * σ 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)

private theorem sigma_left : σ 1 54000 = 193440 := by
  have h2 : σ 1 16 = 31 := by
    rw [show 16 = 2 ^ 4 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 2)] <;> decide
  have h3 : σ 1 27 = 40 := by
    rw [show 27 = 3 ^ 3 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] <;> decide
  have h5 : σ 1 125 = 156 := by
    rw [show 125 = 5 ^ 3 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] <;> decide
  rw [show 54000 = (16 * 27) * 125 by decide,
    sigma_mul (by decide : Nat.Coprime (16 * 27) 125),
    sigma_mul (by decide : Nat.Coprime 16 27), h2, h3, h5]

private theorem sigma_right : σ 1 111600 = 399776 := by
  have h2 : σ 1 16 = 31 := by
    rw [show 16 = 2 ^ 4 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 2)] <;> decide
  have h3 : σ 1 9 = 13 := by
    rw [show 9 = 3 ^ 2 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] <;> decide
  have h5 : σ 1 25 = 31 := by
    rw [show 25 = 5 ^ 2 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] <;> decide
  rw [show 111600 = ((16 * 9) * 25) * 31 by decide,
    sigma_mul (by decide : Nat.Coprime ((16 * 9) * 25) 31),
    sigma_mul (by decide : Nat.Coprime (16 * 9) 25),
    sigma_mul (by decide : Nat.Coprime 16 9), h2, h3, h5, sigma_prime (by decide : Nat.Prime 31)]

private theorem sigma_perimeter : σ 1 1828800 = 6551168 := by
  have h2 : σ 1 64 = 127 := by
    rw [show 64 = 2 ^ 6 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 2)] <;> decide
  have h3 : σ 1 9 = 13 := by
    rw [show 9 = 3 ^ 2 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] <;> decide
  have h5 : σ 1 25 = 31 := by
    rw [show 25 = 5 ^ 2 by decide, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] <;> decide
  rw [show 1828800 = ((64 * 9) * 25) * 127 by decide,
    sigma_mul (by decide : Nat.Coprime ((64 * 9) * 25) 127),
    sigma_mul (by decide : Nat.Coprime (64 * 9) 25),
    sigma_mul (by decide : Nat.Coprime 64 9), h2, h3, h5, sigma_prime (by decide : Nat.Prime 127)]

private theorem prime_not_dvd_small {p m : ℕ} (hm : 0 < m) (h : m < p) : ¬ p ∣ m :=
  fun hd => (not_le_of_gt h) (Nat.le_of_dvd hm hd)

private theorem coprime_left {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime 54000 p := by
  rw [show 54000 = (16 * 27) * 125 by decide]
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact hp.not_dvd_mul (hp.not_dvd_mul
    (prime_not_dvd_small (by decide) (by omega)) (prime_not_dvd_small (by decide) (by omega)))
    (prime_not_dvd_small (by decide) (by omega))

private theorem coprime_right {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime 111600 p := by
  rw [show 111600 = ((16 * 9) * 25) * 31 by decide]
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul
    (prime_not_dvd_small (by decide) (by omega)) (prime_not_dvd_small (by decide) (by omega)))
    (prime_not_dvd_small (by decide) (by omega))) (prime_not_dvd_small (by decide) (by omega))

private theorem coprime_perimeter {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime 1828800 p := by
  rw [show 1828800 = ((64 * 9) * 25) * 127 by decide]
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  exact hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul
    (prime_not_dvd_small (by decide) (by omega)) (prime_not_dvd_small (by decide) (by omega)))
    (prime_not_dvd_small (by decide) (by omega))) (prime_not_dvd_small (by decide) h)

private theorem sigma_times_primes {a p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hap : a.Coprime p) (haq : a.Coprime q) :
    σ 1 (a * p * q) = σ 1 a * (p + 1) * (q + 1) := by
  have hqp : ¬ q ∣ p := prime_not_dvd_small hp.pos hpq
  have hqa : ¬ q ∣ a := hq.coprime_iff_not_dvd.mp haq.symm
  have h : (a * p).Coprime q := (hq.coprime_iff_not_dvd.mpr (hq.not_dvd_mul hqa hqp)).symm
  rw [sigma_mul h, sigma_mul hap, sigma_prime hp, sigma_prime hq]

theorem PrimeTuple.solution_perimeter {s : PrimeTuple} (h : s.LiEquations) :
    s.solution.1 + s.solution.2 = 1828800 * s.p5 * s.p6 := by
  obtain ⟨hp, _⟩ := h
  dsimp [solution]
  nlinarith only [hp]

theorem PrimeTuple.solution_positive {s : PrimeTuple} (hs : s.IsOrderedFresh) :
    0 < s.solution.1 ∧ 0 < s.solution.2 := by
  rcases hs with ⟨hp1, hp2, hp3, hp4, _, _, _, _, _, _, _, _⟩
  exact ⟨Nat.mul_pos (Nat.mul_pos (by decide) hp1.pos) hp2.pos,
    Nat.mul_pos (Nat.mul_pos (by decide) hp3.pos) hp4.pos⟩

theorem PrimeTuple.solution_sigma {s : PrimeTuple} (hs : s.IsOrderedFresh) (he : s.LiEquations) :
    σ 1 s.solution.1 + σ 1 s.solution.2 = σ 1 (s.solution.1 + s.solution.2) := by
  rcases hs with ⟨hp1, hp2, hp3, hp4, hp5, hp6, h1, h3, h5, h12, h34, h56⟩
  have hper := solution_perimeter he
  obtain ⟨hprod, hlin⟩ := he
  have hsft : 15 * (s.p1 + 1) * (s.p2 + 1) + 31 * (s.p3 + 1) * (s.p4 + 1) =
      508 * (s.p5 + 1) * (s.p6 + 1) := by
    nlinarith only [hprod, hlin]
  rw [hper]
  dsimp [solution]
  rw [sigma_times_primes hp1 hp2 h12 (coprime_left hp1 h1) (coprime_left hp2 (h1.trans h12)),
    sigma_times_primes hp3 hp4 h34 (coprime_right hp3 h3) (coprime_right hp4 (h3.trans h34)),
    sigma_times_primes hp5 hp6 h56 (coprime_perimeter hp5 h5) (coprime_perimeter hp6 (h5.trans h56)),
    sigma_left, sigma_right, sigma_perimeter]
  nlinarith only [hsft]

private theorem ordered_prime_factors_unique {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hrs : r < s) (he : p * q = r * s) :
    p = r ∧ q = s := by
  have hpr : p ∣ r * s := he ▸ (dvd_mul_right p q)
  have hrp : r ∣ p * q := he.symm ▸ (dvd_mul_right r s)
  have hcases := (hp.dvd_mul.mp hpr).imp (Nat.prime_dvd_prime_iff_eq hp hr).mp
    (Nat.prime_dvd_prime_iff_eq hp hs).mp
  have hcases' := (hr.dvd_mul.mp hrp).imp (Nat.prime_dvd_prime_iff_eq hr hp).mp
    (Nat.prime_dvd_prime_iff_eq hr hq).mp
  have hfirst : p = r := by omega
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos he⟩

theorem PrimeTuple.solution_injOn :
    Set.InjOn PrimeTuple.solution {s | s.IsOrderedFresh ∧ s.LiEquations} := by
  intro u hu v hv h
  have he1 : u.p1 * u.p2 = v.p1 * v.p2 := by
    have h1 := congrArg Prod.fst h
    simp only [solution] at h1
    nlinarith only [h1]
  have he2 : u.p3 * u.p4 = v.p3 * v.p4 := by
    have h2 := congrArg Prod.snd h
    simp only [solution] at h2
    nlinarith only [h2]
  have he3 : u.p5 * u.p6 = v.p5 * v.p6 := by
    have h3 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) h
    change u.solution.1 + u.solution.2 = v.solution.1 + v.solution.2 at h3
    rw [solution_perimeter hu.2, solution_perimeter hv.2] at h3
    nlinarith only [h3]
  rcases hu.1 with ⟨hu1, hu2, hu3, hu4, hu5, hu6, _, _, _, hu12, hu34, hu56⟩
  rcases hv.1 with ⟨hv1, hv2, hv3, hv4, hv5, hv6, _, _, _, hv12, hv34, hv56⟩
  obtain ⟨h1, h2⟩ := ordered_prime_factors_unique hu1 hu2 hv1 hv2 hu12 hv12 he1
  obtain ⟨h3, h4⟩ := ordered_prime_factors_unique hu3 hu4 hv3 hv4 hu34 hv34 he2
  obtain ⟨h5, h6⟩ := ordered_prime_factors_unique hu5 hu6 hv5 hv6 hu56 hv56 he3
  cases u
  cases v
  congr <;> assumption

end Jsp000881

end
