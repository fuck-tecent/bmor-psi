import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.QuarticSquareSlice

/- From KcDeviationWindowPowerManyPairs.SqCount by caciniep, revision 9b400f1bb. -/

namespace KcSq

/-- Prime weight: log p on primes, zero elsewhere. -/
noncomputable def kW (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Trigonometric polynomial with negative frequencies in T and coefficients u. -/
noncomputable def kPoly (T : Finset ℕ) (u : ℕ → ℂ) (t : AddCircle (1:ℝ)) : ℂ :=
  ∑ n ∈ T, u n * fourier (-(n:ℤ)) t

/-- Additive energy: the number of quadruples in T with a + b = c + d. -/
def addEnergy (T : Finset ℕ) : ℕ :=
  (((T ×ˢ T) ×ˢ (T ×ˢ T)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

theorem integral_fourier_eq (k : ℤ) :
    ∫ t : AddCircle (1:ℝ), fourier k t ∂AddCircle.haarAddCircle = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) k) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, eq_comm]

theorem primepower_kW_le (k : ℕ) : kW k ≤ ArithmeticFunction.vonMangoldt k := by
  unfold kW
  split_ifs with h
  · exact (ArithmeticFunction.vonMangoldt_apply_prime h).ge
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem primepower_np_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - kW k) =
      Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  have hset : Finset.range (n+1) = insert 0 (Finset.Ioc 0 n) := by
    ext k; simp
  rw [hset, Finset.sum_insert (by simp)]
  have h0 : ArithmeticFunction.vonMangoldt 0 - kW 0 = 0 := by
    simp [kW, Nat.not_prime_zero]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k.Prime
  · simp [kW, h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [kW, h]

/-- Two solutions of a^2 - b^2 = h (h nonzero) with the same natAbs (a - b) coincide. -/
theorem sidon_pair_eq (a b c d : ℕ) (h : ℤ) (hh : h ≠ 0)
    (h1 : (a:ℤ) ^ 2 - (b:ℤ) ^ 2 = h) (h2 : (c:ℤ) ^ 2 - (d:ℤ) ^ 2 = h)
    (hn : ((a:ℤ) - (b:ℤ)).natAbs = ((c:ℤ) - (d:ℤ)).natAbs) : a = c ∧ b = d := by
  have e1 : ((a:ℤ) - b) * ((a:ℤ) + b) = h := by rw [← h1]; ring
  have e2 : ((c:ℤ) - d) * ((c:ℤ) + d) = h := by rw [← h2]; ring
  have hs : (a:ℤ) - b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact hh e1.symm
  rcases Int.natAbs_eq_natAbs_iff.mp hn with h3 | h3
  · have e3 : ((a:ℤ) - b) * ((a:ℤ) + b) = ((a:ℤ) - b) * ((c:ℤ) + d) := by
      rw [e1, h3, e2]
    have e4 := mul_left_cancel₀ hs e3
    constructor <;> omega
  · exfalso
    have e3 : ((a:ℤ) - b) * ((a:ℤ) + b + c + d) = 0 := by
      linear_combination e1 - e2 + ((c:ℤ) + d) * h3
    rcases mul_eq_zero.mp e3 with h4 | h4
    · exact hs h4
    · apply hs
      omega

/-- The energy of the image of B under x to 2 x^2 is at most the number of quadruples in B
with equal sums of two squares. -/
theorem sidon_energy_le (B : Finset ℕ) :
    addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) ≤
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card := by
  unfold addEnergy
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((2 * q.1.1 ^ 2, 2 * q.1.2 ^ 2), (2 * q.2.1 ^ 2, 2 * q.2.2 ^ 2))))
  intro q hq
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
  obtain ⟨h11, h12⟩ := Finset.mem_product.mp h1
  obtain ⟨h21, h22⟩ := Finset.mem_product.mp h2
  obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.mp h11
  obtain ⟨x2, hx2, e2⟩ := Finset.mem_image.mp h12
  obtain ⟨x3, hx3, e3⟩ := Finset.mem_image.mp h21
  obtain ⟨x4, hx4, e4⟩ := Finset.mem_image.mp h22
  refine Finset.mem_image.mpr ⟨((x1, x2), (x3, x4)), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, Finset.mem_product.mpr ⟨hx3, hx4⟩⟩
  · show x1 ^ 2 + x2 ^ 2 = x3 ^ 2 + x4 ^ 2
    have e1' : 2 * x1 ^ 2 = q.1.1 := e1
    have e2' : 2 * x2 ^ 2 = q.1.2 := e2
    have e3' : 2 * x3 ^ 2 = q.2.1 := e3
    have e4' : 2 * x4 ^ 2 = q.2.2 := e4
    omega
  · show ((2 * x1 ^ 2, 2 * x2 ^ 2), (2 * x3 ^ 2, 2 * x4 ^ 2)) = q
    have e1' : 2 * x1 ^ 2 = q.1.1 := e1
    have e2' : 2 * x2 ^ 2 = q.1.2 := e2
    have e3' : 2 * x3 ^ 2 = q.2.1 := e3
    have e4' : 2 * x4 ^ 2 = q.2.2 := e4
    rw [e1', e2', e3', e4']

/-- Diagonal quadruples (x1 = x3) are determined by their first pair. -/
theorem sidon_diag_card (B : Finset ℕ) :
    ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)).card ≤ B.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1)
  · intro q hq
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).1
    exact Finset.mem_coe.mpr (Finset.mem_product.mp h1).1
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hr hqr
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    have hq3 := (Finset.mem_filter.mp hq1).2
    have hr3 := (Finset.mem_filter.mp hr1).2
    simp only at hqr hq2 hr2 hq3 hr3
    obtain ⟨ha, hb⟩ := Prod.mk.inj hqr
    subst ha hb hq2 hr2
    have hd : d ^ 2 = b ^ 2 := by omega
    have hd' : d' ^ 2 = b ^ 2 := by omega
    have e1 : d = b := Nat.pow_left_injective (by norm_num) hd
    have e2 : d' = b := Nat.pow_left_injective (by norm_num) hd'
    rw [e1, e2]

/-- Helper form of diff_squares_card, placed before its use in the fibre count. -/
theorem sidon_diff_squares_card (Y : ℕ) (h : ℤ) (hh : h ≠ 0) :
    (((Finset.range (Y+1)) ×ˢ (Finset.range (Y+1))).filter
      (fun p : ℕ × ℕ => (p.1:ℤ)^2 - (p.2:ℤ)^2 = h)).card ≤ h.natAbs.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1:ℤ) - (p.2:ℤ)).natAbs)
  · intro p hp
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hh⟩
    apply Int.natAbs_dvd_natAbs.mpr
    exact ⟨(p.1:ℤ) + (p.2:ℤ), by rw [← hp']; ring⟩
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    obtain ⟨e1, e2⟩ := sidon_pair_eq p.1 p.2 q.1 q.2 h hh hp' hq' hpq
    exact Prod.ext e1 e2

/-- Off-diagonal fibre over (x1, x3): the quadruples inject into the solutions of
p.1^2 - p.2^2 = x1^2 - x3^2 by sending q to (q.2.2, q.1.2). -/
theorem sidon_fibre_card (Y : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 Y) (x1 x3 : ℕ)
    (hne : x1 ≠ x3) :
    ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3))).card ≤
      ((x1:ℤ) ^ 2 - (x3:ℤ) ^ 2).natAbs.divisors.card := by
  have hh : (x1:ℤ) ^ 2 - (x3:ℤ) ^ 2 ≠ 0 := by
    intro h0
    apply hne
    have h1 : (x1:ℤ) ^ 2 = (x3:ℤ) ^ 2 := by linarith
    have h2 : x1 ^ 2 = x3 ^ 2 := by exact_mod_cast h1
    exact Nat.pow_left_injective (by norm_num) h2
  refine le_trans ?_ (sidon_diff_squares_card Y _ hh)
  apply Finset.card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.2.2, q.1.2))
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hq3, hq4⟩ := Finset.mem_filter.mp hq1
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq3
    have h12 := (Finset.mem_product.mp h1).2
    have h22 := (Finset.mem_product.mp h2).2
    have b12 := (Finset.mem_Icc.mp (hB h12)).2
    have b22 := (Finset.mem_Icc.mp (hB h22)).2
    simp only at hq2 hq4 b12 b22
    obtain ⟨e1, e3⟩ := Prod.mk.inj hq2
    subst e1 e3
    have r1 : d < Y + 1 := by omega
    have r2 : b < Y + 1 := by omega
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr r1, Finset.mem_range.mpr r2⟩, ?_⟩)
    show (d:ℤ) ^ 2 - (b:ℤ) ^ 2 = (a:ℤ) ^ 2 - (c:ℤ) ^ 2
    have h5 : (a:ℤ) ^ 2 + (b:ℤ) ^ 2 = (c:ℤ) ^ 2 + (d:ℤ) ^ 2 := by exact_mod_cast hq4
    linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hr hqr
    have hq2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hr2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
    simp only at hqr hq2 hr2
    obtain ⟨e1, e3⟩ := Prod.mk.inj hq2
    obtain ⟨e1', e3'⟩ := Prod.mk.inj hr2
    obtain ⟨e4, e2⟩ := Prod.mk.inj hqr
    subst e1 e3 e1' e3' e4 e2
    rfl

/-- The map (a, b) to natAbs (a - b) is injective on the solutions and lands in the divisors
of natAbs h: (a - b)(a + b) = h, a + b > 0, and the sign of a - b is the sign of h. -/
theorem diff_squares_card (Y : ℕ) (h : ℤ) (hh : h ≠ 0) :
    (((Finset.range (Y+1)) ×ˢ (Finset.range (Y+1))).filter
      (fun p : ℕ × ℕ => (p.1:ℤ)^2 - (p.2:ℤ)^2 = h)).card ≤ h.natAbs.divisors.card := by
  exact sidon_diff_squares_card Y h hh

/-- x to 2 x^2 is injective, so the energy counts (x1, x2, x3, x4) in B^4 with
x1^2 + x2^2 = x3^2 + x4^2.  Fix (x1, x3): if x1 = x3 then x4 = x2; otherwise
h = x1^2 - x3^2 is nonzero with |h| <= Y^2 and diff_squares_card with the divisor bound
QuarticSquareSlice_aux.divisor_bound (at delta / 2) bounds the number of (x4, x2). -/
theorem square_energy_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (Y : ℕ) (B : Finset ℕ), 1 ≤ Y → B ⊆ Finset.Icc 1 Y →
      (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) ≤ C * (Y:ℝ) ^ δ * (B.card:ℝ) ^ 2 := by
  obtain ⟨C0, hC0, hdiv⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (δ / 2) (by positivity)
  refine ⟨1 + C0, by positivity, ?_⟩
  intro Y B hY hB
  have hY1 : (1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
  have hY0 : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
  have hYδ : (1:ℝ) ≤ (Y:ℝ) ^ δ := Real.one_le_rpow hY1 hδ.le
  have hpw : ((Y:ℝ) ^ 2) ^ (δ / 2) = (Y:ℝ) ^ δ := by
    rw [← Real.rpow_natCast (Y:ℝ) 2, ← Real.rpow_mul hY0]
    congr 1
    push_cast
    ring
  have h1 := sidon_energy_le B
  have h3 := sidon_diag_card B
  have h2 := Finset.card_filter_add_card_filter_not
    (s := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2))
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)
  have hfib : ∀ b ∈ B ×ˢ B,
      ((((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = b)).card : ℝ) ≤ C0 * (Y:ℝ) ^ δ := by
    rintro ⟨x1, x3⟩ hb
    obtain ⟨hb1, hb3⟩ := Finset.mem_product.mp hb
    simp only at hb1 hb3
    have hx1 := (Finset.mem_Icc.mp (hB hb1)).2
    have hx3 := (Finset.mem_Icc.mp (hB hb3)).2
    by_cases hne : x1 = x3
    · have hemp : ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        have hq3 := (Finset.mem_filter.mp hq1).2
        obtain ⟨e1, e3⟩ := Prod.mk.inj hq2
        apply hq3
        rw [e1, e3, hne]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hsub : ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3)) ⊆
          (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3)) := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1).1, hq2⟩
      have hc := (Finset.card_le_card hsub).trans (sidon_fibre_card Y B hB x1 x3 hne)
      have hc' : ((((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3))).card : ℝ) ≤
          ((((x1:ℤ) ^ 2 - (x3:ℤ) ^ 2).natAbs.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast hc
      refine hc'.trans ((hdiv _).trans ?_)
      rw [← hpw]
      apply mul_le_mul_of_nonneg_left _ hC0.le
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      have a1 : (x1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hx1
      have a3 : (x3:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hx3
      have n1 : (0:ℝ) ≤ (x1:ℝ) := Nat.cast_nonneg x1
      have n3 : (0:ℝ) ≤ (x3:ℝ) := Nat.cast_nonneg x3
      rw [abs_le]
      constructor <;> nlinarith
  have hmaps : Set.MapsTo (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1))
      ↑((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)) ↑(B ×ˢ B) := by
    intro q hq
    have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).1
    obtain ⟨m1, m2⟩ := Finset.mem_product.mp hq1
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp m1).1, (Finset.mem_product.mp m2).1⟩)
  have h4 : (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).card : ℝ) ≤
      (B.card:ℝ) * (B.card:ℝ) * (C0 * (Y:ℝ) ^ δ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have h1' : (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) ≤
      ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) := by
    exact_mod_cast h1
  have h2' : ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) =
      (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)).card : ℝ) +
      (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).card : ℝ) := by
    exact_mod_cast h2.symm
  have h3' : (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)).card : ℝ) ≤ (B.card:ℝ) * (B.card:ℝ) := by
    exact_mod_cast h3
  have hbb : (0:ℝ) ≤ (B.card:ℝ) * (B.card:ℝ) := by positivity
  have hfin : (B.card:ℝ) * (B.card:ℝ) + (B.card:ℝ) * (B.card:ℝ) * (C0 * (Y:ℝ) ^ δ) ≤
      (1 + C0) * (Y:ℝ) ^ δ * (B.card:ℝ) ^ 2 := by
    nlinarith [mul_nonneg hbb (sub_nonneg.mpr hYδ)]
  linarith

/-- Pointwise expansion of the fourth power of the norm as a trigonometric polynomial
indexed by quadruples. -/
theorem energy_pointwise (T : Finset ℕ) (u : ℕ → ℂ) (t : AddCircle (1:ℝ)) :
    ((‖kPoly T u t‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ (T ×ˢ T) ×ˢ (T ×ˢ T),
        (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) *
          fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t := by
  have hz : ((‖kPoly T u t‖ ^ 4 : ℝ) : ℂ) =
      (kPoly T u t * kPoly T u t) *
        ((starRingEnd ℂ) (kPoly T u t) * (starRingEnd ℂ) (kPoly T u t)) := by
    have h1 : kPoly T u t * (starRingEnd ℂ) (kPoly T u t) = ((‖kPoly T u t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (kPoly T u t * kPoly T u t) *
        ((starRingEnd ℂ) (kPoly T u t) * (starRingEnd ℂ) (kPoly T u t)) =
        (kPoly T u t * (starRingEnd ℂ) (kPoly T u t)) ^ 2 := by ring
    rw [h2, h1]
    push_cast
    ring
  have hc : (starRingEnd ℂ) (kPoly T u t) =
      ∑ n ∈ T, (starRingEnd ℂ) (u n) * fourier (n:ℤ) t := by
    unfold kPoly
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, fourier_neg, Complex.conj_conj]
  rw [hz, hc]
  unfold kPoly
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hf : fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t =
      fourier (-(q.1.1:ℤ)) t * fourier (-(q.1.2:ℤ)) t *
        (fourier (q.2.1:ℤ) t * fourier (q.2.2:ℤ) t) := by
    rw [← fourier_add, ← fourier_add, ← fourier_add]
    congr 2
    ring
  rw [hf]
  ring

/-- The fourth power of the norm is the squared norm of the square.  Expand the square over
T x T, multiply by its conjugate, integrate termwise: the integral of fourier k is 1 for
k = 0 and 0 otherwise.  The surviving terms are the quadruples counted by addEnergy, each of
norm at most 1. -/
theorem kPoly_fourth_moment (T : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ n ∈ T, ‖u n‖ ≤ 1) :
    (∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle) ≤ (addEnergy T : ℝ) := by
  classical
  have hint : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), MeasureTheory.Integrable
      (fun t : AddCircle (1:ℝ) =>
        (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) *
          fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t)
      AddCircle.haarAddCircle := fun q =>
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI : ((∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∑ q ∈ ((T ×ˢ T) ×ˢ (T ×ˢ T)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2),
        (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) := by
    rw [← integral_complex_ofReal]
    have hfun : (fun t : AddCircle (1:ℝ) => ((‖kPoly T u t‖ ^ 4 : ℝ) : ℂ)) =
        fun t => ∑ q ∈ (T ×ˢ T) ×ˢ (T ×ˢ T),
          (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) *
            fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t :=
      funext (fun t => energy_pointwise T u t)
    rw [hfun, MeasureTheory.integral_finsetSum _ (fun q _ => hint q), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [MeasureTheory.integral_const_mul, integral_fourier_eq]
    by_cases hq : q.1.1 + q.1.2 = q.2.1 + q.2.2
    · have hk : ((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ)) = 0 := by omega
      simp only [hk, hq, ↓reduceIte, mul_one]
    · have hk : ¬ (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ)) = 0) := by omega
      simp only [hk, hq, ↓reduceIte, mul_zero]
  have hle : (∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      ‖((∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact le_abs_self _
  refine hle.trans ?_
  rw [hI]
  refine (norm_sum_le _ _).trans ?_
  unfold addEnergy
  rw [Finset.card_eq_sum_ones]
  push_cast
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  obtain ⟨h11, h12⟩ := Finset.mem_product.mp hq1
  obtain ⟨h21, h22⟩ := Finset.mem_product.mp hq2
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have a1 := hu _ h11
  have a2 := hu _ h12
  have a3 := hu _ h21
  have a4 := hu _ h22
  have n1 := norm_nonneg (u q.1.1)
  have n2 := norm_nonneg (u q.1.2)
  have n3 := norm_nonneg (u q.2.1)
  have n4 := norm_nonneg (u q.2.2)
  have b1 : ‖u q.1.1‖ * ‖u q.1.2‖ ≤ 1 :=
    (mul_le_mul a1 a2 n2 zero_le_one).trans_eq (one_mul 1)
  have b2 : ‖u q.2.1‖ * ‖u q.2.2‖ ≤ 1 :=
    (mul_le_mul a3 a4 n4 zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul b1 b2 (mul_nonneg n3 n4) zero_le_one).trans_eq (one_mul 1)

end KcSq
