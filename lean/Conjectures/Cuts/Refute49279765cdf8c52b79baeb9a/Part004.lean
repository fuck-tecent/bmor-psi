import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part003

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open Filter

def integralRow (θ : PlaneIndex) (i : Fin 6) : Plane.AffineRow ℤ :=
  ⟨(sextupleOn θ (0, 0)).coord i, (Plane.direction θ.1 θ.2.1 θ.2.2 i).1,
    (Plane.direction θ.1 θ.2.1 θ.2.2 i).2⟩

theorem integralRow_eval (θ : PlaneIndex) (nm : ℤ × ℤ) (i : Fin 6) :
    (integralRow θ i).eval nm.1 nm.2 = (sextupleOn θ nm).coord i :=
  (Plane.point_affine θ.1 θ.2.1 θ.2.2 nm.1 nm.2 i).symm

private theorem point_at_small_indices {θ : PlaneIndex} {z n m : ℤ}
    (hz : 1 ≤ z) (hθ : ParameterBox θ z) (hn : 0 ≤ n) (hn' : n ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (i : Fin 6) :
    |(sextupleOn θ (n, m)).coord i| ≤ 1000000000 * (z * z) := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := hθ
  let α := Plane.W * θ.1
  let β := Plane.W * θ.2.1
  let γ := Plane.W * θ.2.2
  change z * z ≤ α at ha
  change α ≤ 2 * (z * z) at ha'
  change z ≤ β at hb
  change β ≤ 2 * z at hb'
  change z ≤ γ at hc
  change γ ≤ 2 * z at hc'
  let r : ℤ := 15 * (508 * n)
  let s : ℤ := 31 * (3918 + 508 * m)
  let t : ℤ := -1 - β * r - γ * s
  let v := sextupleOn θ (n, m)
  have hr0 : 0 ≤ r := by dsimp [r]; clear * - hn; omega
  have hr : r ≤ 7620 := by dsimp [r]; clear * - hn'; omega
  have hs0 : 0 ≤ s := by dsimp [s]; clear * - hm; omega
  have hs : s ≤ 137206 := by dsimp [s]; clear * - hm'; omega
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have ha0 : 0 ≤ α := (mul_self_nonneg z).trans ha
  have hb0 : 0 ≤ β := hz0.trans hb
  have hc0 : 0 ≤ γ := hz0.trans hc
  have ht0 : t ≤ 0 := by
    have hbr := mul_nonneg hb0 hr0
    have hcs := mul_nonneg hc0 hs0
    dsimp only [t]
    clear * - hbr hcs
    omega
  have ht : |t| ≤ 290000 * z := by
    rw [abs_of_nonpos ht0]
    have hz2 : 0 ≤ 2 * z := mul_nonneg (by decide) hz0
    have hbr := mul_le_mul hb' hr hr0 hz2
    have hcs := mul_le_mul hc' hs hs0 hz2
    dsimp only [t]
    nlinarith only [hbr, hcs, hz]
  have hzsq : z ≤ z * z := by
    simpa using mul_le_mul_of_nonneg_right hz hz0
  have hB0 : 0 ≤ 462 * β + 1 := by clear * - hb0; omega
  have hC0 : 0 ≤ 462 * γ + 1 := by clear * - hc0; omega
  have hB : 462 * β + 1 ≤ 925 * z := by clear * - hb' hz; omega
  have hC : 462 * γ + 1 ≤ 925 * z := by clear * - hc' hz; omega
  have h1 : |v.p1| ≤ 300000 * z := by
    change |508 * n + t| ≤ _
    calc
      _ ≤ |508 * n| + |t| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (by clear * - hn; omega : 0 ≤ 508 * n)]
        clear * - hz hn' ht
        omega
  have h3 : |v.p3| ≤ 300000 * z := by
    change |3918 + 508 * m + t| ≤ _
    calc
      _ ≤ |3918 + 508 * m| + |t| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (by clear * - hm; omega : 0 ≤ 3918 + 508 * m)]
        clear * - hz hm' ht
        omega
  have hz925 : 0 ≤ 925 * z := mul_nonneg (by decide) hz0
  have h2 : |v.p2| ≤ 300000000 * (z * z) := by
    have he : v.p2 = α * s + (462 * β + 1) * t := by
      change α * s + 462 * Plane.W * θ.2.1 * t + t = _
      dsimp only [β]
      ring
    rw [he]
    calc
      _ ≤ |α * s| + |(462 * β + 1) * t| := abs_add_le _ _
      _ = α * s + (462 * β + 1) * |t| := by
        rw [abs_of_nonneg (mul_nonneg ha0 hs0), abs_mul, abs_of_nonneg hB0]
      _ ≤ _ := by
        have hleft := mul_le_mul ha' hs hs0 (by positivity : 0 ≤ 2 * (z * z))
        have hright := mul_le_mul hB ht (abs_nonneg t) hz925
        nlinarith only [hleft, hright]
  have h4 : |v.p4| ≤ 300000000 * (z * z) := by
    have he : v.p4 = -(α * r) + (462 * γ + 1) * t := by
      change -(α * r) + 462 * Plane.W * θ.2.2 * t + t = _
      dsimp only [γ]
      ring
    rw [he]
    calc
      _ ≤ |-(α * r)| + |(462 * γ + 1) * t| := abs_add_le _ _
      _ = α * r + (462 * γ + 1) * |t| := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg ha0 hr0), abs_mul, abs_of_nonneg hC0]
      _ ≤ _ := by
        have hleft := mul_le_mul ha' hr hr0 (by positivity : 0 ≤ 2 * (z * z))
        have hright := mul_le_mul hC ht (abs_nonneg t) hz925
        nlinarith only [hleft, hright]
  have h5 : |v.p5| ≤ 290000 * z := ht
  have h6 : |v.p6| ≤ 1000000000 * (z * z) := by
    have he : 508 * v.p6 = 15 * (v.p1 + v.p2) + 31 * (v.p3 + v.p4) - 508 * v.p5 - 462 :=
      Plane.point_sixth θ.1 θ.2.1 θ.2.2 n m
    have htri (a b c d : ℤ) :
        |a + b - c - d| ≤ |a| + |b| + |c| + |d| := by
      calc
        _ ≤ |a + b - c| + |d| := abs_sub _ _
        _ ≤ (|a + b| + |c|) + |d| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    have hscaled : 508 * |v.p6| ≤ 508 * (1000000000 * (z * z)) := by
      calc
        _ = |508 * v.p6| := by rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 508)]
        _ ≤ |15 * (v.p1 + v.p2)| + |31 * (v.p3 + v.p4)| + |508 * v.p5| + |(462 : ℤ)| := by
          rw [he]
          exact htri _ _ _ _
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_mul]
          norm_num
          have h12 := abs_add_le v.p1 v.p2
          have h34 := abs_add_le v.p3 v.p4
          have hzsq1 : 1 ≤ z * z := hz.trans hzsq
          linarith only [h1, h2, h3, h4, h5, h12, h34, hzsq, hzsq1]
    exact (mul_le_mul_iff_of_pos_left (by decide : (0 : ℤ) < 508)).mp hscaled
  change |v.coord i| ≤ _
  fin_cases i <;> simp only [Plane.Sextuple.coord]
  · change |v.p1| ≤ _
    exact h1.trans (by linarith only [hzsq, mul_self_nonneg z])
  · change |v.p2| ≤ _
    exact h2.trans (by linarith only [mul_self_nonneg z])
  · change |v.p3| ≤ _
    exact h3.trans (by linarith only [hzsq, mul_self_nonneg z])
  · change |v.p4| ≤ _
    exact h4.trans (by linarith only [mul_self_nonneg z])
  · change |v.p5| ≤ _
    exact h5.trans (by linarith only [hzsq, mul_self_nonneg z])
  · exact h6

theorem integralRow_bound {θ : PlaneIndex} {z : ℤ} (hz : 1 ≤ z) (hθ : ParameterBox θ z)
    (i : Fin 6) :
    |(integralRow θ i).constant| ≤ 2000000000 * (z * z) ∧
    |(integralRow θ i).left| ≤ 2000000000 * (z * z) ∧
    |(integralRow θ i).right| ≤ 2000000000 * (z * z) := by
  have h0 := point_at_small_indices hz hθ (n := 0) (m := 0) (by decide) (by decide)
    (by decide) (by decide) i
  have h1 := point_at_small_indices hz hθ (n := 1) (m := 0) (by decide) (by decide)
    (by decide) (by decide) i
  have h2 := point_at_small_indices hz hθ (n := 0) (m := 1) (by decide) (by decide)
    (by decide) (by decide) i
  constructor
  · exact h0.trans (by linarith only [mul_self_nonneg z])
  · constructor
    · change |(sextupleOn θ (1, 0)).coord i - (sextupleOn θ (0, 0)).coord i| ≤ _
      exact (abs_sub _ _).trans (by linarith only [h0, h1])
    · change |(sextupleOn θ (0, 1)).coord i - (sextupleOn θ (0, 0)).coord i| ≤ _
      exact (abs_sub _ _).trans (by linarith only [h0, h2])

theorem integralRow_det_ne_zero {θ : PlaneIndex} {z : ℤ} (hz : 100 ≤ z) (hθ : ParameterBox θ z)
    {i j : Fin 6} (hne : i ≠ j) :
    (integralRow θ i).left * (integralRow θ j).right -
      (integralRow θ i).right * (integralRow θ j).left ≠ 0 := by
  obtain ⟨ha, _, hb, hb', hc, hc'⟩ := hθ
  exact Plane.directionDet_ne_zero θ.1 θ.2.1 θ.2.2 z hz ha hb hb' hc hc' hne

private theorem eventually_polylog_margin :
    ∀ᶠ k : ℕ in atTop,
      2000000000 * (k : ℝ) ^ 14 ≤ Real.log ((2 : ℝ) ^ k) ^ 16 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log 2 ^ 16 := pow_pos hlog _
  have hbig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2000000000 / Real.log 2 ^ 16)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbig] with k hk hbig'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkw : (2000000000 : ℝ) ≤ (k : ℝ) * Real.log 2 ^ 16 :=
    (div_le_iff₀ hL).mp hbig'
  have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hk' (by decide)
  have hlarge := hkw.trans (mul_le_mul_of_nonneg_right hksq hL.le)
  calc
    _ ≤ ((k : ℝ) ^ 2 * Real.log 2 ^ 16) * (k : ℝ) ^ 14 :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [Real.log_pow]; ring

theorem eventually_integralRow_polylog :
    ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex,
      ParameterBox θ ((k : ℤ) ^ 7) → ∀ i : Fin 6,
      ((|(integralRow θ i).constant| : ℤ) : ℝ) ≤ Real.log ((2 : ℝ) ^ k) ^ 16 ∧
      ((|(integralRow θ i).left| : ℤ) : ℝ) ≤ Real.log ((2 : ℝ) ^ k) ^ 16 ∧
      ((|(integralRow θ i).right| : ℤ) : ℝ) ≤ Real.log ((2 : ℝ) ^ k) ^ 16 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_polylog_margin] with k hk hmain
  intro θ hθ i
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hs : (1 : ℤ) ≤ (k : ℤ) ^ 7 := one_le_pow₀ hkz
  obtain ⟨hc, hl, hr⟩ := integralRow_bound hs hθ i
  have upper : ((2000000000 * ((k : ℤ) ^ 7 * (k : ℤ) ^ 7) : ℤ) : ℝ) ≤
      Real.log ((2 : ℝ) ^ k) ^ 16 := by
    convert hmain using 1 <;> push_cast <;> ring
  exact ⟨(Int.cast_le.mpr hc).trans upper, (Int.cast_le.mpr hl).trans upper,
    (Int.cast_le.mpr hr).trans upper⟩

theorem latticeRectangle_subset_square {T : ℤ} (hT : 8 ≤ T) {nm : ℤ × ℤ}
    (hnm : nm ∈ latticeRectangle T) : |nm.1| ≤ T ∧ |nm.2| ≤ T := by
  obtain ⟨h1, h2, h3, h4⟩ := (mem_latticeRectangle (by omega)).mp hnm
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

end Jsp000881

end

section
namespace Jsp000881

open Filter Asymptotics
open scoped BigOperators Topology

def GoodParameterFamily : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k : ℕ in atTop,
    ∃ I : Finset PlaneIndex, a * (k : ℝ) ^ 28 ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ b * (k : ℝ) ^ 28 ∧
      ∀ θ ∈ I, ParameterBox θ ((k : ℤ) ^ 7) ∧ LocallyAdmissible θ

def UniformPrimeRectangleLowerBound : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex,
    ParameterBox θ ((k : ℤ) ^ 7) → LocallyAdmissible θ →
      d * (4 : ℝ) ^ k / (k : ℝ) ^ 6 ≤ (primePoints θ ((2 : ℤ) ^ k)).card

private noncomputable def perimeterScale (k : ℕ) : ℝ :=
  3600000000 * (k : ℝ) ^ 21 * (4 : ℝ) ^ k

private theorem perimeterScale_eq (k : ℕ) :
    (3600000000 : ℝ) * (((k : ℤ) ^ 7 : ℤ) : ℝ) ^ 3 *
      (((2 : ℤ) ^ k : ℤ) : ℝ) ^ 2 = perimeterScale k := by
  push_cast
  have hp : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul] <;> norm_num
  rw [hp]
  unfold perimeterScale
  ring

theorem eventually_large_lattice_scales : ∀ᶠ k : ℕ in atTop,
    100 ≤ (k : ℤ) ^ 7 ∧ 3 ≤ (2 : ℤ) ^ k := by
  filter_upwards [eventually_ge_atTop (100 : ℕ)] with k hk
  have hk' : (100 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  constructor
  · exact (show (100 : ℤ) ≤ (100 : ℤ) ^ 7 by decide).trans
      (pow_le_pow_left₀ (by decide) hk' _)
  · exact_mod_cast (show 3 ≤ (2 : ℕ) ^ k from
      (show 3 ≤ k by omega).trans k.lt_two_pow_self.le)

private theorem perimeterScale_tendsto : Tendsto perimeterScale atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpoly : (1 : ℝ) ≤ 3600000000 * (k : ℝ) ^ 21 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk')
  exact le_mul_of_one_le_left (by positivity) hpoly

private theorem duplicate_error (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, b ^ 2 * (k : ℝ) ^ 56 ≤ c * (k : ℝ) ^ 22 * (4 : ℝ) ^ k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 56 (r := (4 : ℝ)) (by norm_num)
  have hsmall := (tendsto_order.1 ht).2 (c / b ^ 2) (div_pos hc (sq_pos_of_pos hb))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall] with k hk hsmall'
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  change (k : ℝ) ^ 56 / (4 : ℝ) ^ k < c / b ^ 2 at hsmall'
  have h := (lt_div_iff₀ (sq_pos_of_pos hb)).mp hsmall'
  calc
    _ = ((k : ℝ) ^ 56 / (4 : ℝ) ^ k * b ^ 2) * (4 : ℝ) ^ k := by
      field_simp [hexp.ne'] <;> ring
    _ ≤ c * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right h.le hexp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (one_le_pow₀ hk')) hexp.le

private theorem scale_superlinear {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M * perimeterScale k ≤ c * (k : ℝ) ^ 22 * (4 : ℝ) ^ k := by
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (M * 3600000000 / c)
  filter_upwards [hk] with k h
  have hcoef := (div_le_iff₀ hc).mp h
  calc
    _ = (M * 3600000000) * (k : ℝ) ^ 21 * (4 : ℝ) ^ k := by unfold perimeterScale; ring
    _ ≤ ((k : ℝ) * c) * (k : ℝ) ^ 21 * (4 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
    _ = _ := by ring

private theorem scale_count_lower_bound (hI : GoodParameterFamily)
    (hprime : UniformPrimeRectangleLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ 22 * (4 : ℝ) ^ k ≤ S (perimeterScale k) := by
  obtain ⟨a, b, ha, hb, hI⟩ := hI
  obtain ⟨d, hd, hprime⟩ := hprime
  let c := a * d / 2
  have hc : 0 < c := div_pos (mul_pos ha hd) (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_large_lattice_scales, hI,
    hprime, duplicate_error c b hc hb] with k hk hscale hI hprime herr
  obtain ⟨I, hlo, hhi, hbox⟩ := hI
  let F := fun θ : PlaneIndex => primeTuplesOn θ ((2 : ℤ) ^ k)
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hper : (3600000000 : ℝ) * (((k : ℤ) ^ 7 : ℤ) : ℝ) ^ 3 *
      (((2 : ℤ) ^ k : ℤ) : ℝ) ^ 2 ≤ perimeterScale k := (perimeterScale_eq k).le
  have htotal := sum_plane_counts_le_S_add_sq I F (perimeterScale k) fun θ hθ s hs =>
    primeTupleOn_realized hscale.1 hscale.2 (hbox θ hθ).1 hs hper
  have hindividual (θ : PlaneIndex) (hi : θ ∈ I) :
      d * (4 : ℝ) ^ k / (k : ℝ) ^ 6 ≤ ((F θ).card : ℝ) := by
    change _ ≤ ((primeTuplesOn θ ((2 : ℤ) ^ k)).card : ℝ)
    rw [card_primeTuplesOn hscale.1 hscale.2 (hbox θ hi).1]
    exact hprime θ (hbox θ hi).1 (hbox θ hi).2
  have hsum : (a * d) * (k : ℝ) ^ 22 * (4 : ℝ) ^ k ≤ ∑ θ ∈ I, ((F θ).card : ℝ) := by
    calc
      _ = (a * (k : ℝ) ^ 28) * (d * (4 : ℝ) ^ k / (k : ℝ) ^ 6) := by
        field_simp [hkr.ne'] <;> ring
      _ ≤ (I.card : ℝ) * (d * (4 : ℝ) ^ k / (k : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = ∑ _θ ∈ I, d * (4 : ℝ) ^ k / (k : ℝ) ^ 6 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hindividual
  have hsq : (I.card : ℝ) ^ 2 ≤ b ^ 2 * (k : ℝ) ^ 56 := by
    calc
      _ ≤ (b * (k : ℝ) ^ 28) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi _
      _ = _ := by ring
  have hmain : (a * d) * (k : ℝ) ^ 22 * (4 : ℝ) ^ k =
      2 * (c * (k : ℝ) ^ 22 * (4 : ℝ) ^ k) := by dsimp [c]; ring
  rw [hmain] at hsum
  linarith only [hsum, htotal, hsq, herr]

theorem not_linear_asymptotic_of_uniform_prime_rectangle
    (hI : GoodParameterFamily) (hprime : UniformPrimeRectangleLowerBound) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) := by
  rintro ⟨c, hc, he⟩
  obtain ⟨u, hu, hlower⟩ := scale_count_lower_bound hI hprime
  have hx : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hne : ∀ᶠ x : ℝ in atTop, c * x ≠ 0 := hx.mono fun _ h => (mul_pos hc h).ne'
  have hlim := (isEquivalent_iff_tendsto_one hne).mp he
  have hup : ∀ᶠ x : ℝ in atTop, S x / (c * x) < 2 :=
    (tendsto_order.1 hlim).2 2 (by norm_num)
  obtain ⟨k, hxk, huk, hmk, hlk⟩ := ((perimeterScale_tendsto.eventually hx).and
    ((perimeterScale_tendsto.eventually hup).and
      ((scale_superlinear hu (2 * c)).and hlower))).exists
  have hlt := (div_lt_iff₀ (mul_pos hc hxk)).mp huk
  exact (not_lt_of_ge (hmk.trans hlk)) (by simpa only [mul_assoc] using hlt)

end Jsp000881

end

section
namespace PrimeUniformity

open scoped BigOperators Polynomial
open Polynomial

theorem exists_integer_polynomial_clear_inverse_affine
    {K : Type*} [Field K] [CharZero K] (P : ℤ[X]) (k : ℕ) (hP : P.natDegree ≤ k)
    (a b : ℤ) (hb : b ≠ 0) :
    ∃ R : ℤ[X], ∀ x : K,
      (R.map (Int.castRingHom K)).eval x =
        (b : K) ^ k * (P.map (Int.castRingHom K)).eval ((x - (a : K)) / (b : K)) := by
  let R : ℤ[X] :=
    ∑ i ∈ Finset.range (k + 1), C (P.coeff i * b ^ (k - i)) * (X - C a) ^ i
  refine ⟨R, ?_⟩
  intro x
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb
  have heval (y : K) :
      (P.map (Int.castRingHom K)).eval y =
        ∑ i ∈ Finset.range (k + 1), ((P.coeff i : ℤ) : K) * y ^ i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Int.coe_castRingHom]
  rw [heval, Finset.mul_sum]
  simp only [R, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
    RingHom.map_mul, RingHom.map_pow, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [div_pow]
  simp only [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero i hbK)).mpr
  calc
    _ = (b : K) ^ (k - i + i) * (↑(P.coeff i) * (x - (a : K)) ^ i) := by
      rw [pow_add]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hi']

theorem exists_integer_approx_clear_inverse_affine
    (p : ℝ[X]) (Q : ℤ[X]) (k : ℕ) (hp : p.natDegree ≤ k) (hQ : Q.natDegree ≤ k)
    (a b : ℤ) (hb : b ≠ 0) {S B H : ℝ} (hS : 0 < S) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (ha : |(a : ℝ)| ≤ B * S) (hbB : |(b : ℝ)| ≤ B)
    (herror : ∀ i ≤ k, |(p.comp (C (a : ℝ) + C (b : ℝ) * X)).coeff i -
        ((Q.coeff i : ℤ) : ℝ)| ≤ H / S ^ i) :
    ∃ R : ℤ[X], ∀ j ≤ k, |(b : ℝ) ^ k * p.coeff j - ((R.coeff j : ℤ) : ℝ)| ≤
      (k + 1 : ℕ) * (2 : ℝ) ^ k * B ^ k * H / S ^ j := by
  let E := p.comp (C (a : ℝ) + C (b : ℝ) * X) - Q.map (Int.castRingHom ℝ)
  have hcomp : (p.comp (C (a : ℝ) + C (b : ℝ) * X)).natDegree ≤ k := by
    have haff : (C (a : ℝ) + C (b : ℝ) * X).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      refine max_le (by simp) ?_
      exact (natDegree_mul_le.trans (by simp))
    exact (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hp haff))
  have hE : E.natDegree ≤ k := (natDegree_sub_le _ _).trans
    (max_le hcomp (natDegree_map_le.trans hQ))
  have herr (i : ℕ) (hi : i ≤ k) : |E.coeff i| ≤ H / S ^ i := by
    simpa only [E, coeff_sub, coeff_map, Int.coe_castRingHom] using herror i hi
  obtain ⟨R, hR⟩ := exists_integer_polynomial_clear_inverse_affine (K := ℝ) Q k hQ a b hb
  refine ⟨R, fun j hj => ?_⟩
  let F : ℝ[X] := ∑ i ∈ Finset.range (k + 1),
    C (E.coeff i * (b : ℝ) ^ (k - i)) * (X + C (-(a : ℝ))) ^ i
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hF : C ((b : ℝ) ^ k) * p - R.map (Int.castRingHom ℝ) = F := by
    let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
    apply Polynomial.funext
    intro x
    have heval (y : ℝ) : E.eval y = ∑ i ∈ Finset.range (k + 1), E.coeff i * y ^ i :=
      eval_eq_sum_range' (Nat.lt_succ_of_le hE) y
    have hFE : F.eval x = (b : ℝ) ^ k * E.eval ((x - (a : ℝ)) / (b : ℝ)) := by
      rw [heval, Finset.mul_sum]
      simp only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X, ← sub_eq_add_neg]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [div_pow]
      simp only [← mul_div_assoc]
      apply (eq_div_iff (pow_ne_zero i hbR)).mpr
      rw [show (b : ℝ) ^ k = (b : ℝ) ^ (k - i) * (b : ℝ) ^ i by
        rw [← pow_add, Nat.sub_add_cancel hi']]
      ring
    rw [eval_sub, eval_mul, eval_C, hR x, hFE]
    simp only [E, eval_sub, eval_comp, eval_add, eval_C, eval_mul, eval_X]
    rw [mul_div_cancel₀ _ hbR, add_sub_cancel]
    ring
  have hcoeff := congrArg (fun f : ℝ[X] => f.coeff j) hF
  simp only [coeff_sub, coeff_C_mul, coeff_map, Int.coe_castRingHom] at hcoeff
  rw [hcoeff]
  simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        |E.coeff i * (b : ℝ) ^ (k - i) * ((-(a : ℝ)) ^ (i - j) * (i.choose j : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (k + 1), (2 : ℝ) ^ k * B ^ k * H / S ^ j := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      by_cases hij : j ≤ i
      · simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg (i.choose j) : 0 ≤ (i.choose j : ℝ))]
        have hchoose : (i.choose j : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast (Nat.choose_le_two_pow i j).trans
            (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi')
        calc
          _ ≤ (H / S ^ i) * B ^ (k - i) * ((B * S) ^ (i - j) * (2 : ℝ) ^ k) := by
            gcongr <;> first | exact herr i hi' | exact hbB | exact ha | exact hchoose
          _ = (2 : ℝ) ^ k * B ^ (k - j) * H / S ^ j := by
            have hBexp : k - i + (i - j) = k - j := by omega
            rw [mul_pow, show S ^ i = S ^ (i - j) * S ^ j by rw [← pow_add, Nat.sub_add_cancel hij],
              show B ^ (k - j) = B ^ (k - i) * B ^ (i - j) by rw [← pow_add, hBexp]]
            field_simp [hS.ne']
            <;> ring
          _ ≤ _ := by
            gcongr
            exact Nat.sub_le _ _
      · simp only [Nat.choose_eq_zero_of_lt (lt_of_not_ge hij), Nat.cast_zero, mul_zero, abs_zero]
        positivity
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end PrimeUniformity

end
