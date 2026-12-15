import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattSmoothSieve

/-!
Layer 4 (Part 4): Smooth Watt / Pascadi exceptional Maass large sieve with an arbitrary
positive integer frequency multiplier `Λ ≥ 1`.

For any `C²` weight `W` supported on `[M/2, 2M]` with `‖W^(k)‖ ≤ K * M^(-k)` (`k ≤ 2`),
we evaluate the spectral packet on multiples `n = Λ * m` (`m ∈ [1, ⌊2M⌋]`).
Because the dilated packet obeys `s_Λ(x, y) = (√Λ)⁻¹ * s_1(Λ x, Λ y)`, `smooth_packet_peakBound`
immediately yields a `√y * (850 * hatC2 * K * M) * peak M (Λ x)^2` decay bound with frequency
scale `M` (not `Λ * M`). Separating Kloosterman units modulo `q` via `g = gcd(Λ, q)`,
`Λ' = Λ / g`, `q' = q / g` and centered residues `u₁(w) ≡ Λ' w [mod q']` cancels `g` and `q'`
exactly on the hyperbolic big-residue shells, giving the sharp bound
`C * K^2 * Q_lev^δ * (Q_lev + Λ * Y₁) * M` (zero loss from `Λ` whenever `Λ * Y₁ ≤ Q_lev`).
-/

noncomputable section

namespace Bfi47Spec.Watt

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Weighted
open Bfi47Spec.Sparse

/-! ### 1. Multiplied smooth coefficients and packet scaling -/

/-- Smooth weight `W` supported on positive multiples of `Λ`: `n ↦ W(n / Λ)` if `Λ ∣ n`, else `0`. -/
def multCoeff (Λ : ℕ) (W : ℝ → ℂ) (n : ℕ) : ℂ :=
  if Λ ∣ n then W ((n / Λ : ℕ) : ℝ) else 0

theorem sum_multCoeff_eq {Λ : ℕ} (hΛ : 1 ≤ Λ) {M : ℝ} (hM : 0 ≤ M) (W : ℝ → ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊, multCoeff Λ W n * f n) =
      ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * f (Λ * m) := by
  have hΛpos : 0 < Λ := by omega
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛpos
  have h1 :
      (∑ n ∈ Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊, multCoeff Λ W n * f n) =
        ∑ n ∈ (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊).filter (fun n => Λ ∣ n),
          W ((n / Λ : ℕ) : ℝ) * f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold multCoeff
    split_ifs <;> simp
  rw [h1]
  symm
  refine Finset.sum_bij (fun m _ => Λ * m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right Λ m⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hΛpos.ne' (by omega))
    · apply Nat.le_floor
      have hmR : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp hm2
      push_cast
      nlinarith
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hΛpos heq
  · intro n hn
    obtain ⟨hnI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hn1
      · exact hpos
    have hm2 : m ≤ ⌊2 * M⌋₊ := by
      apply Nat.le_floor
      have hnR : ((Λ * m : ℕ) : ℝ) ≤ 2 * (Λ : ℝ) * M :=
        (Nat.le_floor_iff (by positivity)).mp hn2
      push_cast at hnR
      nlinarith
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, rfl⟩
  · intro m _
    rw [Nat.mul_div_right m hΛpos]

theorem packet_multCoeff_eq_leftBand {ε : ℤ} {h : ℝ → ℂ} {Λ : ℕ} (hΛ : 1 ≤ Λ)
    {M : ℝ} (hM : 1 ≤ M) {W : ℝ → ℂ}
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) :
    R15Gram.packet ε h (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊) (multCoeff Λ W) =
      R15Gram.packet ε h (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W) := by
  have hΛpos : 0 < Λ := by omega
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛpos
  have hMpos : 0 < M := by linarith
  have hΛMpos : 0 < (Λ : ℝ) * M := mul_pos hΛR hMpos
  funext z
  unfold R15Gram.packet
  symm
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := (R15.mem_leftBand hΛMpos).mp hn
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have : (0 : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    · apply Nat.le_floor
      linarith
  · intro n _ hnot
    have hzero : multCoeff Λ W n = 0 := by
      unfold multCoeff
      split_ifs with hdvd
      · obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_right m hΛpos]
        apply hsupp
        intro hmem
        apply hnot
        refine (R15.mem_leftBand hΛMpos).mpr ⟨?_, ?_⟩
        · push_cast
          have h1 := mul_le_mul_of_nonneg_left hmem.1 hΛR.le
          linarith
        · push_cast
          have h2 := mul_le_mul_of_nonneg_left hmem.2 hΛR.le
          linarith
      · rfl
    rw [hzero, zero_mul]

theorem coeffSq_multCoeff_le {Λ : ℕ} (hΛ : 1 ≤ Λ) {M K : ℝ} (hM : 1 ≤ M)
    {W : ℝ → ℂ} (hderiv0 : ∀ x, ‖W x‖ ≤ K) :
    coeffSq (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W) ≤ 3 * M * K ^ 2 := by
  have hΛpos : 0 < Λ := by omega
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛpos
  have hMpos : 0 < M := by linarith
  have hΛMpos : 0 < (Λ : ℝ) * M := mul_pos hΛR hMpos
  have hsub : R15.leftBand ((Λ : ℝ) * M) ⊆ Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := (R15.mem_leftBand hΛMpos).mp hn
    refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor (by linarith)⟩
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have h1 :
      coeffSq (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W) ≤
        coeffSq (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊) (multCoeff Λ W) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h2 :
      coeffSq (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊) (multCoeff Λ W) =
        ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ‖W (m : ℝ)‖ ^ 2 := by
    unfold coeffSq
    have hf :
        (∑ n ∈ Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊, ‖multCoeff Λ W n‖ ^ 2) =
          ∑ n ∈ (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊).filter (fun n => Λ ∣ n),
            ‖W ((n / Λ : ℕ) : ℝ)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold multCoeff
      split_ifs <;> simp
    rw [hf]
    symm
    refine Finset.sum_bij (fun m _ => Λ * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right Λ m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hΛpos.ne' (by omega))
      · apply Nat.le_floor
        have hmR : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp hm2
        push_cast
        nlinarith
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hΛpos heq
    · intro n hn
      obtain ⟨hnI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn1
        · exact hpos
      have hm2 : m ≤ ⌊2 * M⌋₊ := by
        apply Nat.le_floor
        have hnR : ((Λ * m : ℕ) : ℝ) ≤ 2 * (Λ : ℝ) * M :=
          (Nat.le_floor_iff (by positivity)).mp hn2
        push_cast at hnR
        nlinarith
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, rfl⟩
    · intro m _
      rw [Nat.mul_div_right m hΛpos]
  refine h1.trans (h2 ▸ ?_)
  refine (Finset.sum_le_card_nsmul (Finset.Icc 1 ⌊2 * M⌋₊) _ (K ^ 2) fun (m : ℕ) _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hderiv0 (m : ℝ)) 2).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((Finset.Icc 1 ⌊2 * M⌋₊).card : ℝ) ≤ 3 * M := by
    have hc : (Finset.Icc 1 ⌊2 * M⌋₊).card = ⌊2 * M⌋₊ := by rw [Nat.card_Icc]; omega
    rw [hc]
    exact (Nat.floor_le (by positivity)).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg K)

/-- A continuous upper-half-plane packet supported on `y ∈ [a, b]` obeying a dilated
`√y * Z * peak D (Λ x)^2` decay bound. -/
structure MultPeakBound (s : ℍ → ℂ) (a b Z D : ℝ) (Λ : ℕ) : Prop where
  cont : Continuous s
  supp : R15Gram.Supported s a b
  hZ : 0 ≤ Z
  pointwise : ∀ x y : ℝ, y ∈ Set.Icc a b →
    ‖s (R15Gram.point x y)‖ ≤ Real.sqrt y * Z * R15.peak D ((Λ : ℝ) * x) ^ 2

/-- Dilated smooth packet peak bound deduced in a few lines from `smooth_packet_peakBound`. -/
theorem smooth_mult_packet_peakBound {W : ℝ → ℂ} {M K U d : ℝ} {ε : ℤ} {Λ : ℕ}
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hK : 0 ≤ K) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) :
    MultPeakBound
      (R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊) (multCoeff Λ W))
      (lowHeight d ((Λ : ℝ) * M)) (2 * highHeight d ((Λ : ℝ) * M))
      (850 * hatC2 * K * M) M Λ := by
  have hΛpos : 0 < Λ := by omega
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛpos
  have hMpos : 0 < M := by linarith
  have hΛMpos : 0 < (Λ : ℝ) * M := mul_pos hΛR hMpos
  have hMh := hatC2_ge_one
  have hpkt_eq := packet_multCoeff_eq_leftBand (ε := ε) (h := R15Spec.profile U d) hΛ hM hsupp
  have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand ((Λ : ℝ) * M))
      (lowHeight d ((Λ : ℝ) * M)) (2 * highHeight d ((Λ : ℝ) * M)) :=
    R15.broad_scaled U hd hΛMpos fun _ hm => (R15.mem_leftBand hΛMpos).mp hm
  have hbase := smooth_packet_peakBound (ε := ε) hM hK hU hd hε hW hsupp hderiv
  refine ⟨R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _,
    hpkt_eq ▸ R15Gram.packet_supported ε hsc _, by positivity, fun x y hy => ?_⟩
  have ha : 0 < lowHeight d ((Λ : ℝ) * M) := (R15.broad_heights hd hΛMpos).1
  have hypos : 0 < y := ha.trans_le hy.1
  have hΛypos : 0 < (Λ : ℝ) * y := mul_pos hΛR hypos
  have hlow_eq : (Λ : ℝ) * lowHeight d ((Λ : ℝ) * M) = lowHeight d M := by
    unfold lowHeight
    field_simp [hΛR.ne', hMpos.ne', Real.pi_pos.ne']
  have hhigh_eq : (Λ : ℝ) * (2 * highHeight d ((Λ : ℝ) * M)) = 2 * highHeight d M := by
    unfold highHeight
    field_simp [hΛR.ne', hMpos.ne', Real.pi_pos.ne']
  have hΛy_mem : (Λ : ℝ) * y ∈ Set.Icc (lowHeight d M) (2 * highHeight d M) := by
    refine ⟨?_, ?_⟩
    · rw [← hlow_eq]
      exact mul_le_mul_of_nonneg_left hy.1 hΛR.le
    · rw [← hhigh_eq]
      exact mul_le_mul_of_nonneg_left hy.2 hΛR.le
  have hscale :
      R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊) (multCoeff Λ W)
          (R15Gram.point x y) =
        (((Real.sqrt (Λ : ℝ))⁻¹ : ℝ) : ℂ) *
          R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * M⌋₊) (fun m => W (m : ℝ))
            (R15Gram.point ((Λ : ℝ) * x) ((Λ : ℝ) * y)) := by
    rw [R15Gram.packet_point _ _ _ _ _ hypos, R15Gram.packet_point _ _ _ _ _ hΛypos,
      Finset.mul_sum]
    have hsum := sum_multCoeff_eq hΛ hMpos.le W
      (fun n => ((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y)) *
        cuspPhase (ε * (n : ℤ)) x)
    have hassoc :
        (∑ n ∈ Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊,
            multCoeff Λ W n *
              ((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y)) *
              cuspPhase (ε * (n : ℤ)) x) =
          ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            W (m : ℝ) *
              (((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * ((Λ * m : ℕ) : ℝ) * y)) *
                cuspPhase (ε * ((Λ * m : ℕ) : ℤ)) x) := by
      simpa only [mul_assoc] using hsum
    rw [hassoc]
    refine Finset.sum_congr rfl fun m _ => ?_
    have harg : 2 * Real.pi * ((Λ * m : ℕ) : ℝ) * y = 2 * Real.pi * (m : ℝ) * ((Λ : ℝ) * y) := by
      push_cast; ring
    have hph : cuspPhase (ε * ((Λ * m : ℕ) : ℤ)) x = cuspPhase (ε * (m : ℤ)) ((Λ : ℝ) * x) := by
      unfold cuspPhase; push_cast; congr 1; ring
    have hsq : Real.sqrt y = (Real.sqrt (Λ : ℝ))⁻¹ * Real.sqrt ((Λ : ℝ) * y) := by
      rw [Real.sqrt_mul hΛR.le, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hΛR).ne']
    rw [harg, hph, hsq, Complex.ofReal_mul]
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hpt := hbase.pointwise ((Λ : ℝ) * x) ((Λ : ℝ) * y) hΛy_mem
  refine (mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_mul hΛR.le]
  have hsqpos : Real.sqrt (Λ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hΛR).ne'
  field_simp [hsqpos]

/-! ### 2. Reduced multiplied Kloosterman representatives modulo `q' = q / gcd(Λ, q)` -/

private theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Centered representative of `Λ' * w mod q'` in `(-q'/2, q'/2]`, where `g = gcd(Λ, q)`,
`Λ' = Λ / g`, `q' = q / g`. -/
def multUnitRep (Λ q : ℕ) [NeZero q] (w : (ZMod q)ˣ) : ℤ :=
  let g := Nat.gcd Λ q
  centered (q / g) (((Λ / g) * (w : ZMod q).val) % (q / g))

theorem two_mul_abs_multUnitRep_le {Λ q : ℕ} [NeZero q] (w : (ZMod q)ˣ) :
    2 * |multUnitRep Λ q w| ≤ ((q / Nat.gcd Λ q : ℕ) : ℤ) := by
  have hg_pos : 0 < Nat.gcd Λ q := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hq'_pos : 0 < q / Nat.gcd Λ q :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  exact two_mul_abs_centered_le (Nat.mod_lt _ hq'_pos)

theorem abs_multUnitRep_le_half {Λ q : ℕ} [NeZero q] (w : (ZMod q)ˣ) :
    |(multUnitRep Λ q w : ℝ)| ≤ ((q / Nat.gcd Λ q : ℕ) : ℝ) / 2 := by
  have hg_pos : 0 < Nat.gcd Λ q := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hq'_pos : 0 < q / Nat.gcd Λ q :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  exact abs_centered_le_half (Nat.mod_lt _ hq'_pos)

theorem multUnitRep_mul_inv_modEq {Λ q : ℕ} [NeZero q] (w : (ZMod q)ˣ) :
    multUnitRep Λ q w * multUnitRep Λ q w⁻¹ ≡ (((Λ / Nat.gcd Λ q : ℕ) : ℤ) ^ 2)
      [ZMOD ((q / Nat.gcd Λ q : ℕ) : ℤ)] := by
  set g := Nat.gcd Λ q
  set Λ' := Λ / g
  set q' := q / g
  have h1 : multUnitRep Λ q w ≡ (Λ' : ℤ) * ((w : ZMod q).val : ℤ) [ZMOD (q' : ℤ)] := by
    refine (centered_modEq q' ((Λ' * (w : ZMod q).val) % q')).trans ?_
    have hnat : (Λ' * (w : ZMod q).val) % q' ≡ Λ' * (w : ZMod q).val [MOD q'] :=
      Nat.mod_modEq _ _
    simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hnat
  have h2 : multUnitRep Λ q w⁻¹ ≡ (Λ' : ℤ) * (((w⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)
      [ZMOD (q' : ℤ)] := by
    refine (centered_modEq q' ((Λ' * ((w⁻¹ : (ZMod q)ˣ) : ZMod q).val) % q')).trans ?_
    have hnat : (Λ' * ((w⁻¹ : (ZMod q)ˣ) : ZMod q).val) % q' ≡
        Λ' * ((w⁻¹ : (ZMod q)ˣ) : ZMod q).val [MOD q'] := Nat.mod_modEq _ _
    simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hnat
  have h3q : ((w : ZMod q).val : ℤ) * (((w⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡ 1
      [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (show (w : ZMod q) * (↑w⁻¹ : ZMod q) = 1 from w.val_inv)
  have hq'_dvd : (q' : ℤ) ∣ (q : ℤ) := by
    refine ⟨(g : ℤ), ?_⟩
    have hmul : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right Λ q)
    exact_mod_cast (mul_comm q' g).trans hmul |>.symm
  have h3 : ((w : ZMod q).val : ℤ) * (((w⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡ 1
      [ZMOD (q' : ℤ)] := Int.ModEq.of_dvd hq'_dvd h3q
  have hprod : multUnitRep Λ q w * multUnitRep Λ q w⁻¹ ≡
      ((Λ' : ℤ) * ((w : ZMod q).val : ℤ)) *
        ((Λ' : ℤ) * (((w⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) [ZMOD (q' : ℤ)] :=
    h1.mul h2
  have hrearr :
      ((Λ' : ℤ) * ((w : ZMod q).val : ℤ)) *
          ((Λ' : ℤ) * (((w⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) =
        (Λ' : ℤ) ^ 2 * (((w : ZMod q).val : ℤ) * (((w⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) := by
    ring
  rw [hrearr] at hprod
  refine hprod.trans ?_
  simpa only [mul_one] using (Int.ModEq.refl ((Λ' : ℤ) ^ 2)).mul h3

theorem card_multUnitRep_fiber_le {Λ q : ℕ} [NeZero q] (a : ℤ) :
    ((Finset.univ : Finset (ZMod q)ˣ).filter (fun w => multUnitRep Λ q w = a)).card ≤
      Nat.gcd Λ q := by
  set g := Nat.gcd Λ q
  set Λ' := Λ / g
  set q' := q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  have hgq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right Λ q)
  have hcop : Λ'.Coprime q' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hle :
      ((Finset.univ : Finset (ZMod q)ˣ).filter (fun w => multUnitRep Λ q w = a)).card ≤
        (Finset.range g).card := by
    refine Finset.card_le_card_of_injOn (fun w => (w : ZMod q).val / q') ?_ ?_
    · intro w _
      refine Finset.mem_range.mpr ?_
      have hlt : (w : ZMod q).val < q' * g := by
        rw [mul_comm, hgq]
        exact ZMod.val_lt (w : ZMod q)
      exact Nat.div_lt_of_lt_mul hlt
    · intro w₁ hw₁ w₂ hw₂ hdiv
      have hrep1 : multUnitRep Λ q w₁ = a := (Finset.mem_filter.mp hw₁).2
      have hrep2 : multUnitRep Λ q w₂ = a := (Finset.mem_filter.mp hw₂).2
      have hmod_mul : (Λ' * (w₁ : ZMod q).val) % q' = (Λ' * (w₂ : ZMod q).val) % q' :=
        centered_injOn q' (Nat.mod_lt _ hq'_pos) (Nat.mod_lt _ hq'_pos) (hrep1.trans hrep2.symm)
      have hmod_eq : (w₁ : ZMod q).val % q' = (w₂ : ZMod q).val % q' := by
        set r₁ := (w₁ : ZMod q).val % q'
        set r₂ := (w₂ : ZMod q).val % q'
        have hr₁ : r₁ < q' := Nat.mod_lt _ hq'_pos
        have hr₂ : r₂ < q' := Nat.mod_lt _ hq'_pos
        have hmul_r : (Λ' * r₁) % q' = (Λ' * r₂) % q' := by
          have e1 : (Λ' * (w₁ : ZMod q).val) % q' = (Λ' * r₁) % q' := by
            rw [Nat.mul_mod, Nat.mul_mod Λ' r₁, Nat.mod_mod]
          have e2 : (Λ' * (w₂ : ZMod q).val) % q' = (Λ' * r₂) % q' := by
            rw [Nat.mul_mod, Nat.mul_mod Λ' r₂, Nat.mod_mod]
          rw [← e1, ← e2, hmod_mul]
        rcases le_total r₁ r₂ with hle12 | hle21
        · have hdvd1 : q' ∣ Λ' * (r₂ - r₁) := by
            have hz : ((Λ' * r₁ : ℕ) : ℤ) ≡ ((Λ' * r₂ : ℕ) : ℤ) [ZMOD (q' : ℤ)] :=
              Int.natCast_modEq_iff.mpr hmul_r
            have hzdvd : (q' : ℤ) ∣ ((Λ' * (r₂ - r₁) : ℕ) : ℤ) := by
              have hsub := Int.modEq_iff_dvd.mp hz
              have heq : ((Λ' * r₂ : ℕ) : ℤ) - ((Λ' * r₁ : ℕ) : ℤ) =
                  ((Λ' * (r₂ - r₁) : ℕ) : ℤ) := by
                rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left Λ' hle12)]
              rwa [heq] at hsub
            exact Int.ofNat_dvd.mp hzdvd
          have hdvd2 : q' ∣ r₂ - r₁ := hcop.symm.dvd_of_dvd_mul_left hdvd1
          have hzero : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          omega
        · have hdvd1 : q' ∣ Λ' * (r₁ - r₂) := by
            have hz : ((Λ' * r₂ : ℕ) : ℤ) ≡ ((Λ' * r₁ : ℕ) : ℤ) [ZMOD (q' : ℤ)] :=
              Int.natCast_modEq_iff.mpr hmul_r.symm
            have hzdvd : (q' : ℤ) ∣ ((Λ' * (r₁ - r₂) : ℕ) : ℤ) := by
              have hsub := Int.modEq_iff_dvd.mp hz
              have heq : ((Λ' * r₁ : ℕ) : ℤ) - ((Λ' * r₂ : ℕ) : ℤ) =
                  ((Λ' * (r₁ - r₂) : ℕ) : ℤ) := by
                rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left Λ' hle21)]
              rwa [heq] at hsub
            exact Int.ofNat_dvd.mp hzdvd
          have hdvd2 : q' ∣ r₁ - r₂ := hcop.symm.dvd_of_dvd_mul_left hdvd1
          have hzero : r₁ - r₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
          omega
      have hval : (w₁ : ZMod q).val = (w₂ : ZMod q).val := by
        dsimp only at hdiv
        rw [← Nat.div_add_mod (w₁ : ZMod q).val q', ← Nat.div_add_mod (w₂ : ZMod q).val q',
          hdiv, hmod_eq]
      exact Units.ext (ZMod.val_injective q hval)
  simpa only [Finset.card_range] using hle

theorem shift_mult_sub_div {Λ q : ℕ} [NeZero q] (w : (ZMod q)ˣ) :
    ∃ k : ℤ,
      (Λ : ℝ) * R15Gram.shift q w - (multUnitRep Λ q w : ℝ) / ((q / Nat.gcd Λ q : ℕ) : ℝ) =
        (k : ℝ) := by
  set g := Nat.gcd Λ q
  set Λ' := Λ / g
  set q' := q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  have hgΛ : g * Λ' = Λ := Nat.mul_div_cancel' (Nat.gcd_dvd_left Λ q)
  have hgq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right Λ q)
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hshift :
      (Λ : ℝ) * R15Gram.shift q w =
        ((Λ' * (w : ZMod q).val : ℕ) : ℝ) / (q' : ℝ) := by
    unfold R15Gram.shift
    have hΛeq : (Λ : ℝ) = (g : ℝ) * (Λ' : ℝ) := by exact_mod_cast hgΛ.symm
    have hqeq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hgq.symm
    rw [hΛeq, hqeq]
    push_cast
    field_simp [hgR, hq'R]
  set m := Λ' * (w : ZMod q).val
  have hdivmod :
      (m : ℝ) = (q' : ℝ) * ((m / q' : ℕ) : ℝ) + ((m % q' : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m q').symm
  rw [hshift]
  by_cases h : 2 * (m % q') ≤ q'
  · refine ⟨((m / q' : ℕ) : ℤ), ?_⟩
    have hrep : multUnitRep Λ q w = ((m % q' : ℕ) : ℤ) := by
      change (if 2 * (m % q') ≤ q' then ((m % q' : ℕ) : ℤ) else ((m % q' : ℕ) : ℤ) - (q' : ℤ)) = _
      split_ifs; rfl
    rw [hrep, hdivmod]
    simp only [Int.cast_natCast]
    field_simp [hq'R]
    ring
  · refine ⟨((m / q' : ℕ) : ℤ) + 1, ?_⟩
    have hrep : multUnitRep Λ q w = ((m % q' : ℕ) : ℤ) - (q' : ℤ) := by
      change (if 2 * (m % q') ≤ q' then ((m % q' : ℕ) : ℤ) else ((m % q' : ℕ) : ℤ) - (q' : ℤ)) = _
      split_ifs; rfl
    rw [hrep, hdivmod]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    field_simp [hq'R]
    ring

theorem peak_mult_unit_le {Λ q : ℕ} [NeZero q] {D K x : ℝ} (hΛ : 1 ≤ Λ)
    (hD : 0 < D) (hK : 1 ≤ K) (hqK : 4 * K * (Λ : ℝ) ≤ (q : ℝ)) (hx : |x| ≤ K / (q : ℝ))
    {w : (ZMod q)ˣ} (hr : 2 * K * ((Λ / Nat.gcd Λ q : ℕ) : ℝ) < |(multUnitRep Λ q w : ℝ)|) :
    R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ≤
      min 1 (2 * ((q / Nat.gcd Λ q : ℕ) : ℝ) / (D * |(multUnitRep Λ q w : ℝ)|)) := by
  set g := Nat.gcd Λ q
  set Λ' := Λ / g
  set q' := q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hΛ'_pos : 0 < Λ' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left Λ q)) hg_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  have hgΛ : (Λ : ℝ) = (g : ℝ) * (Λ' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left Λ q)).symm
  have hgq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right Λ q)).symm
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (show 0 < Λ by omega)
  obtain ⟨k, hk⟩ := shift_mult_sub_div (Λ := Λ) w
  have hshift :
      (Λ : ℝ) * (x - R15Gram.shift q w) =
        ((Λ : ℝ) * x - (multUnitRep Λ q w : ℝ) / (q' : ℝ)) + ((-k : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hshift, peak_periodic_int]
  set t : ℝ := (Λ : ℝ) * x
  set r : ℝ := (multUnitRep Λ q w : ℝ)
  have hq'K : 4 * K * (Λ' : ℝ) ≤ (q' : ℝ) := by
    have hmul : (g : ℝ) * (4 * K * (Λ' : ℝ)) ≤ (g : ℝ) * (q' : ℝ) := by
      have e1 : (g : ℝ) * (4 * K * (Λ' : ℝ)) = 4 * K * (Λ : ℝ) := by rw [hgΛ]; ring
      rw [e1, ← hgq]
      exact hqK
    exact le_of_mul_le_mul_left hmul hgR
  have ht_le : |t| ≤ K * (Λ' : ℝ) / (q' : ℝ) := by
    unfold t
    rw [abs_mul, abs_of_pos hΛR]
    have h1 := mul_le_mul_of_nonneg_left hx hΛR.le
    refine h1.trans_eq ?_
    rw [hgΛ, hgq]
    field_simp [hgR.ne', hq'R.ne']
  have hr_pos : 0 < |r| := by
    have hΛ'nn : (0 : ℝ) ≤ (Λ' : ℝ) := by positivity
    nlinarith
  have hr_half : |r| ≤ (q' : ℝ) / 2 := abs_multUnitRep_le_half w
  set δ : ℝ := |r| / (2 * (q' : ℝ))
  have hδ : 0 < δ := by positivity
  have hbound : R15.peak D (t - r / (q' : ℝ)) ≤ min 1 ((D * δ)⁻¹) := by
    refine peak_le_of_dist_lower hD hδ fun m => ?_
    by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, sub_zero]
      have htri : |r / (q' : ℝ)| - |t| ≤ |t - r / (q' : ℝ)| := by
        rw [abs_sub_comm t (r / (q' : ℝ))]
        exact abs_sub_abs_le_abs_sub (r / (q' : ℝ)) t
      rw [abs_div, abs_of_pos hq'R] at htri
      have ht_half : K * (Λ' : ℝ) / (q' : ℝ) ≤ |r| / (2 * (q' : ℝ)) := by
        rw [div_le_div_iff₀ hq'R (by positivity)]
        nlinarith
      unfold δ
      have hdiff : |r| / (q' : ℝ) - |r| / (2 * (q' : ℝ)) = |r| / (2 * (q' : ℝ)) := by ring
      linarith
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hm
      have hθ : |t - r / (q' : ℝ)| ≤ 3 / 4 := by
        have h1 : |t - r / (q' : ℝ)| ≤ |t| + |r| / (q' : ℝ) := by
          have := abs_sub t (r / (q' : ℝ))
          rwa [abs_div, abs_of_pos hq'R] at this
        have h2 : K * (Λ' : ℝ) / (q' : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hq'R]
          linarith only [hq'K]
        have h3 : |r| / (q' : ℝ) ≤ 1 / 2 := (div_le_iff₀ hq'R).mpr (by linarith)
        linarith
      have htri : |(m : ℝ)| - |t - r / (q' : ℝ)| ≤ |t - r / (q' : ℝ) - (m : ℝ)| := by
        rw [abs_sub_comm (t - r / (q' : ℝ)) (m : ℝ)]
        exact abs_sub_abs_le_abs_sub (m : ℝ) (t - r / (q' : ℝ))
      have hδ4 : δ ≤ 1 / 4 := by
        unfold δ
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
  refine hbound.trans_eq ?_
  congr 1
  unfold δ
  field_simp [hD.ne', hq'R.ne', hr_pos.ne']

theorem peak_mult_unit_inv_le {Λ q : ℕ} [NeZero q] {D K x' : ℝ} (hΛ : 1 ≤ Λ)
    (hD : 0 < D) (hK : 1 ≤ K) (hqK : 4 * K * (Λ : ℝ) ≤ (q : ℝ)) (hx' : |x'| ≤ K / (q : ℝ))
    {w : (ZMod q)ˣ} (hr : 2 * K * ((Λ / Nat.gcd Λ q : ℕ) : ℝ) < |(multUnitRep Λ q w⁻¹ : ℝ)|) :
    R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x')) ≤
      min 1 (2 * ((q / Nat.gcd Λ q : ℕ) : ℝ) / (D * |(multUnitRep Λ q w⁻¹ : ℝ)|)) := by
  have heq : (Λ : ℝ) * (R15Gram.shift q w⁻¹ - x') = -((Λ : ℝ) * (x' - R15Gram.shift q w⁻¹)) := by
    ring
  rw [heq, R15.peak_neg_eq]
  exact peak_mult_unit_le hΛ hD hK hqK hx' hr

/-! ### 3. Hyperbolic dyadic shell cardinality and separated `costAt` bound -/

theorem dyadic_mult_shell_card {Λ q τ : ℕ} [NeZero q] {K : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) (i j : ℕ) :
    let g := Nat.gcd Λ q
    let Λ' := Λ / g
    let q' := q / g
    let U := (Finset.univ : Finset (ZMod q)ˣ).filter (fun w =>
      2 * K * (Λ' : ℝ) < |(multUnitRep Λ q w : ℝ)| ∧
      2 * K * (Λ' : ℝ) < |(multUnitRep Λ q w⁻¹ : ℝ)| ∧
      2 ^ i ≤ (multUnitRep Λ q w).natAbs ∧ (multUnitRep Λ q w).natAbs < 2 ^ (i + 1) ∧
      2 ^ j ≤ (multUnitRep Λ q w⁻¹).natAbs ∧ (multUnitRep Λ q w⁻¹).natAbs < 2 ^ (j + 1))
    (U.card : ℝ) ≤ 32 * (τ : ℝ) * (q : ℝ) / (q' : ℝ) ^ 2 * (2 : ℝ) ^ i * (2 : ℝ) ^ j := by
  intro g Λ' q' U
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hΛ'_pos : 0 < Λ' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left Λ q)) hg_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hgq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right Λ q)
  have hq'_le_q : q' ≤ q := Nat.div_le_self q g
  rcases U.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hq'_le : (q' : ℝ) ≤ 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j := by
    have hf₀ := (Finset.mem_filter.mp hw₀).2
    have h1 : 2 * Λ' < (multUnitRep Λ q w₀).natAbs := by
      have hR : 2 * (Λ' : ℝ) < ((multUnitRep Λ q w₀).natAbs : ℝ) := by
        rw [natAbs_cast_real]
        have hΛ'nn : (0 : ℝ) ≤ (Λ' : ℝ) := by positivity
        nlinarith [hf₀.1]
      exact_mod_cast hR
    have h2 : 2 * Λ' < (multUnitRep Λ q w₀⁻¹).natAbs := by
      have hR : 2 * (Λ' : ℝ) < ((multUnitRep Λ q w₀⁻¹).natAbs : ℝ) := by
        rw [natAbs_cast_real]
        have hΛ'nn : (0 : ℝ) ≤ (Λ' : ℝ) := by positivity
        nlinarith [hf₀.2.1]
      exact_mod_cast hR
    have hprod_gt : 4 * Λ' ^ 2 < (multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹).natAbs := by
      rw [Int.natAbs_mul]
      have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      calc
        4 * Λ' ^ 2 = (2 * Λ') * (2 * Λ') := by ring
        _ < (multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs := hmul
    have hne : multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ - (Λ' : ℤ) ^ 2 ≠ 0 := by
      intro heq
      have hEq : multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ = (Λ' : ℤ) ^ 2 := sub_eq_zero.mp heq
      rw [hEq, Int.natAbs_pow, Int.natAbs_natCast] at hprod_gt
      have hΛ2pos : 0 < Λ' ^ 2 := Nat.pow_pos hΛ'_pos
      omega
    have hdvd : (q' : ℤ) ∣ multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ - (Λ' : ℤ) ^ 2 :=
      Int.modEq_iff_dvd.mp (multUnitRep_mul_inv_modEq w₀).symm
    have hq'_dvd : q' ∣ (multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ - (Λ' : ℤ) ^ 2).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hq'_le_sub : q' ≤ (multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ - (Λ' : ℤ) ^ 2).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hq'_dvd
    have hsub_le :
        (multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ - (Λ' : ℤ) ^ 2).natAbs ≤
          (multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs + Λ' ^ 2 := by
      have habs :
          |multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹ - (Λ' : ℤ) ^ 2| ≤
            |multUnitRep Λ q w₀ * multUnitRep Λ q w₀⁻¹| + |(Λ' : ℤ) ^ 2| :=
        abs_sub _ _
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_mul,
        abs_of_nonneg (sq_nonneg (Λ' : ℤ))] at habs
      exact_mod_cast habs
    have hprod_lt : (multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs < 4 * 2 ^ i * 2 ^ j := by
      have a1 : (multUnitRep Λ q w₀).natAbs < 2 * 2 ^ i := by
        simpa [pow_succ, mul_comm] using hf₀.2.2.2.1
      have a2 : (multUnitRep Λ q w₀⁻¹).natAbs < 2 * 2 ^ j := by
        simpa [pow_succ, mul_comm] using hf₀.2.2.2.2.2
      calc
        (multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs < (2 * 2 ^ i) * (2 * 2 ^ j) :=
          Nat.mul_lt_mul_of_lt_of_lt a1 a2
        _ = 4 * 2 ^ i * 2 ^ j := by ring
    have hΛ2_le : Λ' ^ 2 ≤ (multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs := by
      rw [Int.natAbs_mul] at hprod_gt
      omega
    have hq'_nat : q' ≤ 8 * 2 ^ i * 2 ^ j := by
      have hsum : q' ≤ (multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs + Λ' ^ 2 :=
        hq'_le_sub.trans hsub_le
      have h2x : q' ≤ 2 * ((multUnitRep Λ q w₀).natAbs * (multUnitRep Λ q w₀⁻¹).natAbs) := by
        linarith
      linarith
    exact_mod_cast hq'_nat
  let S : Finset (ℤ × ℤ) := U.image (fun w => (multUnitRep Λ q w, multUnitRep Λ q w⁻¹))
  have hU_le_gS : U.card ≤ g * S.card := by
    have hfib :
        U.card = ∑ p ∈ S, (U.filter (fun w => (multUnitRep Λ q w, multUnitRep Λ q w⁻¹) = p)).card := by
      rw [Finset.card_eq_sum_ones]
      have hs := Finset.sum_fiberwise_of_maps_to (s := U) (t := S)
        (g := fun w => (multUnitRep Λ q w, multUnitRep Λ q w⁻¹)) (f := fun _ => 1)
        (fun w hw => Finset.mem_image_of_mem _ hw)
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hs.symm
    rw [hfib]
    refine (Finset.sum_le_card_nsmul S _ g fun p _ => ?_).trans ?_
    · refine (Finset.card_le_card ?_).trans (card_multUnitRep_fiber_le (Λ := Λ) (q := q) p.1)
      intro w hw
      have hpeq := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.ext_iff.mp hpeq).1⟩
    · rw [smul_eq_mul, mul_comm]
  have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hhyp : S.card ≤ (((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ)).toNat + 1) * (2 * τ) := by
    refine hyperbola_card S (M := (q' : ℤ)) (N := 8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) (A := (Λ' : ℤ) ^ 2)
      (by exact_mod_cast hq'_pos) (by positivity) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hf := (Finset.mem_filter.mp hw).2
      have h1 : (multUnitRep Λ q w).natAbs ≠ 0 := (lt_of_lt_of_le h2i_pos hf.2.2.1).ne'
      have h2 : (multUnitRep Λ q w⁻¹).natAbs ≠ 0 := (lt_of_lt_of_le h2j_pos hf.2.2.2.2.1).ne'
      exact mul_ne_zero (Int.natAbs_ne_zero.mp h1) (Int.natAbs_ne_zero.mp h2)
    · intro p hp
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
      exact multUnitRep_mul_inv_modEq w
    · intro p hp p' hp'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp'
      have hbd (w : (ZMod q)ˣ) (hw : w ∈ U) :
          |multUnitRep Λ q w * multUnitRep Λ q w⁻¹| ≤ 4 * (2 : ℤ) ^ i * (2 : ℤ) ^ j := by
        have hf := (Finset.mem_filter.mp hw).2
        have a1 : (multUnitRep Λ q w).natAbs ≤ 2 * 2 ^ i := by
          have := hf.2.2.2.1; rw [pow_succ, mul_comm] at this; exact this.le
        have a2 : (multUnitRep Λ q w⁻¹).natAbs ≤ 2 * 2 ^ j := by
          have := hf.2.2.2.2.2; rw [pow_succ, mul_comm] at this; exact this.le
        have hmul : (multUnitRep Λ q w * multUnitRep Λ q w⁻¹).natAbs ≤ 4 * 2 ^ i * 2 ^ j := by
          rw [Int.natAbs_mul]
          calc
            (multUnitRep Λ q w).natAbs * (multUnitRep Λ q w⁻¹).natAbs ≤ (2 * 2 ^ i) * (2 * 2 ^ j) :=
              Nat.mul_le_mul a1 a2
            _ = 4 * 2 ^ i * 2 ^ j := by ring
        rw [← Int.natCast_natAbs]
        exact_mod_cast hmul
      exact (abs_sub _ _).trans (by linarith [hbd u hu, hbd v hv])
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hf := (Finset.mem_filter.mp hw).2
      have h1 : 0 < (multUnitRep Λ q w).natAbs := lt_of_lt_of_le h2i_pos hf.2.2.1
      have h2 : 0 < (multUnitRep Λ q w⁻¹).natAbs := lt_of_lt_of_le h2j_pos hf.2.2.2.2.1
      have hpos : 0 < (multUnitRep Λ q w * multUnitRep Λ q w⁻¹).natAbs := by
        rw [Int.natAbs_mul]; exact Nat.mul_pos h1 h2
      have hle_q2 : (multUnitRep Λ q w * multUnitRep Λ q w⁻¹).natAbs ≤ q ^ 2 := by
        have b1 : (multUnitRep Λ q w).natAbs ≤ q := by
          have h := two_mul_abs_multUnitRep_le (Λ := Λ) w
          rw [← Int.natCast_natAbs] at h
          change 2 * ((multUnitRep Λ q w).natAbs : ℤ) ≤ (q' : ℤ) at h
          have : (multUnitRep Λ q w).natAbs ≤ q' := by omega
          exact this.trans hq'_le_q
        have b2 : (multUnitRep Λ q w⁻¹).natAbs ≤ q := by
          have h := two_mul_abs_multUnitRep_le (Λ := Λ) w⁻¹
          rw [← Int.natCast_natAbs] at h
          change 2 * ((multUnitRep Λ q w⁻¹).natAbs : ℤ) ≤ (q' : ℤ) at h
          have : (multUnitRep Λ q w⁻¹).natAbs ≤ q' := by omega
          exact this.trans hq'_le_q
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul b1 b2
      exact hτ _ hpos hle_q2
  have hS_le : (S.card : ℝ) ≤ 32 * (τ : ℝ) * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q' : ℝ) := by
    have hcast : (S.card : ℝ) ≤
        ((((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ)).toNat : ℝ) + 1) * (2 * (τ : ℝ)) := by
      exact_mod_cast hhyp
    have hdiv_le : (((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ)).toNat : ℝ) ≤
        8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q' : ℝ) := by
      have hnn : 0 ≤ (8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ) := by positivity
      rw [le_div_iff₀ hq'R]
      have hmul : ((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ)) * (q' : ℤ) ≤
          8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j := Int.ediv_mul_le _ (by exact_mod_cast hq'_pos.ne')
      have heq : ((((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ)).toNat : ℤ)) =
          (8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q' : ℤ) := Int.toNat_of_nonneg hnn
      exact_mod_cast (heq ▸ hmul)
    have hone_le : (1 : ℝ) ≤ 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q' : ℝ) :=
      (one_le_div hq'R).mpr hq'_le
    calc
      (S.card : ℝ) ≤ (8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q' : ℝ) + 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q' : ℝ)) *
          (2 * (τ : ℝ)) := by
        refine hcast.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        linarith
      _ = 32 * (τ : ℝ) * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q' : ℝ) := by ring
  have hUR : (U.card : ℝ) ≤ (g : ℝ) * (S.card : ℝ) := by exact_mod_cast hU_le_gS
  refine hUR.trans ((mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg g)).trans_eq ?_)
  have hgqR : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hgq
  field_simp [hq'R.ne']
  rw [← hgqR]
  ring

private theorem mixedKernel_mult_support_and_bound {s : ℍ → ℂ} {a b K Z D y x : ℝ}
    {Λ q : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a)
    (hs : MultPeakBound s a b Z D Λ) (hy : y ∈ Set.Icc a b) (w : (ZMod q)ˣ)
    (hpos : 0 < R15Gram.mixedKernel s s q w y x) :
    let Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    y / Δ ∈ Set.Icc a b ∧ |x| ≤ K / (q : ℝ) ∧ |x / Δ| ≤ K / (q : ℝ) ∧
    R15Gram.mixedKernel s s q w y x ≤
      y * K * Z ^ 2 * R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ^ 2 *
        R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x / Δ)) ^ 2 := by
  intro Δ
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hΔpos : 0 < Δ := by unfold Δ; positivity
  have hyΔ : y / Δ ∈ Set.Icc a b := by
    by_contra hne
    have h0 := hs.supp (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))
      (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
    change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ at hpos
    simp [h0] at hpos
  have hret := R15.return_of_band ha hqpos hK hba hy hyΔ
  have hx : |x| ≤ K / (q : ℝ) := by
    have h1 := hret.hx
    rw [abs_mul, abs_of_pos hqpos] at h1
    exact (le_div_iff₀' hqpos).mpr h1
  have hx' : |x / Δ| ≤ K / (q : ℝ) := by
    have h1 := hret.ht
    rw [abs_mul, abs_of_pos hqpos] at h1
    exact (le_div_iff₀' hqpos).mpr h1
  have hΔ_inv : Δ⁻¹ ≤ K ^ 2 := by
    have h1 : y / Δ ≤ K ^ 2 * y := hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg K)))
    rw [div_eq_mul_inv] at h1
    have h2 : y * Δ⁻¹ ≤ y * K ^ 2 := by linarith
    exact le_of_mul_le_mul_left h2 hypos
  have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * K := by
    rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hypos.le
    rw [← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
  have h1 := hs.pointwise (x - R15Gram.shift q w) y hy
  have h2 := hs.pointwise (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ) hyΔ
  refine ⟨hyΔ, hx, hx', ?_⟩
  change ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ *
      ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤ _
  have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  refine hm.trans ?_
  calc
    Real.sqrt y * Z * R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ^ 2 *
        (Real.sqrt (y / Δ) * Z * R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x / Δ)) ^ 2)
        = (Real.sqrt y * Real.sqrt (y / Δ)) *
            (Z ^ 2 * R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ^ 2 *
              R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x / Δ)) ^ 2) := by ring
    _ ≤ (y * K) *
            (Z ^ 2 * R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ^ 2 *
              R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x / Δ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hsqrt_prod (by positivity)
    _ = _ := by ring

private theorem single_unit_integral_mult_trivial {s : ℍ → ℂ} {a b K Z D y : ℝ}
    {Λ q : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a)
    (hs : MultPeakBound s a b Z D Λ) (hy : y ∈ Set.Icc a b) (w : (ZMod q)ˣ) :
    (∫ x, R15Gram.mixedKernel s s q w y x) ≤ y * K * Z ^ 2 * (2 * K / (q : ℝ)) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let g : ℝ → ℝ := (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))).indicator (fun _ => y * K * Z ^ 2)
  have hint_g : Integrable g :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hint_k : Integrable (R15Gram.mixedKernel s s q w y) :=
    R15Gram.mixed_integrable ha hs.cont hs.cont hs.supp hs.supp w hypos
  have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, g x := by
    refine integral_mono hint_k hint_g fun x => ?_
    by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
    · obtain ⟨_, hx, _, hbd⟩ := mixedKernel_mult_support_and_bound ha hK hba hs hy w hpos
      have hxI : x ∈ Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ)) := abs_le.mp hx
      unfold g
      rw [Set.indicator_of_mem hxI]
      have hp1 : R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)
      have hp2 : R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)))) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)
      exact hbd.trans ((mul_le_of_le_one_right (by positivity) hp2).trans
        (mul_le_of_le_one_right (by positivity) hp1))
    · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => by positivity) _)
  refine hmono.trans ?_
  have hKq_nn : 0 ≤ K / (q : ℝ) := by positivity
  unfold g
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith)]
  ring_nf
  exact le_rfl

private theorem small_mult_units_card {Λ q : ℕ} [NeZero q] {K : ℝ} (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) :
    let Λ' := Λ / Nat.gcd Λ q
    (((Finset.univ : Finset (ZMod q)ˣ).filter
      (fun w => |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
        |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ))).card : ℝ) ≤
      10 * K * (Λ : ℝ) := by
  intro Λ'
  set g := Nat.gcd Λ q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hΛ'_pos : 0 < Λ' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left Λ q)) hg_pos
  have hgΛ : g * Λ' = Λ := Nat.mul_div_cancel' (Nat.gcd_dvd_left Λ q)
  let S₁ := (Finset.univ : Finset (ZMod q)ˣ).filter
    (fun w => |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ))
  let S₂ := (Finset.univ : Finset (ZMod q)ˣ).filter
    (fun w => |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ))
  have hsub :
      (Finset.univ : Finset (ZMod q)ˣ).filter
        (fun w => |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
          |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ)) ⊆ S₁ ∪ S₂ := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hS₁ : (S₁.card : ℝ) ≤ 5 * K * (Λ : ℝ) := by
    set B : ℤ := ⌊2 * K * (Λ' : ℝ)⌋
    have hB_nn : 0 ≤ B := Int.floor_nonneg.mpr (by positivity)
    have hfib :
        S₁.card = ∑ a ∈ Finset.Icc (-B) B, (S₁.filter (fun w => multUnitRep Λ q w = a)).card := by
      rw [Finset.card_eq_sum_ones]
      have hs := Finset.sum_fiberwise_of_maps_to (s := S₁) (t := Finset.Icc (-B) B)
        (g := multUnitRep Λ q) (f := fun _ => 1) fun w hw => by
        have hle : |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) := (Finset.mem_filter.mp hw).2
        rw [← Int.cast_abs] at hle
        exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr hle))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hs.symm
    have hcard_nat : S₁.card ≤ (Finset.Icc (-B) B).card * g := by
      rw [hfib]
      refine (Finset.sum_le_card_nsmul (Finset.Icc (-B) B) _ g fun a _ => ?_).trans_eq (by rw [smul_eq_mul])
      refine (Finset.card_le_card ?_).trans (card_multUnitRep_fiber_le (Λ := Λ) (q := q) a)
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    have hIcc : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
      have : (Finset.Icc (-B) B).card = (2 * B + 1).toNat := by
        rw [Int.card_Icc]; omega
      rw [this]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 2 * B + 1)
    have hBf : (B : ℝ) ≤ 2 * K * (Λ' : ℝ) := Int.floor_le (2 * K * (Λ' : ℝ))
    have hΛ'1 : (1 : ℝ) ≤ (Λ' : ℝ) := by exact_mod_cast hΛ'_pos
    have hB1 : 2 * (B : ℝ) + 1 ≤ 5 * K * (Λ' : ℝ) := by nlinarith
    have hcast : (S₁.card : ℝ) ≤ ((Finset.Icc (-B) B).card : ℝ) * (g : ℝ) := by
      exact_mod_cast hcard_nat
    refine hcast.trans ?_
    rw [hIcc]
    refine (mul_le_mul_of_nonneg_right hB1 (Nat.cast_nonneg g)).trans_eq ?_
    have hgΛR : (g : ℝ) * (Λ' : ℝ) = (Λ : ℝ) := by exact_mod_cast hgΛ
    rw [← hgΛR]
    ring
  have hS₂ : S₂.card = S₁.card := by
    refine Finset.card_bij (fun w _ => w⁻¹) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro u _ v _ huv
      exact inv_injective huv
    · intro v hv
      refine ⟨v⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_inv v⟩
      simpa using (Finset.mem_filter.mp hv).2
  have hunion : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S₁ S₂
  have hc :
      (((Finset.univ : Finset (ZMod q)ˣ).filter
        (fun w => |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
          |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ))).card : ℝ) ≤
        ((S₁ ∪ S₂).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [hS₂] at hunion
  linarith

private theorem sum_product_factor_mult (c : ℝ) (L : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ Finset.range L ×ˢ Finset.range L, c * f p.1 * f p.2) =
      c * (∑ i ∈ Finset.range L, f i) * (∑ j ∈ Finset.range L, f j) := by
  rw [Finset.sum_product]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem fiber_sum_bigU_mult_le {s : ℍ → ℂ} {a b K Z D y : ℝ}
    {Λ q τ : ℕ} [NeZero q] (hΛ : 1 ≤ Λ) (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a)
    (hD : 1 ≤ D) (hqK : 4 * K * (Λ : ℝ) ≤ (q : ℝ)) (hs : MultPeakBound s a b Z D Λ)
    (hy : y ∈ Set.Icc a b) (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) :
    let Λ' := Λ / Nat.gcd Λ q
    (∑ w ∈ (Finset.univ : Finset (ZMod q)ˣ).filter
        (fun w => ¬ (|(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
          |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ))),
      ∫ x, R15Gram.mixedKernel s s q w y x) ≤
      y * K * Z ^ 2 * (4096 * K * (τ : ℝ) / D ^ 2) := by
  intro Λ'
  set g := Nat.gcd Λ q
  set q' := q / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Λ (NeZero.pos q)
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.gcd_dvd_right Λ q)) hg_pos
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hDpos : 0 < D := by linarith
  let BigU := (Finset.univ : Finset (ZMod q)ˣ).filter
    (fun w => ¬ (|(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
      |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ)))
  set L : ℕ := Nat.log 2 q' + 1
  let Shell (p : ℕ × ℕ) : Finset (ZMod q)ˣ :=
    (Finset.univ : Finset (ZMod q)ˣ).filter (fun w =>
      2 * K * (Λ' : ℝ) < |(multUnitRep Λ q w : ℝ)| ∧
      2 * K * (Λ' : ℝ) < |(multUnitRep Λ q w⁻¹ : ℝ)| ∧
      2 ^ p.1 ≤ (multUnitRep Λ q w).natAbs ∧ (multUnitRep Λ q w).natAbs < 2 ^ (p.1 + 1) ∧
      2 ^ p.2 ≤ (multUnitRep Λ q w⁻¹).natAbs ∧ (multUnitRep Λ q w⁻¹).natAbs < 2 ^ (p.2 + 1))
  have hcov : BigU ⊆ (Finset.range L ×ˢ Finset.range L).biUnion Shell := by
    intro w hw
    have hnot := (Finset.mem_filter.mp hw).2
    rw [not_or, not_le, not_le] at hnot
    have hΛ'nn : (0 : ℝ) ≤ (Λ' : ℝ) := by positivity
    have h1pos : 0 < (multUnitRep Λ q w).natAbs := by
      have : (0 : ℝ) < ((multUnitRep Λ q w).natAbs : ℝ) := by
        rw [natAbs_cast_real]; nlinarith [hnot.1]
      exact_mod_cast this
    have h2pos : 0 < (multUnitRep Λ q w⁻¹).natAbs := by
      have : (0 : ℝ) < ((multUnitRep Λ q w⁻¹).natAbs : ℝ) := by
        rw [natAbs_cast_real]; nlinarith [hnot.2]
      exact_mod_cast this
    have h1le : (multUnitRep Λ q w).natAbs ≤ q' := by
      have h := two_mul_abs_multUnitRep_le (Λ := Λ) w
      rw [← Int.natCast_natAbs] at h
      change 2 * ((multUnitRep Λ q w).natAbs : ℤ) ≤ (q' : ℤ) at h
      omega
    have h2le : (multUnitRep Λ q w⁻¹).natAbs ≤ q' := by
      have h := two_mul_abs_multUnitRep_le (Λ := Λ) w⁻¹
      rw [← Int.natCast_natAbs] at h
      change 2 * ((multUnitRep Λ q w⁻¹).natAbs : ℤ) ≤ (q' : ℤ) at h
      omega
    set i := Nat.log 2 (multUnitRep Λ q w).natAbs
    set j := Nat.log 2 (multUnitRep Λ q w⁻¹).natAbs
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) h1le))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) h2le))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1, hnot.2,
        Nat.pow_log_le_self 2 h1pos.ne', Nat.lt_pow_succ_log_self (by decide) _,
        Nat.pow_log_le_self 2 h2pos.ne', Nat.lt_pow_succ_log_self (by decide) _⟩
  have hdisj :
      (↑(Finset.range L ×ˢ Finset.range L) : Set (ℕ × ℕ)).PairwiseDisjoint Shell := by
    intro p _ p' _ hne
    refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
    have hp := (Finset.mem_filter.mp hw).2
    have hp' := (Finset.mem_filter.mp hw').2
    have heq1 : p.1 = p'.1 := by
      by_contra h1
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have : 2 ^ (p.1 + 1) ≤ 2 ^ p'.1 := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have : 2 ^ (p'.1 + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by decide) hgt
        omega
    have heq2 : p.2 = p'.2 := by
      by_contra h2
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have : 2 ^ (p.2 + 1) ≤ 2 ^ p'.2 := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have : 2 ^ (p'.2 + 1) ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by decide) hgt
        omega
    exact Prod.ext heq1 heq2
  have hsum_shells :
      (∑ w ∈ BigU, ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        ∑ p ∈ Finset.range L ×ˢ Finset.range L,
          ∑ w ∈ Shell p, ∫ x, R15Gram.mixedKernel s s q w y x := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov
      (fun w _ _ => integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hunit_shell (p : ℕ × ℕ) (w : (ZMod q)ˣ) (hw : w ∈ Shell p) :
      (∫ x, R15Gram.mixedKernel s s q w y x) ≤
        y * K * Z ^ 2 * (2 * K / (q : ℝ)) *
          (min 1 (2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.1))) ^ 2 *
          (min 1 (2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.2))) ^ 2 := by
    have hf := (Finset.mem_filter.mp hw).2
    set C := y * K * Z ^ 2 *
      (min 1 (2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.1))) ^ 2 *
      (min 1 (2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.2))) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let f_ind : ℝ → ℝ := (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))).indicator (fun _ => C)
    have hint_g : Integrable f_ind :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hint_k : Integrable (R15Gram.mixedKernel s s q w y) :=
      R15Gram.mixed_integrable ha hs.cont hs.cont hs.supp hs.supp w hypos
    have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, f_ind x := by
      refine integral_mono hint_k hint_g fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
      · obtain ⟨_, hx, hx', hbd⟩ := mixedKernel_mult_support_and_bound ha hK hba hs hy w hpos
        have hxI : x ∈ Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ)) := abs_le.mp hx
        unfold f_ind
        rw [Set.indicator_of_mem hxI]
        have hp1 : R15.peak D ((Λ : ℝ) * (x - R15Gram.shift q w)) ≤
            min 1 (2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.1)) := by
          refine (peak_mult_unit_le hΛ hDpos hK hqK hx hf.1).trans (min_le_min le_rfl ?_)
          have hge : (2 : ℝ) ^ p.1 ≤ |(multUnitRep Λ q w : ℝ)| := by
            rw [← natAbs_cast_real]; exact_mod_cast hf.2.2.1
          gcongr
        have hp2 : R15.peak D ((Λ : ℝ) * (R15Gram.shift q w⁻¹ - x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)))) ≤
            min 1 (2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.2)) := by
          refine (peak_mult_unit_inv_le hΛ hDpos hK hqK hx' hf.2.1).trans (min_le_min le_rfl ?_)
          have hge : (2 : ℝ) ^ p.2 ≤ |(multUnitRep Λ q w⁻¹ : ℝ)| := by
            rw [← natAbs_cast_real]; exact_mod_cast hf.2.2.2.2.1
          gcongr
        have hp1_sq := pow_le_pow_left₀ (R15.peak_pos _ _).le hp1 2
        have hp2_sq := pow_le_pow_left₀ (R15.peak_pos _ _).le hp2 2
        refine hbd.trans ?_
        unfold C
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp1_sq (by positivity)) hp2_sq
          (sq_nonneg _) (by positivity)
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hC_nn) _)
    refine hmono.trans ?_
    have hKq_nn : 0 ≤ K / (q : ℝ) := by positivity
    unfold f_ind
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    unfold C
    ring_nf
    exact le_rfl
  let F (k : ℕ) : ℝ := (2 : ℝ) ^ k * (min 1 ((2 * (q' : ℝ) / D) / (2 : ℝ) ^ k)) ^ 2
  have hstep :
      (∑ p ∈ Finset.range L ×ˢ Finset.range L,
        ∑ w ∈ Shell p, ∫ x, R15Gram.mixedKernel s s q w y x) ≤
      ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        (y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q' : ℝ) ^ 2)) * F p.1 * F p.2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine (Finset.sum_le_sum fun w hw => hunit_shell p w hw).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard :
        ((Shell p).card : ℝ) ≤
          32 * (τ : ℝ) * (q : ℝ) / (q' : ℝ) ^ 2 * (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2 :=
      dyadic_mult_shell_card hΛ hK hτ p.1 p.2
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    unfold F
    have hd1 : 2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.1) = (2 * (q' : ℝ) / D) / (2 : ℝ) ^ p.1 := by
      rw [div_div]
    have hd2 : 2 * (q' : ℝ) / (D * (2 : ℝ) ^ p.2) = (2 * (q' : ℝ) / D) / (2 : ℝ) ^ p.2 := by
      rw [div_div]
    rw [hd1, hd2]
    field_simp [hqpos.ne', hq'pos.ne']
    ring
  rw [sum_product_factor_mult] at hstep
  refine (hsum_shells.trans hstep).trans ?_
  have hαpos : 0 < 2 * (q' : ℝ) / D := by positivity
  have hdF : (∑ i ∈ Finset.range L, F i) ≤ 4 * (2 * (q' : ℝ) / D) := dyadic_min_sq_sum_le hαpos L
  have hFnn : 0 ≤ ∑ i ∈ Finset.range L, F i := Finset.sum_nonneg fun _ _ => by unfold F; positivity
  calc
    y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q' : ℝ) ^ 2) *
        (∑ i ∈ Finset.range L, F i) * (∑ j ∈ Finset.range L, F j)
        ≤ y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q' : ℝ) ^ 2) *
            (4 * (2 * (q' : ℝ) / D)) * (4 * (2 * (q' : ℝ) / D)) := by gcongr
    _ = y * K * Z ^ 2 * (4096 * K * (τ : ℝ) / D ^ 2) := by
        field_simp [hq'pos.ne', hDpos.ne']
        ring

private theorem fiber_sum_mixedKernel_mult_le {s : ℍ → ℂ} {a b K Z D y : ℝ}
    {Λ q τ : ℕ} [NeZero q] (hΛ : 1 ≤ Λ) (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a)
    (hD : 1 ≤ D) (hs : MultPeakBound s a b Z D Λ) (hy : y ∈ Set.Icc a b)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) :
    (∑ w : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q w y x) ≤
      y * K * Z ^ 2 *
        (20 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (show 0 < Λ by omega)
  by_cases hqK : (q : ℝ) < 4 * K * (Λ : ℝ)
  · have hcard : (Fintype.card (ZMod q)ˣ : ℝ) ≤ (q : ℝ) := by
      have h1 : Fintype.card (ZMod q)ˣ ≤ Fintype.card (ZMod q) :=
        Fintype.card_le_of_injective (fun w : (ZMod q)ˣ => (w : ZMod q)) (fun _ _ h => Units.ext h)
      rw [ZMod.card q] at h1
      exact_mod_cast h1
    have hsum :
        (∑ w : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          (q : ℝ) * (y * K * Z ^ 2 * (2 * K / (q : ℝ))) := by
      refine (Finset.sum_le_sum fun w _ =>
        single_unit_integral_mult_trivial ha hK hba hs hy w).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine hsum.trans ?_
    have hsimp : (q : ℝ) * (y * K * Z ^ 2 * (2 * K / (q : ℝ))) = y * K * Z ^ 2 * (2 * K) := by
      field_simp [hqpos.ne']
    rw [hsimp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hratio : 1 ≤ 4 * K * (Λ : ℝ) * (q : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hqpos]
      exact hqK.le
    have h2K : 2 * K ≤ 8 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹ := by
      calc
        2 * K = 2 * K * 1 := by ring
        _ ≤ 2 * K * (4 * K * (Λ : ℝ) * (q : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 8 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹ := by ring
    have hnn1 : 0 ≤ K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹ := by positivity
    have hnn2 : 0 ≤ 4096 * K * (τ : ℝ) / D ^ 2 := by positivity
    linarith
  · push Not at hqK
    set Λ' := Λ / Nat.gcd Λ q
    let SmallU := (Finset.univ : Finset (ZMod q)ˣ).filter
      (fun w => |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
        |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : (ZMod q)ˣ => |(multUnitRep Λ q w : ℝ)| ≤ 2 * K * (Λ' : ℝ) ∨
        |(multUnitRep Λ q w⁻¹ : ℝ)| ≤ 2 * K * (Λ' : ℝ))]
    have hsub1 :
        (∑ w ∈ SmallU, ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          y * K * Z ^ 2 * (20 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹) := by
      refine (Finset.sum_le_sum fun w _ =>
        single_unit_integral_mult_trivial ha hK hba hs hy w).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (SmallU.card : ℝ) * (y * K * Z ^ 2 * (2 * K / (q : ℝ)))
            ≤ (10 * K * (Λ : ℝ)) * (y * K * Z ^ 2 * (2 * K / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right (small_mult_units_card hΛ hK) (by positivity)
        _ = y * K * Z ^ 2 * (20 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹) := by
          rw [div_eq_mul_inv]; ring
    have hsub2 := fiber_sum_bigU_mult_le hΛ ha hK hba hD hqK hs hy hτ
    linarith

/-- Separated `R15.costAt` bound for dilated peak-bounded packets. -/
theorem costAt_mult_peak_le {s : ℍ → ℂ} {a b K Z D : ℝ} {Λ q τ : ℕ} [NeZero q]
    (hΛ : 1 ≤ Λ) (ha : 0 < a) (hab : a ≤ b) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : MultPeakBound s a b Z D Λ)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) :
    R15.costAt s s a b q ≤
      Real.log (b / a) * K * Z ^ 2 *
        (20 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2) := by
  have hbpos : 0 < b := ha.trans_le hab
  set W : ℝ := K * Z ^ 2 * (20 * K ^ 2 * (Λ : ℝ) * (q : ℝ)⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2)
  have hf (w : (ZMod q)ˣ) := R15Gram.mixed_orbital_integrable ha hs.cont hs.cont hs.supp hs.supp w
  unfold R15.costAt
  rw [← integral_finsetSum _ (fun w _ => hf w)]
  have hint_inv : IntegrableOn (fun y : ℝ => W * y⁻¹) (Set.Icc a b) := by
    have hcont : ContinuousOn (fun y : ℝ => W * y⁻¹) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun y hy => (ha.trans_le hy.1).ne')
    exact hcont.integrableOn_Icc
  have hle :
      (∫ y in Set.Icc a b, ∑ w : (ZMod q)ˣ, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        ∫ y in Set.Icc a b, W * y⁻¹ := by
    refine integral_mono_ae (integrable_finsetSum _ (fun w _ => hf w)) hint_inv ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hypos : 0 < y := ha.trans_le hy.1
    rw [← Finset.mul_sum]
    have hfib : (∑ w : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q w y x) ≤ y * W := by
      have h := fiber_sum_mixedKernel_mult_le hΛ ha hK hba hD hs hy hτ
      exact h.trans_eq (by unfold W; ring)
    refine (mul_le_mul_of_nonneg_left hfib (by positivity)).trans_eq ?_
    field_simp [hypos.ne']
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  have hlog : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
    have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
        integral_Icc_eq_integral_Ioo]
    rw [h1]
    have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
    have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
      have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc a b) :=
        continuousOn_id.inv₀ fun y hy => by
          rw [Set.uIcc_of_le hab] at hy
          exact (ha.trans_le hy.1).ne'
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div hbpos.ne' ha.ne']
  rw [hlog]
  unfold W
  ring

/-- Single-level off-diagonal bound for any dilated peak-bounded packet `s`. -/
theorem off_mult_peak_le (N : ℕ) [NeZero N] {s : ℍ → ℂ} {a b K Z D : ℝ} {Λ τ : ℕ}
    (hΛ : 1 ≤ Λ) (ha : 0 < a) (hab : a ≤ b) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : MultPeakBound s a b Z D Λ)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / a⌋₊ ^ 2 → m.divisors.card ≤ τ) :
    R15.off N s s a b ≤
      Real.log (b / a) * K * Z ^ 2 * (N : ℝ)⁻¹ *
        (20 * K ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
          4096 * K * (τ : ℝ) / (a * D ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hZ := hs.hZ
  set M : ℕ := ⌊1 / (a * (N : ℝ))⌋₊
  have hq_le_a (q : R13Mass.EisensteinDenominator N) (hq : q ∈ R15Gram.moduli N a) :
      q.val ≤ ⌊1 / a⌋₊ := Nat.le_floor ((R15Gram.mem_moduli q).mp hq)
  unfold R15.off
  have hsum_cost :
      (∑ q ∈ R15Gram.moduli N a, R15.costAt s s a b q.val) ≤
        ∑ q ∈ R15Gram.moduli N a,
          Real.log (b / a) * K * Z ^ 2 *
            (20 * K ^ 2 * (Λ : ℝ) * (q.val : ℝ)⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hτq : ∀ m : ℕ, 0 < m → m ≤ q.val ^ 2 → m.divisors.card ≤ τ := fun m hm hmq =>
      hτ m hm (hmq.trans (Nat.pow_le_pow_left (hq_le_a q hq) 2))
    exact costAt_mult_peak_le hΛ ha hab hK hba hD hs hτq
  refine hsum_cost.trans ?_
  rw [← Finset.mul_sum]
  have hsum_inv :
      (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) ≤
        (N : ℝ)⁻¹ * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) := by
    let φ (q : R13Mass.EisensteinDenominator N) : ℕ := q.val / N
    have hq_eq (q : R13Mass.EisensteinDenominator N) : N * φ q = q.val :=
      Nat.mul_div_cancel' q.property.2
    have hinj : Set.InjOn φ (R15Gram.moduli N a : Set (R13Mass.EisensteinDenominator N)) := by
      intro q _ r _ hqr
      exact Subtype.ext (by rw [← hq_eq q, hqr, hq_eq r])
    have hsub : (R15Gram.moduli N a).image φ ⊆ Finset.Icc 1 M := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) (NeZero.pos N), ?_⟩
      apply Nat.le_floor
      rw [div_mul_eq_div_div, le_div_iff₀' hNpos, ← Nat.cast_mul, hq_eq]
      exact (R15Gram.mem_moduli q).mp hq
    have hrew :
        (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) =
          (N : ℝ)⁻¹ * ∑ k ∈ (R15Gram.moduli N a).image φ, (k : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_inv, ← Nat.cast_mul, hq_eq]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    refine (harmonic_sum_le M).trans ?_
    have hMf : (M : ℝ) ≤ 1 / (a * (N : ℝ)) := Nat.floor_le (by positivity)
    gcongr
  have hcard : ((R15Gram.moduli N a).card : ℝ) ≤ 1 / (a * (N : ℝ)) := by
    let φ (q : R13Mass.EisensteinDenominator N) : ℕ := q.val / N
    have hq_eq (q : R13Mass.EisensteinDenominator N) : N * φ q = q.val :=
      Nat.mul_div_cancel' q.property.2
    have hle : (R15Gram.moduli N a).card ≤ (Finset.Icc 1 M).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro q hq
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) (NeZero.pos N), ?_⟩
        apply Nat.le_floor
        rw [div_mul_eq_div_div, le_div_iff₀' hNpos, ← Nat.cast_mul, hq_eq]
        exact (R15Gram.mem_moduli q).mp hq
      · intro q _ r _ hqr
        exact Subtype.ext (by rw [← hq_eq q, hqr, hq_eq r])
    have hIcc : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
    rw [hIcc] at hle
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 :
      20 * K ^ 2 * (Λ : ℝ) * ∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹ +
        ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) / D ^ 2) ≤
      (N : ℝ)⁻¹ * (20 * K ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
        4096 * K * (τ : ℝ) / (a * D ^ 2)) := by
    calc
      20 * K ^ 2 * (Λ : ℝ) * ∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹ +
          ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) / D ^ 2)
          ≤ 20 * K ^ 2 * (Λ : ℝ) * ((N : ℝ)⁻¹ * (1 + Real.log (max 1 (1 / (a * (N : ℝ)))))) +
              (1 / (a * (N : ℝ))) * (4096 * K * (τ : ℝ) / D ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
          (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = (N : ℝ)⁻¹ * (20 * K ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
            4096 * K * (τ : ℝ) / (a * D ^ 2)) := by
        field_simp [hNpos.ne', ha.ne', (show D ≠ 0 by linarith)]
  calc
    Real.log (b / a) * K * Z ^ 2 *
        (20 * K ^ 2 * (Λ : ℝ) * ∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹ +
          ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) / D ^ 2))
        ≤ Real.log (b / a) * K * Z ^ 2 *
            ((N : ℝ)⁻¹ * (20 * K ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
              4096 * K * (τ : ℝ) / (a * D ^ 2))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-! ### 4. Single-level `positiveCost` and `weightedPrice` bounds for `multCoeff Λ W` -/

theorem positiveCost_mult_smooth_le (N : ℕ) [NeZero N] {W : ℝ → ℂ} {M K Y₁ U d : ℝ}
    {ε : ℤ} {Λ τ : ℕ}
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hK : 0 ≤ K) (hY₁ : 1 ≤ Y₁) (hU : |U| ≤ 4) (hε : |ε| = 1)
    (hd_lo : R15Spec.small / Y₁ ≤ d)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight (R15Spec.small / Y₁) ((Λ : ℝ) * M)⌋₊ ^ 2 →
      m.divisors.card ≤ τ) :
    let S := Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊
    let aY := lowHeight (R15Spec.small / Y₁) ((Λ : ℝ) * M)
    R15Spec.positiveCost N ε (R15Spec.profile U d) S (multCoeff Λ W) ≤
      54 * K ^ 2 * M +
        18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
          (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY)) := by
  intro S aY
  have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (show 0 < Λ by omega)
  have hMpos : 0 < M := by linarith
  have hΛMpos : 0 < (Λ : ℝ) * M := mul_pos hΛR hMpos
  have hYpos : 0 < Y₁ := by linarith
  have hsm := R15Spec.small_pos
  have hdY : 0 < R15Spec.small / Y₁ := div_pos hsm hYpos
  have hd : 0 < d := hdY.trans_le hd_lo
  obtain ⟨ha, hab, hlog⟩ := R15.broad_heights hd hΛMpos
  have haY_pos : 0 < aY := (R15.broad_heights hdY hΛMpos).1
  have haY_le : aY ≤ lowHeight d ((Λ : ℝ) * M) := by
    unfold aY lowHeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) (by positivity)
  have hinv_le : 1 / lowHeight d ((Λ : ℝ) * M) ≤ 1 / aY :=
    one_div_le_one_div_of_le haY_pos haY_le
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hpkt_eq := packet_multCoeff_eq_leftBand (ε := ε) (h := R15Spec.profile U d) hΛ hM hsupp
  have hpos_eq :
      R15Spec.positiveCost N ε (R15Spec.profile U d) S (multCoeff Λ W) =
        R15Spec.positiveCost N ε (R15Spec.profile U d) (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W) := by
    unfold R15Spec.positiveCost
    rw [hpkt_eq]
  rw [hpos_eq]
  have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand ((Λ : ℝ) * M))
      (lowHeight d ((Λ : ℝ) * M)) (2 * highHeight d ((Λ : ℝ) * M)) :=
    R15.broad_scaled U hd hΛMpos fun _ hm => (R15.mem_leftBand hΛMpos).mp hm
  have hps := R15.positive_single N hε0 ha hab (R15Spec.profile_smooth U hd).continuous hsc
    (R15Gram.profile_bound U d) (multCoeff Λ W)
  have hdiag : coeffSq (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W) ≤ 3 * M * K ^ 2 :=
    coeffSq_multCoeff_le hΛ hM (fun x => by simpa [iteratedDeriv_zero] using hderiv 0 (by decide) x)
  have hpeak : MultPeakBound
      (R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W))
      (lowHeight d ((Λ : ℝ) * M)) (2 * highHeight d ((Λ : ℝ) * M))
      (850 * hatC2 * K * M) M Λ := by
    rw [← hpkt_eq]
    exact smooth_mult_packet_peakBound hΛ hM hK hU hd hε hW hsupp hderiv
  have hτ_d : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight d ((Λ : ℝ) * M)⌋₊ ^ 2 → m.divisors.card ≤ τ :=
    fun m hm hmd => hτ m hm (hmd.trans (Nat.pow_le_pow_left (Nat.floor_mono hinv_le) 2))
  have hoff := off_mult_peak_le N hΛ ha hab one_le_heightK (two_highHeight_le_heightK_sq hd hΛMpos)
    hM hpeak hτ_d
  refine hps.trans (add_le_add ?_ ?_)
  · calc
      Real.log (2 * highHeight d ((Λ : ℝ) * M) / lowHeight d ((Λ : ℝ) * M)) *
          coeffSq (R15.leftBand ((Λ : ℝ) * M)) (multCoeff Λ W)
          ≤ 18 * (3 * M * K ^ 2) := mul_le_mul hlog hdiag (coeffSq_nonneg _ _) (by norm_num)
      _ = 54 * K ^ 2 * M := by ring
  · refine hoff.trans ?_
    have hKnn : 0 ≤ heightK := le_trans zero_le_one one_le_heightK
    have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hNinv_le : 1 / (lowHeight d ((Λ : ℝ) * M) * (N : ℝ)) ≤ 1 / aY := by
      calc
        1 / (lowHeight d ((Λ : ℝ) * M) * (N : ℝ)) = (1 / lowHeight d ((Λ : ℝ) * M)) / (N : ℝ) := by
          rw [div_mul_eq_div_div]
        _ ≤ 1 / lowHeight d ((Λ : ℝ) * M) := div_le_self (by positivity) hN1
        _ ≤ 1 / aY := hinv_le
    have hlog_le :
        Real.log (max 1 (1 / (lowHeight d ((Λ : ℝ) * M) * (N : ℝ)))) ≤ Real.log (max 1 (1 / aY)) :=
      Real.log_le_log (by positivity) (max_le_max le_rfl hNinv_le)
    have hinv_M2 : 1 / (lowHeight d ((Λ : ℝ) * M) * M ^ 2) ≤ (1 / aY) / M ^ 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right haY_le (sq_nonneg M))
    have hbrack :
        20 * heightK ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / (lowHeight d ((Λ : ℝ) * M) * (N : ℝ))))) +
            4096 * heightK * (τ : ℝ) / (lowHeight d ((Λ : ℝ) * M) * M ^ 2) ≤
          20 * heightK ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / aY))) +
            4096 * heightK * (τ : ℝ) * ((1 / aY) / M ^ 2) := by
      refine add_le_add ?_ ?_
      · gcongr
      · rw [div_eq_mul_inv (4096 * heightK * (τ : ℝ)), ← one_div]
        exact mul_le_mul_of_nonneg_left hinv_M2 (by positivity)
    calc
      Real.log (2 * highHeight d ((Λ : ℝ) * M) / lowHeight d ((Λ : ℝ) * M)) *
          heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ *
          (20 * heightK ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / (lowHeight d ((Λ : ℝ) * M) * (N : ℝ))))) +
            4096 * heightK * (τ : ℝ) / (lowHeight d ((Λ : ℝ) * M) * M ^ 2))
          ≤ 18 * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ *
              (20 * heightK ^ 2 * (Λ : ℝ) * (1 + Real.log (max 1 (1 / aY))) +
                4096 * heightK * (τ : ℝ) * ((1 / aY) / M ^ 2)) := by
            have h1 :
                Real.log (2 * highHeight d ((Λ : ℝ) * M) / lowHeight d ((Λ : ℝ) * M)) *
                    heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ ≤
                  18 * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ := by gcongr
            exact mul_le_mul h1 hbrack (by
              have : 0 ≤ Real.log (max 1 (1 / (lowHeight d ((Λ : ℝ) * M) * (N : ℝ)))) :=
                Real.log_nonneg (le_max_left _ _)
              positivity) (by positivity)
      _ = 18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
            (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
              4096 * heightK * (τ : ℝ) * (1 / aY)) := by
            field_simp [hMpos.ne']

theorem weightedPrice_zero_mult_smooth_le (N : ℕ) [NeZero N] {W : ℝ → ℂ} {M K Y₁ : ℝ}
    {ε : ℤ} {Λ τ : ℕ}
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hK : 0 ≤ K) (hY₁ : 1 ≤ Y₁) (hε : |ε| = 1)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight (R15Spec.small / Y₁) ((Λ : ℝ) * M)⌋₊ ^ 2 →
      m.divisors.card ≤ τ) :
    let S := Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊
    let aY := lowHeight (R15Spec.small / Y₁) ((Λ : ℝ) * M)
    weightedPrice N ε Y₁ 0 S (multCoeff Λ W) ≤
      R15Spec.priceConstant *
        (54 * K ^ 2 * M +
          18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
            (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
              4096 * heightK * (τ : ℝ) * (1 / aY))) := by
  intro S aY
  set Q :=
    54 * K ^ 2 * M +
      18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
        (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
          4096 * heightK * (τ : ℝ) * (1 / aY))
  have hQ_nn : 0 ≤ Q := by
    have hKnn : 0 ≤ heightK := le_trans zero_le_one one_le_heightK
    have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
    have hΛR : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (show 0 < Λ by omega)
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos (by linarith)) (by positivity)).1
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    unfold Q; positivity
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hdom : R15Spec.Dominates N (2 ^ (2 * 0)) S (multCoeff Λ W) Q := by
    intro ε' hε' U d hU hd_lo _
    have hU4 : |U| ≤ 4 := by simpa using hU
    have hd_Y : R15Spec.small / Y₁ ≤ d := (div_le_self R15Spec.small_pos.le hY₁).trans hd_lo
    exact positiveCost_mult_smooth_le N hΛ hM hK hY₁ hU4 hε' hd_Y hW hsupp hderiv hτ
  have hhol := hdom.hol hQ_nn
  have hord1 := hdom.ordinary (ε := ε) hQ_nn hS_pos hε (by decide : 1 ≤ 2 ^ (2 * 0)) _ (Or.inr rfl)
  have hord2 := hdom.ordinary (ε := -ε) hQ_nn hS_pos (by simpa using hε) (by decide : 1 ≤ 2 ^ (2 * 0)) _ (Or.inl rfl)
  have hexc : weightedExceptionalCost N ε Y₁ S (fun n => conj (multCoeff Λ W n)) ≤
      (exceptionalMinimum ^ 2)⁻¹ * Q := by
    refine (weightedExceptionalCost_le_positiveCost N ε hY₁ hS_pos (multCoeff Λ W)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact positiveCost_mult_smooth_le N hΛ hM hK hY₁ (by simp) (by simpa using hε) le_rfl hW hsupp hderiv hτ
  unfold weightedPrice R15Spec.priceConstant
  simp only [mul_zero, pow_zero, Nat.cast_one, one_pow, mul_one] at hhol hord1 hord2 ⊢
  linarith

/-! ### 5. Main theorems: level-averaged multiplied smooth Watt / Pascadi exceptional sieves -/

/-- Level-averaged multiplied smooth exceptional Maass large sieve (sharp `Q_lev^δ` form for
`Λ * M ≤ Q_lev`): for any `δ > 0`, there exists `C > 0` such that for all `1 ≤ R₀, S₀, Λ`,
`Q_lev = R₀ * S₀`, `1 ≤ M`, `Λ * M ≤ Q_lev`, `1 ≤ Y₁ ≤ Q_lev`, any `C²` weight `W` supported
on `[M/2, 2M]` with `‖W^(k)‖ ≤ K * M^(-k)` (`k ≤ 2`), and any `Qset ⊆ [R₀, 2 R₀] × [S₀, 2 S₀]`
equipped with `WeightedSide`:
```
  ∑ q ∈ Qset, ∫ i, Y₁^(2 * a q i) * ‖∑ m ∈ Icc 1 ⌊2*M⌋₊, W m * B q i (Λ * m)‖^2 ∂(μ q 0)
    ≤ C * K^2 * Q_lev^δ * (Q_lev + Λ * Y₁) * M.
```
No coprimality hypothesis between `Λ` and `q.1 * q.2` is needed. -/
theorem watt_mult_sieve {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ Λ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ Λ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → (Λ : ℝ) * M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μ : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (μ q) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μ q 0)) ≤
          C * K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
  set p : ℕ := ⌈4 / δ⌉₊ + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_real : 4 / δ ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by unfold p; push_cast; linarith)
  have h4p_le : (4 : ℝ) / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := (div_le_iff₀ hδ).mp hp_real
    linarith
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca
    rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  set Cdiv : ℝ := (p : ℝ) ^ (2 ^ p : ℕ) * (Ca ^ 2) ^ (1 / (p : ℝ))
  have hCdiv_pos : 0 < Cdiv := by unfold Cdiv; positivity
  have hMh := hatC2_ge_one
  have hK1 := one_le_heightK
  have hPC := R15Spec.priceConstant_pos
  set C : ℝ :=
    R15Spec.priceConstant *
      (216 + 72 * heightK * (850 * hatC2) ^ 2 *
        (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca))
  have hC_pos : 0 < C := by
    have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    unfold C; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ Q_lev hM1 hΛMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μ B a εq hεq hWside
  have hQ1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR₀) (by exact_mod_cast hS₀)
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hΛ1 : (1 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := lt_of_lt_of_le zero_lt_one hΛ1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hYpos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY1
  set S := Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  set aY := lowHeight (R15Spec.small / Y₁) ((Λ : ℝ) * M)
  have haY_inv : 1 / aY = Ca * ((Λ : ℝ) * Y₁) * M := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hΛpos.ne', hMpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  have haY_inv' : 1 / aY = Ca * (Y₁ * ((Λ : ℝ) * M)) := by rw [haY_inv]; ring
  set Xτ : ℕ := ⌊1 / aY⌋₊ ^ 2
  set τ : ℕ := r3Tau Xτ
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ Xτ → m.divisors.card ≤ τ := fun m hm hmx => r3Tau_bound hm hmx
  have hYΛM : Y₁ * ((Λ : ℝ) * M) ≤ Q_lev ^ 2 := by
    rw [sq]; exact mul_le_mul hYQ hΛMQ (by positivity) hQpos.le
  have hτ_le : (τ : ℝ) ≤ Cdiv * Q_lev ^ δ := by
    have h1 := r3Tau_rpow Xτ p hp_pos
    have hXτ_le : (Xτ : ℝ) ≤ Ca ^ 2 * Q_lev ^ 4 := by
      unfold Xτ
      push_cast
      have hfl : (⌊1 / aY⌋₊ : ℝ) ≤ Ca * (Y₁ * ((Λ : ℝ) * M)) :=
        (Nat.floor_le (by rw [haY_inv']; positivity)).trans_eq haY_inv'
      have hsq : (⌊1 / aY⌋₊ : ℝ) ^ 2 ≤ (Ca * (Y₁ * ((Λ : ℝ) * M))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
      calc
        (⌊1 / aY⌋₊ : ℝ) ^ 2 ≤ Ca ^ 2 * (Y₁ * ((Λ : ℝ) * M)) ^ 2 := by
          linarith [show (Ca * (Y₁ * ((Λ : ℝ) * M))) ^ 2 = Ca ^ 2 * (Y₁ * ((Λ : ℝ) * M)) ^ 2 by ring]
        _ ≤ Ca ^ 2 * (Q_lev ^ 2) ^ 2 := by gcongr
        _ = Ca ^ 2 * Q_lev ^ 4 := by ring
    refine h1.trans ?_
    have hr1 : (Xτ : ℝ) ^ (1 / (p : ℝ)) ≤ (Ca ^ 2 * Q_lev ^ 4) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hXτ_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q_lev 4,
      ← Real.rpow_mul hQpos.le] at hr1
    have hQpow : Q_lev ^ ((4 : ℝ) * (1 / (p : ℝ))) ≤ Q_lev ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [mul_one_div]; exact h4p_le)
    calc
      (p : ℝ) ^ (2 ^ p : ℕ) * (Xτ : ℝ) ^ (1 / (p : ℝ))
          ≤ (p : ℝ) ^ (2 ^ p : ℕ) * ((Ca ^ 2) ^ (1 / (p : ℝ)) * Q_lev ^ ((4 : ℝ) * (1 / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = Cdiv * Q_lev ^ ((4 : ℝ) * (1 / (p : ℝ))) := by unfold Cdiv; ring
      _ ≤ Cdiv * Q_lev ^ δ := mul_le_mul_of_nonneg_left hQpow hCdiv_pos.le
  have hlog_le : 1 + Real.log (max 1 (1 / aY)) ≤ (1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ := by
    have h1aY : 1 ≤ 1 / aY := by
      rw [haY_inv']
      exact one_le_mul_of_one_le_of_one_le hCa_ge1
        (one_le_mul_of_one_le_of_one_le hY1 (one_le_mul_of_one_le_of_one_le hΛ1 hM1))
    rw [max_eq_right h1aY, haY_inv']
    have hlog1 : Real.log (Ca * (Y₁ * ((Λ : ℝ) * M))) ≤ Real.log Ca + Real.log (Q_lev ^ 2) := by
      rw [Real.log_mul hCa_pos.ne' (by positivity)]
      exact add_le_add le_rfl (Real.log_le_log (by positivity) hYΛM)
    have hlogQ : Real.log (Q_lev ^ 2) ≤ (δ / 2)⁻¹ * Q_lev ^ δ := by
      have hQ2 : (1 : ℝ) ≤ Q_lev ^ 2 := one_le_pow₀ hQ1
      have hl := log_le_rpow_const (half_pos hδ) (Q_lev ^ 2) hQ2
      have hr : (Q_lev ^ 2) ^ (δ / 2) = Q_lev ^ δ := by
        rw [← Real.rpow_natCast Q_lev 2, ← Real.rpow_mul hQpos.le]
        congr 1; push_cast; ring
      rwa [hr] at hl
    have hQδ1 : 1 ≤ Q_lev ^ δ := Real.one_le_rpow hQ1 hδ.le
    have hlogCa_nn : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    nlinarith [hlog1, hlogQ, hQδ1]
  have hQcard : (Qset.card : ℝ) ≤ 4 * Q_lev := by
    have hsub : Qset ⊆ Finset.Icc R₀ (2 * R₀) ×ˢ Finset.Icc S₀ (2 * S₀) := by
      intro q hq
      have h := hQset q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
    have hc : Qset.card ≤ (R₀ + 1) * (S₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        show 2 * R₀ + 1 - R₀ = R₀ + 1 by omega, show 2 * S₀ + 1 - S₀ = S₀ + 1 by omega]
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀
    have hcR : (Qset.card : ℝ) ≤ ((R₀ : ℝ) + 1) * ((S₀ : ℝ) + 1) := by exact_mod_cast hc
    exact hcR.trans (by unfold Q_lev; nlinarith)
  have hrecip : (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 := by
    have heach (q : ℕ × ℕ) (hq : q ∈ Qset) : ((q.1 * q.2 : ℕ) : ℝ)⁻¹ ≤ Q_lev⁻¹ := by
      have h := hQset q hq
      have hge : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        exact mul_le_mul (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1) (by positivity) (by positivity)
      exact inv_anti₀ hQpos hge
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (Qset.card : ℝ) * Q_lev⁻¹ ≤ (4 * Q_lev) * Q_lev⁻¹ :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 4 := by field_simp [hQpos.ne']
  set B_off : ℝ :=
    18 * heightK * (850 * hatC2 * K) ^ 2 *
      (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
        4096 * heightK * (τ : ℝ) * (1 / aY))
  have hBoff_nn : 0 ≤ B_off := by
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) (by positivity)).1
    unfold B_off; positivity
  have hsum_step :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μ q 0)) ≤
      ∑ q ∈ Qset,
        R15Spec.priceConstant * (54 * K ^ 2 * M + B_off * ((q.1 * q.2 : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h := hQset q hq
    have hqpos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (hR₀.trans h.1))
      (lt_of_lt_of_le Nat.zero_lt_one (hS₀.trans h.2.2.1))
    let : NeZero (q.1 * q.2) := ⟨hqpos.ne'⟩
    have hwb := (hWside q hq Y₁ hY1 0 S hS_pos (multCoeff Λ W)).2
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S (multCoeff Λ W) 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2) := by
      funext i
      simp only [packet, pow_zero, one_mul]
      rw [show S = Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊ from rfl, sum_multCoeff_eq hΛ hMpos.le W (B q i)]
    rw [hpkt_simp] at hwb
    refine hwb.trans ?_
    refine (weightedPrice_zero_mult_smooth_le (q.1 * q.2) hΛ hM1 hK hY1 (hεq q hq) hW hsupp hderiv hτ_bd).trans_eq ?_
    unfold B_off
    ring
  refine hsum_step.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hQδ1 : 1 ≤ Q_lev ^ δ := Real.one_le_rpow hQ1 hδ.le
  have h1 : (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤
      216 * K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
    calc
      (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ (4 * Q_lev) * (54 * K ^ 2 * M) :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 216 * K ^ 2 * 1 * Q_lev * M := by ring
      _ ≤ 216 * K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
        have hQY : Q_lev ≤ Q_lev + (Λ : ℝ) * Y₁ := by linarith [mul_nonneg hΛpos.le hYpos.le]
        gcongr
  have h2 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤
      72 * heightK * (850 * hatC2) ^ 2 *
        (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
        K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
    have hmul4 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 * B_off := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hrecip hBoff_nn
    refine hmul4.trans ?_
    have hΛM2 : (Λ : ℝ) * M ^ 2 ≤ (Q_lev + (Λ : ℝ) * Y₁) * M := by
      have h1 : (Λ : ℝ) * M ^ 2 = ((Λ : ℝ) * M) * M := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hΛpos.le hYpos.le]) hMpos.le
    have hterm1 :
        20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 ≤
          20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
      have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
      have hlognn : 0 ≤ 1 + Real.log (max 1 (1 / aY)) := by
        have := Real.log_nonneg (le_max_left (1 : ℝ) (1 / aY)); linarith
      calc
        20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2
            = 20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * ((Λ : ℝ) * M ^ 2) := by ring
        _ ≤ 20 * heightK ^ 2 * ((1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ) *
              ((Q_lev + (Λ : ℝ) * Y₁) * M) := by gcongr
        _ = _ := by ring
    have hterm2 :
        4096 * heightK * (τ : ℝ) * (1 / aY) ≤
          4096 * heightK * Cdiv * Ca * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
      rw [haY_inv]
      have hΛY_add : (Λ : ℝ) * Y₁ ≤ Q_lev + (Λ : ℝ) * Y₁ := by linarith
      calc
        4096 * heightK * (τ : ℝ) * (Ca * ((Λ : ℝ) * Y₁) * M)
            ≤ 4096 * heightK * (Cdiv * Q_lev ^ δ) * (Ca * (Q_lev + (Λ : ℝ) * Y₁) * M) := by gcongr
        _ = _ := by ring
    unfold B_off
    have hsum_t :
        20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY) ≤
          (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
            Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by linarith
    calc
      4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
          (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY)))
          ≤ 4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
              ((20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_t (by positivity)) (by norm_num)
      _ = _ := by ring
  calc
    R15Spec.priceConstant *
        ((Qset.card : ℝ) * (54 * K ^ 2 * M) + B_off * ∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹)
        ≤ R15Spec.priceConstant *
            (216 * K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M +
              72 * heightK * (850 * hatC2) ^ 2 *
                (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hPC.le
    _ = C * K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by unfold C; ring

/-- Discrete-spectrum specialization of `watt_mult_sieve` directly to `∂(μd q 0)`
(sharp `Q_lev^δ` form for `Λ * M ≤ Q_lev`). -/
theorem watt_mult_sieve_discrete {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ Λ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ Λ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → (Λ : ℝ) * M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0)) ≤
          C * K ^ 2 * Q_lev ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
  obtain ⟨C, hC, hmain⟩ := watt_mult_sieve hδ
  refine ⟨C, hC, ?_⟩
  intro R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ Q_lev hM1 hΛMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μd μc B a εq hεq hWside
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hle :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0)) ≤
      ∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0 + μc q 0) := by
    refine Finset.sum_le_sum fun q hq => ?_
    set S := Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊
    have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
    have hint := (hWside q hq Y₁ hY1 0 S hS_pos (multCoeff Λ W)).1
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S (multCoeff Λ W) 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2) := by
      funext i
      simp only [packet, pow_zero, one_mul]
      rw [show S = Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊ from rfl, sum_multCoeff_eq hΛ hMpos.le W (B q i)]
    rw [hpkt_simp] at hint
    exact integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint
  exact hle.trans (hmain R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ hM1 hΛMQ hY1 hYQ hK hW hsupp hderiv
    Qset hQset Ω (fun q j => μd q j + μc q j) B a εq hεq hWside)

/-- Corollary of `watt_mult_sieve_discrete` with `(Q_lev * Λ)^δ` on the right-hand side. -/
theorem watt_mult_sieve_discrete_prod {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ Λ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ Λ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → (Λ : ℝ) * M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0)) ≤
          C * K ^ 2 * (Q_lev * (Λ : ℝ)) ^ δ * (Q_lev + (Λ : ℝ) * Y₁) * M := by
  obtain ⟨C, hC, hmain⟩ := watt_mult_sieve_discrete hδ
  refine ⟨C, hC, ?_⟩
  intro R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ Q_lev hM1 hΛMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μd μc B a εq hεq hWside
  refine (hmain R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ hM1 hΛMQ hY1 hYQ hK hW hsupp hderiv
    Qset hQset Ω μd μc B a εq hεq hWside).trans ?_
  have hQpos : 0 < Q_lev := by
    unfold Q_lev
    exact mul_pos (by exact_mod_cast (show 0 < R₀ by omega)) (by exact_mod_cast (show 0 < S₀ by omega))
  have hΛ1 : (1 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
  have hpow : Q_lev ^ δ ≤ (Q_lev * (Λ : ℝ)) ^ δ :=
    Real.rpow_le_rpow hQpos.le (le_mul_of_one_le_right hQpos.le hΛ1) hδ.le
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hYpos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY1
  gcongr

/-- General version of `watt_mult_sieve` without the hypothesis `Λ * M ≤ Q_lev`
(requiring only `1 ≤ M ≤ Q_lev`, `1 ≤ Y₁ ≤ Q_lev`, `1 ≤ Λ`), yielding
`C * K^2 * (Q_lev * Λ)^δ * (Q_lev + Λ * M + Λ * Y₁) * M`. -/
theorem watt_mult_sieve_general {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ Λ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ Λ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μ : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (μ q) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μ q 0)) ≤
          C * K ^ 2 * (Q_lev * (Λ : ℝ)) ^ δ * (Q_lev + (Λ : ℝ) * M + (Λ : ℝ) * Y₁) * M := by
  set p : ℕ := ⌈4 / δ⌉₊ + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_real : 4 / δ ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by unfold p; push_cast; linarith)
  have h4p_le : (4 : ℝ) / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := (div_le_iff₀ hδ).mp hp_real
    linarith
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca
    rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  set Cdiv : ℝ := (p : ℝ) ^ (2 ^ p : ℕ) * (Ca ^ 2) ^ (1 / (p : ℝ))
  have hCdiv_pos : 0 < Cdiv := by unfold Cdiv; positivity
  have hMh := hatC2_ge_one
  have hK1 := one_le_heightK
  have hPC := R15Spec.priceConstant_pos
  set C : ℝ :=
    R15Spec.priceConstant *
      (216 + 72 * heightK * (850 * hatC2) ^ 2 *
        (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca))
  have hC_pos : 0 < C := by
    have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    unfold C; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ Q_lev hM1 hMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μ B a εq hεq hWside
  have hQ1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR₀) (by exact_mod_cast hS₀)
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hΛ1 : (1 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := lt_of_lt_of_le zero_lt_one hΛ1
  set QL : ℝ := Q_lev * (Λ : ℝ)
  have hQL1 : 1 ≤ QL := one_le_mul_of_one_le_of_one_le hQ1 hΛ1
  have hQLpos : 0 < QL := lt_of_lt_of_le zero_lt_one hQL1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hYpos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY1
  set S := Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  set aY := lowHeight (R15Spec.small / Y₁) ((Λ : ℝ) * M)
  have haY_inv : 1 / aY = Ca * ((Λ : ℝ) * Y₁) * M := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hΛpos.ne', hMpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  have haY_inv' : 1 / aY = Ca * (Y₁ * ((Λ : ℝ) * M)) := by rw [haY_inv]; ring
  set Xτ : ℕ := ⌊1 / aY⌋₊ ^ 2
  set τ : ℕ := r3Tau Xτ
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ Xτ → m.divisors.card ≤ τ := fun m hm hmx => r3Tau_bound hm hmx
  have hYΛM : Y₁ * ((Λ : ℝ) * M) ≤ QL ^ 2 := by
    have hYM : Y₁ * M ≤ Q_lev ^ 2 := by rw [sq]; exact mul_le_mul hYQ hMQ hMpos.le hQpos.le
    have hΛsq : (Λ : ℝ) ≤ (Λ : ℝ) ^ 2 := by nlinarith
    calc
      Y₁ * ((Λ : ℝ) * M) = (Y₁ * M) * (Λ : ℝ) := by ring
      _ ≤ Q_lev ^ 2 * (Λ : ℝ) ^ 2 := mul_le_mul hYM hΛsq hΛpos.le (sq_nonneg Q_lev)
      _ = QL ^ 2 := by unfold QL; ring
  have hτ_le : (τ : ℝ) ≤ Cdiv * QL ^ δ := by
    have h1 := r3Tau_rpow Xτ p hp_pos
    have hXτ_le : (Xτ : ℝ) ≤ Ca ^ 2 * QL ^ 4 := by
      unfold Xτ
      push_cast
      have hfl : (⌊1 / aY⌋₊ : ℝ) ≤ Ca * (Y₁ * ((Λ : ℝ) * M)) :=
        (Nat.floor_le (by rw [haY_inv']; positivity)).trans_eq haY_inv'
      have hsq : (⌊1 / aY⌋₊ : ℝ) ^ 2 ≤ (Ca * (Y₁ * ((Λ : ℝ) * M))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
      calc
        (⌊1 / aY⌋₊ : ℝ) ^ 2 ≤ Ca ^ 2 * (Y₁ * ((Λ : ℝ) * M)) ^ 2 := by
          linarith [show (Ca * (Y₁ * ((Λ : ℝ) * M))) ^ 2 = Ca ^ 2 * (Y₁ * ((Λ : ℝ) * M)) ^ 2 by ring]
        _ ≤ Ca ^ 2 * (QL ^ 2) ^ 2 := by gcongr
        _ = Ca ^ 2 * QL ^ 4 := by ring
    refine h1.trans ?_
    have hr1 : (Xτ : ℝ) ^ (1 / (p : ℝ)) ≤ (Ca ^ 2 * QL ^ 4) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hXτ_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast QL 4,
      ← Real.rpow_mul hQLpos.le] at hr1
    have hQpow : QL ^ ((4 : ℝ) * (1 / (p : ℝ))) ≤ QL ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hQL1 (by rw [mul_one_div]; exact h4p_le)
    calc
      (p : ℝ) ^ (2 ^ p : ℕ) * (Xτ : ℝ) ^ (1 / (p : ℝ))
          ≤ (p : ℝ) ^ (2 ^ p : ℕ) * ((Ca ^ 2) ^ (1 / (p : ℝ)) * QL ^ ((4 : ℝ) * (1 / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = Cdiv * QL ^ ((4 : ℝ) * (1 / (p : ℝ))) := by unfold Cdiv; ring
      _ ≤ Cdiv * QL ^ δ := mul_le_mul_of_nonneg_left hQpow hCdiv_pos.le
  have hlog_le : 1 + Real.log (max 1 (1 / aY)) ≤ (1 + Real.log Ca + (δ / 2)⁻¹) * QL ^ δ := by
    have h1aY : 1 ≤ 1 / aY := by
      rw [haY_inv']
      exact one_le_mul_of_one_le_of_one_le hCa_ge1
        (one_le_mul_of_one_le_of_one_le hY1 (one_le_mul_of_one_le_of_one_le hΛ1 hM1))
    rw [max_eq_right h1aY, haY_inv']
    have hlog1 : Real.log (Ca * (Y₁ * ((Λ : ℝ) * M))) ≤ Real.log Ca + Real.log (QL ^ 2) := by
      rw [Real.log_mul hCa_pos.ne' (by positivity)]
      exact add_le_add le_rfl (Real.log_le_log (by positivity) hYΛM)
    have hlogQ : Real.log (QL ^ 2) ≤ (δ / 2)⁻¹ * QL ^ δ := by
      have hQ2 : (1 : ℝ) ≤ QL ^ 2 := one_le_pow₀ hQL1
      have hl := log_le_rpow_const (half_pos hδ) (QL ^ 2) hQ2
      have hr : (QL ^ 2) ^ (δ / 2) = QL ^ δ := by
        rw [← Real.rpow_natCast QL 2, ← Real.rpow_mul hQLpos.le]
        congr 1; push_cast; ring
      rwa [hr] at hl
    have hQLδ1 : 1 ≤ QL ^ δ := Real.one_le_rpow hQL1 hδ.le
    have hlogCa_nn : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    nlinarith [hlog1, hlogQ, hQLδ1]
  have hQcard : (Qset.card : ℝ) ≤ 4 * Q_lev := by
    have hsub : Qset ⊆ Finset.Icc R₀ (2 * R₀) ×ˢ Finset.Icc S₀ (2 * S₀) := by
      intro q hq
      have h := hQset q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
    have hc : Qset.card ≤ (R₀ + 1) * (S₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        show 2 * R₀ + 1 - R₀ = R₀ + 1 by omega, show 2 * S₀ + 1 - S₀ = S₀ + 1 by omega]
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀
    have hcR : (Qset.card : ℝ) ≤ ((R₀ : ℝ) + 1) * ((S₀ : ℝ) + 1) := by exact_mod_cast hc
    exact hcR.trans (by unfold Q_lev; nlinarith)
  have hrecip : (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 := by
    have heach (q : ℕ × ℕ) (hq : q ∈ Qset) : ((q.1 * q.2 : ℕ) : ℝ)⁻¹ ≤ Q_lev⁻¹ := by
      have h := hQset q hq
      have hge : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        exact mul_le_mul (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1) (by positivity) (by positivity)
      exact inv_anti₀ hQpos hge
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (Qset.card : ℝ) * Q_lev⁻¹ ≤ (4 * Q_lev) * Q_lev⁻¹ :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 4 := by field_simp [hQpos.ne']
  set B_off : ℝ :=
    18 * heightK * (850 * hatC2 * K) ^ 2 *
      (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
        4096 * heightK * (τ : ℝ) * (1 / aY))
  have hBoff_nn : 0 ≤ B_off := by
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) (by positivity)).1
    unfold B_off; positivity
  have hsum_step :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μ q 0)) ≤
      ∑ q ∈ Qset,
        R15Spec.priceConstant * (54 * K ^ 2 * M + B_off * ((q.1 * q.2 : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h := hQset q hq
    have hqpos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (hR₀.trans h.1))
      (lt_of_lt_of_le Nat.zero_lt_one (hS₀.trans h.2.2.1))
    let : NeZero (q.1 * q.2) := ⟨hqpos.ne'⟩
    have hwb := (hWside q hq Y₁ hY1 0 S hS_pos (multCoeff Λ W)).2
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S (multCoeff Λ W) 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2) := by
      funext i
      simp only [packet, pow_zero, one_mul]
      rw [show S = Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊ from rfl, sum_multCoeff_eq hΛ hMpos.le W (B q i)]
    rw [hpkt_simp] at hwb
    refine hwb.trans ?_
    refine (weightedPrice_zero_mult_smooth_le (q.1 * q.2) hΛ hM1 hK hY1 (hεq q hq) hW hsupp hderiv hτ_bd).trans_eq ?_
    unfold B_off
    ring
  refine hsum_step.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  set T : ℝ := Q_lev + (Λ : ℝ) * M + (Λ : ℝ) * Y₁
  have hQLδ1 : 1 ≤ QL ^ δ := Real.one_le_rpow hQL1 hδ.le
  have h1 : (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ 216 * K ^ 2 * QL ^ δ * T * M := by
    have hQT : Q_lev ≤ T := by unfold T; linarith [mul_nonneg hΛpos.le hMpos.le, mul_nonneg hΛpos.le hYpos.le]
    calc
      (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ (4 * Q_lev) * (54 * K ^ 2 * M) :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 216 * K ^ 2 * 1 * Q_lev * M := by ring
      _ ≤ 216 * K ^ 2 * QL ^ δ * T * M := by gcongr
  have h2 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤
      72 * heightK * (850 * hatC2) ^ 2 *
        (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
        K ^ 2 * QL ^ δ * T * M := by
    have hmul4 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 * B_off := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hrecip hBoff_nn
    refine hmul4.trans ?_
    have hΛM_T : (Λ : ℝ) * M ≤ T := by unfold T; linarith [mul_nonneg hΛpos.le hYpos.le]
    have hΛY_T : (Λ : ℝ) * Y₁ ≤ T := by unfold T; linarith [mul_nonneg hΛpos.le hMpos.le]
    have hΛM2 : (Λ : ℝ) * M ^ 2 ≤ T * M := by
      have h1 : (Λ : ℝ) * M ^ 2 = ((Λ : ℝ) * M) * M := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hΛM_T hMpos.le
    have hterm1 :
        20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 ≤
          20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) * QL ^ δ * T * M := by
      have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
      have hlognn : 0 ≤ 1 + Real.log (max 1 (1 / aY)) := by
        have := Real.log_nonneg (le_max_left (1 : ℝ) (1 / aY)); linarith
      calc
        20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2
            = 20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * ((Λ : ℝ) * M ^ 2) := by ring
        _ ≤ 20 * heightK ^ 2 * ((1 + Real.log Ca + (δ / 2)⁻¹) * QL ^ δ) * (T * M) := by gcongr
        _ = _ := by ring
    have hterm2 :
        4096 * heightK * (τ : ℝ) * (1 / aY) ≤
          4096 * heightK * Cdiv * Ca * QL ^ δ * T * M := by
      rw [haY_inv]
      calc
        4096 * heightK * (τ : ℝ) * (Ca * ((Λ : ℝ) * Y₁) * M)
            ≤ 4096 * heightK * (Cdiv * QL ^ δ) * (Ca * T * M) := by gcongr
        _ = _ := by ring
    unfold B_off
    have hsum_t :
        20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY) ≤
          (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
            QL ^ δ * T * M := by linarith
    calc
      4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
          (20 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * (Λ : ℝ) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (1 / aY)))
          ≤ 4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
              ((20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                QL ^ δ * T * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_t (by positivity)) (by norm_num)
      _ = _ := by ring
  calc
    R15Spec.priceConstant *
        ((Qset.card : ℝ) * (54 * K ^ 2 * M) + B_off * ∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹)
        ≤ R15Spec.priceConstant *
            (216 * K ^ 2 * QL ^ δ * T * M +
              72 * heightK * (850 * hatC2) ^ 2 *
                (20 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                K ^ 2 * QL ^ δ * T * M) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hPC.le
    _ = C * K ^ 2 * QL ^ δ * T * M := by unfold C; ring

/-- Discrete-spectrum specialization of `watt_mult_sieve_general` directly to `∂(μd q 0)`
(no `Λ * M ≤ Q_lev` hypothesis needed). -/
theorem watt_mult_sieve_discrete_general {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ Λ : ℕ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ Λ →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        1 ≤ M → M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0)) ≤
          C * K ^ 2 * (Q_lev * (Λ : ℝ)) ^ δ * (Q_lev + (Λ : ℝ) * M + (Λ : ℝ) * Y₁) * M := by
  obtain ⟨C, hC, hmain⟩ := watt_mult_sieve_general hδ
  refine ⟨C, hC, ?_⟩
  intro R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ Q_lev hM1 hMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μd μc B a εq hεq hWside
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hle :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0)) ≤
      ∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2 ∂(μd q 0 + μc q 0) := by
    refine Finset.sum_le_sum fun q hq => ?_
    set S := Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊
    have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
    have hint := (hWside q hq Y₁ hY1 0 S hS_pos (multCoeff Λ W)).1
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S (multCoeff Λ W) 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, W (m : ℝ) * B q i (Λ * m)‖ ^ 2) := by
      funext i
      simp only [packet, pow_zero, one_mul]
      rw [show S = Finset.Icc 1 ⌊2 * (Λ : ℝ) * M⌋₊ from rfl, sum_multCoeff_eq hΛ hMpos.le W (B q i)]
    rw [hpkt_simp] at hint
    exact integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint
  exact hle.trans (hmain R₀ S₀ Λ M Y₁ K W hR₀ hS₀ hΛ hM1 hMQ hY1 hYQ hK hW hsupp hderiv
    Qset hQset Ω (fun q j => μd q j + μc q j) B a εq hεq hWside)

end Bfi47Spec.Watt
end
