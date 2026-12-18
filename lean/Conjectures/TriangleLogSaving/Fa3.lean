import Conjectures.TriangleLogSaving.SF9.Assembly
import Conjectures.TriangleLogSaving.Fr3
import Main

/-!
FA3: Convolution tails for coprimality-weighted sharp windows in the 6/11 range.

We combine the conditional convolution-tail reduction Conjectures.TriangleLogSaving.Fr3
with a tightened cutoff D = floor(sqrt(H) * X^(2/100)) in the SquareWindow spectral and
discrete-orthogonality framework of Conjectures.TriangleLogSaving.SF9 (using Main.riemannHypothesis).
This yields the H <= X^(6/11) mean-square squarefree bound because 9/11 + 12/100 = 258/275 < 1.
-/

noncomputable section
namespace Fa3Proof

open MeasureTheory Finset Filter SquareWindow

private def cut2 (X H : ℝ) : ℕ := ⌊Real.sqrt H * X ^ (2 / 100 : ℝ)⌋₊

private lemma h_le_x {X H : ℝ} (hX : 2 ≤ X) (hH6 : H ≤ X ^ (6 / 11 : ℝ)) : H ≤ X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  exact hH6.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X))

private lemma cut2_hi {X H : ℝ} (hX : 2 ≤ X) :
    (cut2 X H : ℝ) ≤ Real.sqrt H * X ^ (2 / 100 : ℝ) := by
  have hx0 : 0 < X := by linarith
  exact Nat.floor_le (by positivity)

private lemma cut2_pos {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) : 1 ≤ cut2 X H := by
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hH)
    (Real.one_le_rpow (by linarith) (by norm_num))

private lemma cut2_le_x {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X) :
    (cut2 X H : ℝ) ≤ X := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 ≤ H := by linarith
  apply (cut2_hi hX).trans
  rw [Real.sqrt_eq_rpow]
  calc
    H ^ (1 / 2 : ℝ) * X ^ (2 / 100 : ℝ)
      ≤ X ^ (1 / 2 : ℝ) * X ^ (2 / 100 : ℝ) := by gcongr
    _ = X ^ (1 / 2 + 2 / 100 : ℝ) := (Real.rpow_add hx0 _ _).symm
    _ ≤ X := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)

private lemma cut2_le_cap {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X) :
    cut2 X H ≤ cap X := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (cut2_le_x hX hH hHX).trans (by linarith [cap_lo hX])

private lemma absorb_6_11 {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (hH6 : H ≤ X ^ (6 / 11 : ℝ)) :
    H ^ 2 * X ^ (12 / 100 : ℝ) ≤ X * Real.sqrt H := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hH2 : H ^ 2 = H ^ (3 / 2 : ℝ) * Real.sqrt H := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh0,
      show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h32 : H ^ (3 / 2 : ℝ) ≤ X ^ (9 / 11 : ℝ) := by
    calc
      H ^ (3 / 2 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hh0.le hH6 (by norm_num)
      _ = X ^ ((6 / 11 : ℝ) * (3 / 2 : ℝ)) := (Real.rpow_mul hx0.le _ _).symm
      _ = X ^ (9 / 11 : ℝ) := by norm_num
  have hXprod : X ^ (9 / 11 : ℝ) * X ^ (12 / 100 : ℝ) ≤ X := by
    rw [← Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (by norm_num)).trans_eq
      (Real.rpow_one X)
  calc
    H ^ 2 * X ^ (12 / 100 : ℝ) = (H ^ (3 / 2 : ℝ) * X ^ (12 / 100 : ℝ)) * Real.sqrt H := by
      rw [hH2]; ring
    _ ≤ (X ^ (9 / 11 : ℝ) * X ^ (12 / 100 : ℝ)) * Real.sqrt H := by gcongr
    _ ≤ X * Real.sqrt H := mul_le_mul_of_nonneg_right hXprod (Real.sqrt_nonneg H)

private lemma cap_log_tight {X : ℝ} (hX : 2 ≤ X) :
    1 + Real.log (cap X) ≤ 13 * X ^ (10 / 100 : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hcap := cap_pos hX
  have h1 := Real.log_le_log (by positivity) (cap_hi hX)
  rw [Real.log_mul (by norm_num) hx0.ne'] at h1
  have h2 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 10 / 100)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have h4 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by norm_num : (0 : ℝ) ≤ 10 / 100)
  linarith

private lemma scale_diag2 {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) :
    X ^ 2 * (growth (X / H) / (X / H) ^ 2) * ((X / H) / ((cut2 X H : ℝ) + 1)) ≤
      X * Real.sqrt H := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hc := Nat.lt_floor_add_one (Real.sqrt H * X ^ (2 / 100 : ℝ))
  have hg : growth (X / H) ≤ X ^ (2 / 100 : ℝ) := by
    unfold growth
    exact Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hH) (by norm_num)
  have hM : growth (X / H) * H ≤ Real.sqrt H * ((cut2 X H : ℝ) + 1) := by
    calc
      growth (X / H) * H ≤ X ^ (2 / 100 : ℝ) * H := by gcongr
      _ = Real.sqrt H * (Real.sqrt H * X ^ (2 / 100 : ℝ)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hh0.le, mul_comm]
      _ ≤ Real.sqrt H * ((cut2 X H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hc.le (Real.sqrt_nonneg _)
  apply le_trans (b := X * (growth (X / H) * H / ((cut2 X H : ℝ) + 1)))
  · exact le_of_eq (by field_simp)
  · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hM) hx0.le

private lemma scale_log2 {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (hH6 : H ≤ X ^ (6 / 11 : ℝ)) :
    X ^ 2 * (growth (X / H) / (X / H) ^ 2) * (1 + Real.log (cap X)) ≤
      13 * (X * Real.sqrt H) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hg : growth (X / H) ≤ growth X :=
    Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hH) (by norm_num)
  calc
    X ^ 2 * (growth (X / H) / (X / H) ^ 2) * (1 + Real.log (cap X))
      = H ^ 2 * growth (X / H) * (1 + Real.log (cap X)) := by field_simp
    _ ≤ H ^ 2 * growth X * (13 * X ^ (10 / 100 : ℝ)) := by
      have hlog := Real.log_natCast_nonneg (cap X)
      have hgr := growth_pos hx0
      have hgr' := growth_pos (div_pos hx0 hh0)
      gcongr
      exact cap_log_tight hX
    _ = 13 * (H ^ 2 * X ^ (12 / 100 : ℝ)) := by
      unfold growth
      rw [show (12 / 100 : ℝ) = 2 / 100 + 10 / 100 by norm_num, Real.rpow_add hx0]
      ring
    _ ≤ 13 * (X * Real.sqrt H) :=
      mul_le_mul_of_nonneg_left (absorb_6_11 hX hH hH6) (by norm_num)

private lemma scale_final2 {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (hH6 : H ≤ X ^ (6 / 11 : ℝ)) :
    X ^ 2 * scale (cut2 X H) (cap X) (X / H) ≤ 14 * (X * Real.sqrt H) := by
  unfold scale mvScale
  rw [← mul_assoc, mul_add]
  linarith [scale_diag2 hX hH, scale_log2 hX hH hH6]

private def relativeC2 (C B : ℝ) : ℝ := 9 * 5 * (27 * C ^ 2 * B) * 14

private lemma relative_bound2 {X H v C B : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H)
    (hH6 : H ≤ X ^ (6 / 11 : ℝ)) (hc : 0 < C) (hz : ZetaBound C) (hb : 0 < B)
    (hm : MvBound B) (hv : v ∈ Set.Icc (0 : ℝ) (2 * H / X)) :
    (∫ x in Set.Icc X (3 * X), ‖stretch (cut2 X H) (cap X) v x‖ ^ 2) ≤
      relativeC2 C B * (X * Real.sqrt H) := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hHX : H ≤ X := h_le_x hX hH6
  have hv' : v ≤ 2 / (X / H) := by
    rw [div_div_eq_mul_div]
    exact hv.2
  have ht : 1 ≤ X / H := (one_le_div hh0).mpr hHX
  have hs := spectral_bound (D := cut2 X H) hv.1 hv' ht hc hz hb hm (cap_pos hX)
  apply (profile_window (stretch_reg _ _ hv.1) hx0).trans
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  unfold relativeC2
  have h := mul_le_mul_of_nonneg_left (scale_final2 hX hH hH6)
    (show 0 ≤ 9 * 5 * (27 * C ^ 2 * B) by positivity)
  linarith

private lemma large_bound2 (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X H : ℝ), 2 ≤ X → 1 ≤ H → H ≤ X ^ (6 / 11 : ℝ) →
      (∫ x in Set.Icc X (2 * X),
        ‖big (cut2 X H) (cap X) (x + H) - big (cut2 X H) (cap X) x‖ ^ 2) ≤
        K * (X * Real.sqrt H) := by
  obtain ⟨C, hc, hz⟩ := zeta_input rh
  obtain ⟨B, hb, hm⟩ := mv_input
  have hrel : 0 < relativeC2 C B := by unfold relativeC2; positivity
  refine ⟨10 * relativeC2 C B, by positivity, ?_⟩
  intro X H hX hH hH6
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hHX : H ≤ X := h_le_x hX hH6
  rw [mul_assoc]
  exact Conjectures.Goldbach.AlpogeWangPrimeBoxSaffariVaughanWindowTransfer
    (big (cut2 X H) (cap X)) X H (relativeC2 C B * (X * Real.sqrt H)) (cap X)
    (big_meas _ _) hx0 hh0 hHX (by positivity) (by positivity)
    (big_norm _ _) (fun _ hv => relative_bound2 hX hH hH6 hc hz hb hm hv)

private lemma small_wave2 {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℂ} {X H : ℝ}
    (hX : 2 ≤ X) (hH : 1 ≤ H) (hH6 : H ≤ X ^ (6 / 11 : ℝ))
    (hS : S ⊆ box (cut2 X H) ((cut2 X H) ^ 2)) (hF : ∀ p ∈ S, 2 * p.2 ≤ p.1 ^ 2)
    (hc : ∀ p ∈ S, ‖c p‖ ≤ amp H p) :
    ∑ n ∈ range (cap X), ‖wave S c n‖ ^ 2 ≤ smallC * (X * Real.sqrt H) := by
  set D := cut2 X H
  have hx0 : 0 < X := by linarith
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hh0 : 0 < H := by linarith
  have hHX : H ≤ X := h_le_x hX hH6
  have hD : 1 ≤ D := cut2_pos hX hH
  have hDX : (D : ℝ) ≤ Real.sqrt H * X ^ (2 / 100 : ℝ) := cut2_hi hX
  have hDleX : (D : ℝ) ≤ X := cut2_le_x hX hH hHX
  have hM : (cap X : ℝ) ≤ 3 * X := cap_hi hX
  apply (wave_raw hD hh0 hS hF hc (cap X)).trans
  have hl : 1 + 8 * Real.log D ≤ 801 * X ^ (1 / 100 : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hDleX
    have hr := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 100 by norm_num)
    linarith [Real.one_le_rpow hx1 (show (0 : ℝ) ≤ 1 / 100 by norm_num)]
  have hlogD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have hoff : (D : ℝ) ^ 4 * (36 * (1 + 8 * Real.log D) ^ 4) ≤
      (36 * 801 ^ 4) * (X * Real.sqrt H) := by
    calc
      (D : ℝ) ^ 4 * (36 * (1 + 8 * Real.log D) ^ 4)
        ≤ (Real.sqrt H * X ^ (2 / 100 : ℝ)) ^ 4 * (36 * (801 * X ^ (1 / 100 : ℝ)) ^ 4) := by
          gcongr
      _ = (36 * 801 ^ 4) * (H ^ 2 * X ^ (12 / 100 : ℝ)) := by
          rw [mul_pow, mul_pow, show (Real.sqrt H) ^ 4 = H ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hh0.le]]
          rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le,
            show (12 / 100 : ℝ) = 2 / 100 * (4 : ℕ) + 1 / 100 * (4 : ℕ) by norm_num,
            Real.rpow_add hx0]
          ring
      _ ≤ (36 * 801 ^ 4) * (X * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left (absorb_6_11 hX hH hH6) (by positivity)
  unfold smallC
  have hdiag : (cap X : ℝ) * (32 * Real.sqrt H) ≤ 96 * (X * Real.sqrt H) := by
    nlinarith [mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg H)]
  linarith

private lemma small_discrete2 {X : ℝ} {H : ℕ} (hX : 2 ≤ X) (hH : 1 ≤ H)
    (hH6 : (H : ℝ) ≤ X ^ (6 / 11 : ℝ)) :
    (∫ x in Set.Icc X (2 * X), major (cap X) (part (cut2 X H) H) x) ≤
      (4 * smallC) * (X * Real.sqrt H) := by
  apply (major_sum _ _ _).trans
  set D := cut2 X H
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hw (S : Finset (ℕ × ℕ)) (hs : S ⊆ box D (D ^ 2)) (hp : ∀ p ∈ S, 2 * p.2 ≤ p.1 ^ 2) :
      ∑ n ∈ range (cap X), ‖wave S (coeff H) n‖ ^ 2 ≤ smallC * (X * Real.sqrt H) := by
    apply small_wave2 hX hH1 hH6 hs hp
    intro p h
    obtain ⟨⟨hd, _⟩, hk, _⟩ := box_iff.mp (hs h)
    exact coeff_le hd hk (hp p h) H
  have h1 := hw (lower D) (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
  have h2 := hw (upper D) (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2.le)
  calc
    ∑ n ∈ range (cap X), (part D H n) ^ 2
      ≤ ∑ n ∈ range (cap X),
          (2 * ‖wave (lower D) (coeff H) n‖ ^ 2 + 2 * ‖wave (upper D) (coeff H) n‖ ^ 2) := by
        apply sum_le_sum
        intro n _
        unfold part
        rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, small_eq]
        apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        rw [Complex.norm_conj]
        nlinarith [sq_nonneg (‖wave (lower D) (coeff H) n‖ - ‖wave (upper D) (coeff H) n‖)]
    _ ≤ (4 * smallC) * (X * Real.sqrt H) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        linarith

private lemma combine_pt2 {X x : ℝ} {H : ℕ} (hX : 2 ≤ X) (hH : 1 ≤ H)
    (hHX : (H : ℝ) ≤ X) (ht : x ∈ Set.Icc X (2 * X)) :
    err H x ^ 2 ≤ 3 * (major (cap X) (part (cut2 X H) H) x +
      ‖big (cut2 X H) (cap X) (x + H) - big (cut2 X H) (cap X) x‖ ^ 2 + 1) := by
  have hx0 : 0 ≤ x := by linarith [ht.1]
  have hn : x + H ≤ (cap X : ℝ) ^ 2 := by linarith [cap_sq hX, ht.2]
  have ht' : x < cap X := by
    unfold cap
    linarith [Nat.lt_floor_add_one (3 * X), ht.2]
  have hdc := cut2_le_cap hX (by exact_mod_cast hH : (1 : ℝ) ≤ (H : ℝ)) hHX
  rw [split_mass hx0 hn hdc]
  apply (three_sq (den_error hX hHX)).trans
  rw [big_window _ _ hx0]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (major_value _ hx0 ht') le_rfl) le_rfl) (by norm_num)

private lemma int_estimate2 (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (H : ℕ), 2 ≤ X → 1 ≤ H → (H : ℝ) ≤ X ^ (6 / 11 : ℝ) →
      (∫ x in Set.Icc X (2 * X), err H x ^ 2) ≤ C * X * Real.sqrt H := by
  obtain ⟨K, hk, hb⟩ := large_bound2 rh
  have hc : 0 < smallC := by unfold smallC; positivity
  refine ⟨3 * (4 * smallC + K + 1), by positivity, ?_⟩
  intro X H hX hH hH6
  have hx0 : 0 < X := by linarith
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hh0 : 0 < (H : ℝ) := by linarith
  have hHX : (H : ℝ) ≤ X := h_le_x hX hH6
  let D := cut2 X H
  let N := cap X
  let S := Set.Icc X (2 * X)
  let g := major N (part D H)
  let j := fun x => ‖big D N (x + H) - big D N x‖ ^ 2
  have hi : IntegrableOn g S := (major_int _ _).integrableOn
  have hj : IntegrableOn j S := big_int _ _ _ _
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) S := integrableOn_const (by unfold S; simp)
  have hi' : IntegrableOn (fun x => g x + j x) S := hi.add hj
  have hi'' : IntegrableOn (fun x => g x + j x + 1) S := hi'.add h1
  have ha : (∫ x in S, g x) ≤ (4 * smallC) * (X * Real.sqrt H) := small_discrete2 hX hH hH6
  have ha' : (∫ x in S, j x) ≤ K * (X * Real.sqrt H) := hb X H hX hH1 hH6
  have ht : (∫ _x in S, (1 : ℝ)) ≤ X * Real.sqrt H := by
    unfold S
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul,
      mul_one, show 2 * X - X = X by ring]
    exact le_mul_of_one_le_right hx0.le (Real.one_le_sqrt.mpr hH1)
  calc
    (∫ x in S, err H x ^ 2)
      ≤ ∫ x in S, 3 * (g x + j x + 1) :=
        setIntegral_mono_on (errInt hX hh0) (hi''.const_mul 3) measurableSet_Icc
          (fun _ ht' => combine_pt2 hX hH hHX ht')
    _ ≤ 3 * (4 * smallC + K + 1) * X * Real.sqrt H := by
        rw [integral_const_mul, integral_add hi' h1, integral_add hi hj]
        linarith

private lemma real_estimate2 (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y u : ℝ), 2 ≤ Y → 1 ≤ u → u ≤ Y ^ (6 / 11 : ℝ) →
      (∫ x in Set.Icc Y (2 * Y), err u x ^ 2) ≤ B * Y * Real.sqrt u := by
  obtain ⟨C, hc, hb⟩ := int_estimate2 rh
  refine ⟨2 * C + 2, by positivity, ?_⟩
  intro Y u hY hu hu6
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  let H := ⌊u⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa only [Nat.cast_one] using hu)
  have hHr : (H : ℝ) ≤ u := Nat.floor_le hu0.le
  have hHi : 0 < (H : ℝ) := by exact_mod_cast hH
  have hH6 : (H : ℝ) ≤ Y ^ (6 / 11 : ℝ) := hHr.trans hu6
  have hsq : Real.sqrt H ≤ Real.sqrt u := Real.sqrt_le_sqrt hHr
  have ih := errInt hY hHi
  have hconst : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc Y (2 * Y)) :=
    integrableOn_const (by simp)
  apply (setIntegral_mono_on (errInt hY hu0) ((ih.const_mul 2).add hconst)
    measurableSet_Icc (fun x hx => sq_compare hHi.le hHr (Nat.lt_floor_add_one u)
      (hY0.le.trans hx.1))).trans
  change (∫ x in Set.Icc Y (2 * Y), 2 * err H x ^ 2 + 2) ≤ _
  rw [integral_add (ih.const_mul 2) hconst, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul, show 2 * Y - Y = Y by ring]
  have hbase := hb Y H hY hH hH6
  have hYsq : Y ≤ Y * Real.sqrt u := le_mul_of_one_le_right hY0.le (Real.one_le_sqrt.mpr hu)
  have hCsq : C * Y * Real.sqrt H ≤ C * Y * Real.sqrt u :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

private lemma hall_input (rh : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ Y u : ℝ, 2 ≤ Y → 1 ≤ u → u ≤ Y ^ (6 / 11 - δ) →
      (∫ x in Set.Icc Y (2 * Y),
        ((∑ n ∈ Finset.Ioc ⌊x / (1 : ℕ)⌋₊ ⌊(x + u) / (1 : ℕ)⌋₊,
          (ArithmeticFunction.moebius n : ℝ) ^ 2) - 6 * u / (Real.pi ^ 2 * (1 : ℕ))) ^ 2) ≤
      B * Y * Real.sqrt u := by
  obtain ⟨B, hB, hb⟩ := real_estimate2 rh
  refine ⟨B, hB, ?_⟩
  intro Y u hY hu huδ
  have hu6 : u ≤ Y ^ (6 / 11 : ℝ) :=
    huδ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hmain := hb Y u hY hu hu6
  refine (le_of_eq ?_).trans hmain
  congr 1
  ext x
  unfold err Sf9C2.mass
  simp

private lemma fa3_scale {C a ε X H : ℝ} {D : ℕ} (hC : 0 < C) (ha : 0 < a) (hε : 0 < ε)
    (hX : 0 ≤ X) (hD1 : 1 ≤ D) (hD_ge : (C * a / ε) ^ 4 ≤ (D : ℝ)) :
    C * a ^ (1 : ℝ) * X * Real.sqrt H / (D : ℝ) ^ (1 / 4 : ℝ) ≤ ε * X * Real.sqrt H := by
  have hD_rpow : C * a / ε ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hD_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast (C * a / ε) 4, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hD_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hD1) _
  have hcoef : C * a ^ (1 : ℝ) / (D : ℝ) ^ (1 / 4 : ℝ) ≤ ε := by
    rw [Real.rpow_one, div_le_iff₀ hD_pos]
    have h2 := (div_le_iff₀ hε).mp hD_rpow
    linarith only [h2]
  have hXsqrt : 0 ≤ X * Real.sqrt H := by positivity
  calc
    C * a ^ (1 : ℝ) * X * Real.sqrt H / (D : ℝ) ^ (1 / 4 : ℝ)
      = (C * a ^ (1 : ℝ) / (D : ℝ) ^ (1 / 4 : ℝ)) * (X * Real.sqrt H) := by ring
    _ ≤ ε * (X * Real.sqrt H) := mul_le_mul_of_nonneg_right hcoef hXsqrt
    _ = ε * X * Real.sqrt H := by ring

end Fa3Proof
end

theorem Conjectures.TriangleLogSaving.Fa3 : (
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)

let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let E := fun (d : ℕ) (H x : ℝ) =>
  (∑ n ∈ Finset.Ioc ⌊x/d⌋₊ ⌊(x+H)/d⌋₊, (μ n)^2) - 6*H/(Real.pi^2*d)
∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => c a d/(d:ℝ)) ∧
∀ δ ε : ℝ, 0 < δ → δ < 3/11 → 0 < ε →
∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ U : ℝ, 2 ≤ U ∧ ∀ X H : ℝ, U ≤ X → X^δ ≤ H → H ≤ X^(6/11-δ) →
let T := fun x : ℝ =>
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, v a n) - H*m a -
  (∑ d ∈ Finset.Icc 1 D, c a d * E d H x)
(∫ x in Set.Icc X (2*X), (T x)^2) ≤ ε*X*Real.sqrt H) := by
  dsimp only
  intro a ha
  have hfr3 := Conjectures.TriangleLogSaving.Fr3
  dsimp only at hfr3
  refine ⟨?_, ?_⟩
  · obtain ⟨C, _, hC⟩ :=
      hfr3 (1 / 11 : ℝ) (by norm_num) (by norm_num)
        (Fa3Proof.hall_input riemannHypothesis (by norm_num)) 1 zero_lt_one
    exact (hC a 1 ha le_rfl).1
  · intro δ ε hδ hδ3 hε
    obtain ⟨C, hCpos, hC⟩ :=
      hfr3 δ hδ hδ3 (Fa3Proof.hall_input riemannHypothesis hδ) 1 zero_lt_one
    have ha_pos : 0 < (a : ℝ) := by exact_mod_cast ha
    let D₀ : ℕ := max 1 ⌈(C * (a : ℝ) / ε) ^ 4⌉₊
    refine ⟨D₀, le_max_left _ _, ?_⟩
    intro D hD
    refine ⟨4, by norm_num, ?_⟩
    intro X H hX hHlo hHhi
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hH1 : (1 : ℝ) ≤ H :=
      (Real.one_le_rpow hX1 hδ.le).trans hHlo
    have hD1 : 1 ≤ D := (le_max_left 1 _).trans hD
    have hbound := (hC a D ha hD1).2 X H hX hH1 hHhi
    have hD_ge : (C * (a : ℝ) / ε) ^ 4 ≤ (D : ℝ) := by
      have hceil : (C * (a : ℝ) / ε) ^ 4 ≤ (⌈(C * (a : ℝ) / ε) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : ⌈(C * (a : ℝ) / ε) ^ 4⌉₊ ≤ D := (le_max_right 1 _).trans hD
      exact hceil.trans (Nat.cast_le.mpr hnat)
    exact hbound.trans
      (Fa3Proof.fa3_scale hCpos ha_pos hε (by linarith only [hX]) hD1 hD_ge)
