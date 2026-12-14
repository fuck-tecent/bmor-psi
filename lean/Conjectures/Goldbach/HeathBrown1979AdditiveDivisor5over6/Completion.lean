import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound

open Finset
open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

namespace HeathBrown1979

noncomputable section

private theorem complete_weil_nat (q : ℕ) [NeZero q] (m n : ℕ) :
    ‖completeKloosterman q (m : ZMod q) (n : ℤ)‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt ((Nat.gcd (Nat.gcd m n) q : ℝ) * (q : ℝ)) := by
  have h := Conjectures.SieveParity.KloostermanGeneralWeilBound q m n (NeZero.pos q)
  simp only [NeZero.ne q, dite_false] at h
  convert h using 2
  rw [completeKloosterman_eq_sum_units]
  refine sum_congr rfl fun x _ => ?_
  have hcast :
      (m : ZMod q) * (x : ZMod q) + (n : ℤ) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) =
        (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) :
          ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast
  rw [mul_div_assoc]

def weilEnvelope (q : ℕ) (d : ℤ) : ℝ :=
  (q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.natAbs : ℝ) * (q : ℝ))

theorem weilEnvelope_nonneg (q : ℕ) (d : ℤ) : 0 ≤ weilEnvelope q d := by
  unfold weilEnvelope
  positivity

theorem norm_complete_reciprocal_le (q : ℕ) [NeZero q] (d : ℤ) (m : ZMod q) :
    ‖completeKloosterman q m d‖ ≤ weilEnvelope q d := by
  let n := (d : ZMod q).val
  have h := complete_weil_nat q m.val n
  rw [ZMod.natCast_zmod_val] at h
  have hn : (((n : ℤ) : ZMod q)) = (d : ZMod q) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have he : completeKloosterman q m (n : ℤ) = completeKloosterman q m d := by
    simp only [completeKloosterman, reciprocalPhase, hn]
  rw [he] at h
  refine h.trans ?_
  have hg : Nat.gcd (Nat.gcd m.val n) q ∣ q.gcd d.natAbs := by
    let g := Nat.gcd (Nat.gcd m.val n) q
    have hq : g ∣ q := Nat.gcd_dvd_right _ _
    have hgn : g ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hgz : (g : ℤ) ∣ (n : ℤ) := by exact_mod_cast hgn
    have hqd : (q : ℤ) ∣ d - (n : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hn, sub_self]
    have hgq : (g : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq
    have hgdz : (g : ℤ) ∣ d := by
      simpa only [sub_add_cancel] using dvd_add (hgq.trans hqd) hgz
    exact Nat.dvd_gcd hq (Int.natCast_dvd.mp hgdz)
  have hpos : 0 < q.gcd d.natAbs := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
  unfold weilEnvelope
  gcongr
  exact Nat.le_of_dvd hpos hg

/-- Fourier completion of an interval with a linear character. -/
theorem norm_modulated_reciprocal_le (q : ℕ) [NeZero q] (d : ℤ)
    (m : ZMod q) (A L : ℕ) (hL : L ≤ q) :
    ‖∑ j ∈ range L, ZMod.stdAddChar (m * ((A + j : ℕ) : ZMod q)) *
      reciprocalPhase q d ((A + j : ℕ) : ZMod q)‖ ≤
      (3 + 2 * Real.log q) * weilEnvelope q d := by
  classical
  let B := weilEnvelope q d
  have hB : 0 ≤ B := weilEnvelope_nonneg _ _
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have he :
      (∑ j ∈ range L, ZMod.stdAddChar (m * ((A + j : ℕ) : ZMod q)) *
        reciprocalPhase q d ((A + j : ℕ) : ZMod q)) =
      (q : ℂ)⁻¹ * ∑ k : ZMod q, intervalFourier q (A : ℤ) L (m + k) *
        completeKloosterman q (-k) d := by
    unfold intervalFourier
    simp_rw [reciprocalPhase_fourier, mul_left_comm (ZMod.stdAddChar _), ← mul_sum]
    congr 1
    rw [show (∑ j ∈ range L, ZMod.stdAddChar (m * ((A + j : ℕ) : ZMod q)) *
        (∑ k : ZMod q, ZMod.stdAddChar (k * ((A + j : ℕ) : ZMod q)) *
          completeKloosterman q (-k) d)) =
        ∑ j ∈ range L, ∑ k : ZMod q, ZMod.stdAddChar (m * ((A + j : ℕ) : ZMod q)) *
          (ZMod.stdAddChar (k * ((A + j : ℕ) : ZMod q)) *
            completeKloosterman q (-k) d) by
      exact sum_congr rfl fun j _ => by rw [mul_sum]]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Int.cast_natCast, add_mul, AddChar.map_add_eq_mul]
    ring
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ k : ZMod q, ‖intervalFourier q (A : ℤ) L (m + k)‖ * B := by
      gcongr
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_complete_reciprocal_le q d (-k)) (norm_nonneg _)
    _ = (q : ℝ)⁻¹ * (∑ k : ZMod q, ‖intervalFourier q (A : ℤ) L k‖) * B := by
      rw [← sum_mul]
      have hshift : (∑ i : ZMod q, ‖intervalFourier q (A : ℤ) L (m + i)‖) =
          ∑ i : ZMod q, ‖intervalFourier q (A : ℤ) L i‖ :=
        Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)
      rw [hshift]
      ring
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      gcongr
      exact intervalFourier_lone (A : ℤ) L hL
    _ = _ := by dsimp [B]; field_simp

private def coefficient (q : ℕ) [NeZero q] (v : ZMod q → ℂ) (k : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft v k

private theorem coefficient_inversion (q : ℕ) [NeZero q] (v : ZMod q → ℂ) (x : ZMod q) :
    v x = ∑ k : ZMod q, ZMod.stdAddChar (k * x) * coefficient q v k := by
  have h := congrFun (ZMod.dft.symm_apply_apply v) x
  simpa only [ZMod.invDFT_apply, smul_eq_mul, coefficient, mul_sum, mul_left_comm] using h.symm

private theorem coefficient_difference (q : ℕ) [NeZero q] (v : ZMod q → ℂ) (k : ZMod q) :
    coefficient q (fun x => v (x + 1) - v x) k =
      (ZMod.stdAddChar k - 1) * coefficient q v k := by
  let T (x : ZMod q) := ZMod.stdAddChar (-(x * k))
  have h : (∑ x : ZMod q, T x * v (x + 1)) =
      ZMod.stdAddChar k * ∑ x : ZMod q, T x * v x := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun x => ?_
    change T x * v (x + 1) = ZMod.stdAddChar k * (T (x + 1) * v (x + 1))
    have ht : k + -((x + 1) * k) = -(x * k) := by ring
    rw [← mul_assoc]
    dsimp only [T]
    rw [← AddChar.map_add_eq_mul, ht]
  have hf : ZMod.dft (fun x => v (x + 1) - v x) k =
      ZMod.stdAddChar k * ZMod.dft v k - ZMod.dft v k := by
    simp only [ZMod.dft_apply, smul_eq_mul]
    simp_rw [mul_sub, sum_sub_distrib]
    change (∑ x : ZMod q, T x * v (x + 1)) - (∑ x : ZMod q, T x * v x) =
      ZMod.stdAddChar k * (∑ x : ZMod q, T x * v x) - (∑ x : ZMod q, T x * v x)
    rw [h]
  unfold coefficient
  rw [hf]
  ring

/-- Parseval for coefficients normalized by the length of the period. -/
private theorem coefficient_parseval (q : ℕ) [NeZero q] (v : ZMod q → ℂ) :
    (∑ k : ZMod q, ‖coefficient q v k‖ ^ 2) =
      (q : ℝ)⁻¹ * ∑ x : ZMod q, ‖v x‖ ^ 2 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc : (q : ℂ) * (∑ k : ZMod q, star (coefficient q v k) * coefficient q v k) =
      ∑ x : ZMod q, star (v x) * v x := by
    symm
    calc
      (∑ x : ZMod q, star (v x) * v x) =
        ∑ x : ZMod q, star (v x) *
          (∑ k : ZMod q, ZMod.stdAddChar (k * x) * coefficient q v k) := by
        exact sum_congr rfl fun x _ => congrArg (star (v x) * ·) (coefficient_inversion q v x)
      _ = (q : ℂ) * (∑ k : ZMod q, star (coefficient q v k) * coefficient q v k) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        have hk : (∑ x : ZMod q, ZMod.stdAddChar (k * x) * star (v x)) =
            star (ZMod.dft v k) := by
          simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
          apply sum_congr rfl
          intro x _
          rw [mul_comm, mul_comm k x, AddChar.map_neg_eq_inv,
            Complex.inv_eq_conj (stdAddChar_norm _)]
          simp
        simp_rw [← mul_assoc (star (v _)), mul_comm (star (v _))]
        rw [← sum_mul, hk, coefficient]
        simp only [star_mul, star_inv₀, star_natCast]
        field_simp
  have hr := congrArg Complex.re hc
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  have hqr : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [inv_mul_eq_div]
  exact (eq_div_iff hqr.ne').2 (by linarith)

private def frequencyDistance (q : ℕ) (k : ZMod q) : ℝ :=
  min (k.val : ℝ) ((q : ℝ) - k.val)

private theorem frequencyDistance_nonneg (q : ℕ) [NeZero q] (k : ZMod q) :
    0 ≤ frequencyDistance q k := by
  exact le_min (by positivity) (sub_nonneg.mpr (by exact_mod_cast (ZMod.val_lt k).le))

private theorem frequencyDistance_le_character (q : ℕ) [NeZero q] (k : ZMod q) :
    frequencyDistance q k ≤ (q : ℝ) * ‖ZMod.stdAddChar k - 1‖ := by
  have h := @stdAddChar_sub_one_lower q _ k.val (ZMod.val_lt k).le
  rw [ZMod.natCast_zmod_val] at h
  have hh := frequencyDistance_nonneg q k
  unfold frequencyDistance at hh ⊢
  linarith

private theorem sum_reciprocal_square_shift (D : ℝ) (hD : 0 < D) (n : ℕ) :
    (∑ j ∈ range n, (D / (D + (j : ℝ) + 1)) ^ 2) ≤ D - D ^ 2 / (D + n) := by
  induction n with
  | zero => simp [hD.ne', pow_two]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hp : 0 < D + (n : ℝ) := by positivity
    have hp' : 0 < D + (n : ℝ) + 1 := by positivity
    have ht : (D / (D + (n : ℝ) + 1)) ^ 2 ≤
        D ^ 2 / (D + n) - D ^ 2 / (D + (n : ℝ) + 1) := by
      field_simp
      nlinarith [sq_nonneg D]
    rw [← add_assoc]
    linarith

private theorem sum_reciprocal_square (D : ℝ) (hD : 0 < D) (n : ℕ) :
    (∑ j ∈ range n, (D / (D + (j : ℝ))) ^ 2) ≤ 1 + D := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, add_zero, div_self hD.ne', one_pow]
    have h := sum_reciprocal_square_shift D hD n
    simp only [add_assoc] at h
    simpa only [add_comm] using add_le_add_left (h.trans (sub_le_self _ (by positivity))) 1

private theorem zmod_sum_range (q : ℕ) [NeZero q] (F : ZMod q → ℝ) :
    (∑ k : ZMod q, F k) = ∑ j ∈ range q, F (j : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => congrArg F (ZMod.natCast_zmod_val i).symm

private theorem weight_reciprocal_sq_le (q : ℕ) [NeZero q] (D : ℝ) (hD : 1 ≤ D) :
    (∑ k : ZMod q, ((1 + frequencyDistance q k / D)⁻¹) ^ 2) ≤ 4 * D := by
  have h0 : 0 < D := by linarith
  rw [zmod_sum_range]
  have hcompare (j : ℕ) (hj : j < q) :
      ((1 + frequencyDistance q (j : ZMod q) / D)⁻¹) ^ 2 ≤
        (D / (D + (j : ℝ))) ^ 2 + (D / (D + ((q - j : ℕ) : ℝ))) ^ 2 := by
    unfold frequencyDistance
    rw [ZMod.val_natCast_of_lt hj, Nat.cast_sub hj.le]
    have hjq : (j : ℝ) ≤ q := by exact_mod_cast hj.le
    rw [min_def]
    split_ifs
    · have he : (1 + (j : ℝ) / D)⁻¹ = D / (D + (j : ℝ)) := by
        have hp : 0 < D + (j : ℝ) := by positivity
        field_simp
      rw [he]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have he : (1 + ((q : ℝ) - j) / D)⁻¹ = D / (D + ((q : ℝ) - j)) := by
        have hp : 0 < D + ((q : ℝ) - j) := by linarith
        field_simp
      rw [he]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hreflect :
      (∑ j ∈ range q, (D / (D + ((q - j : ℕ) : ℝ))) ^ 2) =
        ∑ j ∈ range q, (D / (D + (j : ℝ) + 1)) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => (D / (D + ((q - j : ℕ) : ℝ))) ^ 2) q]
    refine sum_congr rfl fun j hj => ?_
    have hjq := mem_range.mp hj
    rw [show q - (q - 1 - j) = j + 1 by omega, Nat.cast_add, Nat.cast_one, add_assoc]
  calc
    _ ≤ ∑ j ∈ range q, ((D / (D + (j : ℝ))) ^ 2 +
        (D / (D + ((q - j : ℕ) : ℝ))) ^ 2) :=
      sum_le_sum fun j hj => hcompare j (mem_range.mp hj)
    _ ≤ (1 + D) + D := by
      rw [sum_add_distrib, hreflect]
      exact add_le_add (sum_reciprocal_square D h0 q)
        ((sum_reciprocal_square_shift D h0 q).trans (sub_le_self _ (by positivity)))
    _ ≤ _ := by linarith

private theorem energy_le (q : ℕ) [NeZero q] (v : ZMod q → ℂ) (K : ℝ) (_hK : 0 ≤ K)
    (hv : ∀ x, ‖v x‖ ≤ K) :
    (∑ k : ZMod q, ‖coefficient q v k‖ ^ 2) ≤ K ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [coefficient_parseval]
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ x : ZMod q, K ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
    _ = _ := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp

private theorem weighted_energy_le (q : ℕ) [NeZero q] (v : ZMod q → ℂ)
    (D : ℝ) (hD : 1 ≤ D) (hv : ∀ x, ‖v x‖ ≤ 1)
    (hdiff : ∀ x, ‖v (x + 1) - v x‖ ≤ D / q) :
    (∑ k : ZMod q, ((1 + frequencyDistance q k / D) * ‖coefficient q v k‖) ^ 2) ≤ 4 := by
  let dv : ZMod q → ℂ := fun x => v (x + 1) - v x
  have h0 : 0 < D := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hV : (∑ k : ZMod q, ‖coefficient q v k‖ ^ 2) ≤ 1 := by
    simpa only [one_pow] using energy_le q v 1 (by norm_num) hv
  have hDV : (∑ k : ZMod q, ‖coefficient q dv k‖ ^ 2) ≤ (D / q) ^ 2 :=
    energy_le q dv (D/q) (by positivity) hdiff
  calc
    _ ≤ ∑ k : ZMod q, (2 * ‖coefficient q v k‖ ^ 2 +
        2 * ((q : ℝ) / D) ^ 2 * ‖coefficient q dv k‖ ^ 2) := by
      apply sum_le_sum
      intro k _
      have hdf : ‖coefficient q dv k‖ =
          ‖ZMod.stdAddChar k - 1‖ * ‖coefficient q v k‖ := by
        dsimp only [dv]
        rw [coefficient_difference, norm_mul]
      have hc : (1 + frequencyDistance q k / D) * ‖coefficient q v k‖ ≤
          ‖coefficient q v k‖ + ((q : ℝ) / D) * ‖coefficient q dv k‖ := by
        rw [hdf, add_mul, one_mul]
        apply add_le_add_right
        calc
          _ ≤ ((q : ℝ) * ‖ZMod.stdAddChar k - 1‖ / D) * ‖coefficient q v k‖ :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right h0).2
              (frequencyDistance_le_character q k)) (norm_nonneg _)
          _ = _ := by ring
      have hc0 : 0 ≤ (1 + frequencyDistance q k / D) * ‖coefficient q v k‖ :=
        mul_nonneg (by linarith [div_nonneg (frequencyDistance_nonneg q k) h0.le])
          (norm_nonneg _)
      exact (pow_le_pow_left₀ hc0 hc 2).trans (by
        nlinarith [sq_nonneg (‖coefficient q v k‖ - ((q : ℝ) / D) * ‖coefficient q dv k‖)])
    _ = 2 * (∑ k : ZMod q, ‖coefficient q v k‖ ^ 2) +
        2 * ((q : ℝ) / D) ^ 2 * (∑ k : ZMod q, ‖coefficient q dv k‖ ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * 1 + 2 * ((q : ℝ) / D) ^ 2 * (D / q) ^ 2 := by gcongr
    _ = _ := by field_simp; norm_num

/-- A finite difference controls the coefficient sum by the square root of its scale. -/
private theorem coefficient_lone_le (q : ℕ) [NeZero q] (v : ZMod q → ℂ)
    (D : ℝ) (hD : 1 ≤ D) (hv : ∀ x, ‖v x‖ ≤ 1)
    (hdiff : ∀ x, ‖v (x + 1) - v x‖ ≤ D / q) :
    (∑ k : ZMod q, ‖coefficient q v k‖) ≤ 4 * Real.sqrt D := by
  let W (k : ZMod q) := 1 + frequencyDistance q k / D
  have hW (k : ZMod q) : 0 < W k := by
    dsimp [W]
    linarith [div_nonneg (frequencyDistance_nonneg q k) (show 0 ≤ D by linarith)]
  calc
    _ = ∑ k : ZMod q, (W k)⁻¹ * (W k * ‖coefficient q v k‖) := by
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hW k).ne', one_mul]
    _ ≤ Real.sqrt (∑ k : ZMod q, ((W k)⁻¹) ^ 2) *
        Real.sqrt (∑ k : ZMod q, (W k * ‖coefficient q v k‖) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (4 * D) * Real.sqrt 4 := by
      gcongr
      · exact weight_reciprocal_sq_le q D hD
      · exact weighted_energy_le q v D hD hv hdiff
    _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num; ring

/-- Reflect the short interval in the period and keep the middle values constant. -/
private def reflectedIndex (q L i : ℕ) : ℕ :=
  min (L - 1) (min i (q - i))

private theorem reflectedIndex_lt (q L i : ℕ) (hL : 0 < L) :
    reflectedIndex q L i < L := by
  exact (min_le_left _ _).trans_lt (by omega)

private theorem reflectedIndex_succ (q L i : ℕ) (hi : i < q) (hqL : 2 * L ≤ q) :
    let j := if i + 1 < q then i + 1 else 0
    reflectedIndex q L j ≤ reflectedIndex q L i + 1 ∧
      reflectedIndex q L i ≤ reflectedIndex q L j + 1 := by
  dsimp [reflectedIndex]
  simp only [min_def]
  split_ifs <;> omega

private theorem norm_reflected_weight (q : ℕ) [NeZero q] (A L : ℕ) (hL : 0 < L)
    (hqL : 2 * L ≤ q) (w : ℕ → ℂ) (D : ℝ) (hD : 1 ≤ D)
    (hw : ∀ j < L, ‖w (A + j)‖ ≤ 1)
    (hdiff : ∀ j, j + 1 < L → ‖w (A + j + 1) - w (A + j)‖ ≤ D / q) :
    ∃ v : ZMod q → ℂ, (∀ j < L, v ((A + j : ℕ) : ZMod q) = w (A + j)) ∧
      (∀ x, ‖v x‖ ≤ 1) ∧ (∀ x, ‖v (x + 1) - v x‖ ≤ D / q) := by
  let v : ZMod q → ℂ := fun x => w (A + reflectedIndex q L (x - (A : ZMod q)).val)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j hj
    have he : (((A + j : ℕ) : ZMod q) - (A : ZMod q)) = (j : ZMod q) := by
      push_cast
      ring
    dsimp only [v]
    rw [he, ZMod.val_natCast_of_lt (show j < q by omega)]
    congr 2
    unfold reflectedIndex
    rw [min_eq_left (show j ≤ q - j by omega), min_eq_right (show j ≤ L - 1 by omega)]
  · intro x
    exact hw _ (reflectedIndex_lt q L _ hL)
  · intro x
    let z := x - (A : ZMod q)
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hq2 : 1 < q := by omega
    have hzq := ZMod.val_lt z
    have hval : (z + 1).val = if z.val + 1 < q then z.val + 1 else 0 := by
      rw [ZMod.val_add, show (1 : ZMod q).val = 1 by
        simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt hq2)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show z.val + 1 = q by omega, Nat.mod_self]
    have hh := reflectedIndex_succ q L z.val hzq hqL
    rw [← hval] at hh
    let i := reflectedIndex q L z.val
    let j := reflectedIndex q L (z + 1).val
    have hi : i < L := reflectedIndex_lt q L _ hL
    have hj : j < L := reflectedIndex_lt q L _ hL
    have hij : j ≤ i + 1 ∧ i ≤ j + 1 := hh
    have hshift : x + 1 - (A : ZMod q) = z + 1 := by dsimp [z]; ring
    dsimp only [v]
    rw [hshift]
    change ‖w (A + j) - w (A + i)‖ ≤ D / q
    have he : j = i ∨ j = i + 1 ∨ i = j + 1 := by omega
    rcases he with he | he | he
    · rw [he, sub_self, norm_zero]
      positivity
    · rw [he, ← add_assoc]
      exact hdiff i (by omega)
    · rw [he, norm_sub_rev, ← add_assoc]
      exact hdiff j (by omega)

/-- Completion for a short interval with a bounded weight and a bound on adjacent differences. -/
theorem norm_weighted_modulated_reciprocal_le (q : ℕ) [NeZero q] (d : ℤ) (m : ZMod q)
    (A L : ℕ) (hL : 2 * L ≤ q) (w : ℕ → ℂ) (D : ℝ) (hD : 1 ≤ D)
    (hw : ∀ j < L, ‖w (A + j)‖ ≤ 1)
    (hdiff : ∀ j, j + 1 < L → ‖w (A + j + 1) - w (A + j)‖ ≤ D / q) :
    ‖∑ j ∈ range L, w (A + j) * (ZMod.stdAddChar (m * ((A + j : ℕ) : ZMod q)) *
        reciprocalPhase q d ((A + j : ℕ) : ZMod q))‖ ≤
      (4 * Real.sqrt D) * (3 + 2 * Real.log q) * weilEnvelope q d := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hbound : 0 ≤ (3 + 2 * Real.log q) * weilEnvelope q d :=
    mul_nonneg (by linarith) (weilEnvelope_nonneg q d)
  by_cases hL0 : L = 0
  · simp only [hL0, range_zero, sum_empty, norm_zero]
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hbound
  obtain ⟨v, hv, hvnorm, hvdiff⟩ := norm_reflected_weight q A L (by omega) hL w D hD hw hdiff
  let inner (k : ZMod q) :=
    ∑ j ∈ range L, ZMod.stdAddChar ((m + k) * ((A + j : ℕ) : ZMod q)) *
      reciprocalPhase q d ((A + j : ℕ) : ZMod q)
  have he :
      (∑ j ∈ range L, w (A + j) * (ZMod.stdAddChar (m * ((A + j : ℕ) : ZMod q)) *
        reciprocalPhase q d ((A + j : ℕ) : ZMod q))) =
      ∑ k : ZMod q, coefficient q v k * inner k := by
    calc
      _ = ∑ j ∈ range L, ∑ k : ZMod q, coefficient q v k *
          (ZMod.stdAddChar ((m + k) * ((A + j : ℕ) : ZMod q)) *
            reciprocalPhase q d ((A + j : ℕ) : ZMod q)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [← hv j (mem_range.mp hj), coefficient_inversion q v ((A + j : ℕ) : ZMod q), sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [add_mul, AddChar.map_add_eq_mul]
        ring
      _ = _ := by rw [sum_comm]; simp only [inner, mul_sum]
  rw [he]
  calc
    _ ≤ ∑ k : ZMod q, ‖coefficient q v k‖ *
        ((3 + 2 * Real.log q) * weilEnvelope q d) := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_modulated_reciprocal_le q d (m + k) A L (by omega)) (norm_nonneg _)
    _ = (∑ k : ZMod q, ‖coefficient q v k‖) *
        ((3 + 2 * Real.log q) * weilEnvelope q d) := by rw [sum_mul]
    _ ≤ (4 * Real.sqrt D) * ((3 + 2 * Real.log q) * weilEnvelope q d) :=
      mul_le_mul_of_nonneg_right (coefficient_lone_le q v D hD hvnorm hvdiff) hbound
    _ = _ := by ring

theorem norm_weighted_reciprocal_le (q : ℕ) [NeZero q] (d : ℤ)
    (A L : ℕ) (hL : 2 * L ≤ q) (w : ℕ → ℂ) (D : ℝ) (hD : 1 ≤ D)
    (hw : ∀ j < L, ‖w (A + j)‖ ≤ 1)
    (hdiff : ∀ j, j + 1 < L → ‖w (A + j + 1) - w (A + j)‖ ≤ D / q) :
    ‖∑ j ∈ range L, w (A + j) * reciprocalPhase q d ((A + j : ℕ) : ZMod q)‖ ≤
      (4 * Real.sqrt D) * (3 + 2 * Real.log q) * weilEnvelope q d := by
  simpa only [zero_mul, AddChar.map_zero_eq_one, one_mul] using
    norm_weighted_modulated_reciprocal_le q d 0 A L hL w D hD hw hdiff

end

end HeathBrown1979
