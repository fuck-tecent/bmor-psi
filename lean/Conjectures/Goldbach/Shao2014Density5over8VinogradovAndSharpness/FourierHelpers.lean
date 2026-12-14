import Mathlib
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Transference

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Complex exponential e(t) = exp(2 * pi * i * t). -/
def eExp (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

/-- W-tricked von Mangoldt function on ZMod M. -/
def wtrickedLambda (W b M : ℕ) (x : G M) : ℝ :=
  ((Nat.totient W : ℝ) / (W : ℝ)) * ArithmeticFunction.vonMangoldt (W * x.val + b)

lemma eExp_add (s t : ℝ) : eExp (s + t) = eExp s * eExp t := by
  unfold eExp
  push_cast
  rw [mul_add, Complex.exp_add]

lemma eExp_zero : eExp 0 = 1 := by
  simp [eExp]

lemma eExp_int (k : ℤ) : eExp (k : ℝ) = 1 := by
  unfold eExp
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨k, by push_cast; ring⟩

lemma eExp_nat_mul (t : ℝ) (n : ℕ) : eExp ((n : ℝ) * t) = eExp t ^ n := by
  unfold eExp
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (t : ℂ)) =
    (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) by ring]
  exact Complex.exp_nat_mul _ _

lemma eExp_norm (t : ℝ) : ‖eExp t‖ = 1 := by
  unfold eExp
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eExp_sub_one_le (t : ℝ) : ‖eExp t - 1‖ ≤ 2 * Real.pi * |t| := by
  have hθ : eExp t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold eExp; push_cast; congr 1; ring
  rw [hθ]
  let θ : ℝ := 2 * Real.pi * t
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hle : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : |θ / 2| = Real.pi * |t| := by
    dsimp only [θ]
    rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul, abs_of_pos Real.pi_pos]
  linarith

lemma ch_eq_eExp {M : ℕ} [NeZero M] (r x : G M) :
    ch r x = eExp (-(r.val : ℝ) / (M : ℝ) * (x.val : ℝ)) := by
  have h1 : ch r x = ZMod.stdAddChar ((-(r.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod M) := by
    unfold ch
    congr 1
    push_cast
    simp
  rw [h1, ZMod.stdAddChar_coe]
  unfold eExp
  congr 1
  push_cast
  ring

lemma eExp_eq_one_iff_int (t : ℝ) : eExp t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  unfold eExp
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (t : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
    exact_mod_cast hmul
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma eExp_sum_range_eq_zero {q : ℕ} (hq : 2 ≤ q) {a : ℤ}
    (hcop : Nat.Coprime (Int.natAbs a) q) :
    ∑ u ∈ Finset.range q, eExp ((a : ℝ) * (u : ℝ) / (q : ℝ)) = 0 := by
  let z : ℂ := eExp ((a : ℝ) / (q : ℝ))
  have hsum : ∑ u ∈ Finset.range q, eExp ((a : ℝ) * (u : ℝ) / (q : ℝ)) =
      ∑ u ∈ Finset.range q, z ^ u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (a : ℝ) * (u : ℝ) / (q : ℝ) = (u : ℝ) * ((a : ℝ) / (q : ℝ)) by ring, eExp_nat_mul]
  rw [hsum]
  have hz_ne : z ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := (eExp_eq_one_iff_int _).mp h1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have ha_eq : (a : ℝ) = (k : ℝ) * (q : ℝ) := (div_eq_iff hq_pos.ne').mp hk
    have ha_int : a = k * (q : ℤ) := by exact_mod_cast ha_eq
    have hdvd : q ∣ Int.natAbs a := by
      rw [ha_int, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left q (Int.natAbs k)
    have hgcd := Nat.dvd_gcd hdvd (dvd_refl q)
    rw [hcop.gcd_eq_one] at hgcd
    have := Nat.le_of_dvd one_pos hgcd
    omega
  have hzq : z ^ q = 1 := by
    dsimp only [z]
    rw [← eExp_nat_mul]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [mul_div_cancel₀ _ hq0]
    exact eExp_int a
  have hgeom := geom_sum_mul z q
  rw [hzq, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- Dirichlet approximation theorem via pigeonhole on Fin (Q + 1) -> Fin Q. -/
lemma dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime (Int.natAbs a) q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let f : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      have hlt : Int.fract ((k.val : ℝ) * α) < 1 := Int.fract_lt_one _
      have hmul : (Q : ℝ) * Int.fract ((k.val : ℝ) * α) < (Q : ℝ) := by nlinarith
      exact Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _)) |>.mpr hmul⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hex : ∃ (u v : Fin (Q + 1)), u.val < v.val ∧ f u = f v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hfeq⟩
    · exact ⟨j, i, hgt, hfeq.symm⟩
  obtain ⟨u, v, huv, hfuv⟩ := hex
  let q₀ : ℕ := v.val - u.val
  let a₀ : ℤ := ⌊(v.val : ℝ) * α⌋ - ⌊(u.val : ℝ) * α⌋
  have hq0_pos : 1 ≤ q₀ := by omega
  have hq0_le : q₀ ≤ Q := by omega
  have hfl_eq : ⌊(Q : ℝ) * Int.fract ((u.val : ℝ) * α)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((v.val : ℝ) * α)⌋₊ := congrArg Fin.val hfuv
  have hdiff_fract : |Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    have h1 := Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg ((u.val : ℝ) * α)))
    have h2 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((u.val : ℝ) * α))
    have h3 := Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg ((v.val : ℝ) * α)))
    have h4 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((v.val : ℝ) * α))
    rw [hfl_eq] at h1 h2
    have habsQ : |(Q : ℝ) * Int.fract ((v.val : ℝ) * α) -
        (Q : ℝ) * Int.fract ((u.val : ℝ) * α)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hfac : (Q : ℝ) * (Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α)) =
        (Q : ℝ) * Int.fract ((v.val : ℝ) * α) - (Q : ℝ) * Int.fract ((u.val : ℝ) * α) := by ring
    rw [le_div_iff₀ hQpos, mul_comm, ← abs_of_pos hQpos, ← abs_mul, hfac]
    exact habsQ
  have hqa_eq : (q₀ : ℝ) * α - (a₀ : ℝ) =
      Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α) := by
    have hq0R : (q₀ : ℝ) = (v.val : ℝ) - (u.val : ℝ) := by
      dsimp only [q₀]; rw [Nat.cast_sub huv.le]
    have ha0R : (a₀ : ℝ) = (⌊(v.val : ℝ) * α⌋ : ℝ) - (⌊(u.val : ℝ) * α⌋ : ℝ) := by
      dsimp only [a₀]; push_cast; ring
    rw [hq0R, ha0R, Int.fract, Int.fract]
    ring
  let d : ℕ := Nat.gcd (Int.natAbs a₀) q₀
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd_dvd_q0 : d ∣ q₀ := Nat.gcd_dvd_right _ _
  have hd_dvd_a0_nat : d ∣ Int.natAbs a₀ := Nat.gcd_dvd_left _ _
  have hd_dvd_a0 : (d : ℤ) ∣ a₀ := Int.natCast_dvd.mpr hd_dvd_a0_nat
  let q : ℕ := q₀ / d
  let a : ℤ := a₀ / (d : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_q0) hd_pos
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ d).trans hq0_le
  have hcop : Nat.Coprime (Int.natAbs a) q := by
    have habs_a : Int.natAbs a = Int.natAbs a₀ / d := by
      dsimp only [a]
      rw [Int.natAbs_ediv_of_dvd hd_dvd_a0, Int.natAbs_natCast]
    rw [habs_a]
    exact Nat.coprime_div_gcd_div_gcd hd_pos
  have hfrac_eq : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hq0_eq : (q₀ : ℝ) = (d : ℝ) * (q : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_dvd_q0).symm
    have ha0_eq : (a₀ : ℝ) = (d : ℝ) * (a : ℝ) := by
      have : a₀ = (d : ℤ) * a := (Int.mul_ediv_cancel' hd_dvd_a0).symm
      exact_mod_cast this
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [hq0_eq, ha0_eq]
    field_simp [hdR, hqR]
  refine ⟨a, q, hq_pos, hq_le, hcop, ?_⟩
  rw [hfrac_eq]
  have hq0R_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h1 : |α - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) := by
    have hinner : α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) := by
      field_simp [hq0R_pos.ne']
    rw [hinner, abs_div, abs_of_pos hq0R_pos]
  rw [h1, hqa_eq]
  calc |Int.fract ((v.val : ℝ) * α) - Int.fract ((u.val : ℝ) * α)| / (q₀ : ℝ)
      ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right hdiff_fract hq0R_pos.le
    _ = 1 / ((q₀ : ℝ) * (Q : ℝ)) := by field_simp [hq0R_pos.ne', hQpos.ne']
    _ ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
        refine one_div_le_one_div_of_le (mul_pos hqR_pos hQpos) ?_
        have hq_le_q0 : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ d
        nlinarith

/-- Summation by parts bound for weighted exponential sums on range M. -/
lemma abel_sum_bound (M : ℕ) (c : ℕ → ℝ) (β B : ℝ) (hB : 0 ≤ B)
    (hS : ∀ t < M, |∑ x ∈ Finset.range (t + 1), c x| ≤ B) :
    ‖∑ x ∈ Finset.range M, (c x : ℂ) * eExp (β * (x : ℝ))‖ ≤
      (1 + 2 * Real.pi * |β| * (M : ℝ)) * B := by
  cases M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero, mul_zero, add_zero,
      one_mul]
    exact hB
  | succ m =>
    let S : ℕ → ℝ := fun t => ∑ x ∈ Finset.range (t + 1), c x
    have hid : ∀ k : ℕ, ∑ x ∈ Finset.range (k + 1), (c x : ℂ) * eExp (β * (x : ℝ)) =
        (S k : ℂ) * eExp (β * (k : ℝ)) +
          ∑ t ∈ Finset.range k, (S t : ℂ) * (eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ))) := by
      intro k
      induction k with
      | zero =>
        simp [S]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hc : (c (k + 1) : ℂ) = (S (k + 1) : ℂ) - (S k : ℂ) := by
          dsimp only [S]
          rw [Finset.sum_range_succ]
          push_cast
          ring
        rw [hc]
        ring
    rw [hid m]
    have hstep : ∀ t : ℕ, ‖eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ))‖ ≤ 2 * Real.pi * |β| := by
      intro t
      have hfac : eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ)) =
          -(eExp (β * (t : ℝ)) * (eExp β - 1)) := by
        have harg : β * ((t + 1 : ℕ) : ℝ) = β * (t : ℝ) + β := by push_cast; ring
        rw [harg, eExp_add]
        ring
      rw [hfac, norm_neg, norm_mul, eExp_norm, one_mul]
      exact eExp_sub_one_le β
    have hsum_bd : ∑ t ∈ Finset.range m,
          ‖(S t : ℂ) * (eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ)))‖ ≤
        ∑ _t ∈ Finset.range m, (B * (2 * Real.pi * |β|)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hS t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))) (hstep t)
        (norm_nonneg _) hB
    calc ‖(S m : ℂ) * eExp (β * (m : ℝ)) +
            ∑ t ∈ Finset.range m, (S t : ℂ) * (eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ)))‖
        ≤ ‖(S m : ℂ) * eExp (β * (m : ℝ))‖ +
            ‖∑ t ∈ Finset.range m, (S t : ℂ) * (eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ)))‖ :=
          norm_add_le _ _
      _ ≤ B + ∑ t ∈ Finset.range m, ‖(S t : ℂ) * (eExp (β * (t : ℝ)) - eExp (β * ((t + 1 : ℕ) : ℝ)))‖ := by
          refine add_le_add ?_ (norm_sum_le _ _)
          rw [norm_mul, eExp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hS m (Nat.lt_succ_self m)
      _ ≤ B + ∑ _t ∈ Finset.range m, (B * (2 * Real.pi * |β|)) := by
          exact add_le_add le_rfl hsum_bd
      _ = B + (m : ℝ) * (B * (2 * Real.pi * |β|)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (1 + 2 * Real.pi * |β| * ((m + 1 : ℕ) : ℝ)) * B := by
          push_cast
          have hnn : 0 ≤ 2 * Real.pi * |β| * B := by positivity
          nlinarith

/-- Non-coprime residue classes carry only prime powers dividing W * q. -/
lemma noncoprime_vonMangoldt_sum_le {W b q c M : ℕ} (hW : 1 ≤ W) (hq : 1 ≤ q)
    (hbW : b < W) (hM : 1 ≤ M) (hnc : ¬ Nat.Coprime (W * c + b) (W * q)) :
    ∑ x ∈ (Finset.range M).filter (fun x => x % q = c % q),
        ArithmeticFunction.vonMangoldt (W * x + b) ≤
      ((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 (W * M) + 1 : ℕ) : ℝ) * Real.log ((W * M : ℕ) : ℝ) := by
  classical
  let A := (Finset.range M).filter (fun x => x % q = c % q)
  let nz := A.filter (fun x => ArithmeticFunction.vonMangoldt (W * x + b) ≠ 0)
  let T := (Finset.range (W * q + 1)) ×ˢ (Finset.range (Nat.log 2 (W * M) + 1))
  have hWM_pos : 0 < W * M := Nat.mul_pos hW hM
  have hlog_nn : 0 ≤ Real.log ((W * M : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hWM_pos)
  have hsub : nz.image (fun x => W * x + b) ⊆ T.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_filter] at hx
    have hmod : x % q = c % q := (Finset.mem_filter.mp hx.1).2
    have hxM : x < M := Finset.mem_range.mp (Finset.mem_filter.mp hx.1).1
    have hpp : IsPrimePow (W * x + b) := by
      by_contra hnot
      exact hx.2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he, hpe⟩ := hpp
    have hd_gt1 : 1 < Nat.gcd (W * c + b) (W * q) := by
      have hne1 : Nat.gcd (W * c + b) (W * q) ≠ 1 := hnc
      have hpos : 0 < Nat.gcd (W * c + b) (W * q) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hW hq)
      omega
    have hcong : (W * x + b) % (W * q) = (W * c + b) % (W * q) := by
      have h1 : (W * x) % (W * q) = (W * c) % (W * q) := by
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
      calc (W * x + b) % (W * q)
          = ((W * x) % (W * q) + b % (W * q)) % (W * q) := Nat.add_mod _ _ _
        _ = ((W * c) % (W * q) + b % (W * q)) % (W * q) := by rw [h1]
        _ = (W * c + b) % (W * q) := (Nat.add_mod _ _ _).symm
    have hd_dvd_x : Nat.gcd (W * c + b) (W * q) ∣ (W * x + b) := by
      have hd1 : Nat.gcd (W * c + b) (W * q) ∣ (W * c + b) := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (W * c + b) (W * q) ∣ (W * q) := Nat.gcd_dvd_right _ _
      have hmod0 : (W * c + b) % (W * q) % Nat.gcd (W * c + b) (W * q) = 0 := by
        rw [Nat.mod_mod_of_dvd _ hd2]
        exact Nat.mod_eq_zero_of_dvd hd1
      rw [← hcong, Nat.mod_mod_of_dvd _ hd2] at hmod0
      exact Nat.dvd_of_mod_eq_zero hmod0
    let r := (Nat.gcd (W * c + b) (W * q)).minFac
    have hr_pr : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_pe : r ∣ p ^ e := by
      rw [hpe]; exact dvd_trans (Nat.minFac_dvd _) hd_dvd_x
    have hr_eq_p : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp (hr_pr.dvd_of_dvd_pow hr_dvd_pe)
    have hp_dvd_Wq : p ∣ W * q := by
      rw [← hr_eq_p]; exact dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_le : p ≤ W * q := Nat.le_of_dvd (Nat.mul_pos hW hq) hp_dvd_Wq
    have hpe_le : p ^ e ≤ W * M := by
      rw [hpe]
      have h1 : W * x + b < W * (x + 1) := by rw [mul_add, mul_one]; omega
      have h2 : W * (x + 1) ≤ W * M := Nat.mul_le_mul_left W (by omega)
      omega
    have he_le : e ≤ Nat.log 2 (W * M) := by
      have h2e : 2 ^ e ≤ W * M := (Nat.pow_le_pow_left hp.two_le e).trans hpe_le
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) h2e
    refine Finset.mem_image.mpr ⟨(p, e), ?_, hpe⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun x => W * x + b) (nz : Set ℕ) := by
    intro x _ y _ hxy
    dsimp only at hxy
    have : W * x = W * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hW this
  have hcard : nz.card ≤ (W * q + 1) * (Nat.log 2 (W * M) + 1) := by
    calc nz.card
        = (nz.image (fun x => W * x + b)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (T.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
      _ = (W * q + 1) * (Nat.log 2 (W * M) + 1) := by simp [T]
  have hsum_eq : ∑ x ∈ A, ArithmeticFunction.vonMangoldt (W * x + b) =
      ∑ x ∈ nz, ArithmeticFunction.vonMangoldt (W * x + b) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnx => ?_
    by_contra hne
    exact hnx (Finset.mem_filter.mpr ⟨hx, hne⟩)
  rw [hsum_eq]
  calc ∑ x ∈ nz, ArithmeticFunction.vonMangoldt (W * x + b)
      ≤ ∑ _x ∈ nz, Real.log ((W * M : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxM : x < M := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hle : W * x + b ≤ W * M := by
          have h1 : W * x + b < W * (x + 1) := by rw [mul_add, mul_one]; omega
          have h2 : W * (x + 1) ≤ W * M := Nat.mul_le_mul_left W (by omega)
          omega
        by_cases h0 : W * x + b = 0
        · rw [h0, ArithmeticFunction.map_zero]; exact hlog_nn
        · exact (ArithmeticFunction.vonMangoldt_le_log).trans
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hle))
    _ = (nz.card : ℝ) * Real.log ((W * M : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 (W * M) + 1 : ℕ) : ℝ) * Real.log ((W * M : ℕ) : ℝ) := by
        have hcardR : (nz.card : ℝ) ≤ ((W * q + 1 : ℕ) : ℝ) * ((Nat.log 2 (W * M) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR hlog_nn

/-- W-tricked Ramanujan sum vanishes if gcd(q, W) > 1 and has norm <= 1 if gcd(q, W) = 1. -/
lemma wtricked_ramanujan_bound {W b q : ℕ} (hW : 1 ≤ W) (hcop_b : Nat.Coprime b W)
    (hq : 2 ≤ q) {a : ℤ} (hcop_a : Nat.Coprime (Int.natAbs a) q) :
    let R := ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime (W * c + b) (W * q)),
      eExp ((a : ℝ) * (c : ℝ) / (q : ℝ))
    (¬ Nat.Coprime q W → R = 0) ∧ (Nat.Coprime q W → ‖R‖ ≤ 1) := by
  classical
  have hcop_iff : ∀ c : ℕ, Nat.Coprime (W * c + b) (W * q) ↔ Nat.Coprime (W * c + b) q := by
    intro c
    have hW_c : Nat.Coprime (W * c + b) W := by
      have : Nat.Coprime b W := hcop_b
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] at this ⊢
      rwa [Nat.gcd_mul_left_add_right]
    exact ⟨fun h => h.coprime_dvd_right (dvd_mul_left q W), fun h => hW_c.mul_right h⟩
  have hR_eq : ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime (W * c + b) (W * q)),
        eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) =
      ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime (W * c + b) q),
        eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp [hcop_iff]
  dsimp only
  rw [hR_eq]
  constructor
  · -- Case 1: ¬ Nat.Coprime q W => sum = 0.
    intro hnc
    let P1 := q.primeFactors.filter (fun p => p ∣ W)
    let P2 := q.primeFactors.filter (fun p => ¬ p ∣ W)
    let q₁ : ℕ := ∏ p ∈ P1, p ^ (q.factorization p)
    let q₂ : ℕ := ∏ p ∈ P2, p ^ (q.factorization p)
    have hq_prod : q₁ * q₂ = q := by
      have hdisj : Disjoint P1 P2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : P1 ∪ P2 = q.primeFactors := by
        ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]; tauto
      calc q₁ * q₂
          = ∏ p ∈ P1 ∪ P2, p ^ (q.factorization p) := (Finset.prod_union hdisj).symm
        _ = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by rw [hunion]
        _ = q := by
            have h := Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
            rw [Finsupp.prod, Nat.support_factorization] at h
            exact h
    have hq1_pos : 0 < q₁ := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hq2_pos : 0 < q₂ := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hq1_ge2 : 2 ≤ q₁ := by
      have hd_gt1 : 1 < Nat.gcd q W := by
        have hne1 : Nat.gcd q W ≠ 1 := hnc
        have hpos : 0 < Nat.gcd q W := Nat.gcd_pos_of_pos_left W (by omega)
        omega
      let p := (Nat.gcd q W).minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_q : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left q W)
      have hp_dvd_W : p ∣ W := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right q W)
      have hp_mem : p ∈ P1 :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_q, by omega⟩, hp_dvd_W⟩
      have hfac_pos : 1 ≤ q.factorization p := by
        have hmem_supp : p ∈ q.factorization.support := by
          rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hp_mem).1
        have hne0 : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem_supp
        omega
      have hp_dvd_q1 : p ∣ q₁ :=
        dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp_mem)
      exact le_trans hp_pr.two_le (Nat.le_of_dvd hq1_pos hp_dvd_q1)
    have hcop_12 : Nat.Coprime q₁ q₂ := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun r hr => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hne : p ≠ r := by
        intro heq; subst heq
        exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hp).2
      exact ((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow _ _
    have hcop_Wc_q1 : ∀ c : ℕ, Nat.Coprime (W * c + b) q₁ := by
      intro c
      have hWcW : Nat.Coprime (W * c + b) W := by
        have : Nat.Coprime b W := hcop_b
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] at this ⊢
        rwa [Nat.gcd_mul_left_add_right]
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (hWcW.coprime_dvd_right (Finset.mem_filter.mp hp).2).pow_right _
    let φ : ℕ × ℕ → ℕ := fun u => (q₂ * u.1 + q₁ * u.2) % q
    have hφ_mem : ∀ u ∈ Finset.range q₁ ×ˢ Finset.range q₂, φ u ∈ Finset.range q := fun u _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hφ_inj : Set.InjOn φ ((Finset.range q₁ ×ˢ Finset.range q₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro u hu v hv heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hu hv
      dsimp only [φ] at heq
      have hmod1 : (q₂ * u.1) % q₁ = (q₂ * v.1) % q₁ := by
        have hq1_dvd : q₁ ∣ q := ⟨q₂, hq_prod.symm⟩
        have h1 := congrArg (fun n => n % q₁) heq
        rw [Nat.mod_mod_of_dvd _ hq1_dvd, Nat.mod_mod_of_dvd _ hq1_dvd] at h1
        simpa [Nat.add_mod] using h1
      have hmod2 : (q₁ * u.2) % q₂ = (q₁ * v.2) % q₂ := by
        have hq2_dvd : q₂ ∣ q := ⟨q₁, by rw [mul_comm, hq_prod]⟩
        have h2 := congrArg (fun n => n % q₂) heq
        rw [Nat.mod_mod_of_dvd _ hq2_dvd, Nat.mod_mod_of_dvd _ hq2_dvd] at h2
        simpa [Nat.add_mod] using h2
      have hu1 : u.1 = v.1 := by
        have : NeZero q₁ := ⟨by omega⟩
        have hcast : ((q₂ : ZMod q₁) * (u.1 : ZMod q₁)) = ((q₂ : ZMod q₁) * (v.1 : ZMod q₁)) := by
          have : ((q₂ * u.1 : ℕ) : ZMod q₁) = ((q₂ * v.1 : ℕ) : ZMod q₁) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod1
          simpa using this
        have hunit : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop_12.symm
        have heqZ : (u.1 : ZMod q₁) = (v.1 : ZMod q₁) := hunit.mul_left_cancel hcast
        have hval := congrArg ZMod.val heqZ
        rwa [ZMod.val_natCast_of_lt hu.1, ZMod.val_natCast_of_lt hv.1] at hval
      have hu2 : u.2 = v.2 := by
        have : NeZero q₂ := ⟨by omega⟩
        have hcast : ((q₁ : ZMod q₂) * (u.2 : ZMod q₂)) = ((q₁ : ZMod q₂) * (v.2 : ZMod q₂)) := by
          have : ((q₁ * u.2 : ℕ) : ZMod q₂) = ((q₁ * v.2 : ℕ) : ZMod q₂) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod2
          simpa using this
        have hunit : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop_12
        have heqZ : (u.2 : ZMod q₂) = (v.2 : ZMod q₂) := hunit.mul_left_cancel hcast
        have hval := congrArg ZMod.val heqZ
        rwa [ZMod.val_natCast_of_lt hu.2, ZMod.val_natCast_of_lt hv.2] at hval
      exact Prod.ext hu1 hu2
    have hφ_surj : (Finset.range q₁ ×ˢ Finset.range q₂).image φ = Finset.range q := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hφ_mem) ?_
      rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_range, hq_prod]
    rw [Finset.sum_filter, ← hφ_surj, Finset.sum_image hφ_inj, Finset.sum_product]
    have hterm : ∀ u₁ ∈ Finset.range q₁, ∀ u₂ ∈ Finset.range q₂,
        (if Nat.Coprime (W * φ (u₁, u₂) + b) q then eExp ((a : ℝ) * (φ (u₁, u₂) : ℝ) / (q : ℝ)) else 0) =
        eExp ((a : ℝ) * (u₁ : ℝ) / (q₁ : ℝ)) *
          (if Nat.Coprime (W * (q₁ * u₂) + b) q₂ then eExp ((a : ℝ) * (u₂ : ℝ) / (q₂ : ℝ)) else 0) := by
      intro u₁ _ u₂ _
      have hcop_eq : Nat.Coprime (W * φ (u₁, u₂) + b) q ↔ Nat.Coprime (W * (q₁ * u₂) + b) q₂ := by
        rw [← hq_prod, Nat.coprime_mul_iff_right]
        have hmod : (W * φ (u₁, u₂) + b) % q₂ = (W * (q₁ * u₂) + b) % q₂ := by
          have hq2_dvd : q₂ ∣ q := ⟨q₁, by rw [mul_comm, hq_prod]⟩
          have hφ2 : φ (u₁, u₂) % q₂ = (q₁ * u₂) % q₂ := by
            dsimp only [φ]; rw [Nat.mod_mod_of_dvd _ hq2_dvd, Nat.mul_add_mod]
          rw [Nat.add_mod, Nat.mul_mod, hφ2, ← Nat.mul_mod, ← Nat.add_mod]
        have hgcd_eq : Nat.gcd (W * φ (u₁, u₂) + b) q₂ = Nat.gcd (W * (q₁ * u₂) + b) q₂ := by
          rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
        exact ⟨fun h => by rw [Nat.coprime_iff_gcd_eq_one, ← hgcd_eq]; exact h.2,
          fun h => ⟨hcop_Wc_q1 _, by rw [Nat.coprime_iff_gcd_eq_one, hgcd_eq]; exact h⟩⟩
      have hexp : eExp ((a : ℝ) * (φ (u₁, u₂) : ℝ) / (q : ℝ)) =
          eExp ((a : ℝ) * (u₁ : ℝ) / (q₁ : ℝ)) * eExp ((a : ℝ) * (u₂ : ℝ) / (q₂ : ℝ)) := by
        rw [← eExp_add]
        let k : ℕ := (q₂ * u₁ + q₁ * u₂) / q
        have hdiv : (φ (u₁, u₂) : ℝ) = ((q₂ * u₁ + q₁ * u₂ : ℕ) : ℝ) - (k : ℝ) * (q : ℝ) := by
          have hnat : q * k + φ (u₁, u₂) = q₂ * u₁ + q₁ * u₂ := Nat.div_add_mod _ q
          have hR : (q : ℝ) * (k : ℝ) + (φ (u₁, u₂) : ℝ) = ((q₂ * u₁ + q₁ * u₂ : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hq10 : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
        have hq20 : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq2_pos.ne'
        have hqR : (q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq_prod.symm
        have harg : (a : ℝ) * (φ (u₁, u₂) : ℝ) / (q : ℝ) =
            ((a : ℝ) * (u₁ : ℝ) / (q₁ : ℝ) + (a : ℝ) * (u₂ : ℝ) / (q₂ : ℝ)) + ((-(a * (k : ℤ)) : ℤ) : ℝ) := by
          rw [hdiv, hqR]
          push_cast
          field_simp [hq10, hq20]
          ring
        rw [harg, eExp_add, eExp_int, mul_one]
      simp only [hcop_eq]
      split_ifs
      · exact hexp
      · simp
    calc ∑ u₁ ∈ Finset.range q₁, ∑ u₂ ∈ Finset.range q₂,
          (if Nat.Coprime (W * φ (u₁, u₂) + b) q then eExp ((a : ℝ) * (φ (u₁, u₂) : ℝ) / (q : ℝ)) else 0)
        = ∑ u₁ ∈ Finset.range q₁, ∑ u₂ ∈ Finset.range q₂,
            eExp ((a : ℝ) * (u₁ : ℝ) / (q₁ : ℝ)) *
              (if Nat.Coprime (W * (q₁ * u₂) + b) q₂ then eExp ((a : ℝ) * (u₂ : ℝ) / (q₂ : ℝ)) else 0) :=
          Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => hterm u₁ hu₁ u₂ hu₂
      _ = (∑ u₁ ∈ Finset.range q₁, eExp ((a : ℝ) * (u₁ : ℝ) / (q₁ : ℝ))) *
            (∑ u₂ ∈ Finset.range q₂,
              if Nat.Coprime (W * (q₁ * u₂) + b) q₂ then eExp ((a : ℝ) * (u₂ : ℝ) / (q₂ : ℝ)) else 0) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ = 0 := by
          have hcop_a1 : Nat.Coprime (Int.natAbs a) q₁ :=
            hcop_a.coprime_dvd_right ⟨q₂, hq_prod.symm⟩
          rw [eExp_sum_range_eq_zero hq1_ge2 hcop_a1, zero_mul]
  · -- Case 2: Nat.Coprime q W => ‖sum‖ <= 1 via Ramanujan sum = moebius q.
    intro hcop_qW
    have : NeZero q := ⟨by omega⟩
    let uW : (ZMod q)ˣ := ZMod.unitOfCoprime W hcop_qW.symm
    let Winv : ℕ := ((uW⁻¹ : (ZMod q)ˣ) : ZMod q).val
    have hWinv_cop : Nat.Coprime Winv q := by
      rw [← ZMod.isUnit_iff_coprime]
      simp [Winv]
    have hWWinv : ((W * Winv : ℕ) : ZMod q) = 1 := by
      push_cast
      simp only [Winv, ZMod.natCast_zmod_val]
      exact Units.mul_inv uW
    let ψ : ℕ → ℕ := fun c => (W * c + b) % q
    have hψ_mem : ∀ c ∈ Finset.range q, ψ c ∈ Finset.range q := fun c _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hψ_inj : Set.InjOn ψ (Finset.range q : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
      have hcast : ((W * c₁ + b : ℕ) : ZMod q) = ((W * c₂ + b : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
      push_cast at hcast
      have h1 : (W : ZMod q) * (c₁ : ZMod q) = (W : ZMod q) * (c₂ : ZMod q) := add_right_cancel hcast
      have hunit : IsUnit (W : ZMod q) := (ZMod.isUnit_iff_coprime W q).mpr hcop_qW.symm
      have h2 : (c₁ : ZMod q) = (c₂ : ZMod q) := hunit.mul_left_cancel h1
      have hval := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hc₁, ZMod.val_natCast_of_lt hc₂] at hval
    have hψ_surj : (Finset.range q).image ψ = Finset.range q := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hψ_mem) ?_
      rw [Finset.card_image_of_injOn hψ_inj]
    let a' : ℤ := a * (Winv : ℤ)
    have hcop_a' : Nat.Coprime (Int.natAbs a') q := by
      dsimp only [a']
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hcop_a.mul_left hWinv_cop
    have hreidx : ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime (W * c + b) q),
          eExp ((a : ℝ) * (c : ℝ) / (q : ℝ)) =
        eExp (-(a' : ℝ) * (b : ℝ) / (q : ℝ)) *
          ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
            eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ)) := by
      have hRHS : eExp (-(a' : ℝ) * (b : ℝ) / (q : ℝ)) *
            ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
              eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ)) =
          ∑ c ∈ Finset.range q,
            eExp (-(a' : ℝ) * (b : ℝ) / (q : ℝ)) *
              (if Nat.Coprime (ψ c) q then eExp ((a' : ℝ) * (ψ c : ℝ) / (q : ℝ)) else 0) := by
        conv_lhs => rw [Finset.sum_filter, ← hψ_surj, Finset.sum_image hψ_inj, Finset.mul_sum]
      rw [hRHS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcop_y : Nat.Coprime (W * c + b) q ↔ Nat.Coprime (ψ c) q := by
        dsimp only [ψ]
        have hgcd : Nat.gcd (W * c + b) q = Nat.gcd ((W * c + b) % q) q := by
          rw [Nat.gcd_comm, Nat.gcd_rec]
        rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hgcd]
      simp only [hcop_y]
      split_ifs
      · rw [← eExp_add]
        have hcong : ((c : ℤ) : ZMod q) = (((Winv : ℤ) * ((ψ c : ℤ) - (b : ℤ))) : ZMod q) := by
          have h1 : ((ψ c : ℕ) : ZMod q) = ((W * c + b : ℕ) : ZMod q) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)
          push_cast at h1 ⊢
          rw [h1]
          have h2 : (Winv : ZMod q) * (W : ZMod q) = 1 := by
            rw [mul_comm]; simpa using hWWinv
          calc (c : ZMod q) = 1 * (c : ZMod q) := (one_mul _).symm
            _ = (Winv : ZMod q) * (W : ZMod q) * (c : ZMod q) := by rw [h2]
            _ = (Winv : ZMod q) * ((W : ZMod q) * (c : ZMod q) + (b : ZMod q) - (b : ZMod q)) := by ring
        have hdvd : (q : ℤ) ∣ (c : ℤ) - (Winv : ℤ) * ((ψ c : ℤ) - (b : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast at hcong ⊢
          rw [hcong]; ring
        obtain ⟨k, hk⟩ := hdvd
        have hkR : (c : ℝ) = (Winv : ℝ) * ((ψ c : ℝ) - (b : ℝ)) + (q : ℝ) * (k : ℝ) := by
          have : (c : ℤ) = (Winv : ℤ) * ((ψ c : ℤ) - (b : ℤ)) + (q : ℤ) * k := by linarith
          exact_mod_cast this
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        have harg : (a : ℝ) * (c : ℝ) / (q : ℝ) =
            (-(a' : ℝ) * (b : ℝ) / (q : ℝ) + (a' : ℝ) * (ψ c : ℝ) / (q : ℝ)) + ((a * k : ℤ) : ℝ) := by
          dsimp only [a']
          rw [hkR]
          push_cast
          field_simp [hq0]
          ring
        rw [harg, eExp_add, eExp_int, mul_one]
      · simp
    rw [hreidx, norm_mul, eExp_norm, one_mul]
    have hram : ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ)) = (ArithmeticFunction.moebius q : ℂ) := by
      have hind : ∀ y : ℕ, (if Nat.Coprime y q then (1 : ℂ) else 0) =
          ∑ d ∈ q.divisors.filter (fun d => d ∣ y), (ArithmeticFunction.moebius d : ℂ) := by
        intro y
        have hset : q.divisors.filter (fun d => d ∣ y) = (Nat.gcd y q).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          have hg0 : Nat.gcd y q ≠ 0 := (Nat.gcd_pos_of_pos_right y (by omega)).ne'
          constructor
          · rintro ⟨⟨hdq, _⟩, hdy⟩; exact ⟨Nat.dvd_gcd hdy hdq, hg0⟩
          · rintro ⟨hdg, _⟩; exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right y q), by omega⟩,
              dvd_trans hdg (Nat.gcd_dvd_left y q)⟩
        rw [hset]
        have hm := congrArg (fun f : ArithmeticFunction ℤ => (f (Nat.gcd y q) : ℂ))
          ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
          Int.cast_sum] at hm
        rw [hm]
        simp only [Nat.coprime_iff_gcd_eq_one]
        split_ifs <;> simp
      calc ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q), eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ))
          = ∑ y ∈ Finset.range q, (if Nat.Coprime y q then (1 : ℂ) else 0) *
              eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        _ = ∑ y ∈ Finset.range q, ∑ d ∈ q.divisors,
              (if d ∣ y then (ArithmeticFunction.moebius d : ℂ) * eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ)) else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hind y, Finset.sum_mul, Finset.sum_filter]
        _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
              ∑ y ∈ (Finset.range q).filter (fun y => d ∣ y), eExp ((a' : ℝ) * (y : ℝ) / (q : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
        _ = (ArithmeticFunction.moebius q : ℂ) := by
            rw [Finset.sum_eq_single q]
            · have hqfilt : (Finset.range q).filter (fun y => q ∣ y) = {0} := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨hyq, hqy⟩
                  by_contra hy0
                  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) hqy) (not_le_of_gt hyq)
                · rintro rfl; exact ⟨by omega, dvd_zero q⟩
              rw [hqfilt, Finset.sum_singleton]
              simp [eExp_zero]
            · intro d hd hne
              have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
              have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
              have hqd_ge2 : 2 ≤ q / d := by
                have hle : d ≤ q := Nat.le_of_dvd (by omega) hdq
                have hlt : d < q := lt_of_le_of_ne hle hne
                have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
                nlinarith
              have hfilt_eq : (Finset.range q).filter (fun y => d ∣ y) =
                  (Finset.range (q / d)).image (fun t => d * t) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
                constructor
                · rintro ⟨hyq, ⟨t, rfl⟩⟩
                  have ht : t < q / d := by
                    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
                    nlinarith
                  exact ⟨t, ht, rfl⟩
                · rintro ⟨t, ht, rfl⟩
                  have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
                  exact ⟨by nlinarith, dvd_mul_right d t⟩
              have hinj_d : Set.InjOn (fun t => d * t) (Finset.range (q / d) : Set ℕ) := by
                intro t₁ _ t₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
              rw [hfilt_eq, Finset.sum_image hinj_d]
              have hrew : ∑ t ∈ Finset.range (q / d), eExp ((a' : ℝ) * ((d * t : ℕ) : ℝ) / (q : ℝ)) =
                  ∑ t ∈ Finset.range (q / d), eExp ((a' : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ)) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                congr 1
                have hqR : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.mul_div_cancel' hdq).symm
                have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
                have hqdR : ((q / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q / d ≠ 0 by omega)
                rw [hqR]; push_cast; field_simp [hdR, hqdR]
              rw [hrew, eExp_sum_range_eq_zero hqd_ge2
                (hcop_a'.coprime_dvd_right (Nat.div_dvd_of_dvd hdq)), mul_zero]
            · intro hq_not
              exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩) hq_not
    rw [hram, Complex.norm_intCast]
    have hmoeb : |ArithmeticFunction.moebius q| ≤ 1 := by
      by_cases hsq : Squarefree q
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]
        norm_num
    exact_mod_cast hmoeb

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
