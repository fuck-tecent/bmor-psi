import Conjectures.Goldbach.BdgWooley2016VinogradovMeanValueMainConjecture

noncomputable section

namespace WeylCompletion

private def phase (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

end WeylCompletion

-- The highest retained coefficient controls the Gram row sums.
namespace WeylRational

open Finset WeylCompletion

private theorem phase_integer (z : ℤ) : phase (z : ℝ) = 1 := by
  rw [phase]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I z using 1
  congr 1
  ring

private theorem phase_nat_mul (n : ℕ) (t : ℝ) : phase ((n : ℝ) * t) = phase t ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem chord (t : ℝ) :
    4 * |t - round t| ≤ ‖phase t - 1‖ := by
  let u := t - (round t : ℝ)
  have htu : phase t = phase u := by
    rw [show t = u + (round t : ℤ) by dsimp [u]; ring, phase_add, phase_integer, mul_one]
  rw [htu]
  have h : phase u = Complex.exp (Complex.I * ↑(2 * Real.pi * u)) := by
    rw [phase]
    push_cast
    congr 1
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hb : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |Real.pi * u| ≤ Real.pi),
    abs_mul, abs_of_pos Real.pi_pos]
  have hl := Real.mul_le_sin (show 0 ≤ Real.pi * |u| by positivity)
    (by simpa [abs_mul, abs_of_pos Real.pi_pos] using hb)
  have hcoef : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp
  rw [hcoef] at hl
  change 4 * |u| ≤ 2 * Real.sin (Real.pi * |u|)
  linarith

private theorem geom_range (N : ℕ) {t : ℝ} (ht : 0 < |t - round t|) :
    ‖∑ n ∈ Finset.range N, phase ((n : ℝ) * t)‖ ≤ (2 * |t - round t|)⁻¹ := by
  have hc := chord t
  have hn : phase t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hc
    linarith
  simp_rw [phase_nat_mul]
  rw [geom_sum_eq hn, norm_div]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans
  rw [norm_pow, norm_phase, one_pow, norm_one]
  calc (1 + 1) / ‖phase t - 1‖ ≤ 2 / (4 * |t - round t|) := by
        norm_num
        gcongr
    _ = _ := by field_simp; norm_num

private theorem int_kernel_bound (H : ℕ) (t : ℝ) :
    ‖∑ m ∈ Icc (-(H : ℤ)) H, phase ((m : ℝ) * t)‖ ≤ 2 * (H : ℝ) + 1 := by
  apply (norm_sum_le _ _).trans_eq
  simp only [norm_phase, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
  exact_mod_cast this

private theorem int_kernel_recip (H : ℕ) {t : ℝ} (ht : 0 < |t - round t|) :
    ‖∑ m ∈ Icc (-(H : ℤ)) H, phase ((m : ℝ) * t)‖ ≤ (2 * |t - round t|)⁻¹ := by
  have hEq : (∑ m ∈ Icc (-(H : ℤ)) H, phase ((m : ℝ) * t)) =
      ∑ n ∈ range (2 * H + 1), phase (((n : ℝ) - H) * t) := by
    refine sum_bij (fun m _ ↦ (m + H).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      have := mem_Icc.mp hm
      simp only [mem_range]
      omega
    · intro m hm n hn h
      have := mem_Icc.mp hm
      have := mem_Icc.mp hn
      omega
    · intro n hn
      simp only [mem_range] at hn
      refine ⟨(n : ℤ) - H, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm' := (mem_Icc.mp hm).1
      have hn : (((m + (H : ℤ)).toNat : ℕ) : ℤ) = m + (H : ℤ) := by omega
      have hn' : ((m + (H : ℤ)).toNat : ℝ) = (m : ℝ) + (H : ℝ) := by
        exact_mod_cast hn
      rw [hn']
      ring_nf
  rw [hEq]
  simp_rw [sub_mul, sub_eq_add_neg, phase_add, ← sum_mul, norm_mul, norm_phase, mul_one]
  exact geom_range _ ht


-- Track both the signed residual and the quotient by the denominator.
private theorem rational_index_injective {X q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {a : ℤ} (hcop : Nat.Coprime a.natAbs q) (b : ℤ) (z : Fin X → ℤ) :
    Function.Injective (fun v : Fin X ↦
      (k * v.val / q, b - a * (k : ℤ) * (v.val : ℤ) - (q : ℤ) * z v)) := by
  intro v w h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  let V := k * v.val
  let W := k * w.val
  change V / q = W / q at h₁
  have hdvd : (q : ℤ) ∣ a * ((V : ℤ) - (W : ℤ)) := by
    refine ⟨z w - z v, ?_⟩
    simp only [V, W, Nat.cast_mul]
    dsimp at h₂
    linear_combination -h₂
  have hgcd : Int.gcd (q : ℤ) a = 1 := by
    simpa [Int.gcd, Nat.Coprime] using hcop.symm
  have hdiv := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd
  have hl (n : ℕ) : q * (n / q) ≤ n := Nat.mul_div_le n q
  have hu (n : ℕ) : n < q * (n / q) + q := by
    have := Nat.mod_add_div n q
    have := Nat.mod_lt n hq
    omega
  have hlow : W < V + q := by linarith only [hu W, hl V, congrArg (q * ·) h₁]
  have hhigh : V < W + q := by linarith only [hu V, hl W, congrArg (q * ·) h₁]
  have ha : |(V : ℤ) - (W : ℤ)| < q := by
    rw [abs_lt]
    exact ⟨by omega, by omega⟩
  have he : V = W := by exact_mod_cast sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdiv ha)
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk he)

private theorem signed_abs_injective :
    Function.Injective (fun r : ℤ ↦ (decide (r < 0), r.natAbs)) := by
  intro r t h
  have h₁ : decide (r < 0) = decide (t < 0) := congrArg Prod.fst h
  have h₂ : r.natAbs = t.natAbs := congrArg Prod.snd h
  have h₃ : r < 0 ↔ t < 0 := by simpa using h₁
  omega

private theorem kernel_majorant (H k q : ℕ) (hq : 0 < q) (t : ℝ) (r : ℤ)
    (hclose : |(r : ℝ) - (q : ℝ) * (t - round t)| ≤ k) :
    ‖∑ m ∈ Icc (-(H : ℤ)) H, phase ((m : ℝ) * t)‖ ≤
      (if r.natAbs < 2 * k + 1 then 2 * (H : ℝ) + 1 else 0) + (q : ℝ) / r.natAbs := by
  by_cases hn : r.natAbs < 2 * k + 1
  · rw [ite_eq_left hn]
    have hnonneg : 0 ≤ (q : ℝ) / r.natAbs := by positivity
    exact (int_kernel_bound H t).trans (le_add_of_nonneg_right hnonneg)
  · rw [ite_eq_right hn, zero_add]
    have hr : (0 : ℝ) < r.natAbs := by exact_mod_cast (show 0 < r.natAbs by omega)
    have hk : 2 * (k : ℝ) ≤ r.natAbs := by exact_mod_cast (show 2 * k ≤ r.natAbs by omega)
    have habs := abs_sub_abs_le_abs_sub (r : ℝ) ((q : ℝ) * (t - round t))
    have hrEq : |(r : ℝ)| = r.natAbs := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hrEq, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at habs
    have hle : (r.natAbs : ℝ) ≤ (q : ℝ) * (2 * |t - round t|) := by linarith
    have hpos : 0 < |t - round t| := by
      by_contra! h
      have h₀ : |t - round t| = 0 := le_antisymm h (abs_nonneg _)
      rw [h₀, mul_zero, mul_zero] at hle
      linarith
    apply (int_kernel_recip H hpos).trans
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hr, one_mul]
    exact hle

private theorem kernel_majorant_sum (H k q R : ℕ) :
    (∑ r ∈ range (R + 1),
      ((if r < 2 * k + 1 then 2 * (H : ℝ) + 1 else 0) + (q : ℝ) / r)) ≤
        (2 * (k : ℝ) + 1) * (2 * (H : ℝ) + 1) + (q : ℝ) * (1 + Real.log R) := by
  rw [sum_add_distrib]
  gcongr
  · rw [← sum_filter]
    have hsub : (range (R + 1)).filter (· < 2 * k + 1) ⊆ range (2 * k + 1) := by
      intro r hr
      exact mem_range.mpr (mem_filter.mp hr).2
    calc _ ≤ ∑ r ∈ range (2 * k + 1), (2 * (H : ℝ) + 1) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = _ := by simp; ring
  · simp_rw [div_eq_mul_inv, ← mul_sum]
    gcongr
    have hr : range (R + 1) = insert 0 (Icc 1 R) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hr, sum_insert (by simp), Nat.cast_zero, inv_zero, zero_add]
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log R

-- A bounded number of residuals lie near zero. The remaining ones sum harmonically.
private theorem top_row_log {X q k H : ℕ} (hX : 2 ≤ X) (hXq : X ≤ q) (hk : 0 < k)
    {a : ℤ} (hcop : Nat.Coprime a.natAbs q) {θ : ℝ}
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2) (u : Fin X) :
    (∑ v : Fin X, ‖∑ m ∈ Icc (-(H : ℤ)) H,
       phase ((m : ℝ) * ((k : ℝ) * θ * ((u.val : ℝ) - (v.val : ℝ))))‖) ≤
     2 * (k : ℝ) * ((2 * (k : ℝ) + 1) * (2 * (H : ℝ) + 1) +
       (q : ℝ) * (1 + Real.log (q + k : ℕ))) := by
  classical
  let t (v : Fin X) := (k : ℝ) * θ * ((u.val : ℝ) - (v.val : ℝ))
  let r (v : Fin X) : ℤ := a * (k : ℤ) * (u.val : ℤ) - a * (k : ℤ) * (v.val : ℤ) -
    (q : ℤ) * round (t v)
  let W (n : ℕ) := (if n < 2 * k + 1 then 2 * (H : ℝ) + 1 else 0) + (q : ℝ) / n
  have hq : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by positivity
  have hclose (v : Fin X) : |(r v : ℝ) - (q : ℝ) * (t v - round (t v))| ≤ k := by
    have hu : (u.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast (u.isLt.le.trans hXq)
    have hv : (v.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast (v.isLt.le.trans hXq)
    have hbound : |(u.val : ℝ) - (v.val : ℝ)| ≤ (q : ℝ) := by
      exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) u.val],
        by linarith [Nat.cast_nonneg (α := ℝ) v.val]⟩
    have heq : (r v : ℝ) - (q : ℝ) * (t v - round (t v)) =
        -((k : ℝ) * (q : ℝ) * (θ - (a : ℝ) / q) * ((u.val : ℝ) - (v.val : ℝ))) := by
      dsimp [r, t]
      push_cast
      field_simp
      ring_nf
    rw [heq, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * q)]
    calc _ ≤ (k : ℝ) * (q : ℝ) * (1 / (q : ℝ)^2) * (q : ℝ) := by gcongr
      _ = _ := by field_simp
  have hsize (v : Fin X) : (r v).natAbs < q + k + 1 := by
    have heq : (r v : ℝ) =
      ((r v : ℝ) - (q : ℝ) * (t v - round (t v))) + (q : ℝ) * (t v - round (t v)) := by ring
    have hbound := (abs_add_le ((r v : ℝ) - (q : ℝ) * (t v - round (t v)))
      ((q : ℝ) * (t v - round (t v)))).trans
      (by rw [abs_mul, abs_of_nonneg hqR.le]; gcongr; exact hclose v; exact abs_sub_round (t v) :
        _ ≤ (k : ℝ) + (q : ℝ) * (1 / 2))
    rw [← heq] at hbound
    have hN : |(r v : ℝ)| = (r v).natAbs := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hN] at hbound
    exact_mod_cast (show ((r v).natAbs : ℝ) < (((q + k + 1 : ℕ) : ℝ)) by push_cast; linarith)
  let index (v : Fin X) : ℕ × Bool × ℕ :=
    (k * v.val / q, decide (r v < 0), (r v).natAbs)
  have hi : Function.Injective index := by
    intro v w h
    apply rational_index_injective hq hk hcop (a * (k : ℤ) * (u.val : ℤ)) (fun v ↦ round (t v))
    have h₁ : k * v.val / q = k * w.val / q := congrArg Prod.fst h
    exact Prod.ext h₁ (signed_abs_injective (congrArg Prod.snd h))
  have hsub : univ.image index ⊆ range k ×ˢ (univ ×ˢ range (q + k + 1)) := by
    rintro _ hj
    obtain ⟨v, _, rfl⟩ := mem_image.mp hj
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).2 ?_),
      mem_product.mpr ⟨mem_univ _, mem_range.mpr (hsize v)⟩⟩
    exact Nat.mul_lt_mul_of_pos_left (v.isLt.trans_le hXq) hk
  calc _ ≤ ∑ v : Fin X, W (r v).natAbs := sum_le_sum fun v _ ↦ kernel_majorant H k q hq (t v) (r v) (hclose v)
    _ = ∑ p ∈ univ.image index, W p.2.2 := by rw [sum_image fun v _ w _ hvw ↦ hi hvw]
    _ ≤ ∑ p ∈ range k ×ˢ (univ ×ˢ range (q + k + 1)), W p.2.2 := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      dsimp [W]
      split_ifs <;> positivity
    _ = 2 * (k : ℝ) * (∑ n ∈ range (q + k + 1), W n) := by
      simp [sum_product, mul_comm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_majorant_sum H k q (q + k)) (by positivity)

private theorem topRowBound (d s k : ℕ) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) (a : ℤ) (θ : ℝ),
      2 ≤ X → X ≤ q → q ≤ X ^ d → Nat.Coprime (Int.natAbs a) q →
      |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ)^2 → ∀ u : Fin X,
      (∑ v : Fin X, ‖∑ m ∈ Icc (-(↑(s * (2 * X)^d) : ℤ)) (↑(s * (2 * X)^d) : ℤ),
        phase ((m : ℝ) * ((k : ℝ) * θ * ((u.val : ℝ) - (v.val : ℝ))))‖) ≤
        C * (X : ℝ)^d * (X : ℝ)^δ := by
  let L := (k : ℝ) + 1 + (d : ℝ) / δ
  let A := (2 * (k : ℝ) + 1) * (2 * (s : ℝ) * (2 : ℝ)^d + 1)
  refine ⟨2 * (k : ℝ) * (A + L), by dsimp [A, L]; positivity, ?_⟩
  intro X q a θ hX hXq hqd hcop hθ u
  have hp : (0 : ℝ) < X := by positivity
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow : 1 ≤ (X : ℝ)^d := one_le_pow₀ hX1
  have hrpow : 1 ≤ (X : ℝ)^δ := Real.one_le_rpow hX1 hδ.le
  have hq : (q : ℝ) ≤ (X : ℝ)^d := by exact_mod_cast hqd
  have hsum : (q : ℝ) + k ≤ ((k : ℝ) + 1) * (X : ℝ)^d := by
    nlinarith only [hq, mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) k)]
  have hprod : 1 + Real.log (q + k : ℕ) ≤ L * (X : ℝ)^δ := by
    have hpos : (0 : ℝ) < ((q + k : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log hpos (by push_cast; exact hsum)
    rw [Real.log_mul (by positivity : (k : ℝ) + 1 ≠ 0)
      (by positivity : (X : ℝ)^d ≠ 0), Real.log_pow] at hlog
    have hklog := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) + 1)
    have hXlog := mul_le_mul_of_nonneg_left (Real.log_natCast_le_rpow_div X hδ) (Nat.cast_nonneg (α := ℝ) d)
    dsimp [L]
    simp only [div_eq_mul_inv] at hXlog ⊢
    nlinarith only [hlog, hklog, hXlog,
      mul_le_mul_of_nonneg_left hrpow (show 0 ≤ (k : ℝ) + 1 by positivity)]
  refine (top_row_log hX hXq hk hcop hθ u).trans ?_
  have hH : 2 * ((s * (2 * X)^d : ℕ) : ℝ) + 1 ≤
        (2 * (s : ℝ) * (2 : ℝ)^d + 1) * (X : ℝ)^d := by
    push_cast
    rw [mul_pow]
    linarith only [hpow]
  have hA : (2 * (k : ℝ) + 1) * (2 * ((s * (2 * X)^d : ℕ) : ℝ) + 1) ≤ A * (X : ℝ)^d * (X : ℝ)^δ := by
    calc _ ≤ (2 * (k : ℝ) + 1) * ((2 * (s : ℝ) * (2 : ℝ)^d + 1) * (X : ℝ)^d) := by gcongr
      _ = A * (X : ℝ)^d := by dsimp [A]; ring
      _ ≤ _ := le_mul_of_one_le_right (by dsimp [A]; positivity) hrpow
  have hL : (q : ℝ) * (1 + Real.log (q + k : ℕ)) ≤ L * (X : ℝ)^d * (X : ℝ)^δ := by
    have hnonneg : 0 ≤ 1 + Real.log (q + k : ℕ) := by
      linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ q + k by omega) : (1 : ℝ) ≤ ((q + k : ℕ) : ℝ))]
    calc _ ≤ (X : ℝ)^d * (L * (X : ℝ)^δ) := by gcongr
      _ = _ := by ring
  calc _ ≤ 2 * (k : ℝ) * (A * (X : ℝ)^d * (X : ℝ)^δ + L * (X : ℝ)^d * (X : ℝ)^δ) := by gcongr
    _ = _ := by ring

end WeylRational

-- Finite Fourier completion of the shifted interval.
namespace WeylCompletion

open Finset

private def angle {Q : ℕ} (r : ZMod Q) : ℝ := (r.val : ℝ) / Q

private lemma char_mul_int {Q : ℕ} [NeZero Q] (r : ZMod Q) (n : ℤ) :
    ZMod.stdAddChar (r * (n : ZMod Q)) = phase (angle r * n) := by
  have he : r * (n : ZMod Q) = (((r.val : ℤ) * n : ℤ) : ZMod Q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_coe]
  unfold phase angle
  push_cast
  congr 1
  ring

private lemma char_mul_nat {Q : ℕ} [NeZero Q] (r : ZMod Q) (n : ℕ) :
    ZMod.stdAddChar (r * (n : ZMod Q)) = phase (angle r * n) := by
  simpa only [Int.cast_natCast] using char_mul_int r (n : ℤ)

private lemma char_neg_mul_nat {Q : ℕ} [NeZero Q] (r : ZMod Q) (n : ℕ) :
    ZMod.stdAddChar (-(r * (n : ZMod Q))) = phase (-angle r * n) := by
  simpa only [Int.cast_natCast, Int.cast_neg, mul_neg, neg_mul] using char_mul_int r (-(n : ℤ))

private def kernel {Q : ℕ} (X : ℕ) (r : ZMod Q) : ℂ :=
  ∑ n : Fin X, phase (-angle r * ((n.val + 1 : ℕ) : ℝ))

private lemma geom_shift (X : ℕ) (t : ℝ) (ht : 0 < |t - round t|) :
    ‖∑ n : Fin X, phase (((n.val + 1 : ℕ) : ℝ) * t)‖ ≤ (2 * |t - round t|)⁻¹ := by
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_add, ← sum_mul, norm_mul,
    norm_phase, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => phase ((n : ℝ) * t))]
  exact WeylRational.geom_range X ht

private lemma kernel_le {Q : ℕ} [NeZero Q] {X : ℕ} {r : ZMod Q} (hr : r ≠ 0) :
    ‖kernel X r‖ ≤ (Q : ℝ) / 2 * (((r.val : ℝ)⁻¹) + (((-r).val : ℝ)⁻¹)) := by
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hr₀ : 0 < r.val := Nat.pos_of_ne_zero (by simpa using hr)
  have hr₁ : 0 < (-r).val := Nat.pos_of_ne_zero (by simpa using hr)
  have hmin : 0 < min r.val (-r).val := lt_min hr₀ hr₁
  have hrnd : |angle r - round (angle r)| = ((min r.val (-r).val : ℕ) : ℝ) / Q := by
    let inst : NeZero r := ⟨hr⟩
    rw [angle, abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt r.val_lt, ZMod.val_neg_of_ne_zero]
  have h : 0 < |angle r - round (angle r)| := hrnd ▸ div_pos (by exact_mod_cast hmin) hQ
  have hn : |-angle r - round (-angle r)| = |angle r - round (angle r)| := by
    apply le_antisymm
    · exact (round_le (-angle r) (-round (angle r))).trans_eq (by
        rw [Int.cast_neg, ← abs_neg]
        congr 1
        ring)
    · exact (round_le (angle r) (-round (-angle r))).trans_eq (by
        rw [Int.cast_neg, ← abs_neg]
        congr 1
        ring)
  unfold kernel
  simp_rw [mul_comm (-angle r)]
  apply (geom_shift X (-angle r) (hn.symm ▸ h)).trans
  rw [hn, hrnd, Nat.cast_min]
  have hr₀' : 0 < (r.val : ℝ) := by exact_mod_cast hr₀
  have hr₁' : 0 < ((-r).val : ℝ) := by exact_mod_cast hr₁
  rcases le_total (r.val : ℝ) ((-r).val : ℝ) with hle | hle
  · rw [min_eq_left hle, show (2 * ((r.val : ℝ) / Q))⁻¹ = (Q : ℝ) / 2 * (r.val : ℝ)⁻¹ by
      field_simp]
    gcongr
    linarith [inv_nonneg.mpr hr₁'.le]
  · rw [min_eq_right hle, show (2 * (((-r).val : ℝ) / Q))⁻¹ =
      (Q : ℝ) / 2 * ((-r).val : ℝ)⁻¹ by field_simp]
    gcongr
    linarith [inv_nonneg.mpr hr₀'.le]

private lemma inverse_sum {Q : ℕ} [NeZero Q] :
    (∑ r : ZMod Q, (r.val : ℝ)⁻¹) ≤ 1 + Real.log Q := by
  classical
  calc
    _ = ∑ r ∈ (univ : Finset (ZMod Q)).erase 0, (r.val : ℝ)⁻¹ := by
      rw [← sum_erase_add _ _ (mem_univ (0 : ZMod Q))]
      simp
    _ ≤ ∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn ZMod.val ?_ ?_ ?_ ?_
      · intro r hr s hs he
        exact ZMod.val_injective Q he
      · intro n hn
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hn
        have hz : r ≠ 0 := (mem_erase.mp hr).1
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by simpa using hz), r.val_le⟩
      · intro r hr
        rfl
      · intro a ha hnot
        positivity
    _ = (harmonic Q : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log Q

private lemma kernelMass {Q : ℕ} [NeZero Q] (X : ℕ) :
    (∑ r : ZMod Q, ‖kernel X r‖) ≤ (X : ℝ) + (Q : ℝ) * (1 + Real.log Q) := by
  classical
  have hzero : ‖kernel X (0 : ZMod Q)‖ = X := by simp [kernel, angle, phase]
  have hinv : (∑ r : ZMod Q, (((-r).val : ℝ)⁻¹)) = ∑ r : ZMod Q, ((r.val : ℝ)⁻¹) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (by intro r; rfl)
  calc
    _ ≤ ∑ r : ZMod Q,
        ((if r = 0 then (X : ℝ) else 0) +
          (Q : ℝ) / 2 * ((r.val : ℝ)⁻¹ + ((-r).val : ℝ)⁻¹)) := by
      refine sum_le_sum fun r _ => ?_
      by_cases hr : r = 0
      · simp [hr, hzero]
      · simpa only [ite_eq_right hr, zero_add] using kernel_le (X := X) hr
    _ = (X : ℝ) + (Q : ℝ) * (∑ r : ZMod Q, (r.val : ℝ)⁻¹) := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hinv, sum_ite_eq', ite_eq_left (mem_univ _)]
      ring
    _ ≤ _ := by gcongr; exact inverse_sum

private lemma orthogonal {Q : ℕ} [NeZero Q] (t : ZMod Q) :
    (∑ r : ZMod Q, ZMod.stdAddChar (r * t)) = if t = 0 then (Q : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht, ZMod.card Q]
  · simp_rw [mul_comm _ t]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q ht)

private lemma completion (X : ℕ) [NeZero (2 * X)] (p : ℝ → ℝ) (y : Fin X) :
    ((2 * X : ℕ) : ℂ) * (∑ n : Fin X, phase (p ((n.val + 1 : ℕ) : ℝ))) =
    ∑ r : ZMod (2 * X), (phase (-angle r * (y.val : ℝ)) * kernel X r) *
      ∑ x : Fin (2 * X), phase (p (((x.val + 1 : ℕ) : ℝ) - (y.val : ℝ)) +
        angle r * ((x.val + 1 : ℕ) : ℝ)) := by
  let Q := 2 * X
  let j (n : Fin X) : Fin Q := ⟨n.val + y.val, by dsimp [Q]; omega⟩
  let f (x : Fin Q) : ℂ := phase (p (((x.val + 1 : ℕ) : ℝ) - (y.val : ℝ)))
  have hj (n : Fin X) : f (j n) = phase (p ((n.val + 1 : ℕ) : ℝ)) := by
    dsimp [f, j]
    push_cast
    congr 2
    ring
  have hc (r : ZMod Q) : phase (-angle r * (y.val : ℝ)) * kernel X r =
      ∑ n : Fin X, ZMod.stdAddChar (-(r * (((j n).val + 1 : ℕ) : ZMod Q))) := by
    rw [kernel, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← phase_add, char_neg_mul_nat]
    congr 1
    dsimp [j]
    push_cast
    ring
  have ht (r : ZMod Q) (x : Fin Q) :
      phase (p (((x.val + 1 : ℕ) : ℝ) - (y.val : ℝ)) + angle r * ((x.val + 1 : ℕ) : ℝ)) =
        f x * ZMod.stdAddChar (r * ((x.val + 1 : ℕ) : ZMod Q)) := by
    rw [phase_add, char_mul_nat]
  have hz (x : Fin Q) (n : Fin X) :
      ((x.val + 1 : ℕ) : ZMod Q) - (((j n).val + 1 : ℕ) : ZMod Q) = 0 ↔ x = j n := by
    rw [sub_eq_zero]
    constructor
    · intro hh
      simp only [Nat.cast_add, Nat.cast_one, add_left_inj] at hh
      apply Fin.ext
      have hh' := congrArg ZMod.val hh
      simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt (j n).isLt] using hh'
    · rintro rfl
      rfl
  change (Q : ℂ) * _ = ∑ r : ZMod Q, (phase _ * kernel X r) * ∑ x : Fin Q, _
  simp_rw [hc, ht, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← hj, sum_comm]
  have hcalc (r : ZMod Q) (x : Fin Q) :
      ZMod.stdAddChar (-(r * (((j n).val + 1 : ℕ) : ZMod Q))) *
        (f x * ZMod.stdAddChar (r * ((x.val + 1 : ℕ) : ZMod Q))) =
      f x * ZMod.stdAddChar (r * (((x.val + 1 : ℕ) : ZMod Q) - (((j n).val + 1 : ℕ) : ZMod Q))) := by
    rw [mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [hcalc, ← mul_sum, orthogonal, hz, mul_ite, mul_zero]
  simp [mul_comm]

private theorem shiftBound (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℕ), 2 ≤ X → ∀ (p : ℝ → ℝ) (B : ℝ),
    (∀ γ : ℝ, (∑ y : Fin X, ‖∑ x : Fin (2 * X),
        phase (p (((x.val + 1 : ℕ) : ℝ) - (y.val : ℝ)) +
          γ * ((x.val + 1 : ℕ) : ℝ))‖) ≤ B) →
    ‖∑ n : Fin X, phase (p ((n.val + 1 : ℕ) : ℝ))‖ ≤
      C * (X : ℝ) ^ δ / (X : ℝ) * B := by
  classical
  refine ⟨3 + δ⁻¹, by positivity, ?_⟩
  intro X hX p B hB
  let Q := 2 * X
  have hX' : 0 < X := (show 0 < 2 by decide).trans_le hX
  have hQ : 0 < Q := by dsimp [Q]; omega
  let inst : NeZero Q := ⟨hQ.ne'⟩
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let T (γ : ℝ) (y : Fin X) := ∑ x : Fin Q,
    phase (p (((x.val + 1 : ℕ) : ℝ) - (y.val : ℝ)) + γ * ((x.val + 1 : ℕ) : ℝ))
  let W := ‖∑ n : Fin X, phase (p ((n.val + 1 : ℕ) : ℝ))‖
  have hW (y : Fin X) : (Q : ℝ) * W ≤ ∑ r : ZMod Q, ‖kernel X r‖ * ‖T (angle r) y‖ := by
    have h := congrArg norm (completion X p y)
    rw [norm_mul, Complex.norm_natCast] at h
    change (Q : ℝ) * W = _ at h
    rw [h]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, norm_phase, one_mul, T]
    rfl
  have hs : (X : ℝ) * ((Q : ℝ) * W) ≤ (∑ r : ZMod Q, ‖kernel X r‖) * B := by
    calc
      _ = ∑ _ : Fin X, (Q : ℝ) * W := by simp [nsmul_eq_mul]
      _ ≤ ∑ y : Fin X, ∑ r : ZMod Q, ‖kernel X r‖ * ‖T (angle r) y‖ :=
        sum_le_sum fun y _ => hW y
      _ = ∑ r : ZMod Q, ‖kernel X r‖ * ∑ y : Fin X, ‖T (angle r) y‖ := by
        rw [sum_comm]; simp only [mul_sum]
      _ ≤ _ := by rw [sum_mul]; gcongr with r; exact hB _
  have hB₀ : 0 ≤ B := (sum_nonneg fun _ _ => norm_nonneg _).trans (hB 0)
  have hQeq : (Q : ℝ) = 2 * (X : ℝ) := by simp [Q]
  have hX₁ : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hpower : 1 ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX₁ hδ.le
  have hlog : Real.log Q ≤ 1 + (X : ℝ) ^ δ / δ := by
    rw [hQeq, Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num),
      Real.log_natCast_le_rpow_div X hδ]
  have hm : (∑ r : ZMod Q, ‖kernel X r‖) ≤ (Q : ℝ) * ((3 + δ⁻¹) * (X : ℝ) ^ δ) := by
    apply (kernelMass X).trans
    have h₂ : (X : ℝ) ≤ (Q : ℝ) := by linarith only [hX₁, hQeq]
    have h₃ : 1 + Real.log Q ≤ 2 * (X : ℝ) ^ δ + δ⁻¹ * (X : ℝ) ^ δ := by
      rw [div_eq_mul_inv, mul_comm _ δ⁻¹] at hlog
      linarith only [hlog, hpower]
    calc
      _ ≤ (Q : ℝ) + (Q : ℝ) * (2 * (X : ℝ) ^ δ + δ⁻¹ * (X : ℝ) ^ δ) :=
        by gcongr
      _ ≤ (Q : ℝ) * (X : ℝ) ^ δ + (Q : ℝ) * (2 * (X : ℝ) ^ δ + δ⁻¹ * (X : ℝ) ^ δ) := by
        gcongr
        simpa using mul_le_mul_of_nonneg_left hpower hQ'.le
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast hX' : 0 < (X : ℝ))).mpr
  apply (le_of_mul_le_mul_left ?_ hQ')
  convert hs.trans (mul_le_mul_of_nonneg_right hm hB₀) using 1 <;> ring

end WeylCompletion

-- The sampled moment is bounded by a finite Gram matrix.
namespace WeylSampling

open Finset

open WeylCompletion (phase phase_add)

private theorem phase_star (x : ℝ) : star (phase x) = phase (-x) := by
  rw [Complex.star_def, phase, phase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem phase_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    phase (∑ j ∈ S, f j) = ∏ j ∈ S, phase (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | @insert a S ha ih => rw [sum_insert ha, prod_insert ha, phase_add, ih]

private theorem norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

-- A finite Schur bound and Cauchy–Schwarz for the coefficient vectors.
private theorem sample_matrix {ι κ : Type*} [Fintype ι]
    (D : Finset κ) (A : ι → κ → ℂ) (a : κ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ u, (∑ v, ‖∑ m ∈ D, A u m * star (A v m)‖) ≤ R) :
    (∑ u, ‖∑ m ∈ D, a m * A u m‖ ^ 2) ≤ (∑ m ∈ D, ‖a m‖ ^ 2) * R := by
  let B (u : ι) := ∑ m ∈ D, a m * A u m
  let T (m : κ) := ∑ u, star (B u) * A u m
  let K (u v : ι) := ∑ m ∈ D, A u m * star (A v m)
  let E := ∑ u, ‖B u‖ ^ 2
  have hE : 0 ≤ E := by positivity
  have hEs : E = ‖(E : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hE]
  have hK (u v : ι) : ‖K u v‖ = ‖K v u‖ := by
    have h : star (K u v) = K v u := by
      simp [K, star_sum, star_mul]
    rw [← h, norm_star]
  have hpair : (E : ℂ) = ∑ m ∈ D, a m * T m := by
    simp only [E, T, B, Complex.ofReal_sum, norm_sq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hdual : (∑ m ∈ D, ‖T m‖ ^ 2) ≤ E * R := by
    have hexpand : ((∑ m ∈ D, ‖T m‖ ^ 2 : ℝ) : ℂ) =
        ∑ u, ∑ v, (star (B u) * B v) * K u v := by
      simp only [T, K, Complex.ofReal_sum, norm_sq, star_sum, star_mul, star_star, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
    let G (u v : ι) := ‖B u‖ ^ 2 * ‖K u v‖
    have hsym : (∑ u, ∑ v, ‖B v‖ ^ 2 * ‖K u v‖) = ∑ u, ∑ v, G u v := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [G, hK u v]
    calc
      (∑ m ∈ D, ‖T m‖ ^ 2) =
          ‖∑ u, ∑ v, (star (B u) * B v) * K u v‖ := by
            rw [← hexpand, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ u, ∑ v, (G u v + ‖B v‖ ^ 2 * ‖K u v‖) / 2 := by
        apply (norm_sum_le _ _).trans
        refine sum_le_sum fun u _ => (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        simp only [norm_mul, norm_star, G, ← add_mul]
        rw [mul_comm (_ + _) ‖K u v‖, mul_div_assoc, mul_comm ‖K u v‖]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith only [sq_nonneg (‖B u‖ - ‖B v‖)]
      _ = ∑ u, ∑ v, G u v := by simp only [← sum_div, sum_add_distrib, hsym]; ring
      _ ≤ E * R := by
        simp only [G, ← mul_sum, E, sum_mul]
        exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u) (by positivity)
  have hpair_bound : E ≤ ∑ m ∈ D, ‖a m‖ * ‖T m‖ := by
    rw [hEs, hpair]
    exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_mul _ _).le)
  have hc := (pow_le_pow_left₀ hE hpair_bound 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq D (fun m => ‖a m‖) (fun m => ‖T m‖))
  have h := hc.trans (mul_le_mul_of_nonneg_left hdual (by positivity))
  change E ≤ (∑ m ∈ D, ‖a m‖ ^ 2) * R
  by_cases hzero : E = 0
  · rw [hzero]
    positivity
  apply le_of_mul_le_mul_right (a := E) _ (lt_of_le_of_ne hE (Ne.symm hzero))
  calc
    E * E = E ^ 2 := (pow_two _).symm
    _ ≤ (∑ m ∈ D, ‖a m‖ ^ 2) * (E * R) := h
    _ = (∑ m ∈ D, ‖a m‖ ^ 2) * R * E := by ring

private def moments {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) (j : Fin k) : ℤ :=
  (↑(∑ i : Fin s, ((x i).val + 1) ^ (j.val + 1) : ℕ) : ℤ)

private theorem moments_eq_iff {k s N : ℕ} (x y : Fin s → Fin N) :
    moments k x = moments k y ↔
      ∀ j ∈ Icc 1 k, (∑ i, ((x i).val + 1) ^ j) = ∑ i, ((y i).val + 1) ^ j := by
  constructor
  · intro h j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    let i : Fin k := ⟨j - 1, by omega⟩
    have hi : i.val + 1 = j := by dsimp [i]; omega
    have hh := congrFun h i
    change (↑(∑ a : Fin s, ((x a).val + 1) ^ (i.val + 1) : ℕ) : ℤ) =
      (↑(∑ a : Fin s, ((y a).val + 1) ^ (i.val + 1) : ℕ) : ℤ) at hh
    rw [hi] at hh
    exact_mod_cast hh
  · intro h
    funext i
    unfold moments
    exact_mod_cast h (i.val + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)

set_option maxHeartbeats 1000000 in
private theorem moment_coefficients {k s N : ℕ} (D : Finset (Fin k → ℤ))
    (hm : ∀ x, moments (s := s) (N := N) k x ∈ D)
    (w : Fin N → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (α : Fin k → ℝ) :
    let a (m : Fin k → ℤ) := ∑ x ∈ univ.filter (fun x : Fin s → Fin N => moments k x = m), ∏ i, w (x i)
    (∑ m ∈ D, ‖a m‖ ^ 2) ≤ GoldbachVMVT.solutionCount k s N ∧
    (∑ x : Fin N, w x * phase (∑ j, α j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1))) ^ s =
      ∑ m ∈ D, a m * phase (∑ j, (m j : ℝ) * α j) := by
  classical
  intro a
  let F (m : Fin k → ℤ) := univ.filter (fun x : Fin s → Fin N => moments k x = m)
  let P := (univ : Finset ((Fin s → Fin N) × (Fin s → Fin N))).filter
    (fun p => moments k p.1 = moments k p.2)
  constructor
  · have hcount : GoldbachVMVT.solutionCount k s N = P.card := by
      unfold GoldbachVMVT.solutionCount
      congr 1
      ext p
      simp [P, moments_eq_iff]
    have hmaps (p : (Fin s → Fin N) × (Fin s → Fin N)) (_ : p ∈ P) :
        moments k p.1 ∈ D := hm p.1
    have hfib (m : Fin k → ℤ) :
        P.filter (fun p => moments k p.1 = m) = F m ×ˢ F m := by
      ext p
      simp only [P, F, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨h, h₁⟩
        exact ⟨h₁, h.symm.trans h₁⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.trans h₂.symm, h₁⟩
    rw [hcount, card_eq_sum_card_fiberwise hmaps]
    simp_rw [hfib, card_product, Nat.cast_sum, Nat.cast_mul, ← pow_two]
    refine sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    apply (norm_sum_le _ _).trans
    simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun x _ => ?_
    rw [norm_prod]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (w (x i)))
      (fun i _ => hw (x i))
  · calc
      _ = ∏ _i : Fin s, ∑ x : Fin N,
          w x * phase (∑ j, α j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1)) := by simp
      _ = ∑ x : Fin s → Fin N, (∏ i, w (x i)) * phase (∑ j, (moments k x j : ℝ) * α j) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [prod_mul_distrib, ← phase_sum]
        congr 2
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        unfold moments
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ m ∈ D, ∑ x ∈ F m, (∏ i, w (x i)) * phase (∑ j, (moments k x j : ℝ) * α j) :=
        (sum_fiberwise_of_maps_to (s := univ) (g := moments k) (fun x _ => hm x)
          (fun x => (∏ i, w (x i)) * phase (∑ j, (moments k x j : ℝ) * α j))).symm
      _ = _ := by
        refine sum_congr rfl fun m _ => ?_
        change _ = (∑ x ∈ F m, ∏ i, w (x i)) * _
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        have he : moments k x = m := (mem_filter.mp hx).2
        rw [he]

private def frequencyInterval (s N : ℕ) (j : ℕ) : Finset ℤ :=
  Icc (-(↑(s * N ^ j) : ℤ)) (↑(s * N ^ j) : ℤ)

private theorem frequencyInterval_card (s N j : ℕ) :
    (frequencyInterval s N j).card = 2 * (s * N ^ j) + 1 := by
  unfold frequencyInterval
  rw [Int.card_Icc]
  omega

private theorem moment_le {ι : Type*} [Fintype ι] (d s N : ℕ) (w : Fin N → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (α : ι → Fin (d + 1) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ u, (∑ v, ‖∑ m ∈ Icc (-(↑(s * N ^ (d + 1)) : ℤ)) (↑(s * N ^ (d + 1)) : ℤ),
      phase ((m : ℝ) * (α u (Fin.last d) - α v (Fin.last d)))‖) ≤ R) :
    (∑ u, ‖∑ x : Fin N, w x * phase (∑ j : Fin (d + 1),
      α u j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1))‖ ^ (2 * s)) ≤
      (GoldbachVMVT.solutionCount (d + 1) s N : ℝ) *
        (∏ j : Fin d, ((2 * (s * N ^ (j.val + 1)) + 1 : ℕ) : ℝ)) * R := by
  classical
  let D (j : Fin (d + 1)) := frequencyInterval s N (j.val + 1)
  let H := Fintype.piFinset D
  let a (m : Fin (d + 1) → ℤ) := ∑ x ∈ univ.filter (fun x => moments (s := s) (N := N) (d + 1) x = m),
    ∏ i, w (x i)
  let A (u : ι) (m : Fin (d + 1) → ℤ) := phase (∑ j, (m j : ℝ) * α u j)
  let M := ∏ j : Fin d, ((2 * (s * N ^ (j.val + 1)) + 1 : ℕ) : ℝ)
  have hM : 0 ≤ M := by positivity
  have hmem (x : Fin s → Fin N) : moments (d + 1) x ∈ H := by
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have hb : (∑ i, ((x i).val + 1) ^ (j.val + 1)) ≤ s * N ^ (j.val + 1) := by
      calc
        _ ≤ ∑ _i : Fin s, N ^ (j.val + 1) :=
          sum_le_sum fun i _ => Nat.pow_le_pow_left (by have := (x i).isLt; omega) _
        _ = _ := by simp
    change moments (d + 1) x j ∈ frequencyInterval s N (j.val + 1)
    unfold frequencyInterval moments
    exact mem_Icc.mpr ⟨by omega, by exact_mod_cast hb⟩
  have ha : (∑ m ∈ H, ‖a m‖ ^ 2) ≤ GoldbachVMVT.solutionCount (d + 1) s N :=
    (moment_coefficients H hmem w hw (fun _ => 0)).1
  have hpower (u : ι) :
      (∑ x : Fin N, w x * phase (∑ j : Fin (d + 1),
        α u j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1))) ^ s = ∑ m ∈ H, a m * A u m :=
    (moment_coefficients H hmem w hw (α u)).2
  have hnorm (t : ℝ) : ‖phase t‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hK (u v : ι) :
      (∑ m ∈ H, A u m * star (A v m)) =
        ∏ j : Fin (d + 1), ∑ m ∈ D j, phase ((m : ℝ) * (α u j - α v j)) := by
    rw [prod_univ_sum]
    refine sum_congr rfl fun m _ => ?_
    dsimp only [A]
    rw [phase_star, ← phase_add, ← phase_sum, ← sum_neg_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hbox (u v : ι) :
      ‖∑ m ∈ H, A u m * star (A v m)‖ ≤
        M * ‖∑ m ∈ D (Fin.last d), phase ((m : ℝ) * (α u (Fin.last d) - α v (Fin.last d)))‖ := by
    rw [hK, Fin.prod_univ_castSucc, norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => ?_)
    apply (norm_sum_le _ _).trans_eq
    simp [hnorm, D, frequencyInterval_card]
  have hrow' (u : ι) : (∑ v, ‖∑ m ∈ H, A u m * star (A v m)‖) ≤ M * R := by
    apply (sum_le_sum fun v _ => hbox u v).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow u) hM
  simp_rw [pow_mul', ← norm_pow, hpower]
  simp only [norm_pow]
  simpa only [mul_assoc, M] using (sample_matrix H A a (mul_nonneg hM hR) hrow').trans
    (mul_le_mul_of_nonneg_right ha (mul_nonneg hM hR))

end WeylSampling

namespace WeylMinorArc

open Finset Polynomial WeylCompletion

private def sourcePoly (k : ℕ) (α : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Icc 1 k, monomial j (α j)

private theorem source_eval (k : ℕ) (α : ℕ → ℝ) (x : ℝ) :
    (sourcePoly k α).eval x = ∑ j ∈ Icc 1 k, α j * x ^ j := by
  simp [sourcePoly, eval_finsetSum]

private theorem source_degree (k : ℕ) (α : ℕ → ℝ) :
    (sourcePoly k α).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le (m := j) (α j)).trans (mem_Icc.mp hj).2

private def shifted (k : ℕ) (α : ℕ → ℝ) (y γ : ℝ) : Polynomial ℝ :=
  taylor (-y) (sourcePoly k α) + monomial 1 γ

private theorem shifted_coeff (k : ℕ) (α : ℕ → ℝ) (y γ : ℝ) (j : ℕ) :
    (shifted k α y γ).coeff j =
      (∑ i ∈ Icc 1 k, α i * ((i.choose j : ℕ) : ℝ) * (-y) ^ (i-j)) +
      (if j = 1 then γ else 0) := by
  simp only [shifted, sourcePoly, map_sum, coeff_add, finsetSum_coeff, taylor_monomial,
    coeff_C_mul, coeff_X_add_C_pow, coeff_monomial]
  congr 1
  · apply sum_congr rfl
    intro i _
    ring
  · split <;> rename_i h <;> simp_all

private theorem shifted_top (d : ℕ) (α : ℕ → ℝ) (y γ : ℝ) :
    (shifted (d+2) α y γ).coeff (d+2) = α (d+2) := by
  rw [shifted_coeff, ite_eq_right (by omega), add_zero, sum_eq_single (d+2)]
  · simp
  · exact fun i hi hne => by
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne (mem_Icc.mp hi).2 hne)]
      simp
  · simp

private theorem shifted_next (d : ℕ) (α : ℕ → ℝ) (y γ : ℝ) :
    (shifted (d+2) α y γ).coeff (d+1) =
      α (d+1) + α (d+2) * (d+2 : ℕ) * (-y) + (if d+1 = 1 then γ else 0) := by
  rw [shifted_coeff]
  congr 1
  rw [show Icc 1 (d+2) = insert (d+2) (Icc 1 (d+1)) by
    ext i; simp only [mem_Icc, mem_insert]; omega]
  rw [sum_insert (by simp), sum_eq_single (d+1)]
  · simp only [Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one,
      show d+2-(d+1)=1 by omega, Nat.sub_self, pow_zero, pow_one, mul_one]
    ring
  · exact fun i hi hne => by
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne (mem_Icc.mp hi).2 hne)]
      simp
  · simp

private theorem shifted_eval (d : ℕ) (α : ℕ → ℝ) (x y γ : ℝ) :
    (sourcePoly (d+2) α).eval (x-y) + γ*x =
      (shifted (d+2) α y γ).coeff 0 +
      (α (d+2) * x^(d+2) +
        ∑ j : Fin (d+1), (shifted (d+2) α y γ).coeff (j.val+1) * x^(j.val+1)) := by
  let P := shifted (d+2) α y γ
  have hp : P.natDegree < (d+2)+1 := by
    apply Nat.lt_succ_of_le
    unfold P shifted
    exact (natDegree_add_le ..).trans (max_le
      (by simpa only [natDegree_taylor] using source_degree (d+2) α)
      ((natDegree_monomial_le (m := 1) γ).trans (by omega)))
  have he : P.eval x = (sourcePoly (d+2) α).eval (x-y) + γ*x := by
    simp [P, shifted, taylor_eval, sub_eq_add_neg]
  rw [← he, eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [show P.coeff (d+2) = α (d+2) from shifted_top d α y γ]
  ac_rfl

private theorem shifted_norm (d X : ℕ) (α : ℕ → ℝ) (y γ : ℝ) :
    ‖∑ x : Fin (2*X), phase
      ((sourcePoly (d+2) α).eval (((x.val+1 : ℕ):ℝ)-y) + γ*((x.val+1 : ℕ):ℝ))‖ =
    ‖∑ x : Fin (2*X), phase (α (d+2) * ((x.val+1 : ℕ):ℝ)^(d+2)) *
      phase (∑ j : Fin (d+1), (shifted (d+2) α y γ).coeff (j.val+1) *
        ((x.val+1 : ℕ):ℝ)^(j.val+1))‖ := by
  simp_rw [shifted_eval, phase_add, ← mul_sum, norm_mul, norm_phase, one_mul]

private theorem sum_fin_eq_icc {A : Type*} [AddCommMonoid A] (X : ℕ) (f : ℕ → A) :
    (∑ n : Fin X, f (n.val+1)) = ∑ n ∈ Icc 1 X, f n := by
  classical
  refine sum_bij (fun i _ => i.val+1) (fun i _ => mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ (fun _ _ => rfl)
  intro n hn
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hn
  exact ⟨⟨n-1, by omega⟩, mem_univ _, by simp; omega⟩

-- The lower frequency volume argument is adapted from lixiang90,
-- AnalyticNumberTheory.ExponentialSums.VinogradovWeylDenominators.
private theorem lower_volume (d : ℕ) {s N : ℕ} (hs : 0 < s) (hN : 0 < N) :
    (∏ j : Fin d, ((2*(s*N^(j.val+1))+1:ℕ):ℝ)) ≤
      (3*(s:ℝ))^d * (N:ℝ)^((d:ℝ)*(d+1)/2) := by
  have hN' : 0 < (N:ℝ) := by positivity
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h₁ : (1:ℝ) ≤ (s*N^(d+1):ℕ) := by exact_mod_cast Nat.mul_pos hs (pow_pos hN _)
    have hlast : ((2*(s*N^(d+1))+1:ℕ):ℝ) ≤ (3*(s:ℝ))*(N:ℝ)^(d+1) := by
      push_cast at h₁ ⊢
      linarith only [h₁]
    apply (mul_le_mul ih hlast (by positivity) (by positivity)).trans_eq
    rw [show ((d.succ:ℕ):ℝ)*((d.succ:ℕ)+1)/2 =
      (d:ℝ)*(d+1)/2+((d+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add hN', Real.rpow_natCast, pow_succ]
    ring

private theorem mean_bound (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (GoldbachVMVT.solutionCount (d+1) (GoldbachVMVT.criticalIndex (d+1)) N : ℝ) ≤
        C * (N:ℝ)^((GoldbachVMVT.criticalIndex (d+1):ℝ)+δ) := by
  let s := GoldbachVMVT.criticalIndex (d+1)
  have hs : 1 ≤ s := GoldbachVMVT.criticalIndex_pos (by omega)
  obtain ⟨C, hC, hbound⟩ :=
    Conjectures.Goldbach.BdgWooley2016VinogradovMeanValueMainConjecture
      (d+1) s δ (by omega) hs hδ
  refine ⟨2*C, by positivity, fun N hN => ?_⟩
  have hn : 0 < (N:ℝ) := by positivity
  have h := hbound N hN
  change (GoldbachVMVT.solutionCount (d+1) s N : ℝ) ≤ _ at h
  rw [← GoldbachVMVT.criticalIndex_cast (d+1)] at h
  change _ ≤ C * (N:ℝ)^δ * ((N:ℝ)^s + (N:ℝ)^(2*(s:ℝ)-(s:ℝ))) at h
  rw [show 2*(s:ℝ)-(s:ℝ) = (s:ℝ) by ring] at h
  rw [Real.rpow_add hn, Real.rpow_natCast]
  exact h.trans_eq (by rw [Real.rpow_natCast]; ring)

private theorem sum_root {X m : ℕ} (hX : 2 ≤ X) (hm : 2 ≤ m)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 < M) (f : Fin X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∑ x, f x ^ m ≤ M * (X:ℝ)^((m:ℝ)+2*δ)) :
    ∑ x, f x ≤ (1+M) * (X:ℝ)^(2-1/(m:ℝ)+δ) := by
  have hX₀ : 0 < (X:ℝ) := by positivity
  have hX₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hm₀ : 0 < (m:ℝ) := by positivity
  have hm₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hsum : (∑ x, f x)^m ≤ (X:ℝ)^(m-1) * (∑ x, f x^m) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega), card_univ, Fintype.card_fin] using
      (pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin X))) (fun i _ => hf i) (m-1))
  have hM' : M ≤ (1+M)^m := by
    apply (show M ≤ 1+M by linarith).trans
    simpa using pow_le_pow_right₀ (show 1 ≤ 1+M by linarith) (show 1 ≤ m by omega)
  apply le_of_pow_le_pow_left₀ (n := m) (by omega) (by positivity)
  rw [mul_pow, ← Real.rpow_natCast ((X:ℝ)^(2-1/(m:ℝ)+δ)) m, ← Real.rpow_mul hX₀.le]
  refine hsum.trans ( (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [← Real.rpow_natCast (X:ℝ) (m-1), mul_left_comm, ← Real.rpow_add hX₀]
  apply mul_le_mul hM' _ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hX₁
  rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  have hcancel : 1/(m:ℝ)*(m:ℝ) = 1 := by field_simp
  nlinarith only [hcancel, mul_nonneg (sub_nonneg.mpr hm₂) hδ]

private theorem bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) (a : ℤ) (α : ℕ → ℝ), 2 ≤ X → X ≤ q →
      q ≤ X^(d+1) → Nat.Coprime a.natAbs q →
      |α (d+2) - (a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 →
      ‖∑ n ∈ Icc 1 X, phase (∑ j ∈ Icc 1 (d+2), α j * (n:ℝ)^j)‖ ≤
      C * (X:ℝ)^(1-1/((((d+2)*(d+1):ℕ):ℝ))+ε) := by
  classical
  let δ := ε / 2
  let s := GoldbachVMVT.criticalIndex (d+1)
  let m := 2*s
  let v := (d:ℝ)*(d+1)/2
  let E := (s:ℝ)+δ+v
  have hδ : 0 < δ := by positivity
  have hs : 0 < s := GoldbachVMVT.criticalIndex_pos (by omega)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmc : m = (d+2)*(d+1) := by
    dsimp [m, s, GoldbachVMVT.criticalIndex]
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (d+1))), Nat.mul_comm]
  have hsc : (s:ℝ) = ((d:ℝ)+1)*(d+2)/2 := by
    dsimp [s]
    rw [GoldbachVMVT.criticalIndex_cast]
    push_cast
    ring
  obtain ⟨C₀, hC₀, hcomplete⟩ := shiftBound δ hδ
  obtain ⟨C₁, hC₁, hmean⟩ := mean_bound d hδ
  obtain ⟨C₂, hC₂, hrow⟩ := WeylRational.topRowBound (d+1) s (d+2) (by omega) hδ
  let K := (3*(s:ℝ))^d
  let M := C₁ * K * C₂ * (2:ℝ)^E
  have hM : 0 < M := by dsimp [M, K]; positivity
  refine ⟨C₀*(1+M), by positivity, ?_⟩
  intro X q a α hX hXq hq hcop hθ
  have hX₀ : 0 < (X:ℝ) := by positivity
  let R := C₂*(X:ℝ)^(d+1)*(X:ℝ)^δ
  let w (x : Fin (2*X)) := phase (α (d+2) * ((x.val+1 : ℕ):ℝ)^(d+2))
  have hshift : ∀ γ : ℝ, (∑ y : Fin X, ‖∑ x : Fin (2*X), phase
      ((sourcePoly (d+2) α).eval (((x.val+1 : ℕ):ℝ)-(y.val:ℝ)) + γ*((x.val+1 : ℕ):ℝ))‖) ≤
      (1+M)*(X:ℝ)^(2-1/(m:ℝ)+δ) := by
    intro γ
    let b (y : Fin X) (j : Fin (d+1)) :=
      (shifted (d+2) α (y.val:ℝ) γ).coeff (j.val+1)
    have hb (u z : Fin X) : b u (Fin.last d) - b z (Fin.last d) =
        ((d+2:ℕ):ℝ)*(-α (d+2))*((u.val:ℝ)-(z.val:ℝ)) := by
      dsimp only [b, Fin.val_last]
      rw [shifted_next, shifted_next]
      ring
    have hneg : |-α (d+2) - ((-a:ℤ):ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
      simpa only [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm] using hθ
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hcop' : (-a).natAbs.Coprime q := by simpa only [Int.natAbs_neg] using hcop
    have H := WeylSampling.moment_le d s (2*X) w (fun _ => (norm_phase _).le) b R hR
      (fun u => by
        simpa only [hb] using (hrow X q (-a) (-α (d+2)) hX hXq hq hcop' hneg u))
    simp_rw [shifted_norm]
    apply sum_root hX hm hδ.le hM _ (fun _ => norm_nonneg _)
    apply H.trans
    have hvol := lower_volume d hs (show 0 < 2*X by omega)
    have hJ := hmean (2*X) (by omega)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul hJ hvol (by positivity) (by positivity)) hR).trans_eq ?_
    change C₁ * ((2*X:ℕ):ℝ)^((s:ℝ)+δ) *
      (K * ((2*X:ℕ):ℝ)^v) * (C₂*(X:ℝ)^(d+1)*(X:ℝ)^δ) =
        M*(X:ℝ)^((m:ℝ)+2*δ)
    have hexp : E + ((d+1:ℕ):ℝ) + δ = (m:ℝ)+2*δ := by
      dsimp [E, v, m]
      push_cast
      linarith only [hsc]
    rw [show (m:ℝ)+2*δ = E + ((d+1:ℕ):ℝ) + δ from hexp.symm,
      Real.rpow_add hX₀, Real.rpow_add hX₀, Real.rpow_natCast]
    have hscale : ((2*X:ℕ):ℝ)^((s:ℝ)+δ) * ((2*X:ℕ):ℝ)^v = (2:ℝ)^E*(X:ℝ)^E := by
      rw [← Real.rpow_add (by positivity), show (s:ℝ)+δ+v = E from rfl]
      push_cast
      exact Real.mul_rpow (by norm_num) hX₀.le
    dsimp [M]
    linear_combination C₁*K*C₂*(X:ℝ)^(d+1)*(X:ℝ)^δ * hscale
  have H := hcomplete X hX (sourcePoly (d+2) α).eval _ hshift
  simp_rw [source_eval] at H
  rw [sum_fin_eq_icc X (fun n => phase (∑ j ∈ Icc 1 (d+2), α j * (n:ℝ)^j))] at H
  apply H.trans_eq
  rw [← hmc, show (1:ℝ)-1/(m:ℝ)+ε = δ + (2-1/(m:ℝ)+δ) - 1 by dsimp [δ]; ring,
    Real.rpow_sub hX₀, Real.rpow_add hX₀ δ (2-1/(m:ℝ)+δ), Real.rpow_one]
  ring

end WeylMinorArc

theorem Conjectures.Goldbach.BdgBourgain2017MinorArcWeylSumKTimesKMinus1 : (letI := Classical.propDecidable;
∀ (k : ℕ) (ε : ℝ),
  2 ≤ k → 0 < ε →
  ∃ C_weyl : ℝ, 0 < C_weyl ∧
    ∀ (X q : ℕ) (a : ℤ) (α : ℕ → ℝ),
      2 ≤ X → X ≤ q → q ≤ X ^ (k - 1) →
      Nat.Coprime (Int.natAbs a) q →
      |α k - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
      ‖∑ n ∈ Finset.Icc 1 X,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ j ∈ Finset.Icc 1 k, (α j) * ((n : ℝ) ^ j)) : ℝ) : ℂ))‖ ≤
        C_weyl * ((X : ℝ) ^ ((1 : ℝ) - ((1 : ℝ) / (((k * (k - 1) : ℕ) : ℝ))) + ε))) := by
  intro k ε hk hε
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d+2 := ⟨k-2, by omega⟩
  have hd : d+2-1 = d+1 := by omega
  simpa only [hd, WeylCompletion.phase] using WeylMinorArc.bound d hε
