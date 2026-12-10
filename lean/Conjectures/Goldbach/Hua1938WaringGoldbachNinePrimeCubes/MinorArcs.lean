import Mathlib
import Conjectures.Goldbach.Weyl1916PolynomialExponentialSumInequality

namespace NinePrimeCubes.MinorArcs

noncomputable section

open Finset
open AnalyticNumberTheory.ExponentialSums
  (e e_add norm_e linearExpBound linearExpBound_nonneg linearExpBound_neg
    linearExpBound_le_left norm_sum_Ioc_int_e_le_linearExpBound e_nsmul e_intCast e_ne_one_iff)

private theorem scaled_den_le (r : ℚ) (d : ℕ) (hd : 0 < d) :
    (r / (d : ℚ)).den ≤ r.den * d := by
  have hf : r / (d : ℚ) = (r.num : ℚ) / ((r.den * d : ℕ) : ℚ) := by
    rw [Nat.cast_mul, ← div_div, Rat.num_div_den]
  rw [hf]
  have hdvd := Rat.den_dvd r.num ((r.den * d : ℕ) : ℤ)
  rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast] at hdvd
  exact Nat.le_of_dvd (Nat.mul_pos r.pos hd) (Int.natCast_dvd_natCast.mp hdvd)

/-- Scaling a minor-arc frequency by a positive integer leaves its Dirichlet approximant
with a large reduced denominator whenever both the scaled error and denominator fit the arc. -/
theorem scaled_approximation {α W : ℝ} {Q D R T : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hQT : D * T ≤ Q) (hW : 1 / ((D : ℝ) * ((R : ℝ) + 1)) ≤ W)
    (hminor : ∀ r : ℚ, r.den ≤ Q → W < |α - (r : ℝ)|) :
    ∃ r : ℚ, T < r.den ∧ r.den ≤ R ∧
      |α * (D : ℝ) - (r : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
  obtain ⟨r, herror, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (α * (D : ℝ)) hR
  have hd_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hr_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hr_ge : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hR_ge : (r.den : ℝ) ≤ (R : ℝ) := by exact_mod_cast hden
  refine ⟨r, ?_, hden, herror.trans ?_⟩
  · by_contra! hT
    have hrQ : (r / (D : ℚ)).den ≤ Q :=
      (scaled_den_le r D hD).trans ((Nat.mul_comm r.den D).le.trans
        ((Nat.mul_le_mul_left D hT).trans hQT))
    have hscale : α - ((r / (D : ℚ) : ℚ) : ℝ) = (α * (D : ℝ) - (r : ℝ)) / D := by
      push_cast
      field_simp
    have herror' : |α * (D : ℝ) - (r : ℝ)| ≤ 1 / ((R : ℝ) + 1) := by
      refine herror.trans (one_div_le_one_div_of_le (by positivity) ?_)
      exact le_mul_of_one_le_right (by positivity) hr_ge
    apply (not_lt_of_ge _ (hminor _ hrQ))
    rw [hscale, abs_div, abs_of_pos hd_pos]
    calc
      _ ≤ (1 / ((R : ℝ) + 1)) / (D : ℝ) :=
        div_le_div_of_nonneg_right herror' hd_pos.le
      _ = 1 / ((D : ℝ) * ((R : ℝ) + 1)) := by rw [div_div, mul_comm]
      _ ≤ W := hW
  · apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hR_ge.trans (le_add_of_nonneg_right zero_le_one)) hr_pos.le

/-- Type I inner-sum bound on arbitrary translated intervals. Dirichlet approximation is
applied to the scaled leading coefficient, so no coprimality with the multiplier is needed. -/
theorem cubic_typeI_inner {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α W : ℝ) (Q d R T A L : ℕ),
      0 < d → 0 < R → 0 < T → 2 ≤ L → d ^ 3 * T ≤ Q →
      1 / ((d : ℝ)^3 * ((R : ℝ) + 1)) ≤ W →
      (∀ r : ℚ, r.den ≤ Q → W < |α - (r : ℝ)|) →
      ‖∑ n ∈ Icc 1 L, e (α * ((d : ℝ) * ((A : ℝ) + n))^3)‖ ≤
        C * (L : ℝ)^(1 + ε) * (1 / (T : ℝ) + 1 / (L : ℝ) + R / (L : ℝ)^3)^((1 : ℝ) / 4) := by
  obtain ⟨C, hC, hweyl⟩ :=
    Conjectures.Goldbach.Weyl1916PolynomialExponentialSumInequality 3 (by decide) ε hε
  refine ⟨C, hC, ?_⟩
  intro α W Q d R T A L hd hR hT hL hQT hW hminor
  obtain ⟨r, hTden, hden, herror⟩ := scaled_approximation (pow_pos hd 3) hR hQT
    (by exact_mod_cast hW) hminor
  let θ := α * (d : ℝ)^3
  let coeffs : Fin 4 → ℝ := ![θ * (A : ℝ)^3, 3 * θ * (A : ℝ)^2, 3 * θ * (A : ℝ), θ]
  have hcoeff : coeffs (3 : Fin 4) = θ := by rfl
  have hcop : Int.gcd r.num r.den = 1 := by
    simpa only [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one] using r.reduced
  have happrox : |coeffs (3 : Fin 4) - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / (r.den : ℝ)^2 := by
    rw [hcoeff, ← Rat.cast_def]
    simpa only [θ, Nat.cast_pow] using herror
  have hmain := hweyl coeffs r.num r.den r.pos hcop happrox L hL
  have he (n : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ j : Fin 4, coeffs j * (n : ℝ)^j.val : ℝ) : ℂ)) =
      e (α * ((d : ℝ) * ((A : ℝ) + n))^3) := by
    unfold e
    rw [show (∑ j : Fin 4, coeffs j * (n : ℝ)^j.val) = α * ((d : ℝ) * ((A : ℝ) + n))^3 by
      simp [Fin.sum_univ_succ, coeffs, θ]
      ring]
    congr 1
    ring
  simp_rw [he] at hmain
  norm_num at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    (by positivity))
  rw [one_div, one_div]
  gcongr

private theorem norm_sum_mul_sq {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤
      (∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  calc
    _ ≤ (∑ i ∈ s, ‖u i‖ * ‖v i‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le s (fun i => u i * v i)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖)

private theorem norm_sum_sq_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = (∑ i ∈ s, ∑ j ∈ s, f i * star (f j)).re := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem e_mul_star (x y : ℝ) : e x * star (e y) = e (x - y) := by
  rw [AnalyticNumberTheory.ExponentialSums.star_e, ← AnalyticNumberTheory.ExponentialSums.e_add,
    sub_eq_add_neg]

/-- The box Cauchy–Schwarz inequality removes a separate weight on each variable. -/
theorem cubic_box_cauchy {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (A B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ x ∈ s, ‖a x‖ ≤ A) (hb : ∀ y ∈ t, ‖b y‖ ≤ B) (f : ι → κ → ℝ) :
    ‖∑ x ∈ s, a x * ∑ y ∈ t, b y * e (f x y)‖ ^ 4 ≤
      ((s.card : ℝ) * A^2)^2 * ((t.card : ℝ) * B^2)^2 *
        (∑ y ∈ t, ∑ z ∈ t, ∑ x ∈ s, ∑ w ∈ s,
          e ((f x y - f x z) - (f w y - f w z))).re := by
  classical
  let u (x : ι) : ℂ := ∑ y ∈ t, b y * e (f x y)
  let v (y z : κ) : ℂ := ∑ x ∈ s, e (f x y - f x z)
  let total : ℝ := ∑ x ∈ s, ‖u x‖^2
  have ht0 : 0 ≤ total := sum_nonneg (fun _ _ => sq_nonneg _)
  have hsz : (∑ x ∈ s, ‖a x‖^2) ≤ (s.card : ℝ) * A^2 := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (ha x hx) 2) :
        (∑ x ∈ s, ‖a x‖^2) ≤ ∑ _x ∈ s, A^2)
  have hfirst : ‖∑ x ∈ s, a x * u x‖ ^ 2 ≤ (s.card : ℝ) * A^2 * total :=
    (norm_sum_mul_sq s a u).trans (mul_le_mul_of_nonneg_right hsz ht0)
  have hexp : total = (∑ y ∈ t, ∑ z ∈ t, (b y * star (b z)) * v y z).re := by
    simp_rw [total, u, norm_sum_sq_eq, ← Complex.reCLM_apply, ← map_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun z _ => ?_)
    simp only [v, mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [star_mul', ← e_mul_star]
    ring
  have hnext : total^2 ≤ ((t.card : ℝ) * B^2)^2 * ∑ y ∈ t, ∑ z ∈ t, ‖v y z‖^2 := by
    let value (p : κ × κ) : ℂ := v p.1 p.2
    let weight (p : κ × κ) : ℂ := b p.1 * star (b p.2)
    have hw : (∑ p ∈ t ×ˢ t, ‖weight p‖^2) ≤ ((t.card : ℝ) * B^2)^2 := by
      calc
        _ ≤ ∑ _p ∈ t ×ˢ t, (B^2)^2 := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hy, hz⟩ := mem_product.mp hp
          simp only [weight, norm_mul, norm_star, pow_two B]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul (hb _ hy) (hb _ hz) (norm_nonneg _) hB) 2
        _ = _ := by simp [pow_two]; ring
    have hre : total ≤ ‖∑ p ∈ t ×ˢ t, weight p * value p‖ := by
      rw [hexp, sum_product]
      exact Complex.re_le_norm _
    calc
      _ ≤ ‖∑ p ∈ t ×ˢ t, weight p * value p‖^2 := pow_le_pow_left₀ ht0 hre 2
      _ ≤ (∑ p ∈ t ×ˢ t, ‖weight p‖^2) * (∑ p ∈ t ×ˢ t, ‖value p‖^2) :=
        norm_sum_mul_sq _ _ _
      _ ≤ _ := by
        rw [sum_product t t (fun p => ‖value p‖^2)]
        exact mul_le_mul_of_nonneg_right hw
          (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
  have hlast : (∑ y ∈ t, ∑ z ∈ t, ‖v y z‖^2) =
      (∑ y ∈ t, ∑ z ∈ t, ∑ x ∈ s, ∑ w ∈ s,
        e ((f x y - f x z) - (f w y - f w z))).re := by
    simp_rw [v, norm_sum_sq_eq, e_mul_star, ← Complex.reCLM_apply, ← map_sum]
  calc
    _ = (‖∑ x ∈ s, a x * u x‖^2)^2 := by rw [← pow_mul]
    _ ≤ ((s.card : ℝ) * A^2 * total)^2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc, ← hlast]
      exact mul_le_mul_of_nonneg_left hnext (sq_nonneg _)

private def overlap (s : Finset ℤ) (h : ℤ) : Finset ℤ :=
  s.filter (fun x => x + h ∈ s)

private theorem overlap_subset (s : Finset ℤ) (h : ℤ) : overlap s h ⊆ s :=
  filter_subset _ _

private theorem sum_pair_shift {R : Type*} [AddCommMonoid R] (s hs : Finset ℤ)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ hs) (g : ℤ → ℤ → R) :
    (∑ x ∈ s, ∑ y ∈ s, g x y) = ∑ h ∈ hs, ∑ y ∈ overlap s h, g (y+h) y := by
  classical
  rw [← sum_product s s (fun p => g p.1 p.2)]
  symm
  rw [← sum_sigma hs (overlap s) (fun p => g (p.2 + p.1) p.2)]
  refine sum_bij (fun p _ => (p.2 + p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨_, h⟩ := mem_sigma.mp hp
    obtain ⟨hy, hx⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨hx, hy⟩
  · intro p _ q _ hpq
    rcases p with ⟨h, y⟩
    rcases q with ⟨k, z⟩
    obtain hdm := congrArg Prod.fst hpq
    obtain hdy := congrArg Prod.snd hpq
    dsimp at hdm hdy
    have hhk : h = k := by omega
    subst k
    subst z
    rfl
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hsum : y + (x - y) = x := by omega
    exact ⟨⟨x-y, y⟩, mem_sigma.mpr ⟨hd x hx y hy, mem_filter.mpr ⟨hy, by simpa only [hsum] using hx⟩⟩,
      Prod.ext hsum rfl⟩

private def mixedDiff (f : ℤ → ℤ → ℝ) (h k x y : ℤ) : ℝ :=
  (f (x+h) (y+k) - f (x+h) y) - (f x (y+k) - f x y)

private theorem cubic_box_shift (s t hs ht : Finset ℤ)
    (hxs : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ hs)
    (hys : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ ht)
    (a b : ℤ → ℂ) (A B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ x ∈ s, ‖a x‖ ≤ A) (hb : ∀ y ∈ t, ‖b y‖ ≤ B)
    (f : ℤ → ℤ → ℝ) :
    ‖∑ x ∈ s, a x * ∑ y ∈ t, b y * e (f x y)‖ ^ 4 ≤
      ((s.card : ℝ) * A^2)^2 * ((t.card : ℝ) * B^2)^2 *
        ∑ h ∈ hs, ∑ k ∈ ht,
          ‖∑ x ∈ overlap s h, ∑ y ∈ overlap t k, e (mixedDiff f h k x y)‖ := by
  refine (cubic_box_cauchy s t a b A B hB ha hb f).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_pair_shift t ht hys]
  have hre (k y : ℤ) :
      (∑ x ∈ s, ∑ w ∈ s, e ((f x (y+k) - f x y) - (f w (y+k) - f w y))) =
      ∑ h ∈ hs, ∑ x ∈ overlap s h, e (mixedDiff f h k x y) :=
    sum_pair_shift s hs hxs _
  simp_rw [hre]
  simp_rw [sum_comm (s := overlap t _) (t := hs)]
  rw [sum_comm (s := ht) (t := hs)]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_))
  have hor : (∑ k ∈ ht, ∑ y ∈ overlap t k, ∑ x ∈ overlap s h, e (mixedDiff f h k x y)) =
      ∑ k ∈ ht, ∑ x ∈ overlap s h, ∑ y ∈ overlap t k, e (mixedDiff f h k x y) := by
    exact sum_congr rfl fun k _ => sum_comm
  rw [hor]
  exact norm_sum_le _ _

private theorem sum_fourth_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ x ∈ s, u x)^4 ≤ (s.card : ℝ)^3 * ∑ x ∈ s, (u x)^4 := by
  have hcs (v : ι → ℝ) : (∑ x ∈ s, v x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, (v x)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v
  calc
    _ ≤ ((s.card : ℝ) * ∑ x ∈ s, (u x)^2)^2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hcs u) 2
    _ = (s.card : ℝ)^2 * (∑ x ∈ s, (u x)^2)^2 := by rw [mul_pow]
    _ ≤ (s.card : ℝ)^2 * ((s.card : ℝ) * ∑ x ∈ s, (u x)^4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      convert hcs (fun x => (u x)^2) using 2
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by ring

/-- Two applications of box differencing leave an unweighted sum over intersections of the
original intervals and their translates. -/
theorem cubic_box_second_difference (s t hs ht : Finset ℤ)
    (hxs : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ hs)
    (hys : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ ht)
    (a b : ℤ → ℂ) (A B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ x ∈ s, ‖a x‖ ≤ A) (hb : ∀ y ∈ t, ‖b y‖ ≤ B)
    (f : ℤ → ℤ → ℝ) :
    ‖∑ x ∈ s, a x * ∑ y ∈ t, b y * e (f x y)‖ ^ 16 ≤
      ((s.card : ℝ) * A^2)^8 * ((t.card : ℝ) * B^2)^8 *
        (((hs.card : ℝ) * (ht.card : ℝ))^3 * ((s.card : ℝ) * (t.card : ℝ))^2) *
        ∑ h ∈ hs, ∑ k ∈ ht, ∑ j ∈ hs, ∑ l ∈ ht,
          ‖∑ x ∈ overlap (overlap s h) j, ∑ y ∈ overlap (overlap t k) l,
            e (mixedDiff (mixedDiff f h k) j l x y)‖ := by
  let Z (h k : ℤ) : ℝ := ‖∑ x ∈ overlap s h, ∑ y ∈ overlap t k, e (mixedDiff f h k x y)‖
  let W (h k : ℤ) : ℝ := ∑ j ∈ hs, ∑ l ∈ ht,
    ‖∑ x ∈ overlap (overlap s h) j, ∑ y ∈ overlap (overlap t k) l,
      e (mixedDiff (mixedDiff f h k) j l x y)‖
  let C : ℝ := ((s.card : ℝ) * A^2)^2 * ((t.card : ℝ) * B^2)^2
  have hfirst := cubic_box_shift s t hs ht hxs hys a b A B hB ha hb f
  change _ ≤ C * ∑ h ∈ hs, ∑ k ∈ ht, Z h k at hfirst
  have hsecond (h k : ℤ) : Z h k ^4 ≤ ((s.card : ℝ) * (t.card : ℝ))^2 * W h k := by
    have hp := cubic_box_shift (overlap s h) (overlap t k) hs ht
      (fun x hx y hy => hxs x (overlap_subset s h hx) y (overlap_subset s h hy))
      (fun x hx y hy => hys x (overlap_subset t k hx) y (overlap_subset t k hy))
      (fun _ => 1) (fun _ => 1) 1 1 zero_le_one
      (fun _ _ => by simp) (fun _ _ => by simp) (mixedDiff f h k)
    dsimp only [Z, W]
    simp only [one_mul, one_pow, mul_one] at hp
    refine hp.trans ?_
    rw [mul_pow]
    have hsCard : ((overlap s h).card : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast card_le_card (overlap_subset s h)
    have htCard : ((overlap t k).card : ℝ) ≤ (t.card : ℝ) := by
      exact_mod_cast card_le_card (overlap_subset t k)
    have hW0 : 0 ≤ W h k := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    exact mul_le_mul_of_nonneg_right (by gcongr) hW0
  have hholder : (∑ h ∈ hs, ∑ k ∈ ht, Z h k)^4 ≤
      ((hs.card : ℝ) * (ht.card : ℝ))^3 * ∑ h ∈ hs, ∑ k ∈ ht, Z h k ^4 := by
    simpa only [sum_product, card_product, Nat.cast_mul] using
      sum_fourth_le (hs ×ˢ ht) (fun p => Z p.1 p.2)
  have hlast : (∑ h ∈ hs, ∑ k ∈ ht, Z h k ^4) ≤
      ((s.card : ℝ) * (t.card : ℝ))^2 * ∑ h ∈ hs, ∑ k ∈ ht, W h k := by
    simp_rw [mul_sum]
    exact sum_le_sum fun h _ => sum_le_sum fun k _ => hsecond h k
  calc
    _ ≤ (C * ∑ h ∈ hs, ∑ k ∈ ht, Z h k)^4 := by
      rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hfirst 4
    _ ≤ C^4 * (((hs.card : ℝ) * (ht.card : ℝ))^3 *
      (((s.card : ℝ) * (t.card : ℝ))^2 * ∑ h ∈ hs, ∑ k ∈ ht, W h k)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (hholder.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left hlast (by positivity)
    _ = _ := by dsimp only [C, W]; ring

private theorem overlap_Ioc (a b h : ℤ) :
    overlap (Ioc a b) h = Ioc (max a (a-h)) (min b (b-h)) := by
  ext x
  simp only [overlap, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  omega

private theorem norm_affine_on_overlap (a : ℤ) (M : ℕ) (h j : ℤ) (β γ : ℝ) :
    ‖∑ x ∈ overlap (overlap (Ioc a (a+M)) h) j, e (β * (x : ℝ) + γ)‖ ≤
      linearExpBound (M : ℝ) β := by
  rw [overlap_Ioc, overlap_Ioc]
  let a' := max (max a (a-h)) (max a (a-h)-j)
  let b' := min (min (a+(M : ℤ)) (a+M-h)) (min (a+M) (a+M-h)-j)
  change ‖∑ x ∈ Ioc a' b', e (β * (x : ℝ) + γ)‖ ≤ _
  by_cases hab : a' ≤ b'
  · simp only [e_add, ← sum_mul, norm_mul, norm_e, mul_one]
    apply norm_sum_Ioc_int_e_le_linearExpBound β hab
    dsimp only [a', b']
    omega
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hab), sum_empty, norm_zero]
    exact linearExpBound_nonneg (Nat.cast_nonneg M) _

private theorem linearExpBound_abs_freq (M α : ℝ) (d : ℤ) :
    linearExpBound M (α * (d : ℝ)) = linearExpBound M (α * (d.natAbs : ℝ)) := by
  by_cases hd : 0 ≤ d
  · have hdc : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    congr 2
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) hdc.symm
  · have hdc : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hd)
    have hdc' : (d.natAbs : ℝ) = -(d : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : ℝ)) hdc
    rw [hdc', mul_neg, linearExpBound_neg]

private def shiftFreq (h k j l y : ℤ) : ℤ :=
  18 * h * j * k * l * (2*y + k+l)

private theorem cubic_mixed_linear_bound (a : ℤ) (M : ℕ) (h k j l y : ℤ) (α : ℝ) :
    ‖∑ x ∈ overlap (overlap (Ioc a (a+M)) h) j,
      e (mixedDiff (mixedDiff (fun (u v : ℤ) => α * (u : ℝ)^3 * (v : ℝ)^3) h k) j l x y)‖ ≤
      linearExpBound (M : ℝ) (α * ((shiftFreq h k j l y).natAbs : ℝ)) := by
  have heq (x : ℤ) :
      mixedDiff (mixedDiff (fun (u v : ℤ) => α * (u : ℝ)^3 * (v : ℝ)^3) h k) j l x y =
        (α * (shiftFreq h k j l y : ℝ)) * (x : ℝ) +
          α * (9 * (h : ℝ) * j * k * l * (2 * (y : ℝ) + k + l)) * ((h : ℝ) + j) := by
    unfold mixedDiff shiftFreq
    push_cast
    ring
  simp_rw [heq]
  rw [← linearExpBound_abs_freq (M : ℝ) α (shiftFreq h k j l y)]
  exact norm_affine_on_overlap a M h j _ _

private def shiftRange (M : ℕ) : Finset ℤ := Icc (-(M : ℤ)) (M : ℤ)

private theorem card_shiftRange (M : ℕ) (hM : 1 ≤ M) : (shiftRange M).card ≤ 3 * M := by
  rw [shiftRange, Int.card_Icc]
  omega

private theorem Ioc_width_card (a : ℤ) (M : ℕ) : (Ioc a (a+(M : ℤ))).card = M := by
  rw [Int.card_Ioc]
  omega

private abbrev FrequencyArgs := ℤ × ℤ × ℤ × ℤ × ℤ

private def frequencyBox (M N b : ℕ) : Finset FrequencyArgs :=
  shiftRange M ×ˢ shiftRange N ×ˢ shiftRange M ×ˢ shiftRange N ×ˢ
    Ioc (b : ℤ) ((b : ℤ) + (N : ℤ))

private def frequencyTuple (p : FrequencyArgs) : Fin 6 → ℤ :=
  ![18, p.1, p.2.1, p.2.2.1, p.2.2.2.1, 2*p.2.2.2.2+p.2.1+p.2.2.2.1]

private def frequency (p : FrequencyArgs) : ℕ :=
  (shiftFreq p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).natAbs

private theorem frequency_eq_product (p : FrequencyArgs) :
    frequency p = ∏ i, (frequencyTuple p i).natAbs := by
  simp [frequency, frequencyTuple, shiftFreq, Fin.prod_univ_succ, Int.natAbs_mul]
  ring

private theorem frequencyTuple_injective : Function.Injective frequencyTuple := by
  rintro ⟨h, k, j, l, y⟩ ⟨h', k', j', l', y'⟩ hp
  have hh : h = h' := congrFun hp 1
  have hk : k = k' := congrFun hp 2
  have hj : j = j' := congrFun hp 3
  have hl : l = l' := congrFun hp 4
  have hy : 2*y + k + l = 2*y' + k' + l' := congrFun hp 5
  have he : y = y' := by omega
  simp only [hh, hk, hj, hl, he]

private theorem frequency_box_bounds {M N b : ℕ} (hb : N ≤ b)
    {p : FrequencyArgs} (hp : p ∈ frequencyBox M N b) :
    p.1.natAbs ≤ M ∧ p.2.1.natAbs ≤ N ∧ p.2.2.1.natAbs ≤ M ∧ p.2.2.2.1.natAbs ≤ N ∧
      0 < 2*p.2.2.2.2+p.2.1+p.2.2.2.1 ∧
      (2*p.2.2.2.2+p.2.1+p.2.2.2.1).natAbs ≤ 2*b+4*N := by
  rcases p with ⟨h, k, j, l, y⟩
  simp only [frequencyBox, mem_product, shiftRange, mem_Icc, mem_Ioc] at hp
  obtain ⟨hh, hk, hj, hl, hy⟩ := hp
  dsimp only
  omega

private theorem frequency_le {M N b : ℕ} (hb : N ≤ b)
    {p : FrequencyArgs} (hp : p ∈ frequencyBox M N b) :
    frequency p ≤ 18 * M * N * M * N * (2*b+4*N) := by
  obtain ⟨hh, hk, hj, hl, _, hy⟩ := frequency_box_bounds hb hp
  simp only [frequency, shiftFreq, Int.natAbs_mul]
  change 18 * p.1.natAbs * p.2.2.1.natAbs * p.2.1.natAbs * p.2.2.2.1.natAbs *
    (2*p.2.2.2.2+p.2.1+p.2.2.2.1).natAbs ≤ _
  rw [show (18 * p.1.natAbs * p.2.2.1.natAbs * p.2.1.natAbs * p.2.2.2.1.natAbs *
      (2*p.2.2.2.2+p.2.1+p.2.2.2.1).natAbs : ℕ) =
        18 * p.1.natAbs * p.2.1.natAbs * p.2.2.1.natAbs * p.2.2.2.1.natAbs *
        (2*p.2.2.2.2+p.2.1+p.2.2.2.1).natAbs by ring]
  gcongr

private theorem frequency_fiber_le (M N b r : ℕ) (hb : N ≤ b) (hr : 0 < r) :
    ((frequencyBox M N b).filter (fun p => frequency p = r)).card ≤
      64 * r.divisors.card^5 := by
  let K := max 18 (max M (2*b+4*N))
  let S := (Fintype.piFinset (fun _ : Fin 6 => Icc (-(K : ℤ)) (K : ℤ))).filter
    (fun t => ∏ i, (t i).natAbs = r)
  have hmaps (p : FrequencyArgs) (hp : p ∈ (frequencyBox M N b).filter (fun p => frequency p = r)) :
      frequencyTuple p ∈ S := by
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    obtain ⟨hh, hk, hj, hl, _, hy⟩ := frequency_box_bounds hb hp
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, (frequency_eq_product p).symm.trans hpr⟩
    intro i
    rw [mem_Icc]
    have ha : 18 ≤ K := le_max_left _ _
    have hM : M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hN : N ≤ K := (show N ≤ 2*b+4*N by omega).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have hY : 2*b+4*N ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have ht : (frequencyTuple p i).natAbs ≤ K := by
      fin_cases i
      · exact ha
      · exact hh.trans hM
      · exact hk.trans hN
      · exact hj.trans hM
      · exact hl.trans hN
      · exact hy.trans hY
    omega
  exact (card_le_card_of_injOn frequencyTuple hmaps (fun a _ c _ h => frequencyTuple_injective h)).trans
    (AnalyticNumberTheory.ExponentialSums.card_int_tuples_prod_natAbs_eq_le 6 K r (by decide) hr)

private theorem frequency_zero_card (M N b : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hb : N ≤ b) :
    ((frequencyBox M N b).filter (fun p => frequency p = 0)).card ≤
      54 * M * N^3 + 54 * M^2 * N^2 := by
  classical
  let s := shiftRange M
  let t := shiftRange N
  let I := Ioc (b : ℤ) ((b : ℤ) + (N : ℤ))
  let Z : Finset ℤ := {0}
  let A := Z ×ˢ t ×ˢ s ×ˢ t ×ˢ I
  let B := s ×ˢ Z ×ˢ s ×ˢ t ×ˢ I
  let C := s ×ˢ t ×ˢ Z ×ˢ t ×ˢ I
  let D := s ×ˢ t ×ˢ s ×ˢ Z ×ˢ I
  have hzSub : ((frequencyBox M N b).filter (fun p => frequency p = 0)) ⊆ A ∪ B ∪ C ∪ D := by
    rintro ⟨h, k, j, l, y⟩ hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨_, _, _, _, hy, _⟩ := frequency_box_bounds hb hp
    have hzero : h = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0 := by
      simpa only [frequency, shiftFreq, Int.natAbs_eq_zero, mul_eq_zero, reduceCtorEq,
        false_or, or_false, (show (18 : ℤ) ≠ 0 by decide), hy.ne', or_assoc] using hz
    have hmem : h ∈ s ∧ k ∈ t ∧ j ∈ s ∧ l ∈ t ∧ y ∈ I := by
      simpa only [frequencyBox, mem_product] using hp
    obtain ⟨hh, hk, hj, hl, hY⟩ := hmem
    simp only [A, B, C, D, Z, mem_union, mem_product, mem_singleton]
    rcases hzero with (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl ⟨rfl, hk, hj, hl, hY⟩))
    · exact Or.inl (Or.inr ⟨hh, hk, rfl, hl, hY⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hh, rfl, hj, hl, hY⟩))
    · exact Or.inr ⟨hh, hk, hj, rfl, hY⟩
  have hs : s.card ≤ 3*M := card_shiftRange M hM
  have ht : t.card ≤ 3*N := card_shiftRange N hN
  have hI : I.card = N := Ioc_width_card b N
  have hA : A.card ≤ 27 * M * N^3 := by
    simp only [A, card_product, Z, card_singleton, one_mul, hI]
    calc
      _ ≤ (3*N)*((3*M)*((3*N)*N)) := by gcongr
      _ = _ := by ring
  have hB : B.card ≤ 27 * M^2 * N^2 := by
    simp only [B, card_product, Z, card_singleton, one_mul, hI]
    calc
      _ ≤ (3*M)*((3*M)*((3*N)*N)) := by gcongr
      _ = _ := by ring
  have hAC : C.card = A.card := by simp only [A, C, card_product, Z, card_singleton]; ring
  have hBD : D.card = B.card := by simp only [B, D, card_product, Z, card_singleton]; ring
  calc
    _ ≤ (A ∪ B ∪ C ∪ D).card := card_le_card hzSub
    _ ≤ A.card + B.card + C.card + D.card := by
      exact (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    _ ≤ _ := by
      rw [hAC, hBD]
      calc
        _ ≤ 27 * M * N^3 + 27 * M^2 * N^2 + 27 * M * N^3 + 27 * M^2 * N^2 :=
          by gcongr
        _ = _ := by ring

private theorem frequency_sum_bound (M N b : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hb : N ≤ b)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (D : ℝ) (hD : 0 ≤ D) (hdiv : ∀ r ∈ Icc 1 (18*M*N*M*N*(2*b+4*N)),
      (r.divisors.card : ℝ) ≤ D) :
    let X := 18*M*N*M*N*(2*b+4*N)
    ∑ p ∈ frequencyBox M N b, linearExpBound (M : ℝ) (α * (frequency p : ℝ)) ≤
      54*(M : ℝ)^2*(N : ℝ)^3 + 54*(M : ℝ)^3*(N : ℝ)^2 +
        576*D^5*(((X : ℝ)+q)*Real.log (2*(q : ℝ))+(X : ℝ)*M/q) := by
  intro X
  classical
  let S := frequencyBox M N b
  let F (r : ℕ) := linearExpBound (M : ℝ) (α * (r : ℝ))
  rw [← sum_filter_add_sum_filter_not S (fun p => frequency p = 0) (fun p => F (frequency p))]
  gcongr
  · calc
      _ ≤ ∑ _p ∈ S.filter (fun p => frequency p = 0), (M : ℝ) := by
        exact sum_le_sum fun _ _ => linearExpBound_le_left _ _
      _ = ((S.filter (fun p => frequency p = 0)).card : ℝ) * (M : ℝ) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ (54*(M : ℝ)*(N : ℝ)^3 + 54*(M : ℝ)^2*(N : ℝ)^2) * (M : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)
        exact_mod_cast frequency_zero_card M N b hM hN hb
      _ = _ := by ring
  · have hmaps (p : FrequencyArgs) (hp : p ∈ S.filter (fun p => ¬ frequency p = 0)) :
        frequency p ∈ Icc 1 X := by
      obtain ⟨hpr, hpos⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos, frequency_le hb hpr⟩
    have hfib := sum_fiberwise_of_maps_to hmaps (fun p => F (frequency p))
    rw [← hfib]
    calc
      _ ≤ 64*D^5 * ∑ r ∈ Icc 1 X, F r := by
        rw [mul_sum]
        refine sum_le_sum fun r hr => ?_
        let P := S.filter (fun p => frequency p = r)
        have hfilter : ((S.filter (fun p => ¬ frequency p = 0)).filter
            (fun p => frequency p = r)) = P := by
          ext p
          simp only [P, mem_filter]
          have hrpos : 0 < r := (mem_Icc.mp hr).1
          grind
        rw [hfilter]
        have heq : (∑ p ∈ P, F (frequency p)) = (P.card : ℝ) * F r := by
          trans ∑ _p ∈ P, F r
          · exact sum_congr rfl fun p hp => congrArg F (mem_filter.mp hp).2
          · simp only [sum_const, nsmul_eq_mul]
        rw [heq]
        refine mul_le_mul_of_nonneg_right ?_ (linearExpBound_nonneg (Nat.cast_nonneg M) _)
        have hf : (P.card : ℝ) ≤ 64*(r.divisors.card : ℝ)^5 := by
          exact_mod_cast frequency_fiber_le M N b r hb (mem_Icc.mp hr).1
        exact hf.trans (by gcongr; exact hdiv r hr)
      _ ≤ 64*D^5 * (9 * (((X : ℝ)+q)*Real.log (2*(q : ℝ))+(X : ℝ)*M/q)) := by
        exact mul_le_mul_of_nonneg_left
          (AnalyticNumberTheory.ExponentialSums.sum_Icc_linearExpBound_le hq hcop happrox X
            (Nat.cast_nonneg M)) (by positivity)
      _ = _ := by ring

/-- A rational-denominator bound for bounded bilinear cubic exponential sums on rectangles.
The diagonal contributions come from vanishing shifts, and the remaining sum uses the
linear exponential bound with five divisor factors. -/
theorem cubic_typeII_rectangle (M N b : ℕ) (a₀ : ℤ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hb : N ≤ b)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2)
    (u v : ℤ → ℂ) (A B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : ∀ x ∈ Ioc a₀ (a₀+(M : ℤ)), ‖u x‖ ≤ A)
    (hv : ∀ y ∈ Ioc (b : ℤ) ((b : ℤ)+N), ‖v y‖ ≤ B)
    (hdiv : ∀ r ∈ Icc 1 (18*M*N*M*N*(2*b+4*N)), (r.divisors.card : ℝ) ≤ D) :
    let X := 18*M*N*M*N*(2*b+4*N)
    ‖∑ x ∈ Ioc a₀ (a₀+(M : ℤ)), u x * ∑ y ∈ Ioc (b : ℤ) ((b : ℤ)+N),
      v y * e (α * (x : ℝ)^3 * (y : ℝ)^3)‖ ^ 16 ≤
      729 * ((M : ℝ) * (N : ℝ))^13 * A^16 * B^16 *
        (54*(M : ℝ)^2*(N : ℝ)^3 + 54*(M : ℝ)^3*(N : ℝ)^2 +
          576*D^5*(((X : ℝ)+q)*Real.log (2*(q : ℝ))+(X : ℝ)*M/q)) := by
  intro X
  let s := Ioc a₀ (a₀+(M : ℤ))
  let t := Ioc (b : ℤ) ((b : ℤ)+N)
  let H := shiftRange M
  let K := shiftRange N
  let f (x y : ℤ) := α * (x : ℝ)^3 * (y : ℝ)^3
  have hx (x : ℤ) (hx : x ∈ s) (y : ℤ) (hy : y ∈ s) : x-y ∈ H := by
    simp only [s, mem_Ioc] at hx hy
    simp only [H, shiftRange, mem_Icc]
    omega
  have hy (x : ℤ) (hx : x ∈ t) (y : ℤ) (hy : y ∈ t) : x-y ∈ K := by
    simp only [t, mem_Ioc] at hx hy
    simp only [K, shiftRange, mem_Icc]
    omega
  let W := ∑ h ∈ H, ∑ k ∈ K, ∑ j ∈ H, ∑ l ∈ K,
    ‖∑ x ∈ overlap (overlap s h) j, ∑ y ∈ overlap (overlap t k) l,
      e (mixedDiff (mixedDiff f h k) j l x y)‖
  have hpre := cubic_box_second_difference s t H K hx hy u v A B hB hu hv f
  change _ ≤ ((s.card : ℝ) * A^2)^8 * ((t.card : ℝ) * B^2)^8 *
    (((H.card : ℝ) * (K.card : ℝ))^3 * ((s.card : ℝ) * (t.card : ℝ))^2) * W at hpre
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hW : W ≤ ∑ p ∈ frequencyBox M N b, linearExpBound (M : ℝ) (α * (frequency p : ℝ)) := by
    simp only [W, frequencyBox, sum_product, frequency]
    refine sum_le_sum fun h _ => sum_le_sum fun k _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
    have hswap : (∑ x ∈ overlap (overlap s h) j, ∑ y ∈ overlap (overlap t k) l,
      e (mixedDiff (mixedDiff f h k) j l x y)) =
        ∑ y ∈ overlap (overlap t k) l, ∑ x ∈ overlap (overlap s h) j,
          e (mixedDiff (mixedDiff f h k) j l x y) := sum_comm
    rw [hswap]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ =>
      cubic_mixed_linear_bound a₀ M h k j l y α).trans ?_)
    exact sum_le_sum_of_subset_of_nonneg
      ((overlap_subset (overlap t k) l).trans (overlap_subset t k))
      (fun _ _ _ => linearExpBound_nonneg (Nat.cast_nonneg M) _)
  have hH : (H.card : ℝ) ≤ 3*(M : ℝ) := by exact_mod_cast card_shiftRange M hM
  have hK : (K.card : ℝ) ≤ 3*(N : ℝ) := by exact_mod_cast card_shiftRange N hN
  have hsc : s.card = M := Ioc_width_card a₀ M
  have htc : t.card = N := Ioc_width_card b N
  rw [hsc, htc] at hpre
  refine hpre.trans ?_
  calc
    _ ≤ ((M : ℝ) * A^2)^8 * ((N : ℝ) * B^2)^8 *
        ((3*(M : ℝ) * (3*(N : ℝ)))^3 * ((M : ℝ) * (N : ℝ))^2) * W := by gcongr
    _ = 729 * ((M : ℝ) * (N : ℝ))^13 * A^16 * B^16 * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hW.trans (frequency_sum_bound M N b hM hN hb α a q hq hcop happrox D hD hdiv)) (by positivity)

private theorem interval_character_orthogonality (b : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (y z : ℤ) (hy : y ∈ Ioc b (b+(N : ℤ))) (hz : z ∈ Ioc b (b+(N : ℤ))) :
    (∑ j ∈ Icc 1 N, e (((j : ℝ)/(N : ℝ))*((y : ℝ)-(z : ℝ)))) =
      if y = z then (N : ℂ) else 0 := by
  by_cases heq : y = z
  · subst z
    simp [Nat.card_Icc]
  rw [ite_eq_right heq]
  let θ : ℝ := ((y : ℝ)-(z : ℝ))/(N : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hθ : e θ ≠ 1 := by
    apply (e_ne_one_iff θ).mpr
    intro j hj
    have hm := (div_eq_iff hN0).mp hj
    have hm' : y-z = j*(N : ℤ) := by exact_mod_cast hm
    simp only [mem_Ioc] at hy hz
    by_cases hj0 : 0 ≤ j
    · have hj1 : 1 ≤ j := by
        by_contra! hjlt
        have hz0 : j = 0 := by omega
        rw [hz0, zero_mul] at hm'
        omega
      have hmul := mul_le_mul_of_nonneg_right hj1 (Int.natCast_nonneg N)
      omega
    · have hj1 : j ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_right hj1 (Int.natCast_nonneg N)
      omega
  have hpow : e θ ^ N = 1 := by
    rw [← e_nsmul]
    have ht : (N : ℝ)*θ = ((y-z : ℤ) : ℝ) := by
      dsimp only [θ]
      push_cast
      field_simp
    rw [ht, e_intCast]
  have hI : Icc 1 N = Ico 1 (N+1) := by ext j; simp only [mem_Icc, mem_Ico]; omega
  calc
    _ = ∑ j ∈ Ico 1 (N+1), e θ ^ j := by
      rw [hI]
      refine sum_congr rfl fun j _ => ?_
      rw [← e_nsmul]
      congr 1
      dsimp only [θ]
      ring
    _ = _ := by rw [geom_sum_Ico hθ (by omega), pow_succ, hpow, one_mul, pow_one, sub_self, zero_div]

private theorem interval_character_cutoff (b c : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (y : ℤ) (hy : y ∈ Ioc b (b+(N : ℤ))) :
    (∑ j ∈ Icc 1 N, e (((j : ℝ)/(N : ℝ))*(y : ℝ)) *
      ∑ z ∈ (Ioc b (b+(N : ℤ))).filter (fun z => z ≤ c), e (-(j : ℝ)/(N : ℝ)*(z : ℝ))) =
      if y ≤ c then (N : ℂ) else 0 := by
  simp_rw [mul_sum, ← e_add]
  rw [sum_comm]
  calc
    _ = ∑ z ∈ (Ioc b (b+(N : ℤ))).filter (fun z => z ≤ c),
        if y = z then (N : ℂ) else 0 := by
      refine sum_congr rfl fun z hz => ?_
      rw [← interval_character_orthogonality b N hN y z hy (mem_filter.mp hz).1]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      ring
    _ = _ := by
      have hmem : y ∈ (Ioc b (b+(N : ℤ))).filter (fun z => z ≤ c) ↔ y ≤ c := by
        simp [hy]
      simp_rw [eq_comm (a := y)]
      simp only [Finset.sum_ite_eq', hmem]

/-- Completing the variable upper endpoint of each row costs at most a logarithmic factor.
The estimate applies to arbitrary kernels with separate bounded weights on rectangles. -/
theorem cutoff_rectangle_bound {ι : Type*} (s : Finset ι) (b : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (cap : ι → ℤ) (u : ι → ℂ) (v : ℤ → ℂ) (F : ι → ℤ → ℂ) (A B C : ℝ)
    (hu : ∀ x ∈ s, ‖u x‖ ≤ A) (hv : ∀ y ∈ Ioc b (b+(N : ℤ)), ‖v y‖ ≤ B)
    (hC : 0 ≤ C)
    (hrect : ∀ (ρ : ℝ), 0 ≤ ρ → ∀ (u' : ι → ℂ) (v' : ℤ → ℂ),
      (∀ x ∈ s, ‖u' x‖ ≤ ρ*A) → (∀ y ∈ Ioc b (b+(N : ℤ)), ‖v' y‖ ≤ B) →
        ‖∑ x ∈ s, u' x * ∑ y ∈ Ioc b (b+(N : ℤ)), v' y * F x y‖ ≤ ρ*C) :
    ‖∑ x ∈ s, u x * ∑ y ∈ (Ioc b (b+(N : ℤ))).filter (fun y => y ≤ cap x),
      v y * F x y‖ ≤ 9*(2*Real.log (2*(N : ℝ))+1)*C := by
  classical
  let t := Ioc b (b+(N : ℤ))
  let g (j : ℕ) (y : ℤ) := e (((j : ℝ)/(N : ℝ))*(y : ℝ))
  let h (j : ℕ) (x : ι) : ℂ := ∑ z ∈ t.filter (fun z => z ≤ cap x), e (-(j : ℝ)/(N : ℝ)*(z : ℝ))
  let L (j : ℕ) := linearExpBound (N : ℝ) ((j : ℝ)/(N : ℝ))
  let S : ℂ := ∑ x ∈ s, u x * ∑ y ∈ t.filter (fun y => y ≤ cap x), v y * F x y
  let R (j : ℕ) : ℂ := ∑ x ∈ s, h j x * u x * ∑ y ∈ t, g j y * v y * F x y
  have hR : (N : ℂ)*S = ∑ j ∈ Icc 1 N, R j := by
    simp only [R, S, mul_sum, sum_filter]
    rw [sum_comm (s := Icc 1 N) (t := s)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := Icc 1 N) (t := t)]
    refine sum_congr rfl fun y hy => ?_
    have hterm : (∑ j ∈ Icc 1 N, h j x * u x * (g j y * v y * F x y)) =
        (u x * (v y * F x y)) * ∑ j ∈ Icc 1 N, g j y * h j x := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [hterm]
    simp only [g, h, t, interval_character_cutoff b (cap x) N hN y hy]
    split_ifs <;> ring
  have hL (j : ℕ) (x : ι) : ‖h j x‖ ≤ L j := by
    have hfilter : t.filter (fun z => z ≤ cap x) = Ioc b (min (b+(N : ℤ)) (cap x)) := by
      ext z
      simp only [t, mem_filter, mem_Ioc, le_min_iff]
      tauto
    simp only [h, hfilter, neg_div]
    by_cases hc : b ≤ min (b+(N : ℤ)) (cap x)
    · dsimp only [L]
      rw [← linearExpBound_neg]
      exact norm_sum_Ioc_int_e_le_linearExpBound _ hc (by omega)
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hc), sum_empty, norm_zero]
      exact linearExpBound_nonneg (Nat.cast_nonneg N) _
  have hRbound (j : ℕ) : ‖R j‖ ≤ L j*C := by
    have hj0 : 0 ≤ L j := linearExpBound_nonneg (Nat.cast_nonneg N) _
    apply hrect (L j) hj0 (fun x => h j x * u x) (fun y => g j y * v y)
    · intro x hx
      rw [norm_mul]
      exact mul_le_mul (hL j x) (hu x hx) (norm_nonneg _) hj0
    · intro y hy
      simpa only [g, norm_mul, norm_e, one_mul] using hv y hy
  have hLS : (∑ j ∈ Icc 1 N, L j) ≤ 9*((N : ℝ)+(N : ℝ))*Real.log (2*(N : ℝ)) + 9*(N : ℝ) := by
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hp := AnalyticNumberTheory.ExponentialSums.sum_Icc_linearExpBound_le
      (α := 1/(N : ℝ)) (a := (1 : ℤ)) hN (by simp) (by simp) N (Nat.cast_nonneg N)
    simp only [one_div, inv_mul_eq_div] at hp
    calc
      _ ≤ 9*(((N : ℝ)+(N : ℝ))*Real.log (2*(N : ℝ)) + (N : ℝ)) := by
        simpa only [L, mul_div_cancel_right₀ _ hN0] using hp
      _ = _ := by ring
  have hNS : (N : ℝ)*‖S‖ ≤ (∑ j ∈ Icc 1 N, L j)*C := by
    have hp := norm_sum_le (Icc 1 N) R
    rw [← hR, norm_mul, Complex.norm_natCast] at hp
    exact hp.trans ((sum_le_sum fun j _ => hRbound j).trans_eq (sum_mul _ _ _).symm)
  have hN' : (0 : ℝ) < (N : ℝ) := by positivity
  change ‖S‖ ≤ _
  apply (mul_le_mul_iff_right₀ hN').mp
  exact hNS.trans ((mul_le_mul_of_nonneg_right hLS hC).trans_eq (by ring))

private theorem normalize_box_bound (M N Q D L : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hQ : 0 < Q) (hD : 1 ≤ D) (hL : 0 ≤ L) :
    let T := M*N
    let X := 108*M^2*N^3
    let E := 50000000*D^5*(1+L)*(1/M+1/N+1/Q+Q/T^3)
    54*M^2*N^3 + 54*M^3*N^2 + 576*D^5*((X+Q)*L + X*M/Q) ≤ T^3*(E/729) := by
  intro T X E
  let J : ℝ := 1/M+1/N+1/Q+Q/T^3
  have hJ : 0 ≤ J := by dsimp only [J, T]; positivity
  have hD0 : 0 ≤ D := by linarith
  have hD5 : 1 ≤ D^5 := one_le_pow₀ hD
  have hdiag : 54/M+54/N ≤ 54*J := by
    simp only [J, div_eq_mul_inv, one_mul]
    linarith [inv_nonneg.mpr hQ.le, show 0 ≤ Q*(T^3)⁻¹ by positivity]
  have hoff : (108/M+Q/T^3)*L+108/Q ≤ 108*(1+L)*J := by
    have hx : 108/M+Q/T^3 ≤ 108*J := by
      simp only [J, div_eq_mul_inv, one_mul]
      linarith [inv_nonneg.mpr hN.le, inv_nonneg.mpr hQ.le,
        show 0 ≤ Q*(T^3)⁻¹ by positivity]
    have hy : 108/Q ≤ 108*J := by
      simp only [J, div_eq_mul_inv, one_mul]
      linarith [inv_nonneg.mpr hM.le, inv_nonneg.mpr hN.le,
        show 0 ≤ Q*(T^3)⁻¹ by positivity]
    have hprod := mul_le_mul_of_nonneg_right hx hL
    linarith
  have hscale : 1 ≤ D^5*(1+L) := by
    simpa only [one_mul] using mul_le_mul hD5 (show 1 ≤ 1+L by linarith) zero_le_one (by positivity)
  have hdivided : 54/M+54/N + 576*D^5*((108/M+Q/T^3)*L+108/Q) ≤ E/729 := by
    have hdiag' : 54/M+54/N ≤ 54*(D^5*(1+L))*J := by
      refine hdiag.trans (mul_le_mul_of_nonneg_right ?_ hJ)
      linarith
    have hoff' := mul_le_mul_of_nonneg_left hoff (show 0 ≤ 576*D^5 by positivity)
    have hjProd : 0 ≤ D^5*(1+L)*J := by positivity
    change _ ≤ (50000000*D^5*(1+L)*J)/729
    linarith only [hdiag', hoff', hjProd]
  calc
    _ = T^3*(54/M+54/N + 576*D^5*((108/M+Q/T^3)*L+108/Q)) := by
      dsimp only [X, T]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdivided (by positivity)

/-- Cubic bilinear estimate on dyadic intervals with variable row cutoffs. -/
theorem cubic_typeII_dyadic_box (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ)/q| ≤ 1/(q : ℝ)^2)
    (cap : ℤ → ℤ) (u v : ℤ → ℂ) (A B D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 1 ≤ D)
    (hu : ∀ x ∈ Ioc (M : ℤ) ((M : ℤ)+M), ‖u x‖ ≤ A)
    (hv : ∀ y ∈ Ioc (N : ℤ) ((N : ℤ)+N), ‖v y‖ ≤ B)
    (hdiv : ∀ r ∈ Icc 1 (108*M^2*N^3), (r.divisors.card : ℝ) ≤ D) :
    let E := 50000000*D^5*(1+Real.log (2*(q : ℝ))) *
      (1/(M : ℝ) + 1/(N : ℝ) + 1/(q : ℝ) + (q : ℝ)/((M : ℝ)*(N : ℝ))^3)
    ‖∑ x ∈ Ioc (M : ℤ) ((M : ℤ)+M), u x *
        ∑ y ∈ (Ioc (N : ℤ) ((N : ℤ)+N)).filter (fun y => y ≤ cap x),
          v y * e (α*(x : ℝ)^3*(y : ℝ)^3)‖ ≤
      9*(2*Real.log (2*(N : ℝ))+1)*(A*B*(M : ℝ)*(N : ℝ)*E^((1 : ℝ)/16)) := by
  intro E
  have hMR : (0 : ℝ) < M := by positivity
  have hNR : (0 : ℝ) < N := by positivity
  have hqR : (0 : ℝ) < q := by positivity
  have hlog : 0 ≤ Real.log (2*(q : ℝ)) := by
    apply Real.log_nonneg
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hD0 : 0 ≤ D := by linarith
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  refine cutoff_rectangle_bound (Ioc (M : ℤ) ((M : ℤ)+M)) (N : ℤ) N hN cap u v
    (fun x y => e (α*(x : ℝ)^3*(y : ℝ)^3)) A B _ hu hv (by positivity) ?_
  intro ρ hρ u' v' hu' hv'
  have hg := cubic_typeII_rectangle M N N M hM hN le_rfl α a q hq hcop happrox
    u' v' (ρ*A) B D hB hD0 hu' hv' (by
      simpa only [show 18*M*N*M*N*(2*N+4*N) = 108*M^2*N^3 by ring] using hdiv)
  let X : ℝ := 108 * (M : ℝ)^2 * (N : ℝ)^3
  let T : ℝ := (M : ℝ)*(N : ℝ)
  have hEq : ((18*M*N*M*N*(2*N+4*N) : ℕ) : ℝ) = X := by push_cast; dsimp only [X]; ring
  dsimp only at hg
  rw [hEq] at hg
  have hnorm := normalize_box_bound (M : ℝ) (N : ℝ) (q : ℝ) D (Real.log (2*(q : ℝ)))
    hMR hNR hqR hD hlog
  have ht := hg.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  let K : ℝ := (ρ*A)*B*(M : ℝ)*(N : ℝ)
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  have hEpow : (E^((1 : ℝ)/16))^(16 : ℕ) = E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE0]
    rw [show (1 : ℝ)/16*(16 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hpow : 729*T^13*(ρ*A)^16*B^16*(T^3*(E/729)) =
      (K*E^((1 : ℝ)/16))^16 := by
    simp only [mul_pow, hEpow]
    dsimp only [K, T]
    ring
  change _ ≤ 729*T^13*(ρ*A)^16*B^16*(T^3*(E/729)) at ht
  rw [hpow] at ht
  have hroot := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤ K*E^((1 : ℝ)/16))
    (by decide : (16 : ℕ) ≠ 0)).mp ht
  convert hroot using 1
  dsimp only [K]
  ring

private theorem inverse_le_rpow_neg {P s z C : ℝ} (hP : 0 < P) (hz : 0 < z)
    (h : P^s ≤ C*z) : 1/z ≤ C*P^(-s) := by
  rw [Real.rpow_neg hP.le, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hz (Real.rpow_pos_of_pos hP _)).mpr
  rwa [one_mul]

private theorem reciprocal_bracket_le {P κ M N q : ℝ} (hP : 1 ≤ P) (hκ : 0 < κ)
    (hM : 0 < M) (hN : 0 < N) (hq : 0 < q)
    (hMs : P^κ ≤ 4*M) (hNs : P^κ ≤ 4*N)
    (hqs : P^(8*κ) ≤ 2*q) (hqB : q ≤ 2*P^(3-8*κ))
    (hMN : P^(1-κ) ≤ M*N) :
    1/M+1/N+1/q+q/(M*N)^3 ≤ 12*P^(-κ) := by
  have hP0 : 0 < P := by positivity
  have hMi := inverse_le_rpow_neg hP0 hM hMs
  have hNi := inverse_le_rpow_neg hP0 hN hNs
  have hqi : 1/q ≤ 2*P^(-κ) := by
    refine (inverse_le_rpow_neg hP0 hq hqs).trans ?_
    gcongr
    linarith
  have hratio : q/(M*N)^3 ≤ 2*P^(-κ) := by
    have hpows : P^((1-κ)*3) ≤ (M*N)^3 := by
      rw [Real.rpow_mul hP0.le, ← show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hP0.le _) hMN 3
    have hden : 0 < P^((1-κ)*3) := Real.rpow_pos_of_pos hP0 _
    calc
      _ ≤ (2*P^(3-8*κ))/P^((1-κ)*3) := div_le_div₀ (by positivity) hqB hden hpows
      _ = 2*P^(-5*κ) := by
        rw [mul_div_assoc, ← Real.rpow_sub hP0]
        congr 2
        ring
      _ ≤ _ := by gcongr; linarith
  linarith only [hMi, hNi, hqi, hratio]

/-- Logarithms and divisor counts up to a fixed cubic scale can share a small power envelope. -/
theorem logarithm_divisor_growth {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : ℝ, 1 ≤ P →
      (∀ x : ℝ, 1 ≤ x → x ≤ 108*P^3 → 1+Real.log x ≤ C*P^σ) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 108*P^3 → (n.divisors.card : ℝ) ≤ C*P^σ) := by
  let τ : ℝ := σ/3
  have hτ : 0 < τ := by positivity
  obtain ⟨C, hC, hdiv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hτ
  let B : ℝ := max (1+108^τ/τ) (C*108^τ)
  have hB : 1 ≤ B := by
    refine le_trans ?_ (le_max_left _ _)
    have hp : 0 ≤ (108 : ℝ)^τ/τ := by positivity
    linarith
  refine ⟨B, hB, fun P hP => ?_⟩
  have hP0 : 0 < P := by positivity
  have hPσ : 1 ≤ P^σ := Real.one_le_rpow hP hσ.le
  have hbound (x : ℝ) (hxl : 0 ≤ x) (hxr : x ≤ 108*P^3) : x^τ ≤ 108^τ*P^σ := by
    refine (Real.rpow_le_rpow hxl hxr hτ.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast P 3, ← Real.rpow_mul hP0.le]
    congr 2
    dsimp only [τ]
    ring
  constructor
  · intro x hxl hxr
    have hx0 : 0 < x := by positivity
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 τ)
    rw [Real.log_rpow hx0] at hlog
    have hlog' : Real.log x ≤ x^τ/τ := (le_div_iff₀ hτ).mpr (by linarith)
    calc
      1+Real.log x ≤ 1+(108^τ*P^σ)/τ := by
        gcongr
        exact hlog'.trans (div_le_div_of_nonneg_right (hbound x hx0.le hxr) hτ.le)
      _ ≤ (1+108^τ/τ)*P^σ := by
        rw [add_mul, one_mul, div_mul_eq_mul_div]
        gcongr
      _ ≤ B*P^σ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro n hn hnr
    exact (hdiv n hn).trans (by
      calc
        C*(n : ℝ)^τ ≤ C*(108^τ*P^σ) :=
          mul_le_mul_of_nonneg_left (hbound n (Nat.cast_nonneg n) hnr) hC.le
        _ = (C*108^τ)*P^σ := by ring
        _ ≤ B*P^σ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem norm_cutoff_le_card (M N : ℕ) (cap : ℤ → ℤ) (u v : ℤ → ℂ) (A : ℝ)
    (hA : 0 ≤ A) (α : ℝ)
    (hu : ∀ x ∈ Ioc (M : ℤ) ((M : ℤ)+M), ‖u x‖ ≤ A)
    (hv : ∀ y ∈ Ioc (N : ℤ) ((N : ℤ)+N), ‖v y‖ ≤ A) :
    ‖∑ x ∈ Ioc (M : ℤ) ((M : ℤ)+M), u x *
      ∑ y ∈ (Ioc (N : ℤ) ((N : ℤ)+N)).filter (fun y => y ≤ cap x),
        v y * e (α*(x : ℝ)^3*(y : ℝ)^3)‖ ≤ A^2*(M : ℝ)*(N : ℝ) := by
  let s := Ioc (M : ℤ) ((M : ℤ)+M)
  let t := Ioc (N : ℤ) ((N : ℤ)+N)
  let G (x y : ℤ) := v y * e (α*(x : ℝ)^3*(y : ℝ)^3)
  have hrow (x : ℤ) : ‖∑ y ∈ t.filter (fun y => y ≤ cap x), G x y‖ ≤ (N : ℝ)*A := by
    calc
      _ ≤ ∑ y ∈ t.filter (fun y => y ≤ cap x), ‖G x y‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ t, ‖G x y‖ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ _y ∈ t, A := sum_le_sum fun y hy => by
        simpa only [G, norm_mul, norm_e, mul_one] using hv y hy
      _ = _ := by rw [sum_const, nsmul_eq_mul, Ioc_width_card]
  calc
    _ ≤ ∑ x ∈ s, ‖u x * ∑ y ∈ t.filter (fun y => y ≤ cap x), G x y‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s, A*((N : ℝ)*A) := sum_le_sum fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hu x hx) (hrow x) (norm_nonneg _) hA
    _ = _ := by rw [sum_const, nsmul_eq_mul, Ioc_width_card]; ring

private theorem rpow_pow_nat (P s : ℝ) (hP : 0 ≤ P) (n : ℕ) :
    (P^s)^n = P^((n : ℝ)*s) := by
  calc
    _ = (P^s)^((n : ℝ)) := (Real.rpow_natCast _ _).symm
    _ = _ := by rw [← Real.rpow_mul hP, mul_comm s]

/-- Uniform power saving on every active dyadic box. Small product scales use only the
cardinality bound. Large product scales use the normalized rational-denominator estimate. -/
theorem cubic_typeII_box_power (P κ : ℝ) (hP : 1 ≤ P) (hκ : 0 < κ)
    (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : (M : ℝ)*(N : ℝ) ≤ P)
    (hMs : P^κ ≤ 4*(M : ℝ)) (hNs : P^κ ≤ 4*(N : ℝ))
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α-(a : ℝ)/q| ≤ 1/(q : ℝ)^2)
    (hqs : P^(8*κ) ≤ 2*(q : ℝ)) (hqB : (q : ℝ) ≤ 2*P^(3-8*κ))
    (cap : ℤ → ℤ) (u v : ℤ → ℂ) (B : ℝ) (hB : 1 ≤ B)
    (hu : ∀ x ∈ Ioc (M : ℤ) ((M : ℤ)+M), ‖u x‖ ≤ B*P^(κ/512))
    (hv : ∀ y ∈ Ioc (N : ℤ) ((N : ℤ)+N), ‖v y‖ ≤ B*P^(κ/512))
    (hlq : 1+Real.log (2*(q : ℝ)) ≤ B*P^(κ/512))
    (hln : 1+Real.log (2*(N : ℝ)) ≤ B*P^(κ/512))
    (hdiv : ∀ r ∈ Icc 1 (108*M^2*N^3), (r.divisors.card : ℝ) ≤ B*P^(κ/512)) :
    ‖∑ x ∈ Ioc (M : ℤ) ((M : ℤ)+M), u x *
        ∑ y ∈ (Ioc (N : ℤ) ((N : ℤ)+N)).filter (fun y => y ≤ cap x),
          v y * e (α*(x : ℝ)^3*(y : ℝ)^3)‖ ≤
      (27*B^3*(600000000*B^6)^((1 : ℝ)/16))*P^(1-κ/64) := by
  let σ := κ/512
  let A := B*P^σ
  let T := (M : ℝ)*(N : ℝ)
  let C : ℝ := 600000000*B^6
  let C' := C^((1 : ℝ)/16)
  have hP0 : 0 < P := by positivity
  have hA : 1 ≤ A := by
    simpa using mul_le_mul hB (Real.one_le_rpow hP (show 0 ≤ σ by positivity)) zero_le_one (by positivity)
  have hA0 : 0 ≤ A := by linarith
  have hC0 : 0 ≤ C := by positivity
  have hC' : 1 ≤ C' := by
    apply Real.one_le_rpow _ (by norm_num)
    have hB6 : 1 ≤ B^6 := one_le_pow₀ hB
    dsimp only [C]
    linarith
  change _ ≤ (27*B^3*C')*P^(1-κ/64)
  by_cases hsize : P^(1-κ) ≤ T
  · let J := 1/(M : ℝ) + 1/(N : ℝ) + 1/(q : ℝ) + (q : ℝ)/T^3
    let E := 50000000*A^5*(1+Real.log (2*(q : ℝ)))*J
    have hJ0 : 0 ≤ J := by dsimp only [J, T]; positivity
    have hJ := reciprocal_bracket_le hP hκ (by positivity : 0 < (M : ℝ))
      (by positivity : 0 < (N : ℝ)) (by positivity : 0 < (q : ℝ)) hMs hNs hqs hqB hsize
    have hE0 : 0 ≤ E := by
      dsimp only [E]
      have hl : 0 ≤ Real.log (2*(q : ℝ)) := by
        apply Real.log_nonneg
        have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      positivity
    have hE : E ≤ C*P^(-κ/2) := by
      calc
        E ≤ 50000000*A^5*A*(12*P^(-κ)) := by
          dsimp only [E]
          gcongr
        _ = C*P^(6*σ-κ) := by
          dsimp only [A, C]
          have hp : (P^σ)^6 = P^(6*σ) := by exact_mod_cast rpow_pow_nat P σ hP0.le 6
          rw [show 50000000*(B*P^σ)^5*(B*P^σ)*(12*P^(-κ)) =
            600000000*B^6*((P^σ)^6*P^(-κ)) by ring, hp, ← Real.rpow_add hP0, sub_eq_add_neg]
        _ ≤ _ := by gcongr; dsimp only [σ]; linarith
    have hE' : E^((1 : ℝ)/16) ≤ C'*P^(-κ/32) := by
      refine (Real.rpow_le_rpow hE0 hE (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hP0.le]
      congr 2
      ring
    have hlog : 9*(2*Real.log (2*(N : ℝ))+1) ≤ 27*A := by linarith
    have hbox := cubic_typeII_dyadic_box M N hM hN α a q hq hcop happrox cap u v
      A A A hA0 hA0 hA hu hv hdiv
    change _ ≤ 9*(2*Real.log (2*(N : ℝ))+1)*(A*A*(M : ℝ)*(N : ℝ)*E^((1 : ℝ)/16)) at hbox
    refine hbox.trans ?_
    calc
      _ ≤ 27*A*(A*A*(M : ℝ)*(N : ℝ)*(C'*P^(-κ/32))) := by gcongr
      _ = 27*B^3*C'*(T*(P^σ)^3*P^(-κ/32)) := by dsimp only [A, T]; ring
      _ ≤ 27*B^3*C'*(P*(P^σ)^3*P^(-κ/32)) := by gcongr
      _ = 27*B^3*C'*P^(1+3*σ-κ/32) := by
        congr 1
        calc
          _ = P^((1 : ℝ)) * P^((3 : ℝ)*σ) * P^(-κ/32) := by
            rw [Real.rpow_one]
            rw [show (P^σ)^3 = P^(3*σ) by exact_mod_cast rpow_pow_nat P σ hP0.le 3]
          _ = _ := by rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP ?_) (by positivity)
        dsimp only [σ]
        linarith
  · refine (norm_cutoff_le_card M N cap u v A hA0 α hu hv).trans ?_
    calc
      _ = B^2*(T*(P^σ)^2) := by dsimp only [A, T]; ring
      _ ≤ B^2*(P^(1-κ)*(P^σ)^2) := by gcongr; exact le_of_not_ge hsize
      _ = B^2*P^(1-κ+2*σ) := by
        rw [show (P^σ)^2 = P^(2*σ) by exact_mod_cast rpow_pow_nat P σ hP0.le 2,
          ← Real.rpow_add hP0]
      _ ≤ _ := by
        have hcoef : B^2 ≤ 27*B^3*C' := by
          calc
            _ ≤ B^3 := pow_le_pow_right₀ hB (by decide)
            _ ≤ 27*B^3*C' := by
              have hp : (0 : ℝ) ≤ B^3 := by positivity
              exact (by linarith : B^3 ≤ 27*B^3).trans (le_mul_of_one_le_right (by positivity) hC')
        refine mul_le_mul hcoef ?_ (by positivity) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hP
        dsimp only [σ]
        linarith

def dyadicBlock (j : ℕ) : Finset ℕ :=
  Finset.Ioc (2 ^ j) (2 ^ (j + 1))

private theorem sum_dyadic_interval {R : Type*} [AddCommMonoid R] (L B P : ℕ)
    (hL : 2 ≤ L) (hB : B ≤ P) (w : ℕ → R) :
    (∑ n ∈ Icc L B, w n) =
      ∑ j ∈ range (Nat.log 2 P + 1), ∑ n ∈ dyadicBlock j,
        if L ≤ n ∧ n ≤ B then w n else 0 := by
  classical
  let S : ℕ → Finset ℕ := fun j => (dyadicBlock j).filter (fun n => L ≤ n ∧ n ≤ B)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 P + 1)) : Set ℕ) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro n hni hnj
    obtain ⟨hi1, hi2⟩ := mem_Ioc.mp (mem_filter.mp hni).1
    obtain ⟨hj1, hj2⟩ := mem_Ioc.mp (mem_filter.mp hnj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      exact (not_lt_of_ge (hi2.trans hp)) hj1
    · have hp : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      exact (not_lt_of_ge (hj2.trans hp)) hi1
  have hU : (range (Nat.log 2 P + 1)).biUnion S = Icc L B := by
    ext n
    simp only [mem_biUnion, mem_range, mem_Icc, S, mem_filter, dyadicBlock, mem_Ioc]
    constructor
    · rintro ⟨j, hj, hblock, hcond⟩
      exact hcond
    · rintro ⟨hnL, hnB⟩
      have hn : n - 1 ≠ 0 := by omega
      have hp : n - 1 ≤ P := by omega
      have hbottom := Nat.pow_log_le_self 2 hn
      have htop := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1)
      exact ⟨Nat.log 2 (n - 1), Nat.lt_succ_of_le (Nat.log_mono_right hp),
        ⟨by omega, by omega⟩, hnL, hnB⟩
  rw [← hU, Finset.sum_biUnion hdisj]
  simp only [S, Finset.sum_filter]

theorem sum_dyadic_hyperbola {R : Type*} [AddCommMonoid R] (P U V : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (w : ℕ → ℕ → R) :
    (∑ m ∈ Icc (V + 1) (P / U), ∑ n ∈ Icc (U + 1) (P / m), w m n) =
      ∑ i ∈ range (Nat.log 2 P + 1), ∑ j ∈ range (Nat.log 2 P + 1),
        ∑ m ∈ dyadicBlock i, ∑ n ∈ dyadicBlock j,
          if (V + 1 ≤ m ∧ m ≤ P / U) ∧ (U + 1 ≤ n ∧ n ≤ P / m) then w m n else 0 := by
  classical
  let J := range (Nat.log 2 P + 1)
  have hinner (m : ℕ) :
      (∑ n ∈ Icc (U + 1) (P / m), w m n) =
        ∑ j ∈ J, ∑ n ∈ dyadicBlock j,
          if U + 1 ≤ n ∧ n ≤ P / m then w m n else 0 :=
    sum_dyadic_interval (U + 1) (P / m) P (by omega) (Nat.div_le_self P m) (w m)
  have hcut (m : ℕ) :
      (if V + 1 ≤ m ∧ m ≤ P / U then (∑ n ∈ Icc (U + 1) (P / m), w m n) else 0) =
        ∑ j ∈ J, ∑ n ∈ dyadicBlock j,
          if (V + 1 ≤ m ∧ m ≤ P / U) ∧ (U + 1 ≤ n ∧ n ≤ P / m) then w m n else 0 := by
    rw [hinner]
    by_cases hm : V + 1 ≤ m ∧ m ≤ P / U
    · simp only [hm, true_and, ite_true]
    · simp only [hm, false_and, ite_false, Finset.sum_const_zero]
  rw [sum_dyadic_interval (V + 1) (P / U) P (by omega) (Nat.div_le_self P U)]
  simp only [hcut]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

theorem dyadic_hyperbola_active_sizes {P U V i j m n : ℕ}
    (hm : m ∈ dyadicBlock i) (hn : n ∈ dyadicBlock j)
    (hV : V + 1 ≤ m) (hU : U + 1 ≤ n) (hcut : n ≤ P / m) :
    V < 2 * 2 ^ i ∧ U < 2 * 2 ^ j ∧ 2 ^ i * 2 ^ j ≤ P := by
  obtain ⟨hm₁, hm₂⟩ := mem_Ioc.mp hm
  obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt hm₁
  have hmn : m * n ≤ P := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hm0).mp hcut
  rw [pow_succ, mul_comm] at hm₂ hn₂
  exact ⟨by omega, by omega, (Nat.mul_le_mul hm₁.le hn₁.le).trans hmn⟩

private def natToInt : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

private lemma map_dyadicBlock (i : ℕ) :
    (dyadicBlock i).map natToInt =
      Finset.Ioc ((2 ^ i : ℕ) : ℤ) (((2 ^ i : ℕ) : ℤ) + ((2 ^ i : ℕ) : ℤ)) := by
  ext x
  simp only [dyadicBlock, Finset.mem_map, Finset.mem_Ioc, pow_succ, Nat.mul_two]
  constructor
  · rintro ⟨m, ⟨hm₁, hm₂⟩, hmx⟩
    change (m : ℤ) = x at hmx
    subst x
    exact ⟨by exact_mod_cast hm₁, by exact_mod_cast hm₂⟩
  · rintro ⟨hx₁, hx₂⟩
    have hx₀ : 0 ≤ x := (by positivity : (0 : ℤ) ≤ ((2 ^ i : ℕ) : ℤ)).trans hx₁.le
    have hx₁' : ((2 ^ i : ℕ) : ℤ) < (x.toNat : ℤ) := by
      simpa only [Int.toNat_of_nonneg hx₀] using hx₁
    have hx₂' : (x.toNat : ℤ) ≤ ((2 ^ i : ℕ) : ℤ) + ((2 ^ i : ℕ) : ℤ) := by
      simpa only [Int.toNat_of_nonneg hx₀] using hx₂
    exact ⟨x.toNat, ⟨by exact_mod_cast hx₁', by exact_mod_cast hx₂'⟩,
      Int.toNat_of_nonneg hx₀⟩

private lemma hyperbola_conditions {P U V m n : ℕ} (hU : 1 ≤ U) :
    ((V + 1 ≤ m ∧ m ≤ P / U) ∧ (U + 1 ≤ n ∧ n ≤ P / m)) ↔
      V < m ∧ U < n ∧ n ≤ P / m := by
  constructor
  · rintro ⟨⟨hm, _⟩, hn, hcap⟩
    exact ⟨hm, hn, hcap⟩
  · rintro ⟨hm, hn, hcap⟩
    have hm0 : 0 < m := (Nat.zero_le _).trans_lt hm
    have hmn := (Nat.le_div_iff_mul_le hm0).mp hcap
    have hmu : m * U ≤ P := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right m hn.le).trans hmn
    exact ⟨⟨hm, (Nat.le_div_iff_mul_le hU).mpr hmu⟩, hn, hcap⟩

theorem sum_dyadic_hyperbola_box (i j P U V : ℕ) (hU : 1 ≤ U)
    (a b : ℕ → ℂ) (K : ℤ → ℤ → ℂ) :
    (∑ m ∈ dyadicBlock i, ∑ n ∈ dyadicBlock j,
      if (V + 1 ≤ m ∧ m ≤ P / U) ∧ (U + 1 ≤ n ∧ n ≤ P / m) then
        a m * b n * K (m : ℤ) (n : ℤ) else 0) =
      ∑ x ∈ Finset.Ioc ((2 ^ i : ℕ) : ℤ) (((2 ^ i : ℕ) : ℤ) + ((2 ^ i : ℕ) : ℤ)),
        (if V < x.toNat then a x.toNat else 0) *
          ∑ y ∈ (Finset.Ioc ((2 ^ j : ℕ) : ℤ)
              (((2 ^ j : ℕ) : ℤ) + ((2 ^ j : ℕ) : ℤ))).filter
              (fun y => y ≤ Int.ofNat (P / x.toNat)),
            (if U < y.toNat then b y.toNat else 0) * K x y := by
  rw [← map_dyadicBlock i, Finset.sum_map]
  simp_rw [← map_dyadicBlock j, Finset.sum_filter, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  change (if (V + 1 ≤ m ∧ m ≤ P / U) ∧ (U + 1 ≤ n ∧ n ≤ P / m) then
    a m * b n * K (m : ℤ) (n : ℤ) else 0) =
    (if V < m then a m else 0) *
      (if (n : ℤ) ≤ Int.ofNat (P / m) then
        (if U < n then b n else 0) * K (m : ℤ) (n : ℤ) else 0)
  have hcast : ((n : ℤ) ≤ Int.ofNat (P / m)) ↔ n ≤ P / m := Int.ofNat_le
  simp only [hcast, hyperbola_conditions hU]
  by_cases hm : V < m <;> by_cases hn : U < n <;> by_cases hcap : n ≤ P / m <;>
    simp [hm, hn, hcap, mul_assoc]

private theorem log_two_scale_bound (P : ℕ) (hP : 1 ≤ P) :
    ((Nat.log 2 P : ℕ) : ℝ) + 1 ≤ (1+(Real.log 2)⁻¹)*(1+Real.log (P : ℝ)) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp := Nat.pow_log_le_self 2 (by omega : P ≠ 0)
  have hp' : (2 : ℝ)^(Nat.log 2 P) ≤ (P : ℝ) := by exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity) hp'
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((Nat.log 2 P : ℕ) : ℝ) ≤ Real.log (P : ℝ)/(Real.log 2) :=
    (le_div_iff₀ hlog2).mpr hlog
  have hp0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP'
  calc
    _ ≤ Real.log (P : ℝ)/(Real.log 2)+1 := by gcongr
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith only [hp0, inv_pos.mpr hlog2]

private theorem norm_window_weight_growth {M P : ℕ} {B σ : ℝ}
    (hMP : (M : ℝ) ≤ P) (hPbound : (2 : ℝ)*P ≤ 108*(P : ℝ)^3)
    (hnonneg : 0 ≤ B*(P : ℝ)^σ) (V : ℕ) (u : ℕ → ℂ)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 108*(P : ℝ)^3 → ‖u n‖ ≤ B*(P : ℝ)^σ) :
    ∀ w ∈ Ioc (M : ℤ) ((M : ℤ)+M), ‖if V < w.toNat then u w.toNat else 0‖ ≤ B*(P : ℝ)^σ := by
  intro w hw
  split_ifs with h
  · refine hgrowth _ (by omega) ?_
    have hw0 : 0 ≤ w := (by positivity : (0 : ℤ) ≤ (M : ℤ)).trans (mem_Ioc.mp hw).1.le
    have hw' : (w.toNat : ℝ) ≤ 2*(M : ℝ) := by
      have h := (mem_Ioc.mp hw).2
      rw [← Int.toNat_of_nonneg hw0] at h
      exact_mod_cast (show (w.toNat : ℤ) ≤ 2*(M : ℤ) by omega)
    linarith
  · simpa using hnonneg

private theorem dyadic_index_divisor_cap (P M N : ℕ) (hMN : (M : ℝ)*(N : ℝ) ≤ P)
    (hNP : (N : ℝ) ≤ P) {r : ℕ} (hr : r ≤ 108*M^2*N^3) :
    (r : ℝ) ≤ 108*(P : ℝ)^3 := by
  have hh : (r : ℝ) ≤ 108*(M : ℝ)^2*(N : ℝ)^3 := by exact_mod_cast hr
  refine hh.trans ?_
  rw [show 108*(M : ℝ)^2*(N : ℝ)^3 = 108*((M : ℝ)*(N : ℝ))^2*(N : ℝ) by ring]
  rw [show (108 : ℝ)*(P : ℝ)^3 = 108*(P : ℝ)^2*(P : ℝ) by ring]
  gcongr

private theorem q_log_cap {P κ q : ℝ} (hP : 1 ≤ P) (hκ : 0 < κ)
    (hqmax : q ≤ 2*P^(3-8*κ)) : 2*q ≤ 108*P^3 := by
  have hpower : P^(3-8*κ) ≤ P^3 := by
    rw [← Real.rpow_natCast P 3]
    apply Real.rpow_le_rpow_of_exponent_le hP
    push_cast
    linarith
  nlinarith only [hqmax, hpower, show 0 ≤ P^3 by positivity]

private theorem two_log_cap {P : ℝ} (hP : 1 ≤ P) : 2*P ≤ 108*P^3 := by
  nlinarith [show P ≤ P^3 by exact le_self_pow₀ hP (by norm_num)]

private theorem typeII_hyperbola_box_bound (P U V i j : ℕ) (hP : 2 ≤ P) (hU : 1 ≤ U)
    (κ : ℝ) (hκ : 0 < κ) (hUP : (P : ℝ)^κ ≤ 2*(U : ℝ)) (hVP : (P : ℝ)^κ ≤ 2*(V : ℝ))
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happ : |α-(a : ℝ)/q| ≤ 1/(q : ℝ)^2)
    (hqmin : (P : ℝ)^(8*κ) ≤ 2*(q : ℝ)) (hqmax : (q : ℝ) ≤ 2*(P : ℝ)^(3-8*κ))
    (B : ℝ) (hB : 1 ≤ B)
    (hlog : ∀ x : ℝ, 1 ≤ x → x ≤ 108*(P : ℝ)^3 → 1+Real.log x ≤ B*(P : ℝ)^(κ/512))
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 108*(P : ℝ)^3 → (n.divisors.card : ℝ) ≤ B*(P : ℝ)^(κ/512))
    (u v : ℕ → ℂ) (hu : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ (n.divisors.card : ℝ))
    (hv : ∀ n : ℕ, 1 ≤ n → ‖v n‖ ≤ Real.log (n : ℝ)) :
    ‖∑ x ∈ dyadicBlock i, ∑ y ∈ dyadicBlock j,
      if (V+1≤x ∧ x≤P/U) ∧ (U+1≤y ∧ y≤P/x) then u x * v y * e (α*(x : ℝ)^3*(y : ℝ)^3) else 0‖ ≤
      (27*B^3*(600000000*B^6)^((1 : ℝ)/16))*(P : ℝ)^(1-κ/64) := by
  let p (x y : ℕ) : Prop := (V+1≤x ∧ x≤P/U) ∧ (U+1≤y ∧ y≤P/x)
  have hP₁ : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hB0 : 0 ≤ B := by linarith
  by_cases ha : ∃ x ∈ dyadicBlock i, ∃ y ∈ dyadicBlock j, p x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := ha
    obtain ⟨hV', hU', hprod⟩ := dyadic_hyperbola_active_sizes hx hy hxy.1.1 hxy.2.1 hxy.2.2
    let M : ℕ := 2^i
    let N : ℕ := 2^j
    have hM : 1 ≤ M := Nat.pos_of_ne_zero (by dsimp only [M]; exact pow_ne_zero _ (by decide))
    have hN : 1 ≤ N := Nat.pos_of_ne_zero (by dsimp only [N]; exact pow_ne_zero _ (by decide))
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hMN : (M : ℝ)*(N : ℝ) ≤ P := by exact_mod_cast hprod
    have hMP : (M : ℝ) ≤ P := (le_mul_of_one_le_right (Nat.cast_nonneg M) hN').trans hMN
    have hNP : (N : ℝ) ≤ P := (le_mul_of_one_le_left (Nat.cast_nonneg N) hM').trans hMN
    have hMs : (P : ℝ)^κ ≤ 4*(M : ℝ) := by
      have hs : (V : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast hV'.le
      linarith
    have hNs : (P : ℝ)^κ ≤ 4*(N : ℝ) := by
      have hs : (U : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hU'.le
      linarith
    have hbcap := two_log_cap hP₁
    have hcapdiv : ∀ r ∈ Icc 1 (108*M^2*N^3), (r.divisors.card : ℝ) ≤ B*(P : ℝ)^(κ/512) :=
      fun r hr => hdiv r (mem_Icc.mp hr).1 (dyadic_index_divisor_cap P M N hMN hNP (mem_Icc.mp hr).2)
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq := hlog (2*(q : ℝ)) (by linarith) (q_log_cap hP₁ hκ hqmax)
    have hlogn := hlog (2*(N : ℝ)) (by linarith) (by linarith)
    have hnormu := norm_window_weight_growth hMP hbcap (by positivity) V u
      (fun n hn hnB => (hu n hn).trans (hdiv n hn hnB))
    have hnormv := norm_window_weight_growth (B := B) (σ := κ/512) hNP hbcap (by positivity) U v
      (fun n hn hnB => (hv n hn).trans (by
        have hl := hlog n (by exact_mod_cast hn) hnB
        linarith))
    have heq := sum_dyadic_hyperbola_box i j P U V hU u v (fun x y => e (α*(x : ℝ)^3*(y : ℝ)^3))
    simp only [Int.cast_natCast] at heq
    rw [heq]
    exact cubic_typeII_box_power P κ hP₁ hκ M N hM hN hMN hMs hNs α a q hq hcop happ hqmin hqmax
      (fun w => Int.ofNat (P/w.toNat)) (fun w => if V < w.toNat then u w.toNat else 0)
      (fun w => if U < w.toNat then v w.toNat else 0) B hB hnormu hnormv hlogq hlogn hcapdiv
  · have hz : (∑ x ∈ dyadicBlock i, ∑ y ∈ dyadicBlock j,
        if p x y then u x * v y * e (α*(x : ℝ)^3*(y : ℝ)^3) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      exact ite_eq_right (fun hxy => ha ⟨x, hx, y, hy, hxy⟩)
    change ‖∑ x ∈ dyadicBlock i, ∑ y ∈ dyadicBlock j,
      if p x y then u x * v y * e (α*(x : ℝ)^3*(y : ℝ)^3) else 0‖ ≤ _
    rw [hz, norm_zero]
    positivity

set_option maxHeartbeats 1000000 in
/-- Type II power saving for the full product-truncated sum in Vaughan's decomposition. -/
theorem cubic_typeII_hyperbola_power {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P U V : ℕ), 2 ≤ P → 1 ≤ U → 1 ≤ V →
      (P : ℝ)^κ ≤ 2*(U : ℝ) → (P : ℝ)^κ ≤ 2*(V : ℝ) →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime a.natAbs q →
        |α-(a : ℝ)/q| ≤ 1/(q : ℝ)^2 →
        (P : ℝ)^(8*κ) ≤ 2*(q : ℝ) → (q : ℝ) ≤ 2*(P : ℝ)^(3-8*κ) →
        ∀ (u v : ℕ → ℂ),
          (∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ (n.divisors.card : ℝ)) →
          (∀ n : ℕ, 1 ≤ n → ‖v n‖ ≤ Real.log (n : ℝ)) →
          ‖∑ x ∈ Icc (V+1) (P/U), u x * ∑ y ∈ Icc (U+1) (P/x),
            v y * e (α*(x : ℝ)^3*(y : ℝ)^3)‖ ≤ C*(P : ℝ)^(1-κ/128) := by
  let σ := κ/512
  have hσ : 0 < σ := by positivity
  obtain ⟨B, hB, hgrowth⟩ := logarithm_divisor_growth hσ
  let C₀ : ℝ := 27*B^3*(600000000*B^6)^((1 : ℝ)/16)
  let C₁ : ℝ := (1+(Real.log 2)⁻¹)*B
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < B := by linarith
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁^2*C₀, by positivity, ?_⟩
  intro P U V hP hU hV hUP hVP α a q hq hcop happ hqmin hqmax u v hu hv
  have hP₁ : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hPR : (0 : ℝ) < P := by positivity
  obtain ⟨hlog, hdiv⟩ := hgrowth (P : ℝ) hP₁
  let J := range (Nat.log 2 P + 1)
  let p (x y : ℕ) : Prop := (V+1≤x ∧ x≤P/U) ∧ (U+1≤y ∧ y≤P/x)
  let S (i j : ℕ) : ℂ := ∑ x ∈ dyadicBlock i, ∑ y ∈ dyadicBlock j,
    if p x y then u x * v y * e (α*(x : ℝ)^3*(y : ℝ)^3) else 0
  have hS : (∑ x ∈ Icc (V+1) (P/U), u x * ∑ y ∈ Icc (U+1) (P/x),
    v y * e (α*(x : ℝ)^3*(y : ℝ)^3)) = ∑ i ∈ J, ∑ j ∈ J, S i j := by
    simp only [mul_sum, ← mul_assoc]
    exact sum_dyadic_hyperbola P U V hU hV (fun x y => u x * v y * e (α*(x : ℝ)^3*(y : ℝ)^3))
  have hJ : (J.card : ℝ) ≤ C₁*(P : ℝ)^σ := by
    have hcount := log_two_scale_bound P (by omega)
    have hg := hlog P hP₁ (by linarith [two_log_cap hP₁])
    simp only [J, card_range, Nat.cast_add, Nat.cast_one]
    exact hcount.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by dsimp only [C₁]; ring))
  have hbox (i j : ℕ) : ‖S i j‖ ≤ C₀*(P : ℝ)^(1-κ/64) :=
    typeII_hyperbola_box_bound P U V i j hP hU κ hκ hUP hVP α a q hq hcop happ hqmin hqmax
      B hB hlog hdiv u v hu hv
  rw [hS]
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, ‖S i j‖ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i ∈ J, ∑ _j ∈ J, C₀*(P : ℝ)^(1-κ/64) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hbox i j
    _ = (J.card : ℝ)^2*(C₀*(P : ℝ)^(1-κ/64)) := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (C₁*(P : ℝ)^σ)^2*(C₀*(P : ℝ)^(1-κ/64)) := by gcongr
    _ = (C₁^2*C₀)*(P : ℝ)^(2*σ+(1-κ/64)) := by
      have hp : ((P : ℝ)^σ)^2 = (P : ℝ)^(2*σ) := by exact_mod_cast rpow_pow_nat P σ hPR.le 2
      simp only [mul_pow, hp, Real.rpow_add hPR]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₁ ?_) (by positivity)
      dsimp only [σ]
      linarith

end

end NinePrimeCubes.MinorArcs
