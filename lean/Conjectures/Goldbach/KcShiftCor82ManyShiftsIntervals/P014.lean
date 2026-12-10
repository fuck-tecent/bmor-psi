import Mathlib

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common.
Source SHA256 392d038986ed2500e83d96143df0d7da2cd8098baf2261c0a034f664dae9f339; Git blob 94a177c16e990b134f5ef66eb60378a807025cd8.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Mark-independent helpers for the reduction of Proposition 3.4 (owner MN).
Forked verbatim (only `private` removed and the namespace renamed) from
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c), sections 2 to 4:
elementary real and divisor bounds, Chebyshev-Mertens bounds on prime intervals,
Fourier orthogonality and the minor-arc identity, coprime excision counts, and the
spectral Hoelder inequality with the fiber box count. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

lemma my_le_add {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by linarith

lemma one_lt_log_of_four_le {H : ℕ} (hH : 4 ≤ H) : (1 : ℝ) < Real.log (H : ℝ) := by
  have hHreal : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma harmonic_le_log_add_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max N 1 : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have hinv : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        rw [inv_div, hinv] at hlog
        exact hlog
      have hmax1 : max ((k + 1 : ℕ) : ℝ) 1 = ((k + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hmax2 : max ((k + 1 + 1 : ℕ) : ℝ) 1 = ((k + 2 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

lemma rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x + 1 := by
  by_cases hx1 : x ≤ 1
  · have hle1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have hnonneg : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x := by positivity
    linarith
  · push Not at hx1
    set m : ℕ := Nat.ceil p
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1 : x ^ p ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpm
    rw [Real.rpow_natCast] at h1
    have h2 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have h3 : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    linarith

lemma exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ P ≤ Real.exp (L ^ α) := by
  let Q : ℝ := P / α + 1
  have hQ0 : 0 ≤ Q := by simp only [Q]; positivity
  let M : ℝ := ((Nat.ceil Q).factorial : ℝ) + 1
  have hMpos : 0 < M := by simp only [M]; positivity
  refine ⟨max 1 (M ^ (1 / α)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
  have hLα_ge : M ≤ L ^ α := by
    have h1 : M ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL
    have h2 : (M ^ (1 / α)) ^ α ≤ L ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L ^ α) := Real.one_le_exp hLα_pos.le
  have hfac := rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
  have hmul : (L ^ α) ^ Q = L ^ P * L ^ α := by
    rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    simp only [Q]
    field_simp [hα.ne']
  have hstep : M * L ^ P ≤ M * Real.exp (L ^ α) := by
    calc
      M * L ^ P ≤ L ^ α * L ^ P := mul_le_mul_of_nonneg_right hLα_ge (Real.rpow_pos_of_pos hLpos P).le
      _ = (L ^ α) ^ Q := by rw [hmul, mul_comm]
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 := hfac
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 * Real.exp (L ^ α) := by linarith
      _ = M * Real.exp (L ^ α) := by simp only [M]; ring
  exact le_of_mul_le_mul_left hstep hMpos

lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    set d₁ := Nat.gcd d a
    set d₂ := d / d₁
    have hd1_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd1_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hcop : Nat.Coprime d₂ (a / d₁) := by
      have hpos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
      exact Nat.coprime_div_gcd_div_gcd hpos
    have hd2_dvd_b : d₂ ∣ b := by
      have hmul : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [Nat.mul_div_cancel' hd1_dvd_d, ← mul_assoc, Nat.mul_div_cancel' hd1_dvd_a]
        exact hdvd
      have hd2_dvd : d₂ ∣ (a / d₁) * b :=
        (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)).ne').mp hmul
      exact hcop.dvd_of_dvd_mul_left hd2_dvd
    refine Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd1_dvd_a, ha⟩, Nat.mem_divisors.mpr ⟨hd2_dvd_b, hb⟩⟩,
      Nat.mul_div_cancel' hd1_dvd_d⟩
  calc
    (a * b).divisors.card ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

lemma sum_divisors_sq_div_le (H : ℕ) :
    ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤
      (Real.log (max H 1 : ℝ) + 1) ^ 4 := by
  have hmap : ∀ r ∈ Finset.Icc 1 H,
      ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤
        ∑ t ∈ ((Finset.Icc 1 H ×ˢ Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H)).filter
          (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 = r), (1 : ℝ) / (r : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrH : r ≤ H := (Finset.mem_Icc.mp hr).2
    have hr0 : r ≠ 0 := by omega
    rw [sq, ← Nat.cast_mul, ← Finset.card_product, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show (r.divisors ×ˢ r.divisors).card ≤ _ by
      refine Finset.card_le_card_of_injOn
        (fun p : ℕ × ℕ =>
          let g := Nat.gcd p.1 p.2
          ((g, p.1 / g), (p.2 / g, r / Nat.lcm p.1 p.2))) ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have h1d := Nat.dvd_of_mem_divisors h1
        have h2d := Nat.dvd_of_mem_divisors h2
        have hp1pos : 0 < p.1 := Nat.pos_of_mem_divisors h1
        have hp2pos : 0 < p.2 := Nat.pos_of_mem_divisors h2
        have hgpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1pos
        have hgd1 : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
        have hgd2 : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
        have hlcm_dvd : Nat.lcm p.1 p.2 ∣ r := Nat.lcm_dvd h1d h2d
        have hlcm_pos : 0 < Nat.lcm p.1 p.2 := Nat.lcm_pos hp1pos hp2pos
        have hglcm : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) =
            Nat.lcm p.1 p.2 := by
          have h1e := Nat.mul_div_cancel' hgd1
          have h2e := Nat.mul_div_cancel' hgd2
          have hgl := Nat.gcd_mul_lcm p.1 p.2
          have hmul : Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
              (p.2 / Nat.gcd p.1 p.2)) = Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 := by
            calc
              Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
                  (p.2 / Nat.gcd p.1 p.2))
                  = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
                      (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by ring
              _ = p.1 * p.2 := by rw [h1e, h2e]
              _ = Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 := hgl.symm
          exact Nat.eq_of_mul_eq_mul_left hgpos hmul
        have hprod : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) *
            (r / Nat.lcm p.1 p.2) = r := by
          rw [hglcm, Nat.mul_div_cancel' hlcm_dvd]
        have hle1 : Nat.gcd p.1 p.2 ≤ H := (Nat.le_of_dvd hp1pos hgd1).trans ((Nat.le_of_dvd (by omega) h1d).trans hrH)
        have hle2 : p.1 / Nat.gcd p.1 p.2 ≤ H := (Nat.div_le_self _ _).trans ((Nat.le_of_dvd (by omega) h1d).trans hrH)
        have hle3 : p.2 / Nat.gcd p.1 p.2 ≤ H := (Nat.div_le_self _ _).trans ((Nat.le_of_dvd (by omega) h2d).trans hrH)
        have hle4 : r / Nat.lcm p.1 p.2 ≤ H := (Nat.div_le_self _ _).trans hrH
        have hpos2 : 0 < p.1 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.le_of_dvd hp1pos hgd1) hgpos
        have hpos3 : 0 < p.2 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.le_of_dvd hp2pos hgd2) hgpos
        have hpos4 : 0 < r / Nat.lcm p.1 p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hlcm_dvd) hlcm_pos
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, hle1⟩, ⟨by omega, hle2⟩⟩, ⟨⟨by omega, hle3⟩, ⟨by omega, hle4⟩⟩⟩, hprod⟩
      · intro p hp q hq heq
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hpg : Nat.gcd p.1 p.2 = Nat.gcd q.1 q.2 := congrArg (fun t => t.1.1) heq
        have hp1e : p.1 / Nat.gcd p.1 p.2 = q.1 / Nat.gcd q.1 q.2 := congrArg (fun t => t.1.2) heq
        have hp2e : p.2 / Nat.gcd p.1 p.2 = q.2 / Nat.gcd q.1 q.2 := congrArg (fun t => t.2.1) heq
        ext
        · calc p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            _ = Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) := by rw [hp1e, hpg]
            _ = q.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        · calc p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
            _ = Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) := by rw [hp2e, hpg]
            _ = q.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
  set Q := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H)
  calc
    ∑ r ∈ Finset.Icc 1 H, ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)
        ≤ ∑ r ∈ Finset.Icc 1 H, ∑ t ∈ Q.filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 = r),
            (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun r hr => (hmap r hr).trans_eq ?_
          exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    _ = ∑ t ∈ Q.filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 ∈ Finset.Icc 1 H),
          (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Q.filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 ∈ Finset.Icc 1 H))
            (t := Finset.Icc 1 H)
            (g := fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2)
            (f := fun t => (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ))
            (fun t ht => (Finset.mem_filter.mp ht).2)
          rw [← hfib]
          refine Finset.sum_congr rfl fun r hr => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext t
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hr⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    _ ≤ ∑ t ∈ Q, (1 : ℝ) / ((t.1.1 * t.1.2 * t.2.1 * t.2.2 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ n ∈ Finset.Icc 1 H, (1 : ℝ) / (n : ℝ)) ^ 4 := by
          simp only [Q, Finset.sum_product, Nat.cast_mul]
          have hfact : ∀ a b c d : ℝ,
              (1 : ℝ) / (a * b * c * d) = (1 / a) * (1 / b) * (1 / c) * (1 / d) := by
            intro a b c d; ring
          simp_rw [hfact]
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
          ring
    _ ≤ (Real.log (max H 1 : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (harmonic_le_log_add_one H) 4

lemma sum_tau_sq_le (H : ℕ) :
    ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) ≤
      (H : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
  have hdiv := sum_divisors_sq_div_le H
  have hle : ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) ≤
      (H : ℝ) * ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) / (v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hvH⟩
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hHge : (v : ℝ) ≤ (H : ℝ) := by exact_mod_cast hvH
    have h1 : (1 : ℝ) ≤ (H : ℝ) / (v : ℝ) := (one_le_div hvpos).mpr hHge
    have hnn : 0 ≤ (v.divisors.card : ℝ) ^ 2 := by positivity
    calc
      (v.divisors.card : ℝ) ^ 2 = 1 * (v.divisors.card : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ ((H : ℝ) / (v : ℝ)) * (v.divisors.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 hnn
      _ = (H : ℝ) * ((v.divisors.card : ℝ) ^ 2 / (v : ℝ)) := by ring
  exact le_trans hle (mul_le_mul_of_nonneg_left hdiv (by positivity))

lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) := hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
    ext x; simp

/-! ### Chebyshev–Mertens Upper and Lower Bounds on Active Prime Intervals -/

open Classical in
lemma sum_inv_primes_dyadic_le {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      (2 * Real.log 4) / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsum :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
          Real.log (p : ℝ) / (x * Real.log x) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpf := (Finset.mem_filter.mp hp).2
    have hpx : x ≤ (p : ℝ) := hpf.2
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp : Real.log x ≤ Real.log (p : ℝ) := Real.log_le_log hxpos hpx
    rw [div_le_div_iff₀ hppos (mul_pos hxpos hlogx)]
    nlinarith
  have hsub :
      (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)) ⊆
        (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hI).2⟩, hpr⟩
  have htheta :
      ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (2 * x) :=
    (Chebyshev.theta_eq_sum_Icc (2 * x)).symm
  have hle_theta :
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ) ≤
        Real.log 4 * (2 * x) := by
    calc
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 0 ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = Chebyshev.theta (2 * x) := htheta
      _ ≤ Real.log 4 * (2 * x) := Chebyshev.theta_le_log4_mul_x (by linarith)
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ (∑ p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log (p : ℝ)) /
            (x * Real.log x) := by
          simpa [Finset.sum_div] using hsum
    _ ≤ (Real.log 4 * (2 * x)) / (x * Real.log x) :=
          div_le_div_of_nonneg_right hle_theta (by positivity)
    _ = (2 * Real.log 4) / Real.log x := by field_simp [hxpos.ne', hlogx.ne']

lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    exact le_trans hunion (my_le_add le_rfl ih)

open Classical in
lemma sum_inv_primes_exp_interval_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 6 := by
  set m : ℕ := ⌊T / Real.log 2⌋₊ + 1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊2 * ((2 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ))
  have hcov :
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) ⊆
        (Finset.range m).biUnion piece := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hratio_gt : 1 < (p : ℝ) / Real.exp T := (one_lt_div (Real.exp_pos T)).mpr hgt
    have hlog_nonneg : 0 ≤ Real.log ((p : ℝ) / Real.exp T) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hratio_gt.le) hlog2.le
    set r : ℕ := ⌊Real.log ((p : ℝ) / Real.exp T) / Real.log 2⌋₊
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hr_lt : r < m := by
      have hlog_le : Real.log ((p : ℝ) / Real.exp T) ≤ T := by
        rw [Real.log_div hp_pos.ne' (Real.exp_pos T).ne', Real.log_exp]
        have h1 : Real.log (p : ℝ) ≤ 2 * T := by
          rw [Real.log_le_iff_le_exp hp_pos]; exact hp_le
        linarith
      have hdiv_le : Real.log ((p : ℝ) / Real.exp T) / Real.log 2 ≤ T / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_le hlog2.le
      have hfl : r ≤ ⌊T / Real.log 2⌋₊ := Nat.floor_mono hdiv_le
      omega
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hr_le : (r : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / Real.exp T) :=
      (le_div_iff₀ hlog2).mp (Nat.floor_le hlog_nonneg)
    have hr_gt : Real.log ((p : ℝ) / Real.exp T) < ((r : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
    have h2r_le : (2 : ℝ) ^ r ≤ (p : ℝ) / Real.exp T := by
      calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp (Real.log ((p : ℝ) / Real.exp T)) := Real.exp_le_exp.mpr hr_le
        _ = (p : ℝ) / Real.exp T := Real.exp_log (by linarith)
    have h2r_lt : (p : ℝ) / Real.exp T < 2 * (2 : ℝ) ^ r := by
      have h1 : (p : ℝ) / Real.exp T < Real.exp (((r : ℝ) + 1) * Real.log 2) := by
        rw [← Real.exp_log (by linarith : 0 < (p : ℝ) / Real.exp T)]
        exact Real.exp_lt_exp.mpr hr_gt
      have h2 : Real.exp (((r : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ r := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (r : ℝ),
          Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
      linarith
    have hlow : (2 : ℝ) ^ r * Real.exp T ≤ (p : ℝ) := (le_div_iff₀ (Real.exp_pos T)).mp h2r_le
    have hhi : (p : ℝ) ≤ 2 * ((2 : ℝ) ^ r * Real.exp T) := by
      have := (div_lt_iff₀ (Real.exp_pos T)).mp h2r_lt
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hlow⟩
    exact Nat.le_floor hhi
  have hexp4 : (4 : ℝ) ≤ Real.exp T := by
    have h1 : T + 1 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    linarith
  have hpiece_bd : ∀ r ∈ Finset.range m,
      ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) ≤ (2 * Real.log 4) / T := by
    intro r _
    have hx4 : (4 : ℝ) ≤ (2 : ℝ) ^ r * Real.exp T := by
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    have hlogx : T ≤ Real.log ((2 : ℝ) ^ r * Real.exp T) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos T).ne', Real.log_exp]
      have : 0 ≤ Real.log ((2 : ℝ) ^ r) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      linarith
    exact (sum_inv_primes_dyadic_le hx4).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hlogx)
  have hm_le : (m : ℝ) ≤ T / Real.log 2 + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ T) hlog2.le)]
  calc
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _r ∈ Finset.range m, (2 * Real.log 4) / T := Finset.sum_le_sum hpiece_bd
    _ = (m : ℝ) * ((2 * Real.log 4) / T) := by simp
    _ ≤ (T / Real.log 2 + 1) * ((2 * Real.log 4) / T) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = 4 + (4 * Real.log 2) / T := by
          rw [hlog4]; field_simp [hlog2.ne', (by linarith : T ≠ 0)]; ring
    _ ≤ 6 := by
          have h1 : (4 * Real.log 2) / T ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith

open Classical in
lemma sum_inv_primes_quad_ge {x : ℝ} (hx : (10 : ℝ) ^ 16 ≤ x) :
    (1 : ℝ) / (4 * Real.log (4 * x)) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hxpos : (0 : ℝ) < x := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 16 by norm_num]
  have hx16 : (10 : ℝ) ^ 16 ≤ x := hx
  have hlog2_ge : (6 : ℝ) / 10 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊4 * x⌋₊
  have hN_ge : 4 * x - 1 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one (4 * x)]
  have hN_le : (N : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (10 : ℝ) ^ 16 ≤ x := hx
    linarith [show (10 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt hN_le
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 2 * Real.sqrt x := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge : (10 : ℝ) ^ 8 ≤ Real.sqrt x := by
    have h1 : ((10 : ℝ) ^ 8) ^ 2 ≤ x := by norm_num at hx16 ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 8)] using Real.sqrt_le_sqrt h1
  have hq_ge : (10 : ℝ) ^ 4 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : ((10 : ℝ) ^ 4) ^ 2 ≤ Real.sqrt x := by norm_num at hsqrt_ge ⊢; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 4)] using Real.sqrt_le_sqrt h1
  have hlog4x : Real.log (4 * x) ≤ 8 * Real.sqrt (Real.sqrt x) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 4 * x) ((1 : ℝ) / 4))
    rw [Real.log_rpow (by linarith : 0 < 4 * x)] at h1
    have hpow4 : (4 * x) ^ ((1 : ℝ) / 4) ≤ 2 * Real.sqrt (Real.sqrt x) := by
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        have h4a : (4 : ℝ) ≤ 2 ^ 4 := by norm_num
        have h4b : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) h4a (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h4b
        norm_num at h4b; exact h4b
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      have hxx : x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      rw [hxx]
      exact mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ 8 * Real.sqrt (Real.sqrt x) :=
    (Real.log_le_log hN_pos hN_le).trans hlog4x
  have hlogNp1_le : Real.log ((N : ℝ) + 1) ≤ 8 * Real.sqrt (Real.sqrt x) + 1 := by
    have h1 : (N : ℝ) + 1 ≤ 2 * (4 * x) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 16 by norm_num]
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (4 * x)) := Real.log_le_log (by linarith) h1
      _ = Real.log 2 + Real.log (4 * x) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + 8 * Real.sqrt (Real.sqrt x) := by linarith
      _ = 8 * Real.sqrt (Real.sqrt x) + 1 := by ring
  have hsqrt_prod : 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ x / 100 := by
    have hsq1 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt (Real.sqrt_nonneg x)
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have h3200 : (3200 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
      have : (3200 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
      linarith
    have h1 : (3200 : ℝ) * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
      conv_rhs => rw [← hsq1]
      exact mul_le_mul_of_nonneg_right h3200 (Real.sqrt_nonneg _)
    have h2 : (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x * Real.sqrt x := by
      calc (3200 : ℝ) * Real.sqrt x * Real.sqrt (Real.sqrt x)
          = Real.sqrt x * ((3200 : ℝ) * Real.sqrt (Real.sqrt x)) := by ring
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    rw [hsq2] at h2
    linarith
  have htheta_diff : x ≤ Chebyshev.theta (4 * x) - Chebyshev.theta x := by
    have hge := Chebyshev.theta_ge N
    rw [← Chebyshev.theta_eq_theta_coe_floor (4 * x)] at hge
    have hle := Chebyshev.theta_le_log4_mul_x hxpos.le
    rw [hlog4] at hle
    have h2s : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by
      have hnn2 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
        linarith)
      calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
          ≤ 2 * (2 * Real.sqrt x) * (8 * Real.sqrt (Real.sqrt x)) :=
            mul_le_mul (by linarith) hlogN_le hnn2 (by positivity)
        _ = 32 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by ring
    have hsmall : 8 * Real.sqrt (Real.sqrt x) + 1 ≤ x / 100 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt x := by
        have : (1 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        linarith
      nlinarith [hsqrt_prod, Real.sqrt_nonneg (Real.sqrt x)]
    have h1x : (1 : ℝ) ≤ x / 100 := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
      linarith
    nlinarith [hge, hle, hN_ge, hlog2_ge, hlog2_le, h2s, hsqrt_prod, hlogNp1_le, hsmall, h1x]
  have hdiff_eq : Chebyshev.theta (4 * x) - Chebyshev.theta x =
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc (4 * x), Chebyshev.theta_eq_sum_Icc x]
    have h0a : Finset.Icc 0 ⌊4 * x⌋₊ = insert 0 (Finset.Icc 1 ⌊4 * x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0b : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0a, h0b, Finset.filter_insert, Finset.filter_insert]
    simp only [Nat.not_prime_zero, ↓reduceIte]
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
        le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono (by linarith))⟩, hpr⟩
    rw [← Finset.sum_sdiff hsub]
    have hsdiff : (Finset.Icc 1 ⌊4 * x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnot⟩
        refine ⟨⟨h1, h2⟩, hpr, ?_⟩
        by_contra hle
        push Not at hle
        exact hnot ⟨h1, Nat.le_floor hle⟩ hpr
      · rintro ⟨⟨h1, h2⟩, hpr, hgt⟩
        refine ⟨⟨⟨h1, h2⟩, hpr⟩, fun hI _ => ?_⟩
        have hle : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hI.2) (Nat.floor_le hxpos.le)
        linarith
    rw [hsdiff]; ring
  have hlog4x_pos : (0 : ℝ) < Real.log (4 * x) := Real.log_pos (by
    have : (1 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
    linarith [hx16])
  have hterm :
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), Real.log (p : ℝ) ≤
        (4 * x * Real.log (4 * x)) *
          ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp_le : (p : ℝ) ≤ 4 * x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) hN_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (4 * x) := Real.log_le_log hp_pos hp_le
    rw [mul_one_div, le_div_iff₀ hp_pos]
    nlinarith [Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (p : ℝ))]
  rw [hdiff_eq] at htheta_diff
  have h1 : x ≤ (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
    le_trans htheta_diff hterm
  rw [div_le_iff₀ (by positivity)]
  have h2 : (4 * x * Real.log (4 * x)) *
      ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ) =
      x * ((4 * Real.log (4 * x)) *
        ∑ p ∈ (Finset.Icc 1 ⌊4 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ x < (p : ℝ)), (1 : ℝ) / (p : ℝ)) := by
    ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left (by linarith) hxpos

open Classical in
lemma sum_inv_primes_exp_interval_ge {T : ℝ} (hT : 40 ≤ T) :
    (1 : ℝ) / 24 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  set m : ℕ := ⌊T / Real.log 4⌋₊
  let piece := fun r : ℕ =>
    (Finset.Icc 1 ⌊4 * ((4 : ℝ) ^ r * Real.exp T)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (4 : ℝ) ^ r * Real.exp T < (p : ℝ))
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) piece := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_filter.mp hp1 with ⟨hI1, _, hgt1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hI2, _, hgt2⟩
    have hle1 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₁ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI1).2) (Nat.floor_le (by positivity))
    have hle2 : (p : ℝ) ≤ 4 * ((4 : ℝ) ^ r₂ * Real.exp T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI2).2) (Nat.floor_le (by positivity))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₁ ≤ (4 : ℝ) ^ r₂ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₁ = (4 : ℝ) ^ (r₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hlt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
    · have h4 : (4 : ℝ) * (4 : ℝ) ^ r₂ ≤ (4 : ℝ) ^ r₁ := by
        calc (4 : ℝ) * (4 : ℝ) ^ r₂ = (4 : ℝ) ^ (r₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ (4 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hgt
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos T).le
      linarith
  have hsub : (Finset.range m).biUnion piece ⊆
      (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rcases Finset.mem_filter.mp hpr with ⟨hI, hprime, hgt⟩
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 := by
      have : r + 1 ≤ m := hr_lt
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hgtT : Real.exp T < (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,
      le_trans (Finset.mem_Icc.mp hI).2 (Nat.floor_mono h4r1)⟩, hprime, hgtT⟩
  have hexp40 : (10 : ℝ) ^ 16 ≤ Real.exp T := by
    have h1 : (10 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
      have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h5
      linarith
    calc (10 : ℝ) ^ 16 ≤ (Real.exp (5 / 2 : ℝ)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      _ = Real.exp (16 * (5 / 2 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp 40 := by norm_num
      _ ≤ Real.exp T := Real.exp_le_exp.mpr hT
  have hpiece_ge : ∀ r ∈ Finset.range m, (1 : ℝ) / (8 * T) ≤ ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ T / Real.log 4 :=
      le_trans (by exact_mod_cast hr_lt) (Nat.floor_le (div_nonneg (by linarith) hlog4_pos.le))
    have h4r1 : 4 * ((4 : ℝ) ^ r * Real.exp T) ≤ Real.exp (2 * T) := by
      have h1 : (4 : ℝ) ^ (r + 1) ≤ Real.exp T := by
        have hlog : ((r + 1 : ℕ) : ℝ) * Real.log 4 ≤ T := (le_div_iff₀ hlog4_pos).mp hr1_le
        calc (4 : ℝ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log 4) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
          _ ≤ Real.exp T := Real.exp_le_exp.mpr hlog
      have h2 : 4 * ((4 : ℝ) ^ r * Real.exp T) = (4 : ℝ) ^ (r + 1) * Real.exp T := by
        rw [pow_succ]; ring
      rw [h2, show 2 * T = T + T by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos T).le
    have hx16 : (10 : ℝ) ^ 16 ≤ (4 : ℝ) ^ r * Real.exp T := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos T]
    have hlog_le : Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) ≤ 2 * T := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact h4r1
    have hlog_pos : 0 < Real.log (4 * ((4 : ℝ) ^ r * Real.exp T)) :=
      Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 16 by norm_num])
    exact le_trans (by
      rw [show (8 : ℝ) * T = 4 * (2 * T) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
      (sum_inv_primes_quad_ge hx16)
  have hm_ge : T / 3 ≤ (m : ℝ) := by
    have h1 : T / Real.log 4 - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (T / Real.log 4)]
    have h2 : (2 : ℝ) / 3 * T ≤ T / Real.log 4 := by
      rw [le_div_iff₀ hlog4_pos]; nlinarith
    linarith
  calc
    (1 : ℝ) / 24 = (T / 3) * ((1 : ℝ) / (8 * T)) := by field_simp [(by linarith : T ≠ 0)]; ring
    _ ≤ (m : ℝ) * ((1 : ℝ) / (8 * T)) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
    _ = ∑ _r ∈ Finset.range m, (1 : ℝ) / (8 * T) := by simp
    _ ≤ ∑ r ∈ Finset.range m, ∑ p ∈ piece r, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hpiece_ge
    _ = ∑ p ∈ (Finset.range m).biUnion piece, (1 : ℝ) / (p : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊Real.exp (2 * T)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ Real.exp T < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

open Classical in
/-! ## 3. Measure, Fourier Orthogonality, Minor-Arc Identity & Coprime Excision -/

lemma fourier_orthogonality_Icc (k : ℤ) :
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
      if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right (fun h => (hk h).elim)]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hfn : (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
        (fun θ : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (θ : ℂ))) := by
      ext θ; congr 1; ring
    rw [hfn, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1]
    simp

lemma major_arc_measurable_and_vol (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 Q, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ δ}
    MeasurableSet M_arc ∧
      M_arc ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
  intro M_arc
  have hsub : M_arc ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  let cell := fun (q : ℕ) (j : ℤ) =>
    Set.Icc ((j : ℝ) / (q : ℝ) - δ) ((j : ℝ) / (q : ℝ) + δ)
  have hEq : M_arc = Set.Icc (0 : ℝ) 1 ∩
      ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
        ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
          cell q j := by
    ext θ
    simp only [M_arc, cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, abs_sub_le_iff]
    constructor
    · rintro ⟨h0, h1, q, hq, j, hj, hgcd, hle1, hle2⟩
      exact ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, q, hq, j, ⟨hj, hgcd⟩, hle1, hle2⟩
      exact ⟨h0, h1, q, hq, j, hj, hgcd, by linarith, by linarith⟩
  have hmeas : MeasurableSet M_arc := by
    rw [hEq]
    refine measurableSet_Icc.inter ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 Q)) fun q _ => ?_
    refine MeasurableSet.biUnion
      (Finset.countable_toSet ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)))
      fun j _ => measurableSet_Icc
  have hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
    rw [hEq]
    calc
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩
          ⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
            ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
              cell q j)
          ≤ MeasureTheory.volume
              (⋃ q ∈ (Finset.Icc 1 Q : Set ℕ),
                ⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                  cell q j) :=
            MeasureTheory.measure_mono Set.inter_subset_right
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            MeasureTheory.volume
              (⋃ j ∈ ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1) : Set ℤ),
                cell q j) := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              MeasureTheory.volume (cell q j) :=
            Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ _j ∈ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1),
              ENNReal.ofReal (2 * δ) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [cell, Real.volume_Icc]
            congr 1; ring
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ENNReal.ofReal ((3 * (Q : ℝ) + 1) * (2 * δ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by linarith))
            have hcard : ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card ≤
                3 * Q + 1 := by
              calc
                ((Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).filter (fun j => Int.gcd j q = 1)).card
                    ≤ (Finset.Icc (-(q : ℤ)) (2 * (q : ℤ))).card := Finset.card_filter_le _ _
                _ = (2 * (q : ℤ) + 1 - -(q : ℤ)).toNat := Int.card_Icc _ _
                _ = 3 * q + 1 := by omega
                _ ≤ 3 * Q + 1 := by have := (Finset.mem_Icc.mp hq).2; omega
            exact_mod_cast hcard
      _ = ENNReal.ofReal ((Q : ℝ) * (3 * (Q : ℝ) + 1) * (2 * δ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q + 1 - 1 = Q by omega,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
  exact ⟨hmeas, hsub, hvol⟩

lemma norm_H_maj_le {H Y : ℕ} {ψ : ℝ → ℝ} (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {M_arc : Set ℝ} {V_arc : ℝ} (hV0 : 0 ≤ V_arc)
    (hvol : MeasureTheory.volume M_arc ≤ ENNReal.ofReal V_arc) (t : ℤ) (a b : ℕ) :
    ‖if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0‖ ≤ if (H : ℤ) ∣ t then V_arc else 0 := by
  split_ifs with hH
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ01 _).1]
    have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict M_arc) := by
      constructor
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
    have hint : ‖MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))‖ ≤ V_arc := by
      have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
        intro θ
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
            ((2 * Real.pi * θ * ((t / (H : ℤ) - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
        (μ := MeasureTheory.volume.restrict M_arc) (C := (1 : ℝ))
        (MeasureTheory.ae_of_all _ hbd)
      rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
      have h2 : (MeasureTheory.volume M_arc).toReal ≤ V_arc := by
        calc (MeasureTheory.volume M_arc).toReal
            ≤ (ENNReal.ofReal V_arc).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
          _ = V_arc := ENNReal.toReal_ofReal hV0
      exact h1.trans h2
    calc ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) * ‖MeasureTheory.integral _ _‖
        ≤ 1 * V_arc := mul_le_mul (hψ01 _).2 hint (norm_nonneg _) zero_le_one
      _ = V_arc := one_mul _
  · simp

open Classical in
lemma exact_arc_split_coprime {H Y a b m n r s : ℕ}
    {ψ : ℝ → ℝ} (hψ1 : ∀ u, |u| ≤ 4 → ψ u = 1)
    {M_arc : Set ℝ} (hM_meas : MeasurableSet M_arc) (hM_sub : M_arc ⊆ Set.Icc (0 : ℝ) 1)
    (hY : 1 ≤ Y) (hH : 1 ≤ H)
    (haY : Y ≤ a ∧ a ≤ 4 * Y) (hbY : Y ≤ b ∧ b ≤ 4 * Y)
    (hmn : m * n < H) (hrs : r * s < H) (hcop : Nat.Coprime a b) :
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
    let H_maj : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let H_min : ℂ :=
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    (if ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q then (1 : ℂ) else 0) -
        H_maj = H_min := by
  classical
  intro m_arc t H_maj H_min
  -- First show equivalence: (∃ q ∈ Icc 1 H, H - m*n = a*q ∧ H - r*s = b*q) ↔ t = H * (b - a)
  have hiff : (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) ↔
      t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    constructor
    · rintro ⟨q, _, h1, h2⟩
      have h1z : (H : ℤ) - (m : ℤ) * n = (a : ℤ) * q := by
        have := congrArg (Nat.cast : ℕ → ℤ) h1
        rw [Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul] at this
        exact this
      have h2z : (H : ℤ) - (r : ℤ) * s = (b : ℤ) * q := by
        have := congrArg (Nat.cast : ℕ → ℤ) h2
        rw [Nat.cast_sub hrs.le, Nat.cast_mul, Nat.cast_mul] at this
        exact this
      dsimp only [t]
      linear_combination (a : ℤ) * h2z - (b : ℤ) * h1z
    · intro ht
      have heq_z : (b : ℤ) * ((H : ℤ) - (m : ℤ) * n) = (a : ℤ) * ((H : ℤ) - (r : ℤ) * s) := by
        dsimp only [t] at ht; linear_combination -ht
      have heq_n : b * (H - m * n) = a * (H - r * s) := by
        have h1 : ((b * (H - m * n) : ℕ) : ℤ) = ((a * (H - r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hmn.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrs.le,
            Nat.cast_mul]
          exact heq_z
        exact_mod_cast h1
      have ha_dvd : a ∣ H - m * n := hcop.dvd_of_dvd_mul_left ⟨H - r * s, heq_n⟩
      set q := (H - m * n) / a
      have haq : H - m * n = a * q := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_pos : 0 < a := by omega
      have hq_pos : 1 ≤ q := by
        refine Nat.pos_of_ne_zero fun hq0 => ?_
        rw [hq0, mul_zero] at haq
        exact (Nat.sub_pos_of_lt hmn).ne' haq
      have hq_le : q ≤ H := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      have hbq : H - r * s = b * q := by
        have hmul : a * (H - r * s) = a * (b * q) := by
          calc a * (H - r * s) = b * (H - m * n) := heq_n.symm
            _ = b * (a * q) := by rw [haq]
            _ = a * (b * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left ha_pos hmul
      exact ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, haq, hbq⟩
  have hdisj : Disjoint M_arc m_arc := disjoint_sdiff_self_right
  have hunion : M_arc ∪ m_arc = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hM_sub
  have hm_meas : MeasurableSet m_arc := measurableSet_Icc.diff hM_meas
  by_cases hH_dvd : (H : ℤ) ∣ t
  · set k_t : ℤ := t / (H : ℤ) - (b : ℤ) + (a : ℤ)
    have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) := by
      fun_prop
    have hint_Icc : MeasureTheory.IntegrableOn
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
        (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
      hcont.continuousOn.integrableOn_Icc
    have hsum_int :
        MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) +
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
          if k_t = 0 then 1 else 0 := by
      rw [← MeasureTheory.setIntegral_union hdisj hm_meas (hint_Icc.mono_set hM_sub)
          (hint_Icc.mono_set Set.sdiff_subset), hunion]
      exact fourier_orthogonality_Icc k_t
    have hk0 : k_t = 0 ↔ t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := by
      rcases hH_dvd with ⟨w, hw⟩
      have hH0 : (H : ℤ) ≠ 0 := by omega
      have hdiv : t / (H : ℤ) = w := by rw [hw, Int.mul_ediv_cancel_left _ hH0]
      have hk_eq : k_t = w - (b : ℤ) + (a : ℤ) := by dsimp only [k_t]; rw [hdiv]
      rw [hk_eq, hw]
      constructor
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := by linarith
        rw [hw_eq]
      · intro h
        have hw_eq : w = (b : ℤ) - (a : ℤ) := mul_left_cancel₀ hH0 h
        linarith
    dsimp only [H_maj, H_min]
    simp only [hH_dvd, ↓reduceIte]
    by_cases hkt : k_t = 0
    · have ht_eq : t = (H : ℤ) * ((b : ℤ) - (a : ℤ)) := hk0.mp hkt
      have hcond : ∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q := hiff.mpr ht_eq
      simp only [hcond, ↓reduceIte]
      have hψ_eq : ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) = 1 := by
        apply hψ1
        have ht_r : (t : ℝ) = (H : ℝ) * ((b : ℝ) - (a : ℝ)) := by exact_mod_cast ht_eq
        rw [ht_r]
        have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        have hsimp : (H : ℝ) * ((b : ℝ) - (a : ℝ)) / ((H : ℝ) * (Y : ℝ)) =
            ((b : ℝ) - (a : ℝ)) / (Y : ℝ) := by field_simp [hHpos.ne', hYpos.ne']
        rw [hsimp, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos, abs_le]
        have ha1 : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haY.1
        have ha2 : (a : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast haY.2
        have hb1 : (Y : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbY.1
        have hb2 : (b : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hbY.2
        constructor <;> linarith
      rw [hψ_eq]
      simp only [Complex.ofReal_one, one_mul]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hkt' : t / (H : ℤ) - (b : ℤ) + (a : ℤ) = 0 := hkt
      rw [hkt']
      linear_combination -hsum_int
    · have hnot : ¬ (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) := by
        intro hc; exact hkt (hk0.mpr (hiff.mp hc))
      simp only [hnot, ↓reduceIte]
      simp only [hkt, ↓reduceIte] at hsum_int
      have hmul := congrArg (fun z : ℂ => ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) * z) hsum_int
      simp only [mul_add, mul_zero] at hmul
      change (0 : ℂ) - ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ))) =
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k_t : ℂ)))
      linear_combination -hmul
  · have hnot : ¬ (∃ q ∈ Finset.Icc 1 H, H - m * n = a * q ∧ H - r * s = b * q) := by
      intro hc
      have ht := hiff.mp hc
      exact hH_dvd ⟨(b : ℤ) - (a : ℤ), ht⟩
    dsimp only [H_maj, H_min]
    simp only [hnot, hH_dvd, ↓reduceIte, sub_zero]

lemma H_min_conj_symm {H Y : ℕ} {ψ : ℝ → ℝ} (hψ_even : ∀ u, ψ (-u) = ψ u)
    {m_arc : Set ℝ} (t : ℤ) (a b : ℕ) :
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    H_min (-t) b a = star (H_min t a b) := by
  intro H_min
  dsimp only [H_min]
  by_cases hH : (H : ℤ) ∣ t
  · have hHneg : (H : ℤ) ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : ψ (((-t : ℤ) : ℝ) / ((H : ℝ) * (Y : ℝ))) = ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ_even]
    have hdiv_neg : (-t) / (H : ℤ) = -(t / (H : ℤ)) := by
      rcases hH with ⟨w, rfl⟩
      by_cases hH0 : (H : ℤ) = 0
      · simp [hH0]
      · rw [show -((H : ℤ) * w) = (H : ℤ) * (-w) by ring, Int.mul_ediv_cancel_left _ hH0,
          Int.mul_ediv_cancel_left _ hH0]
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / (H : ℤ) - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ ((H : ℤ) ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

/-! ### Elementary Counting Bounds for Shared-Prime & Degenerate Coprime Excision -/

lemma card_mod_class_Icc_le {X a r : ℕ} (ha : 1 ≤ a) (hXa : a ≤ X) :
    ((Finset.Icc 1 X).filter (fun n => n % a = r)).card ≤ 2 * X / a := by
  have ha0 : 0 < a := by omega
  have hsub : (Finset.Icc 1 X).filter (fun n => n % a = r) ⊆
      (Finset.range (X / a + 1)).image (fun q => a * q + r) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hmod⟩
    have hnX : n ≤ X := (Finset.mem_Icc.mp hI).2
    refine Finset.mem_image.mpr ⟨n / a, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hnX)
    · rw [← hmod, Nat.div_add_mod]
  calc
    ((Finset.Icc 1 X).filter (fun n => n % a = r)).card
        ≤ ((Finset.range (X / a + 1)).image (fun q => a * q + r)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (X / a + 1)).card := Finset.card_image_le
    _ = X / a + 1 := Finset.card_range _
    _ ≤ 2 * X / a := by
        have h1 : 1 ≤ X / a := Nat.div_pos hXa ha0
        have h2 : a * (X / a + 1) ≤ 2 * X := by
          have hdiv := Nat.div_mul_le_self X a
          nlinarith
        exact (Nat.le_div_iff_mul_le ha0).mpr (by linarith)

lemma card_linear_congr_Icc_le {X a c H : ℕ} (ha : 1 ≤ a) (hXa : a ≤ X)
    (hcop : Nat.Coprime c a) :
    ((Finset.Icc 1 X).filter (fun n => a ∣ H - n * c ∧ n * c ≤ H)).card ≤ 2 * X / a := by
  by_cases hne : ((Finset.Icc 1 X).filter (fun n => a ∣ H - n * c ∧ n * c ≤ H)).Nonempty
  · rcases hne with ⟨n₀, hn₀⟩
    rcases Finset.mem_filter.mp hn₀ with ⟨_, hdvd₀, hle₀⟩
    have hsub : (Finset.Icc 1 X).filter (fun n => a ∣ H - n * c ∧ n * c ≤ H) ⊆
        (Finset.Icc 1 X).filter (fun n => n % a = n₀ % a) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hdvd, hle⟩
      refine Finset.mem_filter.mpr ⟨hI, ?_⟩
      have hdiff_z : (a : ℤ) ∣ ((n : ℤ) - (n₀ : ℤ)) * (c : ℤ) := by
        rcases hdvd with ⟨q, hq⟩
        rcases hdvd₀ with ⟨q₀, hq₀⟩
        have hz : (H : ℤ) - (n : ℤ) * (c : ℤ) = (a : ℤ) * (q : ℤ) := by
          have := congrArg (Nat.cast : ℕ → ℤ) hq
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul] at this
          exact this
        have hz₀ : (H : ℤ) - (n₀ : ℤ) * (c : ℤ) = (a : ℤ) * (q₀ : ℤ) := by
          have := congrArg (Nat.cast : ℕ → ℤ) hq₀
          rw [Nat.cast_sub hle₀, Nat.cast_mul, Nat.cast_mul] at this
          exact this
        refine ⟨(q₀ : ℤ) - (q : ℤ), ?_⟩
        linear_combination hz₀ - hz
      have hcop_z : IsCoprime (a : ℤ) (c : ℤ) := hcop.symm.isCoprime
      have hdvd_n : (a : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := hcop_z.dvd_of_dvd_mul_right hdiff_z
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by
        convert hdvd_n using 1; ring)))
    exact (Finset.card_le_card hsub).trans (card_mod_class_Icc_le ha hXa)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

open Classical in
lemma cofactor_sq_sum_le {H M N₀ M₁ M₂ N₁ N₂ a : ℕ}
    (hH : 4 ≤ H) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN12 : N₁ ≤ N₂) (hN2 : N₂ ≤ 2 * N₀) (hMN : M₂ * N₂ < H)
    (ha : 1 ≤ a) (hcopH : Nat.Coprime a H) (ha_sq : a * a ≤ M) :
    let I_M := Finset.Ioc M₁ M₂
    let I_N := Finset.Ioc N₁ N₂
    ∑ q ∈ Finset.Icc 1 H,
      (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card : ℝ) ^ 2 ≤
        16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
  intro I_M I_N
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  -- Expand ∑_q |S_q|^2 = #{(m, n, r, s) ∈ I_M×I_N×I_M×I_N : m*n = r*s ∧ a ∣ H - m*n}
  let Quad := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter
    (fun p => p.1.1 * p.1.2 = p.2.1 * p.2.2 ∧ a ∣ H - p.1.1 * p.1.2)
  have hexpand :
      ∑ q ∈ Finset.Icc 1 H, (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card : ℝ) ^ 2 ≤
        (Quad.card : ℝ) := by
    have hnat : ∑ q ∈ Finset.Icc 1 H,
        ((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card ^ 2 ≤ Quad.card := by
      have hsq : ∀ q ∈ Finset.Icc 1 H,
          ((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)).card ^ 2 =
            (((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q)) ×ˢ
              ((I_M ×ˢ I_N).filter (fun p => H - p.1 * p.2 = a * q))).card := fun q _ => by
        rw [Finset.card_product, sq]
      rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
      · refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
        rcases Finset.mem_product.mp hxq with ⟨hx1, hx2⟩
        rcases Finset.mem_filter.mp hx1 with ⟨hmem1, heq1⟩
        rcases Finset.mem_filter.mp hx2 with ⟨hmem2, heq2⟩
        have hlt1 : x.1.1 * x.1.2 < H := by
          rcases Finset.mem_product.mp hmem1 with ⟨hm, hn⟩
          have hmle := (Finset.mem_Ioc.mp hm).2
          have hnle := (Finset.mem_Ioc.mp hn).2
          exact lt_of_le_of_lt (Nat.mul_le_mul hmle hnle) hMN
        have hlt2 : x.2.1 * x.2.2 < H := by
          rcases Finset.mem_product.mp hmem2 with ⟨hr, hs⟩
          have hrle := (Finset.mem_Ioc.mp hr).2
          have hsle := (Finset.mem_Ioc.mp hs).2
          exact lt_of_le_of_lt (Nat.mul_le_mul hrle hsle) hMN
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1, hmem2⟩, ?_, ⟨q, heq1⟩⟩
        omega
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have heq1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2
        have heq2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).2
        have : a * q₁ = a * q₂ := heq1.symm.trans heq2
        exact hne (Nat.eq_of_mul_eq_mul_left ha this)
    exact_mod_cast hnat
  -- Inject Quad into T1 ∪ T2 via (m, n, r, s) ↦ (g, m', r', t) with g = gcd(m, r)
  let phi : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) := fun x =>
    let g := Nat.gcd x.1.1 x.2.1
    ((g, x.1.1 / g), (x.2.1 / g, x.1.2 / (x.2.1 / g)))
  let Box1 := ((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * N₀))).biUnion (fun mt =>
    ((Finset.Icc 1 (2 * N₀ / mt.2)).biUnion (fun r' =>
      ((Finset.Icc 1 (2 * M / mt.1)).filter (fun g =>
        a ≤ g ∧ a ∣ H - g * (mt.1 * r' * mt.2) ∧ g * (mt.1 * r' * mt.2) ≤ H ∧
        Nat.Coprime (mt.1 * r' * mt.2) a)).image (fun g => ((g, mt.1), (r', mt.2))))))
  let Box2 := ((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * N₀))).biUnion (fun gt =>
    ((Finset.Icc 1 (2 * N₀ / gt.2)).biUnion (fun r' =>
      ((Finset.Icc 1 (2 * M / gt.1)).filter (fun m' =>
        a ≤ m' ∧ a ∣ H - m' * (gt.1 * r' * gt.2) ∧ m' * (gt.1 * r' * gt.2) ≤ H ∧
        Nat.Coprime (gt.1 * r' * gt.2) a)).image (fun m' => ((gt.1, m'), (r', gt.2))))))
  have hQuad_inj : Set.InjOn phi (Quad : Set _) := by
    intro x hx y hy hxy
    rcases Finset.mem_filter.mp hx with ⟨hmx, hprodx, _⟩
    rcases Finset.mem_filter.mp hy with ⟨hmy, hprody, _⟩
    rcases Finset.mem_product.mp hmx with ⟨hmx1, hmx2⟩
    rcases Finset.mem_product.mp hmy with ⟨hmy1, hmy2⟩
    have hx1_pos : 0 < x.1.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmx1).1).1.le)
    have hy1_pos : 0 < y.1.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmy1).1).1.le)
    have hx2_pos : 0 < x.2.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmx2).1).1.le)
    have hy2_pos : 0 < y.2.1 := lt_of_lt_of_le (by omega : 0 < M) (le_trans hM1 (Finset.mem_Ioc.mp (Finset.mem_product.mp hmy2).1).1.le)
    -- Direct coordinate recovery using positive x.2.1 and y.2.1
    have hrec_x : x = (((phi x).1.1 * (phi x).1.2, (phi x).2.1 * (phi x).2.2),
        ((phi x).1.1 * (phi x).2.1, (phi x).1.2 * (phi x).2.2)) := by
      dsimp only [phi]
      set g := Nat.gcd x.1.1 x.2.1
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hx1_pos
      have hgm : g * (x.1.1 / g) = x.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgr : g * (x.2.1 / g) = x.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hr_pos : 0 < x.2.1 / g := Nat.div_pos (Nat.le_of_dvd hx2_pos (Nat.gcd_dvd_right _ _)) hg_pos
      have hcop : Nat.Coprime (x.1.1 / g) (x.2.1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul : (x.1.1 / g) * x.1.2 = (x.2.1 / g) * x.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * ((x.1.1 / g) * x.1.2) = x.1.1 * x.1.2 := by rw [← mul_assoc, hgm]
          _ = x.2.1 * x.2.2 := hprodx
          _ = g * ((x.2.1 / g) * x.2.2) := by rw [← mul_assoc, hgr]
      have hn_eq : (x.2.1 / g) * (x.1.2 / (x.2.1 / g)) = x.1.2 :=
        Nat.mul_div_cancel' (hcop.symm.dvd_of_dvd_mul_left ⟨x.2.2, hmul⟩)
      have hs_eq : (x.1.1 / g) * (x.1.2 / (x.2.1 / g)) = x.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hr_pos
        calc (x.2.1 / g) * ((x.1.1 / g) * (x.1.2 / (x.2.1 / g)))
            = (x.1.1 / g) * ((x.2.1 / g) * (x.1.2 / (x.2.1 / g))) := by ring
          _ = (x.1.1 / g) * x.1.2 := by rw [hn_eq]
          _ = (x.2.1 / g) * x.2.2 := hmul
      ext <;> simp [hgm, hgr, hn_eq, hs_eq]
    have hrec_y : y = (((phi y).1.1 * (phi y).1.2, (phi y).2.1 * (phi y).2.2),
        ((phi y).1.1 * (phi y).2.1, (phi y).1.2 * (phi y).2.2)) := by
      dsimp only [phi]
      set g := Nat.gcd y.1.1 y.2.1
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hy1_pos
      have hgm : g * (y.1.1 / g) = y.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgr : g * (y.2.1 / g) = y.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hr_pos : 0 < y.2.1 / g := Nat.div_pos (Nat.le_of_dvd hy2_pos (Nat.gcd_dvd_right _ _)) hg_pos
      have hcop : Nat.Coprime (y.1.1 / g) (y.2.1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul : (y.1.1 / g) * y.1.2 = (y.2.1 / g) * y.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * ((y.1.1 / g) * y.1.2) = y.1.1 * y.1.2 := by rw [← mul_assoc, hgm]
          _ = y.2.1 * y.2.2 := hprody
          _ = g * ((y.2.1 / g) * y.2.2) := by rw [← mul_assoc, hgr]
      have hn_eq : (y.2.1 / g) * (y.1.2 / (y.2.1 / g)) = y.1.2 :=
        Nat.mul_div_cancel' (hcop.symm.dvd_of_dvd_mul_left ⟨y.2.2, hmul⟩)
      have hs_eq : (y.1.1 / g) * (y.1.2 / (y.2.1 / g)) = y.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left hr_pos
        calc (y.2.1 / g) * ((y.1.1 / g) * (y.1.2 / (y.2.1 / g)))
            = (y.1.1 / g) * ((y.2.1 / g) * (y.1.2 / (y.2.1 / g))) := by ring
          _ = (y.1.1 / g) * y.1.2 := by rw [hn_eq]
          _ = (y.2.1 / g) * y.2.2 := hmul
      ext <;> simp [hgm, hgr, hn_eq, hs_eq]
    rw [hrec_x, hrec_y, hxy]
  have hQuad_sub : Quad.image phi ⊆ Box1 ∪ Box2 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hmx, hprodx, ha_dvd⟩
    rcases Finset.mem_product.mp hmx with ⟨hmx1, hmx2⟩
    rcases Finset.mem_product.mp hmx1 with ⟨hm, hn⟩
    rcases Finset.mem_product.mp hmx2 with ⟨hr, _⟩
    have hm1 : M < x.1.1 := lt_of_le_of_lt hM1 (Finset.mem_Ioc.mp hm).1
    have hm2 : x.1.1 ≤ 2 * M := le_trans (Finset.mem_Ioc.mp hm).2 hM2
    have hr1 : M < x.2.1 := lt_of_le_of_lt hM1 (Finset.mem_Ioc.mp hr).1
    have hn2 : x.1.2 ≤ 2 * N₀ := le_trans (Finset.mem_Ioc.mp hn).2 hN2
    have hmn_lt : x.1.1 * x.1.2 < H :=
      lt_of_le_of_lt (Nat.mul_le_mul (Finset.mem_Ioc.mp hm).2 (Finset.mem_Ioc.mp hn).2) hMN
    set g := Nat.gcd x.1.1 x.2.1
    set m' := x.1.1 / g
    set r' := x.2.1 / g
    set t := x.1.2 / r'
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgm : g * m' = x.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgr : g * r' = x.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
    have hr'_pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
    have hcop_mr : Nat.Coprime m' r' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul : m' * x.1.2 = r' * x.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (m' * x.1.2) = x.1.1 * x.1.2 := by rw [← mul_assoc, hgm]
        _ = x.2.1 * x.2.2 := hprodx
        _ = g * (r' * x.2.2) := by rw [← mul_assoc, hgr]
    have hrt : r' * t = x.1.2 := Nat.mul_div_cancel' (hcop_mr.symm.dvd_of_dvd_mul_left ⟨x.2.2, hmul⟩)
    have ht_pos : 0 < t := by
      have hn_pos : 0 < x.1.2 := lt_of_le_of_lt (Nat.zero_le N₁) (Finset.mem_Ioc.mp hn).1
      refine Nat.pos_of_ne_zero fun ht0 => ?_
      rw [ht0, mul_zero] at hrt
      exact hn_pos.ne' hrt.symm
    have hprod_eq : g * (m' * r' * t) = x.1.1 * x.1.2 := by
      calc g * (m' * r' * t) = (g * m') * (r' * t) := by ring
        _ = x.1.1 * x.1.2 := by rw [hgm, hrt]
    have hcop_all : Nat.Coprime (x.1.1 * x.1.2) a := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (x.1.1 * x.1.2) a ∣ a := Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd (x.1.1 * x.1.2) a ∣ x.1.1 * x.1.2 := Nat.gcd_dvd_left _ _
      have hd3 : Nat.gcd (x.1.1 * x.1.2) a ∣ H - x.1.1 * x.1.2 := dvd_trans hd1 ha_dvd
      have hdH : Nat.gcd (x.1.1 * x.1.2) a ∣ H := by
        have hsum := Nat.dvd_add hd3 hd2
        rwa [Nat.sub_add_cancel hmn_lt.le] at hsum
      have hd_cop : Nat.gcd (x.1.1 * x.1.2) a ∣ Nat.gcd a H := Nat.dvd_gcd hd1 hdH
      rw [hcopH.gcd_eq_one] at hd_cop
      exact Nat.dvd_one.mp hd_cop
    have hgm_ge : a ≤ g ∨ a ≤ m' := by
      by_contra hboth
      push Not at hboth
      have : g * m' ≤ a * a := Nat.mul_le_mul hboth.1.le hboth.2.le
      omega
    rcases hgm_ge with hg_ge | hm'_ge
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(m', t), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm'_pos, le_trans (Nat.div_le_self _ _) hm2⟩,
         Finset.mem_Icc.mpr ⟨ht_pos, le_trans (Nat.div_le_self _ _) hn2⟩⟩, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨r', Finset.mem_Icc.mpr ⟨hr'_pos,
        (Nat.le_div_iff_mul_le ht_pos).mpr (by rw [hrt]; exact hn2)⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos,
        (Nat.le_div_iff_mul_le hm'_pos).mpr (by rw [hgm]; exact hm2)⟩, hg_ge,
        by rwa [hprod_eq], by rw [hprod_eq]; exact hmn_lt.le, ?_⟩, rfl⟩
      rw [← hprod_eq] at hcop_all
      exact (Nat.coprime_mul_iff_left.mp hcop_all).2
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(g, t), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hg_pos, le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hm2⟩,
         Finset.mem_Icc.mpr ⟨ht_pos, le_trans (Nat.div_le_self _ _) hn2⟩⟩, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨r', Finset.mem_Icc.mpr ⟨hr'_pos,
        (Nat.le_div_iff_mul_le ht_pos).mpr (by rw [hrt]; exact hn2)⟩, ?_⟩
      have hprod_eq2 : m' * (g * r' * t) = x.1.1 * x.1.2 := by
        calc m' * (g * r' * t) = (g * m') * (r' * t) := by ring
          _ = x.1.1 * x.1.2 := by rw [hgm, hrt]
      refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos,
        (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm, hgm]; exact hm2)⟩, hm'_ge,
        by rwa [hprod_eq2], by rw [hprod_eq2]; exact hmn_lt.le, ?_⟩, rfl⟩
      rw [← hprod_eq2] at hcop_all
      exact (Nat.coprime_mul_iff_left.mp hcop_all).2
  -- Bound Box1.card and Box2.card identically
  have hbox_bd : ∀ (Box : Finset ((ℕ × ℕ) × (ℕ × ℕ))),
      (∀ (x : ℕ) (t : ℕ) (r' : ℕ), True) →
      (Box1.card : ℝ) ≤ 8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) ∧
      (Box2.card : ℝ) ≤ 8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
    intro _ _
    have hmain : ∀ (mk : ℕ → ℕ → ℕ → ℕ → ((ℕ × ℕ) × (ℕ × ℕ))),
        (((Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀)).biUnion (fun pt =>
          (Finset.Icc 1 (2 * N₀ / pt.2)).biUnion (fun r' =>
            ((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
              a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
              Nat.Coprime (pt.1 * r' * pt.2) a)).image (fun z => mk pt.1 pt.2 r' z)))).card : ℝ) ≤
          8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
      intro mk
      let B_mk := (Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀)).biUnion (fun pt =>
          (Finset.Icc 1 (2 * N₀ / pt.2)).biUnion (fun r' =>
            ((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
              a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
              Nat.Coprime (pt.1 * r' * pt.2) a)).image (fun z => mk pt.1 pt.2 r' z)))
      have hcard_le :
          B_mk.card ≤
            ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
              ∑ r' ∈ Finset.Icc 1 (2 * N₀ / pt.2),
                ((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                  a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                  Nat.Coprime (pt.1 * r' * pt.2) a)).card := by
        dsimp only [B_mk]
        calc
          _ ≤ ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀), _ := Finset.card_biUnion_le
          _ ≤ ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
                ∑ r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), _ :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
      have hcast : (B_mk.card : ℝ) ≤
          ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
            ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), (4 * (M : ℝ) / ((pt.1 : ℝ) * (a : ℝ))) := by
        calc
          (B_mk.card : ℝ) ≤ ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
              ∑ r' ∈ Finset.Icc 1 (2 * N₀ / pt.2),
                (((Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                  a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                  Nat.Coprime (pt.1 * r' * pt.2) a)).card : ℝ) := by exact_mod_cast hcard_le
          _ ≤ _ := by
              refine Finset.sum_le_sum fun pt hpt => Finset.sum_le_sum fun r' _ => ?_
              have hp1 : 1 ≤ pt.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpt).1).1
              have hp1_pos : (0 : ℝ) < (pt.1 : ℝ) := by exact_mod_cast hp1
              by_cases hXa : a ≤ 2 * M / pt.1
              · by_cases hcop : Nat.Coprime (pt.1 * r' * pt.2) a
                · have hsub : (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                      a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                      Nat.Coprime (pt.1 * r' * pt.2) a) ⊆
                    (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                      a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H) :=
                    fun z hz => by
                      rcases Finset.mem_filter.mp hz with ⟨hI, _, h2, h3, _⟩
                      exact Finset.mem_filter.mpr ⟨hI, h2, h3⟩
                  have hc := (Finset.card_le_card hsub).trans (card_linear_congr_Icc_le ha hXa hcop)
                  have hdiv1 : ((2 * (2 * M / pt.1) / a : ℕ) : ℝ) ≤ (4 * (M : ℝ)) / ((pt.1 : ℝ) * (a : ℝ)) := by
                    have h1 : (2 * (2 * M / pt.1) / a : ℕ) * a ≤ 2 * (2 * M / pt.1) :=
                      Nat.div_mul_le_self _ _
                    have h2 : (2 * M / pt.1) * pt.1 ≤ 2 * M := Nat.div_mul_le_self _ _
                    have h1r : ((2 * (2 * M / pt.1) / a : ℕ) : ℝ) * (a : ℝ) ≤ 2 * ((2 * M / pt.1 : ℕ) : ℝ) := by
                      exact_mod_cast h1
                    have h2r : ((2 * M / pt.1 : ℕ) : ℝ) * (pt.1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2
                    rw [le_div_iff₀ (mul_pos hp1_pos ha_pos)]
                    nlinarith
                  exact le_trans (by exact_mod_cast hc) hdiv1
                · have hemp : (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                      a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                      Nat.Coprime (pt.1 * r' * pt.2) a) = ∅ := by
                    ext z; simp [hcop]
                  rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
              · have hemp : (Finset.Icc 1 (2 * M / pt.1)).filter (fun z =>
                    a ≤ z ∧ a ∣ H - z * (pt.1 * r' * pt.2) ∧ z * (pt.1 * r' * pt.2) ≤ H ∧
                    Nat.Coprime (pt.1 * r' * pt.2) a) = ∅ := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
                  omega
                rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      have hsum_eval :
          ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
            ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), (4 * (M : ℝ) / ((pt.1 : ℝ) * (a : ℝ))) ≤
            8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by
        have hstep1 :
            ∑ pt ∈ Finset.Icc 1 (2 * M) ×ˢ Finset.Icc 1 (2 * N₀),
              ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / pt.2), (4 * (M : ℝ) / ((pt.1 : ℝ) * (a : ℝ))) ≤
              (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) := by
          rw [Finset.sum_product]
          have hinner : ∀ p ∈ Finset.Icc 1 (2 * M),
              ∑ t ∈ Finset.Icc 1 (2 * N₀),
                ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / t), (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ))) ≤
                (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) *
                  ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) := by
            intro p hp
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
            have hdiv : ((2 * N₀ / t : ℕ) : ℝ) ≤ (2 * (N₀ : ℝ)) / (t : ℝ) := by
              rw [le_div_iff₀ ht_pos]
              exact_mod_cast Nat.div_mul_le_self (2 * N₀) t
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            calc
              ((2 * N₀ / t : ℕ) : ℝ) * (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ)))
                  ≤ ((2 * (N₀ : ℝ)) / (t : ℝ)) * (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ))) :=
                    mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (t : ℝ)) := by
                    ring
          calc
            ∑ p ∈ Finset.Icc 1 (2 * M), ∑ t ∈ Finset.Icc 1 (2 * N₀),
                ∑ _r' ∈ Finset.Icc 1 (2 * N₀ / t), (4 * (M : ℝ) / ((p : ℝ) * (a : ℝ)))
                ≤ ∑ p ∈ Finset.Icc 1 (2 * M),
                    (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * ((1 : ℝ) / (p : ℝ)) *
                      ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) := Finset.sum_le_sum hinner
            _ = (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                  (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                  (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hM_le_H : 2 * M ≤ 2 * H := by
          have h1 : M * 1 ≤ M₂ * N₂ := Nat.mul_le_mul (le_trans hM1 hM12) (le_trans hN₀ (le_trans hN01 hN12))
          omega
        have hN_le_H : 2 * N₀ ≤ 2 * H := by
          have h1 : 1 * N₀ ≤ M₂ * N₂ := Nat.mul_le_mul (le_trans hM (le_trans hM1 hM12)) (le_trans hN01 hN12)
          omega
        have hharm1 : ∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ) ≤ Real.log (2 * (H : ℝ)) + 1 := by
          refine (harmonic_le_log_add_one (2 * M)).trans ?_
          have hmax : max ((2 * M : ℕ) : ℝ) 1 ≤ 2 * (H : ℝ) := by
            rw [max_le_iff]
            exact ⟨by exact_mod_cast hM_le_H, by exact_mod_cast (by omega : 1 ≤ 2 * H)⟩
          linarith [Real.log_le_log (by positivity) hmax]
        have hharm2 : ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) ≤ Real.log (2 * (H : ℝ)) + 1 := by
          refine (harmonic_le_log_add_one (2 * N₀)).trans ?_
          have hmax : max ((2 * N₀ : ℕ) : ℝ) 1 ≤ 2 * (H : ℝ) := by
            rw [max_le_iff]
            exact ⟨by exact_mod_cast hN_le_H, by exact_mod_cast (by omega : 1 ≤ 2 * H)⟩
          linarith [Real.log_le_log (by positivity) hmax]
        have hnn1 : 0 ≤ ∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hnn2 : 0 ≤ ∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hlog_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
          have : (1 : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * H)
          linarith [Real.log_nonneg this]
        calc
          _ ≤ (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) := hstep1
          _ ≤ (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) * (Real.log (2 * (H : ℝ)) + 1) *
                (Real.log (2 * (H : ℝ)) + 1) := by
                have hprod : (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                    (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ)) ≤
                    (Real.log (2 * (H : ℝ)) + 1) * (Real.log (2 * (H : ℝ)) + 1) :=
                  mul_le_mul hharm1 hharm2 hnn2 hlog_nn
                have h8 : 0 ≤ 8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ) := by positivity
                calc
                  (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                      (∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                      (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ))
                      = (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                          ((∑ p ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (p : ℝ)) *
                           (∑ t ∈ Finset.Icc 1 (2 * N₀), (1 : ℝ) / (t : ℝ))) := by ring
                  _ ≤ (8 * (M : ℝ) * (N₀ : ℝ) / (a : ℝ)) *
                        ((Real.log (2 * (H : ℝ)) + 1) * (Real.log (2 * (H : ℝ)) + 1)) :=
                      mul_le_mul_of_nonneg_left hprod h8
                  _ = _ := by ring
          _ = 8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by ring
      exact hcast.trans hsum_eval
    exact ⟨hmain (fun m' t r' g => ((g, m'), (r', t))),
           hmain (fun g t r' m' => ((g, m'), (r', t)))⟩
  have hQ_le : (Quad.card : ℝ) ≤ (Box1.card : ℝ) + (Box2.card : ℝ) := by
    have h1 : Quad.card ≤ Box1.card + Box2.card := by
      calc Quad.card = (Quad.image phi).card := (Finset.card_image_of_injOn hQuad_inj).symm
        _ ≤ (Box1 ∪ Box2).card := Finset.card_le_card hQuad_sub
        _ ≤ Box1.card + Box2.card := Finset.card_union_le _ _
    exact_mod_cast h1
  have hbb := hbox_bd Box1 (fun _ _ _ => trivial)
  have hsum16 :
      8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) +
        8 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) =
      16 * (M : ℝ) * (N₀ : ℝ) * (Real.log (2 * (H : ℝ)) + 1) ^ 2 / (a : ℝ) := by ring
  linarith [hbb.1, hbb.2, hexpand, hQ_le, hsum16]

open Classical in
lemma major_congr_count_le {H M N₀ M₁ M₂ N₁ N₂ a b p : ℕ}
    (_hH : 4 ≤ H) (hM2 : M₂ ≤ 2 * M) (hN2 : N₂ ≤ 2 * N₀) (hMN : M₂ * N₂ < H)
    (haH : Nat.Coprime a H) (hbH : Nat.Coprime b H) (hp : 1 ≤ p) :
    let I_M := Finset.Ioc M₁ M₂
    let I_N := Finset.Ioc N₁ N₂
    ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
      (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
      p ∣ x.2.1 * x.2.2)).card : ℝ) ≤
      4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
        (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
  intro I_M I_N
  set X : ℕ := M₂ * N₂
  have hXH : X ≤ H := hMN.le
  have hX_le : (X : ℝ) ≤ 4 * ((M : ℝ) * (N₀ : ℝ)) := by
    have : M₂ * N₂ ≤ 4 * (M * N₀) := by
      calc M₂ * N₂ ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hM2 hN2
        _ = 4 * (M * N₀) := by ring
    exact_mod_cast this
  -- Group pairs (m, n, r, s) by (k₀, l₀) = (m*n, r*s) ∈ (Icc 1 X)^2
  -- Notice: for fixed k₀ ∈ Icc 1 X, l₀ ∈ Icc 1 X is UNIQUELY determined by H ∣ (b*k₀ - a*l₀) because l₀ < H and gcd(a,H)=1!
  -- And for fixed l₀ ∈ Icc 1 X, k₀ ∈ Icc 1 X is UNIQUELY determined because k₀ < H and gcd(b,H)=1!
  have huniq_l : ∀ k₀ l₁ l₂ : ℕ, l₁ < H → l₂ < H →
      (H : ℤ) ∣ (b : ℤ) * k₀ - (a : ℤ) * l₁ →
      (H : ℤ) ∣ (b : ℤ) * k₀ - (a : ℤ) * l₂ → l₁ = l₂ := by
    intro k₀ l₁ l₂ hl1 hl2 h1 h2
    have hdiff : (H : ℤ) ∣ (a : ℤ) * ((l₂ : ℤ) - (l₁ : ℤ)) := by
      have hsub := dvd_sub h1 h2
      convert hsub using 1; ring
    have hcop_z : IsCoprime (H : ℤ) (a : ℤ) := haH.symm.isCoprime
    have hdvd : (H : ℤ) ∣ (l₂ : ℤ) - (l₁ : ℤ) := hcop_z.dvd_of_dvd_mul_left hdiff
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · exfalso; have : q ≤ -1 := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
      · rfl
      · exfalso; have : 1 ≤ q := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
    subst hq0; omega
  have huniq_k : ∀ l₀ k₁ k₂ : ℕ, k₁ < H → k₂ < H →
      (H : ℤ) ∣ (b : ℤ) * k₁ - (a : ℤ) * l₀ →
      (H : ℤ) ∣ (b : ℤ) * k₂ - (a : ℤ) * l₀ → k₁ = k₂ := by
    intro l₀ k₁ k₂ hk1 hk2 h1 h2
    have hdiff : (H : ℤ) ∣ (b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have hsub := dvd_sub h1 h2
      convert hsub using 1; ring
    have hcop_z : IsCoprime (H : ℤ) (b : ℤ) := hbH.symm.isCoprime
    have hdvd : (H : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := hcop_z.dvd_of_dvd_mul_left hdiff
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · exfalso; have : q ≤ -1 := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
      · rfl
      · exfalso; have : 1 ≤ q := by omega
        nlinarith [show (H : ℤ) ≥ 4 by omega]
    subst hq0; omega
  -- Count pairs (m, n) ∈ I_M × I_N with m * n = u is ≤ u.divisors.card
  have hfib_card : ∀ u : ℕ, 1 ≤ u →
      ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = u)).card ≤ u.divisors.card := by
    intro u hu
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro mn hmn
      rcases Finset.mem_filter.mp hmn with ⟨_, heq⟩
      exact Nat.mem_divisors.mpr ⟨⟨mn.2, heq.symm⟩, by omega⟩
    · intro x hx y hy hfst
      have hx_eq := (Finset.mem_filter.mp hx).2
      have hy_eq := (Finset.mem_filter.mp hy).2
      have hx1_pos : 0 < x.1 := by
        by_contra h0; have : x.1 = 0 := by omega
        rw [this, zero_mul] at hx_eq; omega
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx_eq.trans (by rw [hfst]; exact hy_eq.symm))
      exact Prod.ext hfst h2
  let Pairs := ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
    (fun kl => (H : ℤ) ∣ (b : ℤ) * kl.1 - (a : ℤ) * kl.2 ∧ p ∣ kl.2)
  have hcard_le_pairs :
      ((((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
        (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
        p ∣ x.2.1 * x.2.2)).card : ℝ) ≤
        ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) := by
    have hnat :
        (((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).card ≤
          ∑ kl ∈ Pairs, kl.1.divisors.card * kl.2.divisors.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2))
        (t := Pairs)
        (f := fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2))
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hmem, hdvd, hp_dvd⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          rcases Finset.mem_product.mp h1 with ⟨hm, hn⟩
          rcases Finset.mem_product.mp h2 with ⟨hr, hs⟩
          have hm1 : 1 ≤ x.1.1 := by have := (Finset.mem_Ioc.mp hm).1; omega
          have hn1 : 1 ≤ x.1.2 := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hr1 : 1 ≤ x.2.1 := by have := (Finset.mem_Ioc.mp hr).1; omega
          have hs1 : 1 ≤ x.2.2 := by have := (Finset.mem_Ioc.mp hs).1; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1,
            Nat.mul_le_mul (Finset.mem_Ioc.mp hm).2 (Finset.mem_Ioc.mp hn).2⟩,
            Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hs1,
            Nat.mul_le_mul (Finset.mem_Ioc.mp hr).2 (Finset.mem_Ioc.mp hs).2⟩⟩, ?_, hp_dvd⟩
          convert hdvd using 1; push_cast; ring)
      rw [hfib]
      refine Finset.sum_le_sum fun kl hkl => ?_
      have hk1 : 1 ≤ kl.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1).1
      have hl1 : 1 ≤ kl.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2).1
      have hsub : (((I_M ×ˢ I_N) ×ˢ (I_M ×ˢ I_N)).filter (fun x =>
          (H : ℤ) ∣ (b : ℤ) * x.1.1 * x.1.2 - (a : ℤ) * x.2.1 * x.2.2 ∧
          p ∣ x.2.1 * x.2.2)).filter (fun x => (x.1.1 * x.1.2, x.2.1 * x.2.2) = kl) ⊆
        ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)) ×ˢ
          ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2)) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx1, heq⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hx1).1 with ⟨h1, h2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, congrArg Prod.fst heq⟩,
          Finset.mem_filter.mpr ⟨h2, congrArg Prod.snd heq⟩⟩
      calc _ ≤ (((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)) ×ˢ
              ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2))).card := Finset.card_le_card hsub
        _ = ((I_M ×ˢ I_N).filter (fun mn => mn.1 * mn.2 = kl.1)).card *
              ((I_M ×ˢ I_N).filter (fun rs => rs.1 * rs.2 = kl.2)).card := Finset.card_product _ _
        _ ≤ kl.1.divisors.card * kl.2.divisors.card :=
              Nat.mul_le_mul (hfib_card kl.1 hk1) (hfib_card kl.2 hl1)
    exact_mod_cast hnat
  -- Apply Cauchy–Schwarz on Pairs!
  have hcs :
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2 ≤
        (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2) *
          (∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Pairs (fun kl => (kl.1.divisors.card : ℝ)) (fun kl => (kl.2.divisors.card : ℝ))
  -- Projection kl ↦ kl.1 is injective on Pairs!
  have hinj1 : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (Pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy hfst
    have hxm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hym := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    have hl1 : x.2 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hxm.2).2 hMN
    have hl2 : y.2 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hym.2).2 hMN
    have hd1 := (Finset.mem_filter.mp hx).2.1
    have hd2 := (Finset.mem_filter.mp hy).2.1
    rw [← hfst] at hd2
    exact Prod.ext hfst (huniq_l x.1 x.2 y.2 hl1 hl2 hd1 hd2)
  have hinj2 : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (Pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy hsnd
    have hxm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hym := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    have hk1 : x.1 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hxm.1).2 hMN
    have hk2 : y.1 < H := lt_of_le_of_lt (Finset.mem_Icc.mp hym.1).2 hMN
    have hd1 := (Finset.mem_filter.mp hx).2.1
    have hd2 := (Finset.mem_filter.mp hy).2.1
    rw [← hsnd] at hd2
    exact Prod.ext (huniq_k x.2 x.1 y.1 hk1 hk2 hd1 hd2) hsnd
  have hsum1 : ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2 ≤
      (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
    have hsub1 : Pairs.image Prod.fst ⊆ Finset.Icc 1 X := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨kl, hkl, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).1
    calc
      ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2
          = ∑ k ∈ Pairs.image Prod.fst, (k.divisors.card : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun k : ℕ => (k.divisors.card : ℝ) ^ 2) hinj1).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 X, (k.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity
      _ ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := sum_tau_sq_le X
      _ ≤ (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
            have hlogX : Real.log (max (X : ℝ) 1) ≤ Real.log (max (H : ℝ) 1) :=
              Real.log_le_log (by positivity) (max_le_max_right 1 (by exact_mod_cast hXH))
            have hnnX : 0 ≤ Real.log (max (X : ℝ) 1) + 1 := by
              linarith [Real.log_nonneg (le_max_right (X : ℝ) 1)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hnnX (by linarith) 4) (Nat.cast_nonneg X)
  have hsum2 : ∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2 ≤
      ((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by
    have hsub2 : Pairs.image (fun kl => kl.2 / p) ⊆ Finset.Icc 1 (X / p) := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨kl, hkl, rfl⟩
      have hlI := (Finset.mem_product.mp (Finset.mem_filter.mp hkl).1).2
      have hpd := (Finset.mem_filter.mp hkl).2.2
      have hl1 : 1 ≤ kl.2 := (Finset.mem_Icc.mp hlI).1
      have hlX : kl.2 ≤ X := (Finset.mem_Icc.mp hlI).2
      have hu1 : 1 ≤ kl.2 / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp
      exact Finset.mem_Icc.mpr ⟨hu1, Nat.div_le_div_right hlX⟩
    have hinj2' : Set.InjOn (fun kl : ℕ × ℕ => kl.2 / p) (Pairs : Set (ℕ × ℕ)) := by
      intro x hx y hy hdiv
      dsimp only at hdiv
      have hx_dvd := (Finset.mem_filter.mp hx).2.2
      have hy_dvd := (Finset.mem_filter.mp hy).2.2
      have hsnd : x.2 = y.2 := by
        calc x.2 = p * (x.2 / p) := (Nat.mul_div_cancel' hx_dvd).symm
          _ = p * (y.2 / p) := by rw [hdiv]
          _ = y.2 := Nat.mul_div_cancel' hy_dvd
      exact hinj2 hx hy hsnd
    have hXp_le : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))]
      exact_mod_cast Nat.div_mul_le_self X p
    have hlogXp : Real.log (max ((X / p : ℕ) : ℝ) 1) ≤ Real.log (max (H : ℝ) 1) :=
      Real.log_le_log (by positivity)
        (max_le_max_right 1 (by exact_mod_cast (Nat.div_le_self X p).trans hXH))
    have hnnXp : 0 ≤ Real.log (max ((X / p : ℕ) : ℝ) 1) + 1 := by
      linarith [Real.log_nonneg (le_max_right ((X / p : ℕ) : ℝ) 1)]
    have hnnH : 0 ≤ Real.log (max (H : ℝ) 1) + 1 := by
      linarith [Real.log_nonneg (le_max_right (H : ℝ) 1)]
    calc
      ∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2
          ≤ ∑ kl ∈ Pairs, ((p.divisors.card : ℝ) ^ 2) * (((kl.2 / p).divisors.card : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun kl hkl => ?_
            have hpd := (Finset.mem_filter.mp hkl).2.2
            have hmul : kl.2.divisors.card ≤ p.divisors.card * (kl.2 / p).divisors.card := by
              conv_lhs => rw [← Nat.mul_div_cancel' hpd]
              exact card_divisors_mul_le p (kl.2 / p)
            have hmulr : (kl.2.divisors.card : ℝ) ≤ (p.divisors.card : ℝ) * ((kl.2 / p).divisors.card : ℝ) := by
              exact_mod_cast hmul
            calc (kl.2.divisors.card : ℝ) ^ 2
                ≤ ((p.divisors.card : ℝ) * ((kl.2 / p).divisors.card : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hmulr 2
              _ = (p.divisors.card : ℝ) ^ 2 * ((kl.2 / p).divisors.card : ℝ) ^ 2 := mul_pow _ _ 2
      _ = (p.divisors.card : ℝ) ^ 2 * ∑ kl ∈ Pairs, ((kl.2 / p).divisors.card : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (p.divisors.card : ℝ) ^ 2 * ∑ u ∈ Pairs.image (fun kl => kl.2 / p), (u.divisors.card : ℝ) ^ 2 := by
            rw [Finset.sum_image (f := fun u : ℕ => (u.divisors.card : ℝ) ^ 2) hinj2']
      _ ≤ (p.divisors.card : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 (X / p), (u.divisors.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ (p.divisors.card : ℝ) ^ 2 * (((X / p : ℕ) : ℝ) * (Real.log (max ((X / p : ℕ) : ℝ) 1) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left (sum_tau_sq_le (X / p)) (sq_nonneg _)
      _ ≤ (p.divisors.card : ℝ) ^ 2 * (((X : ℝ) / (p : ℝ)) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hXp_le (pow_le_pow_left₀ hnnXp (by linarith) 4)
                (pow_nonneg hnnXp 4) (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg p)))
              (sq_nonneg _)
      _ = ((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by ring
  have hlogH_nn : 0 ≤ Real.log (max (H : ℝ) 1) + 1 := by
    linarith [Real.log_nonneg (le_max_right (H : ℝ) 1)]
  set B_rhs : ℝ := (X : ℝ) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
    (Real.log (max (H : ℝ) 1) + 1) ^ 4
  have hB_nn : 0 ≤ B_rhs :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
      (pow_nonneg hlogH_nn 4)
  have hsq_bd :
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2 ≤ B_rhs ^ 2 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
    calc
      (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ)) ^ 2
          ≤ (∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) ^ 2) *
              (∑ kl ∈ Pairs, (kl.2.divisors.card : ℝ) ^ 2) := hcs
      _ ≤ ((X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) *
            (((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * (X : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) :=
            mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg hlogH_nn 4))
      _ = B_rhs ^ 2 := by
            simp only [B_rhs, mul_pow, div_pow, hsqrt_sq]; ring
  have hsqrt_out :
      ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) ≤ B_rhs := by
    have hsum_nn : 0 ≤ ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hsq_bd, hB_nn, hsum_nn]
  have hfac_nn : 0 ≤ (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hlogH_nn 4)
  calc
    _ ≤ ∑ kl ∈ Pairs, (kl.1.divisors.card : ℝ) * (kl.2.divisors.card : ℝ) := hcard_le_pairs
    _ ≤ B_rhs := hsqrt_out
    _ = (X : ℝ) * ((p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) := by
          simp only [B_rhs]; ring
    _ ≤ (4 * ((M : ℝ) * (N₀ : ℝ))) *
          ((p.divisors.card : ℝ) / Real.sqrt (p : ℝ) * (Real.log (max (H : ℝ) 1) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_right hX_le hfac_nn
    _ = 4 * ((M : ℝ) * (N₀ : ℝ)) * (p.divisors.card : ℝ) / Real.sqrt (p : ℝ) *
          (Real.log (max (H : ℝ) 1) + 1) ^ 4 := by ring

/-! ## 4. H-adic Block-Diagonal Spectral Hölder & Deterministic Fiber Bound (Lemma 6.2 / 9.5) -/

section SpectralHolder

variable {ι : Type*} [DecidableEq ι]

def matPow (S : Finset ι) (K : ι → ι → ℂ) : ℕ → ι → ι → ℂ
  | 0 => fun u u' => if u = u' then 1 else 0
  | n + 1 => fun u u' => ∑ w ∈ S, K u w * matPow S K n w u'

lemma matPow_eq_natRec (S : Finset ι) (K : ι → ι → ℂ) (m : ℕ) :
    matPow S K m =
      Nat.rec (fun u u' => if u = u' then (1 : ℂ) else 0)
        (fun _ prev u u' => ∑ w ∈ S, K u w * prev w u') m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    ext u u'
    simp only [matPow, ih]

lemma matPow_add (S : Finset ι) (K : ι → ι → ℂ) (m n : ℕ) {u : ι} (hu : u ∈ S) (u' : ι) :
    matPow S K (m + n) u u' = ∑ w ∈ S, matPow S K m u w * matPow S K n w u' := by
  induction m generalizing u with
  | zero =>
    simp only [zero_add, matPow, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq S u (fun w => matPow S K n w u')]
    simp only [hu, ↓reduceIte]
  | succ r ih =>
    rw [Nat.succ_add]
    simp only [matPow]
    calc
      ∑ w ∈ S, K u w * matPow S K (r + n) w u'
          = ∑ w ∈ S, K u w * ∑ z ∈ S, matPow S K r w z * matPow S K n z u' :=
            Finset.sum_congr rfl fun w hw => by rw [ih hw]
      _ = ∑ w ∈ S, ∑ z ∈ S, K u w * matPow S K r w z * matPow S K n z u' :=
            Finset.sum_congr rfl fun w _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z ∈ S, ∑ w ∈ S, K u w * matPow S K r w z * matPow S K n z u' := Finset.sum_comm
      _ = ∑ z ∈ S, (∑ w ∈ S, K u w * matPow S K r w z) * matPow S K n z u' :=
            Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm

lemma matPow_succ_right (S : Finset ι) (K : ι → ι → ℂ) (m : ℕ)
    {u u' : ι} (hu : u ∈ S) (hu' : u' ∈ S) :
    matPow S K (m + 1) u u' = ∑ w ∈ S, matPow S K m u w * K w u' := by
  rw [matPow_add S K m 1 hu u']
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  simp only [matPow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' S u' (fun z => K w z)]
  simp only [hu', ↓reduceIte]

lemma matPow_herm (S : Finset ι) (K : ι → ι → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (m : ℕ)
    {u u' : ι} (hu : u ∈ S) (hu' : u' ∈ S) :
    matPow S K m u' u = star (matPow S K m u u') := by
  induction m generalizing u u' with
  | zero =>
    simp only [matPow]
    by_cases h : u' = u
    · subst h; simp
    · have h' : u ≠ u' := Ne.symm h
      simp [h, h']
  | succ r ih =>
    rw [matPow_succ_right S K r hu' hu]
    simp only [matPow, star_sum, star_mul']
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ih hw hu', hK u hu w hw, mul_comm]

lemma hermitian_normSq_applyK_eq (S : Finset ι) (K : ι → ι → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (κ : ℝ) (r : ℕ) (f : ι → ℂ) :
    ((κ * ∑ w ∈ S, ‖∑ u' ∈ S, matPow S K r w u' * f u'‖ ^ 2 : ℝ) : ℂ) =
      (κ : ℂ) * ∑ u ∈ S, ∑ u' ∈ S, star (f u) * matPow S K (2 * r) u u' * f u' := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  calc
    ∑ w ∈ S, ((‖∑ u' ∈ S, matPow S K r w u' * f u'‖ ^ 2 : ℝ) : ℂ)
        = ∑ w ∈ S, star (∑ u ∈ S, matPow S K r w u * f u) *
            (∑ u' ∈ S, matPow S K r w u' * f u') :=
          Finset.sum_congr rfl fun w _ => hnorm _
    _ = ∑ w ∈ S, ∑ u ∈ S, ∑ u' ∈ S,
          star (f u) * (star (matPow S K r w u) * matPow S K r w u') * f u' := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [star_mul']
          ring
    _ = ∑ u ∈ S, ∑ w ∈ S, ∑ u' ∈ S,
          star (f u) * (matPow S K r u w * matPow S K r w u') * f u' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw =>
            Finset.sum_congr rfl fun u' _ => ?_
          rw [matPow_herm S K hK r hw hu]
    _ = ∑ u ∈ S, ∑ u' ∈ S, ∑ w ∈ S,
          star (f u) * (matPow S K r u w * matPow S K r w u') * f u' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u ∈ S, ∑ u' ∈ S, star (f u) * matPow S K (2 * r) u u' * f u' := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun u' _ => ?_
          rw [show 2 * r = r + r by omega, matPow_add S K r r hu u', Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq ι] in
lemma hermitian_cauchy_schwarz (S : Finset ι) (κ : ℝ) (hκ : 0 ≤ κ) (g h : ι → ℂ) :
    ‖(κ : ℂ) * ∑ u ∈ S, star (g u) * h u‖ ^ 2 ≤
      (κ * ∑ u ∈ S, ‖g u‖ ^ 2) * (κ * ∑ u ∈ S, ‖h u‖ ^ 2) := by
  have htri : ‖(κ : ℂ) * ∑ u ∈ S, star (g u) * h u‖ ≤ κ * ∑ u ∈ S, ‖g u‖ * ‖h u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    calc
      ‖∑ u ∈ S, star (g u) * h u‖ ≤ ∑ u ∈ S, ‖star (g u) * h u‖ := norm_sum_le _ _
      _ = ∑ u ∈ S, ‖g u‖ * ‖h u‖ := Finset.sum_congr rfl fun u _ => by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun u => ‖g u‖) (fun u => ‖h u‖)
  calc
    ‖(κ : ℂ) * ∑ u ∈ S, star (g u) * h u‖ ^ 2
        ≤ (κ * ∑ u ∈ S, ‖g u‖ * ‖h u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = κ ^ 2 * (∑ u ∈ S, ‖g u‖ * ‖h u‖) ^ 2 := mul_pow _ _ 2
    _ ≤ κ ^ 2 * ((∑ u ∈ S, ‖g u‖ ^ 2) * (∑ u ∈ S, ‖h u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg κ)
    _ = (κ * ∑ u ∈ S, ‖g u‖ ^ 2) * (κ * ∑ u ∈ S, ‖h u‖ ^ 2) := by ring

/-- Power-of-two spectral Hölder inequality for finite Hermitian matrices (10-line induction,
no eigenvalues or spectral measures needed). -/
lemma hermitian_spectral_holder_pow2 (S : Finset ι) (K : ι → ι → ℂ)
    (hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u')) (κ : ℝ) (hκ : 0 ≤ κ)
    (f : ι → ℂ) (m : ℕ) :
    let R := 2 ^ m
    let pair1 : ℂ := (κ : ℂ) * ∑ u ∈ S, ∑ u' ∈ S, star (f u) * K u u' * f u'
    let normSqF : ℝ := κ * ∑ u ∈ S, ‖f u‖ ^ 2
    let normSqKR : ℝ := κ * ∑ w ∈ S, ‖∑ u' ∈ S, matPow S K R w u' * f u'‖ ^ 2
    ‖pair1‖ ^ (2 * R) ≤ normSqF ^ (2 * R - 1) * normSqKR := by
  induction m with
  | zero =>
    intro R pair1 normSqF normSqKR
    have hR : R = 1 := rfl
    have hpair : pair1 = (κ : ℂ) * ∑ u ∈ S, star (f u) * (∑ u' ∈ S, matPow S K 1 u u' * f u') := by
      dsimp only [pair1]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' hu' => ?_
      have h1 : matPow S K 1 u u' = K u u' := by
        rw [matPow_succ_right S K 0 hu hu']
        simp only [matPow, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq S u (fun w => K w u')]
        simp only [hu, ↓reduceIte]
      rw [h1]; ring
    simp only [hR, mul_one, show 2 - 1 = 1 by omega, pow_one]
    dsimp only [normSqF, normSqKR]
    rw [hpair]
    exact hermitian_cauchy_schwarz S κ hκ f (fun u => ∑ u' ∈ S, matPow S K 1 u u' * f u')
  | succ n ih =>
    intro R pair1 normSqF normSqKR
    set R0 : ℕ := 2 ^ n
    have hR : R = 2 * R0 := by simp only [R, R0, pow_succ, mul_comm]
    have hR0_pos : 1 ≤ R0 := Nat.one_le_pow n 2 (by norm_num)
    set normSqKR0 : ℝ := κ * ∑ w ∈ S, ‖∑ u' ∈ S, matPow S K R0 w u' * f u'‖ ^ 2
    have hnormSq0_nn : 0 ≤ normSqKR0 :=
      mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnormSqF_nn : 0 ≤ normSqF :=
      mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hstep_cs : normSqKR0 ^ 2 ≤ normSqF * normSqKR := by
      have heq := hermitian_normSq_applyK_eq S K hK κ R0 f
      have hnorm_eq : normSqKR0 =
          ‖(κ : ℂ) * ∑ u ∈ S, star (f u) * (∑ u' ∈ S, matPow S K (2 * R0) u u' * f u')‖ := by
        have h1 : normSqKR0 = ‖(normSqKR0 : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnormSq0_nn]
        rw [h1, heq]
        congr 2
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => by ring
      rw [hnorm_eq, show 2 * R0 = R from hR.symm]
      exact hermitian_cauchy_schwarz S κ hκ f (fun u => ∑ u' ∈ S, matPow S K R u u' * f u')
    have hih_sq : (‖pair1‖ ^ (2 * R0)) ^ 2 ≤ (normSqF ^ (2 * R0 - 1) * normSqKR0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    have hexp1 : 2 * R = (2 * R0) * 2 := by omega
    have hexp2 : (2 * R0 - 1) * 2 + 1 = 2 * R - 1 := by omega
    calc
      ‖pair1‖ ^ (2 * R) = (‖pair1‖ ^ (2 * R0)) ^ 2 := by rw [hexp1, pow_mul]
      _ ≤ (normSqF ^ (2 * R0 - 1) * normSqKR0) ^ 2 := hih_sq
      _ = normSqF ^ ((2 * R0 - 1) * 2) * normSqKR0 ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ normSqF ^ ((2 * R0 - 1) * 2) * (normSqF * normSqKR) :=
            mul_le_mul_of_nonneg_left hstep_cs (pow_nonneg hnormSqF_nn _)
      _ = normSqF ^ ((2 * R0 - 1) * 2 + 1) * normSqKR := by rw [pow_succ]; ring
      _ = normSqF ^ (2 * R - 1) * normSqKR := by rw [hexp2]

lemma holder_sum_rpow {α : Type*} (A : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ A, 0 ≤ a x) (hb : ∀ x ∈ A, 0 ≤ b x) {R : ℕ} (hR : 1 ≤ R) :
    ∑ x ∈ A, (a x) ^ (1 - 1 / (2 * (R : ℝ))) * (b x) ^ (1 / (2 * (R : ℝ))) ≤
      (∑ x ∈ A, a x) ^ (1 - 1 / (2 * (R : ℝ))) * (∑ x ∈ A, b x) ^ (1 / (2 * (R : ℝ))) := by
  have h2R_gt1 : (1 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by linarith
  have h2Rm1_pos : (0 : ℝ) < 2 * (R : ℝ) - 1 := by linarith
  set q : ℝ := 2 * (R : ℝ)
  set p : ℝ := q / (q - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · simp only [p]; rw [one_lt_div h2Rm1_pos]; linarith
    · simp only [p]; field_simp [h2R_pos.ne', h2Rm1_pos.ne']; ring
  have h1p : 1 / p = 1 - 1 / q := by
    simp only [p]; field_simp [h2R_pos.ne', h2Rm1_pos.ne']
  have hinner := Real.inner_le_Lp_mul_Lq_of_nonneg (s := A)
    (f := fun x => (a x) ^ (1 / p)) (g := fun x => (b x) ^ (1 / q)) hpq
    (fun x hx => Real.rpow_nonneg (ha x hx) _) (fun x hx => Real.rpow_nonneg (hb x hx) _)
  have hf_eq : ∀ x ∈ A, ((a x) ^ (1 / p)) ^ p = a x := fun x hx => by
    rw [← Real.rpow_mul (ha x hx), one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
  have hg_eq : ∀ x ∈ A, ((b x) ^ (1 / q)) ^ q = b x := fun x hx => by
    rw [← Real.rpow_mul (hb x hx), one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hf_eq, Finset.sum_congr rfl hg_eq, h1p] at hinner
  exact hinner

/-- Deterministic R-independent H-adic fiber box cardinality bound (Goldbach Lemma 6.2):
`max_α |Λ_α^* ∩ B_D| ≤ 1040 * D * Y`. -/
lemma fiber_box_card_le {H D Y M N₀ α : ℕ}
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hMN : M * N₀ < H) :
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    (B_D.filter inFiber).card ≤ 1040 * D * Y := by
  intro B_D inFiber
  by_cases hne : (B_D.filter inFiber).Nonempty
  · rcases hne with ⟨v₀, hv₀⟩
    rcases Finset.mem_filter.mp hv₀ with ⟨hv₀B, hv₀_dvd, hv₀_gcd⟩
    rcases Finset.mem_product.mp hv₀B with ⟨hx₀I, hy₀I⟩
    set x₀ : ℤ := (v₀.1 : ℤ)
    set y₀ : ℤ := (v₀.2 : ℤ)
    set z₀ : ℤ := (y₀ - (α : ℤ) * x₀) / (H : ℤ)
    have hH0 : (H : ℤ) ≠ 0 := by omega
    have hHpos : (0 : ℤ) < (H : ℤ) := by omega
    have hy₀_eq : y₀ = (α : ℤ) * x₀ + (H : ℤ) * z₀ := by
      rcases hv₀_dvd with ⟨w, hw⟩
      have hz₀ : z₀ = w := by dsimp only [z₀]; rw [hw, Int.mul_ediv_cancel_left _ hH0]
      rw [hz₀]; linarith
    -- Build reduced basis (x', y') with det = -H using Int.gcd_eq_gcd_ab
    set x' : ℤ := Int.gcdB x₀ z₀
    set z' : ℤ := -Int.gcdA x₀ z₀
    set y' : ℤ := (α : ℤ) * x' + (H : ℤ) * z'
    have hbez : z₀ * x' - x₀ * z' = 1 := by
      have hg := Int.gcd_eq_gcd_ab x₀ z₀
      rw [hv₀_gcd] at hg
      push_cast at hg
      dsimp only [x', z']
      linarith
    have hdet : x₀ * y' - y₀ * x' = -(H : ℤ) := by
      linear_combination x₀ * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hy₀_eq - (H : ℤ) * hbez
    -- Define coordinate map v ↦ (w₁, w₂)
    let w2 : ℕ × ℕ → ℤ := fun v => -((x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) / (H : ℤ))
    let w1 : ℕ × ℕ → ℤ := fun v => -((y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) / (H : ℤ))
    have hcoords : ∀ v ∈ B_D.filter inFiber,
        (v.1 : ℤ) = x₀ * w1 v + x' * w2 v ∧
        (v.2 : ℤ) = y₀ * w1 v + y' * w2 v ∧
        |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvB, hv_dvd, _⟩
      rcases Finset.mem_product.mp hvB with ⟨hxI, hyI⟩
      rcases hv_dvd with ⟨zv, hzv⟩
      have hyv : (v.2 : ℤ) = (α : ℤ) * (v.1 : ℤ) + (H : ℤ) * zv := by linarith
      have hdvd2 : (H : ℤ) ∣ x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ) := by
        refine ⟨x₀ * zv - z₀ * (v.1 : ℤ), ?_⟩
        linear_combination x₀ * hyv - (v.1 : ℤ) * hy₀_eq
      have hdvd1 : (H : ℤ) ∣ y' * (v.1 : ℤ) - x' * (v.2 : ℤ) := by
        refine ⟨z' * (v.1 : ℤ) - x' * zv, ?_⟩
        linear_combination (v.1 : ℤ) * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hyv
      have hw2_mul : (H : ℤ) * w2 v = -(x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) := by
        dsimp only [w2]; rw [mul_neg, Int.mul_ediv_cancel' hdvd2]
      have hw1_mul : (H : ℤ) * w1 v = -(y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) := by
        dsimp only [w1]; rw [mul_neg, Int.mul_ediv_cancel' hdvd1]
      have hx_eq : (v.1 : ℤ) = x₀ * w1 v + x' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -x₀ * hw1_mul - x' * hw2_mul + (v.1 : ℤ) * hdet
      have hy_eq : (v.2 : ℤ) = y₀ * w1 v + y' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -y₀ * hw1_mul - y' * hw2_mul + (v.2 : ℤ) * hdet
      have hw2_bd : |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
        have hx₀_nn : (0 : ℤ) ≤ x₀ := Nat.cast_nonneg _
        have hy₀_nn : (0 : ℤ) ≤ y₀ := Nat.cast_nonneg _
        have hx_nn : (0 : ℤ) ≤ (v.1 : ℤ) := Nat.cast_nonneg _
        have hy_nn : (0 : ℤ) ≤ (v.2 : ℤ) := Nat.cast_nonneg _
        have hx₀_le : x₀ ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).2
        have hy₀_le : y₀ ≤ 2 * (N₀ : ℤ) := by
          dsimp only [y₀]; exact_mod_cast (Finset.mem_Icc.mp hy₀I).2
        have hx_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hxI).2
        have hy_le : (v.2 : ℤ) ≤ 2 * (N₀ : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hyI).2
        have hMN_z : (M : ℤ) * (N₀ : ℤ) ≤ (H : ℤ) := by exact_mod_cast hMN.le
        have hprod1 : x₀ * (v.2 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : x₀ * (v.2 : ℤ) ≤ (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) :=
            mul_le_mul hx₀_le hy_le hy_nn (by positivity)
          have h2 : (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have hprod2 : y₀ * (v.1 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : y₀ * (v.1 : ℤ) ≤ (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) :=
            mul_le_mul hy₀_le hx_le hx_nn (by positivity)
          have h2 : (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have habs_mul : (H : ℤ) * |w2 v| ≤ (H : ℤ) * (32 * (D : ℤ) * (Y : ℤ)) := by
          rw [← abs_of_pos hHpos, ← abs_mul, abs_of_pos hHpos, hw2_mul, abs_neg, abs_le]
          constructor <;> nlinarith [mul_nonneg hx₀_nn hy_nn, mul_nonneg hy₀_nn hx_nn]
        exact le_of_mul_le_mul_left habs_mul hHpos
      exact ⟨hx_eq, hy_eq, hw2_bd⟩
    -- Count by fibers over w2 ∈ Icc (-32*D*Y) (32*D*Y): each fiber has ≤ 16 elements!
    let W2Set := Finset.Icc (-(32 * (D : ℤ) * (Y : ℤ))) (32 * (D : ℤ) * (Y : ℤ))
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B_D.filter inFiber) (t := W2Set) (f := w2)
      (fun v hv => Finset.mem_Icc.mpr (abs_le.mp (hcoords v hv).2.2))
    rw [hfib]
    have hper_w2 : ∀ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card ≤ 16 := by
      intro k _
      by_cases hkne : ((B_D.filter inFiber).filter (fun v => w2 v = k)).Nonempty
      · rcases hkne with ⟨v₁, hv₁⟩
        obtain ⟨vmin, hvmin_mem, hvmin_le⟩ :=
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).exists_min_image w1 ⟨v₁, hv₁⟩
        have hvmin_in := (Finset.mem_filter.mp hvmin_mem).1
        have hvmin_w2 := (Finset.mem_filter.mp hvmin_mem).2
        have hDYM_pos : (0 : ℤ) < (D : ℤ) * (Y : ℤ) * (M : ℤ) := by positivity
        have hx₀_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ x₀ := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).1
        have hmap_to : ∀ v ∈ (B_D.filter inFiber).filter (fun v => w2 v = k),
            (w1 v - w1 vmin).toNat ∈ Finset.range 16 := by
          intro v hv
          have hv_in := (Finset.mem_filter.mp hv).1
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge : w1 vmin ≤ w1 v := hvmin_le v hv
          have hxv := (hcoords v hv_in).1
          have hxvm := (hcoords vmin hvmin_in).1
          have hdiff : (v.1 : ℤ) - (vmin.1 : ℤ) = x₀ * (w1 v - w1 vmin) := by
            rw [hxv, hxvm, hv_w2, hvmin_w2]; ring
          have hv1_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv_in).1).1).2
            exact_mod_cast this
          have hvm1_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ (vmin.1 : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hvmin_in).1).1).1
            exact_mod_cast this
          have hlt16 : w1 v - w1 vmin < 16 := by
            by_contra hge16
            push Not at hge16
            have h1 : 16 * ((D : ℤ) * (Y : ℤ) * (M : ℤ)) ≤ x₀ * (w1 v - w1 vmin) := by
              nlinarith only [hx₀_ge, hge16, hDYM_pos]
            linarith only [hdiff, hv1_le, hvm1_ge, h1, hDYM_pos]
          rw [Finset.mem_range]
          omega
        have hinj : Set.InjOn (fun v => (w1 v - w1 vmin).toNat)
            (((B_D.filter inFiber).filter (fun v => w2 v = k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro u hu v hv huv
          have hu_in := (Finset.mem_filter.mp hu).1
          have hv_in := (Finset.mem_filter.mp hv).1
          have hu_w2 := (Finset.mem_filter.mp hu).2
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge_u : w1 vmin ≤ w1 u := hvmin_le u hu
          have hge_v : w1 vmin ≤ w1 v := hvmin_le v hv
          dsimp only at huv
          have hw1_eq : w1 u = w1 v := by omega
          have hx_eq : (u.1 : ℤ) = (v.1 : ℤ) := by
            rw [(hcoords u hu_in).1, (hcoords v hv_in).1, hw1_eq, hu_w2, hv_w2]
          have hy_eq : (u.2 : ℤ) = (v.2 : ℤ) := by
            rw [(hcoords u hu_in).2.1, (hcoords v hv_in).2.1, hw1_eq, hu_w2, hv_w2]
          exact Prod.ext (by exact_mod_cast hx_eq) (by exact_mod_cast hy_eq)
        calc
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
              ≤ (Finset.range 16).card := Finset.card_le_card_of_injOn _ hmap_to hinj
          _ = 16 := Finset.card_range 16
      · rw [Finset.not_nonempty_iff_eq_empty.mp hkne, Finset.card_empty]
        exact Nat.zero_le 16
    calc
      ∑ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
          ≤ ∑ _k ∈ W2Set, 16 := Finset.sum_le_sum hper_w2
      _ = W2Set.card * 16 := by simp
      _ ≤ (65 * D * Y) * 16 := by
            refine Nat.mul_le_mul_right 16 ?_
            have hW2 : W2Set.card = 64 * D * Y + 1 := by
              dsimp only [W2Set]
              rw [Int.card_Icc]
              have hval : 32 * (D : ℤ) * (Y : ℤ) + 1 - -(32 * (D : ℤ) * (Y : ℤ)) =
                  ((64 * D * Y + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [hval, Int.toNat_natCast]
            have hDY : 1 ≤ D * Y := Nat.mul_pos hD hY
            rw [hW2]
            nlinarith only [hDY]
      _ = 1040 * D * Y := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

end SpectralHolder


end KcThm26.MinRed

end
end SourcePart001

