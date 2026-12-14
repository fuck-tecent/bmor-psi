import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergWeights
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergPoisson
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergExpSums

open Finset BigOperators MeasureTheory

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Van der Corput `(1/2, 1/2)` hypothesis -/

/-- The `(1/2, 1/2)` van der Corput exponent-pair bound on `∑ e(A / n)`. -/
def VdcInvProp : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (A : ℝ) (N N₁ : ℕ), 0 < A → 1 ≤ N → N < N₁ → N₁ ≤ 2 * N →
      ‖∑ n ∈ Finset.Ioc N N₁, eC (A / (n : ℝ))‖ ≤
        C * (Real.sqrt (A / (N : ℝ)) + ((N : ℝ) ^ 2) / A)

/-! ### 2. Named decomposition terms and elementary helpers -/

private def selbDset (R z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (R ^ 2)).filter (fun d => d ∣ primorial z)

private def selbNset (x y_lo w : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w)

private def selbHcut (x y ε : ℝ) (d n : ℕ) : ℕ :=
  ⌊(Nat.lcm d n : ℝ) / y * x ^ ε⌋₊

private def selbT1 (R z : ℕ) (x y y_lo w : ℝ) : ℝ :=
  (y / 2) * ∑ d ∈ selbDset R z, (lamSelb R z d / (d : ℝ)) *
    ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ))

private def selbT2 (r R z : ℕ) (x y y_lo w ε : ℝ) : ℝ :=
  ∑ d ∈ selbDset R z, lamSelb R z d * ∑ n ∈ selbNset x y_lo w,
    (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
      ∑' m : ℕ, (fTransform (fWeight r x y)
        (((selbHcut x y ε d n + 1 + m : ℕ) : ℝ) / (Nat.lcm d n : ℝ))).re

private def selbT3 (r R z : ℕ) (x y y_lo w ε : ℝ) : ℝ :=
  ∑ d ∈ selbDset R z, lamSelb R z d * ∑ n ∈ selbNset x y_lo w,
    (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
      ∑ h ∈ Finset.Icc 1 (selbHcut x y ε d n),
        (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re

private lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hxpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos δ)
  rw [Real.log_rpow hxpos] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma rpow_neg_le_of_ge {K α x X₀ : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hX₀ : (K / 1) ^ (1 / α) ≤ X₀) (hx : X₀ ≤ x) (hxpos : 0 < X₀) :
    K * x ^ (-α) ≤ 1 := by
  have hle : (K / 1) ^ (1 / α) ≤ x := hX₀.trans hx
  have hpow := Real.rpow_le_rpow (by positivity) hle hα.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one, div_one] at hpow
  rw [Real.rpow_neg (by linarith : 0 ≤ x), ← div_eq_mul_inv,
    div_le_one (Real.rpow_pos_of_pos (by linarith) α)]
  exact hpow

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t : ℝ => ∑ i ∈ s, f i t) volume ∧
    ∫ t : ℝ, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, by simp⟩
  | @insert a t hat ih =>
    have ha : Integrable (f a) volume := hf a (Finset.mem_insert_self a t)
    have ⟨ht_int, ht_eq⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sieve_step_bound {r R z : ℕ} (hr1 : 1 ≤ r) (hR1 : 1 ≤ R)
    {x y y_lo w : ℝ} (hy_pos : 0 < y) (hy_lo_gt1 : 1 < y_lo) (hy_lo_w : y_lo < w) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ y_lo ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 - Real.log (p : ℝ) / Real.log w) * siftSum (fWeight r x y) ⌊x⌋₊ p z ≤
      ∑ d ∈ selbDset R z, lamSelb R z d *
        ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
          multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n) := by
  have hfp := fWeight_props (x := x) hr1 hy_pos
  have hlogw_pos : 0 < Real.log w := Real.log_pos (lt_trans hy_lo_gt1 hy_lo_w)
  have hdrop :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ y_lo ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - Real.log (p : ℝ) / Real.log w) * siftSum (fWeight r x y) ⌊x⌋₊ p z ≤
      ∑ n ∈ selbNset x y_lo w,
        (1 - Real.log (n : ℝ) / Real.log w) * siftSum (fWeight r x y) ⌊x⌋₊ n z := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
      simp only [selbNset, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩) ?_
    intro n hn _
    obtain ⟨_, hnlo, hnhi⟩ := Finset.mem_filter.mp hn
    have hw_nn : 0 ≤ 1 - Real.log (n : ℝ) / Real.log w := by
      have := (div_le_one hlogw_pos).mpr (Real.log_le_log (by linarith) hnhi.le)
      linarith
    exact mul_nonneg hw_nn (Finset.sum_nonneg fun m _ => hfp.1 _)
  have hupper :
      ∑ n ∈ selbNset x y_lo w,
        (1 - Real.log (n : ℝ) / Real.log w) * siftSum (fWeight r x y) ⌊x⌋₊ n z ≤
      ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
        ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m),
          fWeight r x y (m : ℝ) * ∑ d ∈ (selbDset R z).filter (fun d => d ∣ m), lamSelb R z d := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨_, hnlo, hnhi⟩ := Finset.mem_filter.mp hn
    have hw_nn : 0 ≤ 1 - Real.log (n : ℝ) / Real.log w := by
      have := (div_le_one hlogw_pos).mpr (Real.log_le_log (by linarith) hnhi.le)
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    unfold siftSum
    rw [← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hlam_eq : ∑ d ∈ m.divisors, lamSelb R z d =
        ∑ d ∈ (selbDset R z).filter (fun d => d ∣ m), lamSelb R z d := by
      have hsub : (selbDset R z).filter (fun d => d ∣ m) ⊆ m.divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩
      rw [← Finset.sum_subset hsub]
      intro d hd hnot
      by_contra hne
      have hsupp := lamSelb_support hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hsupp.1, hsupp.2.1⟩, hsupp.2.2.2⟩, (Nat.mem_divisors.mp hd).1⟩)
    rw [← hlam_eq]
    have hs := lamSelb_upper_sieve (z := z) hR1 hm1
    have hmul := mul_le_mul_of_nonneg_left hs (hfp.1 (m : ℝ))
    split_ifs at hmul ⊢ <;> linarith
  have hswap :
      ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
        ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m),
          fWeight r x y (m : ℝ) * ∑ d ∈ (selbDset R z).filter (fun d => d ∣ m), lamSelb R z d =
      ∑ d ∈ selbDset R z, lamSelb R z d *
        ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
          multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n) := by
    have hinner : ∀ n ∈ selbNset x y_lo w,
        ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m),
          fWeight r x y (m : ℝ) * ∑ d ∈ (selbDset R z).filter (fun d => d ∣ m), lamSelb R z d =
        ∑ d ∈ selbDset R z, lamSelb R z d * multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n) := by
      intro n _
      calc ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m),
              fWeight r x y (m : ℝ) * ∑ d ∈ (selbDset R z).filter (fun d => d ∣ m), lamSelb R z d
          = ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m), ∑ d ∈ selbDset R z,
              if d ∣ m then fWeight r x y (m : ℝ) * lamSelb R z d else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
        _ = ∑ d ∈ selbDset R z, ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m),
              if d ∣ m then fWeight r x y (m : ℝ) * lamSelb R z d else 0 := Finset.sum_comm
        _ = ∑ d ∈ selbDset R z, lamSelb R z d * multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_filter, Finset.filter_filter]
            have hflt : (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m ∧ d ∣ m) =
                (Finset.Icc 1 ⌊x⌋₊).filter (fun m => Nat.lcm d n ∣ m) := by
              ext m; simp only [Finset.mem_filter, Nat.lcm_dvd_iff]; tauto
            rw [hflt, multSum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
    calc ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
            ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => n ∣ m),
              fWeight r x y (m : ℝ) * ∑ d ∈ (selbDset R z).filter (fun d => d ∣ m), lamSelb R z d
        = ∑ n ∈ selbNset x y_lo w, ∑ d ∈ selbDset R z,
            (1 - Real.log (n : ℝ) / Real.log w) *
              (lamSelb R z d * multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n)) := by
          refine Finset.sum_congr rfl fun n hn => by rw [hinner n hn, Finset.mul_sum]
      _ = ∑ d ∈ selbDset R z, ∑ n ∈ selbNset x y_lo w,
            (1 - Real.log (n : ℝ) / Real.log w) *
              (lamSelb R z d * multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n)) := Finset.sum_comm
      _ = ∑ d ∈ selbDset R z, lamSelb R z d *
            ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
              multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n) := by
          refine Finset.sum_congr rfl fun d _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  exact (hdrop.trans hupper).trans_eq hswap

private lemma poisson_split_eq {r R z : ℕ} (hr2 : 2 ≤ r)
    {x y y_lo w ε : ℝ} (hy_pos : 0 < y) (hyx : y < x) :
    ∑ d ∈ selbDset R z, lamSelb R z d *
        ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) *
          multSum (fWeight r x y) ⌊x⌋₊ (Nat.lcm d n) =
      selbT1 R z x y y_lo w + selbT2 r R z x y y_lo w ε + selbT3 r R z x y y_lo w ε := by
  have hT1 : selbT1 R z x y y_lo w =
      ∑ d ∈ selbDset R z, lamSelb R z d * ∑ n ∈ selbNset x y_lo w,
        (1 - Real.log (n : ℝ) / Real.log w) * ((y / 2) / (Nat.lcm d n : ℝ)) := by
    unfold selbT1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hgmul : (Nat.gcd d n : ℝ) * (Nat.lcm d n : ℝ) = (d : ℝ) * (n : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d n
    have hlcm0 : (Nat.lcm d n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero (by omega) (by omega)
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hrat : (Nat.gcd d n : ℝ) / ((d : ℝ) * (n : ℝ)) = 1 / (Nat.lcm d n : ℝ) := by
      field_simp [hd0, hn0, hlcm0]; linarith
    calc y / 2 * (lamSelb R z d / (d : ℝ)) *
            ((1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)))
        = lamSelb R z d * ((1 - Real.log (n : ℝ) / Real.log w) *
            ((y / 2) * ((Nat.gcd d n : ℝ) / ((d : ℝ) * (n : ℝ))))) := by ring
      _ = lamSelb R z d * ((1 - Real.log (n : ℝ) / Real.log w) *
            ((y / 2) / (Nat.lcm d n : ℝ))) := by rw [hrat]; ring
  rw [hT1]
  unfold selbT2 selbT3
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [← mul_add, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hk1 : 1 ≤ Nat.lcm d n := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  obtain ⟨hsumm, hpoiss⟩ := poisson_multSum_fWeight hr2 hy_pos hyx hk1
  rw [hpoiss]
  set k : ℕ := Nat.lcm d n
  set H : ℕ := selbHcut x y ε d n
  let g : ℕ → ℝ := fun m => (fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))).re
  have hsumm_g : Summable g := by
    refine Summable.of_norm_bounded hsumm fun m => ?_
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have htsum_split : ∑' m : ℕ, g m = (∑ m ∈ Finset.range H, g m) + ∑' m : ℕ, g (m + H) :=
    (hsumm_g.sum_add_tsum_nat_add H).symm
  have hfin_eq : ∑ m ∈ Finset.range H, g m =
      ∑ h ∈ Finset.Icc 1 H, (fTransform (fWeight r x y) ((h : ℝ) / (k : ℝ))).re := by
    have hbij : (Finset.range H).image (· + 1) = Finset.Icc 1 H := by
      ext h; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨m, hm, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨h - 1, by omega, by omega⟩
    rw [← hbij, Finset.sum_image (fun a _ b _ h => by omega)]
  have htail_eq : ∑' m : ℕ, g (m + H) =
      ∑' m : ℕ, (fTransform (fWeight r x y) (((H + 1 + m : ℕ) : ℝ) / (k : ℝ))).re := by
    refine tsum_congr fun m => ?_
    simp only [g]
    rw [show m + H + 1 = H + 1 + m by omega]
  have htsum_all :
      ∑' m : ℕ, (fTransform (fWeight r x y) (((m + 1 : ℕ) : ℝ) / (k : ℝ))).re =
      (∑ h ∈ Finset.Icc 1 H, (fTransform (fWeight r x y) ((h : ℝ) / (k : ℝ))).re) +
        ∑' m : ℕ, (fTransform (fWeight r x y) (((H + 1 + m : ℕ) : ℝ) / (k : ℝ))).re := by
    change ∑' m : ℕ, g m = _
    rw [htsum_split, hfin_eq, htail_eq]
  rw [htsum_all]
  ring

/-! ### 3. Modular bounds for `T₁`, `T₂`, and `T₃` -/

private lemma T1_total_bound {C_t1 ε x y y_lo w D₁ : ℝ} {z : ℕ}
    (hε0 : 0 < ε) (hCt1_pos : 0 < C_t1)
    (ht1 : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C_t1 * (n : ℝ) ^ ((1 : ℝ) / 100))
    (hx1 : 1 ≤ x) (hy_ge : 16 ≤ y) (hyx : y < x)
    (hy_lo_gt1 : 1 < y_lo) (hy_lo_w : y_lo < w) (hw_le_floor : w ≤ (⌊x⌋₊ : ℝ))
    (hy_lo_ge : y * x ^ (-(1 : ℝ) / 100) ≤ y_lo)
    (hD₁_16 : 16 ≤ D₁) (hD₁_z : D₁ ≤ (z : ℝ) ^ 2)
    (hD₁_le_yx : D₁ ≤ y * x ^ (-(1 : ℝ) / 4)) (hD₁_le_x14 : D₁ ≤ x ^ ((1 : ℝ) / 4))
    (hy_lo_div_D₁ : 2 ≤ y_lo / D₁)
    (hK1_bd : (120 * C_t1 ^ 4 / ε) * x ^ (-(13 : ℝ) / 100) ≤ 1) :
    selbT1 ⌊Real.sqrt D₁⌋₊ z x y y_lo w ≤
      ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w + (ε / 3) / Real.log y) * (y / 2) := by
  set R : ℕ := ⌊Real.sqrt D₁⌋₊
  have hxpos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlogw_pos : 0 < Real.log w := Real.log_pos (lt_trans hy_lo_gt1 hy_lo_w)
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy_le_x : Real.log y ≤ Real.log x := Real.log_le_log hy_pos hyx.le
  have hR1 : 1 ≤ R := Nat.le_floor (by
    have h4 : (4 : ℝ) ≤ Real.sqrt D₁ := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hD₁_16
    simpa using (by linarith : (1 : ℝ) ≤ Real.sqrt D₁))
  have hR2_le_D₁ : ((R ^ 2 : ℕ) : ℝ) ≤ D₁ := by
    have hRle : (R : ℝ) ≤ Real.sqrt D₁ := Nat.floor_le (Real.sqrt_nonneg D₁)
    calc ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; rfl
      _ ≤ (Real.sqrt D₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRle 2
      _ = D₁ := Real.sq_sqrt (by linarith)
  let M1 : ℝ := (y / 2) * (∑ d ∈ selbDset R z, lamSelb R z d * (omega2 d / (d : ℝ))) *
    ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w))
  have hM1_le : M1 ≤ ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w) * (y / 2) := by
    simp only [M1, selbDset]
    rw [selb_quad_form hR1]
    have hG := G_selb_ge_one_eighth_log_sq hD₁_16 hD₁_z
    have hlogD_pos : 0 < Real.log D₁ := Real.log_pos (by linarith)
    have hinvG : 1 / G_selb R z ≤ 8 / (Real.log D₁) ^ 2 := by
      have h1 := one_div_le_one_div_of_le (show (0 : ℝ) < (1 / 8) * (Real.log D₁) ^ 2 by positivity) hG
      calc 1 / G_selb R z ≤ 1 / ((1 / 8) * (Real.log D₁) ^ 2) := h1
        _ = 8 / (Real.log D₁) ^ 2 := by field_simp [hlogD_pos.ne']
    calc (y / 2) * (1 / G_selb R z) * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w))
        ≤ (y / 2) * (8 / (Real.log D₁) ^ 2) * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)) := by
          gcongr
      _ = ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w) * (y / 2) := by
          field_simp [hlogD_pos.ne', hlogw_pos.ne']; ring
  have hE1_le : |selbT1 R z x y y_lo w - M1| ≤ ((ε / 3) / Real.log y) * (y / 2) := by
    have hdiff : selbT1 R z x y y_lo w - M1 =
        (y / 2) * ∑ d ∈ selbDset R z, (lamSelb R z d / (d : ℝ)) *
          (∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
            omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w))) := by
      simp only [selbT1, M1]
      rw [mul_assoc (y / 2), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < y / 2)]
    have hsum_bd :
        |∑ d ∈ selbDset R z, (lamSelb R z d / (d : ℝ)) *
          (∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
            omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)))| ≤
        (1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((26 : ℝ) / 25) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ d ∈ selbDset R z,
          |(lamSelb R z d / (d : ℝ)) *
            (∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
              omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)))| ≤
          (1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25) := by
        intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd'.1).1
        have hd_le_D₁ : (d : ℝ) ≤ D₁ := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd'.1).2) hR2_le_D₁
        have hdsqf : Squarefree d := (primorial_squarefree z).squarefree_of_dvd hd'.2
        have hdiv_d : 2 ≤ y_lo / (d : ℝ) :=
          hy_lo_div_D₁.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hd_le_D₁)
        have happrox := T1_inner_approx hdsqf hy_lo_gt1 hy_lo_w hw_le_floor hdiv_d
        have hlam_bd : |lamSelb R z d| ≤ (d.divisors.card : ℝ) ^ 2 := abs_lamSelb_le_tau_sq hR1
        have hinner_bd : (1 / (d : ℝ)) * ∑ v ∈ d.divisors, (v : ℝ) * ((d / v).divisors.card : ℝ) ≤
            (d.divisors.card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ v ∈ d.divisors, (1 / (d : ℝ)) * ((v : ℝ) * ((d / v).divisors.card : ℝ))
              ≤ ∑ _v ∈ d.divisors, (d.divisors.card : ℝ) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvle : (v : ℝ) ≤ (d : ℝ) := by
                  exact_mod_cast Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hv).1
                have hsub : (d / v).divisors ⊆ d.divisors :=
                  Nat.divisors_subset_of_dvd hdsqf.ne_zero (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hv).1)
                have hcard : ((d / v).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
                have hvd1 : (v : ℝ) / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hvle
                calc (1 / (d : ℝ)) * ((v : ℝ) * ((d / v).divisors.card : ℝ))
                    = ((v : ℝ) / (d : ℝ)) * ((d / v).divisors.card : ℝ) := by ring
                  _ ≤ 1 * (d.divisors.card : ℝ) :=
                      mul_le_mul hvd1 hcard (Nat.cast_nonneg _) zero_le_one
                  _ = (d.divisors.card : ℝ) := one_mul _
            _ = (d.divisors.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
        have htau4 : (d.divisors.card : ℝ) ^ 4 ≤ C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25) := by
          have hdpow : ((d : ℝ) ^ ((1 : ℝ) / 100)) ^ (4 : ℕ) = (d : ℝ) ^ ((1 : ℝ) / 25) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
          calc (d.divisors.card : ℝ) ^ 4 ≤ (C_t1 * (d : ℝ) ^ ((1 : ℝ) / 100)) ^ 4 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (ht1 d hd1) 4
            _ = C_t1 ^ 4 * ((d : ℝ) ^ ((1 : ℝ) / 100)) ^ (4 : ℕ) := mul_pow _ _ _
            _ = C_t1 ^ 4 * (d : ℝ) ^ ((1 : ℝ) / 25) := by rw [hdpow]
            _ ≤ C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25) := by gcongr
        rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
        calc (|lamSelb R z d| / (d : ℝ)) *
              |∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
                omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w))|
            ≤ ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) *
                ((1 / y_lo) * ∑ v ∈ d.divisors, (v : ℝ) * ((d / v).divisors.card : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_right hlam_bd (by positivity)) happrox
                (abs_nonneg _) (by positivity)
          _ = (1 / y_lo) * ((d.divisors.card : ℝ) ^ 2 *
                ((1 / (d : ℝ)) * ∑ v ∈ d.divisors, (v : ℝ) * ((d / v).divisors.card : ℝ))) := by ring
          _ ≤ (1 / y_lo) * ((d.divisors.card : ℝ) ^ 2 * (d.divisors.card : ℝ) ^ 2) := by gcongr
          _ = (1 / y_lo) * (d.divisors.card : ℝ) ^ 4 := by ring
          _ ≤ (1 / y_lo) * (C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25)) := by gcongr
          _ = (1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25) := by ring
      have hDcard : ((selbDset R z).card : ℝ) ≤ D₁ := by
        have h1 : (selbDset R z).card ≤ (Finset.Icc 1 (R ^ 2)).card := Finset.card_filter_le _ _
        have h2 : (Finset.Icc 1 (R ^ 2)).card = R ^ 2 := by simp
        calc ((selbDset R z).card : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (h2 ▸ h1)
          _ ≤ D₁ := hR2_le_D₁
      have hD26_eq : D₁ * D₁ ^ ((1 : ℝ) / 25) = D₁ ^ ((26 : ℝ) / 25) := by
        conv_lhs => lhs; rw [← Real.rpow_one D₁]
        rw [← Real.rpow_add (by linarith : 0 < D₁)]; norm_num
      calc ∑ d ∈ selbDset R z, |(lamSelb R z d / (d : ℝ)) *
            (∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
              omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)))|
          ≤ ∑ _d ∈ selbDset R z, ((1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25)) :=
            Finset.sum_le_sum hterm
        _ = ((selbDset R z).card : ℝ) * ((1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D₁ * ((1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((1 : ℝ) / 25)) := by gcongr
        _ = (1 / y_lo) * C_t1 ^ 4 * (D₁ * D₁ ^ ((1 : ℝ) / 25)) := by ring
        _ = (1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((26 : ℝ) / 25) := by rw [hD26_eq]
    have hfactor_le : (1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((26 : ℝ) / 25) ≤ (ε / 3) / Real.log y := by
      have hD26 : D₁ ^ ((26 : ℝ) / 25) ≤ y * x ^ (-(6 : ℝ) / 25) := by
        have hsplit : D₁ ^ ((26 : ℝ) / 25) = D₁ * D₁ ^ ((1 : ℝ) / 25) := by
          conv_rhs => lhs; rw [← Real.rpow_one D₁]
          rw [← Real.rpow_add (by linarith : 0 < D₁)]; norm_num
        have h125 : D₁ ^ ((1 : ℝ) / 25) ≤ x ^ ((1 : ℝ) / 100) := by
          calc D₁ ^ ((1 : ℝ) / 25) ≤ (x ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 25) :=
                Real.rpow_le_rpow (by linarith) hD₁_le_x14 (by norm_num)
            _ = x ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_mul hxpos.le]; norm_num
        rw [hsplit]
        calc D₁ * D₁ ^ ((1 : ℝ) / 25) ≤ (y * x ^ (-(1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 100) :=
              mul_le_mul hD₁_le_yx h125 (by positivity) (by positivity)
          _ = y * x ^ (-(6 : ℝ) / 25) := by rw [mul_assoc, ← Real.rpow_add hxpos]; norm_num
      have hy_over_ylo : y / y_lo ≤ x ^ ((1 : ℝ) / 100) := by
        rw [div_le_iff₀ (by linarith : 0 < y_lo)]
        have hy_eq : y = (y * x ^ (-(1 : ℝ) / 100)) * x ^ ((1 : ℝ) / 100) := by
          rw [mul_assoc, ← Real.rpow_add hxpos,
            show -(1 : ℝ) / 100 + (1 : ℝ) / 100 = 0 by norm_num, Real.rpow_zero, mul_one]
        calc y = (y * x ^ (-(1 : ℝ) / 100)) * x ^ ((1 : ℝ) / 100) := hy_eq
          _ ≤ y_lo * x ^ ((1 : ℝ) / 100) := by gcongr
          _ = x ^ ((1 : ℝ) / 100) * y_lo := by ring
      have hlogx_bd : Real.log x ≤ 10 * x ^ ((1 : ℝ) / 10) := by
        have := log_le_rpow_div hx1 (show (0 : ℝ) < 1 / 10 by norm_num)
        linarith
      rw [le_div_iff₀ hlogy_pos]
      calc (1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((26 : ℝ) / 25) * Real.log y
          ≤ (1 / y_lo) * C_t1 ^ 4 * (y * x ^ (-(6 : ℝ) / 25)) * Real.log x := by
            refine mul_le_mul ?_ hlogy_le_x hlogy_pos.le (by positivity)
            gcongr
        _ = C_t1 ^ 4 * (y / y_lo) * x ^ (-(6 : ℝ) / 25) * Real.log x := by ring
        _ ≤ C_t1 ^ 4 * x ^ ((1 : ℝ) / 100) * x ^ (-(6 : ℝ) / 25) * (10 * x ^ ((1 : ℝ) / 10)) := by
            refine mul_le_mul ?_ hlogx_bd hlogx_pos.le (by positivity)
            gcongr
        _ = (10 * C_t1 ^ 4) * x ^ (-(13 : ℝ) / 100) := by
            have hxmul : x ^ ((1 : ℝ) / 100) * x ^ (-(6 : ℝ) / 25) * x ^ ((1 : ℝ) / 10) =
                x ^ (-(13 : ℝ) / 100) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; norm_num
            calc C_t1 ^ 4 * x ^ ((1 : ℝ) / 100) * x ^ (-(6 : ℝ) / 25) * (10 * x ^ ((1 : ℝ) / 10))
                = (10 * C_t1 ^ 4) * (x ^ ((1 : ℝ) / 100) * x ^ (-(6 : ℝ) / 25) * x ^ ((1 : ℝ) / 10)) := by ring
              _ = (10 * C_t1 ^ 4) * x ^ (-(13 : ℝ) / 100) := by rw [hxmul]
        _ = (ε / 12) * ((120 * C_t1 ^ 4 / ε) * x ^ (-(13 : ℝ) / 100)) := by
            field_simp [hε0.ne']; ring
        _ ≤ (ε / 12) * 1 := mul_le_mul_of_nonneg_left hK1_bd (by positivity)
        _ ≤ ε / 3 := by linarith
    calc (y / 2) * |∑ d ∈ selbDset R z, (lamSelb R z d / (d : ℝ)) *
          (∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * ((Nat.gcd d n : ℝ) / (n : ℝ)) -
            omega2 d * ((Real.log (w / y_lo)) ^ 2 / (2 * Real.log w)))|
        ≤ (y / 2) * ((1 / y_lo) * C_t1 ^ 4 * D₁ ^ ((26 : ℝ) / 25)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ ≤ (y / 2) * ((ε / 3) / Real.log y) :=
          mul_le_mul_of_nonneg_left hfactor_le (by positivity)
      _ = ((ε / 3) / Real.log y) * (y / 2) := by ring
  have hT1_add : selbT1 R z x y y_lo w ≤ M1 + |selbT1 R z x y y_lo w - M1| := by
    linarith [(abs_le.mp (le_refl |selbT1 R z x y y_lo w - M1|)).2]
  calc selbT1 R z x y y_lo w
      ≤ M1 + |selbT1 R z x y y_lo w - M1| := hT1_add
    _ ≤ ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w) * (y / 2) +
          ((ε / 3) / Real.log y) * (y / 2) := add_le_add hM1_le hE1_le
    _ = ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w + (ε / 3) / Real.log y) * (y / 2) := by
        ring

private lemma T2_total_bound {r z : ℕ} {ε x y y_lo w D₁ : ℝ}
    (hε0 : 0 < ε) (hr : ⌈3 / ε⌉₊ + 4 ≤ r)
    (hx1 : 1 ≤ x) (hy_ge : 16 ≤ y) (hy_lo_exp : x ^ ((2 : ℝ) / 5) ≤ y) (hyx : y < x)
    (hy_lo_gt1 : 1 < y_lo) (hy_lo_w : y_lo < w) (hw_le_x34 : w ≤ x ^ ((3 : ℝ) / 4))
    (hD₁_16 : 16 ≤ D₁) (hD₁_le_x14 : D₁ ≤ x ^ ((1 : ℝ) / 4))
    (hK2_bd : (12 * ((r : ℝ) ^ r + 1) / ε) * x ^ (-(9 : ℝ) / 10) ≤ 1) :
    |selbT2 r ⌊Real.sqrt D₁⌋₊ z x y y_lo w ε| ≤ ((ε / 3) / Real.log y) * (y / 2) := by
  set R : ℕ := ⌊Real.sqrt D₁⌋₊
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hxpos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hw_pos : 0 < w := by linarith
  have hlogw_pos : 0 < Real.log w := Real.log_pos (lt_trans hy_lo_gt1 hy_lo_w)
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_le_x : Real.log y ≤ Real.log x := Real.log_le_log hy_pos hyx.le
  have hR1 : 1 ≤ R := Nat.le_floor (by
    have h4 : (4 : ℝ) ≤ Real.sqrt D₁ := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hD₁_16
    simpa using (by linarith : (1 : ℝ) ≤ Real.sqrt D₁))
  have hR2_le_D₁ : ((R ^ 2 : ℕ) : ℝ) ≤ D₁ := by
    have hRle : (R : ℝ) ≤ Real.sqrt D₁ := Nat.floor_le (Real.sqrt_nonneg D₁)
    calc ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; rfl
      _ ≤ (Real.sqrt D₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRle 2
      _ = D₁ := Real.sq_sqrt (by linarith)
  have hterm_dn : ∀ d ∈ selbDset R z, ∀ n ∈ selbNset x y_lo w,
      |(1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
        ∑' m : ℕ, (fTransform (fWeight r x y)
          (((selbHcut x y ε d n + 1 + m : ℕ) : ℝ) / (Nat.lcm d n : ℝ))).re| ≤
      2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ)) := by
    intro d hd n hn
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨hnIcc, hnlo, hnhi⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    set k : ℕ := Nat.lcm d n
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hw_le1 : |1 - Real.log (n : ℝ) / Real.log w| ≤ 1 := by
      have h1 : 0 ≤ Real.log (n : ℝ) / Real.log w :=
        div_nonneg (Real.log_nonneg (by linarith)) hlogw_pos.le
      have h2 : Real.log (n : ℝ) / Real.log w ≤ 1 :=
        (div_le_one hlogw_pos).mpr (Real.log_le_log (by linarith) hnhi.le)
      rw [abs_of_nonneg (by linarith)]; linarith
    set M : ℕ := selbHcut x y ε d n + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_gt : (k : ℝ) / y * x ^ ε < (M : ℝ) := by
      have := Nat.lt_floor_add_one ((k : ℝ) / y * x ^ ε)
      simpa only [M, selbHcut, Nat.cast_add, Nat.cast_one] using this
    have hsumm_pow : Summable (fun m : ℕ =>
        (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * (1 / ((M + m : ℕ) : ℝ) ^ r)) := by
      have h1 : Summable (fun j : ℕ => 1 / (j : ℝ) ^ r) :=
        Real.summable_one_div_nat_pow.mpr (by omega)
      exact (h1.comp_injective (fun _ _ h => Nat.add_left_cancel h)).mul_left _
    have hpt : ∀ m : ℕ,
        |(fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re| ≤
          (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * (1 / ((M + m : ℕ) : ℝ) ^ r) := by
      intro m
      have hηpos : 0 < ((M + m : ℕ) : ℝ) / (k : ℝ) := by positivity
      have hbd := (Complex.abs_re_le_norm _).trans (norm_fTransform_fWeight (x := x) hr1 hy_pos hηpos.ne')
      rw [abs_of_pos hηpos] at hbd
      refine hbd.trans_eq ?_
      have hrew : (r : ℝ) / (y * (((M + m : ℕ) : ℝ) / (k : ℝ))) =
          ((r : ℝ) * (k : ℝ) / y) * (1 / ((M + m : ℕ) : ℝ)) := by
        field_simp [hy_pos.ne', hkpos.ne', (show ((M + m : ℕ) : ℝ) ≠ 0 by positivity)]
      rw [hrew, mul_pow, one_div, inv_pow, one_div, mul_assoc]
    have htsum_bd :
        |∑' m : ℕ, (fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re| ≤
        (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * (2 / (M : ℝ) ^ (r - 1)) := by
      have hsumm_re : Summable (fun m : ℕ =>
          (fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re) :=
        Summable.of_norm_bounded hsumm_pow fun m => by rw [Real.norm_eq_abs]; exact hpt m
      have habs_le : |∑' m : ℕ, (fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re| ≤
          ∑' m : ℕ, |(fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_re.norm
      calc |∑' m : ℕ, (fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re|
          ≤ ∑' m : ℕ, |(fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re| := habs_le
        _ ≤ ∑' m : ℕ, (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * (1 / ((M + m : ℕ) : ℝ) ^ r) :=
            hsumm_re.abs.tsum_le_tsum hpt hsumm_pow
        _ = (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * ∑' m : ℕ, (1 / ((M + m : ℕ) : ℝ) ^ r) :=
            tsum_mul_left
        _ ≤ (y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * (2 / (M : ℝ) ^ (r - 1)) :=
            mul_le_mul_of_nonneg_left (tsum_inv_pow_tail_le hM1 hr2) (by positivity)
    have hratio_lt : (k : ℝ) / (y * (M : ℝ)) ≤ x ^ (-ε) := by
      rw [Real.rpow_neg hxpos.le, div_le_iff₀ (by positivity)]
      have h1 : (k : ℝ) / y < (M : ℝ) * (x ^ ε)⁻¹ := by
        rw [lt_mul_inv_iff₀ (Real.rpow_pos_of_pos hxpos ε)]; exact hM_gt
      have h2 := mul_le_mul_of_nonneg_left h1.le hy_pos.le
      rw [mul_div_cancel₀ _ hy_pos.ne'] at h2
      linarith
    have hr_exp : (3 : ℝ) ≤ ε * ((r - 1 : ℕ) : ℝ) := by
      have h1 : 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈3 / ε⌉₊ : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show ⌈3 / ε⌉₊ ≤ r - 1 by omega)
      have h3 : 3 / ε ≤ ((r - 1 : ℕ) : ℝ) := h1.trans h2
      have := mul_le_mul_of_nonneg_left h3 hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    have hpow_le_x3 : (x ^ (-ε)) ^ (r - 1) ≤ x ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (k : ℝ))]
    calc |1 - Real.log (n : ℝ) / Real.log w| * (2 / (k : ℝ)) *
          |∑' m : ℕ, (fTransform (fWeight r x y) (((M + m : ℕ) : ℝ) / (k : ℝ))).re|
        ≤ 1 * (2 / (k : ℝ)) *
            ((y / 2) * ((r : ℝ) * (k : ℝ) / y) ^ r * (2 / (M : ℝ) ^ (r - 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hw_le1 (by positivity)) htsum_bd
            (abs_nonneg _) (by positivity)
      _ = 2 * (r : ℝ) ^ r * ((k : ℝ) / (y * (M : ℝ))) ^ (r - 1) := by
          have hpow_r : ((r : ℝ) * (k : ℝ) / y) ^ r =
              ((r : ℝ) * (k : ℝ) / y) * ((r : ℝ) * (k : ℝ) / y) ^ (r - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hr1]
          have hrr : (r : ℝ) * (r : ℝ) ^ (r - 1) = (r : ℝ) ^ r := by
            rw [← pow_succ', Nat.sub_add_cancel hr1]
          rw [hpow_r, mul_div_assoc, mul_pow, div_pow, div_pow, mul_pow]
          field_simp [hkpos.ne', hy_pos.ne', hMpos.ne']
          rw [← hrr]
      _ ≤ 2 * (r : ℝ) ^ r * (x ^ (-ε)) ^ (r - 1) := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hratio_lt _) (by positivity)
      _ ≤ 2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le_x3 (by positivity)
  have hDcard : ((selbDset R z).card : ℝ) ≤ D₁ := by
    have h1 : (selbDset R z).card ≤ (Finset.Icc 1 (R ^ 2)).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 (R ^ 2)).card = R ^ 2 := by simp
    calc ((selbDset R z).card : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (h2 ▸ h1)
      _ ≤ D₁ := hR2_le_D₁
  have hNcard : ((selbNset x y_lo w).card : ℝ) ≤ w := by
    have hsub : selbNset x y_lo w ⊆ Finset.Icc 1 ⌊w⌋₊ := by
      intro n hn
      obtain ⟨hnIcc, _, hnw⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, Nat.le_floor hnw.le⟩
    calc ((selbNset x y_lo w).card : ℝ) ≤ ((Finset.Icc 1 ⌊w⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊w⌋₊ : ℝ) := by simp
      _ ≤ w := Nat.floor_le hw_pos.le
  have hT2_raw : |selbT2 r R z x y y_lo w ε| ≤ D₁ ^ 3 * w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))) := by
    unfold selbT2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hd_bd : ∀ d ∈ selbDset R z,
        |lamSelb R z d * ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
          ∑' m : ℕ, (fTransform (fWeight r x y)
            (((selbHcut x y ε d n + 1 + m : ℕ) : ℝ) / (Nat.lcm d n : ℝ))).re| ≤
        D₁ ^ 2 * (w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ)))) := by
      intro d hd
      have hd_le_D₁ : (d : ℝ) ≤ D₁ :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2) hR2_le_D₁
      rw [abs_mul]
      have hlam : |lamSelb R z d| ≤ D₁ ^ 2 :=
        (abs_lamSelb_le_sq hR1).trans (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_D₁ 2)
      have hnsum : |∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
          ∑' m : ℕ, (fTransform (fWeight r x y)
            (((selbHcut x y ε d n + 1 + m : ℕ) : ℝ) / (Nat.lcm d n : ℝ))).re| ≤
          w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))) := by
        calc |∑ n ∈ selbNset x y_lo w, _| ≤ ∑ n ∈ selbNset x y_lo w, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ selbNset x y_lo w, (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))) :=
              Finset.sum_le_sum fun n hn => hterm_dn d hd n hn
          _ = ((selbNset x y_lo w).card : ℝ) * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))) := by gcongr
      exact mul_le_mul hlam hnsum (abs_nonneg _) (by positivity)
    calc ∑ d ∈ selbDset R z, |_|
        ≤ ∑ _d ∈ selbDset R z, (D₁ ^ 2 * (w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))))) :=
          Finset.sum_le_sum hd_bd
      _ = ((selbDset R z).card : ℝ) * (D₁ ^ 2 * (w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D₁ * (D₁ ^ 2 * (w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))))) := by gcongr
      _ = D₁ ^ 3 * w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ))) := by ring
  have hD3w : D₁ ^ 3 * w ≤ x ^ ((3 : ℝ) / 2) := by
    have h1 : D₁ ^ 3 ≤ x ^ ((3 : ℝ) / 4) := by
      calc D₁ ^ 3 ≤ (x ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) hD₁_le_x14 3
        _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    calc D₁ ^ 3 * w ≤ x ^ ((3 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) :=
          mul_le_mul h1 hw_le_x34 hw_pos.le (by positivity)
      _ = x ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hxpos]; norm_num
  have h1_le_y : 1 ≤ y * x ^ (-(2 : ℝ) / 5) := by
    calc (1 : ℝ) = x ^ ((2 : ℝ) / 5) * x ^ (-(2 : ℝ) / 5) := by
          rw [← Real.rpow_add hxpos, show (2 : ℝ) / 5 + -(2 : ℝ) / 5 = 0 by norm_num, Real.rpow_zero]
      _ ≤ y * x ^ (-(2 : ℝ) / 5) := by gcongr
  have hlog_le_x : Real.log y ≤ x := by
    calc Real.log y ≤ Real.log x := hlogy_le_x
      _ ≤ x := by linarith [Real.log_le_sub_one_of_pos hxpos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogy_pos]
  calc |selbT2 r R z x y y_lo w ε| * Real.log y
      ≤ (D₁ ^ 3 * w * (2 * (r : ℝ) ^ r * x ^ (-(3 : ℝ)))) * x :=
        mul_le_mul hT2_raw hlog_le_x hlogy_pos.le (by positivity)
    _ ≤ (x ^ ((3 : ℝ) / 2) * (2 * ((r : ℝ) ^ r + 1) * x ^ (-(3 : ℝ)))) * x := by
        have hrle : (r : ℝ) ^ r ≤ (r : ℝ) ^ r + 1 := by linarith
        gcongr
    _ = 2 * ((r : ℝ) ^ r + 1) * x ^ (-(1 : ℝ) / 2) * 1 := by
        have : x ^ ((3 : ℝ) / 2) * x ^ (-(3 : ℝ)) * x = x ^ (-(1 : ℝ) / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; norm_num
        calc x ^ ((3 : ℝ) / 2) * (2 * ((r : ℝ) ^ r + 1) * x ^ (-(3 : ℝ))) * x
            = 2 * ((r : ℝ) ^ r + 1) * (x ^ ((3 : ℝ) / 2) * x ^ (-(3 : ℝ)) * x) := by ring
          _ = 2 * ((r : ℝ) ^ r + 1) * x ^ (-(1 : ℝ) / 2) * 1 := by rw [this, mul_one]
    _ ≤ 2 * ((r : ℝ) ^ r + 1) * x ^ (-(1 : ℝ) / 2) * (y * x ^ (-(2 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left h1_le_y (by positivity)
    _ = (ε / 3) * (y / 2) * ((12 * ((r : ℝ) ^ r + 1) / ε) * x ^ (-(9 : ℝ) / 10)) := by
        have hx910 : x ^ (-(1 : ℝ) / 2) * x ^ (-(2 : ℝ) / 5) = x ^ (-(9 : ℝ) / 10) := by
          rw [← Real.rpow_add hxpos]; congr 1; norm_num
        calc 2 * ((r : ℝ) ^ r + 1) * x ^ (-(1 : ℝ) / 2) * (y * x ^ (-(2 : ℝ) / 5))
            = 2 * ((r : ℝ) ^ r + 1) * y * (x ^ (-(1 : ℝ) / 2) * x ^ (-(2 : ℝ) / 5)) := by ring
          _ = 2 * ((r : ℝ) ^ r + 1) * y * x ^ (-(9 : ℝ) / 10) := by rw [hx910]
          _ = (ε / 3) * (y / 2) * (12 * ((r : ℝ) ^ r + 1) / ε * x ^ (-(9 : ℝ) / 10)) := by
              field_simp [hε0.ne']; ring
    _ ≤ (ε / 3) * (y / 2) * 1 := mul_le_mul_of_nonneg_left hK2_bd (by positivity)
    _ = (ε / 3) * (y / 2) := mul_one _

private lemma T3_total_bound {C_vdc C_t3 ε x y y_lo w D₁ : ℝ} {r z : ℕ}
    (hCvdc_pos : 0 < C_vdc)
    (hvdc : ∀ (A : ℝ) (N N₁ : ℕ), 0 < A → 1 ≤ N → N < N₁ → N₁ ≤ 2 * N →
      ‖∑ n ∈ Finset.Ioc N N₁, eC (A / (n : ℝ))‖ ≤
        C_vdc * (Real.sqrt (A / (N : ℝ)) + ((N : ℝ) ^ 2) / A))
    (hCt3_pos : 0 < C_t3)
    (ht3 : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C_t3 * (n : ℝ) ^ (ε / 100))
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hr1 : 1 ≤ r)
    (hx1024 : 1024 ≤ x) (hy_ge : 16 ≤ y) (hy_hi_exp : y ≤ x ^ ((1 : ℝ) / 2))
    (hy_le_half : y ≤ x / 2) (hy_lo_gt1 : 1 < y_lo) (hy_lo_w : y_lo < w)
    (hw_le : w ≤ y ^ ((3 : ℝ) / 2)) (hw_lt_x : w < x) (hw_le_floor : w ≤ (⌊x⌋₊ : ℝ))
    (hD₁_16 : 16 ≤ D₁) (hD₁_ub : D₁ ≤ (y ^ 3 / x) ^ ((1 : ℝ) / 2) * x ^ (-2 * ε))
    (hD₁_le_x14 : D₁ ≤ x ^ ((1 : ℝ) / 4)) (hD₁_le_x : D₁ ≤ x) (hy_lo_div_D₁ : 2 ≤ y_lo / D₁)
    (hK3_bd : (12 * (6 * C_vdc * C_t3 ^ 4 * 64 * (10 / ε) ^ 3) / ε) * x ^ (-4 * ε / 25) ≤ 1) :
    |selbT3 r ⌊Real.sqrt D₁⌋₊ z x y y_lo w ε| ≤ ((ε / 3) / Real.log y) * (y / 2) := by
  set R : ℕ := ⌊Real.sqrt D₁⌋₊
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy_pos : 0 < y := by linarith
  have hw_pos : 0 < w := by linarith
  have hyx : y < x := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy_le_x : Real.log y ≤ Real.log x := Real.log_le_log hy_pos hyx.le
  have hfp := fWeight_props (x := x) hr1 hy_pos
  have hR1 : 1 ≤ R := Nat.le_floor (by
    have h4 : (4 : ℝ) ≤ Real.sqrt D₁ := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hD₁_16
    simpa using (by linarith : (1 : ℝ) ≤ Real.sqrt D₁))
  have hR2_le_D₁ : ((R ^ 2 : ℕ) : ℝ) ≤ D₁ := by
    have hRle : (R : ℝ) ≤ Real.sqrt D₁ := Nat.floor_le (Real.sqrt_nonneg D₁)
    calc ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; rfl
      _ ≤ (Real.sqrt D₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRle 2
      _ = D₁ := Real.sq_sqrt (by linarith)
  let Hmax : ℕ → ℕ := fun d => ⌊(d : ℝ) * w / y * x ^ ε⌋₊
  have hHmax_le : ∀ d ∈ selbDset R z, (Hmax d : ℝ) ≤ x := by
    intro d hd
    have hd_le_D₁ : (d : ℝ) ≤ D₁ :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2) hR2_le_D₁
    have hwy : w / y ≤ x ^ ((1 : ℝ) / 4) := by
      calc w / y ≤ y ^ ((3 : ℝ) / 2) / y := div_le_div_of_nonneg_right hw_le hy_pos.le
        _ = y ^ ((1 : ℝ) / 2) := by
            conv_lhs => rhs; rw [← Real.rpow_one y]
            rw [← Real.rpow_sub hy_pos]; norm_num
        _ ≤ (x ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hy_pos.le hy_hi_exp (by norm_num)
        _ = x ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hxpos.le]; norm_num
    calc (Hmax d : ℝ) ≤ (d : ℝ) * w / y * x ^ ε := Nat.floor_le (by positivity)
      _ = (d : ℝ) * (w / y) * x ^ ε := by ring
      _ ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 100) := by
          refine mul_le_mul (mul_le_mul (hd_le_D₁.trans hD₁_le_x14) hwy (by positivity) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hx1 hε1.le) (by positivity) (by positivity)
      _ = x ^ ((51 : ℝ) / 100) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; norm_num
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hT3_d_bd : ∀ d ∈ selbDset R z,
      |lamSelb R z d * ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
        ∑ h ∈ Finset.Icc 1 (selbHcut x y ε d n),
          (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re| ≤
      3 * C_vdc * (2 * Real.log x + 2) ^ 2 * ((d.divisors.card : ℝ) ^ 4) *
        (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x) := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd'.1).1
    have hdsqf : Squarefree d := (primorial_squarefree z).squarefree_of_dvd hd'.2
    have hd_le_D₁ : (d : ℝ) ≤ D₁ := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd'.1).2) hR2_le_D₁
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    let Y : ℕ → ℝ → ℂ := fun h t =>
      ∑ n ∈ (selbNset x y_lo w).filter (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
        ((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
          eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ))
    have hrew_d :
        ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
          ∑ h ∈ Finset.Icc 1 (selbHcut x y ε d n),
            (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re =
        (2 / (d : ℝ)) * ∑ h ∈ Finset.Icc 1 (Hmax d),
          (∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re := by
      have hstep1 : ∀ h ∈ Finset.Icc 1 (Hmax d),
          (∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re =
          ∑ n ∈ (selbNset x y_lo w).filter (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
            ((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) *
              (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re := by
        intro h _
        have hint_n : ∀ n ∈ (selbNset x y_lo w).filter
            (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
            Integrable (fun t : ℝ => (fWeight r x y t : ℂ) *
              (((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
                eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ)))) volume := by
          intro n _
          set c : ℝ := ((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w)
          have hcont : Continuous (fun t : ℝ => (fWeight r x y t : ℂ) *
              ((c : ℂ) * eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ)))) :=
            (Complex.continuous_ofReal.comp hfp.2.2.2.1).mul
              (continuous_const.mul (continuous_eC.comp (by fun_prop)))
          refine (hfp.2.2.2.2.1.norm.const_mul |c|).mono' hcont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => ?_)
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eC, mul_one]
          rw [mul_comm |c|]
        have hmul_sum : (fun t : ℝ => (fWeight r x y t : ℂ) * Y h t) =
            fun t : ℝ => ∑ n ∈ (selbNset x y_lo w).filter
              (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
              (fWeight r x y t : ℂ) *
                (((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
                  eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ))) := by
          ext t; simp only [Y, Finset.mul_sum]
        rw [hmul_sum, (integral_sum_finset _ _ hint_n).2, Complex.re_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
        have hgmul : (Nat.gcd d n : ℝ) * (Nat.lcm d n : ℝ) = (d : ℝ) * (n : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d n
        have hlcm0 : (Nat.lcm d n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero (by omega) (by omega)
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hphase : ∀ t : ℝ, ((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ) =
            ((h : ℝ) / (Nat.lcm d n : ℝ)) * t := fun t => by
          field_simp [hdpos.ne', hn0, hlcm0]
          calc (h : ℝ) * t * (Nat.gcd d n : ℝ) * (Nat.lcm d n : ℝ)
              = ((h : ℝ) * t) * ((Nat.gcd d n : ℝ) * (Nat.lcm d n : ℝ)) := by ring
            _ = ((h : ℝ) * t) * ((d : ℝ) * (n : ℝ)) := by rw [hgmul]
            _ = (h : ℝ) * t * (d : ℝ) * (n : ℝ) := by ring
        have hpull : (∫ t : ℝ, (fWeight r x y t : ℂ) *
            (((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
              eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ)))) =
            ((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
              fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ)) := by
          unfold fTransform
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [hphase t]; ring
        rw [hpull, Complex.re_ofReal_mul]
      rw [Finset.sum_congr rfl hstep1, Finset.mul_sum]
      have hswap_nh :
          ∑ h ∈ Finset.Icc 1 (Hmax d), (2 / (d : ℝ)) *
            ∑ n ∈ (selbNset x y_lo w).filter (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
              ((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) *
                (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re =
          ∑ n ∈ selbNset x y_lo w, ∑ h ∈ (Finset.Icc 1 (Hmax d)).filter
              (fun h : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
            (2 / (d : ℝ)) * (((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) *
              (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re) := by
        calc _ = ∑ h ∈ Finset.Icc 1 (Hmax d), ∑ n ∈ selbNset x y_lo w,
              if (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ) then
                (2 / (d : ℝ)) * (((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) *
                  (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re) else 0 := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
          _ = ∑ n ∈ selbNset x y_lo w, ∑ h ∈ Finset.Icc 1 (Hmax d),
              if (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ) then
                (2 / (d : ℝ)) * (((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) *
                  (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re) else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun n _ => (Finset.sum_filter _ _).symm
      rw [hswap_nh]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hnw : (n : ℝ) < w := (Finset.mem_filter.mp hn).2.2
      have hHflt : (Finset.Icc 1 (Hmax d)).filter
          (fun h : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)) =
          Finset.Icc 1 (selbHcut x y ε d n) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hxep : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
        have hiff : (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ) ↔ h ≤ selbHcut x y ε d n := by
          rw [selbHcut, Nat.le_floor_iff (by positivity), Real.rpow_neg hxpos.le]
          constructor
          · intro hle
            have h1 := mul_le_mul_of_nonneg_right hle hxep.le
            rw [mul_assoc, inv_mul_cancel₀ hxep.ne', mul_one] at h1
            have h2 := div_le_div_of_nonneg_right h1 hy_pos.le
            rw [mul_div_cancel_right₀ _ hy_pos.ne'] at h2
            rwa [mul_div_right_comm] at h2
          · intro hle
            have h1 := mul_le_mul_of_nonneg_right hle hy_pos.le
            rw [mul_right_comm, div_mul_cancel₀ _ hy_pos.ne'] at h1
            have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hxep.le)
            rw [mul_assoc (Nat.lcm d n : ℝ), mul_inv_cancel₀ hxep.ne', mul_one] at h2
            exact h2
        have hHcut_le : selbHcut x y ε d n ≤ Hmax d := by
          refine Nat.floor_mono ?_
          have hlcm_le : (Nat.lcm d n : ℝ) ≤ (d : ℝ) * w := by
            have h1 : Nat.lcm d n ≤ d * n :=
              Nat.le_of_dvd (Nat.mul_pos hd1 hn1)
                (Nat.lcm_dvd (dvd_mul_right d n) (dvd_mul_left n d))
            calc (Nat.lcm d n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast h1
              _ = (d : ℝ) * (n : ℝ) := by push_cast; rfl
              _ ≤ (d : ℝ) * w := by gcongr
          gcongr
        rw [hiff]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 hHcut_le⟩, h2⟩
      rw [hHflt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hgmul : (Nat.gcd d n : ℝ) * (Nat.lcm d n : ℝ) = (d : ℝ) * (n : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d n
      have hlcm0 : (Nat.lcm d n : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero (by omega) (by omega)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hrat : (2 / (d : ℝ)) * ((Nat.gcd d n : ℝ) / (n : ℝ)) = 2 / (Nat.lcm d n : ℝ) := by
        field_simp [hdpos.ne', hn0, hlcm0]; linarith
      calc (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
            (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re
          = (1 - Real.log (n : ℝ) / Real.log w) *
              ((2 / (d : ℝ)) * ((Nat.gcd d n : ℝ) / (n : ℝ))) *
              (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re := by rw [hrat]
        _ = (2 / (d : ℝ)) * (((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) *
              (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re) := by ring
    rw [hrew_d, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (d : ℝ))]
    have hdiv_d : 2 ≤ y_lo / (d : ℝ) :=
      hy_lo_div_D₁.trans (div_le_div_of_nonneg_left (by linarith) hdpos hd_le_D₁)
    have hYh_int : ∀ h ∈ Finset.Icc 1 (Hmax d),
        |(∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re| ≤
        (y / 2) * (3 * C_vdc * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) *
          (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
            ((d : ℝ) * w) / ((h : ℝ) * x))) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      set B : ℝ := 3 * C_vdc * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) *
        (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
          ((d : ℝ) * w) / ((h : ℝ) * x))
      have hB_nn : 0 ≤ B := by positivity
      have hpt : ∀ t : ℝ, ‖(fWeight r x y t : ℂ) * Y h t‖ ≤ fWeight r x y t * B := by
        intro t
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfp.1 t)]
        by_cases ht : x - y ≤ t ∧ t ≤ x
        · exact mul_le_mul_of_nonneg_left
            (T3_inner_Y_bound hCvdc_pos hvdc hdsqf hh1 (by linarith) hy_pos hy_le_half
              hy_lo_gt1 hy_lo_w hw_le_floor hw_lt_x.le hdiv_d ht.1 ht.2 hε0) (hfp.1 t)
        · have hout : t ≤ x - y ∨ x ≤ t := by
            by_contra hcon; push Not at hcon; exact ht ⟨hcon.1.le, hcon.2.le⟩
          rw [hfp.2.2.1 t hout, zero_mul, zero_mul]
      have hint_norm : Integrable (fun t : ℝ => ‖(fWeight r x y t : ℂ) * Y h t‖) volume := by
        have hcontY : Continuous (Y h) :=
          continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_eC.comp (by fun_prop))
        have hcont : Continuous (fun t : ℝ => ‖(fWeight r x y t : ℂ) * Y h t‖) :=
          ((Complex.continuous_ofReal.comp hfp.2.2.2.1).mul hcontY).norm
        refine (hfp.2.2.2.2.1.mul_const B).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt t
      calc |(∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re|
          ≤ ‖∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t‖ := Complex.abs_re_le_norm _
        _ ≤ ∫ t : ℝ, ‖(fWeight r x y t : ℂ) * Y h t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, fWeight r x y t * B :=
            integral_mono hint_norm (hfp.2.2.2.2.1.mul_const B) hpt
        _ = (∫ t : ℝ, fWeight r x y t) * B := integral_mul_const _ _
        _ = (y / 2) * B := by rw [hfp.2.2.2.2.2]
    have hharm : ∑ h ∈ Finset.Icc 1 (Hmax d), (1 / (h : ℝ)) ≤ 2 * Real.log x + 2 := by
      by_cases hH0 : Hmax d = 0
      · simp only [hH0, show Finset.Icc 1 0 = ∅ by rfl, Finset.sum_empty]
        positivity
      · have h1 := harmonic_le_one_add_log (show 1 ≤ Hmax d by omega)
        have h2 : Real.log (Hmax d : ℝ) ≤ Real.log x :=
          Real.log_le_log (by positivity) (hHmax_le d hd)
        linarith
    have hsum_h : |∑ h ∈ Finset.Icc 1 (Hmax d), (∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re| ≤
        (y / 2) * (3 * C_vdc * (2 * Real.log x + 2) ^ 2 * ((d.divisors.card : ℝ) ^ 2) * (d : ℝ) *
          ((1 / y) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + w / x)) := by
      calc |∑ h ∈ Finset.Icc 1 (Hmax d), (∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re|
          ≤ ∑ h ∈ Finset.Icc 1 (Hmax d), |(∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ h ∈ Finset.Icc 1 (Hmax d),
            (y / 2) * (3 * C_vdc * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) *
              (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
                ((d : ℝ) * w) / ((h : ℝ) * x))) := Finset.sum_le_sum hYh_int
        _ = (∑ h ∈ Finset.Icc 1 (Hmax d), (1 / (h : ℝ))) *
            ((y / 2) * (3 * C_vdc * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) * (d : ℝ) *
              ((1 / y) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + w / x))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => by ring
        _ ≤ (2 * Real.log x + 2) *
            ((y / 2) * (3 * C_vdc * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) * (d : ℝ) *
              ((1 / y) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + w / x))) :=
            mul_le_mul_of_nonneg_right hharm (by positivity)
        _ = (y / 2) * (3 * C_vdc * (2 * Real.log x + 2) ^ 2 * ((d.divisors.card : ℝ) ^ 2) * (d : ℝ) *
              ((1 / y) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + w / x)) := by ring
    have hlam_bd : |lamSelb R z d| ≤ (d.divisors.card : ℝ) ^ 2 := abs_lamSelb_le_tau_sq hR1
    calc |lamSelb R z d| * ((2 / (d : ℝ)) *
          |∑ h ∈ Finset.Icc 1 (Hmax d), (∫ t : ℝ, (fWeight r x y t : ℂ) * Y h t).re|)
        ≤ ((d.divisors.card : ℝ) ^ 2) * ((2 / (d : ℝ)) *
            ((y / 2) * (3 * C_vdc * (2 * Real.log x + 2) ^ 2 * ((d.divisors.card : ℝ) ^ 2) * (d : ℝ) *
              ((1 / y) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + w / x)))) :=
          mul_le_mul hlam_bd (mul_le_mul_of_nonneg_left hsum_h (by positivity))
            (by positivity) (by positivity)
      _ = 3 * C_vdc * (2 * Real.log x + 2) ^ 2 * ((d.divisors.card : ℝ) ^ 4) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x) := by
          field_simp [hdpos.ne', hy_pos.ne']
  have hDcard : ((selbDset R z).card : ℝ) ≤ D₁ := by
    have h1 : (selbDset R z).card ≤ (Finset.Icc 1 (R ^ 2)).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 (R ^ 2)).card = R ^ 2 := by simp
    calc ((selbDset R z).card : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (h2 ▸ h1)
      _ ≤ D₁ := hR2_le_D₁
  have hD1_term1 : D₁ * (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) ≤ y * x ^ (-ε / 2) := by
    have hsq : (y ^ 3 / x) ^ ((1 : ℝ) / 2) * Real.sqrt (x / y) = y := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      have : (y ^ 3 / x) * (x / y) = y ^ 2 := by field_simp [hxpos.ne', hy_pos.ne']
      rw [this, Real.sqrt_sq hy_pos.le]
    calc D₁ * (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2))
        ≤ ((y ^ 3 / x) ^ ((1 : ℝ) / 2) * x ^ (-2 * ε)) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) :=
          mul_le_mul_of_nonneg_right hD₁_ub (by positivity)
      _ = ((y ^ 3 / x) ^ ((1 : ℝ) / 2) * Real.sqrt (x / y)) *
            (x ^ (-2 * ε) * x ^ ((3 : ℝ) * ε / 2)) := by ring
      _ = y * x ^ (-ε / 2) := by
          rw [hsq, ← Real.rpow_add hxpos]; congr 2; ring
  have hD1_term2 : D₁ * (y * w / x) ≤ y * x ^ (-ε / 2) := by
    have hDw : D₁ * w / x ≤ x ^ (-2 * ε) := by
      have h1 : (y ^ 3 / x) ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) / x = y ^ 3 * x ^ (-(3 : ℝ) / 2) := by
        rw [Real.div_rpow (by positivity) hxpos.le,
          show (y ^ 3) ^ ((1 : ℝ) / 2) = y ^ ((3 : ℝ) / 2) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num]
        have hy3 : y ^ ((3 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) = y ^ (3 : ℕ) := by
          rw [← Real.rpow_add hy_pos]; norm_num
        have hx32 : (x ^ ((1 : ℝ) / 2) * x)⁻¹ = x ^ (-(3 : ℝ) / 2) := by
          conv_lhs => arg 1; rhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hxpos, ← Real.rpow_neg hxpos.le]; congr 1; norm_num
        calc y ^ ((3 : ℝ) / 2) / x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) / x
            = (y ^ ((3 : ℝ) / 2) * y ^ ((3 : ℝ) / 2)) * (x ^ ((1 : ℝ) / 2) * x)⁻¹ := by
              field_simp [hxpos.ne', (Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 2)).ne']
          _ = y ^ 3 * x ^ (-(3 : ℝ) / 2) := by rw [hy3, hx32]
      have hy3_le : y ^ 3 ≤ x ^ ((3 : ℝ) / 2) := by
        calc y ^ 3 ≤ (x ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) := pow_le_pow_left₀ hy_pos.le hy_hi_exp 3
          _ = x ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hy3x : y ^ 3 * x ^ (-(3 : ℝ) / 2) ≤ 1 := by
        calc y ^ 3 * x ^ (-(3 : ℝ) / 2) ≤ x ^ ((3 : ℝ) / 2) * x ^ (-(3 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hy3_le (by positivity)
          _ = 1 := by
              rw [← Real.rpow_add hxpos, show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
      calc D₁ * w / x ≤ ((y ^ 3 / x) ^ ((1 : ℝ) / 2) * x ^ (-2 * ε)) * y ^ ((3 : ℝ) / 2) / x := by
            gcongr
        _ = ((y ^ 3 / x) ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) / x) * x ^ (-2 * ε) := by ring
        _ = (y ^ 3 * x ^ (-(3 : ℝ) / 2)) * x ^ (-2 * ε) := by rw [h1]
        _ ≤ 1 * x ^ (-2 * ε) := mul_le_mul_of_nonneg_right hy3x (by positivity)
        _ = x ^ (-2 * ε) := one_mul _
    have hexp : x ^ (-2 * ε) ≤ x ^ (-ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc D₁ * (y * w / x) = y * (D₁ * w / x) := by ring
      _ ≤ y * x ^ (-2 * ε) := mul_le_mul_of_nonneg_left hDw hy_pos.le
      _ ≤ y * x ^ (-ε / 2) := mul_le_mul_of_nonneg_left hexp hy_pos.le
  have hT3_raw :
      |selbT3 r R z x y y_lo w ε| ≤
      6 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * y * x ^ (-23 * ε / 50) := by
    unfold selbT3
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hd_bd2 : ∀ d ∈ selbDset R z,
        |lamSelb R z d * ∑ n ∈ selbNset x y_lo w, (1 - Real.log (n : ℝ) / Real.log w) * (2 / (Nat.lcm d n : ℝ)) *
          ∑ h ∈ Finset.Icc 1 (selbHcut x y ε d n),
            (fTransform (fWeight r x y) ((h : ℝ) / (Nat.lcm d n : ℝ))).re| ≤
        3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
          (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hd_le_x : (d : ℝ) ≤ x :=
        le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
          hR2_le_D₁) hD₁_le_x
      have htau4 : (d.divisors.card : ℝ) ^ 4 ≤ C_t3 ^ 4 * x ^ (ε / 25) := by
        have hdpow : ((d : ℝ) ^ (ε / 100)) ^ (4 : ℕ) = (d : ℝ) ^ (ε / 25) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; congr 1; ring
        calc (d.divisors.card : ℝ) ^ 4 ≤ (C_t3 * (d : ℝ) ^ (ε / 100)) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (ht3 d hd1) 4
          _ = C_t3 ^ 4 * ((d : ℝ) ^ (ε / 100)) ^ (4 : ℕ) := mul_pow _ _ _
          _ = C_t3 ^ 4 * (d : ℝ) ^ (ε / 25) := by rw [hdpow]
          _ ≤ C_t3 ^ 4 * x ^ (ε / 25) := by gcongr
      refine (hT3_d_bd d hd).trans ?_
      calc 3 * C_vdc * (2 * Real.log x + 2) ^ 2 * ((d.divisors.card : ℝ) ^ 4) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x)
          ≤ 3 * C_vdc * (2 * Real.log x + 2) ^ 2 * (C_t3 ^ 4 * x ^ (ε / 25)) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x) := by gcongr
        _ = 3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x) := by ring
    calc ∑ d ∈ selbDset R z, |_|
        ≤ ∑ _d ∈ selbDset R z, (3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x)) := Finset.sum_le_sum hd_bd2
      _ = ((selbDset R z).card : ℝ) * (3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D₁ * (3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
            (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) + y * w / x)) := by gcongr
      _ = 3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
            (D₁ * (Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) + D₁ * (y * w / x)) := by ring
      _ ≤ 3 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * x ^ (ε / 25) *
            (y * x ^ (-ε / 2) + y * x ^ (-ε / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hD1_term1 hD1_term2) (by positivity)
      _ = 6 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * y * (x ^ (ε / 25) * x ^ (-ε / 2)) := by
          ring
      _ = 6 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * y * x ^ (-23 * ε / 50) := by
          rw [← Real.rpow_add hxpos]; congr 2; ring
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogx_rpow : Real.log x ≤ (10 / ε) * x ^ (ε / 10) := by
    have h := log_le_rpow_div hx1 (show 0 < ε / 10 by positivity)
    have hrew : x ^ (ε / 10) / (ε / 10) = (10 / ε) * x ^ (ε / 10) := by field_simp [hε0.ne']
    linarith
  have hlog_cube : (2 * Real.log x + 2) ^ 2 * Real.log x ≤
      64 * (10 / ε) ^ 3 * x ^ ((3 : ℝ) * ε / 10) := by
    have h1 : 2 * Real.log x + 2 ≤ 4 * Real.log x := by linarith
    have hxpow3 : (x ^ (ε / 10)) ^ (3 : ℕ) = x ^ ((3 : ℝ) * ε / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; ring
    calc (2 * Real.log x + 2) ^ 2 * Real.log x
        ≤ (4 * Real.log x) ^ 2 * Real.log x := by gcongr
      _ = 16 * (Real.log x) ^ 3 := by ring
      _ ≤ 64 * (Real.log x) ^ 3 := by
          have : 0 ≤ (Real.log x) ^ 3 := by positivity
          linarith
      _ ≤ 64 * ((10 / ε) * x ^ (ε / 10)) ^ 3 := by gcongr
      _ = 64 * (10 / ε) ^ 3 * (x ^ (ε / 10)) ^ (3 : ℕ) := by ring
      _ = 64 * (10 / ε) ^ 3 * x ^ ((3 : ℝ) * ε / 10) := by rw [hxpow3]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogy_pos]
  calc |selbT3 r R z x y y_lo w ε| * Real.log y
      ≤ (6 * C_vdc * C_t3 ^ 4 * (2 * Real.log x + 2) ^ 2 * y * x ^ (-23 * ε / 50)) * Real.log x :=
        mul_le_mul hT3_raw hlogy_le_x hlogy_pos.le (by positivity)
    _ = 6 * C_vdc * C_t3 ^ 4 * ((2 * Real.log x + 2) ^ 2 * Real.log x) * y * x ^ (-23 * ε / 50) := by
        ring
    _ ≤ 6 * C_vdc * C_t3 ^ 4 * (64 * (10 / ε) ^ 3 * x ^ ((3 : ℝ) * ε / 10)) * y * x ^ (-23 * ε / 50) := by
        gcongr
    _ = (6 * C_vdc * C_t3 ^ 4 * 64 * (10 / ε) ^ 3) * y *
          (x ^ ((3 : ℝ) * ε / 10) * x ^ (-23 * ε / 50)) := by ring
    _ = (6 * C_vdc * C_t3 ^ 4 * 64 * (10 / ε) ^ 3) * y * x ^ (-4 * ε / 25) := by
        rw [← Real.rpow_add hxpos]; congr 2; ring
    _ = (ε / 6) * (y / 2) * ((12 * (6 * C_vdc * C_t3 ^ 4 * 64 * (10 / ε) ^ 3) / ε) * x ^ (-4 * ε / 25)) := by
        field_simp [hε0.ne']; ring
    _ ≤ (ε / 6) * (y / 2) * 1 := mul_le_mul_of_nonneg_left hK3_bd (by positivity)
    _ ≤ (ε / 3) * (y / 2) := by
        have : 0 ≤ ε * (y / 2) := by positivity
        linarith

/-! ### 4. Main Theorem: Lemma 6 of Iwaniec–Laborde (1981) -/

/-- **Lemma 6 of Iwaniec–Laborde (1981)** (2-dimensional Selberg upper-bound sieve on
    `T(A, z; y_lo, w)`): assuming the `(1/2, 1/2)` van der Corput bound `VdcInvProp`, for any
    `0 < ε < 1/100` and smoothing order `r ≥ ⌈3 / ε⌉₊ + 4`, there exists `X₀ ≥ 16` such that
    for all `x ≥ X₀` and parameters in the short-interval regime,
    `∑_{y_lo ≤ p < w} (1 - log p / log w) S(A_p, z) ≤ ((2 log(w / y_lo) / log D₁)^2 / log w + ε / log y) * (y / 2)`. -/
theorem selberg_two_dim_bound (hVDC : VdcInvProp)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100)
    {r : ℕ} (hr : ⌈3 / ε⌉₊ + 4 ≤ r) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ (x y y_lo w D₁ : ℝ) (z : ℕ),
        X₀ ≤ x →
        x ^ ((2 : ℝ) / 5) ≤ y →
        y ≤ x ^ ((1 : ℝ) / 2) →
        y * x ^ (-(1 : ℝ) / 100) ≤ y_lo →
        y_lo < w →
        w ≤ y ^ ((3 : ℝ) / 2) →
        16 ≤ D₁ →
        D₁ ≤ (y ^ 3 / x) ^ ((1 : ℝ) / 2) * x ^ (-2 * ε) →
        D₁ ≤ (z : ℝ) ^ 2 →
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ y_lo ≤ (p : ℝ) ∧ (p : ℝ) < w),
            (1 - Real.log (p : ℝ) / Real.log w) * siftSum (fWeight r x y) ⌊x⌋₊ p z ≤
          ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w + ε / Real.log y) * (y / 2) := by
  rcases hVDC with ⟨C_vdc, hCvdc_pos, hvdc⟩
  obtain ⟨C_t1, hCt1_pos, ht1⟩ := tau_le_rpow (1 / 100 : ℝ) (by norm_num)
  obtain ⟨C_t3, hCt3_pos, ht3⟩ := tau_le_rpow (ε / 100) (by positivity)
  let K1 : ℝ := 120 * C_t1 ^ 4 / ε
  let K2 : ℝ := 12 * ((r : ℝ) ^ r + 1) / ε
  let K3 : ℝ := 12 * (6 * C_vdc * C_t3 ^ 4 * 64 * (10 / ε) ^ 3) / ε
  let X₀ : ℝ := max (max 1024 (K1 ^ ((100 : ℝ) / 13)))
    (max (K2 ^ ((10 : ℝ) / 9)) (K3 ^ ((25 : ℝ) / (4 * ε))))
  have hX₀_1024 : 1024 ≤ X₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨X₀, by linarith, fun x y y_lo w D₁ z hx hy_lo_exp hy_hi_exp hy_lo_ge hy_lo_w hw_le hD₁_16 hD₁_ub hD₁_z => ?_⟩
  have hx1024 : 1024 ≤ x := hX₀_1024.trans hx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hy_ge_16 : 16 ≤ y := by
    calc (16 : ℝ) = (1024 : ℝ) ^ ((2 : ℝ) / 5) := by
          rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ ((2 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hx1024 (by norm_num)
      _ ≤ y := hy_lo_exp
  have hy_pos : 0 < y := by linarith
  have hy_le_half : y ≤ x / 2 := by
    have hsqrt_le : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (Real.sqrt x) ^ 2 ≤ (x / 2) ^ 2 := by
        rw [Real.sq_sqrt hxpos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg x]
    exact hy_hi_exp.trans hsqrt_le
  have hyx : y < x := by linarith
  have hy_lo_gt1 : 1 < y_lo := by
    have h1 : x ^ ((39 : ℝ) / 100) ≤ y_lo := by
      calc x ^ ((39 : ℝ) / 100) = x ^ ((2 : ℝ) / 5) * x ^ (-(1 : ℝ) / 100) := by
            rw [← Real.rpow_add hxpos]; congr 1; norm_num
        _ ≤ y * x ^ (-(1 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right hy_lo_exp (Real.rpow_nonneg hxpos.le _)
        _ ≤ y_lo := hy_lo_ge
    have h2 : (1 : ℝ) < x ^ ((39 : ℝ) / 100) := Real.one_lt_rpow (by linarith) (by norm_num)
    linarith
  have hw_le_x34 : w ≤ x ^ ((3 : ℝ) / 4) := by
    calc w ≤ y ^ ((3 : ℝ) / 2) := hw_le
      _ ≤ (x ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hy_pos.le hy_hi_exp (by norm_num)
      _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul hxpos.le]; norm_num
  have hw_lt_x : w < x := by
    have h1 : x ^ ((3 : ℝ) / 4) < x ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    exact lt_of_le_of_lt hw_le_x34 h1
  have hw_le_floor : w ≤ (⌊x⌋₊ : ℝ) := by
    have hx34 : x ^ ((3 : ℝ) / 4) ≤ x - 1 := by
      have h4 : (2 : ℝ) * x ^ ((3 : ℝ) / 4) ≤ x := by
        have h1 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
          calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        calc (2 : ℝ) * x ^ ((3 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by gcongr
          _ = x ^ ((1 : ℝ) / 4 + (3 : ℝ) / 4) := (Real.rpow_add hxpos _ _).symm
          _ = x := by norm_num
      have hpos34 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    have hfl : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    linarith [hw_le_x34]
  have hD₁_le_yx : D₁ ≤ y * x ^ (-(1 : ℝ) / 4) := by
    have hxneg : x ^ (-2 * ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h1 : D₁ ≤ (y ^ 3 / x) ^ ((1 : ℝ) / 2) := by
      calc D₁ ≤ (y ^ 3 / x) ^ ((1 : ℝ) / 2) * x ^ (-2 * ε) := hD₁_ub
        _ ≤ (y ^ 3 / x) ^ ((1 : ℝ) / 2) * 1 :=
            mul_le_mul_of_nonneg_left hxneg (Real.rpow_nonneg (by positivity) _)
        _ = (y ^ 3 / x) ^ ((1 : ℝ) / 2) := mul_one _
    have h2 : (y ^ 3 / x) ^ ((1 : ℝ) / 2) = y * (y / x) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have : y ^ 3 / x = y ^ 2 * (y / x) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy_pos.le]
    have h3 : (y / x) ^ ((1 : ℝ) / 2) ≤ x ^ (-(1 : ℝ) / 4) := by
      have hyx_le : y / x ≤ x ^ (-(1 : ℝ) / 2) := by
        rw [div_le_iff₀ hxpos, show x ^ (-(1 : ℝ) / 2) * x = x ^ ((1 : ℝ) / 2) by
          conv_rhs => rw [show ((1 : ℝ) / 2) = -(1 : ℝ) / 2 + 1 by norm_num]
          rw [Real.rpow_add hxpos, Real.rpow_one]]
        exact hy_hi_exp
      calc (y / x) ^ ((1 : ℝ) / 2) ≤ (x ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hyx_le (by norm_num)
        _ = x ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_mul hxpos.le]; norm_num
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hy_pos.le)
  have hD₁_le_x14 : D₁ ≤ x ^ ((1 : ℝ) / 4) := by
    calc D₁ ≤ y * x ^ (-(1 : ℝ) / 4) := hD₁_le_yx
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 4) := by gcongr
      _ = x ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hxpos]; norm_num
  have hD₁_le_x : D₁ ≤ x := by
    calc D₁ ≤ x ^ ((1 : ℝ) / 4) := hD₁_le_x14
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hy_lo_div_D₁ : 2 ≤ y_lo / D₁ := by
    have hx625 : (2 : ℝ) ≤ x ^ ((6 : ℝ) / 25) := by
      calc (2 : ℝ) = (2 : ℝ) ^ ((1 : ℝ)) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((12 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (1024 : ℝ) ^ ((6 : ℝ) / 25) := by
            rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ ((6 : ℝ) / 25) := Real.rpow_le_rpow (by positivity) hx1024 (by norm_num)
    rw [le_div_iff₀ (by linarith : 0 < D₁)]
    calc 2 * D₁ ≤ x ^ ((6 : ℝ) / 25) * (y * x ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul hx625 hD₁_le_yx (by linarith) (by positivity)
      _ = y * (x ^ ((6 : ℝ) / 25) * x ^ (-(1 : ℝ) / 4)) := by ring
      _ = y * x ^ (-(1 : ℝ) / 100) := by rw [← Real.rpow_add hxpos]; congr 2; norm_num
      _ ≤ y_lo := hy_lo_ge
  have hK1_bd : K1 * x ^ (-(13 : ℝ) / 100) ≤ 1 := by
    have hK1_pos : 0 < K1 := by positivity
    have hX1 : (K1 / 1) ^ (1 / ((13 : ℝ) / 100)) ≤ X₀ := by
      rw [div_one, show (1 : ℝ) / ((13 : ℝ) / 100) = (100 : ℝ) / 13 by norm_num]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [show -(13 : ℝ) / 100 = -((13 : ℝ) / 100) by ring]
    exact rpow_neg_le_of_ge hK1_pos (by norm_num) hX1 hx (by linarith)
  have hK2_bd : K2 * x ^ (-(9 : ℝ) / 10) ≤ 1 := by
    have hK2_pos : 0 < K2 := by positivity
    have hX2 : (K2 / 1) ^ (1 / ((9 : ℝ) / 10)) ≤ X₀ := by
      rw [div_one, show (1 : ℝ) / ((9 : ℝ) / 10) = (10 : ℝ) / 9 by norm_num]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    rw [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring]
    exact rpow_neg_le_of_ge hK2_pos (by norm_num) hX2 hx (by linarith)
  have hK3_bd : K3 * x ^ (-4 * ε / 25) ≤ 1 := by
    have hK3_pos : 0 < K3 := by positivity
    have hX3 : (K3 / 1) ^ (1 / (4 * ε / 25)) ≤ X₀ := by
      rw [div_one, show (1 : ℝ) / (4 * ε / 25) = (25 : ℝ) / (4 * ε) by field_simp [hε0.ne']]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hneg : -(4 * ε / 25) = -4 * ε / 25 := by ring
    rw [← hneg]
    exact rpow_neg_le_of_ge hK3_pos (by positivity) hX3 hx (by linarith)
  have hR1 : 1 ≤ ⌊Real.sqrt D₁⌋₊ := Nat.le_floor (by
    have h4 : (4 : ℝ) ≤ Real.sqrt D₁ := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hD₁_16
    simpa using (by linarith : (1 : ℝ) ≤ Real.sqrt D₁))
  have hsieve := sieve_step_bound (x := x) (z := z) hr1 hR1 hy_pos hy_lo_gt1 hy_lo_w
  have hpoiss := poisson_split_eq (r := r) (R := ⌊Real.sqrt D₁⌋₊) (z := z)
    (y_lo := y_lo) (w := w) (ε := ε) hr2 hy_pos hyx
  have hT1 := T1_total_bound (z := z) hε0 hCt1_pos ht1 hx1 hy_ge_16 hyx hy_lo_gt1 hy_lo_w
    hw_le_floor hy_lo_ge hD₁_16 hD₁_z hD₁_le_yx hD₁_le_x14 hy_lo_div_D₁ hK1_bd
  have hT2 := T2_total_bound (z := z) hε0 hr hx1 hy_ge_16 hy_lo_exp hyx hy_lo_gt1 hy_lo_w
    hw_le_x34 hD₁_16 hD₁_le_x14 hK2_bd
  have hT3 := T3_total_bound (z := z) hCvdc_pos hvdc hCt3_pos ht3 hε0 hε1 hr1 hx1024
    hy_ge_16 hy_hi_exp hy_le_half hy_lo_gt1 hy_lo_w hw_le hw_lt_x hw_le_floor
    hD₁_16 hD₁_ub hD₁_le_x14 hD₁_le_x hy_lo_div_D₁ hK3_bd
  have hT2_le := (le_abs_self _).trans hT2
  have hT3_le := (le_abs_self _).trans hT3
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ y_lo ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - Real.log (p : ℝ) / Real.log w) * siftSum (fWeight r x y) ⌊x⌋₊ p z
      ≤ selbT1 ⌊Real.sqrt D₁⌋₊ z x y y_lo w +
          selbT2 r ⌊Real.sqrt D₁⌋₊ z x y y_lo w ε +
          selbT3 r ⌊Real.sqrt D₁⌋₊ z x y y_lo w ε := hsieve.trans_eq hpoiss
    _ ≤ ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w + (ε / 3) / Real.log y) * (y / 2) +
          ((ε / 3) / Real.log y) * (y / 2) + ((ε / 3) / Real.log y) * (y / 2) :=
        (add_le_add (add_le_add hT1 hT2_le) hT3_le)
    _ = ((2 * Real.log (w / y_lo) / Real.log D₁) ^ 2 / Real.log w + ε / Real.log y) * (y / 2) := by
        ring

end

end IwaniecLaborde
