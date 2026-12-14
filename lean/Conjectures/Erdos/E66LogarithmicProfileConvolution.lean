import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace E66LogProfileConvAux

private noncomputable def f (n : ℝ) (x : ℝ) : ℝ := 1 / Real.sqrt (x * (n - x))

private noncomputable def F (n : ℝ) (x : ℝ) : ℝ := 2 * Real.arcsin (Real.sqrt (x / n))

private lemma hasDerivAt_F {n x : ℝ} (hn : 0 < n) (hx0 : 0 < x) (hxn : x < n) :
    HasDerivAt (F n) (f n x) x := by
  have hdiv_pos : 0 < x / n := div_pos hx0 hn
  have hdiv_lt : x / n < 1 := (div_lt_one hn).mpr hxn
  have hsqrt_pos : 0 < Real.sqrt (x / n) := Real.sqrt_pos.mpr hdiv_pos
  have hsqrt_lt : Real.sqrt (x / n) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hdiv_lt
  have h1 : HasDerivAt (fun t : ℝ => t / n) (1 / n) x := (hasDerivAt_id x).div_const n
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t / n)) ((1 / n) / (2 * Real.sqrt (x / n))) x := by
    have hs : HasDerivAt (fun t : ℝ => Real.sqrt (t / n)) (1 / (2 * Real.sqrt (x / n)) * (1 / n)) x :=
      (Real.hasDerivAt_sqrt hdiv_pos.ne').comp x h1
    exact hs.congr_deriv (by ring)
  have hne1 : Real.sqrt (x / n) ≠ -1 := by linarith
  have hne2 : Real.sqrt (x / n) ≠ 1 := hsqrt_lt.ne
  have h3 : HasDerivAt (fun t : ℝ => Real.arcsin (Real.sqrt (t / n)))
      ((1 / Real.sqrt (1 - Real.sqrt (x / n) ^ 2)) * ((1 / n) / (2 * Real.sqrt (x / n)))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arcsin hne1 hne2).comp x h2
  have h4 := h3.const_mul 2
  unfold F
  convert h4 using 1
  rw [Real.sq_sqrt hdiv_pos.le]
  have hsub : 1 - x / n = (n - x) / n := by field_simp [hn.ne']
  rw [hsub]
  have hprod : Real.sqrt ((n - x) / n) * Real.sqrt (x / n) = Real.sqrt (x * (n - x)) / n := by
    rw [← Real.sqrt_mul (div_nonneg (by linarith) hn.le)]
    have hmul : (n - x) / n * (x / n) = x * (n - x) / n ^ 2 := by ring
    rw [hmul, Real.sqrt_div (mul_nonneg hx0.le (by linarith)), Real.sqrt_sq hn.le]
  dsimp only [f]
  have hprod_ne : Real.sqrt ((n - x) / n) * Real.sqrt (x / n) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (div_pos (by linarith) hn)).ne' hsqrt_pos.ne'
  have hsq_ne : Real.sqrt (x * (n - x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hx0 (by linarith))).ne'
  have hnx : 0 < n - x := by linarith
  have hsq_nx : Real.sqrt ((n - x) / n) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hnx hn)).ne'
  calc 1 / Real.sqrt (x * (n - x))
      = 1 / (n * (Real.sqrt (x * (n - x)) / n)) := by field_simp [hn.ne', hsq_ne]
    _ = 1 / (n * (Real.sqrt ((n - x) / n) * Real.sqrt (x / n))) := by rw [hprod]
    _ = 2 * (1 / Real.sqrt ((n - x) / n) * (1 / n / (2 * Real.sqrt (x / n)))) := by
        field_simp [hn.ne', hsqrt_pos.ne', hsq_nx]

private lemma continuousOn_F {n : ℝ} : ContinuousOn (F n) (Set.Icc 0 n) :=
  (continuous_const.mul (Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (continuous_id.div_const n)))).continuousOn

private lemma F_zero (n : ℝ) : F n 0 = 0 := by simp [F]

private lemma F_self {n : ℝ} (hn : 0 < n) : F n n = Real.pi := by
  simp [F, div_self hn.ne', Real.arcsin_one]; ring

private lemma F_mono {n u v : ℝ} (hn : 0 < n) (huv : u ≤ v) : F n u ≤ F n v := by
  dsimp only [F]
  have h1 : u / n ≤ v / n := div_le_div_of_nonneg_right huv hn.le
  have h2 : Real.sqrt (u / n) ≤ Real.sqrt (v / n) := Real.sqrt_le_sqrt h1
  exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin h2) (by norm_num)

private lemma F_sub_symm {n x : ℝ} (hn : 0 < n) (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    F n n - F n (n - x) = F n x := by
  rw [F_self hn]
  dsimp only [F]
  have h1 : (n - x) / n = 1 - x / n := by field_simp [hn.ne']
  have hdiv_nn : 0 ≤ x / n := div_nonneg hx0 hn.le
  have hdiv_le : x / n ≤ 1 := (div_le_one hn).mpr hxn
  have hsq : Real.sqrt ((n - x) / n) = Real.sqrt (1 - (Real.sqrt (x / n)) ^ 2) := by
    rw [h1, Real.sq_sqrt hdiv_nn]
  have hcos : Real.cos (Real.arcsin (Real.sqrt (x / n))) = Real.sqrt ((n - x) / n) := by
    rw [Real.cos_arcsin, hsq]
  have hmem : Real.arcsin (Real.sqrt (x / n)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hsin : Real.sin (Real.pi / 2 - Real.arcsin (Real.sqrt (x / n))) = Real.sqrt ((n - x) / n) := by
    rw [Real.sin_pi_div_two_sub, hcos]
  have hmem2 : Real.pi / 2 - Real.arcsin (Real.sqrt (x / n)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h0 : 0 ≤ Real.arcsin (Real.sqrt (x / n)) :=
      Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
    exact ⟨by linarith [hmem.2], by linarith⟩
  have harc : Real.arcsin (Real.sqrt ((n - x) / n)) = Real.pi / 2 - Real.arcsin (Real.sqrt (x / n)) := by
    rw [← hsin, Real.arcsin_sin hmem2.1 hmem2.2]
  linarith

private lemma F_one_le {n : ℝ} (hn : 2 ≤ n) : F n 1 ≤ 2 * Real.sqrt (2 / n) := by
  have hn_pos : 0 < n := by linarith
  have hu_pos : 0 < Real.sqrt (1 / n) := Real.sqrt_pos.mpr (by positivity)
  have hu_le : Real.sqrt (1 / n) ≤ 1 / Real.sqrt 2 := by
    rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by norm_num) hn)
  have hu_lt1 : Real.sqrt (1 / n) < 1 := lt_of_le_of_lt hu_le (by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have hmvt := exists_hasDerivAt_eq_slope Real.arcsin (fun t => 1 / Real.sqrt (1 - t ^ 2)) hu_pos
    Real.continuous_arcsin.continuousOn (fun t ht => Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))
  rcases hmvt with ⟨c, ⟨hc0, hcu⟩, hslope⟩
  have hc_sq : c ^ 2 ≤ 1 / 2 := by
    have h1 : c ≤ 1 / Real.sqrt 2 := hcu.le.trans hu_le
    have h2 : c ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := sq_le_sq' (by linarith) h1
    have h3 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hden : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hderiv_le : 1 / Real.sqrt (1 - c ^ 2) ≤ Real.sqrt 2 := by
    have hpos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 1 / Real.sqrt (1 - c ^ 2) ≤ 1 / Real.sqrt (1 / 2) := one_div_le_one_div_of_le hpos hden
    have h2 : 1 / Real.sqrt (1 / 2) = Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
    linarith
  have harc : Real.arcsin (Real.sqrt (1 / n)) ≤ Real.sqrt 2 * Real.sqrt (1 / n) := by
    rw [Real.arcsin_zero, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    nlinarith
  have hmul : Real.sqrt 2 * Real.sqrt (1 / n) = Real.sqrt (2 / n) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  dsimp only [F]; linarith

private lemma mvt_F {n : ℝ} (u v : ℝ) (hn : 0 < n) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ n) :
    ∃ c ∈ Set.Ioo u v, F n v - F n u = f n c * (v - u) := by
  have hmvt := exists_hasDerivAt_eq_slope (F n) (f n) huv
    (continuousOn_F.mono (fun x hx => ⟨le_trans hu hx.1, le_trans hx.2 hv⟩))
    (fun x hx => hasDerivAt_F hn (lt_of_le_of_lt hu hx.1) (lt_of_lt_of_le hx.2 hv))
  rcases hmvt with ⟨c, hc, hslope⟩
  refine ⟨c, hc, ?_⟩
  rw [eq_div_iff (sub_pos.mpr huv).ne'] at hslope
  linarith

private lemma f_le_of_mul_ge {n x y : ℝ} (hy : 0 < y * (n - y)) (h : y * (n - y) ≤ x * (n - x)) :
    f n x ≤ f n y :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr hy) (Real.sqrt_le_sqrt h)

private lemma sum_inv_sqrt_bounds (n : ℕ) (hn : 3 ≤ n) :
    let S := ∑ a ∈ Finset.Ico 1 n, 1 / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ))
    S ≤ Real.pi ∧ Real.pi - S ≤ 4 * Real.sqrt (2 / (n : ℝ)) := by
  intro S
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hterm : ∀ a ∈ Finset.Ico 1 n, 1 / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) = f (n : ℝ) (a : ℝ) := by
    intro a ha
    have han : a ≤ n := (Finset.mem_Ico.mp ha).2.le
    rw [Nat.cast_sub han]; rfl
  have hS_eq : S = ∑ a ∈ Finset.Ico 1 n, f (n : ℝ) (a : ℝ) := Finset.sum_congr rfl hterm
  set m : ℕ := n / 2
  have hm1 : 1 ≤ m := by omega
  have hm_hi : m + 1 < n := by omega
  have hmR : (m : ℝ) ≤ (n : ℝ) / 2 := by
    have : 2 * m ≤ n := Nat.mul_div_le n 2
    have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hm1R : (n : ℝ) / 2 < ((m + 1 : ℕ) : ℝ) := by
    have : n < 2 * (m + 1) := by omega
    have : (n : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- Upper bound S ≤ π
  have hS_le : S ≤ Real.pi := by
    rw [hS_eq]
    have hsplit : Finset.Ico 1 n = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) n :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) n) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (m + 1) n
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ a ∈ Finset.Ico 1 (m + 1), f (n : ℝ) (a : ℝ) ≤ F (n : ℝ) (m : ℝ) := by
      have hstep : ∀ a ∈ Finset.Ico 1 (m + 1), f (n : ℝ) (a : ℝ) ≤ F (n : ℝ) (a : ℝ) - F (n : ℝ) ((a - 1 : ℕ) : ℝ) := by
        intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha1, ham⟩
        have ham' : (a : ℝ) ≤ (n : ℝ) / 2 := le_trans (by exact_mod_cast (Nat.lt_succ_iff.mp ham)) hmR
        have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1]; simp
        obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := mvt_F ((a - 1 : ℕ) : ℝ) (a : ℝ) hn_pos (Nat.cast_nonneg (a - 1))
          (by linarith [ha_sub]) (by linarith)
        have hmul_le : c * ((n : ℝ) - c) ≤ (a : ℝ) * ((n : ℝ) - (a : ℝ)) := by nlinarith
        have hpos : 0 < c * ((n : ℝ) - c) := mul_pos (lt_of_le_of_lt (Nat.cast_nonneg _) hc1) (by linarith)
        have hfc : f (n : ℝ) (a : ℝ) ≤ f (n : ℝ) c := f_le_of_mul_ge hpos hmul_le
        have hd1 : (a : ℝ) - ((a - 1 : ℕ) : ℝ) = 1 := by linarith [ha_sub]
        rw [hd1, mul_one] at hmv; linarith
      calc ∑ a ∈ Finset.Ico 1 (m + 1), f (n : ℝ) (a : ℝ)
          ≤ ∑ a ∈ Finset.Ico 1 (m + 1), (F (n : ℝ) (a : ℝ) - F (n : ℝ) ((a - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = ∑ k ∈ Finset.range m, (F (n : ℝ) ((k + 1 : ℕ) : ℝ) - F (n : ℝ) (k : ℝ)) := by
            refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
            · intro a ha; rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
            · intro a₁ ha₁ a₂ ha₂ heq
              have h1 := (Finset.mem_Ico.mp ha₁).1; have h2 := (Finset.mem_Ico.mp ha₂).1; omega
            · intro k hk
              refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
            · intro a ha
              have h1 := (Finset.mem_Ico.mp ha).1
              have : a - 1 + 1 = a := by omega
              rw [this]
        _ = F (n : ℝ) (m : ℝ) - F (n : ℝ) 0 := Finset.sum_range_sub (fun k : ℕ => F (n : ℝ) (k : ℝ)) m
        _ = F (n : ℝ) (m : ℝ) := by rw [F_zero, sub_zero]
    have hright : ∑ a ∈ Finset.Ico (m + 1) n, f (n : ℝ) (a : ℝ) ≤ Real.pi - F (n : ℝ) ((m + 1 : ℕ) : ℝ) := by
      have hstep : ∀ a ∈ Finset.Ico (m + 1) n, f (n : ℝ) (a : ℝ) ≤ F (n : ℝ) ((a + 1 : ℕ) : ℝ) - F (n : ℝ) (a : ℝ) := by
        intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha1, han⟩
        have ha_gt : (n : ℝ) / 2 < (a : ℝ) := lt_of_lt_of_le hm1R (by exact_mod_cast ha1)
        have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
        obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := mvt_F (a : ℝ) ((a + 1 : ℕ) : ℝ) hn_pos (Nat.cast_nonneg a)
          (by push_cast; linarith) ha1_le
        have hmul_le : c * ((n : ℝ) - c) ≤ (a : ℝ) * ((n : ℝ) - (a : ℝ)) := by nlinarith
        have hpos : 0 < c * ((n : ℝ) - c) := mul_pos (by linarith) (by linarith)
        have hfc : f (n : ℝ) (a : ℝ) ≤ f (n : ℝ) c := f_le_of_mul_ge hpos hmul_le
        have hd1 : ((a + 1 : ℕ) : ℝ) - (a : ℝ) = 1 := by push_cast; ring
        rw [hd1, mul_one] at hmv; linarith
      calc ∑ a ∈ Finset.Ico (m + 1) n, f (n : ℝ) (a : ℝ)
          ≤ ∑ a ∈ Finset.Ico (m + 1) n, (F (n : ℝ) ((a + 1 : ℕ) : ℝ) - F (n : ℝ) (a : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = F (n : ℝ) (n : ℝ) - F (n : ℝ) ((m + 1 : ℕ) : ℝ) := Finset.sum_Ico_sub (fun k : ℕ => F (n : ℝ) (k : ℝ)) (by omega)
        _ = Real.pi - F (n : ℝ) ((m + 1 : ℕ) : ℝ) := by rw [F_self hn_pos]
    have hFm : F (n : ℝ) (m : ℝ) ≤ F (n : ℝ) ((m + 1 : ℕ) : ℝ) :=
      F_mono hn_pos (by push_cast; linarith)
    linarith
  -- Lower bound π - S ≤ 4 * √(2 / n)
  have hS_ge : Real.pi - S ≤ 4 * Real.sqrt (2 / (n : ℝ)) := by
    rw [hS_eq]
    have hlow1 : F (n : ℝ) (m : ℝ) - F (n : ℝ) 1 ≤ ∑ a ∈ Finset.Ico 1 m, f (n : ℝ) (a : ℝ) := by
      have hstep : ∀ a ∈ Finset.Ico 1 m, F (n : ℝ) ((a + 1 : ℕ) : ℝ) - F (n : ℝ) (a : ℝ) ≤ f (n : ℝ) (a : ℝ) := by
        intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha1, ham⟩
        have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := le_trans (by exact_mod_cast ham) hmR
        obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := mvt_F (a : ℝ) ((a + 1 : ℕ) : ℝ) hn_pos (Nat.cast_nonneg a)
          (by push_cast; linarith) (by linarith)
        have hmul_le : (a : ℝ) * ((n : ℝ) - (a : ℝ)) ≤ c * ((n : ℝ) - c) := by nlinarith
        have hpos : 0 < (a : ℝ) * ((n : ℝ) - (a : ℝ)) := mul_pos (by exact_mod_cast ha1) (by linarith)
        have hfc : f (n : ℝ) c ≤ f (n : ℝ) (a : ℝ) := f_le_of_mul_ge hpos hmul_le
        have hd1 : ((a + 1 : ℕ) : ℝ) - (a : ℝ) = 1 := by push_cast; ring
        rw [hd1, mul_one] at hmv; linarith
      calc F (n : ℝ) (m : ℝ) - F (n : ℝ) 1
          = ∑ a ∈ Finset.Ico 1 m, (F (n : ℝ) ((a + 1 : ℕ) : ℝ) - F (n : ℝ) (a : ℝ)) := by
            have := Finset.sum_Ico_sub (fun k : ℕ => F (n : ℝ) (k : ℝ)) hm1; simpa using this.symm
        _ ≤ ∑ a ∈ Finset.Ico 1 m, f (n : ℝ) (a : ℝ) := Finset.sum_le_sum hstep
    have hlow_mid : F (n : ℝ) ((m + 1 : ℕ) : ℝ) - F (n : ℝ) (m : ℝ) ≤
        f (n : ℝ) (m : ℝ) + f (n : ℝ) ((m + 1 : ℕ) : ℝ) := by
      obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := mvt_F (m : ℝ) ((m + 1 : ℕ) : ℝ) hn_pos (Nat.cast_nonneg m)
        (by push_cast; linarith) (by exact_mod_cast hm_hi.le)
      have hpos_m : 0 < (m : ℝ) * ((n : ℝ) - (m : ℝ)) := mul_pos (by exact_mod_cast hm1) (by linarith)
      have hpos_m1 : 0 < ((m + 1 : ℕ) : ℝ) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) :=
        mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hm_hi))
      have hfm_nn : 0 ≤ f (n : ℝ) (m : ℝ) := by dsimp only [f]; positivity
      have hfm1_nn : 0 ≤ f (n : ℝ) ((m + 1 : ℕ) : ℝ) := by dsimp only [f]; positivity
      have hfc : f (n : ℝ) c ≤ f (n : ℝ) (m : ℝ) + f (n : ℝ) ((m + 1 : ℕ) : ℝ) := by
        by_cases hle : c ≤ (n : ℝ) / 2
        · have h1 : (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ c * ((n : ℝ) - c) := by nlinarith
          linarith [f_le_of_mul_ge hpos_m h1]
        · push Not at hle
          have h1 : ((m + 1 : ℕ) : ℝ) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ c * ((n : ℝ) - c) := by nlinarith
          linarith [f_le_of_mul_ge hpos_m1 h1]
      have hd1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hd1, mul_one] at hmv; linarith
    have hlow2 : F (n : ℝ) ((n - 1 : ℕ) : ℝ) - F (n : ℝ) ((m + 1 : ℕ) : ℝ) ≤
        ∑ a ∈ Finset.Ico (m + 2) n, f (n : ℝ) (a : ℝ) := by
      have hstep : ∀ a ∈ Finset.Ico (m + 2) n,
          F (n : ℝ) (a : ℝ) - F (n : ℝ) ((a - 1 : ℕ) : ℝ) ≤ f (n : ℝ) (a : ℝ) := by
        intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha2, han⟩
        have ha1_gt : (n : ℝ) / 2 < ((a - 1 : ℕ) : ℝ) := lt_of_lt_of_le hm1R (by exact_mod_cast (by omega : m + 1 ≤ a - 1))
        have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := mvt_F ((a - 1 : ℕ) : ℝ) (a : ℝ) hn_pos (Nat.cast_nonneg (a - 1))
          (by linarith [ha_sub]) (by exact_mod_cast han.le)
        have hmul_le : (a : ℝ) * ((n : ℝ) - (a : ℝ)) ≤ c * ((n : ℝ) - c) := by nlinarith
        have hpos : 0 < (a : ℝ) * ((n : ℝ) - (a : ℝ)) :=
          mul_pos (by exact_mod_cast (by omega : 0 < a)) (sub_pos.mpr (by exact_mod_cast han))
        have hfc : f (n : ℝ) c ≤ f (n : ℝ) (a : ℝ) := f_le_of_mul_ge hpos hmul_le
        have hd1 : (a : ℝ) - ((a - 1 : ℕ) : ℝ) = 1 := by linarith [ha_sub]
        rw [hd1, mul_one] at hmv; linarith
      calc F (n : ℝ) ((n - 1 : ℕ) : ℝ) - F (n : ℝ) ((m + 1 : ℕ) : ℝ)
          = ∑ k ∈ Finset.Ico (m + 1) (n - 1), (F (n : ℝ) ((k + 1 : ℕ) : ℝ) - F (n : ℝ) (k : ℝ)) :=
            (Finset.sum_Ico_sub (fun k : ℕ => F (n : ℝ) (k : ℝ)) (by omega)).symm
        _ = ∑ a ∈ Finset.Ico (m + 2) n, (F (n : ℝ) (a : ℝ) - F (n : ℝ) ((a - 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro k₁ _ k₂ _ heq; omega
            · intro a ha; rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
              exact ⟨a - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k _; simp
        _ ≤ ∑ a ∈ Finset.Ico (m + 2) n, f (n : ℝ) (a : ℝ) := Finset.sum_le_sum hstep
    have hsum_split : ∑ a ∈ Finset.Ico 1 n, f (n : ℝ) (a : ℝ) =
        (∑ a ∈ Finset.Ico 1 m, f (n : ℝ) (a : ℝ)) + f (n : ℝ) (m : ℝ) + f (n : ℝ) ((m + 1 : ℕ) : ℝ) +
        (∑ a ∈ Finset.Ico (m + 2) n, f (n : ℝ) (a : ℝ)) := by
      have h1 : Finset.Ico 1 n = Finset.Ico 1 m ∪ Finset.Ico m n :=
        (Finset.Ico_union_Ico_eq_Ico hm1 (by omega)).symm
      have h2 : Finset.Ico m n = insert m (Finset.Ico (m + 1) n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h3 : Finset.Ico (m + 1) n = insert (m + 1) (Finset.Ico (m + 2) n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 m n),
        h2, Finset.sum_insert (by simp), h3, Finset.sum_insert (by simp)]
      ring
    have hF_end : Real.pi - F (n : ℝ) ((n - 1 : ℕ) : ℝ) = F (n : ℝ) 1 := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [h1, ← F_self hn_pos, F_sub_symm hn_pos zero_le_one (by linarith)]
    have hF1 := F_one_le (n := (n : ℝ)) (by linarith)
    linarith
  exact ⟨hS_le, hS_ge⟩

private noncomputable def G (t : ℝ) : ℝ := 2 * Real.sqrt t * (2 - Real.log t)

private lemma hasDerivAt_G {t : ℝ} (ht : 0 < t) :
    HasDerivAt G (-Real.log t / Real.sqrt t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.sqrt x) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have h2 : HasDerivAt (fun x : ℝ => 2 - Real.log x) (0 - t⁻¹) t :=
    (hasDerivAt_const t (2 : ℝ)).sub (Real.hasDerivAt_log ht.ne')
  have h3 := h1.mul h2
  have h3' : HasDerivAt G (2 * (1 / (2 * Real.sqrt t)) * (2 - Real.log t) + 2 * Real.sqrt t * (0 - t⁻¹)) t := by
    convert h3 using 1; funext x; rfl
  convert h3' using 1
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  field_simp [ht.ne', hsq_pos.ne']
  nlinarith

private lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hsq.ne' (by norm_num), Real.log_sqrt hx.le] at h1
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith

private lemma log_diff_sum_le (n : ℕ) (hn : 3 ≤ n) :
    ∑ a ∈ Finset.Ico 1 (n / 2 + 1),
      (Real.log (n : ℝ) - Real.log (a : ℝ)) / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) ≤
      2 * (2 + Real.log 2) := by
  set m := n / 2
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm1 : 1 ≤ m := by omega
  have hmR : (m : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hterm_le : ∀ a ∈ Finset.Ico 1 (m + 1),
      (Real.log (n : ℝ) - Real.log (a : ℝ)) / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) ≤
      Real.sqrt 2 * ((1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ)))) := by
    intro a ha
    rcases Finset.mem_Ico.mp ha with ⟨ha1, ham⟩
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have ha_le : (a : ℝ) ≤ (n : ℝ) / 2 := by
      have : a ≤ m := Nat.lt_succ_iff.mp ham
      have : (2 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ n)
      linarith
    have hna : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have hna_ge : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by linarith
    have hlog_eq : -Real.log ((a : ℝ) / (n : ℝ)) = Real.log (n : ℝ) - Real.log (a : ℝ) := by
      rw [Real.log_div ha_pos.ne' hn_pos.ne']; ring
    have hlog_nn : 0 ≤ Real.log (n : ℝ) - Real.log (a : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log ha_pos (by linarith))
    have hmul_ge : (a : ℝ) * ((n : ℝ) / 2) ≤ (a : ℝ) * ((n - a : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hna_ge ha_pos.le
    have hden_le : 1 / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) ≤
        Real.sqrt 2 * ((1 / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))) := by
      have h1 : 1 / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) ≤ 1 / Real.sqrt ((a : ℝ) * ((n : ℝ) / 2)) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hmul_ge)
      have h2 : 1 / Real.sqrt ((a : ℝ) * ((n : ℝ) / 2)) =
          Real.sqrt 2 * ((1 / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))) := by
        rw [Real.sqrt_div ha_pos.le]
        have h3 : Real.sqrt ((a : ℝ) * ((n : ℝ) / 2)) = Real.sqrt (a : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt 2 := by
          rw [Real.sqrt_mul ha_pos.le, Real.sqrt_div hn_pos.le]; ring
        rw [h3]
        have hsqa : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsqn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqa, hsqn, hsq2]
        nlinarith
      linarith
    rw [hlog_eq]
    have hstep := mul_le_mul_of_nonneg_left hden_le hlog_nn
    linarith [show (Real.log (n : ℝ) - Real.log (a : ℝ)) / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) =
      (Real.log (n : ℝ) - Real.log (a : ℝ)) * (1 / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ))) by ring,
      show Real.sqrt 2 * (1 / (n : ℝ) * ((Real.log (n : ℝ) - Real.log (a : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ)))) =
      (Real.log (n : ℝ) - Real.log (a : ℝ)) * (Real.sqrt 2 * (1 / (n : ℝ) / Real.sqrt ((a : ℝ) / (n : ℝ)))) by ring]
  have hsum_G : ∑ a ∈ Finset.Ico 1 (m + 1),
      (1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))) ≤
      Real.sqrt 2 * (2 + Real.log 2) := by
    have hsplit : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ha1_le : (1 / (n : ℝ)) * (-Real.log ((1 : ℝ) / (n : ℝ)) / Real.sqrt ((1 : ℝ) / (n : ℝ))) ≤
        G (1 / (n : ℝ)) := by
      dsimp only [G]
      rw [Real.log_div one_ne_zero hn_pos.ne', Real.log_one, zero_sub, neg_neg,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsqn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have heq1 : 1 / (n : ℝ) * (Real.log (n : ℝ) / (1 / Real.sqrt (n : ℝ))) = Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        field_simp [hn_pos.ne', hsqn.ne']; nlinarith
      have heq2 : 2 * (1 / Real.sqrt (n : ℝ)) * (2 - -Real.log (n : ℝ)) =
          (4 + 2 * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by field_simp [hsqn.ne']; ring
      rw [heq1, heq2]
      exact div_le_div_of_nonneg_right (by linarith) hsqn.le
    have hrest : ∑ a ∈ Finset.Ico 2 (m + 1),
        (1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))) ≤
        G ((m : ℝ) / (n : ℝ)) - G (1 / (n : ℝ)) := by
      have hstep : ∀ a ∈ Finset.Ico 2 (m + 1),
          (1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))) ≤
          G ((a : ℝ) / (n : ℝ)) - G (((a - 1 : ℕ) : ℝ) / (n : ℝ)) := by
        intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨ha2, ham⟩
        have hu_pos : 0 < ((a - 1 : ℕ) : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < a - 1)) hn_pos
        have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have huv : ((a - 1 : ℕ) : ℝ) / (n : ℝ) < (a : ℝ) / (n : ℝ) :=
          div_lt_div_of_pos_right (by linarith [ha_sub]) hn_pos
        have hcont : ContinuousOn G (Set.Icc (((a - 1 : ℕ) : ℝ) / (n : ℝ)) ((a : ℝ) / (n : ℝ))) :=
          fun x hx => (hasDerivAt_G (lt_of_lt_of_le hu_pos hx.1)).continuousAt.continuousWithinAt
        have hmvt := exists_hasDerivAt_eq_slope G (fun x => -Real.log x / Real.sqrt x) huv hcont
          (fun x hx => hasDerivAt_G (lt_trans hu_pos hx.1))
        rcases hmvt with ⟨c, ⟨hc1, hc2⟩, hslope⟩
        have hc_pos : 0 < c := lt_trans hu_pos hc1
        have ha_le1 : (a : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : a ≤ n))
        have hlog_ge : -Real.log ((a : ℝ) / (n : ℝ)) ≤ -Real.log c :=
          neg_le_neg (Real.log_le_log hc_pos hc2.le)
        have hlog_nn : 0 ≤ -Real.log ((a : ℝ) / (n : ℝ)) :=
          neg_nonneg.mpr (Real.log_nonpos (div_pos (by positivity) hn_pos).le ha_le1)
        have hsq_le : Real.sqrt c ≤ Real.sqrt ((a : ℝ) / (n : ℝ)) := Real.sqrt_le_sqrt hc2.le
        have hdiv_le : -Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ)) ≤
            -Real.log c / Real.sqrt c := by
          calc -Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))
              ≤ -Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt c :=
                div_le_div_of_nonneg_left hlog_nn (Real.sqrt_pos.mpr hc_pos) hsq_le
            _ ≤ -Real.log c / Real.sqrt c :=
                div_le_div_of_nonneg_right hlog_ge (Real.sqrt_pos.mpr hc_pos).le
        have hdiff : (a : ℝ) / (n : ℝ) - ((a - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          rw [ha_sub]; field_simp [hn_pos.ne']; ring
        rw [hdiff, eq_div_iff (by positivity)] at hslope
        nlinarith
      calc ∑ a ∈ Finset.Ico 2 (m + 1),
            (1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ)))
          ≤ ∑ a ∈ Finset.Ico 2 (m + 1), (G ((a : ℝ) / (n : ℝ)) - G (((a - 1 : ℕ) : ℝ) / (n : ℝ))) :=
            Finset.sum_le_sum hstep
        _ = ∑ k ∈ Finset.Ico 1 m, (G (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - G ((k : ℝ) / (n : ℝ))) := by
            refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
            · intro a ha; rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro a₁ ha₁ a₂ ha₂ heq
              have h1 := (Finset.mem_Ico.mp ha₁).1; have h2 := (Finset.mem_Ico.mp ha₂).1; omega
            · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
              exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro a ha
              have h1 := (Finset.mem_Ico.mp ha).1
              have : a - 1 + 1 = a := by omega
              rw [this]
        _ = G ((m : ℝ) / (n : ℝ)) - G (1 / (n : ℝ)) := by
            have := Finset.sum_Ico_sub (fun k : ℕ => G ((k : ℝ) / (n : ℝ))) hm1
            simpa using this
    have hG_mono : G ((m : ℝ) / (n : ℝ)) ≤ G (1 / 2) := by
      rcases eq_or_lt_of_le hmR with heq | hlt
      · rw [heq]
      · have hmn_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hm1) hn_pos
        have hcont : ContinuousOn G (Set.Icc ((m : ℝ) / (n : ℝ)) (1 / 2)) :=
          fun x hx => (hasDerivAt_G (lt_of_lt_of_le hmn_pos hx.1)).continuousAt.continuousWithinAt
        have hmvt := exists_hasDerivAt_eq_slope G (fun x => -Real.log x / Real.sqrt x) hlt hcont
          (fun x hx => hasDerivAt_G (lt_trans hmn_pos hx.1))
        rcases hmvt with ⟨c, ⟨hc1, hc2⟩, hslope⟩
        have hderiv_nn : 0 ≤ -Real.log c / Real.sqrt c :=
          div_nonneg (neg_nonneg.mpr (Real.log_nonpos (lt_trans hmn_pos hc1).le (by linarith))) (Real.sqrt_nonneg c)
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
        nlinarith
    have hG_half : G (1 / 2) = Real.sqrt 2 * (2 + Real.log 2) := by
      dsimp only [G]
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]; ring
    linarith
  calc ∑ a ∈ Finset.Ico 1 (m + 1),
        (Real.log (n : ℝ) - Real.log (a : ℝ)) / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ))
      ≤ ∑ a ∈ Finset.Ico 1 (m + 1),
        Real.sqrt 2 * ((1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ)))) :=
        Finset.sum_le_sum hterm_le
    _ = Real.sqrt 2 * ∑ a ∈ Finset.Ico 1 (m + 1),
        (1 / (n : ℝ)) * (-Real.log ((a : ℝ) / (n : ℝ)) / Real.sqrt ((a : ℝ) / (n : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * (2 + Real.log 2)) :=
        mul_le_mul_of_nonneg_left hsum_G (Real.sqrt_nonneg 2)
    _ = 2 * (2 + Real.log 2) := by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]

private lemma main_bounds (n : ℕ) (hn : 2 ≤ n) :
    let w := fun (a : ℕ) => Real.sqrt (Real.log (a : ℝ) / (a : ℝ))
    let gap := Real.pi * Real.log (n : ℝ) - ∑ a ∈ Finset.Ico 1 n, w a * w (n - a)
    0 ≤ gap ∧ gap ≤ 18 := by
  intro w gap
  by_cases hn2 : n = 2
  · subst hn2
    have hsum : ∑ a ∈ Finset.Ico 1 2, w a * w (2 - a) = 0 := by simp [w]
    have hgap : gap = Real.pi * Real.log 2 := by dsimp only [gap]; rw [hsum, sub_zero]; simp
    rw [hgap]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    exact ⟨mul_nonneg hpi_pos.le hlog2_pos.le, by nlinarith⟩
  · have hn3 : 3 ≤ n := by omega
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    set S := ∑ a ∈ Finset.Ico 1 n, 1 / Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ))
    obtain ⟨hS_le, hS_ge⟩ := sum_inv_sqrt_bounds n hn3
    have hw_eq : ∀ a ∈ Finset.Ico 1 n,
        w a * w (n - a) = Real.sqrt (Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ)) /
          Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ)) := by
      intro a ha
      rcases Finset.mem_Ico.mp ha with ⟨ha1, han⟩
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - a)
      have hla_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
      have hlna_nn : 0 ≤ Real.log ((n - a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n - a))
      dsimp only [w]
      rw [Real.sqrt_div hla_nn, Real.sqrt_div hlna_nn, div_mul_div_comm,
        ← Real.sqrt_mul hla_nn, ← Real.sqrt_mul ha_pos.le]
    have hT_le_S : ∑ a ∈ Finset.Ico 1 n, w a * w (n - a) ≤ S * Real.log (n : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun a ha => ?_)
      rw [hw_eq a ha]
      rcases Finset.mem_Ico.mp ha with ⟨ha1, han⟩
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - a)
      have hla_le : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast han.le)
      have hlna_le : Real.log ((n - a : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hna_pos (by exact_mod_cast Nat.sub_le n a)
      have hsq_le : Real.sqrt (Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ)) ≤ Real.log (n : ℝ) := by
        rw [Real.sqrt_le_left hlogn_nn]
        have hla_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
        have hlna_nn : 0 ≤ Real.log ((n - a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n - a))
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
    have hgap_nn : 0 ≤ gap := by
      dsimp only [gap]
      have h1 : S * Real.log (n : ℝ) ≤ Real.pi * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hS_le hlogn_nn
      linarith
    have hST_le : S * Real.log (n : ℝ) - ∑ a ∈ Finset.Ico 1 n, w a * w (n - a) ≤ 4 * (2 + Real.log 2) := by
      let h (a : ℕ) : ℝ :=
        (Real.log (n : ℝ) - Real.sqrt (Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ))) /
          Real.sqrt ((a : ℝ) * ((n - a : ℕ) : ℝ))
      have hdiff_eq : S * Real.log (n : ℝ) - ∑ a ∈ Finset.Ico 1 n, w a * w (n - a) =
          ∑ a ∈ Finset.Ico 1 n, h a := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [hw_eq a ha, one_div_mul_eq_div, ← sub_div]
      rw [hdiff_eq]
      set m := n / 2
      have hsplit : Finset.Ico 1 n = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) n :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (m + 1) n)]
      have hsymm : ∀ a ∈ Finset.Ico (m + 1) n, h a = h (n - a) := by
        intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨_, han⟩
        have hsub : n - (n - a) = a := Nat.sub_sub_self han.le
        dsimp only [h]
        rw [hsub, mul_comm (Real.log ((n - a : ℕ) : ℝ)), mul_comm (((n - a : ℕ) : ℝ))]
      have hright_le : ∑ a ∈ Finset.Ico (m + 1) n, h a ≤ ∑ a ∈ Finset.Ico 1 (m + 1), h a := by
        have hinj_sum : ∑ a ∈ Finset.Ico (m + 1) n, h a =
            ∑ b ∈ (Finset.Ico (m + 1) n).image (fun a => n - a), h b := by
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl hsymm
          · intro a₁ ha₁ a₂ ha₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_Ico.mp ha₁).2; have h2 := (Finset.mem_Ico.mp ha₂).2; omega
        rw [hinj_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a ha _ => ?_)
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_Ico.mp ha with ⟨ha1, ham⟩
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          have hna_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - a)
          have hla_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
          have hlna_nn : 0 ≤ Real.log ((n - a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n - a))
          have hla_le : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ n))
          have hlna_le : Real.log ((n - a : ℕ) : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hna_pos (by exact_mod_cast Nat.sub_le n a)
          dsimp only [h]
          refine div_nonneg (sub_nonneg.mpr ?_) (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left hlogn_nn]; nlinarith
      have hleft_le : ∑ a ∈ Finset.Ico 1 (m + 1), h a ≤ 2 * (2 + Real.log 2) := by
        refine (Finset.sum_le_sum (fun a ha => ?_)).trans (log_diff_sum_le n hn3)
        rcases Finset.mem_Ico.mp ha with ⟨ha1, ham⟩
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have hla_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
        have ha_le_na : (a : ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ n - a)
        have hlog_le : Real.log (a : ℝ) ≤ Real.log ((n - a : ℕ) : ℝ) := Real.log_le_log ha_pos ha_le_na
        have hgm : Real.log (a : ℝ) ≤ Real.sqrt (Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ)) := by
          rw [Real.le_sqrt hla_nn (mul_nonneg hla_nn (hla_nn.trans hlog_le))]
          nlinarith
        dsimp only [h]
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hpiS_log : (Real.pi - S) * Real.log (n : ℝ) ≤ 4 * Real.sqrt 2 := by
      have h1 : (Real.pi - S) * Real.log (n : ℝ) ≤ 4 * Real.sqrt (2 / (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hS_ge hlogn_nn
      have h2 : Real.sqrt (2 / (n : ℝ)) * Real.log (n : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num)]
        have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hlog_le : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := log_le_sqrt hn_pos
        have hdiv_le : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 := (div_le_one hsqn).mpr hlog_le
        have : Real.sqrt 2 / Real.sqrt (n : ℝ) * Real.log (n : ℝ) = Real.sqrt 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
        rw [this]
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hsq2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hgap_le : gap ≤ 18 := by
      have hsplit_gap : gap = (Real.pi - S) * Real.log (n : ℝ) +
          (S * Real.log (n : ℝ) - ∑ a ∈ Finset.Ico 1 n, w a * w (n - a)) := by
        dsimp only [gap]; ring
      linarith
    exact ⟨hgap_nn, hgap_le⟩

end E66LogProfileConvAux


theorem Conjectures.Erdos.E66LogarithmicProfileConvolution : (by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    let w := fun (a : ℕ) => Real.sqrt (Real.log (a : ℝ) / (a : ℝ))
    let gap := Real.pi * Real.log (n : ℝ) -
      ∑ a ∈ Finset.Ico 1 n, w a * w (n - a)
    0 ≤ gap ∧ gap ≤ 18) := by
  intro n hn w gap
  exact E66LogProfileConvAux.main_bounds n hn
