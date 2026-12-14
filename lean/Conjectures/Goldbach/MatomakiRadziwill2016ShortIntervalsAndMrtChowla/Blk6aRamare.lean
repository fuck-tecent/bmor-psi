import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales

namespace Mr2016
noncomputable section
open Real Finset

/-- Number of primes in `[P, Q]` dividing `m`. -/
def blk6_omega (P Q : ℝ) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ∣ m)).card

def blk6_yLo (P H : ℝ) (v : ℕ) : ℝ :=
  max P (Real.exp ((v : ℝ) / H))

def blk6_yHi (Q H : ℝ) (v : ℕ) : ℝ :=
  min Q (Real.exp (((v : ℝ) + 1) / H))

def blk6_idxSet (P Q H : ℝ) : Finset ℕ :=
  Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊

/-- Prime polynomial `Q_{v, H}(1 + it)` over primes in `(yLo v, yHi v]`. -/
def blk6_Q (c : ℕ → ℂ) (P Q H : ℝ) (v : ℕ) (t : ℝ) : ℂ :=
  primePoly c (blk6_yLo P H v) (blk6_yHi Q H v) t

/-- Cofactor polynomial `R_{v, H}(1 + it)` over `m ∈ (Z e^{-v/H}, 3Z e^{-v/H}]`. -/
def blk6_R (b : ℕ → ℂ) (P Q H : ℝ) (Z v : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊(Z : ℝ) * Real.exp (-(v : ℝ) / H)⌋₊ ⌊3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H)⌋₊,
    (b m / ((blk6_omega P Q m : ℂ) + 1)) * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))

/-! ### Helpers for MR Lemma 12 -/

private theorem blk6a_ite_t {α : Sort _} {p : Prop} [Decidable p] (h : p) (x y : α) :
    (if p then x else y) = x := by
  simp only [h, ↓reduceIte]

private theorem blk6a_ite_f {α : Sort _} {p : Prop} [Decidable p] (h : ¬ p) (x y : α) :
    (if p then x else y) = y := by
  simp only [h, ↓reduceIte]

private theorem blk6a_exp_ne (t : ℝ) : -(1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem blk6a_cont (s : Finset ℕ) (g : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ s, g n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) := by
  refine continuous_finsetSum _ (fun n _ => continuous_const.mul ?_)
  exact Continuous.const_cpow
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)
    (Or.inr blk6a_exp_ne)

private theorem blk6a_rpow (n : ℕ) : (n : ℝ) ^ (-2 * (1 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
  rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Montgomery--Vaughan mean value theorem at `σ = 1` for a finite set of positive integers. -/
private theorem blk6a_mv (s : Finset ℕ) (g : ℕ → ℂ) (hs : ∀ n ∈ s, 1 ≤ n) (A B : ℝ) :
    (∫ t in A..B, ‖∑ n ∈ s, g n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) ≤
      (B - A) * (∑ n ∈ s, ‖g n‖ ^ 2 / (n : ℝ) ^ 2) + 18 * ∑ n ∈ s, ‖g n‖ ^ 2 / (n : ℝ) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = s.sup id := ⟨_, rfl⟩
  let g' : ℕ → ℂ := fun n => if n ∈ s then g n else 0
  have hsub : s ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc, hN]
    exact ⟨hs n hn, Finset.le_sup (f := id) hn⟩
  have hpoly : ∀ t : ℝ,
      GoldbachMV74.dirichletPoly g' N (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        = ∑ n ∈ s, g n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
    intro t
    rw [GoldbachMV74.dirichletPoly, Complex.ofReal_one, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      simp only [g', blk6a_ite_t hn]
    · intro n _ hn
      simp only [g', blk6a_ite_f hn, zero_mul]
  have hmv := GoldbachMV74.weighted_dirichletPoly_mean_square g' N 1 A B
  simp only [hpoly] at hmv
  have hs1 : ∑ n ∈ Finset.Icc 1 N, ‖g' n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))
      = ∑ n ∈ s, ‖g n‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      simp only [g', blk6a_ite_t hn, blk6a_rpow, div_eq_mul_inv]
    · intro n _ hn
      simp only [g', blk6a_ite_f hn, norm_zero]
      ring
  have hs2 : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖g' n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))
      = ∑ n ∈ s, ‖g n‖ ^ 2 / (n : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hs n hn
      simp only [g', blk6a_ite_t hn, blk6a_rpow]
      field_simp
    · intro n _ hn
      simp only [g', blk6a_ite_f hn, norm_zero]
      ring
  rw [hs1, hs2] at hmv
  have hW : 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant ≤ 18 := by
    have := AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant_lt
    linarith
  have hnn : (0 : ℝ) ≤ ∑ n ∈ s, ‖g n‖ ^ 2 / (n : ℝ) :=
    Finset.sum_nonneg (fun n _ => by positivity)
  have hprod : (0 : ℝ) ≤ (18 - 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant) *
      ∑ n ∈ s, ‖g n‖ ^ 2 / (n : ℝ) := mul_nonneg (by linarith only [hW]) hnn
  have habs := (abs_le.mp hmv).2
  linarith only [habs, hprod]

/-! ### Blocks of primes and cofactors -/

private def blk6a_Pv (P Q H : ℝ) (v : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊blk6_yLo P H v⌋₊ ⌊blk6_yHi Q H v⌋₊).filter Nat.Prime

private def blk6a_Mv (H : ℝ) (Z v : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊(Z : ℝ) * Real.exp (-(v : ℝ) / H)⌋₊ ⌊3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H)⌋₊

private def blk6a_F (b c : ℕ → ℂ) (P Q : ℝ) (p m : ℕ) : ℂ :=
  c p * (b m / ((blk6_omega P Q m : ℂ) + 1))

/-- Coefficient of `n ^ (-s)` in `Σ_v Q_v R_v`. -/
private def blk6a_sv (b c : ℕ → ℂ) (P Q H : ℝ) (Z n : ℕ) : ℂ :=
  ∑ v ∈ blk6_idxSet P Q H, ∑ p ∈ blk6a_Pv P Q H v, ∑ m ∈ blk6a_Mv H Z v,
    if p * m = n then blk6a_F b c P Q p m else 0

private theorem blk6a_mem_Pv {P Q H : ℝ} {v p : ℕ} (hQ : 0 ≤ Q) (h : p ∈ blk6a_Pv P Q H v) :
    p.Prime ∧ P < (p : ℝ) ∧ Real.exp ((v : ℝ) / H) < (p : ℝ) ∧ (p : ℝ) ≤ Q ∧
      (p : ℝ) ≤ Real.exp (((v : ℝ) + 1) / H) := by
  unfold blk6a_Pv at h
  rw [Finset.mem_filter, Finset.mem_Ioc] at h
  obtain ⟨⟨h1, h2⟩, hp⟩ := h
  have hlo : blk6_yLo P H v < (p : ℝ) := Nat.lt_of_floor_lt h1
  have hhi0 : 0 ≤ blk6_yHi Q H v := le_min hQ (Real.exp_pos _).le
  have hhi : (p : ℝ) ≤ blk6_yHi Q H v :=
    le_trans (Nat.cast_le.mpr h2) (Nat.floor_le hhi0)
  unfold blk6_yLo at hlo
  unfold blk6_yHi at hhi
  rw [max_lt_iff] at hlo
  rw [le_min_iff] at hhi
  exact ⟨hp, hlo.1, hlo.2, hhi.1, hhi.2⟩

private theorem blk6a_cover {P Q H : ℝ} (hP : 1 ≤ P) (hH : 0 < H) {p : ℕ} (hp : p.Prime)
    (hPp : P < (p : ℝ)) (hpQ : (p : ℝ) ≤ Q) :
    ∃ v ∈ blk6_idxSet P Q H, p ∈ blk6a_Pv P Q H v := by
  have hP0 : (0 : ℝ) < P := by linarith only [hP]
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans hP0 hPp
  obtain ⟨x, hx⟩ : ∃ x, x = H * Real.log (p : ℝ) := ⟨_, rfl⟩
  have hlogp : Real.log P < Real.log (p : ℝ) := Real.log_lt_log hP0 hPp
  have hx0 : H * Real.log P < x := by rw [hx]; exact mul_lt_mul_of_pos_left hlogp hH
  have hlP : 0 ≤ H * Real.log P := mul_nonneg hH.le (Real.log_nonneg hP)
  have hxpos : 0 < x := lt_of_le_of_lt hlP hx0
  have hxQ : x ≤ H * Real.log Q := by
    rw [hx]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpQ) hH.le
  have hcpos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hxpos
  have hc1 : 1 ≤ ⌈x⌉₊ := hcpos
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  have hlt : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
    rw [hcast]; linarith only [Nat.ceil_lt_add_one hxpos.le]
  have hle : x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    rw [hcast]; linarith only [Nat.le_ceil x]
  refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
  · unfold blk6_idxSet
    rw [Finset.mem_Icc]
    constructor
    · have h1 : (⌊H * Real.log P⌋₊ : ℝ) ≤ H * Real.log P := Nat.floor_le hlP
      have h2 : (⌊H * Real.log P⌋₊ : ℝ) < (⌈x⌉₊ : ℝ) := by
        linarith only [h1, hx0, Nat.le_ceil x]
      have h3 : ⌊H * Real.log P⌋₊ < ⌈x⌉₊ := by exact_mod_cast h2
      omega
    · exact Nat.le_floor (by linarith only [hlt, hxQ])
  · unfold blk6a_Pv
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hlo0 : 0 ≤ blk6_yLo P H (⌈x⌉₊ - 1) := le_trans hP0.le (le_max_left _ _)
    have hexp1 : Real.exp (((⌈x⌉₊ - 1 : ℕ) : ℝ) / H) < (p : ℝ) := by
      rw [← Real.exp_log hp0]
      apply Real.exp_lt_exp.mpr
      rw [div_lt_iff₀ hH]
      linarith only [hlt, hx]
    have hexp2 : (p : ℝ) ≤ Real.exp ((((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1) / H) := by
      rw [← Real.exp_log hp0]
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ hH]
      linarith only [hle, hx]
    refine ⟨⟨(Nat.floor_lt hlo0).mpr ?_, Nat.le_floor ?_⟩, hp⟩
    · unfold blk6_yLo
      exact max_lt hPp hexp1
    · unfold blk6_yHi
      exact le_min hpQ hexp2

private theorem blk6a_mem_Mv {H : ℝ} {Z v m : ℕ} (h : m ∈ blk6a_Mv H Z v) :
    (Z : ℝ) * Real.exp (-(v : ℝ) / H) < (m : ℝ) ∧
      (m : ℝ) ≤ 3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H) := by
  unfold blk6a_Mv at h
  rw [Finset.mem_Ioc] at h
  exact ⟨Nat.lt_of_floor_lt h.1, le_trans (Nat.cast_le.mpr h.2) (Nat.floor_le (by positivity))⟩

private theorem blk6a_Mv_of {H : ℝ} {Z v m : ℕ}
    (h1 : (Z : ℝ) * Real.exp (-(v : ℝ) / H) < (m : ℝ))
    (h2 : (m : ℝ) ≤ 3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H)) : m ∈ blk6a_Mv H Z v := by
  unfold blk6a_Mv
  rw [Finset.mem_Ioc]
  exact ⟨(Nat.floor_lt (by positivity)).mpr h1, Nat.le_floor h2⟩

private theorem blk6a_exp_mul (v : ℕ) (H : ℝ) :
    Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H) = 1 := by
  rw [← Real.exp_add, show (v : ℝ) / H + -(v : ℝ) / H = 0 by ring, Real.exp_zero]

private theorem blk6a_exp_succ (v : ℕ) (H : ℝ) :
    Real.exp (((v : ℝ) + 1) / H) = Real.exp ((v : ℝ) / H) * Real.exp (1 / H) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem blk6a_exp_le_two {H : ℝ} (hH : 2 ≤ H) : Real.exp (1 / H) ≤ 2 := by
  have h1 : 1 / H ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith only [hH]) (by norm_num)]
    linarith only [hH]
  have h2 : Real.exp (1 / H) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
  have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_one_lt_d9
  have h5 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith only [h2, h3, h4, h5]

private theorem blk6a_pm_bounds {P Q H : ℝ} (hQ : 0 ≤ Q) {Z v p m : ℕ}
    (hp : p ∈ blk6a_Pv P Q H v) (hm : m ∈ blk6a_Mv H Z v) :
    (Z : ℝ) < ((p * m : ℕ) : ℝ) ∧ ((p * m : ℕ) : ℝ) ≤ 3 * (Z : ℝ) * Real.exp (1 / H) := by
  obtain ⟨-, -, hp1, -, hp2⟩ := blk6a_mem_Pv hQ hp
  obtain ⟨hm1, hm2⟩ := blk6a_mem_Mv hm
  have he := blk6a_exp_mul v H
  have hs := blk6a_exp_succ v H
  have hu : 0 < Real.exp ((v : ℝ) / H) := Real.exp_pos _
  have hu' : 0 < Real.exp (-(v : ℝ) / H) := Real.exp_pos _
  have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [Nat.cast_mul]
  constructor
  · have h : Real.exp ((v : ℝ) / H) * ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) < (p : ℝ) * (m : ℝ) :=
      mul_lt_mul'' hp1 hm1 hu.le (by positivity)
    calc (Z : ℝ) = Real.exp ((v : ℝ) / H) * ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) := by
          rw [mul_left_comm, he, mul_one]
      _ < _ := h
  · have h : (p : ℝ) * (m : ℝ) ≤
        Real.exp (((v : ℝ) + 1) / H) * (3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H)) :=
      mul_le_mul hp2 hm2 hm0 (Real.exp_pos _).le
    calc (p : ℝ) * (m : ℝ) ≤ _ := h
      _ = 3 * (Z : ℝ) * Real.exp (1 / H) *
            (Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H)) := by
          rw [hs]; ring
      _ = _ := by rw [he, mul_one]

private theorem blk6a_sum_ite {p n : ℕ} (hp : 0 < p) (M : Finset ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ M, if p * m = n then g m else 0) =
      if p ∣ n ∧ n / p ∈ M then g (n / p) else 0 := by
  have key : ∀ m, (if p * m = n then g m else 0) =
      if n / p = m then (if p ∣ n then g m else 0) else 0 := by
    intro m
    by_cases h : p * m = n
    · have h1 : n / p = m := by rw [← h]; exact Nat.mul_div_cancel_left m hp
      have h2 : p ∣ n := ⟨m, h.symm⟩
      rw [blk6a_ite_t h, blk6a_ite_t h1, blk6a_ite_t h2]
    · rw [blk6a_ite_f h]
      by_cases h1 : n / p = m
      · by_cases h2 : p ∣ n
        · exact absurd (by rw [← h1]; exact Nat.mul_div_cancel' h2) h
        · rw [blk6a_ite_t h1, blk6a_ite_f h2]
      · rw [blk6a_ite_f h1]
  rw [Finset.sum_congr rfl (fun m _ => key m), Finset.sum_ite_eq]
  by_cases h1 : p ∣ n <;> by_cases h2 : n / p ∈ M <;> simp [h1, h2]

private theorem blk6a_omega_le {P Q : ℝ} {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ∣ n) :
    blk6_omega P Q n ≤ blk6_omega P Q (n / p) + 1 := by
  unfold blk6_omega
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le p _)
  intro q hq
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  obtain ⟨⟨hq1, _⟩, hqp, hPq, hqQ, hqd⟩ := hq
  rw [Finset.mem_insert]
  have hqd' : q ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hpn]; exact hqd
  rcases (Nat.Prime.dvd_mul hqp).mp hqd' with h | h
  · left; exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp h
  · right
    have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq1, Nat.le_of_dvd hpos h⟩, hqp, hPq, hqQ, h⟩

private theorem blk6a_omega_eq {P Q : ℝ} {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ∣ n)
    (hPp : P ≤ (p : ℝ)) (hpQ : (p : ℝ) ≤ Q) (hpm : ¬ p ∣ n / p) :
    blk6_omega P Q n = blk6_omega P Q (n / p) + 1 := by
  have hle := blk6a_omega_le (P := P) (Q := Q) hn hp hpn
  have hge : blk6_omega P Q (n / p) + 1 ≤ blk6_omega P Q n := by
    unfold blk6_omega
    have hnot : p ∉ (Finset.Icc 1 (n / p)).filter
        (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n / p) := by
      intro h
      rw [Finset.mem_filter] at h
      exact hpm h.2.2.2.2
    rw [← Finset.card_insert_of_notMem hnot]
    refine Finset.card_le_card ?_
    intro q hq
    rw [Finset.mem_insert] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hq with rfl | hq
    · exact ⟨⟨hp.one_lt.le, Nat.le_of_dvd (by omega) hpn⟩, hp, hPp, hpQ, hpn⟩
    · rw [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq1, hq2⟩, hqp, hPq, hqQ, hqd⟩ := hq
      exact ⟨⟨hq1, le_trans hq2 (Nat.div_le_self n p)⟩, hqp, hPq, hqQ,
        dvd_trans hqd (Nat.div_dvd_of_dvd hpn)⟩
  omega

private theorem blk6a_sum_inv_omega {P Q : ℝ} {n : ℕ} (hn : 1 ≤ n) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q) :
    ∑ p ∈ U.filter (fun p => p ∣ n), 1 / ((blk6_omega P Q (n / p) : ℝ) + 1) ≤ 1 := by
  have hsub : U.filter (fun p => p ∣ n) ⊆
      (Finset.Icc 1 n).filter (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpU, hpn⟩ := hp
    obtain ⟨hpp, hPp, hpQ⟩ := hU p hpU
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_lt.le, Nat.le_of_dvd (by omega) hpn⟩, hpp, hPp, hpQ, hpn⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
  have hω : blk6_omega P Q n =
      ((Finset.Icc 1 n).filter (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n)).card :=
    rfl
  by_cases hD : blk6_omega P Q n = 0
  · rw [hω, Finset.card_eq_zero] at hD
    rw [hD, Finset.sum_empty]
    norm_num
  · have hDpos : (0 : ℝ) < (blk6_omega P Q n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
    calc ∑ p ∈ (Finset.Icc 1 n).filter
            (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n),
            1 / ((blk6_omega P Q (n / p) : ℝ) + 1)
        ≤ ∑ p ∈ (Finset.Icc 1 n).filter
            (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n),
            1 / (blk6_omega P Q n : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_filter] at hp
          have h1 := blk6a_omega_le (P := P) (Q := Q) hn hp.2.1 hp.2.2.2.2
          have h2 : (blk6_omega P Q n : ℝ) ≤ (blk6_omega P Q (n / p) : ℝ) + 1 := by
            exact_mod_cast h1
          exact one_div_le_one_div_of_le hDpos h2
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hω]
          field_simp

private theorem blk6a_disj {P Q H : ℝ} (hQ : 0 ≤ Q) (hH : 0 < H) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (blk6a_Pv P Q H) := by
  have key : ∀ v w : ℕ, v < w → Disjoint (blk6a_Pv P Q H v) (blk6a_Pv P Q H w) := by
    intro v w hlt
    rw [Finset.disjoint_left]
    intro p hpv hpw
    obtain ⟨-, -, -, -, h1⟩ := blk6a_mem_Pv hQ hpv
    obtain ⟨-, -, h2, -, -⟩ := blk6a_mem_Pv hQ hpw
    have hvw : v + 1 ≤ w := hlt
    have h0 : (v : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hvw
    have h3 : ((v : ℝ) + 1) / H ≤ (w : ℝ) / H := div_le_div_of_nonneg_right h0 hH.le
    have h4 := Real.exp_le_exp.mpr h3
    linarith only [h1, h2, h4]
  intro v _ w _ hvw
  rcases lt_or_gt_of_ne hvw with h | h
  · exact key v w h
  · exact (key w v h).symm

private theorem blk6a_norm_F {b c : ℕ → ℂ} {P Q : ℝ} (hb : ∀ n, ‖b n‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ 1) (p m : ℕ) :
    ‖blk6a_F b c P Q p m‖ ≤ 1 / ((blk6_omega P Q m : ℝ) + 1) := by
  unfold blk6a_F
  have hn : ‖(blk6_omega P Q m : ℂ) + 1‖ = (blk6_omega P Q m : ℝ) + 1 := by
    rw [show (blk6_omega P Q m : ℂ) + 1 = ((blk6_omega P Q m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast]
    push_cast
    ring
  have hpos : (0 : ℝ) < (blk6_omega P Q m : ℝ) + 1 := by positivity
  rw [norm_mul, norm_div, hn]
  calc ‖c p‖ * (‖b m‖ / ((blk6_omega P Q m : ℝ) + 1))
      ≤ 1 * (1 / ((blk6_omega P Q m : ℝ) + 1)) :=
        mul_le_mul (hc p) (div_le_div_of_nonneg_right (hb m) hpos.le) (by positivity) zero_le_one
    _ = _ := one_mul _

private theorem blk6a_norm_sv {b c : ℕ → ℂ} {P Q H : ℝ} {Z n : ℕ} (hb : ∀ n, ‖b n‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hQ : 0 ≤ Q) (hH : 0 < H) (hn : 1 ≤ n) :
    ‖blk6a_sv b c P Q H Z n‖ ≤ 1 := by
  let h : ℕ → ℝ := fun p => if p ∣ n then 1 / ((blk6_omega P Q (n / p) : ℝ) + 1) else 0
  have hterm : ∀ v p, p ∈ blk6a_Pv P Q H v →
      ‖∑ m ∈ blk6a_Mv H Z v, (if p * m = n then blk6a_F b c P Q p m else 0)‖ ≤ h p := by
    intro v p hp
    have hpp := (blk6a_mem_Pv hQ hp).1
    rw [blk6a_sum_ite hpp.pos]
    by_cases hd : p ∣ n ∧ n / p ∈ blk6a_Mv H Z v
    · rw [blk6a_ite_t hd]
      simp only [h, blk6a_ite_t hd.1]
      exact blk6a_norm_F hb hc p (n / p)
    · rw [blk6a_ite_f hd, norm_zero]
      simp only [h]
      split_ifs <;> positivity
  unfold blk6a_sv
  calc ‖∑ v ∈ blk6_idxSet P Q H, ∑ p ∈ blk6a_Pv P Q H v, ∑ m ∈ blk6a_Mv H Z v,
          (if p * m = n then blk6a_F b c P Q p m else 0)‖
      ≤ ∑ v ∈ blk6_idxSet P Q H, ∑ p ∈ blk6a_Pv P Q H v, h p := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun v _ => ?_))
        exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p hp => hterm v p hp))
    _ = ∑ p ∈ (blk6_idxSet P Q H).biUnion (blk6a_Pv P Q H), h p :=
        (Finset.sum_biUnion (blk6a_disj hQ hH _)).symm
    _ = ∑ p ∈ ((blk6_idxSet P Q H).biUnion (blk6a_Pv P Q H)).filter (fun p => p ∣ n),
          1 / ((blk6_omega P Q (n / p) : ℝ) + 1) := by
        rw [Finset.sum_filter]
    _ ≤ 1 := by
        refine blk6a_sum_inv_omega hn _ (fun p hp => ?_)
        rw [Finset.mem_biUnion] at hp
        obtain ⟨v, -, hpv⟩ := hp
        obtain ⟨hpp, hPp, -, hpQ, -⟩ := blk6a_mem_Pv hQ hpv
        exact ⟨hpp, hPp.le, hpQ⟩

private theorem blk6a_sv_ne {b c : ℕ → ℂ} {P Q H : ℝ} {Z n : ℕ} (hQ : 0 ≤ Q)
    (h : blk6a_sv b c P Q H Z n ≠ 0) :
    (Z : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ 3 * (Z : ℝ) * Real.exp (1 / H) := by
  unfold blk6a_sv at h
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨p, hp, hpv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨m, hm, hmv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpv
  have hpm : p * m = n := by
    by_contra hne
    exact hmv (blk6a_ite_f hne _ _)
  have := blk6a_pm_bounds hQ hp hm
  rw [hpm] at this
  exact this

private theorem blk6a_sv_good {a b c : ℕ → ℂ} {P Q H : ℝ} {Z n : ℕ}
    (hP : 1 ≤ P) (hQ : 0 ≤ Q) (hH : 0 < H)
    (hab : ∀ m p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m → a (m * p) = b m * c p)
    (hsupp : a n ≠ 0 → ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ∣ n)
    (hn : 1 ≤ n) (hlo : (Z : ℝ) * Real.exp (1 / H) < (n : ℝ)) (hhi : n ≤ 3 * Z)
    (hPn : ¬ ⌊P⌋₊ ∣ n)
    (hsq : ∀ p : ℕ, p.Prime → P < (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ^ 2 ∣ n) :
    blk6a_sv b c P Q H Z n = a n := by
  have hhiR : (n : ℝ) ≤ 3 * (Z : ℝ) := by exact_mod_cast hhi
  have hterm : ∀ v ∈ blk6_idxSet P Q H, ∀ p ∈ blk6a_Pv P Q H v,
      (∑ m ∈ blk6a_Mv H Z v, if p * m = n then blk6a_F b c P Q p m else 0) =
        if p ∣ n then a n / (blk6_omega P Q n : ℂ) else 0 := by
    intro v _ p hp
    obtain ⟨hpp, hPp, hvp, hpQ, hpv⟩ := blk6a_mem_Pv hQ hp
    rw [blk6a_sum_ite hpp.pos]
    by_cases hpn : p ∣ n
    · obtain ⟨m, hm⟩ := id hpn
      have hdiv : n / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hpp.pos
      have hnR : (n : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast hm
      have he := blk6a_exp_mul v H
      have hs := blk6a_exp_succ v H
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmM : m ∈ blk6a_Mv H Z v := by
        apply blk6a_Mv_of
        · by_contra hle
          rw [not_lt] at hle
          have h1 : (p : ℝ) * (m : ℝ) ≤
              Real.exp (((v : ℝ) + 1) / H) * ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) :=
            mul_le_mul hpv hle hm0 (Real.exp_pos _).le
          have h2 : Real.exp (((v : ℝ) + 1) / H) * ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) =
              (Z : ℝ) * Real.exp (1 / H) := by
            rw [hs]
            calc _ = (Z : ℝ) * Real.exp (1 / H) *
                  (Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H)) := by ring
              _ = _ := by rw [he, mul_one]
          linarith only [h1, h2, hlo, hnR]
        · have h1 : (m : ℝ) * Real.exp ((v : ℝ) / H) ≤ (m : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hvp.le hm0
          calc (m : ℝ) = (m : ℝ) * Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H) := by
                rw [mul_assoc, he, mul_one]
            _ ≤ 3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                linarith only [h1, hnR, hhiR]
      have hpm : ¬ p ∣ m := by
        rintro ⟨k, hk⟩
        exact hsq p hpp hPp hpQ ⟨k, by rw [hm, hk]; ring⟩
      have hω := blk6a_omega_eq (P := P) (Q := Q) hn hpp hpn hPp.le hpQ (by rw [hdiv]; exact hpm)
      rw [hdiv] at hω
      have ha : a n = b m * c p := by
        rw [hm, mul_comm p m]; exact hab m p hpp hPp.le hpQ hpm
      rw [blk6a_ite_t ⟨hpn, by rw [hdiv]; exact hmM⟩, blk6a_ite_t hpn, hdiv, ha, hω]
      unfold blk6a_F
      push_cast
      ring
    · rw [blk6a_ite_f (fun h => hpn h.1), blk6a_ite_f hpn]
  have hsum : blk6a_sv b c P Q H Z n = ∑ v ∈ blk6_idxSet P Q H, ∑ p ∈ blk6a_Pv P Q H v,
      (if p ∣ n then a n / (blk6_omega P Q n : ℂ) else 0) := by
    unfold blk6a_sv
    exact Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun p hp => hterm v hv p hp))
  rw [hsum, ← Finset.sum_biUnion (blk6a_disj hQ hH _), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have hU : ((blk6_idxSet P Q H).biUnion (blk6a_Pv P Q H)).filter (fun p => p ∣ n) =
      (Finset.Icc 1 n).filter (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n) := by
    ext q
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨v, -, hqv⟩, hqn⟩
      obtain ⟨hqp, hPq, -, hqQ, -⟩ := blk6a_mem_Pv hQ hqv
      exact ⟨⟨hqp.one_lt.le, Nat.le_of_dvd (by omega) hqn⟩, hqp, hPq.le, hqQ, hqn⟩
    · rintro ⟨-, hqp, hPq, hqQ, hqn⟩
      have hlt : P < (q : ℝ) := by
        rcases lt_or_eq_of_le hPq with h | h
        · exact h
        · exfalso
          apply hPn
          rw [h, Nat.floor_natCast]
          exact hqn
      obtain ⟨v, hv, hqv⟩ := blk6a_cover hP hH hqp hlt hqQ
      exact ⟨⟨v, hv, hqv⟩, hqn⟩
  rw [hU]
  change ((blk6_omega P Q n : ℕ) : ℂ) * (a n / (blk6_omega P Q n : ℂ)) = a n
  by_cases hω : blk6_omega P Q n = 0
  · have ha0 : a n = 0 := by
      by_contra hne
      obtain ⟨p, hpp, hPp, hpQ, hpn⟩ := hsupp hne
      have hmem : p ∈ (Finset.Icc 1 n).filter
          (fun q : ℕ => q.Prime ∧ P ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q ∧ q ∣ n) := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hpp.one_lt.le, Nat.le_of_dvd (by omega) hpn⟩, hpp, hPp, hpQ, hpn⟩
      have hne0 : blk6_omega P Q n ≠ 0 := Finset.card_ne_zero_of_mem hmem
      exact hne0 hω
    rw [ha0]
    simp
  · have hne : (blk6_omega P Q n : ℂ) ≠ 0 := by exact_mod_cast hω
    field_simp

private theorem blk6a_sum_inv_sq (A B : ℕ) (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Ioc A B, 1 / ((k : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  have key : ∀ B, A ≤ B → ∑ k ∈ Finset.Ioc A B, 1 / ((k : ℝ) ^ 2) ≤ 1 / (A : ℝ) - 1 / (B : ℝ) := by
    intro B hB
    induction B, hB using Nat.le_induction with
    | base => rw [Finset.Ioc_self, Finset.sum_empty, sub_self]
    | succ B hAB ih =>
      rw [Finset.sum_Ioc_succ_top hAB]
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans hA hAB
      have hB0 : (0 : ℝ) < (B : ℝ) := by linarith only [hB1]
      have e1 : 1 / (B : ℝ) - 1 / ((B : ℝ) + 1) = 1 / ((B : ℝ) * ((B : ℝ) + 1)) := by
        field_simp
        ring
      have e2 : 1 / (((B : ℝ) + 1) ^ 2) ≤ 1 / ((B : ℝ) * ((B : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hB0])
      push_cast
      linarith only [ih, e1, e2]
  rcases le_or_gt A B with h | h
  · have h1 := key B h
    have h2 : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith only [h1, h2]
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty]
    positivity

private theorem blk6a_S_eq {b c : ℕ → ℂ} {P Q H : ℝ} {Z N : ℕ}
    (hmem : ∀ v p m, p ∈ blk6a_Pv P Q H v → m ∈ blk6a_Mv H Z v → p * m ∈ Finset.Icc 1 N)
    (t : ℝ) :
    ∑ v ∈ blk6_idxSet P Q H, blk6_Q c P Q H v t * blk6_R b P Q H Z v t =
      ∑ n ∈ Finset.Icc 1 N,
        blk6a_sv b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
  have hQR : ∀ v, blk6_Q c P Q H v t * blk6_R b P Q H Z v t =
      ∑ p ∈ blk6a_Pv P Q H v, ∑ m ∈ blk6a_Mv H Z v,
        blk6a_F b c P Q p m * ((p * m : ℕ) : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
    intro v
    unfold blk6_Q blk6_R primePoly
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun m _ => ?_))
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    unfold blk6a_F
    ring
  simp only [blk6a_sv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [hQR]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, blk6a_ite_t (hmem v p m hp hm)]

/-- Coefficients of `dpoly a Z - Σ_v Q_v R_v`. -/
private def blk6a_e (a b c : ℕ → ℂ) (P Q H : ℝ) (Z n : ℕ) : ℂ :=
  (if n ∈ Finset.Ioc Z (3 * Z) then a n else 0) - blk6a_sv b c P Q H Z n

private theorem blk6a_e_norm {a b c : ℕ → ℂ} {P Q H : ℝ} {Z n : ℕ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hc : ∀ n, ‖c n‖ ≤ 1) (hQ : 0 ≤ Q) (hH : 0 < H) (hn : 1 ≤ n) :
    ‖blk6a_e a b c P Q H Z n‖ ≤ 2 := by
  unfold blk6a_e
  have h1 : ‖(if n ∈ Finset.Ioc Z (3 * Z) then a n else 0)‖ ≤ 1 := by
    split
    · exact ha n
    · rw [norm_zero]; norm_num
  have h2 := blk6a_norm_sv (P := P) (Z := Z) hb hc hQ hH hn
  have h3 := norm_sub_le (if n ∈ Finset.Ioc Z (3 * Z) then a n else 0) (blk6a_sv b c P Q H Z n)
  linarith only [h1, h2, h3]

private theorem blk6a_e_ne {a b c : ℕ → ℂ} {P Q H : ℝ} {Z n : ℕ} (hQ : 0 ≤ Q)
    (h : blk6a_e a b c P Q H Z n ≠ 0) : Z < n := by
  by_contra hle
  rw [not_lt] at hle
  apply h
  have hs : blk6a_sv b c P Q H Z n = 0 := by
    by_contra hs
    have h1 := (blk6a_sv_ne hQ hs).1
    have h2 : (n : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hle
    linarith only [h1, h2]
  unfold blk6a_e
  rw [blk6a_ite_f (by rw [Finset.mem_Ioc]; omega), hs, sub_zero]

private theorem blk6a_e_card {a b c : ℕ → ℂ} {P Q H : ℝ} {Z : ℕ} (hZ : 1 ≤ Z) (hP : 2 ≤ P)
    (hQ : 0 ≤ Q) (hH : 2 ≤ H)
    (hab : ∀ m p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m → a (m * p) = b m * c p)
    (hsupp : ∀ n ∈ Finset.Ioc Z (3 * Z), a n ≠ 0 →
        ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ∣ n) :
    ((((Finset.Icc 1 (6 * Z)).filter (fun n => blk6a_e a b c P Q H Z n ≠ 0)).card : ℕ) : ℝ) ≤
      8 * (Z : ℝ) / H + 24 * (Z : ℝ) / P := by
  have hH0 : 0 < H := by linarith only [hH]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hZR : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := by linarith only [hZR]
  have hinvH : 0 < 1 / H := by positivity
  have hE1 : 1 ≤ Real.exp (1 / H) := Real.one_le_exp hinvH.le
  have hE2 : Real.exp (1 / H) - 1 ≤ 2 / H := by
    have hx : |1 / H| ≤ 1 := by
      rw [abs_of_pos hinvH, div_le_one hH0]
      linarith only [hH]
    have h := Real.abs_exp_sub_one_le hx
    rw [abs_of_pos hinvH] at h
    have h' := le_abs_self (Real.exp (1 / H) - 1)
    have e : 2 * (1 / H) = 2 / H := by ring
    linarith only [h, h', e]
  obtain ⟨A1, hA1⟩ : ∃ s : Finset ℕ, s = Finset.Ioc Z ⌊(Z : ℝ) * Real.exp (1 / H)⌋₊ := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ s : Finset ℕ,
      s = Finset.Ioc (3 * Z) ⌊3 * (Z : ℝ) * Real.exp (1 / H)⌋₊ := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ s : Finset ℕ, s = (Finset.Icc 1 (6 * Z)).filter (fun n => ⌊P⌋₊ ∣ n) :=
    ⟨_, rfl⟩
  obtain ⟨Pall, hPall⟩ : ∃ s : Finset ℕ, s = (Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊).filter Nat.Prime := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ s : Finset ℕ,
      s = Pall.biUnion (fun p => (Finset.Icc 1 (6 * Z)).filter (fun n => p ^ 2 ∣ n)) := ⟨_, rfl⟩
  have hsub : (Finset.Icc 1 (6 * Z)).filter (fun n => blk6a_e a b c P Q H Z n ≠ 0) ⊆
      A1 ∪ A2 ∪ A3 ∪ A4 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hne⟩ := hn
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    apply hne
    have hZn : Z < n := blk6a_e_ne hQ hne
    have hlo : (Z : ℝ) * Real.exp (1 / H) < (n : ℝ) := by
      rw [hA1, Finset.mem_Ioc, not_and, not_le] at h1
      exact Nat.lt_of_floor_lt (h1 hZn)
    have hle3 : n ≤ 3 * Z := by
      by_contra hgt
      rw [not_le] at hgt
      apply hne
      have hs : blk6a_sv b c P Q H Z n = 0 := by
        by_contra hs
        have h5 := (blk6a_sv_ne hQ hs).2
        exact h2 (by rw [hA2, Finset.mem_Ioc]; exact ⟨hgt, Nat.le_floor h5⟩)
      unfold blk6a_e
      rw [blk6a_ite_f (by rw [Finset.mem_Ioc]; omega), hs, sub_zero]
    have hPn : ¬ ⌊P⌋₊ ∣ n := by
      intro hd
      exact h3 (by rw [hA3, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hn1, hnN⟩, hd⟩)
    have hsq : ∀ p : ℕ, p.Prime → P < (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ^ 2 ∣ n := by
      intro p hp hPp hpQ hd
      apply h4
      rw [hA4, Finset.mem_biUnion]
      refine ⟨p, ?_, ?_⟩
      · rw [hPall, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨(Nat.floor_lt hP0.le).mpr hPp, Nat.le_floor hpQ⟩, hp⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hn1, hnN⟩, hd⟩
    have hmemI : n ∈ Finset.Ioc Z (3 * Z) := by rw [Finset.mem_Ioc]; exact ⟨hZn, hle3⟩
    have hgood := blk6a_sv_good (b := b) (c := c) hP1 hQ hH0 hab (hsupp n hmemI) hn1 hlo hle3
      hPn hsq
    unfold blk6a_e
    rw [blk6a_ite_t hmemI, hgood, sub_self]
  -- the four cardinalities
  have hfl1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by exact_mod_cast hP1)
  have hflP : P / 2 ≤ (⌊P⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor P
    linarith only [this, hP]
  have hfl0 : (0 : ℝ) < (⌊P⌋₊ : ℝ) := by linarith only [hflP, hP0]
  have hsixP : 6 * (Z : ℝ) / (⌊P⌋₊ : ℝ) ≤ 12 * (Z : ℝ) / P := by
    calc 6 * (Z : ℝ) / (⌊P⌋₊ : ℝ) ≤ 6 * (Z : ℝ) / (P / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hflP
      _ = 12 * (Z : ℝ) / P := by field_simp; ring
  have hc1 : (A1.card : ℝ) ≤ 2 * (Z : ℝ) / H := by
    rw [hA1, Nat.card_Ioc]
    have hfl : (⌊(Z : ℝ) * Real.exp (1 / H)⌋₊ : ℝ) ≤ (Z : ℝ) * Real.exp (1 / H) :=
      Nat.floor_le (by positivity)
    have hZle : Z ≤ ⌊(Z : ℝ) * Real.exp (1 / H)⌋₊ :=
      Nat.le_floor (by nlinarith only [hE1, hZ0])
    rw [Nat.cast_sub hZle]
    have e : (Z : ℝ) * (2 / H) = 2 * (Z : ℝ) / H := by ring
    nlinarith only [hfl, hE2, hZ0, e]
  have hc2 : (A2.card : ℝ) ≤ 6 * (Z : ℝ) / H := by
    rw [hA2, Nat.card_Ioc]
    have hfl : (⌊3 * (Z : ℝ) * Real.exp (1 / H)⌋₊ : ℝ) ≤ 3 * (Z : ℝ) * Real.exp (1 / H) :=
      Nat.floor_le (by positivity)
    have hZle : 3 * Z ≤ ⌊3 * (Z : ℝ) * Real.exp (1 / H)⌋₊ :=
      Nat.le_floor (by push_cast; nlinarith only [hE1, hZ0])
    rw [Nat.cast_sub hZle]
    push_cast
    have e : (Z : ℝ) * (2 / H) = 2 * (Z : ℝ) / H := by ring
    have e' : 6 * (Z : ℝ) / H = 3 * (2 * (Z : ℝ) / H) := by ring
    nlinarith only [hfl, hE2, hZ0, e, e']
  have hIcc : Finset.Icc 1 (6 * Z) = Finset.Ioc 0 (6 * Z) := by
    ext n
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hc3 : (A3.card : ℝ) ≤ 12 * (Z : ℝ) / P := by
    rw [hA3, hIcc, Nat.Ioc_filter_dvd_card_eq_div]
    refine le_trans Nat.cast_div_le ?_
    push_cast
    exact hsixP
  have hc4 : (A4.card : ℝ) ≤ 12 * (Z : ℝ) / P := by
    have h1 : A4.card ≤ ∑ p ∈ Pall, ((Finset.Icc 1 (6 * Z)).filter (fun n => p ^ 2 ∣ n)).card := by
      rw [hA4]; exact Finset.card_biUnion_le
    have h2 : ∀ p ∈ Pall, ((((Finset.Icc 1 (6 * Z)).filter (fun n => p ^ 2 ∣ n)).card : ℕ) : ℝ) ≤
        6 * (Z : ℝ) * (1 / ((p : ℝ) ^ 2)) := by
      intro p _
      rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
      refine le_trans Nat.cast_div_le ?_
      push_cast
      rw [mul_one_div]
    have h3 : ∑ p ∈ Pall, 1 / ((p : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Ioc ⌊P⌋₊ ⌊Q⌋₊, 1 / ((k : ℝ) ^ 2) := by
      rw [hPall]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    have h4 := blk6a_sum_inv_sq ⌊P⌋₊ ⌊Q⌋₊ hfl1
    have h1' : (A4.card : ℝ) ≤ ∑ p ∈ Pall,
        ((((Finset.Icc 1 (6 * Z)).filter (fun n => p ^ 2 ∣ n)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    calc (A4.card : ℝ) ≤ _ := h1'
      _ ≤ ∑ p ∈ Pall, 6 * (Z : ℝ) * (1 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum h2
      _ = 6 * (Z : ℝ) * ∑ p ∈ Pall, 1 / ((p : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ 6 * (Z : ℝ) * (1 / (⌊P⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans h3 h4) (by positivity)
      _ = 6 * (Z : ℝ) / (⌊P⌋₊ : ℝ) := by ring
      _ ≤ _ := hsixP
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (A1 ∪ A2 ∪ A3) A4
  have hu2 := Finset.card_union_le (A1 ∪ A2) A3
  have hu3 := Finset.card_union_le A1 A2
  have hnat : ((Finset.Icc 1 (6 * Z)).filter (fun n => blk6a_e a b c P Q H Z n ≠ 0)).card ≤
      A1.card + A2.card + A3.card + A4.card := by omega
  have hreal : ((((Finset.Icc 1 (6 * Z)).filter
      (fun n => blk6a_e a b c P Q H Z n ≠ 0)).card : ℕ) : ℝ) ≤
      (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) + (A4.card : ℝ) := by
    exact_mod_cast hnat
  have e : 8 * (Z : ℝ) / H = 2 * (Z : ℝ) / H + 6 * (Z : ℝ) / H := by ring
  have e' : 24 * (Z : ℝ) / P = 12 * (Z : ℝ) / P + 12 * (Z : ℝ) / P := by ring
  linarith only [hreal, hc1, hc2, hc3, hc4, e, e']

/-- MR 2016 Lemma 12 for `dpoly a Z t` over any measurable set `𝒯 ⊆ [-T, T]`, when every
supported `n ∈ (Z, 3Z]` has a prime factor in `[P, Q]`.
Note: `MeasureTheory.volume` is the Lebesgue measure on `ℝ`. -/
theorem blk6_lemma12 :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : ℕ) (P Q H T : ℝ) (𝒯 : Set ℝ) (a b c : ℕ → ℂ),
      1 ≤ Z → (2 : ℝ) ≤ P → P ≤ Q → Q ≤ (Z : ℝ) → (2 : ℝ) ≤ H → (0 : ℝ) ≤ T →
      MeasurableSet 𝒯 → 𝒯 ⊆ Set.Icc (-T) T →
      (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ n, ‖c n‖ ≤ 1) →
      (∀ m p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ m → a (m * p) = b m * c p) →
      (∀ n ∈ Finset.Ioc Z (3 * Z), a n ≠ 0 →
        ∃ p : ℕ, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q ∧ p ∣ n) →
      (∫ t in 𝒯, ‖dpoly a Z t‖ ^ 2) ≤
        K * ((blk6_idxSet P Q H).card : ℝ) *
          (∑ v ∈ blk6_idxSet P Q H,
            ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) +
        K * (T / (Z : ℝ) + 1) * (1 / H + 1 / P) := by
  refine ⟨3456, by norm_num, ?_⟩
  intro Z P Q H T 𝒯 a b c hZ hP hPQ hQZ hH hT h𝒯 h𝒯T ha hb hc hab hsupp
  have hH0 : 0 < H := by linarith only [hH]
  have hQ0 : 0 ≤ Q := by linarith only [hP, hPQ]
  have hP0 : 0 < P := by linarith only [hP]
  have hZR : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by linarith only [hZR]
  have hmem : ∀ v p m, p ∈ blk6a_Pv P Q H v → m ∈ blk6a_Mv H Z v →
      p * m ∈ Finset.Icc 1 (6 * Z) := by
    intro v p m hp hm
    obtain ⟨h1, h2⟩ := blk6a_pm_bounds hQ0 hp hm
    have h3 := blk6a_exp_le_two hH
    have h4 : ((p * m : ℕ) : ℝ) ≤ ((6 * Z : ℕ) : ℝ) := by
      push_cast
      push_cast at h2
      nlinarith only [h2, h3, hZ0]
    have h5 : Z < p * m := by exact_mod_cast h1
    have h6 : p * m ≤ 6 * Z := by exact_mod_cast h4
    rw [Finset.mem_Icc]
    exact ⟨by omega, h6⟩
  have hsubIcc : Finset.Ioc Z (3 * Z) ⊆ Finset.Icc 1 (6 * Z) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    omega
  -- the error polynomial
  have hE : ∀ t : ℝ, dpoly a Z t -
      ∑ v ∈ blk6_idxSet P Q H, blk6_Q c P Q H v t * blk6_R b P Q H Z v t =
      ∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
    intro t
    rw [blk6a_S_eq hmem t]
    have hd : dpoly a Z t = ∑ n ∈ Finset.Icc 1 (6 * Z),
        (if n ∈ Finset.Ioc Z (3 * Z) then a n else 0) *
          (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
      unfold dpoly
      rw [← Finset.sum_subset hsubIcc]
      · exact Finset.sum_congr rfl (fun n hn => by rw [blk6a_ite_t hn])
      · intro n _ hn
        rw [blk6a_ite_f hn, zero_mul]
    rw [hd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold blk6a_e
    ring
  -- mean value bound for the error polynomial
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ,
      κ = ((Finset.Icc 1 (6 * Z)).filter (fun n => blk6a_e a b c P Q H Z n ≠ 0)).card :=
    ⟨_, rfl⟩
  have hκb : (κ : ℝ) ≤ 8 * (Z : ℝ) / H + 24 * (Z : ℝ) / P := by
    rw [hκ]
    exact blk6a_e_card hZ hP hQ0 hH hab hsupp
  have hpt4 : ∀ n ∈ Finset.Icc 1 (6 * Z), blk6a_e a b c P Q H Z n ≠ 0 →
      ‖blk6a_e a b c P Q H Z n‖ ^ 2 ≤ 4 ∧ (Z : ℝ) < (n : ℝ) := by
    intro n hn h
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h2 := blk6a_e_norm (P := P) (Z := Z) ha hb hc hQ0 hH0 hn1
    have h0 := norm_nonneg (blk6a_e a b c P Q H Z n)
    refine ⟨by nlinarith only [h2, h0], ?_⟩
    exact_mod_cast blk6a_e_ne hQ0 h
  have hS1 : ∑ n ∈ Finset.Icc 1 (6 * Z), ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      4 * (κ : ℝ) / (Z : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 (6 * Z), ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 (6 * Z),
            (if blk6a_e a b c P Q H Z n ≠ 0 then 4 / (Z : ℝ) ^ 2 else 0) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          by_cases h : blk6a_e a b c P Q H Z n ≠ 0
          · rw [blk6a_ite_t h]
            obtain ⟨h4, hZn⟩ := hpt4 n hn h
            have hsq : (Z : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hZn, hZ0]
            calc ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right h4 (by positivity)
              _ ≤ 4 / (Z : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
          · rw [blk6a_ite_f h, not_not.mp h, norm_zero]
            norm_num
      _ = 4 * (κ : ℝ) / (Z : ℝ) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hκ]
          ring
  have hS2 : ∑ n ∈ Finset.Icc 1 (6 * Z), ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ) ≤
      4 * (κ : ℝ) / (Z : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 (6 * Z), ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 (6 * Z),
            (if blk6a_e a b c P Q H Z n ≠ 0 then 4 / (Z : ℝ) else 0) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          by_cases h : blk6a_e a b c P Q H Z n ≠ 0
          · rw [blk6a_ite_t h]
            obtain ⟨h4, hZn⟩ := hpt4 n hn h
            calc ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ) ≤ 4 / (n : ℝ) :=
                  div_le_div_of_nonneg_right h4 (by positivity)
              _ ≤ 4 / (Z : ℝ) := div_le_div_of_nonneg_left (by norm_num) hZ0 hZn.le
          · rw [blk6a_ite_f h, not_not.mp h, norm_zero]
            norm_num
      _ = 4 * (κ : ℝ) / (Z : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hκ]
          ring
  have hEint : (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (6 * Z),
      blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) ≤
      1728 * (T / (Z : ℝ) + 1) * (1 / H + 1 / P) := by
    have hmvE := blk6a_mv (Finset.Icc 1 (6 * Z)) (blk6a_e a b c P Q H Z)
      (fun n hn => (Finset.mem_Icc.mp hn).1) (-T) T
    refine le_trans hmvE ?_
    have hr : (κ : ℝ) / (Z : ℝ) ≤ 8 / H + 24 / P := by
      rw [div_le_iff₀ hZ0]
      have e : (8 / H + 24 / P) * (Z : ℝ) = 8 * (Z : ℝ) / H + 24 * (Z : ℝ) / P := by ring
      rw [e]
      exact hκb
    have hw : 8 / H + 24 / P ≤ 24 * (1 / H + 1 / P) := by
      have h1 : 0 < 1 / H := by positivity
      have e1 : 8 / H = 8 * (1 / H) := by ring
      have e2 : 24 / P = 24 * (1 / P) := by ring
      linarith only [h1, e1, e2]
    have hu : 0 ≤ T / (Z : ℝ) := by positivity
    have hr0 : 0 ≤ (κ : ℝ) / (Z : ℝ) := by positivity
    have hw0 : 0 ≤ 1 / H + 1 / P := by positivity
    have e1 : (T - -T) * (4 * (κ : ℝ) / (Z : ℝ) ^ 2) =
        8 * (T / (Z : ℝ)) * ((κ : ℝ) / (Z : ℝ)) := by
      field_simp
      ring
    have e2 : 18 * (4 * (κ : ℝ) / (Z : ℝ)) = 72 * ((κ : ℝ) / (Z : ℝ)) := by ring
    have h1 : (T - -T) * ∑ n ∈ Finset.Icc 1 (6 * Z),
        ‖blk6a_e a b c P Q H Z n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        (T - -T) * (4 * (κ : ℝ) / (Z : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith only [hT])
    have hprod : (8 * (T / (Z : ℝ)) + 72) * ((κ : ℝ) / (Z : ℝ)) ≤
        (8 * (T / (Z : ℝ)) + 72) * (24 * (1 / H + 1 / P)) :=
      mul_le_mul_of_nonneg_left (le_trans hr hw) (by positivity)
    have hlast : (8 * (T / (Z : ℝ)) + 72) * (24 * (1 / H + 1 / P)) ≤
        1728 * (T / (Z : ℝ) + 1) * (1 / H + 1 / P) := by
      nlinarith only [mul_nonneg hu hw0]
    nlinarith only [h1, hS2, e1, e2, hprod, hlast]
  -- continuity and integrability
  have hcd : Continuous (fun t : ℝ => dpoly a Z t) := blk6a_cont (Finset.Ioc Z (3 * Z)) a
  have hcE : Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 (6 * Z),
      blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) := blk6a_cont _ _
  have hcF : ∀ v, Continuous (fun t : ℝ => blk6_Q c P Q H v t * blk6_R b P Q H Z v t) :=
    fun v => (blk6a_cont (blk6a_Pv P Q H v) c).mul
      (blk6a_cont (blk6a_Mv H Z v) (fun m => b m / ((blk6_omega P Q m : ℂ) + 1)))
  have hint : ∀ g : ℝ → ℝ, Continuous g → MeasureTheory.IntegrableOn g 𝒯 :=
    fun g hg => (hg.integrableOn_Icc).mono_set h𝒯T
  -- pointwise Cauchy--Schwarz
  have hpt : ∀ t : ℝ, ‖dpoly a Z t‖ ^ 2 ≤
      2 * ((blk6_idxSet P Q H).card : ℝ) *
        ∑ v ∈ blk6_idxSet P Q H, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 +
      2 * ‖∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2 := by
    intro t
    have hsplit : dpoly a Z t =
        (∑ v ∈ blk6_idxSet P Q H, blk6_Q c P Q H v t * blk6_R b P Q H Z v t) +
        ∑ n ∈ Finset.Icc 1 (6 * Z),
          blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
      rw [← hE t]
      ring
    have h1 := norm_add_le
      (∑ v ∈ blk6_idxSet P Q H, blk6_Q c P Q H v t * blk6_R b P Q H Z v t)
      (∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
    rw [← hsplit] at h1
    have h2 := norm_sum_le (blk6_idxSet P Q H)
      (fun v => blk6_Q c P Q H v t * blk6_R b P Q H Z v t)
    have h3 := sq_sum_le_card_mul_sum_sq (s := blk6_idxSet P Q H)
      (f := fun v => ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖)
    have hA := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hB := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith only [hA, hB, h3,
      sq_nonneg (‖∑ v ∈ blk6_idxSet P Q H, blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ -
        ‖∑ n ∈ Finset.Icc 1 (6 * Z),
          blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖)]
  have hcR : Continuous (fun t : ℝ => 2 * ((blk6_idxSet P Q H).card : ℝ) *
        ∑ v ∈ blk6_idxSet P Q H, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 +
      2 * ‖∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) :=
    (continuous_const.mul (continuous_finsetSum _ (fun v _ => (hcF v).norm.pow 2))).add
      (continuous_const.mul (hcE.norm.pow 2))
  have step1 : (∫ t in 𝒯, ‖dpoly a Z t‖ ^ 2) ≤
      ∫ t in 𝒯, (2 * ((blk6_idxSet P Q H).card : ℝ) *
        ∑ v ∈ blk6_idxSet P Q H, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 +
      2 * ‖∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) :=
    MeasureTheory.setIntegral_mono_on (hint (fun t => ‖dpoly a Z t‖ ^ 2) (hcd.norm.pow 2))
      (hint _ hcR) h𝒯 (fun t _ => hpt t)
  have hcF2 : ∀ v, Continuous
      (fun t : ℝ => ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) :=
    fun v => (hcF v).norm.pow 2
  have hcS : Continuous (fun t : ℝ =>
      ∑ v ∈ blk6_idxSet P Q H, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) :=
    continuous_finsetSum _ (fun v _ => hcF2 v)
  have hcA : Continuous (fun t : ℝ => 2 * ((blk6_idxSet P Q H).card : ℝ) *
      ∑ v ∈ blk6_idxSet P Q H, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) :=
    continuous_const.mul hcS
  have hcB : Continuous (fun t : ℝ => 2 * ‖∑ n ∈ Finset.Icc 1 (6 * Z),
      blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) :=
    continuous_const.mul (hcE.norm.pow 2)
  have hiA := hint _ hcA
  have hiB := hint _ hcB
  have hiF : ∀ v ∈ blk6_idxSet P Q H, MeasureTheory.IntegrableOn
      (fun t : ℝ => ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) 𝒯 :=
    fun v _ => hint (fun t : ℝ => ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2)
      ((hcF v).norm.pow 2)
  have hsplitInt : (∫ t in 𝒯, (2 * ((blk6_idxSet P Q H).card : ℝ) *
        ∑ v ∈ blk6_idxSet P Q H, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 +
      2 * ‖∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2)) =
      2 * ((blk6_idxSet P Q H).card : ℝ) *
        (∑ v ∈ blk6_idxSet P Q H,
          ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) +
      2 * (∫ t in 𝒯, ‖∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) := by
    rw [MeasureTheory.integral_add hiA hiB, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hiF]
  rw [hsplitInt] at step1
  have step3 : (∫ t in 𝒯, ‖∑ n ∈ Finset.Icc 1 (6 * Z),
      blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) ≤
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (6 * Z),
        blk6a_e a b c P Q H Z n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_mono_set ((hcE.norm.pow 2).integrableOn_Icc)
      (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (Filter.Eventually.of_forall (fun x hx => h𝒯T hx))
  have hnn : 0 ≤ ((blk6_idxSet P Q H).card : ℝ) *
      (∑ v ∈ blk6_idxSet P Q H,
        ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun v _ =>
      MeasureTheory.integral_nonneg (fun t => sq_nonneg _)))
  have e1 : 2 * ((blk6_idxSet P Q H).card : ℝ) *
      (∑ v ∈ blk6_idxSet P Q H,
        ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) =
      2 * (((blk6_idxSet P Q H).card : ℝ) *
      (∑ v ∈ blk6_idxSet P Q H,
        ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2)) := by ring
  have e2 : (3456 : ℝ) * ((blk6_idxSet P Q H).card : ℝ) *
      (∑ v ∈ blk6_idxSet P Q H,
        ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2) =
      3456 * (((blk6_idxSet P Q H).card : ℝ) *
      (∑ v ∈ blk6_idxSet P Q H,
        ∫ t in 𝒯, ‖blk6_Q c P Q H v t * blk6_R b P Q H Z v t‖ ^ 2)) := by ring
  have e3 : (3456 : ℝ) * (T / (Z : ℝ) + 1) * (1 / H + 1 / P) =
      2 * (1728 * (T / (Z : ℝ) + 1) * (1 / H + 1 / P)) := by ring
  rw [e2, e3]
  rw [e1] at step1
  linarith only [step1, step3, hEint, hnn]

/-! ### The `J = 1` branch of the engine core -/

private theorem blk6a_exp_idx {P Q H : ℝ} {v : ℕ} (hv : v ∈ blk6_idxSet P Q H) (hQ : 1 ≤ Q)
    (hH : 0 < H) : Real.exp ((v : ℝ) / H) ≤ Q := by
  unfold blk6_idxSet at hv
  rw [Finset.mem_Icc] at hv
  have hQ0 : (0 : ℝ) < Q := by linarith only [hQ]
  have h0 : 0 ≤ H * Real.log Q := mul_nonneg hH.le (Real.log_nonneg hQ)
  have h1 : (v : ℝ) ≤ H * Real.log Q :=
    le_trans (Nat.cast_le.mpr hv.2) (Nat.floor_le h0)
  rw [← Real.exp_log hQ0]
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ hH]
  linarith only [h1]

private theorem blk6a_card_idx (P Q H : ℝ) (hQ : 1 ≤ Q) (hH : 0 ≤ H) :
    ((blk6_idxSet P Q H).card : ℝ) ≤ H * Real.log Q + 1 := by
  unfold blk6_idxSet
  rw [Nat.card_Icc]
  have h : ⌊H * Real.log Q⌋₊ + 1 - ⌊H * Real.log P⌋₊ ≤ ⌊H * Real.log Q⌋₊ + 1 := Nat.sub_le _ _
  have h0 : 0 ≤ H * Real.log Q := mul_nonneg hH (Real.log_nonneg hQ)
  have h1 := Nat.floor_le h0
  have h2 : ((⌊H * Real.log Q⌋₊ + 1 - ⌊H * Real.log P⌋₊ : ℕ) : ℝ) ≤
      ((⌊H * Real.log Q⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at h2
  linarith only [h1, h2]

/-- `G3Hyp` makes every prime block small on `Q₁ ≤ |t| ≤ 10 Y` when `J = 1`. -/
private theorem blk6a_Qsmall {f : ℕ → ℂ} {P₁ Q₁ Y H : ℝ} (hP : 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (hH : 2 ≤ H) (hJ : mrJ P₁ Q₁ Y = 1) (hG3 : G3Hyp f P₁ Q₁ Y) {v : ℕ}
    (hv : v ∈ blk6_idxSet P₁ Q₁ H) {t : ℝ} (ht1 : Q₁ ≤ |t|) (ht2 : |t| ≤ 10 * Y) :
    ‖blk6_Q f P₁ Q₁ H v t‖ ≤ P₁ ^ (-(1 / 4 : ℝ)) / 2 := by
  have hP0 : (0 : ℝ) < P₁ := by linarith only [hP]
  have hQ1 : (1 : ℝ) ≤ Q₁ := le_trans hP hPQ
  have hQ0 : (0 : ℝ) < Q₁ := by linarith only [hQ1]
  have hH0 : (0 : ℝ) < H := by linarith only [hH]
  obtain ⟨hmP, hmQ⟩ := mrP_mrQ_one hP0 hQ0
  have hPJ : mrP P₁ Q₁ (mrJ P₁ Q₁ Y) = P₁ := by rw [hJ, hmP]
  have hT0 : mrT0 P₁ Q₁ Y = Q₁ := by unfold mrT0; rw [hJ, hmQ]
  have hev := blk6a_exp_idx hv hQ1 hH0
  have hlo1 : P₁ ≤ blk6_yLo P₁ H v := le_max_left _ _
  have hlo2 : blk6_yLo P₁ H v ≤ Q₁ := max_le hPQ hev
  have hlo3 : Real.exp ((v : ℝ) / H) ≤ blk6_yLo P₁ H v := le_max_right _ _
  have hhi : blk6_yHi Q₁ H v ≤ 2 * blk6_yLo P₁ H v := by
    have h1 : blk6_yHi Q₁ H v ≤ Real.exp (((v : ℝ) + 1) / H) := min_le_right _ _
    have h2 := blk6a_exp_succ v H
    have h3 := blk6a_exp_le_two hH
    have h4 : 0 < Real.exp ((v : ℝ) / H) := Real.exp_pos _
    nlinarith only [h1, h2, h3, h4, hlo3]
  unfold blk6_Q
  by_cases hyy : blk6_yLo P₁ H v ≤ blk6_yHi Q₁ H v
  · have hsq : Real.sqrt (blk6_yLo P₁ H v) ≤ |t| := by
      have h1 : blk6_yLo P₁ H v ≤ |t| ^ 2 := by nlinarith only [hlo2, ht1, hQ1]
      calc Real.sqrt (blk6_yLo P₁ H v) ≤ Real.sqrt (|t| ^ 2) := Real.sqrt_le_sqrt h1
        _ = |t| := Real.sqrt_sq (abs_nonneg t)
    have hb := hG3 (blk6_yLo P₁ H v) (blk6_yHi Q₁ H v) t (by rw [hPJ]; exact hlo1)
      (by rw [hT0]; linarith only [hlo2, hQ0]) hyy hhi hsq ht2
    refine le_trans hb ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos hP0 hlo1 (by norm_num)
  · rw [not_le] at hyy
    have hfl : ⌊blk6_yHi Q₁ H v⌋₊ ≤ ⌊blk6_yLo P₁ H v⌋₊ := Nat.floor_mono hyy.le
    unfold primePoly
    rw [Finset.Ioc_eq_empty_of_le hfl, Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity

/-- Mean value bound for the cofactor polynomial of block `v`. -/
private theorem blk6a_Rbound {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) {P Q H T : ℝ} {Z v : ℕ}
    (hQ : 1 ≤ Q) (hQZ : Q ≤ (Z : ℝ)) (hev : Real.exp ((v : ℝ) / H) ≤ Q) (hT : 0 ≤ T) :
    (∫ t in (-T)..T, ‖blk6_R b P Q H Z v t‖ ^ 2) ≤ 6 * T * Q / (Z : ℝ) + 54 := by
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by linarith only [hQ, hQZ]
  have hQ0 : (0 : ℝ) < Q := by linarith only [hQ]
  have he := blk6a_exp_mul v H
  have hu' : 0 < Real.exp (-(v : ℝ) / H) := Real.exp_pos _
  have hXQ : (Z : ℝ) ≤ (Z : ℝ) * Real.exp (-(v : ℝ) / H) * Q := by
    have h1 : (Z : ℝ) * Real.exp (-(v : ℝ) / H) * Real.exp ((v : ℝ) / H) ≤
        (Z : ℝ) * Real.exp (-(v : ℝ) / H) * Q :=
      mul_le_mul_of_nonneg_left hev (by positivity)
    have h2 : (Z : ℝ) * Real.exp (-(v : ℝ) / H) * Real.exp ((v : ℝ) / H) = (Z : ℝ) := by
      rw [mul_assoc, mul_comm (Real.exp (-(v : ℝ) / H)), he, mul_one]
    linarith only [h1, h2]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Z : ℝ) * Real.exp (-(v : ℝ) / H) := ⟨_, rfl⟩
  rw [← hX] at hXQ
  have hX1 : 1 ≤ X := by nlinarith only [hXQ, hQZ, hQ0]
  have hX0 : 0 < X := by linarith only [hX1]
  have h3X : 3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H) = 3 * X := by rw [hX]; ring
  unfold blk6_R
  rw [← hX, h3X]
  have hpos : ∀ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊, 1 ≤ m := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    omega
  have hmX : ∀ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊, X < (m : ℝ) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    exact Nat.lt_of_floor_lt hm.1
  have hg : ∀ m : ℕ, ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ≤ 1 := by
    intro m
    have hn : ‖(blk6_omega P Q m : ℂ) + 1‖ = (blk6_omega P Q m : ℝ) + 1 := by
      rw [show (blk6_omega P Q m : ℂ) + 1 = ((blk6_omega P Q m + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast
      ring
    rw [norm_div, hn]
    have h1 : (1 : ℝ) ≤ (blk6_omega P Q m : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (blk6_omega P Q m)
      linarith only [this]
    exact le_trans (div_le_self (norm_nonneg _) h1) (hb m)
  have hcard : ((Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊).card : ℝ) ≤ 3 * X := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith only [hX0]))]
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ 3 * X by linarith only [hX0])
    have h2 := Nat.sub_one_lt_floor X
    linarith only [h1, h2, hX1]
  have hS1 : ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊,
      ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ^ 2 ≤ 3 / X := by
    have hterm : ∀ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊,
        ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ^ 2 ≤ 1 / X ^ 2 := by
      intro m hm
      have h1 := hg m
      have h2 : ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 ≤ 1 := by
        nlinarith only [h1, norm_nonneg (b m / ((blk6_omega P Q m : ℂ) + 1))]
      have h3 : X ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith only [hmX m hm, hX0]
      calc ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ 1 / X ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
    rw [nsmul_eq_mul]
    calc ((Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊).card : ℝ) * (1 / X ^ 2) ≤ 3 * X * (1 / X ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 / X := by field_simp
  have hS2 : ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊,
      ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ≤ 3 := by
    have hterm : ∀ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊,
        ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ≤ 1 / X := by
      intro m hm
      have h1 := hg m
      have h2 : ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 ≤ 1 := by
        nlinarith only [h1, norm_nonneg (b m / ((blk6_omega P Q m : ℂ) + 1))]
      calc ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ≤ 1 / (m : ℝ) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ 1 / X := div_le_div_of_nonneg_left (by norm_num) hX0 (hmX m hm).le
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
    rw [nsmul_eq_mul]
    calc ((Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊).card : ℝ) * (1 / X) ≤ 3 * X * (1 / X) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 := by field_simp
  refine le_trans (blk6a_mv _ _ hpos (-T) T) ?_
  have hinv : 1 / X ≤ Q / (Z : ℝ) := by
    rw [div_le_div_iff₀ hX0 hZ0]
    linarith only [hXQ]
  have h1 : (T - -T) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊3 * X⌋₊,
      ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ^ 2 / (m : ℝ) ^ 2 ≤ (T - -T) * (3 / X) :=
    mul_le_mul_of_nonneg_left hS1 (by linarith only [hT])
  have h2 : (T - -T) * (3 / X) ≤ 6 * T * Q / (Z : ℝ) := by
    have e1 : (T - -T) * (3 / X) = 6 * T * (1 / X) := by ring
    have e2 : 6 * T * Q / (Z : ℝ) = 6 * T * (Q / (Z : ℝ)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hinv (by linarith only [hT])
  linarith only [h1, h2, hS2]

/-- `J = 1` branch of the core: MR section 8.1 only.  One Ramare decomposition (MR Lemma 12) at
the single scale `[P₁, Q₁]`, the pointwise bound of `G3Hyp` on each block, and the
Montgomery--Vaughan mean value theorem.  Neither MR Lemma 13 nor the chain `T_1, ..., T_J` is
needed.  Parameters that work: `H = 2 * P₁ ^ (1/50)` and `P₀ = 10 ^ 6`, see `PROBLEM.md`. -/
theorem blk6_core_one :
    ∃ P₀ Y₀ C : ℝ, 10 ≤ P₀ ∧ 0 < C ∧ ∀ Y P₁ Q₁ : ℝ, Y₀ ≤ Y → P₀ ≤ P₁ → P₁ ≤ Q₁ →
      Real.log Q₁ ^ 800 ≤ P₁ → mrJ P₁ Q₁ Y = 1 →
      ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
      G3Hyp f P₁ Q₁ Y →
      ∀ Z : ℕ, Y ^ (1 / 2 : ℝ) ≤ Z → (Z : ℝ) ≤ 3 * Y →
      ∀ T : ℝ, mrT0 P₁ Q₁ Y ≤ T → T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁ →
        mellinSq (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z (mrT0 P₁ Q₁ Y) T ≤
          C * P₁ ^ (-(1 / 50 : ℝ)) := by
  obtain ⟨K, hK, hL12⟩ := blk6_lemma12
  refine ⟨10, 1, 276 * K, le_refl _, by positivity, ?_⟩
  intro Y P₁ Q₁ hY hP hPQ hlog hJ f hf1 hfm hG3 Z hZ1 hZ2 T hT hTs
  have hP1 : (1 : ℝ) ≤ P₁ := by linarith only [hP]
  have hP2 : (2 : ℝ) ≤ P₁ := by linarith only [hP]
  have hP0 : (0 : ℝ) < P₁ := by linarith only [hP]
  have hQ1 : (1 : ℝ) ≤ Q₁ := le_trans hP1 hPQ
  have hQ0 : (0 : ℝ) < Q₁ := by linarith only [hQ1]
  obtain ⟨hmP, hmQ⟩ := mrP_mrQ_one hP0 hQ0
  have hT0 : mrT0 P₁ Q₁ Y = Q₁ := by unfold mrT0; rw [hJ, hmQ]
  rw [hT0] at hT ⊢
  have hZR : (1 : ℝ) ≤ (Z : ℝ) := le_trans (Real.one_le_rpow hY (by norm_num)) hZ1
  have hZ : 1 ≤ Z := by exact_mod_cast hZR
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by linarith only [hZR]
  have hTpos : 0 ≤ T := by linarith only [hT, hQ0]
  -- the scale `W = P₁ ^ (1/50)` and `u = 1 / W = P₁ ^ (-1/50)`
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = P₁ ^ (1 / 50 : ℝ) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; exact Real.one_le_rpow hP1 (by norm_num)
  have hW0 : 0 < W := by linarith only [hW1]
  have hWP : W ≤ P₁ := by
    rw [hW]
    calc P₁ ^ (1 / 50 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = P₁ := Real.rpow_one P₁
  have hneg : P₁ ^ (-(1 / 50 : ℝ)) = 1 / W := by rw [hW, Real.rpow_neg hP0.le, inv_eq_one_div]
  have hW10 : W ^ 10 = P₁ ^ (1 / 5 : ℝ) := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    norm_num
  have hW800 : W ^ 800 = P₁ ^ (16 : ℝ) := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    norm_num
  have hP16 : P₁ ≤ P₁ ^ (16 : ℝ) := by
    calc P₁ = P₁ ^ (1 : ℝ) := (Real.rpow_one P₁).symm
      _ ≤ P₁ ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hquart : P₁ ^ (-(1 / 4 : ℝ)) ≤ 1 / W ^ 10 := by
    have e : 1 / W ^ 10 = P₁ ^ (-(1 / 5 : ℝ)) := by
      rw [hW10, Real.rpow_neg hP0.le, inv_eq_one_div]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hlogQ0 : 0 ≤ Real.log Q₁ := Real.log_nonneg hQ1
  have hlogW : Real.log Q₁ ≤ W :=
    le_of_pow_le_pow_left₀ (by norm_num) hW0.le (le_trans hlog (by rw [hW800]; exact hP16))
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / W := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hW0]; exact hW1
  have huW : u * W = 1 := by rw [hu]; field_simp
  have hu10 : 1 / W ^ 10 = u ^ 10 := by rw [hu, one_div_pow]
  -- the range of `T`
  have hTs' : T * Q₁ ≤ (Z : ℝ) * W := by
    rw [← hW, le_div_iff₀ hQ0] at hTs
    exact hTs
  have hWQ : W ≤ Q₁ := le_trans hWP hPQ
  have hQZ : Q₁ ≤ (Z : ℝ) := by
    have h1 : Q₁ * Q₁ ≤ T * Q₁ := mul_le_mul_of_nonneg_right hT hQ0.le
    have h2 : (Z : ℝ) * W ≤ (Z : ℝ) * Q₁ := mul_le_mul_of_nonneg_left hWQ hZ0.le
    have h3 : Q₁ * Q₁ ≤ (Z : ℝ) * Q₁ := by linarith only [h1, h2, hTs']
    exact le_of_mul_le_mul_right h3 hQ0
  have hTZ : T / (Z : ℝ) ≤ 1 := by
    rw [div_le_one hZ0]
    have h2 : (Z : ℝ) * W ≤ (Z : ℝ) * Q₁ := mul_le_mul_of_nonneg_left hWQ hZ0.le
    have h3 : T * Q₁ ≤ (Z : ℝ) * Q₁ := by linarith only [h2, hTs']
    exact le_of_mul_le_mul_right h3 hQ0
  have hTQZ : 6 * T * Q₁ / (Z : ℝ) ≤ 6 * W := by
    rw [div_le_iff₀ hZ0]
    linarith only [hTs']
  have hTY : T ≤ 10 * Y := by
    have h1 : T ≤ (Z : ℝ) := by
      have := hTZ
      rw [div_le_one hZ0] at this
      exact this
    have hY0 : (0 : ℝ) ≤ Y := by linarith only [hY]
    linarith only [h1, hZ2, hY0]
  -- the block length `H = 2 W`
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 2 * W := ⟨_, rfl⟩
  have hH2 : 2 ≤ H := by rw [hH]; linarith only [hW1]
  have hH0 : 0 < H := by linarith only [hH2]
  have hIc : ((blk6_idxSet P₁ Q₁ H).card : ℝ) ≤ 3 * W ^ 2 := by
    have h1 := blk6a_card_idx P₁ Q₁ H hQ1 hH0.le
    have h2 : H * Real.log Q₁ ≤ 2 * W * W := by
      rw [hH]
      exact mul_le_mul_of_nonneg_left hlogW (by positivity)
    nlinarith only [h1, h2, hW1]
  -- the coefficient sequence
  have ha : ∀ n, ‖(fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) n‖ ≤ 1 := by
    intro n
    show ‖(mrInd P₁ Q₁ Y n : ℂ) * f n‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |mrInd P₁ Q₁ Y n| ≤ 1 := by
      unfold mrInd
      split
      · norm_num
      · norm_num
    have h2 := hf1 n
    nlinarith only [h1, h2, abs_nonneg (mrInd P₁ Q₁ Y n), norm_nonneg (f n)]
  have hab : ∀ m p : ℕ, p.Prime → P₁ ≤ (p : ℝ) → (p : ℝ) ≤ Q₁ → ¬ p ∣ m →
      (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) (m * p) = f m * f p := by
    intro m p hp hPp hpQ hpm
    have hS : mrInd P₁ Q₁ Y (m * p) = 1 := by
      classical
      unfold mrInd
      refine blk6a_ite_t ?_ _ _
      intro j hj
      rw [hJ, Finset.mem_Icc] at hj
      have hj1 : j = 1 := by omega
      rw [hj1, hmP, hmQ]
      exact ⟨p, hp, hPp, hpQ, dvd_mul_left p m⟩
    show (mrInd P₁ Q₁ Y (m * p) : ℂ) * f (m * p) = f m * f p
    rw [hS, hfm m p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm]
    push_cast
    ring
  have hsupp : ∀ n ∈ Finset.Ioc Z (3 * Z), (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) n ≠ 0 →
      ∃ p : ℕ, p.Prime ∧ P₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q₁ ∧ p ∣ n := by
    intro n _ hn
    by_cases hs : mrSet P₁ Q₁ Y n
    · have hj : (1 : ℕ) ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y) := by
        rw [hJ, Finset.mem_Icc]
        omega
      obtain ⟨p, hp, h1, h2, h3⟩ := hs 1 hj
      rw [hmP] at h1
      rw [hmQ] at h2
      exact ⟨p, hp, h1, h2, h3⟩
    · exfalso
      apply hn
      show (mrInd P₁ Q₁ Y n : ℂ) * f n = 0
      classical
      unfold mrInd
      rw [blk6a_ite_f hs]
      simp
  -- one piece `𝒯 ⊆ {Q₁ ≤ |t| ≤ T}`
  have hpiece : ∀ 𝒯 : Set ℝ, MeasurableSet 𝒯 → 𝒯 ⊆ Set.Icc (-T) T → (∀ t ∈ 𝒯, Q₁ ≤ |t|) →
      (∫ t in 𝒯, ‖dpoly (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z t‖ ^ 2) ≤ 138 * K * u := by
    intro 𝒯 hm hs habs
    have h12 := hL12 Z P₁ Q₁ H T 𝒯 (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) f f hZ hP2 hPQ hQZ
      hH2 hTpos hm hs ha hf1 hf1 hab hsupp
    have hv : ∀ v ∈ blk6_idxSet P₁ Q₁ H,
        (∫ t in 𝒯, ‖blk6_Q f P₁ Q₁ H v t * blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤ 15 * u ^ 19 := by
      intro v hvI
      have hQb : ∀ t ∈ 𝒯, ‖blk6_Q f P₁ Q₁ H v t‖ ≤ u ^ 10 / 2 := by
        intro t ht
        have htT : |t| ≤ T := abs_le.mpr (hs ht)
        have h1 := blk6a_Qsmall hP1 hPQ hH2 hJ hG3 hvI (habs t ht) (le_trans htT hTY)
        have h2 : P₁ ^ (-(1 / 4 : ℝ)) / 2 ≤ u ^ 10 / 2 := by
          rw [← hu10]
          linarith only [hquart]
        exact le_trans h1 h2
      have hcQ : Continuous (fun t : ℝ => blk6_Q f P₁ Q₁ H v t) :=
        blk6a_cont (blk6a_Pv P₁ Q₁ H v) f
      have hcR : Continuous (fun t : ℝ => blk6_R f P₁ Q₁ H Z v t) :=
        blk6a_cont (blk6a_Mv H Z v) (fun m => f m / ((blk6_omega P₁ Q₁ m : ℂ) + 1))
      have hcQR2 : Continuous
          (fun t : ℝ => ‖blk6_Q f P₁ Q₁ H v t * blk6_R f P₁ Q₁ H Z v t‖ ^ 2) :=
        (hcQ.mul hcR).norm.pow 2
      have hcR2 : Continuous (fun t : ℝ => ‖blk6_R f P₁ Q₁ H Z v t‖ ^ 2) := hcR.norm.pow 2
      have hcR2' : Continuous (fun t : ℝ => (u ^ 10 / 2) ^ 2 * ‖blk6_R f P₁ Q₁ H Z v t‖ ^ 2) :=
        continuous_const.mul hcR2
      have step1 : (∫ t in 𝒯, ‖blk6_Q f P₁ Q₁ H v t * blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤
          ∫ t in 𝒯, (u ^ 10 / 2) ^ 2 * ‖blk6_R f P₁ Q₁ H Z v t‖ ^ 2 := by
        refine MeasureTheory.setIntegral_mono_on (hcQR2.integrableOn_Icc.mono_set hs)
          (hcR2'.integrableOn_Icc.mono_set hs) hm (fun t ht => ?_)
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQb t ht) 2)
          (sq_nonneg _)
      rw [MeasureTheory.integral_const_mul] at step1
      have step2 : (∫ t in 𝒯, ‖blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤
          ∫ t in (-T)..T, ‖blk6_R f P₁ Q₁ H Z v t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith only [hTpos]),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set hcR2.integrableOn_Icc
          (Filter.Eventually.of_forall (fun t => sq_nonneg _))
          (Filter.Eventually.of_forall (fun x hx => hs hx))
      have step3 := blk6a_Rbound (P := P₁) (H := H) (Z := Z) (v := v) hf1 hQ1 hQZ
        (blk6a_exp_idx hvI hQ1 hH0) hTpos
      have hc0 : 0 ≤ (u ^ 10 / 2) ^ 2 := sq_nonneg _
      have h4 : (u ^ 10 / 2) ^ 2 * (∫ t in 𝒯, ‖blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤
          (u ^ 10 / 2) ^ 2 * (6 * W + 54) :=
        mul_le_mul_of_nonneg_left (by linarith only [step2, step3, hTQZ]) hc0
      have e : u ^ 20 * W = u ^ 19 := by
        rw [show u ^ 20 = u ^ 19 * u by ring, mul_assoc, huW, mul_one]
      have h5 : (u ^ 10 / 2) ^ 2 * (6 * W + 54) ≤ 15 * u ^ 19 := by
        have h54 : 6 * W + 54 ≤ 60 * W := by linarith only [hW1]
        have hu20 : 0 ≤ u ^ 20 := by positivity
        calc (u ^ 10 / 2) ^ 2 * (6 * W + 54) = u ^ 20 / 4 * (6 * W + 54) := by ring
          _ ≤ u ^ 20 / 4 * (60 * W) := mul_le_mul_of_nonneg_left h54 (by positivity)
          _ = 15 * (u ^ 20 * W) := by ring
          _ = 15 * u ^ 19 := by rw [e]
      linarith only [step1, h4, h5]
    have hsumv : (∑ v ∈ blk6_idxSet P₁ Q₁ H,
        ∫ t in 𝒯, ‖blk6_Q f P₁ Q₁ H v t * blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤
        ((blk6_idxSet P₁ Q₁ H).card : ℝ) * (15 * u ^ 19) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ _ hv) ?_
      rw [nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ ((blk6_idxSet P₁ Q₁ H).card : ℝ) := Nat.cast_nonneg _
    have hmain : K * ((blk6_idxSet P₁ Q₁ H).card : ℝ) *
        (∑ v ∈ blk6_idxSet P₁ Q₁ H,
          ∫ t in 𝒯, ‖blk6_Q f P₁ Q₁ H v t * blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤ 135 * K * u := by
      have h1 : K * ((blk6_idxSet P₁ Q₁ H).card : ℝ) *
          (∑ v ∈ blk6_idxSet P₁ Q₁ H,
            ∫ t in 𝒯, ‖blk6_Q f P₁ Q₁ H v t * blk6_R f P₁ Q₁ H Z v t‖ ^ 2) ≤
          K * ((blk6_idxSet P₁ Q₁ H).card : ℝ) *
            (((blk6_idxSet P₁ Q₁ H).card : ℝ) * (15 * u ^ 19)) :=
        mul_le_mul_of_nonneg_left hsumv (by positivity)
      have h2 : ((blk6_idxSet P₁ Q₁ H).card : ℝ) * ((blk6_idxSet P₁ Q₁ H).card : ℝ) ≤
          (3 * W ^ 2) * (3 * W ^ 2) := mul_le_mul hIc hIc hI0 (by positivity)
      have e : W ^ 4 * u ^ 19 = u ^ 15 := by
        calc W ^ 4 * u ^ 19 = (u * W) ^ 4 * u ^ 15 := by ring
          _ = u ^ 15 := by rw [huW, one_pow, one_mul]
      have h3 : u ^ 15 ≤ u := by
        calc u ^ 15 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
          _ = u := pow_one u
      have hKu : 0 ≤ K * (15 * u ^ 19) := by positivity
      have h4 : K * ((blk6_idxSet P₁ Q₁ H).card : ℝ) *
            (((blk6_idxSet P₁ Q₁ H).card : ℝ) * (15 * u ^ 19)) =
          (((blk6_idxSet P₁ Q₁ H).card : ℝ) * ((blk6_idxSet P₁ Q₁ H).card : ℝ)) *
            (K * (15 * u ^ 19)) := by ring
      have h5 : (((blk6_idxSet P₁ Q₁ H).card : ℝ) * ((blk6_idxSet P₁ Q₁ H).card : ℝ)) *
            (K * (15 * u ^ 19)) ≤ ((3 * W ^ 2) * (3 * W ^ 2)) * (K * (15 * u ^ 19)) :=
        mul_le_mul_of_nonneg_right h2 hKu
      have h6 : ((3 * W ^ 2) * (3 * W ^ 2)) * (K * (15 * u ^ 19)) = 135 * K * (W ^ 4 * u ^ 19) := by
        ring
      rw [e] at h6
      have h7 : 135 * K * u ^ 15 ≤ 135 * K * u := mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith only [h1, h4, h5, h6, h7]
    have herr : K * (T / (Z : ℝ) + 1) * (1 / H + 1 / P₁) ≤ 3 * K * u := by
      have h1 : 1 / H = u / 2 := by rw [hH, hu]; field_simp
      have h2 : 1 / P₁ ≤ u := by
        rw [hu]
        exact one_div_le_one_div_of_le hW0 hWP
      have h3 : 0 ≤ T / (Z : ℝ) := by positivity
      have h4 : (T / (Z : ℝ) + 1) * (1 / H + 1 / P₁) ≤ 2 * (u / 2 + u) := by
        rw [h1]
        have h5 : 0 ≤ u / 2 + 1 / P₁ := by positivity
        calc (T / (Z : ℝ) + 1) * (u / 2 + 1 / P₁) ≤ 2 * (u / 2 + 1 / P₁) :=
              mul_le_mul_of_nonneg_right (by linarith only [hTZ]) h5
          _ ≤ 2 * (u / 2 + u) := by linarith only [h2]
      have h6 : K * ((T / (Z : ℝ) + 1) * (1 / H + 1 / P₁)) ≤ K * (2 * (u / 2 + u)) :=
        mul_le_mul_of_nonneg_left h4 hK.le
      have e1 : K * (T / (Z : ℝ) + 1) * (1 / H + 1 / P₁) =
          K * ((T / (Z : ℝ) + 1) * (1 / H + 1 / P₁)) := by ring
      have e2 : K * (2 * (u / 2 + u)) = 3 * K * u := by ring
      linarith only [h6, e1, e2]
    linarith only [h12, hmain, herr]
  -- the two halves of `mellinSq`
  have hQT : -T ≤ -Q₁ := by linarith only [hT]
  have hA := hpiece (Set.Icc Q₁ T) measurableSet_Icc
    (fun t ht => ⟨by linarith only [ht.1, hQ0, hTpos], ht.2⟩)
    (fun t ht => le_trans ht.1 (le_abs_self t))
  have hB := hpiece (Set.Icc (-T) (-Q₁)) measurableSet_Icc
    (fun t ht => ⟨ht.1, by linarith only [ht.2, hQ0, hTpos]⟩)
    (fun t ht => by rw [abs_of_neg (by linarith only [ht.2, hQ0])]; linarith only [ht.2])
  unfold mellinSq
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hQT,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    hneg, ← hu]
  linarith only [hA, hB]

end
end Mr2016
