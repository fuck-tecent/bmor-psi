import Conjectures.Erdos.EpsMrtMinorArc

noncomputable section

namespace Conjectures.Erdos.SmoothTriplesShortMinorArcsTwoLengthsAux

open Finset MeasureTheory Filter

private def ePhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma ePhase_norm (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eventually_mul_pow_lt_exp (c : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, c * x ^ n < Real.exp x := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    Filter.eventually_gt_atTop (0 : ℝ)] with x hx _
  have h1 : c * x ^ n * Real.exp (-x) < 1 := by simpa [mul_assoc] using hx
  have hexp : 0 < Real.exp x := Real.exp_pos x
  calc c * x ^ n = (c * x ^ n * Real.exp (-x)) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ < 1 * Real.exp x := mul_lt_mul_of_pos_right h1 hexp
    _ = Real.exp x := one_mul _

private lemma sum_Ioc_split (g : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Finset.Ioc a c, g n = (∑ n ∈ Finset.Ioc a b, g n) + ∑ n ∈ Finset.Ioc b c, g n := by
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma sum_Ioc_blocks (g : ℕ → ℂ) (t H : ℝ) (hH : 0 ≤ H) :
    ∀ m : ℕ, ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + (m : ℝ) * H⌋₊, g n =
      ∑ j ∈ Finset.range m, ∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, g n := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : ⌊t⌋₊ ≤ ⌊t + (m : ℝ) * H⌋₊ :=
      Nat.floor_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : ⌊t + (m : ℝ) * H⌋₊ ≤ ⌊t + ((m + 1 : ℕ) : ℝ) * H⌋₊ := by
      apply Nat.floor_mono
      push_cast
      linarith
    have heq : t + ((m + 1 : ℕ) : ℝ) * H = t + (m : ℝ) * H + H := by
      push_cast
      ring
    rw [sum_Ioc_split g h1 h2, ih, Finset.sum_range_succ, heq]

private lemma card_Ioc_floor_le (u L : ℝ) (hu : 0 ≤ u) (hL : 0 ≤ L) :
    ((Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊).card : ℝ) ≤ L + 1 := by
  rw [Nat.card_Ioc]
  have hle : ⌊u⌋₊ ≤ ⌊u + L⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub hle]
  have h1 : (⌊u + L⌋₊ : ℝ) ≤ u + L := Nat.floor_le (by linarith)
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  linarith

private lemma norm_sum_Ioc_le (g : ℕ → ℂ) (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (u L : ℝ) (hu : 0 ≤ u) (hL : 0 ≤ L) :
    ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊, g n‖ ≤ L + 1 := by
  calc ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊, g n‖
      ≤ ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun n hn => hg n ?_)
        have hgt := (Finset.mem_Ioc.mp hn).1
        omega
    _ = ((Finset.Ioc ⌊u⌋₊ ⌊u + L⌋₊).card : ℝ) := by simp
    _ ≤ L + 1 := card_Ioc_floor_le u L hu hL

private lemma floor_const_on_Ioo (c u v : ℝ) (hu : 0 ≤ u) (huv_le : u ≤ v) (hc : 0 ≤ c) (huv : v ≤ u + 1) :
    let p : ℝ := min (max u (((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c)) v
    (∀ t ∈ Set.uIoo u p, ⌊t + c⌋₊ = ⌊u + c⌋₊) ∧
    (∀ t ∈ Set.uIoo p v, ⌊t + c⌋₊ = ⌊u + c⌋₊ + 1) := by
  intro p
  have hfl_le : (⌊u + c⌋₊ : ℝ) ≤ u + c := Nat.floor_le (by linarith)
  have hfl_lt : u + c < (⌊u + c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u + c)
  have h1 : u ≤ ((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c := by push_cast; linarith
  have hup : u ≤ p := le_min (le_max_left _ _) huv_le
  have hpv : p ≤ v := min_le_right _ _
  constructor
  · intro t ht
    rw [Set.uIoo_of_le hup] at ht
    have hp_le : p ≤ ((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c := by
      dsimp only [p]
      exact le_trans (min_le_left _ _) (max_le h1 le_rfl)
    refine (Nat.floor_eq_iff (by linarith [ht.1])).mpr ⟨by linarith [ht.1], ?_⟩
    push_cast at hp_le ⊢
    linarith [ht.2]
  · intro t ht
    rw [Set.uIoo_of_le hpv] at ht
    have hp_eq : p = ((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c := by
      have hp_alt : p = min (((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c) v := by
        dsimp only [p]; rw [max_eq_right h1]
      by_cases h2 : ((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c ≤ v
      · rw [hp_alt, min_eq_left h2]
      · exfalso
        have hpv_eq : p = v := by rw [hp_alt, min_eq_right (le_of_not_ge h2)]
        rw [hpv_eq] at ht
        linarith [ht.1, ht.2]
    refine (Nat.floor_eq_iff (by linarith [ht.1, hp_eq])).mpr ⟨?_, ?_⟩
    · push_cast at hp_eq ⊢; linarith [ht.1]
    · push_cast; linarith [ht.2, huv, hfl_lt]

private lemma intervalIntegrable_window_unit (g : ℕ → ℂ)
    (u v c L : ℝ) (hu : 0 ≤ u) (huv_le : u ≤ v) (huv1 : v ≤ u + 1) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t + c⌋₊ ⌊t + c + L⌋₊, g n‖)
      MeasureTheory.volume u v := by
  let p₁ : ℝ := min (max u (((⌊u + c⌋₊ + 1 : ℕ) : ℝ) - c)) v
  let p₂ : ℝ := min (max u (((⌊u + (c + L)⌋₊ + 1 : ℕ) : ℝ) - (c + L))) v
  have hp1_l : u ≤ p₁ := le_min (le_max_left _ _) huv_le
  have hp1_r : p₁ ≤ v := min_le_right _ _
  have hp2_l : u ≤ p₂ := le_min (le_max_left _ _) huv_le
  have hp2_r : p₂ ≤ v := min_le_right _ _
  have h1 := floor_const_on_Ioo c u v hu huv_le hc huv1
  have h2 := floor_const_on_Ioo (c + L) u v hu huv_le (by linarith) huv1
  let r₁ : ℝ := min p₁ p₂
  let r₂ : ℝ := max p₁ p₂
  have hr1_l : u ≤ r₁ := le_min hp1_l hp2_l
  have hr12 : r₁ ≤ r₂ := le_trans (min_le_left _ _) (le_max_left _ _)
  have hr2_r : r₂ ≤ v := max_le hp1_r hp2_r
  have hseg : ∀ (x y : ℝ), u ≤ x → x ≤ y → y ≤ v →
      (y ≤ p₁ ∨ p₁ ≤ x) → (y ≤ p₂ ∨ p₂ ≤ x) →
      IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t + c⌋₊ ⌊t + c + L⌋₊, g n‖)
        MeasureTheory.volume x y := by
    intro x y hux hxy hyv hs1 hs2
    have hfa : ∃ a : ℕ, ∀ t ∈ Set.uIoo x y, ⌊t + c⌋₊ = a := by
      rcases hs1 with hle | hge
      · refine ⟨⌊u + c⌋₊, fun t ht => h1.1 t ?_⟩
        rw [Set.uIoo_of_le hxy] at ht; rw [Set.uIoo_of_le hp1_l]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · refine ⟨⌊u + c⌋₊ + 1, fun t ht => h1.2 t ?_⟩
        rw [Set.uIoo_of_le hxy] at ht; rw [Set.uIoo_of_le hp1_r]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfb : ∃ b : ℕ, ∀ t ∈ Set.uIoo x y, ⌊t + c + L⌋₊ = b := by
      rcases hs2 with hle | hge
      · refine ⟨⌊u + (c + L)⌋₊, fun t ht => ?_⟩
        have heq : t + c + L = t + (c + L) := by ring
        rw [heq]; refine h2.1 t ?_
        rw [Set.uIoo_of_le hxy] at ht; rw [Set.uIoo_of_le hp2_l]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · refine ⟨⌊u + (c + L)⌋₊ + 1, fun t ht => ?_⟩
        have heq : t + c + L = t + (c + L) := by ring
        rw [heq]; refine h2.2 t ?_
        rw [Set.uIoo_of_le hxy] at ht; rw [Set.uIoo_of_le hp2_r]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hfa with ⟨a, ha⟩
    rcases hfb with ⟨b, hb⟩
    refine (intervalIntegrable_const (c := ‖∑ n ∈ Finset.Ioc a b, g n‖)).congr_uIoo ?_
    intro t ht
    dsimp only
    rw [ha t ht, hb t ht]
  have hi1 := hseg u r₁ le_rfl hr1_l (le_trans hr12 hr2_r) (Or.inl (min_le_left _ _)) (Or.inl (min_le_right _ _))
  have hi2 : IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t + c⌋₊ ⌊t + c + L⌋₊, g n‖)
      MeasureTheory.volume r₁ r₂ := by
    by_cases h12 : p₁ ≤ p₂
    · have hr1 : r₁ = p₁ := min_eq_left h12
      have hr2 : r₂ = p₂ := max_eq_right h12
      exact hseg r₁ r₂ hr1_l hr12 hr2_r (Or.inr hr1.ge) (Or.inl hr2.le)
    · have h21 : p₂ ≤ p₁ := le_of_not_ge h12
      have hr1 : r₁ = p₂ := min_eq_right h21
      have hr2 : r₂ = p₁ := max_eq_left h21
      exact hseg r₁ r₂ hr1_l hr12 hr2_r (Or.inl hr2.le) (Or.inr hr1.ge)
  have hi3 := hseg r₂ v (le_trans hr1_l hr12) hr2_r le_rfl (Or.inr (le_max_left _ _)) (Or.inr (le_max_right _ _))
  exact (hi1.trans hi2).trans hi3

private lemma intervalIntegrable_window (g : ℕ → ℂ) (_hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (a b c L : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t + c⌋₊ ⌊t + c + L⌋₊, g n‖)
      MeasureTheory.volume a b := by
  have hnat : ∀ N : ℕ,
      IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t + c⌋₊ ⌊t + c + L⌋₊, g n‖)
        MeasureTheory.volume 0 (N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := intervalIntegrable_window_unit g (N : ℝ) ((N + 1 : ℕ) : ℝ) c L
        (Nat.cast_nonneg N) (by push_cast; linarith) (by push_cast; linarith) hc hL
      exact ih.trans hstep
  have hN := hnat (⌊b⌋₊ + 1)
  have hb_le : b ≤ ((⌊b⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one b).le
  refine hN.mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (le_trans (le_trans ha hab) hb_le)]
  exact Set.Icc_subset_Icc ha hb_le

private lemma intervalIntegral_Ioc_eq_Icc_uIoo (f : ℕ → ℂ) (α H u v : ℝ)
    (k : ℕ) (huk : (k : ℝ) ≤ u) (huv : u ≤ v) (hvk : v ≤ (k : ℝ) + 1) :
    ∀ x ∈ Set.uIoo u v,
      ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n * ePhase (α * (n : ℝ))‖ =
      ‖∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊,
        f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖ := by
  intro x hx
  rw [Set.uIoo_of_le huv] at hx
  have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])).mpr
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hceil_gt : k < ⌈x⌉₊ := Nat.lt_ceil.mpr (by linarith [hx.1])
  have hceil_le : ⌈x⌉₊ ≤ k + 1 := by
    refine Nat.ceil_le.mpr ?_
    push_cast; linarith [hx.2]
  have hceil : ⌈x⌉₊ = k + 1 := by omega
  have hset : Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊ = Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊ := by
    rw [hfl, hceil]
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset]
  apply congrArg norm
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold ePhase
  have harg : (2 * Real.pi * (α * (n : ℝ)) : ℝ) = 2 * Real.pi * α * ((n : ℤ) : ℝ) := by
    rw [Int.cast_natCast]; ring
  rw [harg]

private lemma intervalIntegral_sum_range (F : ℕ → ℝ → ℝ) (a b : ℝ) (m : ℕ)
    (hint : ∀ j < m, IntervalIntegrable (F j) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ j ∈ Finset.range m, F j t) MeasureTheory.volume a b ∧
    (∫ t in a..b, ∑ j ∈ Finset.range m, F j t) = ∑ j ∈ Finset.range m, ∫ t in a..b, F j t := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hi, heq⟩ := ih (fun j hj => hint j (Nat.lt_succ_of_lt hj))
    have hm := hint m (Nat.lt_succ_self m)
    have hfn : (fun t => ∑ j ∈ Finset.range (m + 1), F j t) =
        fun t => (∑ j ∈ Finset.range m, F j t) + F m t := by
      ext t; exact Finset.sum_range_succ (fun j => F j t) m
    rw [hfn]
    refine ⟨hi.add hm, ?_⟩
    rw [intervalIntegral.integral_add hi hm, heq, Finset.sum_range_succ]

private lemma intervalIntegral_Ioc_eq_Icc (f : ℕ → ℂ) (hf_bdd : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (α X H : ℝ) (hX : 0 ≤ X) (hH : 0 ≤ H) :
    (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, f n * ePhase (α * (n : ℝ))‖) =
    (∫ x in (0 : ℝ)..X, ‖∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊,
      f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖) := by
  let Lhs : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + H⌋₊, f n * ePhase (α * (n : ℝ))‖
  let Rhs : ℝ → ℝ := fun x => ‖∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊,
      f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖
  have hgbdd : ∀ n : ℕ, 0 < n → ‖f n * ePhase (α * (n : ℝ))‖ ≤ 1 := by
    intro n hn; rw [norm_mul, ePhase_norm, mul_one]; exact hf_bdd n hn
  have hstep : ∀ (u v : ℝ) (k : ℕ), (k : ℝ) ≤ u → u ≤ v → v ≤ (k : ℝ) + 1 →
      IntervalIntegrable Lhs MeasureTheory.volume u v ∧
      IntervalIntegrable Rhs MeasureTheory.volume u v ∧
      (∫ t in u..v, Lhs t) = ∫ x in u..v, Rhs x := by
    intro u v k huk huv hvk
    have hL : IntervalIntegrable Lhs MeasureTheory.volume u v := by
      have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg k) huk
      simpa [Lhs] using intervalIntegrable_window (fun n => f n * ePhase (α * (n : ℝ))) hgbdd
        u v 0 H hu0 huv le_rfl hH
    have heq_oo : ∀ x ∈ Set.uIoo u v, Lhs x = Rhs x :=
      intervalIntegral_Ioc_eq_Icc_uIoo f α H u v k huk huv hvk
    have hR : IntervalIntegrable Rhs MeasureTheory.volume u v := hL.congr_uIoo heq_oo
    exact ⟨hL, hR, intervalIntegral.integral_congr_uIoo heq_oo⟩
  have hnat : ∀ N : ℕ,
      IntervalIntegrable Lhs MeasureTheory.volume 0 (N : ℝ) ∧
      IntervalIntegrable Rhs MeasureTheory.volume 0 (N : ℝ) ∧
      (∫ t in (0 : ℝ)..(N : ℝ), Lhs t) = ∫ x in (0 : ℝ)..(N : ℝ), Rhs x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := hstep (N : ℝ) ((N + 1 : ℕ) : ℝ) N le_rfl (by push_cast; linarith) (by push_cast; linarith)
      refine ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hs.1,
          ← intervalIntegral.integral_add_adjacent_intervals ih.2.1 hs.2.1,
          ih.2.2, hs.2.2]
  have hfl := hnat ⌊X⌋₊
  have htail := hstep (⌊X⌋₊ : ℝ) X ⌊X⌋₊ le_rfl (Nat.floor_le hX) (Nat.lt_floor_add_one X).le
  rw [← intervalIntegral.integral_add_adjacent_intervals hfl.1 htail.1,
      ← intervalIntegral.integral_add_adjacent_intervals hfl.2.1 htail.2.1,
      hfl.2.2, htail.2.2]

private lemma reduced_rational_sep (q₀ : ℕ) (a₀ : ℤ) (hq₀ : 1 ≤ q₀)
    (q' : ℕ) (a' : ℤ) (hq' : 1 ≤ q')
    (hgt : q' < q₀ / Nat.gcd a₀.natAbs q₀) :
    let g := Nat.gcd a₀.natAbs q₀
    let q := q₀ / g
    1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a₀ : ℝ) / (q₀ : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
  intro g q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a₀.natAbs (by omega)
  have hgdvd_q : g ∣ q₀ := Nat.gcd_dvd_right a₀.natAbs q₀
  have hgdvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₀.natAbs q₀)
  let a : ℤ := a₀ / (g : ℤ)
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hgdvd_q
  have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hgdvd_a
  have hq_pos : 0 < q := by
    have : 0 < q * g := by omega
    exact Nat.pos_of_mul_pos_right this
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_abs : a.natAbs = a₀.natAbs / g := by
      have h1 : a.natAbs * g = a₀.natAbs := by
        have := congrArg Int.natAbs ha_mul
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_div_of_mul_eq_left hg_pos.ne' h1
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hrat_eq : (a₀ : ℝ) / (q₀ : ℝ) = (a : ℝ) / (q : ℝ) := by
    have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have haR : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast ha_mul.symm
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [haR, hqR, mul_div_mul_right _ _ hgR]
  rw [hrat_eq]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq'R_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_ne : a * (q' : ℤ) - a' * (q : ℤ) ≠ 0 := by
    intro hzero
    have heq : a * (q' : ℤ) = a' * (q : ℤ) := sub_eq_zero.mp hzero
    have hdvd1 : (q : ℤ) ∣ a * (q' : ℤ) := ⟨a', by linarith⟩
    have hdvd2 : q ∣ a.natAbs * q' := by
      have := Int.natCast_dvd.mp hdvd1
      simpa [Int.natAbs_mul] using this
    have hdvd3 : q ∣ q' := hcop.symm.dvd_of_dvd_mul_left hdvd2
    have hle : q ≤ q' := Nat.le_of_dvd (by omega) hdvd3
    have hlt : q' < q := hgt
    omega
  have habs_ge1 : (1 : ℝ) ≤ |(a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |a * (q' : ℤ) - a' * (q : ℤ)| := Int.one_le_abs hnum_ne
    have h2 : (1 : ℝ) ≤ ((|a * (q' : ℤ) - a' * (q : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hsub_eq : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) =
      ((a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ)) / ((q : ℝ) * (q' : ℝ)) := by
    field_simp [hqR_pos.ne', hq'R_pos.ne']
  rw [hsub_eq, abs_div, abs_of_pos (mul_pos hqR_pos hq'R_pos)]
  exact div_le_div_of_nonneg_right habs_ge1 (mul_pos hqR_pos hq'R_pos).le

end Conjectures.Erdos.SmoothTriplesShortMinorArcsTwoLengthsAux

theorem Conjectures.Erdos.SmoothTriplesShortMinorArcsTwoLengths : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in Filter.atTop, ∀ X : ℝ, D ≤ X →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
    ∀ α : ℝ, (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt (Real.log D) →
      ∀ a : ℤ, (Real.log D)^5 / D < |α - (a : ℝ)/(q : ℝ)|) →
    let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+D⌋₊,
       f n * e (α * (n : ℝ))‖) ≤
       C * X * D * (Real.log (Real.log D) / (Real.log D) ^ (1/10 : ℝ) +
         1 / (Real.log X) ^ (1/700 : ℝ))) := by
  classical
  open Conjectures.Erdos.SmoothTriplesShortMinorArcsTwoLengthsAux in
  obtain ⟨B, hBpos, hMRT⟩ := Conjectures.Erdos.EpsMrtMinorArc
  refine ⟨2 * B + 1, by linarith, ?_⟩
  have ht_log : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have ht_u : Filter.Tendsto (fun D : ℝ => (Real.log D) ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp ht_log
  have hev1 : ∀ᶠ D : ℝ in Filter.atTop, 10 ≤ D ∧ Real.exp (Real.exp 1) ≤ D :=
    (Filter.eventually_ge_atTop (10 : ℝ)).and (Filter.eventually_ge_atTop (Real.exp (Real.exp 1)))
  have hev2 : ∀ᶠ D : ℝ in Filter.atTop, Real.log 10 ≤ (Real.log D) ^ (1 / 10 : ℝ) :=
    ht_u.eventually (Filter.eventually_ge_atTop (Real.log 10))
  have hev3 : ∀ᶠ D : ℝ in Filter.atTop, 2 * (Real.log D) ^ 11 < Real.exp (Real.log D) :=
    ht_log.eventually (eventually_mul_pow_lt_exp 2 11)
  have hev4 : ∀ᶠ D : ℝ in Filter.atTop,
      2 * (((Real.log D) ^ (1 / 10 : ℝ)) ^ 10) ^ 6 < Real.exp ((Real.log D) ^ (1 / 10 : ℝ)) := by
    have h60 : ∀ᶠ u : ℝ in Filter.atTop, 2 * (u ^ 10) ^ 6 < Real.exp u := by
      have ht6 : Filter.Tendsto (fun u : ℝ => u / 6) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id
      have h10 := ht6.eventually (eventually_mul_pow_lt_exp (2 * (6 : ℝ) ^ 10) 10)
      filter_upwards [h10, Filter.eventually_gt_atTop (0 : ℝ)] with u hu hupos
      have hbase : 2 * u ^ 10 < Real.exp (u / 6) := by
        have heq : 2 * (6 : ℝ) ^ 10 * (u / 6) ^ 10 = 2 * u ^ 10 := by
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
        rwa [heq] at hu
      have hpow6 : (2 * u ^ 10) ^ 6 < (Real.exp (u / 6)) ^ 6 :=
        pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
      have hexp6 : (Real.exp (u / 6)) ^ 6 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hle6 : 2 * (u ^ 10) ^ 6 ≤ (2 * u ^ 10) ^ 6 := by
        rw [mul_pow]; have hnn : 0 ≤ (u ^ 10) ^ 6 := by positivity
        norm_num; linarith only [hnn]
      linarith only [hle6, hpow6, hexp6]
    exact ht_u.eventually (p := fun u : ℝ => 2 * (u ^ 10) ^ 6 < Real.exp u) h60
  have hev5 : ∀ᶠ D : ℝ in Filter.atTop,
      4 * (Real.log D) ^ (1 / 10 : ℝ) < Real.exp (Real.log D / 2) ∧
      (Real.log D) ^ (1 / 10 : ℝ) ≤ Real.log D / 2 := by
    have ha : ∀ᶠ x : ℝ in Filter.atTop, 4 * (2 * x) < Real.exp x := by
      have h := eventually_mul_pow_lt_exp 8 1
      filter_upwards [h] with x hx
      linarith [pow_one x]
    have ha' : ∀ᶠ D : ℝ in Filter.atTop, 4 * Real.log D < Real.exp (Real.log D / 2) := by
      have ht_half : Filter.Tendsto (fun D : ℝ => Real.log D / 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) ht_log
      filter_upwards [ht_half.eventually ha] with D hD
      linarith
    have hb : ∀ᶠ D : ℝ in Filter.atTop, 4 ≤ Real.log D :=
      ht_log.eventually (Filter.eventually_ge_atTop (4 : ℝ))
    filter_upwards [ha', hb] with D hD1 hD2
    have hΛ1 : 1 ≤ Real.log D := by linarith
    have hu_le : (Real.log D) ^ (1 / 10 : ℝ) ≤ Real.log D / 2 := by
      have hsq : (Real.log D) ^ (1 / 10 : ℝ) ≤ (Real.log D) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hΛ1 (by norm_num)
      have hsqrt_le : Real.sqrt (Real.log D) ≤ Real.log D / 2 := by
        rw [Real.sqrt_le_iff]
        constructor
        · linarith
        · nlinarith
      rw [← Real.sqrt_eq_rpow] at hsq
      exact le_trans hsq hsqrt_le
    refine ⟨?_, hu_le⟩
    have hΛ_ge_u : (Real.log D) ^ (1 / 10 : ℝ) ≤ Real.log D := by linarith
    linarith
  filter_upwards [hev1, hev2, hev3, hev4, hev5] with D ⟨hD10, hDee⟩ hH10_log hD_dom hH_dom ⟨hRem1, hRem2⟩
  intro X hDX f hf1 hf_bdd hf_mult α hα
  dsimp only
  let Λ : ℝ := Real.log D
  have hDpos : 0 < D := by linarith
  have hXpos : 0 < X := by linarith
  have hΛ_ge_e : Real.exp 1 ≤ Λ := by
    have := Real.log_le_log (Real.exp_pos _) hDee
    rwa [Real.log_exp] at this
  have hΛ_ge1 : 1 ≤ Λ := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hΛ_ge_e
  have hΛ_pos : 0 < Λ := by linarith
  have hlogΛ_ge1 : 1 ≤ Real.log Λ := by
    have := Real.log_le_log (Real.exp_pos _) hΛ_ge_e
    rwa [Real.log_exp] at this
  have hlogΛ_pos : 0 < Real.log Λ := by linarith
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hΛ_pos (Real.log_le_log hDpos hDX)
  have hΛ10_pos : 0 < Λ ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hΛ_pos _
  have hΛ10_le : Λ ^ (1 / 10 : ℝ) ≤ Λ :=
    by simpa using Real.rpow_le_rpow_of_exponent_le hΛ_ge1 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hterm_nonneg : 0 ≤ Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ) := by
    positivity
  let Q_D : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) (Λ ^ 5)
  by_cases hcase1 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q_D → ∀ a : ℤ, Q_D / D < |α - (a : ℝ) / (q : ℝ)|
  · -- Case 1: apply EpsMrtMinorArc directly at length D
    have h1 := hMRT X D hD10 hDX f hf1 hf_bdd hf_mult α hcase1
    have heq := intervalIntegral_Ioc_eq_Icc f hf_bdd α X D hXpos.le hDpos.le
    change (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + D⌋₊, f n * ePhase (α * (n : ℝ))‖) ≤ _
    rw [heq]
    have hlog_cmp : Real.log Λ / Λ ≤ Real.log Λ / Λ ^ (1 / 10 : ℝ) :=
      div_le_div_of_nonneg_left hlogΛ_pos.le hΛ10_pos hΛ10_le
    have hB_le : B * X * D ≤ (2 * B + 1) * X * D := by
      have h1 : B ≤ 2 * B + 1 := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hXpos.le) hDpos.le
    calc (∫ x in (0 : ℝ)..X, ‖∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + D⌋₊,
            f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖)
        ≤ B * D * X * (Real.log Λ / Λ + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := h1
      _ ≤ B * X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
          have hmul : B * D * X = B * X * D := by ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * B + 1) * X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hB_le hterm_nonneg
  · -- Case 2: short-length splitting at H = exp(Λ ^ (1/10))
    push Not at hcase1
    obtain ⟨q₀, hq₀1, hq₀Q, a₀, ha₀_close⟩ := hcase1
    have hQD_le : Q_D ≤ Λ ^ 5 := min_le_right _ _
    have hq₀_le : (q₀ : ℝ) ≤ Λ ^ 5 := le_trans hq₀Q hQD_le
    have ha₀_le : |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ Λ ^ 5 / D :=
      le_trans ha₀_close (div_le_div_of_nonneg_right hQD_le hDpos.le)
    let g := Nat.gcd a₀.natAbs q₀
    let q := q₀ / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a₀.natAbs (by omega)
    have hgdvd_q : g ∣ q₀ := Nat.gcd_dvd_right a₀.natAbs q₀
    have hgdvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₀.natAbs q₀)
    let a : ℤ := a₀ / (g : ℤ)
    have hq_mul : q * g = q₀ := Nat.div_mul_cancel hgdvd_q
    have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hgdvd_a
    have hq_pos : 1 ≤ q := by
      have : 0 < q * g := by omega
      exact Nat.pos_of_mul_pos_right this
    have hq_le : (q : ℝ) ≤ Λ ^ 5 := by
      have : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ g
      linarith
    have hrat_eq : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
      have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
      have haR : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast ha_mul.symm
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      rw [haR, hqR, mul_div_mul_right _ _ hgR]
    have hq_gt_sqrt : Real.sqrt Λ < (q : ℝ) := by
      by_contra hle
      push Not at hle
      have hstrict := hα q hq_pos hle a
      rw [hrat_eq] at hstrict
      linarith
    let H : ℝ := Real.exp (Λ ^ (1 / 10 : ℝ))
    have hH_pos : 0 < H := Real.exp_pos _
    have hH_ge10 : 10 ≤ H := by
      have := Real.exp_le_exp.mpr hH10_log
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 10)] at this
    have hH_le_D : H ≤ D := by
      have := Real.exp_le_exp.mpr hΛ10_le
      rwa [Real.exp_log hDpos] at this
    have hH_le_2X : H ≤ 2 * X := by linarith
    have hlogH : Real.log H = Λ ^ (1 / 10 : ℝ) := Real.log_exp _
    have hlogH_pow5 : (Real.log H) ^ 5 = Real.sqrt Λ := by
      rw [hlogH, ← Real.rpow_natCast, ← Real.rpow_mul hΛ_pos.le, Real.sqrt_eq_rpow]
      norm_num
    have hQH_cond : ∀ q' : ℕ, 1 ≤ q' →
        (q' : ℝ) ≤ min ((Real.log (2 * X)) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5) →
        ∀ a' : ℤ, min ((Real.log (2 * X)) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5) / H <
          |α - (a' : ℝ) / (q' : ℝ)| := by
      intro q' hq'1 hq'Q a'
      have hq'_sqrt : (q' : ℝ) ≤ Real.sqrt Λ := by
        rw [← hlogH_pow5]; exact le_trans hq'Q (min_le_right _ _)
      have hq'_lt_q : q' < q := by
        have : (q' : ℝ) < (q : ℝ) := lt_of_le_of_lt hq'_sqrt hq_gt_sqrt
        exact_mod_cast this
      have hsep := reduced_rational_sep q₀ a₀ hq₀1 q' a' hq'1 hq'_lt_q
      have hsqrt_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ_pos
      have hqq'_le : (q : ℝ) * (q' : ℝ) ≤ Λ ^ 5 * Real.sqrt Λ :=
        mul_le_mul hq_le hq'_sqrt (by positivity) (by positivity)
      have hsep_lb : 1 / (Λ ^ 5 * Real.sqrt Λ) ≤ |(a₀ : ℝ) / (q₀ : ℝ) - (a' : ℝ) / (q' : ℝ)| :=
        le_trans (one_div_le_one_div_of_le (by positivity) hqq'_le) hsep
      have htri : |(a₀ : ℝ) / (q₀ : ℝ) - (a' : ℝ) / (q' : ℝ)| - |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤
          |α - (a' : ℝ) / (q' : ℝ)| := by
        have := abs_sub_abs_le_abs_sub ((a₀ : ℝ) / (q₀ : ℝ) - (a' : ℝ) / (q' : ℝ))
          ((a₀ : ℝ) / (q₀ : ℝ) - α)
        have hsub : (a₀ : ℝ) / (q₀ : ℝ) - (a' : ℝ) / (q' : ℝ) - ((a₀ : ℝ) / (q₀ : ℝ) - α) =
            α - (a' : ℝ) / (q' : ℝ) := by ring
        rw [hsub, abs_sub_comm ((a₀ : ℝ) / (q₀ : ℝ)) α] at this
        linarith
      have hD_eq : Real.exp Λ = D := Real.exp_log hDpos
      have hD_big : 2 * Λ ^ 11 < D := by rwa [hD_eq] at hD_dom
      have hsqrt_le_Λ : Real.sqrt Λ ≤ Λ := by
        rw [Real.sqrt_le_iff]
        have hsq : Λ ≤ Λ * Λ := le_mul_of_one_le_right hΛ_pos.le hΛ_ge1
        exact ⟨hΛ_pos.le, by simpa [sq] using hsq⟩
      have hclose_small : Λ ^ 5 / D ≤ 1 / (2 * (Λ ^ 5 * Real.sqrt Λ)) := by
        rw [div_le_div_iff₀ hDpos (by positivity)]
        have hpow : Λ ^ 5 * (2 * (Λ ^ 5 * Real.sqrt Λ)) ≤ 2 * Λ ^ 11 := by
          have : Λ ^ 5 * (2 * (Λ ^ 5 * Real.sqrt Λ)) = 2 * Λ ^ 10 * Real.sqrt Λ := by ring
          rw [this]
          have : 2 * Λ ^ 11 = 2 * Λ ^ 10 * Λ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hsqrt_le_Λ (by positivity)
        linarith
      have hH_big : 2 * Λ ^ 6 < H := by
        have hpow10 : (Λ ^ (1 / 10 : ℝ)) ^ 10 = Λ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ_pos.le]
          norm_num
        rw [← hpow10]
        exact hH_dom
      have hQH_small : Real.sqrt Λ / H < 1 / (2 * (Λ ^ 5 * Real.sqrt Λ)) := by
        rw [div_lt_div_iff₀ hH_pos (by positivity)]
        have hsq : Real.sqrt Λ * (2 * (Λ ^ 5 * Real.sqrt Λ)) = 2 * Λ ^ 6 := by
          have : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ_pos.le
          calc Real.sqrt Λ * (2 * (Λ ^ 5 * Real.sqrt Λ))
              = 2 * Λ ^ 5 * (Real.sqrt Λ * Real.sqrt Λ) := by ring
            _ = 2 * Λ ^ 5 * Λ := by rw [this]
            _ = 2 * Λ ^ 6 := by ring
        linarith
      have hmin_le : min ((Real.log (2 * X)) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5) / H ≤
          Real.sqrt Λ / H := by
        rw [← hlogH_pow5]
        exact div_le_div_of_nonneg_right (min_le_right _ _) hH_pos.le
      have hhalf : 1 / (Λ ^ 5 * Real.sqrt Λ) - 1 / (2 * (Λ ^ 5 * Real.sqrt Λ)) =
          1 / (2 * (Λ ^ 5 * Real.sqrt Λ)) := by ring
      linarith
    -- Apply EpsMrtMinorArc at (2 * X, H)
    have hMRT_H := hMRT (2 * X) H hH_ge10 hH_le_2X f hf1 hf_bdd hf_mult α hQH_cond
    have hIH_eq := intervalIntegral_Ioc_eq_Icc f hf_bdd α (2 * X) H (by linarith) hH_pos.le
    let gF : ℕ → ℂ := fun n => f n * ePhase (α * (n : ℝ))
    have hgF_bdd : ∀ n : ℕ, 0 < n → ‖gF n‖ ≤ 1 := by
      intro n hn
      dsimp only [gF]
      rw [norm_mul, ePhase_norm, mul_one]
      exact hf_bdd n hn
    have hIH_bound :
        (∫ u in (0 : ℝ)..(2 * X), ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖) ≤
        2 * B * X * H * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
      change (∫ u in (0 : ℝ)..(2 * X), ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, f n * ePhase (α * (n : ℝ))‖) ≤ _
      rw [hIH_eq]
      have hloglogH : Real.log (Real.log H) ≤ Real.log Λ := by
        rw [hlogH, Real.log_rpow hΛ_pos]
        linarith
      have hterm1 : Real.log (Real.log H) / Real.log H ≤ Real.log Λ / Λ ^ (1 / 10 : ℝ) := by
        calc Real.log (Real.log H) / Real.log H
            ≤ Real.log Λ / Real.log H :=
              div_le_div_of_nonneg_right hloglogH (by rw [hlogH]; exact hΛ10_pos.le)
          _ = Real.log Λ / Λ ^ (1 / 10 : ℝ) := by rw [hlogH]
      have hterm2 : 1 / (Real.log (2 * X)) ^ (1 / 700 : ℝ) ≤ 1 / (Real.log X) ^ (1 / 700 : ℝ) := by
        refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) ?_
        exact Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by linarith)) (by norm_num)
      calc (∫ x in (0 : ℝ)..(2 * X), ‖∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊,
              f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖)
          ≤ B * H * (2 * X) * (Real.log (Real.log H) / Real.log H +
              1 / (Real.log (2 * X)) ^ (1 / 700 : ℝ)) := hMRT_H
        _ = 2 * B * X * H * (Real.log (Real.log H) / Real.log H +
              1 / (Real.log (2 * X)) ^ (1 / 700 : ℝ)) := by ring
        _ ≤ 2 * B * X * H * (Real.log Λ / Λ ^ (1 / 10 : ℝ) +
              1 / (Real.log X) ^ (1 / 700 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    -- Split D into K = ⌊D / H⌋₊ blocks of length H plus remainder R = D - K * H < H
    let K : ℕ := ⌊D / H⌋₊
    have hKH_le_D : (K : ℝ) * H ≤ D := by
      have h1 : (K : ℝ) ≤ D / H := Nat.floor_le (by positivity)
      exact (le_div_iff₀ hH_pos).mp h1
    have hD_lt_K1H : D < ((K : ℝ) + 1) * H := by
      have h1 : D / H < (K : ℝ) + 1 := Nat.lt_floor_add_one (D / H)
      exact (div_lt_iff₀ hH_pos).mp h1
    let rem : ℝ := D - (K : ℝ) * H
    have hrem_nonneg : 0 ≤ rem := by linarith
    have hrem_lt_H : rem < H := by linarith
    -- Pointwise triangle inequality on [0, X]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) X,
        ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + D⌋₊, gF n‖ ≤
          (∑ j ∈ Finset.range K, ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖) +
          (H + 1) := by
      intro t ht
      have h1 : ⌊t⌋₊ ≤ ⌊t + (K : ℝ) * H⌋₊ :=
        Nat.floor_mono (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hH_pos.le])
      have h2 : ⌊t + (K : ℝ) * H⌋₊ ≤ ⌊t + D⌋₊ := Nat.floor_mono (by linarith)
      rw [sum_Ioc_split gF h1 h2, sum_Ioc_blocks gF t H hH_pos.le K]
      have htri := norm_add_le
        (∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n)
        (∑ n ∈ Finset.Ioc ⌊t + (K : ℝ) * H⌋₊ ⌊t + D⌋₊, gF n)
      have hblk := norm_sum_le (Finset.range K)
        (fun j => ∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n)
      have hrem_b : ‖∑ n ∈ Finset.Ioc ⌊t + (K : ℝ) * H⌋₊ ⌊t + D⌋₊, gF n‖ ≤ H + 1 := by
        have htd : t + D = (t + (K : ℝ) * H) + rem := by dsimp only [rem]; ring
        rw [htd]
        have htc : 0 ≤ t + (K : ℝ) * H := add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hH_pos.le)
        linarith [norm_sum_Ioc_le gF hgF_bdd (t + (K : ℝ) * H) rem htc hrem_nonneg]
      linarith
    have hint_lhs : IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + D⌋₊, gF n‖)
        MeasureTheory.volume 0 X := by
      simpa using intervalIntegrable_window gF hgF_bdd 0 X 0 D le_rfl hXpos.le le_rfl hDpos.le
    have hint_j : ∀ j ∈ Finset.range K,
        IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖)
          MeasureTheory.volume 0 X := fun j _ =>
      intervalIntegrable_window gF hgF_bdd 0 X ((j : ℝ) * H) H le_rfl hXpos.le (by positivity) hH_pos.le
    have hsum_int_eq := intervalIntegral_sum_range
      (fun j t => ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖) 0 X K
      (fun j hj => hint_j j (Finset.mem_range.mpr hj))
    have hint_sum := hsum_int_eq.1
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ => (∑ j ∈ Finset.range K,
          ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖) + (H + 1))
        MeasureTheory.volume 0 X :=
      hint_sum.add intervalIntegrable_const
    have hint_mono := intervalIntegral.integral_mono_on hXpos.le hint_lhs hint_rhs hpt
    rw [intervalIntegral.integral_add hint_sum intervalIntegrable_const,
        hsum_int_eq.2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
    have hint_2X : IntervalIntegrable (fun u : ℝ => ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖)
        MeasureTheory.volume 0 (2 * X) := by
      simpa using intervalIntegrable_window gF hgF_bdd 0 (2 * X) 0 H le_rfl (by linarith) le_rfl hH_pos.le
    have hj_bound : ∀ j ∈ Finset.range K,
        (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖) ≤
        (∫ u in (0 : ℝ)..(2 * X), ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖) := by
      intro j hj
      have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hc_nonneg : 0 ≤ (j : ℝ) * H := by positivity
      have htop_le : X + (j : ℝ) * H ≤ 2 * X := by
        have hjH_le : (j : ℝ) * H ≤ D := le_trans (mul_le_mul_of_nonneg_right hjK hH_pos.le) hKH_le_D
        linarith only [hDX, hjH_le]
      have hshift :
          (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖) =
          ∫ u in ((j : ℝ) * H)..(X + (j : ℝ) * H), ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖ := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (f := fun u : ℝ => ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖) ((j : ℝ) * H) (a := (0 : ℝ)) (b := X)
        simpa [zero_add] using hcomp
      rw [hshift]
      exact intervalIntegral.integral_mono_interval hc_nonneg (by linarith only [hXpos]) htop_le
        (MeasureTheory.ae_of_all _ fun _ => norm_nonneg _) hint_2X
    have hsum_K :
        (∑ j ∈ Finset.range K,
          ∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖) ≤
        2 * B * X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
      calc (∑ j ∈ Finset.range K,
              ∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t + (j : ℝ) * H⌋₊ ⌊t + (j : ℝ) * H + H⌋₊, gF n‖)
          ≤ ∑ _j ∈ Finset.range K,
              ∫ u in (0 : ℝ)..(2 * X), ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖ :=
            Finset.sum_le_sum hj_bound
        _ = (K : ℝ) * ∫ u in (0 : ℝ)..(2 * X), ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + H⌋₊, gF n‖ := by
            simp
        _ ≤ (K : ℝ) * (2 * B * X * H * (Real.log Λ / Λ ^ (1 / 10 : ℝ) +
              1 / (Real.log X) ^ (1 / 700 : ℝ))) :=
            mul_le_mul_of_nonneg_left hIH_bound (Nat.cast_nonneg K)
        _ = 2 * B * X * ((K : ℝ) * H) * (Real.log Λ / Λ ^ (1 / 10 : ℝ) +
              1 / (Real.log X) ^ (1 / 700 : ℝ)) := by ring
        _ ≤ 2 * B * X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) +
              1 / (Real.log X) ^ (1 / 700 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hKH_le_D (by positivity)) hterm_nonneg
    have hrem_term : X * (H + 1) ≤ X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) +
        1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
      have hH_add1 : H + 1 ≤ 2 * H := by linarith only [hH_ge10]
      have hHD : 2 * H ≤ D / Λ ^ (1 / 10 : ℝ) := by
        rw [le_div_iff₀ hΛ10_pos]
        have h1 : 2 * H * Λ ^ (1 / 10 : ℝ) ≤ 4 * Λ ^ (1 / 10 : ℝ) * Real.exp (Λ / 2) := by
          have hexp_le : H ≤ Real.exp (Λ / 2) := Real.exp_le_exp.mpr hRem2
          have hpos_p : 0 ≤ Λ ^ (1 / 10 : ℝ) * Real.exp (Λ / 2) :=
            mul_nonneg hΛ10_pos.le (Real.exp_pos (Λ / 2)).le
          calc 2 * H * Λ ^ (1 / 10 : ℝ)
              ≤ 2 * Real.exp (Λ / 2) * Λ ^ (1 / 10 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hΛ10_pos.le
            _ = 2 * (Λ ^ (1 / 10 : ℝ) * Real.exp (Λ / 2)) := by ring
            _ ≤ 4 * (Λ ^ (1 / 10 : ℝ) * Real.exp (Λ / 2)) := by linarith only [hpos_p]
            _ = 4 * Λ ^ (1 / 10 : ℝ) * Real.exp (Λ / 2) := by ring
        have h2 : 4 * Λ ^ (1 / 10 : ℝ) * Real.exp (Λ / 2) ≤ Real.exp (Λ / 2) * Real.exp (Λ / 2) :=
          mul_le_mul_of_nonneg_right hRem1.le (Real.exp_pos _).le
        have h3 : Real.exp (Λ / 2) * Real.exp (Λ / 2) = D := by
          rw [← Real.exp_add]
          have : Λ / 2 + Λ / 2 = Λ := by ring
          rw [this, Real.exp_log hDpos]
        linarith only [h1, h2, h3]
      have hdiv_le : D / Λ ^ (1 / 10 : ℝ) ≤ D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) +
          1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
        have h1 : D / Λ ^ (1 / 10 : ℝ) = D * (1 / Λ ^ (1 / 10 : ℝ)) := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ hDpos.le
        have h2 : 1 / Λ ^ (1 / 10 : ℝ) ≤ Real.log Λ / Λ ^ (1 / 10 : ℝ) :=
          div_le_div_of_nonneg_right hlogΛ_ge1 hΛ10_pos.le
        have h3 : 0 ≤ 1 / (Real.log X) ^ (1 / 700 : ℝ) := by positivity
        linarith only [h2, h3]
      calc X * (H + 1) ≤ X * (2 * H) := mul_le_mul_of_nonneg_left hH_add1 hXpos.le
        _ ≤ X * (D / Λ ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hHD hXpos.le
        _ ≤ X * (D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le hXpos.le
        _ = X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by ring
    change (∫ t in (0 : ℝ)..X, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + D⌋₊, gF n‖) ≤ _
    have hcomb :
        2 * B * X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) +
        X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) =
        (2 * B + 1) * X * D * (Real.log Λ / Λ ^ (1 / 10 : ℝ) + 1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
      ring
    linarith only [hint_mono, hsum_K, hrem_term, hcomb]
