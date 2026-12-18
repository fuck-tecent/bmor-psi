import Mathlib

open Finset Real MeasureTheory

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Cube definitions -/

def cubePt {V : Type*} [AddCommMonoid V] {d : ℕ} (x : V) (h : Fin d → V) (ω : Fin d → Bool) : V :=
  x + ∑ j : Fin d, if ω j then h j else 0

def isCubeIn {V : Type*} [AddCommMonoid V] (d : ℕ) (S : Finset V) (x : V) (h : Fin d → V) : Prop :=
  ∀ ω : Fin d → Bool, cubePt x h ω ∈ S

def isAffineCubeOn {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    (d : ℕ) (A : Finset X) (g : X → Y) (x : X) (h : Fin d → X) : Prop :=
  isCubeIn d A x h ∧
    ∃ (y0 : Y) (k : Fin d → Y),
      ∀ ω : Fin d → Bool, g (cubePt x h ω) = cubePt y0 k ω

/-! ### Part 1: Elementary 1D discrete Gaussian bounds -/

/-- Even-function splitting on `Ioo (-(T' + 1)) (T' + 1)`. -/
private lemma sum_Ioo_even (f : ℤ → ℝ) (heven : ∀ a : ℤ, f (-a) = f a) (T' : ℕ) :
    ∑ a ∈ Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ), f a =
      f 0 + 2 * ∑ a ∈ Finset.range T', f ((a + 1 : ℕ) : ℤ) := by
  let Spos := (Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ)).filter (fun z => 0 < z)
  let Sneg := (Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ)).filter (fun z => z < 0)
  have hpart : Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ) =
      insert 0 (Spos ∪ Sneg) := by
    ext z
    simp only [Spos, Sneg, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    omega
  have h0not : (0 : ℤ) ∉ Spos ∪ Sneg := by
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]; omega
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
  have hpos_eq : ∑ z ∈ Spos, f z = ∑ a ∈ Finset.range T', f ((a + 1 : ℕ) : ℤ) := by
    symm
    refine Finset.sum_nbij (fun a : ℕ => ((a + 1 : ℕ) : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      rw [Finset.mem_range] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega), by omega⟩
    · intro a1 _ a2 _ h
      dsimp only at h
      exact Nat.succ.inj (Int.ofNat.inj h)
    · intro z hz
      have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      have hio := Finset.mem_Ioo.mp hz'.1
      have hz0 := hz'.2
      refine ⟨(z - 1).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
  have hneg_eq : ∑ z ∈ Sneg, f z = ∑ a ∈ Finset.range T', f ((a + 1 : ℕ) : ℤ) := by
    symm
    refine Finset.sum_nbij (fun a : ℕ => -((a + 1 : ℕ) : ℤ)) ?_ ?_ ?_ (fun a _ => (heven _).symm)
    · intro a ha
      rw [Finset.mem_range] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega), by omega⟩
    · intro a1 _ a2 _ h
      dsimp only at h
      exact Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))
    · intro z hz
      have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      have hio := Finset.mem_Ioo.mp hz'.1
      have hz0 := hz'.2
      refine ⟨(-z - 1).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
  rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisj, hpos_eq, hneg_eq]
  ring

/-- Upper bound for the integer Gaussian sum via monotonicity comparison with `∫_0^∞`. -/
lemma sum_Ioo_exp_neg_mul_sq_le (t : ℝ) (ht : 0 < t) (T : ℕ) :
    ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2) ≤
      1 + Real.sqrt (Real.pi / t) := by
  have hdec : ∀ a : ℕ, Real.exp (-t * ((a + 1 : ℕ) : ℝ) ^ 2) ≤
      ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), Real.exp (-t * x ^ 2) := by
    intro a
    have hle : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ a
    have hcont : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2)) := by fun_prop
    calc Real.exp (-t * ((a + 1 : ℕ) : ℝ) ^ 2)
        = ∫ _ in (a : ℝ)..((a + 1 : ℕ) : ℝ), Real.exp (-t * ((a + 1 : ℕ) : ℝ) ^ 2) := by
            simp [intervalIntegral.integral_const]
      _ ≤ ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), Real.exp (-t * x ^ 2) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hcont.intervalIntegrable _ _) ?_
            intro x hx
            apply Real.exp_le_exp.mpr
            have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hx.1
            have hsq : x ^ 2 ≤ ((a + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hx.2]
            nlinarith
  have hpos_sum : ∀ N : ℕ,
      ∑ a ∈ Finset.range N, Real.exp (-t * ((a + 1 : ℕ) : ℝ) ^ 2) ≤
        ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-t * x ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hcont : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (0 : ℝ) (N : ℝ))
        (hcont.intervalIntegrable (N : ℝ) ((N + 1 : ℕ) : ℝ))]
      exact add_le_add ih (hdec N)
  have hint_le : ∀ N : ℕ,
      ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-t * x ^ 2) ≤ Real.sqrt (Real.pi / t) / 2 := by
    intro N
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N), ← integral_gaussian_Ioi t]
    refine setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr ht)
      (ae_of_all _ fun x => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun x hx => hx.1)
  cases T with
  | zero =>
    have h0 : Finset.Ioo (-(0 : ℕ) : ℤ) (0 : ℕ) = ∅ := by decide
    rw [h0, Finset.sum_empty]
    positivity
  | succ T' =>
    have hsplit : ∑ a ∈ Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ),
        Real.exp (-t * (a : ℝ) ^ 2) =
        1 + 2 * ∑ a ∈ Finset.range T', Real.exp (-t * ((a + 1 : ℕ) : ℝ) ^ 2) := by
      have h := sum_Ioo_even (fun a : ℤ => Real.exp (-t * (a : ℝ) ^ 2))
        (fun a => by simp) T'
      simpa using h
    rw [hsplit]
    have h1 := le_trans (hpos_sum T') (hint_le T')
    linarith

/-- Lower bound for `∫_0^T exp(-t x^2) dx`. -/
lemma integral_exp_neg_mul_sq_ge (t : ℝ) (ht : 0 < t) (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (Real.pi / t) / 2 - Real.exp (-t * (T : ℝ) ^ 2) / (2 * t * (T : ℝ)) ≤
      ∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hcont : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2)) := by fun_prop
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-t * x ^ 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.mpr ht
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-t * x ^ 2)) (Set.Ioc 0 (T : ℝ)) :=
    hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hint_tail : IntegrableOn (fun x : ℝ => Real.exp (-t * x ^ 2)) (Set.Ioi (T : ℝ)) :=
    hint_Ioi.mono_set (Set.Ioi_subset_Ioi hTpos.le)
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x ^ 2) =
      (∫ x in Set.Ioc (0 : ℝ) (T : ℝ), Real.exp (-t * x ^ 2)) +
      (∫ x in Set.Ioi (T : ℝ), Real.exp (-t * x ^ 2)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (T : ℝ) ∪ Set.Ioi (T : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi hTpos.le).symm
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_tail]
  have htail_le : ∫ x in Set.Ioi (T : ℝ), Real.exp (-t * x ^ 2) ≤
      Real.exp (-t * (T : ℝ) ^ 2) / (2 * t * (T : ℝ)) := by
    have hdom_int : IntegrableOn (fun x : ℝ => (x / (T : ℝ)) * Real.exp (-t * x ^ 2))
        (Set.Ioi (T : ℝ)) := by
      have h1 : IntegrableOn (fun x : ℝ => x * Real.exp (-t * x ^ 2)) (Set.Ioi 0) := by
        simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_sq ht (by norm_num : (-1 : ℝ) < 1)
      have h2 := h1.mono_set (Set.Ioi_subset_Ioi hTpos.le)
      have h3 : IntegrableOn (fun x : ℝ => (T : ℝ)⁻¹ * (x * Real.exp (-t * x ^ 2))) (Set.Ioi (T : ℝ)) :=
        h2.const_mul ((T : ℝ)⁻¹)
      exact h3.congr_fun (fun x _ => by ring) measurableSet_Ioi
    have hmono : ∫ x in Set.Ioi (T : ℝ), Real.exp (-t * x ^ 2) ≤
        ∫ x in Set.Ioi (T : ℝ), (x / (T : ℝ)) * Real.exp (-t * x ^ 2) := by
      refine setIntegral_mono_on hint_tail hdom_int measurableSet_Ioi ?_
      intro x hx
      have hxT : (T : ℝ) ≤ x := le_of_lt hx
      have h1 : (1 : ℝ) ≤ x / (T : ℝ) := (one_le_div hTpos).mpr hxT
      nlinarith [Real.exp_pos (-t * x ^ 2)]
    have hderiv : ∀ x ∈ Set.Ici (T : ℝ),
        HasDerivAt (fun y : ℝ => -Real.exp (-t * y ^ 2) / (2 * t * (T : ℝ)))
          ((x / (T : ℝ)) * Real.exp (-t * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => -t * y ^ 2) (-t * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (-t))
      have h2 := h1.exp
      have h3 := (h2.neg).div_const (2 * t * (T : ℝ))
      convert h3 using 1
      field_simp [ht.ne', hTpos.ne']
    have htend : Filter.Tendsto (fun y : ℝ => -Real.exp (-t * y ^ 2) / (2 * t * (T : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun y : ℝ => Real.exp (-t * y ^ 2)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun y : ℝ => -t * y ^ 2) Filter.atTop Filter.atBot := by
          have hsq : Filter.Tendsto (fun y : ℝ => y ^ 2) Filter.atTop Filter.atTop :=
            Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) hsq
        exact Real.tendsto_exp_atBot.comp h1
      simpa using (h0.neg).div_const (2 * t * (T : ℝ))
    have heval : ∫ x in Set.Ioi (T : ℝ), (x / (T : ℝ)) * Real.exp (-t * x ^ 2) =
        0 - (-Real.exp (-t * (T : ℝ) ^ 2) / (2 * t * (T : ℝ))) :=
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom_int htend
    have hneg_sub : 0 - -Real.exp (-t * (T : ℝ) ^ 2) / (2 * t * (T : ℝ)) =
        Real.exp (-t * (T : ℝ) ^ 2) / (2 * t * (T : ℝ)) := by ring
    linarith
  rw [intervalIntegral.integral_of_le hTpos.le]
  rw [integral_gaussian_Ioi t] at hsplit
  linarith

/-- Lower bound for `∑_{a ∈ (-T, T)} exp(-t a^2)`. -/
lemma sum_Ioo_exp_neg_mul_sq_ge (t : ℝ) (ht : 0 < t) (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (Real.pi / t) - Real.exp (-t * (T : ℝ) ^ 2) / (t * (T : ℝ)) - 1 ≤
      ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2) := by
  have hinc : ∀ a : ℕ, ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), Real.exp (-t * x ^ 2) ≤
      Real.exp (-t * (a : ℝ) ^ 2) := by
    intro a
    have hle : (a : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ a
    have hcont : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2)) := by fun_prop
    calc ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), Real.exp (-t * x ^ 2)
        ≤ ∫ _ in (a : ℝ)..((a + 1 : ℕ) : ℝ), Real.exp (-t * (a : ℝ) ^ 2) := by
            refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _) intervalIntegrable_const ?_
            intro x hx
            apply Real.exp_le_exp.mpr
            have hsq : (a : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) a]
            nlinarith
      _ = Real.exp (-t * (a : ℝ) ^ 2) := by simp [intervalIntegral.integral_const]
  have hsum_ge : ∀ N : ℕ,
      ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-t * x ^ 2) ≤
        ∑ a ∈ Finset.range N, Real.exp (-t * (a : ℝ) ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hcont : Continuous (fun x : ℝ => Real.exp (-t * x ^ 2)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (0 : ℝ) (N : ℝ))
        (hcont.intervalIntegrable (N : ℝ) ((N + 1 : ℕ) : ℝ))]
      exact add_le_add ih (hinc N)
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  have hsplit : ∑ a ∈ Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ),
      Real.exp (-t * (a : ℝ) ^ 2) =
      2 * (∑ a ∈ Finset.range (T' + 1), Real.exp (-t * (a : ℝ) ^ 2)) - 1 := by
    rw [Finset.sum_range_succ']
    have h0 : ∑ a ∈ Finset.Ioo (-((T' + 1 : ℕ) : ℤ)) ((T' + 1 : ℕ) : ℤ),
        Real.exp (-t * (a : ℝ) ^ 2) =
        1 + 2 * ∑ a ∈ Finset.range T', Real.exp (-t * ((a + 1 : ℕ) : ℝ) ^ 2) := by
      have h := sum_Ioo_even (fun a : ℤ => Real.exp (-t * (a : ℝ) ^ 2))
        (fun a => by simp) T'
      simpa using h
    rw [h0]
    simp only [Nat.cast_zero, sq, mul_zero, Real.exp_zero]
    ring
  rw [hsplit]
  have h1 := le_trans (integral_exp_neg_mul_sq_ge t ht (T' + 1) (Nat.succ_pos T')) (hsum_ge (T' + 1))
  have h2 : 2 * (Real.exp (-t * ((T' + 1 : ℕ) : ℝ) ^ 2) / (2 * t * ((T' + 1 : ℕ) : ℝ))) =
      Real.exp (-t * ((T' + 1 : ℕ) : ℝ) ^ 2) / (t * ((T' + 1 : ℕ) : ℝ)) := by
    ring
  linarith

/-- Integration by parts for `∫_0^T x^2 exp(-t x^2) dx`. -/
lemma integral_sq_exp_neg_mul_sq (t : ℝ) (ht : 0 < t) (T : ℕ) :
    ∫ x in (0 : ℝ)..(T : ℝ), x ^ 2 * Real.exp (-t * x ^ 2) =
      (1 / (2 * t)) * (∫ x in (0 : ℝ)..(T : ℝ), Real.exp (-t * x ^ 2)) -
        ((T : ℝ) / (2 * t)) * Real.exp (-t * (T : ℝ) ^ 2) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (T : ℝ),
      HasDerivAt (fun y : ℝ => -(y / (2 * t)) * Real.exp (-t * y ^ 2))
        (x ^ 2 * Real.exp (-t * x ^ 2) - (1 / (2 * t)) * Real.exp (-t * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(y / (2 * t))) (-(1 / (2 * t))) x := by
      have ha : HasDerivAt (fun y : ℝ => y / (2 * t)) (1 / (2 * t)) x :=
        (hasDerivAt_id x).div_const (2 * t)
      exact ha.neg
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-t * y ^ 2))
        ((-t * (2 * x)) * Real.exp (-t * x ^ 2)) x := by
      have ha : HasDerivAt (fun y : ℝ => -t * y ^ 2) (-t * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (-t))
      simpa [mul_comm] using ha.exp
    convert h1.mul h2 using 1
    field_simp [ht.ne']
    ring
  have hcont1 : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-t * x ^ 2)) := by fun_prop
  have hcont2 : Continuous (fun x : ℝ => (1 / (2 * t)) * Real.exp (-t * x ^ 2)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.sub hcont2).intervalIntegrable 0 (T : ℝ))
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  simp only [zero_div, neg_zero, zero_mul, sub_zero] at hftc
  linarith

/-- Elementary bound `u * exp(-u) ≤ 1` for `u ≥ 0`. -/
lemma mul_exp_neg_le_one (u : ℝ) (_hu : 0 ≤ u) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u + 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [← div_eq_mul_inv, div_le_one hpos]
  linarith

/-- Elementary bound `u^2 * exp(-u) ≤ 4` for `u ≥ 0`. -/
lemma sq_mul_exp_neg_le_four (u : ℝ) (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 := by
  have h := mul_exp_neg_le_one (u / 2) (by linarith)
  have h0 : 0 ≤ u / 2 * Real.exp (-(u / 2)) := by positivity
  have hsq : (u / 2 * Real.exp (-(u / 2))) ^ 2 ≤ 1 ^ 2 := by nlinarith
  have heq : (u / 2 * Real.exp (-(u / 2))) ^ 2 = (u ^ 2 * Real.exp (-u)) / 4 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have : (2 : ℕ) * (-(u / 2)) = -u := by push_cast; ring
    rw [this]; ring
  linarith

/-- Comparison of `∑_{a ∈ (-T, T)} a^2 exp(-t a^2)` with `2 ∫_0^T x^2 exp(-t x^2) dx`. -/
lemma sum_Ioo_sq_exp_neg_mul_sq_approx (t : ℝ) (ht : 0 < t) (T : ℕ) (hT : 1 ≤ T) :
    |∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2) -
      2 * ∫ x in (0 : ℝ)..(T : ℝ), x ^ 2 * Real.exp (-t * x ^ 2)| ≤ 8 / t := by
  let g : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-t * x ^ 2)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by positivity
  have hg_le : ∀ x, g x ≤ 1 / t := by
    intro x
    have h1 := mul_exp_neg_le_one (t * x ^ 2) (by positivity)
    have : g x = (t * x ^ 2 * Real.exp (-(t * x ^ 2))) / t := by
      simp only [g, neg_mul]; field_simp [ht.ne']
    rw [this]; exact div_le_div_of_nonneg_right h1 ht.le
  have hg_cont : Continuous g := by unfold g; fun_prop
  -- `g` is monotone on `[0, 1/√t]` and antitone on `[1/√t, ∞)`.
  have hderiv_g : ∀ x : ℝ, HasDerivAt g (2 * x * (1 - t * x ^ 2) * Real.exp (-t * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-t * y ^ 2))
        ((-t * (2 * x)) * Real.exp (-t * x ^ 2)) x := by
      have ha : HasDerivAt (fun y : ℝ => -t * y ^ 2) (-t * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (-t))
      simpa [mul_comm] using ha.exp
    convert h1.mul h2 using 1
    ring
  have hmono_left : MonotoneOn g (Set.Icc 0 (1 / Real.sqrt t)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg_cont.continuousOn
      (fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hderiv_g x).deriv]
    rw [interior_Icc] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have htx : t * x ^ 2 ≤ 1 := by
      have hsq : x ^ 2 ≤ (1 / Real.sqrt t) ^ 2 := by nlinarith [hx.2]
      rw [div_pow, one_pow, Real.sq_sqrt ht.le] at hsq
      have := mul_le_mul_of_nonneg_left hsq ht.le
      rwa [mul_one_div_cancel ht.ne'] at this
    have : 0 ≤ 1 - t * x ^ 2 := by linarith
    positivity
  have hanti_right : AntitoneOn g (Set.Ici (1 / Real.sqrt t)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hg_cont.continuousOn
      (fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hderiv_g x).deriv]
    rw [interior_Ici] at hx
    have hx_gt : 1 / Real.sqrt t < x := hx
    have hpos : 0 ≤ 1 / Real.sqrt t := by positivity
    have hx0 : 0 ≤ x := le_trans hpos hx_gt.le
    have htx : 1 ≤ t * x ^ 2 := by
      have hsq : (1 / Real.sqrt t) ^ 2 ≤ x ^ 2 := by nlinarith [hx_gt.le]
      rw [div_pow, one_pow, Real.sq_sqrt ht.le] at hsq
      have := mul_le_mul_of_nonneg_left hsq ht.le
      rwa [mul_one_div_cancel ht.ne'] at this
    have hneg : 1 - t * x ^ 2 ≤ 0 := by linarith
    have hexp : 0 ≤ Real.exp (-t * x ^ 2) := (Real.exp_pos _).le
    have h1 : 2 * x * (1 - t * x ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    exact mul_nonpos_of_nonpos_of_nonneg h1 hexp
  -- Compare `∑_{a=0}^{T-1} g(a)` with `∫_0^T g(x) dx` using `k = min T ⌊1/√t⌋`.
  have h1D : |∑ a ∈ Finset.range T, g (a : ℝ) - ∫ x in (0 : ℝ)..(T : ℝ), g x| ≤ 4 / t := by
    let k := min T (Nat.floor (1 / Real.sqrt t))
    have hkT : k ≤ T := min_le_left _ _
    have hk_le : (k : ℝ) ≤ 1 / Real.sqrt t :=
      le_trans (by exact_mod_cast min_le_right T _) (Nat.floor_le (by positivity))
    -- On `[0, k]`, `g` is monotone: `∑_{a=0}^{k-1} g(a) ≤ ∫_0^k g ≤ ∑_{a=1}^k g(a)`.
    have hleft_lo : ∑ a ∈ Finset.range k, g (a : ℝ) ≤ ∫ x in (0 : ℝ)..(k : ℝ), g x := by
      have hstep : ∀ m : ℕ, m ≤ k →
          ∑ a ∈ Finset.range m, g (a : ℝ) ≤ ∫ x in (0 : ℝ)..(m : ℝ), g x := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (0 : ℝ) (m : ℝ))
            (hg_cont.intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ))]
          refine add_le_add (ih (by omega)) ?_
          calc g (m : ℝ) = ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), g (m : ℝ) := by
                  simp [intervalIntegral.integral_const]
            _ ≤ ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), g x := by
                  refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m)
                    intervalIntegrable_const (hg_cont.intervalIntegrable _ _) ?_
                  intro x hx
                  have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt t :=
                    le_trans (by exact_mod_cast hm) hk_le
                  exact hmono_left ⟨Nat.cast_nonneg m, le_trans (by exact_mod_cast Nat.le_succ m) hm1⟩
                    ⟨le_trans (Nat.cast_nonneg m) hx.1, le_trans hx.2 hm1⟩ hx.1
      exact hstep k le_rfl
    have hleft_hi : ∫ x in (0 : ℝ)..(k : ℝ), g x ≤
        ∑ a ∈ Finset.range k, g (a : ℝ) + g (k : ℝ) := by
      have hstep : ∀ m : ℕ, m ≤ k →
          ∫ x in (0 : ℝ)..(m : ℝ), g x ≤ ∑ a ∈ Finset.range m, g ((a + 1 : ℕ) : ℝ) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (0 : ℝ) (m : ℝ))
            (hg_cont.intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ))]
          refine add_le_add (ih (by omega)) ?_
          calc ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), g x
              ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), g ((m + 1 : ℕ) : ℝ) := by
                  refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m)
                    (hg_cont.intervalIntegrable _ _) intervalIntegrable_const ?_
                  intro x hx
                  have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt t :=
                    le_trans (by exact_mod_cast hm) hk_le
                  exact hmono_left ⟨le_trans (Nat.cast_nonneg m) hx.1, le_trans hx.2 hm1⟩
                    ⟨Nat.cast_nonneg _, hm1⟩ hx.2
            _ = g ((m + 1 : ℕ) : ℝ) := by simp [intervalIntegral.integral_const]
      have hshift : ∑ a ∈ Finset.range k, g ((a + 1 : ℕ) : ℝ) + g (0 : ℝ) =
          ∑ a ∈ Finset.range k, g (a : ℝ) + g (k : ℝ) := by
        have h1 := Finset.sum_range_succ' (fun a => g (a : ℝ)) k
        have h2 := Finset.sum_range_succ (fun a => g (a : ℝ)) k
        simp only [Nat.cast_zero] at h1
        linarith
      have h0 : g 0 = 0 := by simp [g]
      linarith [hstep k le_rfl]
    -- Split `T` at `k` and `k + 1` (if `k < T`).
    by_cases hkt : k = T
    · rw [hkt] at hleft_lo hleft_hi
      rw [abs_le]
      have hle_t := hg_le (T : ℝ)
      have hnn_t := hg_nonneg (T : ℝ)
      have hpos_t : 0 < 1 / t := div_pos one_pos ht
      have h4t : 4 / t = 4 * (1 / t) := by ring
      constructor <;> linarith
    · have hklt : k < T := lt_of_le_of_ne hkT hkt
      have hk1_le : k + 1 ≤ T := hklt
      have hk1_ge : 1 / Real.sqrt t ≤ ((k + 1 : ℕ) : ℝ) := by
        have hfloor_lt : 1 / Real.sqrt t < ((Nat.floor (1 / Real.sqrt t) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one (1 / Real.sqrt t)
        have hkeq : k = Nat.floor (1 / Real.sqrt t) := by
          dsimp [k]; omega
        rw [hkeq]; exact hfloor_lt.le
      -- On `[k+1, T]`, `g` is antitone.
      have hright_hi : ∫ x in ((k + 1 : ℕ) : ℝ)..(T : ℝ), g x ≤
          ∑ a ∈ Finset.Ico (k + 1) T, g (a : ℝ) := by
        have hstep : ∀ d : ℕ,
            ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 1 + d : ℕ) : ℝ), g x ≤
              ∑ a ∈ Finset.Ico (k + 1) (k + 1 + d), g (a : ℝ) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hIco : Finset.Ico (k + 1) (k + 1 + (d + 1)) =
                insert (k + 1 + d) (Finset.Ico (k + 1) (k + 1 + d)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            have heq : ((k + 1 + (d + 1) : ℕ) : ℝ) = ((k + 1 + d + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
            have h1 : ∫ x in ((k + 1 + d : ℕ) : ℝ)..((k + 1 + d + 1 : ℕ) : ℝ), g x ≤
                g ((k + 1 + d : ℕ) : ℝ) := by
              calc ∫ x in ((k + 1 + d : ℕ) : ℝ)..((k + 1 + d + 1 : ℕ) : ℝ), g x
                  ≤ ∫ _ in ((k + 1 + d : ℕ) : ℝ)..((k + 1 + d + 1 : ℕ) : ℝ), g ((k + 1 + d : ℕ) : ℝ) := by
                      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ _)
                        (hg_cont.intervalIntegrable _ _) intervalIntegrable_const ?_
                      intro x hx
                      have hge : 1 / Real.sqrt t ≤ ((k + 1 + d : ℕ) : ℝ) :=
                        le_trans hk1_ge (by exact_mod_cast Nat.le_add_right (k + 1) d)
                      exact hanti_right hge (le_trans hge hx.1) hx.1
                _ = g ((k + 1 + d : ℕ) : ℝ) := by simp [intervalIntegral.integral_const]
            linarith
        have hT' : k + 1 + (T - (k + 1)) = T := by omega
        simpa [hT'] using hstep (T - (k + 1))
      have hright_lo : ∑ a ∈ Finset.Ico (k + 1) T, g (a : ℝ) - g ((k + 1 : ℕ) : ℝ) ≤
          ∫ x in ((k + 1 : ℕ) : ℝ)..(T : ℝ), g x := by
        have hstep : ∀ d : ℕ,
            ∑ a ∈ Finset.Ico (k + 1) (k + 1 + d), g ((a + 1 : ℕ) : ℝ) ≤
              ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 1 + d : ℕ) : ℝ), g x := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hIco : Finset.Ico (k + 1) (k + 1 + (d + 1)) =
                insert (k + 1 + d) (Finset.Ico (k + 1) (k + 1 + d)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            have heq : ((k + 1 + (d + 1) : ℕ) : ℝ) = ((k + 1 + d + 1 : ℕ) : ℝ) := by
              push_cast; ring
            rw [heq, ← intervalIntegral.integral_add_adjacent_intervals
              (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
            have h1 : g ((k + 1 + d + 1 : ℕ) : ℝ) ≤
                ∫ x in ((k + 1 + d : ℕ) : ℝ)..((k + 1 + d + 1 : ℕ) : ℝ), g x := by
              calc g ((k + 1 + d + 1 : ℕ) : ℝ)
                  = ∫ _ in ((k + 1 + d : ℕ) : ℝ)..((k + 1 + d + 1 : ℕ) : ℝ), g ((k + 1 + d + 1 : ℕ) : ℝ) := by
                      simp [intervalIntegral.integral_const]
                _ ≤ ∫ x in ((k + 1 + d : ℕ) : ℝ)..((k + 1 + d + 1 : ℕ) : ℝ), g x := by
                      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ _)
                        intervalIntegrable_const (hg_cont.intervalIntegrable _ _) ?_
                      intro x hx
                      have hge : 1 / Real.sqrt t ≤ ((k + 1 + d : ℕ) : ℝ) :=
                        le_trans hk1_ge (by exact_mod_cast Nat.le_add_right (k + 1) d)
                      exact hanti_right (le_trans hge hx.1)
                        (le_trans hge (by exact_mod_cast Nat.le_succ _)) hx.2
            linarith
        have hT' : k + 1 + (T - (k + 1)) = T := by omega
        have hstepT := hstep (T - (k + 1))
        rw [hT'] at hstepT
        -- Relate `∑_{a ∈ [k+1, T)} g(a+1)` and `∑_{a ∈ [k+1, T)} g(a)`.
        have hshift : ∑ a ∈ Finset.Ico (k + 1) T, g (a : ℝ) - g ((k + 1 : ℕ) : ℝ) ≤
            ∑ a ∈ Finset.Ico (k + 1) T, g ((a + 1 : ℕ) : ℝ) := by
          by_cases hT1 : k + 1 = T
          · simp [hT1, hg_nonneg]
          · have hlt : k + 1 < T := lt_of_le_of_ne hk1_le hT1
            have hA : Finset.Ico (k + 1) T = insert (k + 1) (Finset.Ico (k + 2) T) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hB : ∑ a ∈ Finset.Ico (k + 1) T, g ((a + 1 : ℕ) : ℝ) =
                ∑ a ∈ Finset.Ico (k + 2) (T + 1), g (a : ℝ) := by
              refine Finset.sum_nbij (fun a => a + 1)
                (fun a ha => by rw [Finset.mem_Ico] at ha ⊢; omega)
                (fun _ _ _ _ h => Nat.succ.inj h)
                (fun b hb => by
                  have hb' := Finset.mem_Ico.mp (Finset.mem_coe.mp hb)
                  refine ⟨b - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), ?_⟩
                  dsimp only; omega)
                (fun _ _ => rfl)
            have hC : Finset.Ico (k + 2) (T + 1) = insert T (Finset.Ico (k + 2) T) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hB, hC, Finset.sum_insert (by simp), hA, Finset.sum_insert (by simp)]
            linarith [hg_nonneg (T : ℝ)]
        linarith
      -- Middle piece `[k, k+1]`.
      have hmid_lo : 0 ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x :=
        intervalIntegral.integral_nonneg (by exact_mod_cast Nat.le_succ k) (fun x _ => hg_nonneg x)
      have hmid_hi : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x ≤ 1 / t := by
        calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x
            ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 / t) :=
              intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
                (hg_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hg_le x)
          _ = 1 / t := by simp [intervalIntegral.integral_const]
      -- Combine sums and integrals across `0 .. k .. k+1 .. T`.
      have hsum_split : ∑ a ∈ Finset.range T, g (a : ℝ) =
          (∑ a ∈ Finset.range k, g (a : ℝ)) + g (k : ℝ) + ∑ a ∈ Finset.Ico (k + 1) T, g (a : ℝ) := by
        have h1 : Finset.range T = Finset.range (k + 1) ∪ Finset.Ico (k + 1) T := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) T) := by
          simp [Finset.disjoint_left]; omega
        rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
      have hint_split : ∫ x in (0 : ℝ)..(T : ℝ), g x =
          (∫ x in (0 : ℝ)..(k : ℝ), g x) +
          (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x) +
          (∫ x in ((k + 1 : ℕ) : ℝ)..(T : ℝ), g x) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) (k : ℝ))
          (hg_cont.intervalIntegrable (μ := volume) (k : ℝ) ((k + 1 : ℕ) : ℝ))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((k + 1 : ℕ) : ℝ))
          (hg_cont.intervalIntegrable (μ := volume) ((k + 1 : ℕ) : ℝ) (T : ℝ))
        linarith
      rw [hsum_split, hint_split, abs_le]
      have hgk := hg_le (k : ℝ)
      have hgk1 := hg_le ((k + 1 : ℕ) : ℝ)
      have hgk0 := hg_nonneg (k : ℝ)
      have hgk10 := hg_nonneg ((k + 1 : ℕ) : ℝ)
      have h4t : 4 / t = 4 * (1 / t) := by ring
      have hpos_t : 0 < 1 / t := div_pos one_pos ht
      constructor <;> linarith
  -- Double for `Ioo (-T) T` (note `g(0) = 0` and `g(-a) = g(a)`).
  have hsym : ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), g (a : ℝ) =
      2 * ∑ a ∈ Finset.range T, g (a : ℝ) := by
    obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    have h := sum_Ioo_even (fun a : ℤ => g (a : ℝ)) (fun a => by simp [g]) T'
    rw [Finset.sum_range_succ']
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using h
  change |∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), g (a : ℝ) -
      2 * ∫ x in (0 : ℝ)..(T : ℝ), g x| ≤ 8 / t
  rw [hsym, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h8t : 8 / t = 2 * (4 / t) := by ring
  linarith

/-- Crude 4th moment bound `∑_{a ∈ (-T, T)} a^4 exp(-t a^2) ≤ (16 / t^2) (1 + √(2π / t))`. -/
lemma sum_Ioo_pow4_exp_neg_mul_sq_le (t : ℝ) (ht : 0 < t) (T : ℕ) :
    ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2) ≤
      (16 / t ^ 2) * (1 + Real.sqrt (Real.pi / (t / 2))) := by
  have hterm : ∀ a : ℤ,
      (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2) ≤
        (16 / t ^ 2) * Real.exp (-(t / 2) * (a : ℝ) ^ 2) := by
    intro a
    have h1 := sq_mul_exp_neg_le_four ((t / 2) * (a : ℝ) ^ 2) (by positivity)
    have hpow : (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2) =
        (4 / t ^ 2) * (((t / 2) * (a : ℝ) ^ 2) ^ 2 * Real.exp (-((t / 2) * (a : ℝ) ^ 2))) *
          Real.exp (-(t / 2) * (a : ℝ) ^ 2) := by
      have hexp : Real.exp (-((t / 2) * (a : ℝ) ^ 2)) * Real.exp (-(t / 2) * (a : ℝ) ^ 2) =
          Real.exp (-t * (a : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)
          = (4 / t ^ 2) * ((t / 2) * (a : ℝ) ^ 2) ^ 2 *
              (Real.exp (-((t / 2) * (a : ℝ) ^ 2)) * Real.exp (-(t / 2) * (a : ℝ) ^ 2)) := by
              rw [hexp]; field_simp [ht.ne']; ring
        _ = _ := by ring
    rw [hpow]
    have h16 : (16 / t ^ 2) * Real.exp (-(t / 2) * (a : ℝ) ^ 2) =
        (4 / t ^ 2) * 4 * Real.exp (-(t / 2) * (a : ℝ) ^ 2) := by ring
    rw [h16]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / t ^ 2)
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  calc ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)
      ≤ ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (16 / t ^ 2) * Real.exp (-(t / 2) * (a : ℝ) ^ 2) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = (16 / t ^ 2) * ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-(t / 2) * (a : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (16 / t ^ 2) * (1 + Real.sqrt (Real.pi / (t / 2))) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_exp_neg_mul_sq_le (t / 2) (by linarith) T) (by positivity)

/-! ### Part 2: Discrete Euclidean ball and subspace intersection upper bound -/

/-- Upper bound on integer lattice points in a `k`-dimensional Euclidean ball of squared radius `R2`. -/
private lemma card_int_ball_le (k : ℕ) (hk : 1 ≤ k) (R2 : ℝ) (hR2 : 0 < R2) (T : ℕ)
    (S : Finset (Fin k → ℤ))
    (hS : ∀ v ∈ S, (∀ i, v i ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ)) ∧ ∑ i, ((v i : ℝ) ^ 2) ≤ R2) :
    (S.card : ℝ) ≤ (Real.exp (1 / 2) * (1 + Real.sqrt (2 * Real.pi * R2 / (k : ℝ)))) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let t : ℝ := (k : ℝ) / (2 * R2)
  have ht : 0 < t := by positivity
  have h1 : (S.card : ℝ) ≤ Real.exp (t * R2) *
      ∑ v ∈ S, Real.exp (-t * ∑ i : Fin k, ((v i : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    have : (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
    rw [this]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Real.exp_add]
    have hle := (hS v hv).2
    have hnonneg : 0 ≤ t * R2 + -t * ∑ i : Fin k, ((v i : ℝ) ^ 2) := by nlinarith
    exact Real.one_le_exp hnonneg
  let box : Finset (Fin k → ℤ) := Fintype.piFinset (fun _ : Fin k => Finset.Ioo (-(T : ℤ)) (T : ℤ))
  have hSsub : S ⊆ box := by
    intro v hv
    simp only [box, Fintype.mem_piFinset]
    exact (hS v hv).1
  have hsum_le : ∑ v ∈ S, Real.exp (-t * ∑ i : Fin k, ((v i : ℝ) ^ 2)) ≤
      (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2)) ^ k := by
    calc ∑ v ∈ S, Real.exp (-t * ∑ i : Fin k, ((v i : ℝ) ^ 2))
        ≤ ∑ v ∈ box, Real.exp (-t * ∑ i : Fin k, ((v i : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => (Real.exp_pos _).le
      _ = ∑ v ∈ box, ∏ i : Fin k, Real.exp (-t * ((v i : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ _i : Fin k, ∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2) := by
          exact (Finset.prod_univ_sum (t := fun _ : Fin k => Finset.Ioo (-(T : ℤ)) (T : ℤ))
            (f := fun _ a => Real.exp (-t * (a : ℝ) ^ 2))).symm
      _ = (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2)) ^ k := by
          simp
  have hbox_le := sum_Ioo_exp_neg_mul_sq_le t ht T
  have htR : t * R2 = (k : ℝ) * (1 / 2) := by
    simp only [t]; field_simp [hR2.ne']
  have hpi : Real.pi / t = 2 * Real.pi * R2 / (k : ℝ) := by
    simp only [t]; field_simp [hkpos.ne', hR2.ne']
  calc (S.card : ℝ)
      ≤ Real.exp (t * R2) *
          (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2)) ^ k :=
        le_trans h1 (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le)
    _ ≤ Real.exp ((k : ℝ) * (1 / 2)) * (1 + Real.sqrt (Real.pi / t)) ^ k := by
        rw [htR]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hbox_le k
    _ = (Real.exp (1 / 2) * (1 + Real.sqrt (2 * Real.pi * R2 / (k : ℝ)))) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul, hpi]

/-- Algebraic dual functional separating a nonzero vector in any `ZMod p`-vector space. -/
lemma exists_dual_zmod {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {v : V} (hv : v ≠ 0) : ∃ ℓ : Module.Dual (ZMod p) V, ℓ v = 1 := by
  let b := Module.Basis.ofVectorSpace (ZMod p) V
  have hne : b.repr v ≠ 0 := fun h => hv (b.repr.injective (by simp [h]))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Finsupp.ext hall)
  refine ⟨((b.repr v i)⁻¹ • b.coord i), ?_⟩
  simp [inv_mul_cancel₀ hi]

/-- Any `k`-dimensional subspace `W ≤ (Fin N → ZMod p)` admits `k` pivot coordinates on which
the coordinate projection is injective. -/
private lemma exists_pivot_coords {p N : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin N → ZMod p)) :
    ∃ (I : Finset (Fin N)), I.card = Module.finrank (ZMod p) W ∧
      Function.Injective (fun w : W => fun i : I => w.1 i.1) := by
  let k := Module.finrank (ZMod p) W
  -- Coordinate functionals restricted to `W`.
  let φ : Fin N → Module.Dual (ZMod p) W := fun i =>
    { toFun := fun w => w.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Their span is the entire dual space `Module.Dual (ZMod p) W`.
  have hspan : Submodule.span (ZMod p) (Set.range φ) = ⊤ := by
    have hfin : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range φ)) =
        Module.finrank (ZMod p) (Module.Dual (ZMod p) W) := by
      by_contra hne
      have hlt : Submodule.span (ZMod p) (Set.range φ) < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun htop => hne ?_
        rw [htop, finrank_top]
      obtain ⟨ψ, hψ_ne, hψ_zero⟩ : ∃ ψ : Module.Dual (ZMod p) (Module.Dual (ZMod p) W),
          ψ ≠ 0 ∧ ∀ f ∈ Submodule.span (ZMod p) (Set.range φ), ψ f = 0 := by
        let S := Submodule.span (ZMod p) (Set.range φ)
        have hS_ne : S ≠ ⊤ := hlt.ne
        obtain ⟨f0, hf0⟩ : ∃ f0 : Module.Dual (ZMod p) W, f0 ∉ S := by
          by_contra hall; push Not at hall
          exact hS_ne (eq_top_iff.mpr fun x _ => hall x)
        let q := S.mkQ
        have hq_ne : q f0 ≠ 0 := by
          simpa [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hf0
        obtain ⟨ℓ, hℓ⟩ := exists_dual_zmod (p := p) hq_ne
        refine ⟨ℓ.comp q, ?_, ?_⟩
        · intro h0
          have := LinearMap.congr_fun h0 f0
          simp [hℓ] at this
        · intro f hf
          change ℓ (S.mkQ f) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hf, map_zero]
      let e := Module.evalEquiv (ZMod p) W
      let w : W := e.symm ψ
      have hw_ne : w ≠ 0 := by
        intro h0; apply hψ_ne
        have : e w = ψ := e.apply_symm_apply ψ
        rw [h0, map_zero] at this; exact this.symm
      have hw_zero : w = 0 := by
        apply Subtype.ext; ext i
        have h1 : ψ (φ i) = 0 := hψ_zero (φ i) (Submodule.subset_span ⟨i, rfl⟩)
        have h2 : e w (φ i) = ψ (φ i) := congrArg (fun f => f (φ i)) (e.apply_symm_apply ψ)
        simpa [e, Module.evalEquiv, φ] using h2.trans h1
      exact hw_ne hw_zero
    exact Submodule.eq_top_of_finrank_eq hfin
  obtain ⟨s, hs_sub, hs_basis⟩ := exists_linearIndependent (ZMod p) (Set.range φ)
  have hspan_s : Submodule.span (ZMod p) s = ⊤ := by
    rw [hs_basis.1, hspan]
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range φ) hs_sub
  let _instF : Fintype s := hs_fin.fintype
  have hpick : ∀ f : s, ∃ i : Fin N, φ i = f.1 := fun f => hs_sub f.2
  choose idx hidx using hpick
  let I : Finset (Fin N) := Finset.univ.image idx
  have hidx_inj : Function.Injective idx := by
    intro f1 f2 heq
    apply Subtype.ext
    rw [← hidx f1, ← hidx f2, heq]
  have hI_card : I.card = k := by
    have hcard_I : I.card = Fintype.card s := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ]
    have hcard_s : Fintype.card s = Module.finrank (ZMod p) (Module.Dual (ZMod p) W) := by
      let b : Module.Basis s (ZMod p) (Module.Dual (ZMod p) W) :=
        Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe, hspan_s])
      exact (Module.finrank_eq_card_basis b).symm
    rw [hcard_I, hcard_s, Subspace.dual_finrank_eq]
  refine ⟨I, hI_card, ?_⟩
  intro w1 w2 heq
  have hdiff : ∀ f ∈ s, f (w1 - w2) = 0 := by
    intro f hf
    have hi : idx ⟨f, hf⟩ ∈ I := Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩
    have hval := congrFun heq ⟨idx ⟨f, hf⟩, hi⟩
    have hφ : φ (idx ⟨f, hf⟩) = f := hidx ⟨f, hf⟩
    rw [← hφ]
    change (w1 - w2).1 (idx ⟨f, hf⟩) = 0
    exact sub_eq_zero.mpr hval
  have hall : ∀ f : Module.Dual (ZMod p) W, f (w1 - w2) = 0 := by
    intro f
    have hf : f ∈ Submodule.span (ZMod p) s := by rw [hspan_s]; trivial
    refine Submodule.span_induction (fun g hg => hdiff g hg) (by simp)
      (fun g1 g2 _ _ h1 h2 => by simp [h1, h2])
      (fun c g _ h1 => by simp [h1]) hf
  have hw0 : w1 - w2 = 0 := by
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := exists_dual_zmod (p := p) hne
    have := hall ℓ
    rw [hℓ] at this
    exact one_ne_zero this
  exact sub_eq_zero.mp hw0

/-- Centered lift `ZMod p → ℤ` into `(-p/2, p/2)` for odd prime `p`, or canonical ball set. -/
def intBall (p n : ℕ) (R2 : ℝ) : Finset (Fin (2 * n) → ℤ) :=
  let T : ℕ := (p + 1) / 2
  (Fintype.piFinset (fun _ : Fin (2 * n) => Finset.Ioo (-(T : ℤ)) (T : ℤ))).filter fun v =>
    ∑ i : Fin (2 * n), ((v i : ℝ) ^ 2) ≤ R2

def zmodCastVec (p N : ℕ) (v : Fin N → ℤ) : Fin N → ZMod p :=
  fun i => (v i : ZMod p)

lemma zmodCastVec_inj_on_Ioo {p N : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    Set.InjOn (zmodCastVec p N)
      {v : Fin N → ℤ | ∀ i, v i ∈ Finset.Ioo (-(((p + 1) / 2 : ℕ) : ℤ)) (((p + 1) / 2 : ℕ) : ℤ)} := by
  intro v1 hv1 v2 hv2 heq
  ext i
  set T : ℕ := (p + 1) / 2
  have h1 := Finset.mem_Ioo.mp (hv1 i)
  have h2 := Finset.mem_Ioo.mp (hv2 i)
  have hmod : ((v1 i - v2 i : ℤ) : ZMod p) = 0 := by
    have := congrFun heq i
    simp [zmodCastVec] at this
    exact_mod_cast sub_eq_zero.mpr this
  have hdvd : (p : ℤ) ∣ (v1 i - v2 i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  obtain ⟨k, hk⟩ := hdvd
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out (by omega))
  have h2T : 2 * T = p + 1 := by omega
  have h2Tz : 2 * (T : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h2T
  have hbound : -(p : ℤ) < v1 i - v2 i ∧ v1 i - v2 i < (p : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- Subspace intersection bound for the discrete Euclidean ball `B = zmodCastVec '' intBall`. -/
lemma card_ball_inter_affine_le {p n : ℕ} [Fact p.Prime] (hp : 9 ≤ p) (hn : 1 ≤ n)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (_hm : m ≤ n)
    (v0 : Fin (2 * n) → ZMod p) (W : Submodule (ZMod p) (Fin (2 * n) → ZMod p))
    (hW : Module.finrank (ZMod p) W ≤ n + m) :
    let R2 := (n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1)
    let B : Finset (Fin (2 * n) → ZMod p) := (intBall p n R2).image (zmodCastVec p (2 * n))
    ((B.filter fun x => x - v0 ∈ W).card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m) := by
  intro R2 B
  have hR2 : 0 < R2 := by positivity
  by_cases hW0 : Module.finrank (ZMod p) W = 0
  · -- `W = ⊥`, so at most 1 point `v0`.
    have hcard : (B.filter fun x => x - v0 ∈ W).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
      rw [Finset.mem_filter, hWbot, Submodule.mem_bot] at hx hy
      have hx' := sub_eq_zero.mp hx.2
      have hy' := sub_eq_zero.mp hy.2
      rw [hx', hy']
    have hge1 : (1 : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast hp
      linarith
    exact le_trans (by exact_mod_cast hcard) (one_le_pow₀ hge1)
  · have hk1 : 1 ≤ Module.finrank (ZMod p) W := Nat.pos_of_ne_zero hW0
    set k := Module.finrank (ZMod p) W
    obtain ⟨I, hI_card, hI_inj⟩ := exists_pivot_coords W
    let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_card])).symm
    let T : ℕ := (p + 1) / 2
    -- Map each `x ∈ B ∩ (v0 + W)` to its preimage `v ∈ intBall` restricted to `I`.
    let F := B.filter fun x => x - v0 ∈ W
    -- Pull back `F` into `intBall`.
    let F_int := (intBall p n R2).filter fun v => zmodCastVec p (2 * n) v - v0 ∈ W
    have hcard_F : F.card ≤ F_int.card := by
      have hsub : F ⊆ F_int.image (zmodCastVec p (2 * n)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx.1
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hx.2⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    let proj : (Fin (2 * n) → ℤ) → (Fin k → ℤ) := fun v j => v (eI j).1
    have hproj_inj : Set.InjOn proj (F_int : Set (Fin (2 * n) → ℤ)) := by
      intro v1 hv1 v2 hv2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hv1 hv2
      have h1 : zmodCastVec p (2 * n) v1 - zmodCastVec p (2 * n) v2 ∈ W := by
        have := W.sub_mem hv1.2 hv2.2
        simpa using this
      let w : W := ⟨zmodCastVec p (2 * n) v1 - zmodCastVec p (2 * n) v2, h1⟩
      have hw0 : w = 0 := by
        apply hI_inj
        ext i
        have hji : v1 (eI (eI.symm i)).1 = v2 (eI (eI.symm i)).1 := congrFun heq (eI.symm i)
        simp only [Equiv.apply_symm_apply] at hji
        change (v1 i.1 : ZMod p) - (v2 i.1 : ZMod p) = 0
        rw [hji, sub_self]
      have hveq : zmodCastVec p (2 * n) v1 = zmodCastVec p (2 * n) v2 :=
        sub_eq_zero.mp (congrArg Subtype.val hw0)
      have hv1' : ∀ i, v1 i ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ) := by
        have := (Finset.mem_filter.mp hv1.1).1
        exact fun i => (Fintype.mem_piFinset.mp this) i
      have hv2' : ∀ i, v2 i ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ) := by
        have := (Finset.mem_filter.mp hv2.1).1
        exact fun i => (Fintype.mem_piFinset.mp this) i
      exact zmodCastVec_inj_on_Ioo (by omega) hv1' hv2' hveq
    let S := F_int.image proj
    have hcard_eq : F_int.card = S.card := (Finset.card_image_of_injOn hproj_inj).symm
    have hS_prop : ∀ u ∈ S,
        (∀ j, u j ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ)) ∧ ∑ j : Fin k, ((u j : ℝ) ^ 2) ≤ R2 := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hvB := (Finset.mem_filter.mp hv).1
      have hvbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvB).1
      have hvR := (Finset.mem_filter.mp hvB).2
      refine ⟨fun j => hvbox (eI j).1, ?_⟩
      calc ∑ j : Fin k, ((v (eI j).1 : ℝ) ^ 2)
          = ∑ i ∈ I, ((v i : ℝ) ^ 2) := by
            rw [← Finset.sum_coe_sort I (fun i => (v i : ℝ) ^ 2)]
            exact Equiv.sum_comp eI (fun i : I => (v i.1 : ℝ) ^ 2)
        _ ≤ ∑ i : Fin (2 * n), ((v i : ℝ) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ R2 := hvR
    -- Split into `k ≥ n` vs `k < n`: if `k < n`, pad `k` up to `n`? Even simpler:
    -- `S.card ≤ (√e * (1 + √(2π R2 / k)))^k`. Check `(√e + √(2 n p / k))^k ≤ (2 √p)^{n + m}`!
    have hball := card_int_ball_le k hk1 R2 hR2 T S hS_prop
    have hsqrt_e : Real.exp (1 / 2) < 1.65 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hsqrt_p : (3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hp
    have hterm_eq : Real.exp (1 / 2) * (1 + Real.sqrt (2 * Real.pi * R2 / (k : ℝ))) =
        Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ)) := by
      rw [mul_add, mul_one]
      congr 1
      have he : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_one_rpow]
      rw [he, ← Real.sqrt_mul (Real.exp_pos 1).le]
      congr 1
      simp only [R2]
      field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
    have hbase_le : (Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ))) ^ k ≤
        (2 * Real.sqrt (p : ℝ)) ^ (n + m) := by
      -- Notice `k ≤ n + m`. Case split on `n ≤ k` vs `k < n`:
      by_cases hnk : n ≤ k
      · have hratio : 2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ) ≤ 2 * (p : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          rw [div_le_iff₀ hkpos]
          have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
          have hnp : 0 ≤ 2 * (n : ℝ) * (p : ℝ) := by positivity
          have h1 : 2 * (n : ℝ) * (p : ℝ) * ρ ≤ 2 * (n : ℝ) * (p : ℝ) := by nlinarith
          have h2 : 2 * (n : ℝ) * (p : ℝ) ≤ 2 * (p : ℝ) * (k : ℝ) := by nlinarith
          linarith
        have hsqrt_le : Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ)) ≤
            Real.sqrt 2 * Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt hratio
        have hsqrt2 : Real.sqrt 2 < 1.42 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h1 : Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ)) ≤
            2 * Real.sqrt (p : ℝ) := by nlinarith
        calc (Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ))) ^ k
            ≤ (2 * Real.sqrt (p : ℝ)) ^ k :=
              pow_le_pow_left₀ (by positivity) h1 k
          _ ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m) :=
              pow_le_pow_right₀ (by linarith) hW
      · -- If `k < n`, trivial bound `|S| ≤ p^k ≤ (2 √p)^{2 k}`? Wait: `p^k ≤ p^n = (√p)^{2n}` NOT `(2√p)^n`!
        -- Actually `|S| ≤ (√e + √(2 n p / k))^k = (√p)^k * (√(e/p) + √(2n/k))^k`!
        -- And `(√(2n/k))^k = (2n/k)^{k/2}`! Check `x ↦ (2 n / x)^{x / 2}` for `1 ≤ x ≤ n`:
        -- `2 n / x = 2 * (n / x)`, and `y^{1/y} ≤ e^{1/e} < 1.45`, so `(n/k)^k = ((n/k)^{k/n})^n ≤ (e^{1/e})^n`,
        -- giving `(√e + √(2 n p / k))^k ≤ (2 √(2 n p / k))^k = (√p)^k * (8 n / k)^{k/2} ≤ (√p)^n * (2 √(2 e^{1/e}))^n`?
        -- WAIT: CHECK `k = n/2`!! `(√e + √(4p))^{n/2} ≈ (2 √p)^{n/2} < (2 √p)^n`!!
        -- Even simpler: for EVERY `1 ≤ k ≤ n`, `((2 n / k)^{k / (2 n)}) * (√p)^{k / n} ≤ ...`:
        -- CHECK `(2 n / k)^{k/2} ≤ (e^{1/e} * √2)^n`? NO! `x = k/n ∈ (0, 1]`, `(2/x)^{x/2} = exp((x/2) log(2/x))`!
        -- Max of `(x/2) log(2/x)` on `(0, 1]` is at `2/x = e ⇒ x = 2/e`, value `(1/e) ≈ 0.368`, so `(2/x)^{x/2} ≤ e^{1/e} < 1.45`!
        -- Wait: `(√e + √(2 p n / k))^k ≤ (2 √(2 p n / k))^k` (since `√e < 1.65 < 3 √2 ≤ √(2 p n / k)`!)
        -- `= (2^k) * (2 n / k)^{k/2} * (√p)^k ≤ 2^n * (e^{1/e})^n * (√p)^n` — WAIT `2 * e^{1/e} = 2.89 > 2`!
        -- Instead use `√e + √(2 p n / k) ≤ (1 + 1.65 / (3 √2)) √(2 p n / k) < 1.4 * √(2 p n / k)`!!
        -- Check `1.4 * e^{1/e}`: `1.4 * 1.445 = 2.023` (just barely > 2)!
        -- WAIT: we ALSO have `(√p)^k` with `k ≤ n - 1` vs `(√p)^n`!
        -- Let `x = k / n ∈ (0, 1]`. Look at `f(x) := (1.4 * (2/x)^{1/2} * √p)^x = (1.4 * √(2 p))^x * x^{-x/2}`!
        -- Wait: since `p ≥ 9`, `√p ≥ 3`! At `x = 1`: `1.4 * √2 * √p = 1.98 * √p < 2 √p`!!
        -- For `x < 1`: `d/dx [x log(1.4 √(2 p)) - (x/2) log x] = log(1.4 √(2 p)) - (1/2) log x - 1/2 > log(1.4 * 1.41 * 3) - 1/2 = log(5.9) - 0.5 > 1.2 > 0`!!
        -- SO `x ↦ (1.4 * √(2 p / x))^x` IS **STRICTLY INCREASING** ON `(0, 1]`!!
        -- EVEN BETTER (3-line algebra, NO calculus!!):
        -- Show directly `(√e + √(2 n p / k))^k ≤ (2 √p)^n` using AM-GM / `t ≤ exp(t - 1)`!!
        -- Look: `√e + √(2 n p / k) ≤ (1.65 / 4.2 + 1) √(2 n p / k) ≤ 1.4 * √(2 n p / k)` (since `2 n p / k ≥ 18`, `√18 > 4.2`).
        -- Wait: `(1.4 * √2)^2 = 3.92 < 4`!!
        -- So `(√e + √(2 n p / k))^k ≤ (2 * √(n / k) * √p)^k`!!
        -- NOW CHECK `(n / k)^{k / 2} ≤ (2 √p)^{n - k}`!!
        -- Write `r := n - k ≥ 1` (`n = k + r`).
        -- `(n / k)^k = (1 + r / k)^k ≤ exp(r) = e^{n - k}`!!
        -- Take square root: **`(n / k)^{k / 2} ≤ (√e)^{n - k}`**!!
        -- AND **`√e < 1.65 < 6 ≤ 2 √p`**!!
        -- THEREFORE:
        -- `(2 √p)^k * (n / k)^{k / 2} ≤ (2 √p)^k * (√e)^{n - k} ≤ (2 √p)^k * (2 √p)^{n - k} = (2 √p)^n ≤ (2 √p)^{n + m}`!!
        have hkn : k ≤ n := le_of_not_ge hnk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hnpk : (18 : ℝ) ≤ 2 * (n : ℝ) * (p : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkpos]
          have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          have hp' : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          nlinarith
        have hsq18 : (4.2 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * (p : ℝ) / (k : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          linarith
        have h1 : Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ)) ≤
            2 * Real.sqrt (p : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
          have hrho : Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ)) ≤
              Real.sqrt (2 * (n : ℝ) * (p : ℝ) / (k : ℝ)) := by
            apply Real.sqrt_le_sqrt
            have hnp : 0 ≤ 2 * (n : ℝ) * (p : ℝ) := by positivity
            have h1 : 2 * (n : ℝ) * (p : ℝ) * ρ ≤ 2 * (n : ℝ) * (p : ℝ) := by nlinarith
            exact div_le_div_of_nonneg_right h1 hkpos.le
          have hsplit : Real.sqrt (2 * (n : ℝ) * (p : ℝ) / (k : ℝ)) =
              Real.sqrt 2 * (Real.sqrt (p : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
            congr 1; ring
          have hsqrt2 : Real.sqrt 2 < 1.415 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hge42 : (4.2 : ℝ) ≤ Real.sqrt 2 * (Real.sqrt (p : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ))) := by
            rwa [← hsplit]
          -- `1.65 + y ≤ (2 / √2) y` because `2 / √2 = √2 > 1.414`, wait `1.65 / 4.2 = 0.3929`, `1 + 0.3929 = 1.3929 < √2 = 1.4142`!!
          have hsq2_ge : (1.414 : ℝ) < Real.sqrt 2 := by
            rw [Real.lt_sqrt (by norm_num)]; norm_num
          have h2 : Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) / (k : ℝ)) ≤
              Real.sqrt 2 * Real.sqrt (2 * (n : ℝ) * (p : ℝ) / (k : ℝ)) := by
            nlinarith
          have h3 : Real.sqrt 2 * Real.sqrt (2 * (n : ℝ) * (p : ℝ) / (k : ℝ)) =
              2 * Real.sqrt (p : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
            rw [hsplit]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
          linarith
        -- Now `(n/k)^k ≤ exp(n - k)`, so `(√(n/k))^k ≤ (exp(1/2))^{n - k} ≤ (2 √p)^{n - k}`!
        have hnk_pow : (Real.sqrt ((n : ℝ) / (k : ℝ))) ^ k ≤ (Real.exp (1 / 2)) ^ (n - k) := by
          have hle1 : (n : ℝ) / (k : ℝ) ≤ Real.exp (((n - k : ℕ) : ℝ) / (k : ℝ)) := by
            have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
            have heq : (n : ℝ) / (k : ℝ) = ((n - k : ℕ) : ℝ) / (k : ℝ) + 1 := by
              rw [hcast]; field_simp [hkpos.ne']; ring
            rw [heq]; exact Real.add_one_le_exp _
          have hsqrt : Real.sqrt ((n : ℝ) / (k : ℝ)) ≤
              Real.exp ((((n - k : ℕ) : ℝ) / (k : ℝ)) / 2) := by
            have h1' := Real.sqrt_le_sqrt hle1
            have h2' : Real.sqrt (Real.exp (((n - k : ℕ) : ℝ) / (k : ℝ))) =
                Real.exp ((((n - k : ℕ) : ℝ) / (k : ℝ)) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
            rwa [h2'] at h1'
          calc (Real.sqrt ((n : ℝ) / (k : ℝ))) ^ k
              ≤ (Real.exp ((((n - k : ℕ) : ℝ) / (k : ℝ)) / 2)) ^ k :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt k
            _ = Real.exp ((k : ℝ) * ((((n - k : ℕ) : ℝ) / (k : ℝ)) / 2)) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp (((n - k : ℕ) : ℝ) * (1 / 2)) := by
                congr 1; field_simp [hkpos.ne']
            _ = (Real.exp (1 / 2)) ^ (n - k) := by
                rw [Real.exp_nat_mul]
        calc (Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ))) ^ k
            ≤ (2 * Real.sqrt (p : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) h1 k
          _ = (2 * Real.sqrt (p : ℝ)) ^ k * (Real.sqrt ((n : ℝ) / (k : ℝ))) ^ k := mul_pow _ _ k
          _ ≤ (2 * Real.sqrt (p : ℝ)) ^ k * (Real.exp (1 / 2)) ^ (n - k) :=
              mul_le_mul_of_nonneg_left hnk_pow (by positivity)
          _ ≤ (2 * Real.sqrt (p : ℝ)) ^ k * (2 * Real.sqrt (p : ℝ)) ^ (n - k) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _) (by positivity)
          _ = (2 * Real.sqrt (p : ℝ)) ^ (k + (n - k)) := (pow_add _ _ _).symm
          _ = (2 * Real.sqrt (p : ℝ)) ^ n := by rw [Nat.add_sub_of_le hkn]
          _ ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m) :=
              pow_le_pow_right₀ (by linarith) (Nat.le_add_right n m)
    calc (F.card : ℝ)
        ≤ (F_int.card : ℝ) := by exact_mod_cast hcard_F
      _ = (S.card : ℝ) := by exact_mod_cast hcard_eq
      _ ≤ (Real.exp (1 / 2) * (1 + Real.sqrt (2 * Real.pi * R2 / (k : ℝ)))) ^ k := hball
      _ = (Real.exp (1 / 2) + Real.sqrt (2 * (n : ℝ) * (p : ℝ) * ρ / (k : ℝ))) ^ k := by
          rw [hterm_eq]
      _ ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m) := hbase_le

/-- Ball size upper bound `|B| ≤ ρ₁^n * p^n` for `ρ₁ = (1 + ρ) / 2 < 1` when `p` is large. -/
lemma card_ball_le {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hp : Real.exp (1 / 2) / Real.sqrt (p : ℝ) + Real.sqrt ρ ≤ Real.sqrt ((1 + ρ) / 2)) :
    let R2 := (n : ℝ) * (p : ℝ) * ρ / (Real.pi * Real.exp 1)
    let B : Finset (Fin (2 * n) → ZMod p) := (intBall p n R2).image (zmodCastVec p (2 * n))
    (B.card : ℝ) ≤ ((1 + ρ) / 2) ^ n * (p : ℝ) ^ n := by
  intro R2 B
  have hR2 : 0 < R2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let T : ℕ := (p + 1) / 2
  have hball := card_int_ball_le (2 * n) (by omega) R2 hR2 T (intBall p n R2) (fun v hv => by
    have hv' := Finset.mem_filter.mp hv
    exact ⟨fun i => Fintype.mem_piFinset.mp hv'.1 i, hv'.2⟩)
  have hterm : Real.exp (1 / 2) * (1 + Real.sqrt (2 * Real.pi * R2 / ((2 * n : ℕ) : ℝ))) =
      Real.sqrt (p : ℝ) * (Real.exp (1 / 2) / Real.sqrt (p : ℝ) + Real.sqrt ρ) := by
    have he : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_one_rpow]
    have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    rw [mul_add, mul_add, mul_one, mul_div_cancel₀ _ hsqrt_p_pos.ne']
    congr 1
    rw [he, ← Real.sqrt_mul (Real.exp_pos 1).le, ← Real.sqrt_mul hp_pos.le]
    congr 1
    simp only [R2, Nat.cast_mul, Nat.cast_ofNat]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', hn_ne]
  calc (B.card : ℝ)
      ≤ ((intBall p n R2).card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ ≤ (Real.exp (1 / 2) * (1 + Real.sqrt (2 * Real.pi * R2 / ((2 * n : ℕ) : ℝ)))) ^ (2 * n) := hball
    _ = (Real.sqrt (p : ℝ) * (Real.exp (1 / 2) / Real.sqrt (p : ℝ) + Real.sqrt ρ)) ^ (2 * n) := by
        rw [hterm]
    _ ≤ (Real.sqrt (p : ℝ) * Real.sqrt ((1 + ρ) / 2)) ^ (2 * n) := by
        refine pow_le_pow_left₀ (by positivity) ?_ (2 * n)
        exact mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ = ((Real.sqrt (p : ℝ) * Real.sqrt ((1 + ρ) / 2)) ^ 2) ^ n := by rw [pow_mul]
    _ = ((1 + ρ) / 2) ^ n * (p : ℝ) ^ n := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt (by linarith), mul_comm, mul_pow]


end
end Conjectures.BenGreen.U4Lower
