import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleSR3
open MeasureTheory Finset Filter FourierTransform
open scoped Topology Real
noncomputable section

private def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
private def g (x : ℝ) : ℝ := if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
private def gC (x : ℝ) : ℂ := (g x : ℂ)
private def b (r : ℤ) (d : ℝ) : ℂ :=
  ∫ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ) * e (-2 * Real.pi * (r : ℝ) * x)
private def B {n : ℕ} (T : ℝ) (γ : Fin n → ℝ) (r : ℤ) (t : ℝ) : ℂ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)), ∑ j ∈ (Finset.univ : Finset (Fin n)),
    if i ≠ j ∧ |γ i - γ j| ≤ 2 then
      b r ((γ i - γ j) / 2) * e (t * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2))
    else 0
private def U {n : ℕ} (γ : Fin n → ℝ) (x : ℝ) : ℂ := ∑ i ∈ (Finset.univ : Finset (Fin n)), e (x * γ i)
private def V {n : ℕ} (γ : Fin n → ℝ) (r : ℤ) (t : ℝ) : ℝ :=
  (∫ x in Set.Icc (-Real.pi) Real.pi, ‖U γ (t + 2 * Real.pi * (r : ℝ) + x)‖ ^ 2) / (2 * Real.pi)
private def W {n : ℕ} (γ : Fin n → ℝ) (m s : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), V γ r t / (1 + |(r : ℝ)|) ^ s

private lemma e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma e_re (x : ℝ) : (e x).re = Real.cos x := by
  unfold e
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma continuous_U {n : ℕ} (γ : Fin n → ℝ) : Continuous (U γ) := by
  unfold U e
  fun_prop

private lemma norm_U_le {n : ℕ} (γ : Fin n → ℝ) (x : ℝ) : ‖U γ x‖ ≤ (n : ℝ) := by
  unfold U
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (e_norm _).le).trans ?_
  simp

private lemma V_nonneg {n : ℕ} (γ : Fin n → ℝ) (r : ℤ) (t : ℝ) : 0 ≤ V γ r t := by
  unfold V
  exact div_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) (by positivity)

private lemma int_integrable_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma int_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ x : ℝ, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    exact MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (int_integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma interval_integrable_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a' s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a' (Finset.mem_insert_self a' s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma interval_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a' s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    exact intervalIntegral.integral_add (hf a' (Finset.mem_insert_self a' s))
      (interval_integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Zero count bounds -/

private def point (y : ℝ) : ℂ := 1 / 2 + (y : ℂ) * Complex.I
private def order (z : ℂ) : ℕ := analyticOrderNatAt riemannZeta z

private theorem near_zeros {v T : ℝ} (ht : 10 ≤ T) (hv : 3 ≤ v) (hu : v + 2 ≤ 3 * T) :
    ∃ S : Finset ℂ, (∀ y : ℝ, v < y → y ≤ v + 2 → riemannZeta (point y) = 0 → point y ∈ S) ∧
      ((∑ z ∈ S, order z : ℕ) : ℝ) ≤ 50 * Real.log T := by
  have ht0 : 0 < T := by linarith
  have hv0 : 0 < v := by linarith
  have hl : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le ht0).mpr (by linarith [Real.exp_one_lt_d9])
  obtain ⟨A, hA, h₁⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit v hv
  obtain ⟨B', hB, h₂⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (v + 2) (by linarith)
  have hs : A ⊆ B' := by
    intro z hz
    obtain ⟨a, b, c, d, e⟩ := (hA z).mp hz
    exact (hB z).mpr ⟨a, b, c, by linarith, e⟩
  refine ⟨B' \ A, ?_, ?_⟩
  · intro y ha hb hz
    have he : (point y).re = 1 / 2 := by simp [point]
    have hi : (point y).im = y := by simp [point]
    apply Finset.mem_sdiff.mpr
    rw [hB, hA]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, hz⟩,
      fun h => by linarith [h.2.2.2.1]⟩
  have hl' : Real.log (v + 2) ≤ Real.log T + 2 := by
    have hh := Real.log_le_log (by positivity) hu
    rw [Real.log_mul (by norm_num) ht0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog := Real.log_le_log hv0 (show v ≤ v + 2 by linarith)
  let D := 2 * Real.pi * Real.exp 1
  have hd : 1 ≤ D := by
    unfold D
    nlinarith [Real.add_one_le_exp 1, Real.pi_gt_three]
  have hd0 : 0 < D := by linarith
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hp0 : 0 < 2 * Real.pi := by positivity
  have hmain : (v + 2) / (2 * Real.pi) * Real.log ((v + 2) / D) -
      v / (2 * Real.pi) * Real.log (v / D) ≤ 2 * (Real.log T + 2) + 2 := by
    have h1 : 2 / (2 * Real.pi) * Real.log ((v + 2) / D) ≤ 2 * (Real.log T + 2) := by
      have h := Real.log_le_log (show 0 < (v + 2) / D by positivity)
        (div_le_self (by positivity) hd)
      exact (mul_le_mul_of_nonneg_left (h.trans hl') (by positivity : (0 : ℝ) ≤ 2 / (2 * Real.pi))).trans
        (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hp) (by linarith))
    have h2 : v / (2 * Real.pi) * (Real.log ((v + 2) / D) - Real.log (v / D)) ≤ 2 := by
      rw [← Real.log_div (by positivity) (by positivity),
        show (v + 2) / D / (v / D) = (v + 2) / v by field_simp]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by positivity : 0 < (v + 2) / v)) (by positivity : 0 ≤ v / (2 * Real.pi))) ?_
      rw [show v / (2 * Real.pi) * ((v + 2) / v - 1) = 2 / (2 * Real.pi) by field_simp; ring]
      exact div_le_self (by norm_num) hp
    rw [add_div]
    linarith only [h1, h2]
  have hk := congrArg (Nat.cast : ℕ → ℝ) (sum_sdiff (f := order) hs)
  rw [Nat.cast_add] at hk
  unfold order at hk ⊢
  unfold D at hmain
  linarith only [hk, (abs_le.mp h₁).1, (abs_le.mp h₂).2, hmain, hlog, hl', hl]

private lemma count_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i : ι, if p i then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma blocks {M : ℕ} (γ : Fin M → ℝ) (B' : ℝ)
    (h : ∀ u : ℝ, ((Finset.univ.filter (fun a => u ≤ γ a ∧ γ a < u + 1)).card : ℝ) ≤ B')
    (u : ℝ) (n : ℕ) :
    (∑ a : Fin M, if u ≤ γ a ∧ γ a < u + (n : ℝ) then (1 : ℝ) else 0) ≤ n * B' := by
  induction n with
  | zero =>
    have hn (a : Fin M) : ¬ (u ≤ γ a ∧ γ a < u) := fun h => h.2.not_ge h.1
    simp [hn]
  | succ n ih =>
    have hu := h (u + n)
    rw [count_sum] at hu
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih hu)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : u ≤ γ a ∧ γ a < u + ((n : ℝ) + 1)
    · rw [ite_eq_left ha]
      rcases lt_or_ge (γ a) (u + (n : ℝ)) with hlt | hge
      · rw [ite_eq_left ⟨ha.1, hlt⟩, ite_eq_right (fun h' => hlt.not_ge h'.1), add_zero]
      · rw [ite_eq_right (fun h' => hge.not_gt h'.2), ite_eq_left ⟨hge, by linarith [ha.2]⟩, zero_add]
    · rw [ite_eq_right ha]
      split_ifs <;> norm_num

private lemma sr3_zero_counts {T : ℝ} (ht : 10 ≤ T) {n : ℕ} (γ : Fin n → ℝ)
    (hm : ∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
      if T ≤ y ∧ y ≤ T + (⌊Real.sqrt T⌋₊ : ℝ) then order (point y) else 0) :
    (∀ i : Fin n, T ≤ γ i ∧ γ i ≤ T + (⌊Real.sqrt T⌋₊ : ℝ)) ∧
    (∀ u : ℝ, ((Finset.univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u + 1)).card : ℝ) ≤ 50 * Real.log T) ∧
    (n : ℝ) ≤ 100 * ((⌊Real.sqrt T⌋₊ : ℝ) * Real.log T) := by
  let K := ⌊Real.sqrt T⌋₊
  have ht0 : 0 < T := by linarith
  have hk1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr (by linarith : 1 ≤ T))
  have hk1R : (1 : ℝ) ≤ K := by exact_mod_cast hk1
  have hkT : (K : ℝ) ≤ T := (Nat.floor_le (Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩)
  have central (i : Fin n) : (T ≤ γ i ∧ γ i ≤ T + (K : ℝ)) ∧ riemannZeta (point (γ i)) = 0 := by
    have hpos : 0 < ((univ : Finset (Fin n)).filter (fun j => γ j = γ i)).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [hm] at hpos
    split at hpos
    · exact ⟨by assumption, apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne'⟩
    · exact False.elim ((lt_irrefl _) hpos)
  have hu (u : ℝ) :
      ((univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u + 1)).card : ℝ) ≤ 50 * Real.log T := by
    let R := univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u + 1)
    rcases R.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · change (R.card : ℝ) ≤ _
      rw [h, card_empty, Nat.cast_zero]
      have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      positivity
    have hw := (mem_filter.mp hi).2
    have hq := (central i).1
    obtain ⟨S, hs, hB⟩ := near_zeros (v := u - 1) ht (by linarith [hw.2, hq.1])
      (by linarith [hw.1, hq.2, hkT])
    let f : Fin n → ℂ := fun j => point (γ j)
    have hm' : Set.MapsTo f R S := by
      intro j hj
      obtain ⟨hu1, hu2⟩ := (mem_filter.mp hj).2
      exact hs _ (by linarith) (by linarith) (central j).2
    apply le_trans _ hB
    apply Nat.cast_le.mpr
    change R.card ≤ _
    rw [card_eq_sum_card_fiberwise hm']
    apply sum_le_sum
    intro z _
    by_cases hn : (R.filter (fun j => f j = z)).Nonempty
    · obtain ⟨j, hj⟩ := hn
      have hz' := (mem_filter.mp hj).2
      have he : ((univ : Finset (Fin n)).filter (fun i => γ i = γ j)).card = order z := by
        rw [hm, ite_eq_left (central j).1, ← hz']
      rw [← he]
      apply card_le_card
      intro k hk
      have hjk : point (γ k) = point (γ j) := (mem_filter.mp hk).2.trans hz'.symm
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [point] using congrArg Complex.im hjk
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _
  refine ⟨fun i => (central i).1, hu, ?_⟩
  have htotal : (n : ℝ) ≤ ((K : ℝ) + 1) * (50 * Real.log T) := by
    have h := blocks γ _ hu T (K + 1)
    push_cast at h
    have hi (i : Fin n) : T ≤ γ i ∧ γ i < T + ((K : ℝ) + 1) :=
      ⟨(central i).1.1, by linarith [(central i).1.2]⟩
    simpa only [ite_eq_left (hi _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  nlinarith only [htotal, hk1R, hl0]

/-! ### Section 2: Mean-square bound on V -/

private lemma norm_U_sq {n : ℕ} (γ : Fin n → ℝ) (y : ℝ) :
    ‖U γ y‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Real.cos (y * (γ i - γ j)) := by
  have hmul : (U γ y * starRingEnd ℂ (U γ y)).re = ‖U γ y‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← hmul]
  unfold U
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← e_neg, ← e_add, show y * γ i + -(y * γ j) = y * (γ i - γ j) by ring, e_re]

private lemma tent_sin_integral (d : ℝ) :
    ∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |x| / (2 * Real.pi)) * Real.sin (x * d) = 0 := by
  have h1 : ∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |x| / (2 * Real.pi)) * Real.sin (x * d) =
      ∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |(-x)| / (2 * Real.pi)) * Real.sin ((-x) * d) := by
    have hc := intervalIntegral.integral_comp_neg (a := -2 * Real.pi) (b := 2 * Real.pi)
      (f := fun x => (1 - |x| / (2 * Real.pi)) * Real.sin (x * d))
    rw [show -(2 * Real.pi) = -2 * Real.pi by ring, show -(-2 * Real.pi) = 2 * Real.pi by ring] at hc
    exact hc.symm
  have h2 : ∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |(-x)| / (2 * Real.pi)) * Real.sin ((-x) * d) =
      - ∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |x| / (2 * Real.pi)) * Real.sin (x * d) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [abs_neg, neg_mul, Real.sin_neg]
  linarith

private lemma tent_cos_integral (d : ℝ) :
    ∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |x| / (2 * Real.pi)) * Real.cos (x * d) =
      2 * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) * Real.cos (x * d) := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    ((by fun_prop : Continuous fun x : ℝ => (1 - |x| / (2 * Real.pi)) * Real.cos (x * d)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => (1 - |x| / (2 * Real.pi)) * Real.cos (x * d)).intervalIntegrable _ _)]
  have hleft : ∫ x in (-2 * Real.pi)..0, (1 - |x| / (2 * Real.pi)) * Real.cos (x * d) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) * Real.cos (x * d) := by
    have hcon : ∫ x in (-2 * Real.pi)..0, (1 - |x| / (2 * Real.pi)) * Real.cos (x * d) =
        ∫ x in (-2 * Real.pi)..0, (1 - |(-x)| / (2 * Real.pi)) * Real.cos ((-x) * d) :=
      intervalIntegral.integral_congr fun x _ => by simp [abs_neg, neg_mul, Real.cos_neg]
    have hc := intervalIntegral.integral_comp_neg (a := -2 * Real.pi) (b := 0)
      (f := fun x => (1 - |x| / (2 * Real.pi)) * Real.cos (x * d))
    rw [neg_zero, show -(-2 * Real.pi) = 2 * Real.pi by ring] at hc
    rw [hcon, hc]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hp] at hx
    rw [abs_of_nonneg hx.1]
  have hright : ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - |x| / (2 * Real.pi)) * Real.cos (x * d) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) * Real.cos (x * d) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hp] at hx
    rw [abs_of_nonneg hx.1]
  rw [hleft, hright]
  ring

private lemma tent_cos_eval (d : ℝ) :
    |∫ x in (-2 * Real.pi)..(2 * Real.pi), (1 - |x| / (2 * Real.pi)) * Real.cos (x * d)| ≤
      4 * Real.pi / (1 + d ^ 2) := by
  rw [tent_cos_integral]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hbase : |2 * ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) * Real.cos (x * d)| ≤
      2 * Real.pi := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : |∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) * Real.cos (x * d)| ≤
        ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hpi.le).trans ?_
      refine intervalIntegral.integral_mono_on hpi.le
        ((by fun_prop : Continuous fun x => ‖(1 - x / (2 * Real.pi)) * Real.cos (x * d)‖).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => 1 - x / (2 * Real.pi)).intervalIntegrable _ _) fun x hx => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : 0 ≤ 1 - x / (2 * Real.pi) := by
        rw [sub_nonneg, div_le_one hpi]
        exact hx.2
      rw [abs_of_nonneg h1]
      exact mul_le_of_le_one_right h1 (Real.abs_cos_le_one _)
    have hint0 : ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) = Real.pi := by
      let F : ℝ → ℝ := fun x => x - x ^ 2 / (4 * Real.pi)
      have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt F (1 - x / (2 * Real.pi)) x := by
        intro x _
        convert ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const (4 * Real.pi))) using 1
        field_simp [Real.pi_ne_zero]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x => 1 - x / (2 * Real.pi)).intervalIntegrable _ _)]
      dsimp [F]
      field_simp [Real.pi_ne_zero]
      ring
    linarith [hint0]
  by_cases hd : |d| ≤ 1
  · refine hbase.trans ?_
    have hd2 : 1 + d ^ 2 ≤ 2 := by
      have : d ^ 2 ≤ 1 := by
        have := abs_le.mp hd
        nlinarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  · have hd' : 1 < |d| := not_le.mp hd
    have hd0 : d ≠ 0 := by
      intro h
      subst h
      norm_num at hd'
    let F : ℝ → ℝ := fun x =>
      (1 - x / (2 * Real.pi)) * Real.sin (x * d) / d - Real.cos (x * d) / (2 * Real.pi * d ^ 2)
    have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt F ((1 - x / (2 * Real.pi)) * Real.cos (x * d)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => 1 - t / (2 * Real.pi)) (-(1 / (2 * Real.pi))) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).div_const (2 * Real.pi)) using 1
        ring
      have h2 : HasDerivAt (fun t => Real.sin (t * d)) (Real.cos (x * d) * d) x := by
        convert ((hasDerivAt_id' x).mul_const d).sin using 1
        ring
      have h3 : HasDerivAt (fun t => Real.cos (t * d)) (-Real.sin (x * d) * d) x := by
        convert ((hasDerivAt_id' x).mul_const d).cos using 1
        ring
      convert (((h1.mul h2).div_const d).sub (h3.div_const (2 * Real.pi * d ^ 2))) using 1
      field_simp [Real.pi_ne_zero, hd0]
      ring
    have heval : ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - x / (2 * Real.pi)) * Real.cos (x * d) =
        (1 - Real.cos (2 * Real.pi * d)) / (2 * Real.pi * d ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x => (1 - x / (2 * Real.pi)) * Real.cos (x * d)).intervalIntegrable _ _)]
      dsimp [F]
      simp only [zero_div, sub_zero, zero_mul, Real.sin_zero, Real.cos_zero]
      field_simp [Real.pi_ne_zero, hd0]
      ring
    rw [heval]
    have hnum : 0 ≤ 1 - Real.cos (2 * Real.pi * d) := sub_nonneg.mpr (Real.cos_le_one _)
    have hnum2 : 1 - Real.cos (2 * Real.pi * d) ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi * d)]
    have hval : 2 * ((1 - Real.cos (2 * Real.pi * d)) / (2 * Real.pi * d ^ 2)) =
        (1 - Real.cos (2 * Real.pi * d)) / (Real.pi * d ^ 2) := by
      field_simp [Real.pi_ne_zero, hd0]
    rw [hval, abs_of_nonneg (div_nonneg hnum (by positivity))]
    have hsq : 1 + d ^ 2 ≤ 2 * d ^ 2 := by
      nlinarith [sq_abs d, hd']
    have h24 : 2 / (Real.pi * d ^ 2) = 4 / (Real.pi * (2 * d ^ 2)) := by
      field_simp [Real.pi_ne_zero, hd0]
      ring
    calc (1 - Real.cos (2 * Real.pi * d)) / (Real.pi * d ^ 2)
        ≤ 2 / (Real.pi * d ^ 2) := div_le_div_of_nonneg_right hnum2 (by positivity)
      _ = 4 / (Real.pi * (2 * d ^ 2)) := h24
      _ ≤ 4 / (Real.pi * (1 + d ^ 2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)
      _ ≤ 4 * Real.pi / (1 + d ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpi2 : 1 ≤ Real.pi * Real.pi := by nlinarith [Real.pi_gt_three]
          nlinarith [sq_nonneg d, mul_le_mul_of_nonneg_right hpi2 (by positivity : (0 : ℝ) ≤ 4 * (1 + d ^ 2))]

private lemma inv_one_add_sq_sum_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 3 := by
  have h1 (k : ℕ) (hk : 1 ≤ k) :
      (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [show 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) * ((k : ℝ) + 1)) by
      field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htel (N : ℕ) : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  rcases M with _ | M
  · norm_num
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      div_one]
    have hsub : ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.range M, 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      convert h1 (k + 1) (by omega) using 2 <;> (push_cast; ring)
    rw [← Finset.mul_sum, htel] at hsub
    have hpos : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

private lemma sr3_V_bound {T : ℝ} (ht : 10 ≤ T) {n : ℕ} (γ : Fin n → ℝ)
    (hγ1 : ∀ i : Fin n, T ≤ γ i ∧ γ i ≤ T + (⌊Real.sqrt T⌋₊ : ℝ))
    (hγ2 : ∀ u : ℝ, ((Finset.univ.filter (fun i : Fin n => u ≤ γ i ∧ γ i < u + 1)).card : ℝ) ≤ 50 * Real.log T)
    (hn : (n : ℝ) ≤ 100 * ((⌊Real.sqrt T⌋₊ : ℝ) * Real.log T))
    (r : ℤ) (L : ℝ) :
    V γ r L ≤ 180000 * ((⌊Real.sqrt T⌋₊ : ℝ) * Real.log T) * Real.log T := by
  let K := ⌊Real.sqrt T⌋₊
  let s := L + 2 * Real.pi * (r : ℝ)
  have hcU := continuous_U γ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_main : ∫ x in Set.Icc (-Real.pi) Real.pi, ‖U γ (s + x)‖ ^ 2 ≤
      2 * ∫ x in Set.Icc (-2 * Real.pi) (2 * Real.pi), (1 - |x| / (2 * Real.pi)) * ‖U γ (s + x)‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have hsub : Set.Icc (-Real.pi) Real.pi ⊆ Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    have hint1 : IntegrableOn (fun x => ‖U γ (s + x)‖ ^ 2) (Set.Icc (-Real.pi) Real.pi) :=
      (by fun_prop : Continuous fun x => ‖U γ (s + x)‖ ^ 2).continuousOn.integrableOn_Icc
    have hint2 : IntegrableOn (fun x => 2 * ((1 - |x| / (2 * Real.pi)) * ‖U γ (s + x)‖ ^ 2))
        (Set.Icc (-2 * Real.pi) (2 * Real.pi)) :=
      (by fun_prop : Continuous fun x => 2 * ((1 - |x| / (2 * Real.pi)) * ‖U γ (s + x)‖ ^ 2)).continuousOn.integrableOn_Icc
    refine le_trans (MeasureTheory.setIntegral_mono_on hint1 (hint2.mono_set hsub) measurableSet_Icc ?_)
      (MeasureTheory.setIntegral_mono_set hint2 ?_ (ae_of_all _ fun _ h => hsub h))
    · intro x hx
      have habs : |x| ≤ Real.pi := abs_le.mpr hx
      have hhalf : 1 / 2 ≤ 1 - |x| / (2 * Real.pi) := by
        have : |x| / (2 * Real.pi) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      nlinarith [sq_nonneg ‖U γ (s + x)‖]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have habs : |x| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hnn : 0 ≤ 1 - |x| / (2 * Real.pi) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact habs
      positivity
  have hint_eval : ∫ x in Set.Icc (-2 * Real.pi) (2 * Real.pi),
        (1 - |x| / (2 * Real.pi)) * ‖U γ (s + x)‖ ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, 4 * Real.pi / (1 + (γ i - γ j) ^ 2) := by
    rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -2 * Real.pi ≤ 2 * Real.pi)]
    simp_rw [norm_U_sq, Finset.mul_sum]
    rw [interval_finset_sum]
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [interval_finset_sum]
      · refine Finset.sum_le_sum fun j _ => ?_
        have hcos : ∀ x : ℝ, (1 - |x| / (2 * Real.pi)) * Real.cos ((s + x) * (γ i - γ j)) =
            Real.cos (s * (γ i - γ j)) * ((1 - |x| / (2 * Real.pi)) * Real.cos (x * (γ i - γ j))) -
            Real.sin (s * (γ i - γ j)) * ((1 - |x| / (2 * Real.pi)) * Real.sin (x * (γ i - γ j))) := by
          intro x
          rw [add_mul, Real.cos_add]
          ring
        simp_rw [hcos]
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          tent_sin_integral, mul_zero, sub_zero]
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one _) (tent_cos_eval _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      · intro j _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro i _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hrow (i : Fin n) : ∑ j : Fin n, (1 : ℝ) / (1 + (γ i - γ j) ^ 2) ≤ 450 * Real.log T := by
    have hsplit (j : Fin n) : ⌊|γ i - γ j|⌋₊ ∈ Finset.range (K + 1) := by
      rw [Finset.mem_range, Nat.floor_lt (abs_nonneg _)]
      have hi := hγ1 i
      have hj := hγ1 j
      have : |γ i - γ j| ≤ (K : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      push_cast
      linarith
    have hrewrite : ∑ j : Fin n, (1 : ℝ) / (1 + (γ i - γ j) ^ 2) =
        ∑ k ∈ Finset.range (K + 1), ∑ j : Fin n,
          if ⌊|γ i - γ j|⌋₊ = k then (1 : ℝ) / (1 + (γ i - γ j) ^ 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (hsplit j)]
    rw [hrewrite]
    have hband (k : ℕ) : (∑ j : Fin n, if ⌊|γ i - γ j|⌋₊ = k then
        (1 : ℝ) / (1 + (γ i - γ j) ^ 2) else 0) ≤ (150 * Real.log T) / (1 + (k : ℝ) ^ 2) := by
      have h1 : ∀ j : Fin n, (if ⌊|γ i - γ j|⌋₊ = k then (1 : ℝ) / (1 + (γ i - γ j) ^ 2) else 0) ≤
          (if ⌊|γ i - γ j|⌋₊ = k then (1 : ℝ) else 0) / (1 + (k : ℝ) ^ 2) := by
        intro j
        split_ifs with hjk
        · have hk_le : (k : ℝ) ≤ |γ i - γ j| := by
            rw [← hjk]
            exact Nat.floor_le (abs_nonneg _)
          have hsq : (k : ℝ) ^ 2 ≤ (γ i - γ j) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        · simp
      refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcov : ∀ j : Fin n, (if ⌊|γ i - γ j|⌋₊ = k then (1 : ℝ) else 0) ≤
          (if γ i + (k : ℝ) ≤ γ j ∧ γ j < γ i + (k : ℝ) + 1 then (1 : ℝ) else 0) +
          (if γ i - ((k : ℝ) + 1) ≤ γ j ∧ γ j < γ i - ((k : ℝ) + 1) + 2 then (1 : ℝ) else 0) := by
        intro j
        by_cases hjk : ⌊|γ i - γ j|⌋₊ = k
        · rw [ite_eq_left hjk]
          have hk1 : (k : ℝ) ≤ |γ i - γ j| := hjk ▸ Nat.floor_le (abs_nonneg _)
          have hk2 : |γ i - γ j| < (k : ℝ) + 1 := hjk ▸ Nat.lt_floor_add_one _
          rcases le_or_gt (γ i) (γ j) with hle | hgt
          · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hk1 hk2
            rw [ite_eq_left (show γ i + (k : ℝ) ≤ γ j ∧ γ j < γ i + (k : ℝ) + 1 by constructor <;> linarith)]
            exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hk1 hk2
            rw [ite_eq_left (show γ i - ((k : ℝ) + 1) ≤ γ j ∧ γ j < γ i - ((k : ℝ) + 1) + 2 by
              constructor <;> linarith)]
            exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
        · rw [ite_eq_right hjk]
          positivity
      refine (Finset.sum_le_sum fun j _ => hcov j).trans ?_
      rw [Finset.sum_add_distrib]
      have hb1 := blocks γ _ hγ2 (γ i + (k : ℝ)) 1
      have hb2 := blocks γ _ hγ2 (γ i - ((k : ℝ) + 1)) 2
      push_cast at hb1 hb2
      linarith
    refine (Finset.sum_le_sum fun k _ => hband k).trans ?_
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hsum := inv_one_add_sq_sum_le (K + 1)
    simp_rw [one_div] at hsum
    nlinarith
  have hV : V γ r L ≤ 4 * ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) / (1 + (γ i - γ j) ^ 2) := by
    unfold V
    rw [div_le_iff₀ (by positivity)]
    refine hint_main.trans ?_
    refine (mul_le_mul_of_nonneg_left hint_eval (by norm_num)).trans_eq ?_
    have halg : ∑ i : Fin n, ∑ j : Fin n, 4 * Real.pi / (1 + (γ i - γ j) ^ 2) =
        4 * Real.pi * ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) / (1 + (γ i - γ j) ^ 2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [halg]
    ring
  refine hV.trans ?_
  have hdouble : ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) / (1 + (γ i - γ j) ^ 2) ≤ (n : ℝ) * (450 * Real.log T) := by
    refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hl0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  nlinarith only [hdouble, hn, hl0]

/-! ### Section 3: Fourier transform of g and inversion -/

private lemma g_cont : Continuous g := by
  apply continuous_if_le (continuous_id.abs) continuous_const (by fun_prop) continuousOn_const
  intro t ht
  change |t| = 1 at ht
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ht with rfl | rfl <;>
    simp [Real.cos_pi_div_two, neg_div]

private lemma gC_cont : Continuous gC := Complex.continuous_ofReal.comp g_cont

private lemma gC_int : Integrable gC := by
  have hcompact : HasCompactSupport gC :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun x hx => by
      by_contra hmem
      apply hx
      have hnot : ¬ |x| ≤ 1 := fun h => hmem (abs_le.mp h)
      simp [gC, g, hnot]
  exact gC_cont.integrable_of_hasCompactSupport hcompact

private lemma ghat_cont : Continuous (𝓕 gC) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner gC_int

private lemma ghat_eq_interval (ξ : ℝ) :
    𝓕 gC ξ = ∫ x in (-1 : ℝ)..1, ((Real.cos (Real.pi * x / 2) ^ 2 : ℝ) : ℂ) * e (-2 * Real.pi * ξ * x) := by
  rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · have hx' : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    rw [Set.indicator_of_mem hx, smul_eq_mul, mul_comm]
    simp only [gC, g, ite_eq_left hx', e]
    congr 2
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx]
    rcases eq_or_ne x (-1) with rfl | hne
    · simp [gC, g, Real.cos_pi_div_two, neg_div]
    · have hnot : ¬ |x| ≤ 1 := fun h => by
        have h' := abs_le.mp h
        exact hx ⟨lt_of_le_of_ne h'.1 hne.symm, h'.2⟩
      simp [gC, g, hnot]

private def g0 (x : ℝ) : ℝ := (Real.cos (Real.pi * x / 2)) ^ 2
private def g1 (x : ℝ) : ℝ := -(Real.pi / 2) * Real.sin (Real.pi * x)
private def g2 (x : ℝ) : ℝ := -(Real.pi ^ 2 / 2) * Real.cos (Real.pi * x)
private def g3 (x : ℝ) : ℝ := (Real.pi ^ 3 / 2) * Real.sin (Real.pi * x)

private lemma dg0 (x : ℝ) : HasDerivAt g0 (g1 x) x := by
  unfold g0 g1
  have hmul : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) x := by
    convert (hasDerivAt_id' x).const_mul (Real.pi / 2) using 1
    · ext t; ring
    · ring
  convert (hmul.cos.pow 2) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show Real.sin (Real.pi * x) = Real.sin (2 * (Real.pi * x / 2)) by congr 1; ring,
    Real.sin_two_mul]
  ring

private lemma dg1 (x : ℝ) : HasDerivAt g1 (g2 x) x := by
  unfold g1 g2
  have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  convert (hmul.sin.const_mul (-(Real.pi / 2))) using 1
  ring

private lemma dg2 (x : ℝ) : HasDerivAt g2 (g3 x) x := by
  unfold g2 g3
  have hmul : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  convert (hmul.cos.const_mul (-(Real.pi ^ 2 / 2))) using 1
  ring

private lemma ibp_unit (ξ : ℝ) (u v : ℝ → ℝ) (du : ∀ x, HasDerivAt u (v x) x) (cv : Continuous v) :
    (∫ x in (-1 : ℝ)..1, (u x : ℂ) * e (-2 * Real.pi * ξ * x)) * (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) =
      (u 1 : ℂ) * e (-2 * Real.pi * ξ * 1) - (u (-1) : ℂ) * e (-2 * Real.pi * ξ * (-1)) -
        ∫ x in (-1 : ℝ)..1, (v x : ℂ) * e (-2 * Real.pi * ξ * x) := by
  have dp (x : ℝ) : HasDerivAt (fun t : ℝ => e (-2 * Real.pi * ξ * t))
      (e (-2 * Real.pi * ξ * x) * (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))) x := by
    have h1 : HasDerivAt (fun t : ℝ => (-2 * Real.pi * ξ) * t) (-2 * Real.pi * ξ) x := by
      simpa using (hasDerivAt_id' x).const_mul (-2 * Real.pi * ξ)
    have h2 : HasDerivAt (fun t : ℝ => Complex.I * (((-2 * Real.pi * ξ * t : ℝ) : ℂ)))
        (Complex.I * (((-2 * Real.pi * ξ : ℝ) : ℂ))) x :=
      h1.ofReal_comp.const_mul Complex.I
    convert h2.cexp using 1
    · rfl
    · unfold e
      congr 1
      push_cast
      ring
  have cp : Continuous (fun t : ℝ => e (-2 * Real.pi * ξ * t)) :=
    continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  have hmul : (∫ x in (-1 : ℝ)..1, (u x : ℂ) * e (-2 * Real.pi * ξ * x)) *
      (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) =
      ∫ x in (-1 : ℝ)..1, (u x : ℂ) * (e (-2 * Real.pi * ξ * x) * (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hmul]
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ => (u x : ℂ)) (v := fun t : ℝ => e (-2 * Real.pi * ξ * t))
    (u' := fun x : ℝ => (v x : ℂ))
    (v' := fun x : ℝ => e (-2 * Real.pi * ξ * x) * (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)))
    (fun x _ => (du x).ofReal_comp) (fun x _ => dp x)
    ((Complex.continuous_ofReal.comp cv).intervalIntegrable _ _)
    ((cp.mul continuous_const).intervalIntegrable _ _)

private lemma ghat_bound (ξ : ℝ) : ‖𝓕 gC ξ‖ ≤ 42 / (1 + |ξ|) ^ 3 := by
  rw [ghat_eq_interval, le_div_iff₀ (by positivity)]
  by_cases hξ : |ξ| ≤ 1
  · have hnorm : ‖∫ x in (-1 : ℝ)..1, ((Real.cos (Real.pi * x / 2) ^ 2 : ℝ) : ℂ) * e (-2 * Real.pi * ξ * x)‖ ≤ 2 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
      · intro x _
        rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      · norm_num
    have hpow : (1 + |ξ|) ^ 3 ≤ 8 := by
      have : 1 + |ξ| ≤ 2 := by linarith
      calc (1 + |ξ|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ = 8 := by norm_num
    have hnn : 0 ≤ ‖∫ x in (-1 : ℝ)..1, ((Real.cos (Real.pi * x / 2) ^ 2 : ℝ) : ℂ) * e (-2 * Real.pi * ξ * x)‖ :=
      norm_nonneg _
    nlinarith only [hnorm, hpow, hnn]
  · have i0 := ibp_unit ξ g0 g1 dg0 (by unfold g1; fun_prop)
    have i1 := ibp_unit ξ g1 g2 dg1 (by unfold g2; fun_prop)
    have i2 := ibp_unit ξ g2 g3 dg2 (by unfold g3; fun_prop)
    have hend0 : g0 1 = 0 ∧ g0 (-1) = 0 ∧ g1 1 = 0 ∧ g1 (-1) = 0 := by
      simp [g0, g1, Real.cos_pi_div_two, Real.sin_pi, neg_div]
    let freq : ℂ := -Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)
    have hE : (∫ x in (-1 : ℝ)..1, (g0 x : ℂ) * e (-2 * Real.pi * ξ * x)) * freq ^ 3 =
        (g2 1 : ℂ) * e (-2 * Real.pi * ξ * 1) - (g2 (-1) : ℂ) * e (-2 * Real.pi * ξ * (-1)) -
          ∫ x in (-1 : ℝ)..1, (g3 x : ℂ) * e (-2 * Real.pi * ξ * x) := by
      have hp3 : (∫ x in (-1 : ℝ)..1, (g0 x : ℂ) * e (-2 * Real.pi * ξ * x)) * freq ^ 3 =
          ((∫ x in (-1 : ℝ)..1, (g0 x : ℂ) * e (-2 * Real.pi * ξ * x)) * freq) * freq * freq := by ring
      rw [hp3, i0, hend0.1, hend0.2.1, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, zero_sub,
        neg_mul, i1, hend0.2.2.1, hend0.2.2.2, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero,
        zero_sub, neg_neg, i2]
    have hfreq : 1 + |ξ| ≤ ‖freq‖ := by
      simp only [freq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_gt_three, not_le.mp hξ]
    have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_lb : 0 < Real.pi := Real.pi_pos
    have hb2 (x : ℝ) : |g2 x| ≤ 5 := by
      dsimp [g2]
      rw [abs_mul, abs_of_neg (neg_lt_zero.mpr (by positivity)), neg_neg]
      have hcos : |Real.cos (Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
      have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
      calc (Real.pi ^ 2 / 2) * |Real.cos (Real.pi * x)| ≤ (10 / 2) * 1 := by gcongr
        _ = 5 := by norm_num
    have hb3 (x : ℝ) : |g3 x| ≤ 16 := by
      dsimp [g3]
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 3 / 2)]
      have hsin : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
      have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
      have hpi3 : Real.pi ^ 3 ≤ 32 := by nlinarith
      calc (Real.pi ^ 3 / 2) * |Real.sin (Real.pi * x)| ≤ (32 / 2) * 1 := by gcongr
        _ = 16 := by norm_num
    have hint3 : ‖∫ x in (-1 : ℝ)..1, (g3 x : ℂ) * e (-2 * Real.pi * ξ * x)‖ ≤ 32 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16) ?_).trans ?_
      · intro x _
        rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hb3 x
      · norm_num
    have hmain : ‖(∫ x in (-1 : ℝ)..1, (g0 x : ℂ) * e (-2 * Real.pi * ξ * x)) * freq ^ 3‖ ≤ 42 := by
      rw [hE]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hint3).trans ?_)
      simp only [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith [hb2 1, hb2 (-1)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfreq 3) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← norm_mul]
    exact hmain

private lemma inv_one_add_abs_cube_le_sq (ξ : ℝ) :
    1 / (1 + |ξ|) ^ 3 ≤ (1 + ξ ^ 2)⁻¹ := by
  rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
  have h1 : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by
    nlinarith [sq_abs ξ, abs_nonneg ξ]
  have h2 : 1 ≤ 1 + |ξ| := le_add_of_nonneg_right (abs_nonneg ξ)
  calc 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := h1
    _ = (1 + |ξ|) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (1 + |ξ|) ^ 2 * (1 + |ξ|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + |ξ|) ^ 3 := by ring

private lemma ghat_int : Integrable (𝓕 gC) := by
  refine (integrable_inv_one_add_sq.const_mul (42 : ℝ)).mono' ghat_cont.aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  calc ‖𝓕 gC ξ‖ ≤ 42 / (1 + |ξ|) ^ 3 := ghat_bound ξ
    _ = (42 : ℝ) * (1 / (1 + |ξ|) ^ 3) := by ring
    _ ≤ (42 : ℝ) * (1 + ξ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_one_add_abs_cube_le_sq ξ) (by norm_num)

private lemma gC_fourier_inversion (y : ℝ) :
    gC y = ∫ ξ : ℝ, e (2 * Real.pi * y * ξ) * 𝓕 gC ξ := by
  have hinv := congr_fun (gC_cont.fourierInv_fourier_eq gC_int ghat_int) y
  rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 1
  unfold e
  congr 1
  push_cast
  ring

/-! ### Section 4: Parseval formula for b and B -/

private lemma b_parseval (r : ℤ) (d : ℝ) :
    b r d = ∫ ξ : ℝ, 𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) * e (2 * Real.pi * (2 * ξ - (r : ℝ)) * d) := by
  unfold b
  have hsub : ∀ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ) * e (-2 * Real.pi * (r : ℝ) * x) =
      ∫ ξ : ℝ, 𝓕 gC ξ * gC (x - d) * e (2 * Real.pi * (x + d) * ξ - 2 * Real.pi * (r : ℝ) * x) := by
    intro x
    rw [Complex.ofReal_mul]
    change gC (x + d) * gC (x - d) * e (-2 * Real.pi * (r : ℝ) * x) = _
    rw [mul_assoc, gC_fourier_inversion (x + d), ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [show 2 * Real.pi * (x + d) * ξ - 2 * Real.pi * (r : ℝ) * x =
      2 * Real.pi * (x + d) * ξ + (-2 * Real.pi * (r : ℝ) * x) by ring, e_add]
    ring
  simp_rw [hsub]
  have hprod : Integrable (Function.uncurry fun x ξ : ℝ =>
      𝓕 gC ξ * gC (x - d) * e (2 * Real.pi * (x + d) * ξ - 2 * Real.pi * (r : ℝ) * x))
      (volume.prod volume) := by
    have hg_shift : Integrable (fun x : ℝ => gC (x - d)) := gC_int.comp_sub_right d
    have hcont : Continuous (fun p : ℝ × ℝ =>
        𝓕 gC p.2 * gC (p.1 - d) * e (2 * Real.pi * (p.1 + d) * p.2 - 2 * Real.pi * (r : ℝ) * p.1)) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => 𝓕 gC p.2) := ghat_cont.comp continuous_snd
      have hc2 : Continuous (fun p : ℝ × ℝ => gC (p.1 - d)) := gC_cont.comp (continuous_fst.sub continuous_const)
      have hc3 : Continuous (fun p : ℝ × ℝ => e (2 * Real.pi * (p.1 + d) * p.2 - 2 * Real.pi * (r : ℝ) * p.1)) := by
        unfold e
        fun_prop
      exact (hc1.mul hc2).mul hc3
    refine (hg_shift.norm.mul_prod ghat_int.norm).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, norm_mul, e_norm, mul_one, mul_comm ‖𝓕 gC p.2‖ ‖gC (p.1 - d)‖, le_refl]
  rw [MeasureTheory.integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  have hinner : ∫ x : ℝ, 𝓕 gC ξ * gC (x - d) * e (2 * Real.pi * (x + d) * ξ - 2 * Real.pi * (r : ℝ) * x) =
      𝓕 gC ξ * (e (2 * Real.pi * (2 * ξ - (r : ℝ)) * d) *
        ∫ y : ℝ, gC y * e (-2 * Real.pi * ((r : ℝ) - ξ) * y)) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    congr 1
    rw [← MeasureTheory.integral_add_right_eq_self _ d]
    have hshift : ∀ y : ℝ, gC (y + d - d) * e (2 * Real.pi * (y + d + d) * ξ - 2 * Real.pi * (r : ℝ) * (y + d)) =
        e (2 * Real.pi * (2 * ξ - (r : ℝ)) * d) * (gC y * e (-2 * Real.pi * ((r : ℝ) - ξ) * y)) := by
      intro y
      have hexp : 2 * Real.pi * (y + d + d) * ξ - 2 * Real.pi * (r : ℝ) * (y + d) =
          2 * Real.pi * (2 * ξ - (r : ℝ)) * d + (-2 * Real.pi * ((r : ℝ) - ξ) * y) := by ring
      rw [add_sub_cancel_right, hexp, e_add]
      ring
    have hcon : (∫ x : ℝ, gC (x + d - d) * e (2 * (Real.pi * ((x + d + d) * ξ)) - 2 * (Real.pi * ((r : ℝ) * (x + d))))) =
        ∫ y : ℝ, e (2 * (Real.pi * ((2 * ξ - (r : ℝ)) * d))) * (gC y * e (-2 * (Real.pi * (((r : ℝ) - ξ) * y)))) :=
      integral_congr_ae (ae_of_all _ fun y => by simpa only [mul_assoc] using hshift y)
    rw [hcon, integral_const_mul]
  have hft_val : 𝓕 gC ((r : ℝ) - ξ) = ∫ y : ℝ, gC y * e (-2 * Real.pi * ((r : ℝ) - ξ) * y) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1
    unfold e
    congr 1
    push_cast
    ring
  rw [hinner, ← hft_val]
  ring

private lemma b_zero_of_far (r : ℤ) {d : ℝ} (hd : 1 < |d|) : b r d = 0 := by
  have h0 : ∀ x : ℝ, ((g (x + d) * g (x - d) : ℝ) : ℂ) * e (-2 * Real.pi * (r : ℝ) * x) = 0 := by
    intro x
    have hsum : 2 < |x + d| + |x - d| := by
      have : 2 * |d| ≤ |x + d| + |x - d| := by
        rw [show 2 * |d| = |2 * d| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
        rw [show 2 * d = (x + d) - (x - d) by ring]
        exact abs_sub _ _
      linarith
    have hfar : ¬ |x + d| ≤ 1 ∨ ¬ |x - d| ≤ 1 := by
      by_contra! h
      linarith
    rcases hfar with h | h <;> simp [g, h]
  unfold b
  simp_rw [h0]
  exact integral_zero ℝ ℂ

private lemma b_diag_bound (r : ℤ) : ‖b r 0‖ ≤ 100000 / (1 + |(r : ℝ)|) ^ 3 := by
  rw [b_parseval]
  have hbound : ∀ ξ : ℝ, ‖𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) * e (2 * Real.pi * (2 * ξ - (r : ℝ)) * 0)‖ ≤
      (42 ^ 2 * 8 / (1 + |(r : ℝ)|) ^ 3) * ((1 + ξ ^ 2)⁻¹ + (1 + ((r : ℝ) - ξ) ^ 2)⁻¹) := by
    intro ξ
    rw [norm_mul, norm_mul, e_norm, mul_one]
    have h1 := ghat_bound ξ
    have h2 := ghat_bound ((r : ℝ) - ξ)
    have htri : (1 + |(r : ℝ)|) / 2 ≤ 1 + |ξ| ∨ (1 + |(r : ℝ)|) / 2 ≤ 1 + |(r : ℝ) - ξ| := by
      have : |(r : ℝ)| ≤ |ξ| + |(r : ℝ) - ξ| := by
        simpa using abs_add_le ξ ((r : ℝ) - ξ)
      by_cases hc : |ξ| ≥ |(r : ℝ)| / 2
      · left; linarith
      · right; linarith
    have hc1 : (1 + |(r : ℝ)|) ^ 3 / 8 ≤ (1 + |ξ|) ^ 3 ∨
        (1 + |(r : ℝ)|) ^ 3 / 8 ≤ (1 + |(r : ℝ) - ξ|) ^ 3 := by
      rcases htri with h | h
      · left; exact (pow_le_pow_left₀ (by positivity) h 3).trans_eq' (by ring)
      · right; exact (pow_le_pow_left₀ (by positivity) h 3).trans_eq' (by ring)
    have hprod : 1 / ((1 + |ξ|) ^ 3 * (1 + |(r : ℝ) - ξ|) ^ 3) ≤
        (8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3 + 1 / (1 + |(r : ℝ) - ξ|) ^ 3) := by
      rcases hc1 with h | h
      · have hinv : 1 / (1 + |ξ|) ^ 3 ≤ 8 / (1 + |(r : ℝ)|) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc 1 / ((1 + |ξ|) ^ 3 * (1 + |(r : ℝ) - ξ|) ^ 3)
            = (1 / (1 + |ξ|) ^ 3) * (1 / (1 + |(r : ℝ) - ξ|) ^ 3) := by field_simp
          _ ≤ (8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |(r : ℝ) - ξ|) ^ 3) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ ≤ (8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3 + 1 / (1 + |(r : ℝ) - ξ|) ^ 3) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
      · have hinv : 1 / (1 + |(r : ℝ) - ξ|) ^ 3 ≤ 8 / (1 + |(r : ℝ)|) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc 1 / ((1 + |ξ|) ^ 3 * (1 + |(r : ℝ) - ξ|) ^ 3)
            = (1 / (1 + |(r : ℝ) - ξ|) ^ 3) * (1 / (1 + |ξ|) ^ 3) := by field_simp
          _ ≤ (8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ ≤ (8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3 + 1 / (1 + |(r : ℝ) - ξ|) ^ 3) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    calc ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖
        ≤ (42 / (1 + |ξ|) ^ 3) * (42 / (1 + |(r : ℝ) - ξ|) ^ 3) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 42 ^ 2 * (1 / ((1 + |ξ|) ^ 3 * (1 + |(r : ℝ) - ξ|) ^ 3)) := by field_simp
      _ ≤ 42 ^ 2 * ((8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3 + 1 / (1 + |(r : ℝ) - ξ|) ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (42 ^ 2 * 8 / (1 + |(r : ℝ)|) ^ 3) * ((1 + ξ ^ 2)⁻¹ + (1 + ((r : ℝ) - ξ) ^ 2)⁻¹) := by
          rw [show 42 ^ 2 * ((8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3 + 1 / (1 + |(r : ℝ) - ξ|) ^ 3)) =
            (42 ^ 2 * 8 / (1 + |(r : ℝ)|) ^ 3) * (1 / (1 + |ξ|) ^ 3 + 1 / (1 + |(r : ℝ) - ξ|) ^ 3) by ring]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (inv_one_add_abs_cube_le_sq _) (inv_one_add_abs_cube_le_sq _)) (by positivity)
  have hint_rhs : Integrable (fun ξ : ℝ =>
      (42 ^ 2 * 8 / (1 + |(r : ℝ)|) ^ 3) * ((1 + ξ ^ 2)⁻¹ + (1 + ((r : ℝ) - ξ) ^ 2)⁻¹)) :=
    (integrable_inv_one_add_sq.add (integrable_inv_one_add_sq.comp_sub_left (r : ℝ))).const_mul _
  refine (norm_integral_le_of_norm_le hint_rhs (ae_of_all _ hbound)).trans ?_
  have hsub_int : ∫ x : ℝ, (1 + ((r : ℝ) - x) ^ 2)⁻¹ = ∫ x : ℝ, (1 + x ^ 2)⁻¹ :=
    MeasureTheory.integral_sub_left_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) volume (r : ℝ)
  rw [integral_const_mul, integral_add integrable_inv_one_add_sq (integrable_inv_one_add_sq.comp_sub_left (r : ℝ)),
    hsub_int, integral_univ_inv_one_add_sq]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hconst : (42 ^ 2 * 8 : ℝ) * (Real.pi + Real.pi) ≤ 100000 := by nlinarith
  calc (42 ^ 2 * 8 / (1 + |(r : ℝ)|) ^ 3) * (Real.pi + Real.pi)
      = ((42 ^ 2 * 8 : ℝ) * (Real.pi + Real.pi)) / (1 + |(r : ℝ)|) ^ 3 := by ring
    _ ≤ 100000 / (1 + |(r : ℝ)|) ^ 3 := div_le_div_of_nonneg_right hconst (by positivity)

private lemma B_bound_parseval {n : ℕ} (T : ℝ) (γ : Fin n → ℝ) (r : ℤ) (L : ℝ) :
    ‖B T γ r L‖ ≤ (n : ℝ) * ‖b r 0‖ +
      ∫ ξ : ℝ, ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ *
        ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖ := by
  let diag : ℂ := ∑ i : Fin n, b r 0 * e (L * (2 * γ i) + 2 * Real.pi * (r : ℝ) * (γ i - T - 1 / 2))
  have hdiag : ‖diag‖ ≤ (n : ℝ) * ‖b r 0‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin n => ‖b r 0‖) fun i _ => ?_).trans ?_
    · rw [norm_mul, e_norm, mul_one]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : B T γ r L + diag =
      ∑ i : Fin n, ∑ j : Fin n,
        b r ((γ i - γ j) / 2) * e (L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2)) := by
    unfold B diag
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let f : Fin n → ℂ := fun j =>
      b r ((γ i - γ j) / 2) * e (L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2))
    let g_if : Fin n → ℂ := fun j => if i ≠ j ∧ |γ i - γ j| ≤ 2 then f j else 0
    have hdiag_i : b r 0 * e (L * (2 * γ i) + 2 * Real.pi * (r : ℝ) * (γ i - T - 1 / 2)) = f i := by
      dsimp [f]
      congr 2 <;> ring
    change (∑ j ∈ (Finset.univ : Finset (Fin n)), g_if j) +
        b r 0 * e (L * (2 * γ i) + 2 * Real.pi * (r : ℝ) * (γ i - T - 1 / 2)) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)), f j
    rw [hdiag_i, ← Finset.add_sum_erase Finset.univ g_if (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
    have hg0 : g_if i = 0 := by simp [g_if]
    rw [hg0, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    dsimp [g_if]
    by_cases hle : |γ i - γ j| ≤ 2
    · rw [ite_eq_left ⟨hij, hle⟩]
    · rw [ite_eq_right (fun h => hle h.2)]
      have hfar : 1 < |(γ i - γ j) / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [not_le.mp hle]
      dsimp [f]
      rw [b_zero_of_far r hfar, zero_mul]
  have hint_ij (i j : Fin n) : Integrable (fun ξ : ℝ =>
      𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) *
        e (2 * Real.pi * (2 * ξ - (r : ℝ)) * ((γ i - γ j) / 2) +
          L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2))) := by
    refine (ghat_int.norm.const_mul (42 : ℝ)).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fun ξ : ℝ => 𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) *
          e (2 * Real.pi * (2 * ξ - (r : ℝ)) * ((γ i - γ j) / 2) +
            L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2))) := by
        have h1 : Continuous (fun ξ : ℝ => 𝓕 gC ξ) := ghat_cont
        have h2 : Continuous (fun ξ : ℝ => 𝓕 gC ((r : ℝ) - ξ)) := ghat_cont.comp (continuous_const.sub continuous_id)
        have h3 : Continuous (fun ξ : ℝ => e (2 * Real.pi * (2 * ξ - (r : ℝ)) * ((γ i - γ j) / 2) +
            L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2))) := by
          unfold e; fun_prop
        exact (h1.mul h2).mul h3
      exact hc.aestronglyMeasurable
    · rw [norm_mul, norm_mul, e_norm, mul_one]
      have hb : ‖𝓕 gC ((r : ℝ) - ξ)‖ ≤ 42 := (ghat_bound _).trans
        (div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
      calc ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ ≤ ‖𝓕 gC ξ‖ * 42 :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = 42 * ‖𝓕 gC ξ‖ := mul_comm _ _
  have hB_int : B T γ r L + diag = e (-2 * Real.pi * (r : ℝ) * (T + 1 / 2)) *
      ∫ ξ : ℝ, 𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) * U γ (L + 2 * Real.pi * ξ) * U γ (L + 2 * Real.pi * ((r : ℝ) - ξ)) := by
    rw [hsum_eq]
    simp_rw [b_parseval]
    have hterm (i j : Fin n) :
        (∫ ξ : ℝ, 𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) * e (2 * Real.pi * (2 * ξ - (r : ℝ)) * ((γ i - γ j) / 2))) *
          e (L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2)) =
        ∫ ξ : ℝ, 𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) *
          e (2 * Real.pi * (2 * ξ - (r : ℝ)) * ((γ i - γ j) / 2) +
            L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2)) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [mul_assoc, ← e_add]
      congr 2
      ring
    simp_rw [hterm]
    simp_rw [← int_finset_sum _ _ (fun j _ => hint_ij _ j)]
    rw [← int_finset_sum _ _ (fun i _ => int_integrable_sum _ _ (fun j _ => hint_ij i j))]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    unfold U
    have hR : e (-2 * Real.pi * (r : ℝ) * (T + 1 / 2)) *
        ((𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) * ∑ i : Fin n, e ((L + 2 * Real.pi * ξ) * γ i)) *
          ∑ j : Fin n, e ((L + 2 * Real.pi * ((r : ℝ) - ξ)) * γ j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          e (-2 * Real.pi * (r : ℝ) * (T + 1 / 2)) *
            (𝓕 gC ξ * 𝓕 gC ((r : ℝ) - ξ) * e ((L + 2 * Real.pi * ξ) * γ i) *
              e ((L + 2 * Real.pi * ((r : ℝ) - ξ)) * γ j)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hexp : 2 * Real.pi * (2 * ξ - (r : ℝ)) * ((γ i - γ j) / 2) +
          L * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2) =
        (-2 * Real.pi * (r : ℝ) * (T + 1 / 2)) +
          ((L + 2 * Real.pi * ξ) * γ i + (L + 2 * Real.pi * ((r : ℝ) - ξ)) * γ j) := by ring
    rw [hexp, e_add, e_add]
    ring
  have hRHS_int : Integrable (fun ξ : ℝ =>
      ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ * ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by
    have hcU := continuous_U γ
    have hcont : Continuous (fun ξ : ℝ => ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ *
        ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by
      have hc1 : Continuous (fun ξ : ℝ => ‖𝓕 gC ξ‖) := ghat_cont.norm
      have hc2 : Continuous (fun ξ : ℝ => ‖𝓕 gC ((r : ℝ) - ξ)‖) := (ghat_cont.comp (continuous_const.sub continuous_id)).norm
      have hc3 : Continuous (fun ξ : ℝ => ‖U γ (L + 2 * Real.pi * ξ)‖) := by fun_prop
      have hc4 : Continuous (fun ξ : ℝ => ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by fun_prop
      exact ((hc1.mul hc2).mul hc3).mul hc4
    refine (ghat_int.norm.const_mul (42 * (n : ℝ) ^ 2)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    have hb : ‖𝓕 gC ((r : ℝ) - ξ)‖ ≤ 42 := (ghat_bound _).trans
      (div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ * ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖
        ≤ ‖𝓕 gC ξ‖ * 42 * (n : ℝ) * (n : ℝ) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (norm_U_le γ _) (norm_nonneg _) (by positivity))
            (norm_U_le γ _) (norm_nonneg _) (by positivity)
      _ = 42 * (n : ℝ) ^ 2 * ‖𝓕 gC ξ‖ := by ring
  have hnorm_B : ‖B T γ r L‖ ≤ ‖B T γ r L + diag‖ + ‖diag‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (B T γ r L + diag) diag
  refine hnorm_B.trans ?_
  rw [add_comm, hB_int, norm_mul, e_norm, one_mul]
  refine add_le_add hdiag ?_
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hRHS_int ?_)
  filter_upwards with ξ
  simp only [norm_mul, le_refl]

/-! ### Section 5: Reducing B to V via integer strips -/

private lemma integral_split_Ico {F : ℝ → ℝ} (hnn : ∀ x, 0 ≤ F x) (hint : Integrable F) :
    ∫ x : ℝ, F x = ∑' k : ℤ, ∫ x in Set.Ico (-1 / 2 + k • (1 : ℝ)) (-1 / 2 + (k + 1) • (1 : ℝ)), F x := by
  let s : ℤ → Set ℝ := fun k => Set.Ico (-1 / 2 + k • (1 : ℝ)) (-1 / 2 + (k + 1) • (1 : ℝ))
  have hU : (⋃ k : ℤ, s k) = Set.univ :=
    iUnion_Ico_add_zsmul (by norm_num : (0 : ℝ) < 1) (-1 / 2 : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint s) := Set.pairwise_disjoint_Ico_add_zsmul (-1 / 2 : ℝ) (1 : ℝ)
  have hmeas : ∀ k : ℤ, MeasurableSet (s k) := fun _ => measurableSet_Ico
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (F x) = ∑' k : ℤ, ∫⁻ x in s k, ENNReal.ofReal (F x) := by
    rw [← setLIntegral_univ, ← hU, lintegral_iUnion hmeas hdisj]
  have hLHS : ENNReal.ofReal (∫ x : ℝ, F x) = ∫⁻ x : ℝ, ENNReal.ofReal (F x) :=
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  have hRHS : ∀ k : ℤ, ENNReal.ofReal (∫ x in s k, F x) = ∫⁻ x in s k, ENNReal.ofReal (F x) :=
    fun k => ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hnn)
  have heq : ENNReal.ofReal (∫ x : ℝ, F x) = ∑' k : ℤ, ENNReal.ofReal (∫ x in s k, F x) := by
    rw [hLHS, hlint]
    congr 1
    ext k
    exact (hRHS k).symm
  have hto := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hto
  refine hto.trans ?_
  congr 1
  ext k
  exact ENNReal.toReal_ofReal (setIntegral_nonneg (hmeas k) fun x _ => hnn x)

private lemma summable_inv_one_add_abs_cube (C : ℝ) :
    Summable (fun k : ℤ => C / (1 + |(k : ℝ)|) ^ 3) := by
  have he : Summable (fun n : ℕ => |C| / (1 + (n : ℝ)) ^ 3) := by
    have l := ((Real.summable_one_div_nat_add_rpow 1 (3 : ℕ)).mpr (by norm_num)).mul_left |C|
    have hk (n : ℕ) : |(n : ℝ) + 1| = n + 1 := abs_of_pos (by positivity)
    simpa only [Real.rpow_natCast, hk, mul_one_div, add_comm (1 : ℝ)] using l
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact Summable.of_norm_bounded he fun n => by
      have hp : 0 < (1 + |((n : ℤ) : ℝ)|) ^ 3 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
      simp
  · exact Summable.of_norm_bounded he fun n => by
      have hp : 0 < (1 + |((-((n : ℤ)) : ℤ) : ℝ)|) ^ 3 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
      simp

private lemma sr3_strip_bound {n : ℕ} (γ : Fin n → ℝ) (r : ℤ) (L : ℝ) (k : ℤ) :
    ∫ ξ in Set.Ico (-1 / 2 + k • (1 : ℝ)) (-1 / 2 + (k + 1) • (1 : ℝ)),
      (‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ * ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) ≤
    112896 * ((V γ k L + V γ (r - k) L) / 2) / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) := by
  have hcU := continuous_U γ
  let F : ℝ → ℝ := fun ξ => ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ *
    ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖
  have hF_cont : Continuous F := by
    have hc1 : Continuous (fun ξ : ℝ => ‖𝓕 gC ξ‖) := ghat_cont.norm
    have hc2 : Continuous (fun ξ : ℝ => ‖𝓕 gC ((r : ℝ) - ξ)‖) := (ghat_cont.comp (continuous_const.sub continuous_id)).norm
    have hc3 : Continuous (fun ξ : ℝ => ‖U γ (L + 2 * Real.pi * ξ)‖) := by fun_prop
    have hc4 : Continuous (fun ξ : ℝ => ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by fun_prop
    exact ((hc1.mul hc2).mul hc3).mul hc4
  have ha : (-1 / 2 + (k : ℝ)) ≤ (1 / 2 + (k : ℝ)) := by linarith
  have hs_eq : Set.Ico (-1 / 2 + k • (1 : ℝ)) (-1 / 2 + (k + 1) • (1 : ℝ)) =
      Set.Ico (-1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) := by
    simp only [zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_one]
    congr 1
    ring
  change ∫ ξ in Set.Ico (-1 / 2 + k • (1 : ℝ)) (-1 / 2 + (k + 1) • (1 : ℝ)), F ξ ≤ _
  rw [hs_eq, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hpt : ∀ ξ ∈ Set.Icc (-1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)),
      F ξ ≤ (112896 / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) *
        (‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by
    intro ξ hξ
    have hξk : |ξ - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hk1 : (1 + |(k : ℝ)|) / 2 ≤ 1 + |ξ| := by
      have htri : |(k : ℝ)| ≤ |ξ| + |ξ - (k : ℝ)| := by
        simpa [abs_sub_comm] using abs_add_le ξ ((k : ℝ) - ξ)
      linarith [hξk, htri, abs_nonneg ξ]
    have hk2 : (1 + |(r : ℝ) - (k : ℝ)|) / 2 ≤ 1 + |(r : ℝ) - ξ| := by
      have hdiff : |(r : ℝ) - (k : ℝ)| ≤ |(r : ℝ) - ξ| + |ξ - (k : ℝ)| := by
        simpa using abs_add_le ((r : ℝ) - ξ) (ξ - (k : ℝ))
      linarith [hξk, hdiff, abs_nonneg ((r : ℝ) - ξ)]
    have hg1 : ‖𝓕 gC ξ‖ ≤ 336 / (1 + |(k : ℝ)|) ^ 3 := by
      refine (ghat_bound ξ).trans ?_
      have hpow : (1 + |(k : ℝ)|) ^ 3 / 8 ≤ (1 + |ξ|) ^ 3 :=
        (pow_le_pow_left₀ (by positivity) hk1 3).trans_eq' (by ring)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hg2 : ‖𝓕 gC ((r : ℝ) - ξ)‖ ≤ 336 / (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 := by
      refine (ghat_bound ((r : ℝ) - ξ)).trans ?_
      have hpow : (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 / 8 ≤ (1 + |(r : ℝ) - ξ|) ^ 3 :=
        (pow_le_pow_left₀ (by positivity) hk2 3).trans_eq' (by ring)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    dsimp [F]
    have hconst : (336 / (1 + |(k : ℝ)|) ^ 3) * (336 / (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) =
        112896 / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) := by field_simp; ring
    rw [← hconst, mul_assoc (‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖)]
    gcongr
  have hint_uv : IntervalIntegrable (fun ξ : ℝ =>
      (112896 / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) *
        (‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖)) volume
      (-1 / 2 + (k : ℝ)) (1 / 2 + (k : ℝ)) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on ha (hF_cont.intervalIntegrable _ _) hint_uv
    (fun ξ hξ => hpt ξ hξ)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hshift : ∫ ξ in (-1 / 2 + (k : ℝ))..(1 / 2 + (k : ℝ)),
        ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖ =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖U γ (L + 2 * Real.pi * (u + (k : ℝ)))‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - (u + (k : ℝ))))‖ :=
    (intervalIntegral.integral_comp_add_right
      (fun ξ => ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) (k : ℝ)).symm
  have hscale : ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖U γ (L + 2 * Real.pi * (u + (k : ℝ)))‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - (u + (k : ℝ))))‖ =
      (∫ x in (-Real.pi)..Real.pi,
        ‖U γ (L + 2 * Real.pi * (k : ℝ) + x)‖ * ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖) /
        (2 * Real.pi) := by
    have hc : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u => ‖U γ (L + 2 * Real.pi * (u + (k : ℝ)))‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - (u + (k : ℝ))))‖)
      (a := -Real.pi) (b := Real.pi) hc
    rw [inv_inv, smul_eq_mul, show (2 * Real.pi)⁻¹ * -Real.pi = -1 / 2 by field_simp [Real.pi_ne_zero],
      show (2 * Real.pi)⁻¹ * Real.pi = 1 / 2 by field_simp [Real.pi_ne_zero]] at hcomp
    rw [eq_div_iff (by positivity : 2 * Real.pi ≠ 0), mul_comm, ← hcomp]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h1 : L + 2 * Real.pi * ((2 * Real.pi)⁻¹ * x + (k : ℝ)) = L + 2 * Real.pi * (k : ℝ) + x := by
      field_simp [Real.pi_ne_zero]; ring
    have h2 : L + 2 * Real.pi * ((r : ℝ) - ((2 * Real.pi)⁻¹ * x + (k : ℝ))) =
        L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x := by
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [h1, h2]
  have hamgm : ∫ x in (-Real.pi)..Real.pi,
        ‖U γ (L + 2 * Real.pi * (k : ℝ) + x)‖ * ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖ ≤
      ∫ x in (-Real.pi)..Real.pi,
        (‖U γ (L + 2 * Real.pi * (k : ℝ) + x)‖ ^ 2 +
          ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖ ^ 2) / 2 := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x _ => ?_
    nlinarith [sq_nonneg (‖U γ (L + 2 * Real.pi * (k : ℝ) + x)‖ -
      ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖)]
  have hV1 : (∫ x in (-Real.pi)..Real.pi, ‖U γ (L + 2 * Real.pi * (k : ℝ) + x)‖ ^ 2) / (2 * Real.pi) =
      V γ k L := by
    unfold V
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  have hV2 : (∫ x in (-Real.pi)..Real.pi, ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖ ^ 2) / (2 * Real.pi) =
      V γ (r - k) L := by
    have hneg : ∫ x in (-Real.pi)..Real.pi, ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖ ^ 2 =
        ∫ x in (-Real.pi)..Real.pi, ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) + x)‖ ^ 2 := by
      have hcon : ∫ x in (-Real.pi)..Real.pi, ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖ ^ 2 =
          ∫ x in (-Real.pi)..Real.pi, ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) + (-x))‖ ^ 2 :=
        intervalIntegral.integral_congr fun x _ => by ring_nf
      have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (f := fun x => ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) + x)‖ ^ 2)
      rw [neg_neg] at hc
      rw [hcon, hc]
    rw [hneg]
    unfold V
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  have hcombine : (∫ x in (-Real.pi)..Real.pi,
        (‖U γ (L + 2 * Real.pi * (k : ℝ) + x)‖ ^ 2 +
          ‖U γ (L + 2 * Real.pi * ((r - k : ℤ) : ℝ) - x)‖ ^ 2) / 2) / (2 * Real.pi) =
      (V γ k L + V γ (r - k) L) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [← hV1, ← hV2]
    ring
  have hle_V : ∫ ξ in (-1 / 2 + (k : ℝ))..(1 / 2 + (k : ℝ)),
        ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖ ≤
      (V γ k L + V γ (r - k) L) / 2 := by
    rw [hshift, hscale]
    exact (div_le_div_of_nonneg_right hamgm (by positivity)).trans_eq hcombine
  calc (112896 / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) *
        ∫ ξ in (-1 / 2 + (k : ℝ))..(1 / 2 + (k : ℝ)),
          ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖
      ≤ (112896 / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) * ((V γ k L + V γ (r - k) L) / 2) :=
        mul_le_mul_of_nonneg_left hle_V (by positivity)
    _ = 112896 * ((V γ k L + V γ (r - k) L) / 2) / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) := by ring

private lemma sr3_B_to_V {T : ℝ} {n : ℕ} (γ : Fin n → ℝ) (L : ℝ)
    (hV : ∀ r : ℤ, V γ r L ≤ 180000 * ((⌊Real.sqrt T⌋₊ : ℝ) * Real.log T) * Real.log T)
    (r : ℤ) :
    ‖B T γ r L‖ ≤ (n : ℝ) * ‖b r 0‖ +
      112896 * ∑' k : ℤ, V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) := by
  have hcU := continuous_U γ
  have hF_nn : ∀ ξ : ℝ, 0 ≤ ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ *
      ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖ := fun _ => by positivity
  have hF_cont : Continuous (fun ξ : ℝ => ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ *
      ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by
    have hc1 : Continuous (fun ξ : ℝ => ‖𝓕 gC ξ‖) := ghat_cont.norm
    have hc2 : Continuous (fun ξ : ℝ => ‖𝓕 gC ((r : ℝ) - ξ)‖) := (ghat_cont.comp (continuous_const.sub continuous_id)).norm
    have hc3 : Continuous (fun ξ : ℝ => ‖U γ (L + 2 * Real.pi * ξ)‖) := by fun_prop
    have hc4 : Continuous (fun ξ : ℝ => ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by fun_prop
    exact ((hc1.mul hc2).mul hc3).mul hc4
  have hF_int : Integrable (fun ξ : ℝ => ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ *
      ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖) := by
    refine (ghat_int.norm.const_mul (42 * (n : ℝ) ^ 2)).mono' hF_cont.aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    have hb : ‖𝓕 gC ((r : ℝ) - ξ)‖ ≤ 42 := (ghat_bound _).trans
      (div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
    rw [Real.norm_of_nonneg (hF_nn ξ)]
    calc ‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ * ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖
        ≤ ‖𝓕 gC ξ‖ * 42 * (n : ℝ) * (n : ℝ) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (norm_U_le γ _) (norm_nonneg _) (by positivity))
            (norm_U_le γ _) (norm_nonneg _) (by positivity)
      _ = 42 * (n : ℝ) ^ 2 * ‖𝓕 gC ξ‖ := by ring
  have hsplit := integral_split_Ico hF_nn hF_int
  have hstrip (k : ℤ) := sr3_strip_bound γ r L k
  let Mbound : ℝ := 180000 * ((⌊Real.sqrt T⌋₊ : ℝ) * Real.log T) * Real.log T
  have hMnn : 0 ≤ Mbound := le_trans (V_nonneg γ 0 L) (hV 0)
  have hsumA : Summable (fun k : ℤ => V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) := by
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (V_nonneg γ k L) (by positivity))
      (fun k => ?_) (summable_inv_one_add_abs_cube Mbound)
    have hdenom : 1 ≤ 1 + |(r : ℝ) - (k : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
    have hpow : (1 + |(k : ℝ)|) ^ 3 ≤ (1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hdenom)
    exact (div_le_div_of_nonneg_right (hV k) (by positivity)).trans
      (div_le_div_of_nonneg_left hMnn (by positivity) hpow)
  have hsumB : Summable (fun k : ℤ => V γ (r - k) L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) := by
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (V_nonneg γ (r - k) L) (by positivity))
      (fun k => ?_) (summable_inv_one_add_abs_cube Mbound)
    have hdenom : 1 ≤ 1 + |(r : ℝ) - (k : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
    have hpow : (1 + |(k : ℝ)|) ^ 3 ≤ (1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hdenom)
    exact (div_le_div_of_nonneg_right (hV (r - k)) (by positivity)).trans
      (div_le_div_of_nonneg_left hMnn (by positivity) hpow)
  have hrhs_eq : ∀ k : ℤ,
      112896 * ((V γ k L + V γ (r - k) L) / 2) / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) =
      112896 * ((V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) +
        V γ (r - k) L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) / 2) := fun k => by ring
  have hsum_rhs : Summable (fun k : ℤ =>
      112896 * ((V γ k L + V γ (r - k) L) / 2) / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) := by
    simp_rw [hrhs_eq]
    exact ((hsumA.add hsumB).div_const 2).mul_left 112896
  have hsum_F : Summable (fun k : ℤ =>
      ∫ ξ in Set.Ico (-1 / 2 + k • (1 : ℝ)) (-1 / 2 + (k + 1) • (1 : ℝ)),
        (‖𝓕 gC ξ‖ * ‖𝓕 gC ((r : ℝ) - ξ)‖ * ‖U γ (L + 2 * Real.pi * ξ)‖ * ‖U γ (L + 2 * Real.pi * ((r : ℝ) - ξ))‖)) :=
    Summable.of_nonneg_of_le
      (fun k => setIntegral_nonneg measurableSet_Ico fun x _ => hF_nn x)
      hstrip hsum_rhs
  have hsum_eq :
      (∑' k : ℤ, V γ (r - k) L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)) =
      ∑' k : ℤ, V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3) := by
    refine (tsum_congr fun k : ℤ => ?_).trans ((Equiv.subLeft r).tsum_eq
      (fun k : ℤ => V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)))
    simp only [Equiv.subLeft_apply]
    congr 1
    push_cast
    rw [show (r : ℝ) - ((r : ℝ) - (k : ℝ)) = (k : ℝ) by ring]
    ring
  refine (B_bound_parseval T γ r L).trans ?_
  refine add_le_add le_rfl ?_
  rw [hsplit]
  refine (hsum_F.tsum_le_tsum hstrip hsum_rhs).trans_eq ?_
  simp_rw [hrhs_eq]
  rw [tsum_mul_left, tsum_div_const, hsumA.tsum_add hsumB, hsum_eq]
  ring

/-! ### Section 6: Telescoping tail bounds and conclusion -/

private lemma pow_add_one_ge (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (m + 1) + x ^ m ≤ (x + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 0 ≤ x ^ m := pow_nonneg hx m
    have hpow1 : 0 ≤ x ^ (m + 1) := pow_nonneg hx (m + 1)
    have hmul : x ^ (m + 2) + x ^ (m + 1) ≤ (x + 1) * (x ^ (m + 1) + x ^ m) := by
      rw [pow_succ x (m + 1), pow_succ x m]
      nlinarith only [hx, hpow, hpow1]
    calc x ^ (m + 2) + x ^ (m + 1)
        ≤ (x + 1) * (x ^ (m + 1) + x ^ m) := hmul
      _ ≤ (x + 1) * (x + 1) ^ (m + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (x + 1) ^ (m + 2) := by ring

private lemma inv_pow_diff_ge (m n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ^ (m + 3) ≤ 1 / (n : ℝ) ^ (m + 2) - 1 / ((n : ℝ) + 1) ^ (m + 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (m + 1) ≤ ((n : ℝ) + 1) ^ (m + 2) - (n : ℝ) ^ (m + 2) := by
    linarith [pow_add_one_ge (m + 1) hn0.le]
  have hdiff_nn : 0 ≤ ((n : ℝ) + 1) ^ (m + 2) - (n : ℝ) ^ (m + 2) :=
    le_trans (pow_nonneg hn0.le (m + 1)) h1
  rw [div_sub_div _ _ (by positivity) (by positivity), one_mul, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * ((n : ℝ) ^ (m + 2) * ((n : ℝ) + 1) ^ (m + 2))
      = (n : ℝ) ^ (m + 1) * ((n : ℝ) * ((n : ℝ) + 1) ^ (m + 2)) := by ring
    _ ≤ (((n : ℝ) + 1) ^ (m + 2) - (n : ℝ) ^ (m + 2)) * ((n : ℝ) * ((n : ℝ) + 1) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (((n : ℝ) + 1) ^ (m + 2) - (n : ℝ) ^ (m + 2)) * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hdiff_nn
    _ = (((n : ℝ) + 1) ^ (m + 2) - (n : ℝ) ^ (m + 2)) * ((n : ℝ) + 1) ^ (m + 3) := by ring

private lemma summable_of_inv_pow {m : ℕ} {f : ℤ → ℝ} {D : ℝ} (hf0 : ∀ k : ℤ, 0 ≤ f k)
    (hf : ∀ k : ℤ, f k ≤ D / (1 + |(k : ℝ)|) ^ (m + 3)) : Summable f := by
  have hD : 0 ≤ D := by
    have h0 := (hf0 0).trans (hf 0)
    simpa using h0
  refine Summable.of_nonneg_of_le hf0 (fun k => ?_) (summable_inv_one_add_abs_cube D)
  have h1 : 1 ≤ 1 + |(k : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  have hpow : (1 + |(k : ℝ)|) ^ 3 ≤ (1 + |(k : ℝ)|) ^ (m + 3) := pow_le_pow_right₀ h1 (by omega)
  exact (hf k).trans (div_le_div_of_nonneg_left hD (by positivity) hpow)

private lemma abs_intCast_nat_succ (n : ℕ) :
    |((-((n : ℤ) + 1) : ℤ) : ℝ)| = (n : ℝ) + 1 ∧ |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
  push_cast
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact ⟨rfl, rfl⟩

private lemma tsum_tail_Icc_le {m : ℕ} {f : ℤ → ℝ} {D : ℝ} (hf0 : ∀ k : ℤ, 0 ≤ f k)
    (hf : ∀ k : ℤ, f k ≤ D / (1 + |(k : ℝ)|) ^ (m + 3)) {R : ℕ} (hR : 1 ≤ R) :
    (∑' k : ℤ, f k) - ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f k ≤ 2 * D / (R : ℝ) ^ (m + 2) := by
  have hD : 0 ≤ D := by
    have h0 := (hf0 0).trans (hf 0)
    simpa using h0
  let I : ℕ → Finset ℤ := fun n => Finset.Icc (-(n : ℤ)) (n : ℤ)
  let S : ℕ → ℝ := fun n => ∑ k ∈ I n, f k
  let A : ℕ → ℝ := fun n => 2 * D / (n : ℝ) ^ (m + 2)
  have step (n : ℕ) (hn : 1 ≤ n) : S (n + 1) - S n + A (n + 1) ≤ A n := by
    have ii : I (n + 1) = insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (I n)) := by
      ext k
      simp only [I, mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have si : S (n + 1) - S n = f (-((n : ℤ) + 1)) + f ((n : ℤ) + 1) := by
      unfold S
      rw [ii, sum_insert (by simp [I]; omega), sum_insert (by simp [I]), ← add_assoc, add_sub_cancel_right]
    rw [si]
    have habs := abs_intCast_nat_succ n
    have hb1 : f (-((n : ℤ) + 1)) ≤ D / (1 + ((n : ℝ) + 1)) ^ (m + 3) :=
      (hf (-((n : ℤ) + 1))).trans_eq (by rw [habs.1])
    have hb2 : f ((n : ℤ) + 1) ≤ D / (1 + ((n : ℝ) + 1)) ^ (m + 3) :=
      (hf ((n : ℤ) + 1)).trans_eq (by rw [habs.2])
    have hle : (n : ℝ) + 1 ≤ 1 + ((n : ℝ) + 1) := by linarith
    have hpow : ((n : ℝ) + 1) ^ (m + 3) ≤ (1 + ((n : ℝ) + 1)) ^ (m + 3) :=
      pow_le_pow_left₀ (by positivity) hle _
    have hdiv := div_le_div_of_nonneg_left hD (by positivity) hpow
    have hsum : f (-((n : ℤ) + 1)) + f ((n : ℤ) + 1) ≤ 2 * D / ((n : ℝ) + 1) ^ (m + 3) := by
      linarith only [hb1, hb2, hdiv, show 2 * D / ((n : ℝ) + 1) ^ (m + 3) =
        D / ((n : ℝ) + 1) ^ (m + 3) + D / ((n : ℝ) + 1) ^ (m + 3) by ring]
    have hdiff := mul_le_mul_of_nonneg_left (inv_pow_diff_ge m n hn) (by positivity : 0 ≤ 2 * D)
    dsimp [A]
    push_cast
    linarith [hsum, hdiff, show 2 * D / ((n : ℝ) + 1) ^ (m + 3) = 2 * D * (1 / ((n : ℝ) + 1) ^ (m + 3)) by ring,
      show 2 * D * (1 / (n : ℝ) ^ (m + 2) - 1 / ((n : ℝ) + 1) ^ (m + 2)) =
        2 * D / (n : ℝ) ^ (m + 2) - 2 * D / ((n : ℝ) + 1) ^ (m + 2) by ring]
  have ti : Tendsto I atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro a b hab k hk
      simp only [I, mem_Icc] at *
      omega
    · intro k
      exact ⟨k.natAbs, by simp only [I, mem_Icc]; omega⟩
  have ts : Tendsto S atTop (𝓝 (∑' k : ℤ, f k)) :=
    (summable_of_inv_pow hf0 hf).hasSum.comp ti
  apply le_of_tendsto (ts.sub_const (S R))
  filter_upwards [eventually_ge_atTop R] with n hn
  have ub : S n - S R + A n ≤ A R := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hstep := step n (hR.trans hn)
      linarith only [hstep, ih]
  exact le_trans (le_add_of_nonneg_right (by dsimp [A]; positivity : 0 ≤ A n)) ub

private lemma sum_Icc_inv_cube_le (a b : ℤ) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3 ≤ 4 := by
  let N : ℕ := max a.natAbs b.natAbs + 1
  have hsub : Finset.Icc a b ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    rw [mem_Icc] at hk ⊢
    omega
  have hsum_N : ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3 ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle_tsum : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3 ≤
      ∑' k : ℤ, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3 :=
    (summable_inv_one_add_abs_cube 1).sum_le_tsum _ fun _ _ => by positivity
  have htail := tsum_tail_Icc_le (m := 0) (f := fun k : ℤ => (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3)
    (D := 1) (fun _ => by positivity) (fun _ => le_rfl) (R := 1) le_rfl
  have h1 : ∑ k ∈ Finset.Icc (-1 : ℤ) 1, (1 : ℝ) / (1 + |(k : ℝ)|) ^ 3 = 5 / 4 := by
    rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
    norm_num
  linarith

private lemma sr3_solve : (
    RiemannHypothesis →
    let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
    let e' : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
    let K := ⌊Real.sqrt T⌋₊
    let l := Real.log T
    let R := ⌈Real.sqrt l⌉₊
    let A := (K : ℝ) * l
    ∀ (n : ℕ) (γ : Fin n → ℝ),
      (∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
        if T ≤ y ∧ y ≤ T + (K : ℝ) then mult y else 0) →
    let I := (Finset.univ : Finset (Fin n))
    let g' : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi * x / 2)) ^ 2 else 0
    let b' : ℤ → ℝ → ℂ := fun r d =>
      ∫ x : ℝ, ((g' (x + d) * g' (x - d) : ℝ) : ℂ) * e' (-2 * Real.pi * (r : ℝ) * x)
    let B' : ℤ → ℝ → ℂ := fun r t =>
      ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ |γ i - γ j| ≤ 2 then
        b' r ((γ i - γ j) / 2) * e' (t * (γ i + γ j) + 2 * Real.pi * (r : ℝ) * ((γ i + γ j) / 2 - T - 1 / 2))
        else 0
    let U' : ℝ → ℂ := fun x => ∑ i ∈ I, e' (x * γ i)
    let V' : ℤ → ℝ → ℝ := fun r t =>
      (∫ x in Set.Icc (-Real.pi) Real.pi, ‖U' (t + 2 * Real.pi * (r : ℝ) + x)‖ ^ 2) / (2 * Real.pi)
    let W' : ℕ → ℕ → ℝ → ℝ := fun m s t =>
      ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), V' r t / (1 + |(r : ℝ)|) ^ s
    ∀ L : ℝ, (∀ r : ℤ, V' r L ≤ C * A * l) ∧
      ‖B' 0 L‖ ≤ C * (A + W' ⌈l ^ (1 / 5 : ℝ)⌉₊ 6 L) ∧
      (∑ r ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).erase 0, ‖B' r L‖) ≤ C * (A + W' R 3 L)) := by
  intro _rh mult _e'
  refine ⟨10 ^ 12, by positivity, ?_⟩
  intro T ht K l R A n γ hγ _I _g' _b' _B' _U' _V' _W' L
  change (∀ r : ℤ, V γ r L ≤ 10 ^ 12 * A * l) ∧
    ‖B T γ 0 L‖ ≤ 10 ^ 12 * (A + W γ ⌈l ^ (1 / 5 : ℝ)⌉₊ 6 L) ∧
    (∑ r ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).erase 0, ‖B T γ r L‖) ≤ 10 ^ 12 * (A + W γ R 3 L)
  have ht0 : 0 < T := by linarith
  have hl2 : 2 ≤ l := by
    apply (Real.le_log_iff_exp_le ht0).mpr
    have he : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [he]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl : 0 < l := by linarith
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr (by linarith : 1 ≤ T))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hA0 : 0 < A := mul_pos hK0 hl
  obtain ⟨hγ1, hγ2, hn⟩ := sr3_zero_counts ht γ hγ
  have hV : ∀ r : ℤ, V γ r L ≤ 180000 * A * l := fun r => sr3_V_bound ht γ hγ1 hγ2 hn r L
  refine ⟨fun r => (hV r).trans (by nlinarith [hA0, hl]), ?_, ?_⟩
  · have hB0 := sr3_B_to_V γ L hV 0
    have hdiag0 : (n : ℝ) * ‖b 0 0‖ ≤ 10 ^ 7 * A := by
      have hb0 : ‖b 0 0‖ ≤ 100000 := by simpa using b_diag_bound 0
      nlinarith [hn, hb0]
    let M : ℕ := ⌈l ^ (1 / 5 : ℝ)⌉₊
    have hM_le : l ^ (1 / 5 : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hl_pow : 0 < l ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hl _
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h => by
      have h0 : (M : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hl_le_M5 : l ≤ (M : ℝ) ^ 5 := by
      have hpow := pow_le_pow_left₀ hl_pow.le hM_le 5
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le] at hpow
      norm_num at hpow
      exact hpow
    have h0_eq : ∀ k : ℤ, V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(0 : ℝ) - (k : ℝ)|) ^ 3) =
        V γ k L / (1 + |(k : ℝ)|) ^ 6 := fun k => by
      rw [zero_sub, abs_neg]
      ring
    simp_rw [Int.cast_zero, h0_eq] at hB0
    have htail0 := tsum_tail_Icc_le (m := 3) (f := fun k : ℤ => V γ k L / (1 + |(k : ℝ)|) ^ 6)
      (D := 180000 * A * l) (fun k => div_nonneg (V_nonneg γ k L) (by positivity))
      (fun k => div_le_div_of_nonneg_right (hV k) (by positivity)) hM1
    have hM0 : 0 < (M : ℝ) := by exact_mod_cast hM1
    have htail0_A : 2 * (180000 * A * l) / (M : ℝ) ^ 5 ≤ 360000 * A := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hW0 : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), V γ k L / (1 + |(k : ℝ)|) ^ 6 = W γ M 6 L := rfl
    rw [hW0] at htail0
    have hW0_nn : 0 ≤ W γ M 6 L := Finset.sum_nonneg fun k _ => div_nonneg (V_nonneg γ k L) (by positivity)
    linarith only [hB0, hdiag0, htail0, htail0_A, hA0, hW0_nn]
  · let S : Finset ℤ := (Finset.Icc (-(R : ℤ)) (R : ℤ)).erase 0
    have hR_le : Real.sqrt l ≤ (R : ℝ) := Nat.le_ceil _
    have hR1 : 1 ≤ R := Nat.pos_of_ne_zero fun h => by
      have : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
      have h0 : (R : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hl_le_R2 : l ≤ (R : ℝ) ^ 2 := by
      simpa only [Real.sq_sqrt hl.le] using pow_le_pow_left₀ (Real.sqrt_nonneg l) hR_le 2
    let fterm : ℤ → ℤ → ℝ := fun r k => V γ k L / ((1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3)
    have hB_each : ∑ r ∈ S, ‖B T γ r L‖ ≤ (∑ r ∈ S, (n : ℝ) * ‖b r 0‖) +
        112896 * ∑ r ∈ S, ∑' k : ℤ, fterm r k := by
      have h1 : ∑ r ∈ S, ‖B T γ r L‖ ≤ ∑ r ∈ S, ((n : ℝ) * ‖b r 0‖ + 112896 * ∑' k : ℤ, fterm r k) :=
        Finset.sum_le_sum fun r _ => sr3_B_to_V γ L hV r
      rw [Finset.sum_add_distrib] at h1
      simpa only [← Finset.mul_sum (a := (112896 : ℝ))] using h1
    have hdiagR : ∑ r ∈ S, (n : ℝ) * ‖b r 0‖ ≤ 4 * 10 ^ 7 * A := by
      rw [← Finset.mul_sum]
      have hb_sum : ∑ r ∈ S, ‖b r 0‖ ≤ 4 * 100000 := by
        refine (Finset.sum_le_sum fun r _ => b_diag_bound r).trans ?_
        have hsub : S ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := Finset.erase_subset _ _
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum, ← one_div]
        have h4 := sum_Icc_inv_cube_le (-(R : ℤ)) (R : ℤ)
        linarith
      have hnn_sum : 0 ≤ ∑ r ∈ S, ‖b r 0‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith [hn, hb_sum]
    have hsum_term (r : ℤ) : Summable (fterm r) := by
      refine Summable.of_nonneg_of_le (fun k => div_nonneg (V_nonneg γ k L) (by positivity))
        (fun k => ?_) (summable_inv_one_add_abs_cube (180000 * A * l))
      have hdenom : 1 ≤ 1 + |(r : ℝ) - (k : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
      have hpow : (1 + |(k : ℝ)|) ^ 3 ≤ (1 + |(k : ℝ)|) ^ 3 * (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hdenom)
      exact (div_le_div_of_nonneg_right (hV k) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
    have hswap : ∑ r ∈ S, ∑' k : ℤ, fterm r k = ∑' k : ℤ, ∑ r ∈ S, fterm r k :=
      (Summable.tsum_finsetSum (fun r _ => hsum_term r)).symm
    have hsum_S_summable : Summable (fun k : ℤ => ∑ r ∈ S, fterm r k) :=
      summable_sum fun r _ => hsum_term r
    have hinner_le (k : ℤ) : ∑ r ∈ S, fterm r k ≤ 4 * (V γ k L / (1 + |(k : ℝ)|) ^ 3) := by
      have h1 : ∑ r ∈ S, fterm r k = (V γ k L / (1 + |(k : ℝ)|) ^ 3) *
          ∑ r ∈ S, (1 : ℝ) / (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [fterm]
        field_simp
      rw [h1]
      have hS_bound : ∑ r ∈ S, (1 : ℝ) / (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 ≤ 4 := by
        have hsub : S ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := Finset.erase_subset _ _
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        have himage : ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (1 : ℝ) / (1 + |(r : ℝ) - (k : ℝ)|) ^ 3 =
            ∑ j ∈ Finset.Icc (-(R : ℤ) - k) ((R : ℤ) - k), (1 : ℝ) / (1 + |(j : ℝ)|) ^ 3 := by
          refine Finset.sum_bij (fun r _ => r - k) ?_ ?_ ?_ ?_
          · intro r hr
            rw [mem_Icc] at hr ⊢
            omega
          · intro r1 _ r2 _ h
            omega
          · intro j hj
            rw [mem_Icc] at hj
            exact ⟨j + k, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
          · intro r _
            push_cast
            rfl
        rw [himage]
        exact sum_Icc_inv_cube_le _ _
      have hVk_nn : 0 ≤ V γ k L / (1 + |(k : ℝ)|) ^ 3 := div_nonneg (V_nonneg γ k L) (by positivity)
      exact (mul_le_mul_of_nonneg_left hS_bound hVk_nn).trans_eq (mul_comm _ _)
    have hsum_V3 : Summable (fun k : ℤ => 4 * (V γ k L / (1 + |(k : ℝ)|) ^ 3)) :=
      (summable_of_inv_pow (m := 0) (fun k => div_nonneg (V_nonneg γ k L) (by positivity))
        (fun k => div_le_div_of_nonneg_right (hV k) (by positivity))).mul_left 4
    have hoff_le : ∑ r ∈ S, ∑' k : ℤ, fterm r k ≤ 4 * ∑' k : ℤ, V γ k L / (1 + |(k : ℝ)|) ^ 3 := by
      rw [hswap]
      exact (hsum_S_summable.tsum_le_tsum hinner_le hsum_V3).trans_eq tsum_mul_left
    have htail3 := tsum_tail_Icc_le (m := 0) (f := fun k : ℤ => V γ k L / (1 + |(k : ℝ)|) ^ 3)
      (D := 180000 * A * l) (fun k => div_nonneg (V_nonneg γ k L) (by positivity))
      (fun k => div_le_div_of_nonneg_right (hV k) (by positivity)) hR1
    have htail3_A : 2 * (180000 * A * l) / (R : ℝ) ^ 2 ≤ 360000 * A := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hW3 : ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), V γ k L / (1 + |(k : ℝ)|) ^ 3 = W γ R 3 L := rfl
    rw [hW3] at htail3
    have hW3_nn : 0 ≤ W γ R 3 L := Finset.sum_nonneg fun k _ => div_nonneg (V_nonneg γ k L) (by positivity)
    linarith only [hB_each, hdiagR, hoff_le, htail3, htail3_A, hA0, hW3_nn]

end
end TriangleSR3

theorem Conjectures.TriangleLogSaving.SR3 : (
RiemannHypothesis →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
let K := ⌊Real.sqrt T⌋₊
let l := Real.log T
let R := ⌈Real.sqrt l⌉₊
let A := (K:ℝ)*l
∀ (n : ℕ) (γ : Fin n → ℝ),
  (∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
    if T ≤ y ∧ y ≤ T+(K:ℝ) then mult y else 0) →
let I := (Finset.univ : Finset (Fin n))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let b : ℤ → ℝ → ℂ := fun r d =>
  ∫ x : ℝ, ((g (x+d)*g (x-d):ℝ):ℂ) * e (-2*Real.pi*(r:ℝ)*x)
let B : ℤ → ℝ → ℂ := fun r t =>
  ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ |γ i-γ j| ≤ 2 then
    b r ((γ i-γ j)/2) * e (t*(γ i+γ j) + 2*Real.pi*(r:ℝ)*((γ i+γ j)/2-T-1/2))
    else 0
let U : ℝ → ℂ := fun x => ∑ i ∈ I, e (x * γ i)
let V : ℤ → ℝ → ℝ := fun r t =>
  (∫ x in Set.Icc (-Real.pi) Real.pi, ‖U (t+2*Real.pi*(r:ℝ)+x)‖^2)/(2*Real.pi)
let W : ℕ → ℕ → ℝ → ℝ := fun m s t =>
  ∑ r ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), V r t / (1+|(r:ℝ)|)^s
∀ L : ℝ, (∀ r : ℤ, V r L ≤ C*A*l) ∧
  ‖B 0 L‖ ≤ C*(A+W ⌈l^(1/5:ℝ)⌉₊ 6 L) ∧
  (∑ r ∈ (Finset.Icc (-(R:ℤ)) (R:ℤ)).erase 0, ‖B r L‖) ≤ C*(A+W R 3 L)) := by
  exact TriangleSR3.sr3_solve
