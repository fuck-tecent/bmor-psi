import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Major.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

open scoped BigOperators

namespace Q27MaxTrack4

open scoped BigOperators
open Q27MaxCore Finset Filter

private lemma h4_div_add_mod (n q : ℕ) : q * (n / q) + Nat.mod n q = n := Nat.div_add_mod n q

private lemma h4_mod_lt (n : ℕ) {q : ℕ} (hq : 0 < q) : Nat.mod n q < q := Nat.mod_lt n hq

private lemma h4_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma h4_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma h4_e_zero : e 0 = 1 := by simp [e]

private lemma h4_e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(n : ℝ) = ↑n * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I n

private lemma h4_e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [h4_e_add, h4_e_int, mul_one]

private lemma h4_norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hre : z.re = Real.cos θ - 1 := by simp [z, Complex.exp_ofReal_mul_I_re]
  have him : z.im = Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖z‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc; linarith
    nlinarith
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := θ / 2)
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]
    simpa [sq_abs] using h2
  have hle : ‖z‖ ^ 2 ≤ |θ| ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [norm_nonneg z, abs_nonneg θ]

private lemma h4_norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← h4_e_add, add_sub_cancel]
  rw [hfac, norm_mul, h4_norm_e, one_mul]
  have heq : e (x - y) = Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [heq]
  calc ‖Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := h4_norm_exp_I_sub_one _
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_pos (by positivity)]

private lemma h4_continuous_e : Continuous e := by unfold e; fun_prop

private lemma h4_continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h4_continuous_integrand (P : QuadParams) (T : ℕ) :
    Continuous (P.integrand T) := by
  unfold QuadParams.integrand QuadParams.S QuadParams.Psum
  refine Continuous.mul (Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_) ?_
  · exact h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ => h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ => h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ => h4_continuous_e.comp (by fun_prop)
  · exact h4_continuous_finset_sum _ _ fun _ _ =>
      continuous_const.mul (h4_continuous_e.comp (by fun_prop))

private lemma h4_abel_sum (E f : ℕ → ℂ) (hE0 : E 0 = 0) (N : ℕ) :
    ∑ k ∈ range N, (E (k + 1) - E k) * f (k + 1) =
      E N * f (N + 1) - ∑ k ∈ range N, E (k + 1) * (f (k + 2) - f (k + 1)) := by
  induction N with
  | zero => simp [hE0]
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

private lemma h4_V_pos (P : QuadParams) : 0 < P.V := by
  unfold QuadParams.V QuadParams.A; have := P.hD; omega

private lemma h4_tendsto_two_mul_nat :
    Tendsto (fun T : ℕ => 2 * (T : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b; obtain ⟨N, hN⟩ := exists_nat_gt b
  exact ⟨N, fun n hn => by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith⟩

private lemma h4_tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp h4_tendsto_two_mul_nat

private lemma h4_eventually_L_ge (M : ℝ) : ∀ᶠ T : ℕ in atTop, M ≤ L T :=
  (tendsto_atTop.mp h4_tendsto_L) M

private lemma h4_eventually_L_rpow_le (k α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (L T) ^ k ≤ ε * (T : ℝ) ^ α := by
  set c : ℝ := ε / (2 : ℝ) ^ α
  have h1 := h4_tendsto_two_mul_nat.eventually
    ((isLittleO_log_rpow_rpow_atTop k hα).bound (by positivity : 0 < c))
  filter_upwards [h1, eventually_ge_atTop 2] with T hT hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h2T : (1 : ℝ) < 2 * (T : ℝ) := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    linarith
  have hLpos : 0 < L T := Real.log_pos h2T
  change ‖(L T) ^ k‖ ≤ c * ‖(2 * (T : ℝ)) ^ α‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos k),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) α),
    Real.mul_rpow (by norm_num) hTpos.le] at hT
  have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
  calc (L T) ^ k ≤ c * ((2 : ℝ) ^ α * (T : ℝ) ^ α) := hT
    _ = ε * (T : ℝ) ^ α := by dsimp [c]; field_simp [h2α]

private lemma h4_interval_sum_split (g : ℝ → ℂ) (hg : Continuous g) (a : ℝ) (N : ℕ) :
    ∫ t in a..(a + (N : ℝ)), g t =
      ∑ k ∈ range N, ∫ t in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), g t := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

private lemma h4_mod_injOn (M rem q : ℕ) (hrem : rem ≤ q) :
    Set.InjOn (fun n => Nat.mod n q) (Ioc M (M + rem) : Set ℕ) := by
  have haux : ∀ n₁ n₂ : ℕ, M < n₁ → n₁ ≤ n₂ → n₂ ≤ M + rem →
      Nat.mod n₁ q = Nat.mod n₂ q → n₁ = n₂ := by
    intro n₁ n₂ h1 hle h2 hmod
    have hd1 := h4_div_add_mod n₁ q
    have hd2 := h4_div_add_mod n₂ q
    have hmul : q * (n₂ / q - n₁ / q) = n₂ - n₁ := by
      have hdle : n₁ / q ≤ n₂ / q := Nat.div_le_div_right hle
      zify [hle, hdle] at hd1 hd2 ⊢; linarith
    have hq0 : n₂ / q - n₁ / q = 0 := by
      by_contra hne
      have : q ≤ q * (n₂ / q - n₁ / q) := Nat.le_mul_of_pos_right q (by omega)
      omega
    rw [hq0, mul_zero] at hmul; omega
  intro n₁ hn₁ n₂ hn₂ hmod
  rw [mem_coe, mem_Ioc] at hn₁ hn₂
  rcases le_total n₁ n₂ with hle | hle
  · exact haux n₁ n₂ hn₁.1 hle hn₂.2 hmod
  · exact (haux n₂ n₁ hn₂.1 hle hn₁.2 hmod.symm).symm

private lemma h4_count_mod_partial (M rem q r : ℕ) (hrem : rem ≤ q) :
    ((Ioc M (M + rem)).filter (fun n => Nat.mod n q = r)).card ≤ 1 :=
  card_le_one.mpr fun _ h1 _ h2 =>
    h4_mod_injOn M rem q hrem (mem_filter.mp h1).1 (mem_filter.mp h2).1
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)

private lemma h4_count_mod_block (M q r : ℕ) (hr : r < q) :
    ((Ioc M (M + q)).filter (fun n => Nat.mod n q = r)).card = 1 := by
  have hle := h4_count_mod_partial M q q r le_rfl
  have hsub : (Ioc M (M + q)).image (fun n => Nat.mod n q) ⊆ range q := fun x hx => by
    obtain ⟨n, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (h4_mod_lt n (by omega))
  have hcard : ((Ioc M (M + q)).image (fun n => Nat.mod n q)).card = q := by
    rw [card_image_of_injOn (h4_mod_injOn M q q le_rfl)]; simp
  have heq : (Ioc M (M + q)).image (fun n => Nat.mod n q) = range q :=
    eq_of_subset_of_card_le hsub (by simp [hcard])
  obtain ⟨n, hn, hmod⟩ := mem_image.mp (by rw [heq]; exact mem_range.mpr hr)
  have hge : 1 ≤ ((Ioc M (M + q)).filter (fun n => Nat.mod n q = r)).card :=
    card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, hmod⟩⟩
  omega

private lemma h4_count_mod_mul (T m q r : ℕ) (hr : r < q) :
    ((Ioc T (T + q * m)).filter (fun n => Nat.mod n q = r)).card = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hunion : Ioc T (T + q * (k + 1)) = Ioc T (T + q * k) ∪ Ioc (T + q * k) (T + q * k + q) := by
      rw [mul_add, mul_one]; ext n; simp only [mem_Ioc, mem_union]; omega
    have hdisj : Disjoint ((Ioc T (T + q * k)).filter (fun n => Nat.mod n q = r))
        ((Ioc (T + q * k) (T + q * k + q)).filter (fun n => Nat.mod n q = r)) :=
      disjoint_left.mpr fun _ h1 h2 => by
        have := (mem_Ioc.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
    rw [hunion, filter_union, card_union_of_disjoint hdisj, ih, h4_count_mod_block _ q r hr]

private noncomputable def h4_countAP (T k q r : ℕ) : ℝ :=
  (((Ioc T (T + k)).filter (fun n => Nat.mod n q = r)).card : ℝ)

private lemma h4_countAP_zero (T q r : ℕ) : h4_countAP T 0 q r = 0 := by simp [h4_countAP]

private lemma h4_countAP_approx (T k q r : ℕ) (hr : r < q) :
    |h4_countAP T k q r - (k : ℝ) / q| ≤ 1 := by
  set m : ℕ := k / q
  set rem : ℕ := Nat.mod k q
  have hk_eq : q * m + rem = k := h4_div_add_mod k q
  have hrem_lt : rem < q := h4_mod_lt k (by omega)
  have hunion : Ioc T (T + k) = Ioc T (T + q * m) ∪ Ioc (T + q * m) (T + q * m + rem) := by
    ext n; simp only [mem_Ioc, mem_union]; omega
  have hdisj : Disjoint ((Ioc T (T + q * m)).filter (fun n => Nat.mod n q = r))
      ((Ioc (T + q * m) (T + q * m + rem)).filter (fun n => Nat.mod n q = r)) :=
    disjoint_left.mpr fun _ h1 h2 => by
      have := (mem_Ioc.mp (mem_filter.mp h1).1).2; have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
  set c_rem := ((Ioc (T + q * m) (T + q * m + rem)).filter (fun n => Nat.mod n q = r)).card
  have hcard_eq : ((Ioc T (T + k)).filter (fun n => Nat.mod n q = r)).card = m + c_rem := by
    rw [hunion, filter_union, card_union_of_disjoint hdisj, h4_count_mod_mul T m q r hr]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hkq : (k : ℝ) / q = (m : ℝ) + (rem : ℝ) / q := by
    have hkr : (k : ℝ) = (q : ℝ) * m + rem := by exact_mod_cast hk_eq.symm
    rw [hkr]; field_simp [hqpos.ne']
  have hdiff : h4_countAP T k q r - (k : ℝ) / q = (c_rem : ℝ) - (rem : ℝ) / q := by
    unfold h4_countAP; rw [hcard_eq, hkq]; push_cast; ring
  rw [hdiff, abs_le]
  have hrem_le1 : (rem : ℝ) / q ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hrem_lt.le)
  have hc_le1 : (c_rem : ℝ) ≤ 1 := by exact_mod_cast h4_count_mod_partial _ rem q r hrem_lt.le
  constructor <;> linarith [show (0 : ℝ) ≤ (rem : ℝ) / q by positivity, show (0 : ℝ) ≤ c_rem by positivity]

private lemma h4_countAP_sum_eq_diff (T q r : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), f n =
    ∑ k ∈ range T, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f (T + k + 1) := by
  have hgen : ∀ N : ℕ,
      ∑ n ∈ (Ioc T (T + N)).filter (fun n => Nat.mod n q = r), f n =
      ∑ k ∈ range N, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f (T + k + 1) := by
    intro N; induction N with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← ih]
      have hIoc : Ioc T (T + (m + 1)) = insert (T + m + 1) (Ioc T (T + m)) := by
        ext n; simp only [mem_Ioc, mem_insert]; omega
      have hnm : T + m + 1 ∉ Ioc T (T + m) := by simp only [mem_Ioc]; omega
      have hstep : h4_countAP T (m + 1) q r - h4_countAP T m q r =
          if Nat.mod (T + m + 1) q = r then 1 else 0 := by
        unfold h4_countAP; rw [hIoc, filter_insert]
        split_ifs with hc
        · rw [card_insert_of_notMem (fun hm => hnm (mem_filter.mp hm).1)]; push_cast; ring
        · ring
      rw [hstep, hIoc, filter_insert]
      split_ifs with hc
      · rw [sum_insert (fun hm => hnm (mem_filter.mp hm).1)]; push_cast; ring
      · simp
  simpa [show T + T = 2 * T by omega] using hgen T

private lemma h4_f_diff_le (P : QuadParams) (b : ℤ) (T : ℕ) (hT : 1 ≤ T)
    (x y : ℝ) (hx1 : (T : ℝ) ≤ x) (hx2 : x ≤ 2 * T)
    (hy1 : (T : ℝ) ≤ y) (hy2 : y ≤ 2 * T + 1) (hxy : |y - x| ≤ 1) :
    |P.f b y - P.f b x| ≤ (5 * (P.A : ℝ) + |(b : ℝ)|) * T := by
  rw [show P.f b y - P.f b x = (y - x) * ((P.A : ℝ) * (y + x) + b) by unfold QuadParams.f; ring, abs_mul]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlin : |(P.A : ℝ) * (y + x) + b| ≤ (5 * (P.A : ℝ) + |(b : ℝ)|) * T := by
    calc |(P.A : ℝ) * (y + x) + b| ≤ |(P.A : ℝ) * (y + x)| + |(b : ℝ)| := abs_add_le _ _
      _ = (P.A : ℝ) * (y + x) + |(b : ℝ)| := by rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      _ ≤ (5 * (P.A : ℝ) + |(b : ℝ)|) * T := by nlinarith [abs_nonneg (b : ℝ), show (0 : ℝ) ≤ P.A by positivity]
  exact (mul_le_mul hxy hlin (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma h4_S_class_approx (P : QuadParams) (b : ℤ) (T q r : ℕ) (β : ℝ)
    (hT : 1 ≤ T) (hr : r < q) :
    ‖(∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ))) -
      (1 / (q : ℂ)) * P.Iint b T β‖ ≤
      1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2 := by
  set M_f : ℝ := 5 * (P.A : ℝ) + |(b : ℝ)|
  set g : ℝ → ℂ := fun x => e (β * P.f b x)
  set f_seq : ℕ → ℂ := fun k => g ((T + k : ℕ) : ℝ)
  set E : ℕ → ℂ := fun k => ((h4_countAP T k q r - (k : ℝ) / q : ℝ) : ℂ)
  have hE0 : E 0 = 0 := by simp [E, h4_countAP_zero]
  have hEnorm : ∀ k : ℕ, ‖E k‖ ≤ 1 := fun k => by
    dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs]; exact h4_countAP_approx T k q r hr
  have hrew : ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), g (n : ℝ) =
      ∑ k ∈ range T, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f_seq (k + 1) :=
    (h4_countAP_sum_eq_diff T q r (fun n => g (n : ℝ))).trans (sum_congr rfl fun _ _ => by congr 1)
  rw [hrew]
  have hsplit : ∑ k ∈ range T, ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) * f_seq (k + 1) =
      (∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)) +
      (1 / (q : ℂ)) * (∑ k ∈ range T, f_seq (k + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hinc : ((h4_countAP T (k + 1) q r - h4_countAP T k q r : ℝ) : ℂ) =
        (E (k + 1) - E k) + 1 / (q : ℂ) := by dsimp [E]; push_cast; field_simp [hqne]; ring
    rw [hinc]; ring
  rw [hsplit, show (∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)) +
      (1 / (q : ℂ)) * (∑ k ∈ range T, f_seq (k + 1)) - (1 / (q : ℂ)) * P.Iint b T β =
      (∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)) +
      (1 / (q : ℂ)) * ((∑ k ∈ range T, f_seq (k + 1)) - P.Iint b T β) by ring]
  have hA : ‖∑ k ∈ range T, (E (k + 1) - E k) * f_seq (k + 1)‖ ≤
      1 + 2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
    rw [h4_abel_sum E f_seq hE0 T]
    have ht1 : ‖E T * f_seq (T + 1)‖ ≤ 1 := by rw [norm_mul, h4_norm_e, mul_one]; exact hEnorm T
    have ht2 : ‖∑ k ∈ range T, E (k + 1) * (f_seq (k + 2) - f_seq (k + 1))‖ ≤
        2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
      calc ‖∑ k ∈ range T, E (k + 1) * (f_seq (k + 2) - f_seq (k + 1))‖
          ≤ ∑ k ∈ range T, ‖E (k + 1) * (f_seq (k + 2) - f_seq (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range T, (2 * Real.pi * M_f * |β| * T) := sum_le_sum fun k hk => by
            have hklt : k < T := mem_range.mp hk; rw [norm_mul]
            have h1 := h4_norm_e_sub_e (β * P.f b ((T + (k + 2) : ℕ) : ℝ))
              (β * P.f b ((T + (k + 1) : ℕ) : ℝ))
            have harg : |β * P.f b ((T + (k + 2) : ℕ) : ℝ) - β * P.f b ((T + (k + 1) : ℕ) : ℝ)| ≤
                |β| * (M_f * T) := by
              rw [← mul_sub, abs_mul]
              refine mul_le_mul_of_nonneg_left (h4_f_diff_le P b T hT _ _
                (by exact_mod_cast (by omega : T ≤ T + (k + 1)))
                (by exact_mod_cast (by omega : T + (k + 1) ≤ 2 * T))
                (by exact_mod_cast (by omega : T ≤ T + (k + 2)))
                (by exact_mod_cast (by omega : T + (k + 2) ≤ 2 * T + 1))
                (by rw [show ((T + (k + 2) : ℕ) : ℝ) - ((T + (k + 1) : ℕ) : ℝ) = 1 by push_cast; ring, abs_one]))
                (abs_nonneg _)
            have hd : ‖f_seq (k + 2) - f_seq (k + 1)‖ ≤ 2 * Real.pi * M_f * |β| * T := by
              calc ‖f_seq (k + 2) - f_seq (k + 1)‖ ≤ 2 * Real.pi * (|β| * (M_f * T)) :=
                    h1.trans (mul_le_mul_of_nonneg_left harg (by positivity))
                _ = 2 * Real.pi * M_f * |β| * T := by ring
            exact (mul_le_mul (hEnorm (k + 1)) hd (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        _ = 2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  have hB : ‖(1 / (q : ℂ)) * ((∑ k ∈ range T, f_seq (k + 1)) - P.Iint b T β)‖ ≤
      2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
    have hcont : Continuous g := by dsimp [g, QuadParams.f]; exact h4_continuous_e.comp (by fun_prop)
    have hsplitI := h4_interval_sum_split g hcont (T : ℝ) T
    rw [show (T : ℝ) + (T : ℝ) = 2 * T by ring] at hsplitI
    have hIeq : P.Iint b T β =
        ∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), g x := hsplitI
    rw [hIeq]
    have hsub : (∑ k ∈ range T, f_seq (k + 1)) -
        ∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), g x =
        ∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hc : ∫ _x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), f_seq (k + 1) = f_seq (k + 1) := by
        rw [intervalIntegral.integral_const,
          show ((T : ℝ) + ((k + 1 : ℕ) : ℝ)) - ((T : ℝ) + k) = 1 by push_cast; ring, one_smul]
      conv_lhs => rw [← hc]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    rw [hsub, norm_mul]
    have hq_inv : ‖(1 : ℂ) / (q : ℂ)‖ ≤ 1 := by
      rw [one_div, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    have hsum_le : ‖∑ k ∈ range T,
        ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x)‖ ≤
        2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by
      calc ‖∑ k ∈ range T, ∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x)‖
          ≤ ∑ k ∈ range T, ‖∫ x in ((T : ℝ) + k)..((T : ℝ) + ((k + 1 : ℕ) : ℝ)), (f_seq (k + 1) - g x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ range T, (2 * Real.pi * M_f * |β| * T) := sum_le_sum fun k hk => by
            have hklt : k < T := mem_range.mp hk
            have hb : ∀ x ∈ Set.uIoc ((T : ℝ) + k) ((T : ℝ) + ((k + 1 : ℕ) : ℝ)),
                ‖f_seq (k + 1) - g x‖ ≤ 2 * Real.pi * M_f * |β| * T := fun x hx => by
              rw [Set.uIoc_of_le (by push_cast; linarith)] at hx
              have h1 := h4_norm_e_sub_e (β * P.f b ((T + (k + 1) : ℕ) : ℝ)) (β * P.f b x)
              have hk1r : ((k + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : k + 1 ≤ T)
              have hcast : ((T + (k + 1) : ℕ) : ℝ) = (T : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
              have harg : |β * P.f b ((T + (k + 1) : ℕ) : ℝ) - β * P.f b x| ≤ |β| * (M_f * T) := by
                rw [← mul_sub, abs_mul]
                refine mul_le_mul_of_nonneg_left (h4_f_diff_le P b T hT x _
                  (by linarith [hx.1, show (0 : ℝ) ≤ k by positivity])
                  (by linarith [hx.2])
                  (by exact_mod_cast (by omega : T ≤ T + (k + 1)))
                  (by exact_mod_cast (by omega : T + (k + 1) ≤ 2 * T + 1))
                  (by rw [abs_le]; have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
                      constructor <;> linarith [hx.1, hx.2])) (abs_nonneg _)
              calc ‖f_seq (k + 1) - g x‖ ≤ 2 * Real.pi * (|β| * (M_f * T)) :=
                    h1.trans (mul_le_mul_of_nonneg_left harg (by positivity))
                _ = 2 * Real.pi * M_f * |β| * T := by ring
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
            have hlen : |((T : ℝ) + ((k + 1 : ℕ) : ℝ)) - ((T : ℝ) + k)| = 1 := by
              rw [show ((T : ℝ) + ((k + 1 : ℕ) : ℝ)) - ((T : ℝ) + k) = 1 by push_cast; ring, abs_one]
            simpa [hlen] using hint
        _ = 2 * Real.pi * M_f * |β| * (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    exact (mul_le_mul hq_inv hsum_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  linarith [(norm_add_le _ _).trans (add_le_add hA hB)]

private lemma h4_S_major_approx (P : QuadParams) (b : ℤ) (T a q : ℕ) (β : ℝ)
    (hT : 1 ≤ T) (hq : 1 ≤ q) :
    ‖P.S b T ((a : ℝ) / q + β) - (P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖ ≤
      (q : ℝ) * (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) := by
  have hS_nat : P.S b T ((a : ℝ) / q + β) =
      ∑ n ∈ Ioc T (2 * T), e (((a : ℝ) / q + β) * (P.fInt b (n : ℤ) : ℝ)) := by
    unfold QuadParams.S; symm
    refine sum_nbij (fun n : ℕ => (n : ℤ))
      (fun n hn => by rw [mem_Ioc] at hn ⊢; constructor <;> exact_mod_cast (by omega : _))
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun t ht => by
        rw [mem_coe, mem_Ioc] at ht
        exact ⟨t.toNat, by rw [mem_coe, mem_Ioc]; omega, Int.toNat_of_nonneg (by omega)⟩)
      (fun _ _ => rfl)
  rw [hS_nat]
  rw [← sum_fiberwise_of_maps_to (fun n (_ : n ∈ Ioc T (2 * T)) =>
    mem_range.mpr (h4_mod_lt n (q := q) (by omega)))]
  have hsplit_S : ∑ r ∈ range q, ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r),
        e (((a : ℝ) / q + β) * (P.fInt b (n : ℤ) : ℝ)) =
      ∑ r ∈ range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) *
        ∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ)) := by
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hdiv : q * (n / q) + r = n := by rw [← (mem_filter.mp hn).2]; exact h4_div_add_mod n q
    have hfc : (P.fInt b (n : ℤ) : ℝ) = P.f b (n : ℝ) := by
      unfold QuadParams.fInt QuadParams.f; push_cast; ring
    have hdiff_int : ∃ m : ℤ, P.fInt b (n : ℤ) - P.fInt b (r : ℤ) = (q : ℤ) * m := by
      refine ⟨((n / q : ℕ) : ℤ) * ((P.A : ℤ) * ((n : ℤ) + r) + b), ?_⟩
      unfold QuadParams.fInt
      have hdivz : (n : ℤ) - r = (q : ℤ) * ((n / q : ℕ) : ℤ) := by
        have : (q : ℤ) * ((n / q : ℕ) : ℤ) + r = n := by exact_mod_cast hdiv
        linarith
      calc (P.A : ℤ) * (n : ℤ) ^ 2 + b * n - ((P.A : ℤ) * (r : ℤ) ^ 2 + b * r)
          = ((n : ℤ) - r) * ((P.A : ℤ) * ((n : ℤ) + r) + b) := by ring
        _ = (q : ℤ) * (((n / q : ℕ) : ℤ) * ((P.A : ℤ) * ((n : ℤ) + r) + b)) := by rw [hdivz]; ring
    obtain ⟨m, hm⟩ := hdiff_int
    have harg : ((a : ℝ) / q + β) * (P.fInt b (n : ℤ) : ℝ) =
        ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q + β * P.f b (n : ℝ)) + (((a : ℤ) * m : ℤ) : ℝ) := by
      have hmr : (P.fInt b (n : ℤ) : ℝ) = (P.fInt b (r : ℤ) : ℝ) + (q : ℝ) * m := by
        have : (P.fInt b (n : ℤ) : ℝ) - (P.fInt b (r : ℤ) : ℝ) = (q : ℝ) * m := by exact_mod_cast hm
        linarith
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [add_mul, hfc]
      have h1 : (a : ℝ) / q * P.f b (n : ℝ) =
          (a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q + (a : ℝ) * m := by
        rw [← hfc, hmr]; field_simp [hqne]
      push_cast; linarith
    rw [harg, h4_e_add_int, h4_e_add]
  rw [hsplit_S]
  have hmain_eq : (P.Gsum b a q / (q : ℂ)) * P.Iint b T β =
      ∑ r ∈ range q, e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) * ((1 / (q : ℂ)) * P.Iint b T β) := by
    unfold QuadParams.Gsum; rw [← sum_mul]; ring
  rw [hmain_eq, ← sum_sub_distrib]
  calc ‖∑ r ∈ range q, (e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) *
          (∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ))) -
        e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) * ((1 / (q : ℂ)) * P.Iint b T β))‖
      ≤ ∑ r ∈ range q, ‖e ((a : ℝ) * (P.fInt b (r : ℤ) : ℝ) / q) *
          ((∑ n ∈ (Ioc T (2 * T)).filter (fun n => Nat.mod n q = r), e (β * P.f b (n : ℝ))) -
            (1 / (q : ℂ)) * P.Iint b T β)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => by rw [mul_sub])
    _ ≤ ∑ _r ∈ range q, (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) :=
        sum_le_sum fun r hr => by
          rw [norm_mul, h4_norm_e, one_mul]
          exact h4_S_class_approx P b T q r β hT (mem_range.mp hr)
    _ = (q : ℝ) * (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) := by
        rw [sum_const, card_range, nsmul_eq_mul]

private lemma h4_norm_S_le (P : QuadParams) (b : ℤ) (T : ℕ) (α : ℝ) : ‖P.S b T α‖ ≤ T := by
  unfold QuadParams.S
  calc ‖∑ t ∈ Ioc (T : ℤ) (2 * (T : ℤ)), e (α * (P.fInt b t : ℝ))‖
      ≤ ∑ _t ∈ Ioc (T : ℤ) (2 * (T : ℤ)), (1 : ℝ) :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (h4_norm_e _).le)
    _ = ((Ioc (T : ℤ) (2 * (T : ℤ))).card : ℝ) := by simp
    _ = T := by have : (Ioc (T : ℤ) (2 * (T : ℤ))).card = T := by rw [Int.card_Ioc]; omega
                exact_mod_cast this

private lemma h4_norm_Gsum_le (P : QuadParams) (b : ℤ) (a q : ℕ) : ‖P.Gsum b a q‖ ≤ q := by
  unfold QuadParams.Gsum
  exact ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => (h4_norm_e _).le)).trans (by simp)

private lemma h4_norm_Iint_le (P : QuadParams) (b : ℤ) (T : ℕ) (β : ℝ) : ‖P.Iint b T β‖ ≤ T := by
  unfold QuadParams.Iint
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (f := fun x => e (β * P.f b x)) (a := (T : ℝ)) (b := 2 * T) (fun _ _ => (h4_norm_e _).le)
  have hlen : |2 * (T : ℝ) - T| = T := by rw [show 2 * (T : ℝ) - T = T by ring, abs_of_nonneg (by positivity)]
  simpa [hlen] using h1

private lemma h4_norm_Smodel_le (P : QuadParams) (b : ℤ) (T a q : ℕ) (β : ℝ) (hq : 1 ≤ q) :
    ‖(P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖ ≤ T := by
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have hG : ‖P.Gsum b a q‖ / q ≤ 1 :=
    (div_le_one (by exact_mod_cast (by omega : 0 < q))).mpr (h4_norm_Gsum_le P b a q)
  exact (mul_le_mul hG (h4_norm_Iint_le P b T β) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

private lemma h4_norm_Psum_le (P : QuadParams) (T : ℕ) (α : ℝ) (hU : 1 ≤ P.U T)
    (hL : 0 < L T) (hw : P.Bounded T) :
    ‖P.Psum T α‖ ≤ 3 * (P.U T : ℝ) * (L T)^3 := by
  unfold QuadParams.Psum
  set S := Icc (0 : ℤ) ((P.U T : ℕ) : ℤ)
  have hc : (S.card : ℝ) ≤ 3 * (P.U T : ℝ) := by
    have hc' : S.card ≤ 3 * P.U T := by
      unfold S
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc'
  calc
    _ ≤ ∑ n ∈ S, ‖P.w T n * e (-(n : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (L T)^3 := sum_le_sum fun n hn => by
      rw [norm_mul, h4_norm_e, mul_one]
      exact hw n hn
    _ = (S.card : ℝ) * (L T)^3 := by simp
    _ ≤ 3 * (P.U T : ℝ) * (L T)^3 := mul_le_mul_of_nonneg_right hc (by positivity)

private noncomputable def h4_arcPairs (T : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (Qcut T)).biUnion fun q => ((range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))

private lemma h4_majorSet_eq_biUnion (T : ℕ) :
    majorSet T = ⋃ p ∈ h4_arcPairs T, majorArc T p.2 p.1 := by
  ext x; simp only [majorSet, h4_arcPairs, Set.mem_iUnion, mem_biUnion, mem_image]
  exact ⟨fun ⟨q, hq, a, ha, hx⟩ => ⟨(q, a), ⟨q, hq, a, ha, rfl⟩, hx⟩,
    fun ⟨⟨q, a⟩, ⟨q', hq', a', ha', heq⟩, hx⟩ => by
      have h1 : q' = q := congrArg Prod.fst heq
      have h2 : a' = a := congrArg Prod.snd heq
      subst h1; subst h2; exact ⟨q', hq', a', ha', hx⟩⟩

private lemma h4_sum_arcPairs {β : Type*} [AddCommMonoid β] (T : ℕ) (F : ℕ → ℕ → β) :
    ∑ p ∈ h4_arcPairs T, F p.1 p.2 =
      ∑ q ∈ Icc 1 (Qcut T), ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), F q a := by
  unfold h4_arcPairs
  rw [sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image fun _ _ _ _ h => congrArg Prod.snd h
  · intro _ _ _ _ hne; rw [Function.onFun, disjoint_left]; intro _ h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
    exact hne (congrArg Prod.fst heq).symm

private lemma h4_card_arcPairs_le (T : ℕ) : (h4_arcPairs T).card ≤ (Qcut T) ^ 2 := by
  rw [show (h4_arcPairs T).card = ∑ p ∈ h4_arcPairs T, (1 : ℕ) by simp,
    h4_sum_arcPairs T (fun _ _ => (1 : ℕ))]
  calc ∑ q ∈ Icc 1 (Qcut T), ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), (1 : ℕ)
      ≤ ∑ _q ∈ Icc 1 (Qcut T), Qcut T := sum_le_sum fun q hq => by
        simp only [sum_const, smul_eq_mul, mul_one]
        exact ((card_filter_le _ _).trans_eq (card_range q)).trans (mem_Icc.mp hq).2
    _ = (Qcut T) ^ 2 := by simp [sq]

private lemma h4_measurableSet_majorSet (T : ℕ) : MeasurableSet (majorSet T) := by
  rw [h4_majorSet_eq_biUnion]; exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma h4_majorSet_subset (T : ℕ) (hΔpos : 0 < Δ T) (_hQ1 : 1 ≤ Qcut T)
    (hsep : 3 * Δ T ≤ 1 / (Qcut T : ℝ)) :
    majorSet T ⊆ Set.Ioc (-2 * Δ T) (1 - 2 * Δ T) := by
  intro x hx; rw [majorSet] at hx; simp only [Set.mem_iUnion] at hx
  obtain ⟨q, hq, a, ha, hmem⟩ := hx
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1; have hqQ : q ≤ Qcut T := (mem_Icc.mp hq).2
  have haq : a < q := mem_range.mp (mem_filter.mp ha).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ha_le : (a : ℝ) / q ≤ 1 - 1 / (Qcut T : ℝ) := by
    have h1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
    have h2 : (a : ℝ) / q ≤ 1 - 1 / q := by rw [le_sub_iff_add_le, ← add_div, div_le_one hqpos]; linarith
    have h3 : 1 / (Qcut T : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hqpos (by exact_mod_cast hqQ)
    linarith
  exact ⟨by linarith [hmem.1, show (0 : ℝ) ≤ (a : ℝ) / q by positivity], by linarith [hmem.2]⟩

private lemma h4_majorArcs_pairwiseDisjoint (T : ℕ) (_hQ1 : 1 ≤ Qcut T)
    (hsep : 2 * Δ T < 1 / ((Qcut T : ℝ) ^ 2)) :
    Set.PairwiseDisjoint (h4_arcPairs T : Set (ℕ × ℕ)) (fun p => majorArc T p.2 p.1) := by
  intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_coe, h4_arcPairs, mem_biUnion] at hp₁ hp₂
  obtain ⟨q₁, hq₁, hp₁'⟩ := hp₁; obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp hp₁'
  obtain ⟨q₂, hq₂, hp₂'⟩ := hp₂; obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hp₂'
  have hq₁1 : 1 ≤ q₁ := (mem_Icc.mp hq₁).1; have hq₁Q : q₁ ≤ Qcut T := (mem_Icc.mp hq₁).2
  have hq₂1 : 1 ≤ q₂ := (mem_Icc.mp hq₂).1; have hq₂Q : q₂ ≤ Qcut T := (mem_Icc.mp hq₂).2
  have hcop₁ : Nat.Coprime a₁ q₁ := (mem_filter.mp ha₁).2
  have hcop₂ : Nat.Coprime a₂ q₂ := (mem_filter.mp ha₂).2
  have hcross_ne : a₁ * q₂ ≠ a₂ * q₁ := fun heq => by
    have h1 : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have h2 : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hqq : q₁ = q₂ := Nat.dvd_antisymm h1 h2; subst hqq
    have haa : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) heq; subst haa
    exact hne rfl
  have hnum : (1 : ℝ) ≤ |((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)| := by
    have hz : ((a₁ * q₂ : ℕ) : ℤ) ≠ ((a₂ * q₁ : ℕ) : ℤ) := by exact_mod_cast hcross_ne
    have habs : (1 : ℤ) ≤ |((a₁ * q₂ : ℕ) : ℤ) - ((a₂ * q₁ : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hz)
    exact_mod_cast habs
  have hq₁pos : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂pos : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hdist_ge : 1 / ((Qcut T : ℝ) ^ 2) ≤ |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂| := by
    rw [show (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ =
      (((a₁ * q₂ : ℕ) : ℝ) - ((a₂ * q₁ : ℕ) : ℝ)) / ((q₁ : ℝ) * q₂) by
        push_cast; field_simp [hq₁pos.ne', hq₂pos.ne'],
      abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
    have hden_le : (q₁ : ℝ) * q₂ ≤ (Qcut T : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ Qcut T := by exact_mod_cast hq₁Q
      have h2 : (q₂ : ℝ) ≤ Qcut T := by exact_mod_cast hq₂Q
      nlinarith
    exact (one_div_le_one_div_of_le (mul_pos hq₁pos hq₂pos) hden_le).trans
      (div_le_div_of_nonneg_right hnum (mul_pos hq₁pos hq₂pos).le)
  have hdist_le : |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂| ≤ 2 * Δ T := by
    rw [abs_le]; constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  linarith

private lemma h4_four_factor_diff (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℂ) :
    x₁ * x₂ * x₃ * x₄ - y₁ * y₂ * y₃ * y₄ =
      (x₁ - y₁) * x₂ * x₃ * x₄ + y₁ * (x₂ - y₂) * x₃ * x₄ +
      y₁ * y₂ * (x₃ - y₃) * x₄ + y₁ * y₂ * y₃ * (x₄ - y₄) := by ring

private lemma h4_model_factor (w q g₁ g₂ g₃ i₁ i₂ i₃ j : ℂ) (hq : q ≠ 0) :
    w * g₁ * g₂ * g₃ / q ^ 3 * (i₁ * i₂ * i₃ * j) =
      (g₁ / q * i₁) * (g₂ / q * i₂) * (g₃ / q * i₃) * (w * j) := by
  field_simp [hq]

theorem major_arc_total_approx (P : QuadParams) (M : ℕ → ℕ → ℂ)
    (h_bounded : ∀ᶠ T : ℕ in atTop, P.Bounded T)
    (h_major : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Δ T →
        ‖P.Psum T ((a : ℝ) / q + β) - M q a * P.Jint T β‖ ≤
          C * (T : ℝ)^2 / (L T)^110) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in Filter.atTop,
      ‖(∫ α in Q27MaxCore.majorSet T, P.integrand T α) -
        (∑ q ∈ Finset.Icc 1 (Q27MaxCore.Qcut T), P.cq M q) * P.archMain T‖ ≤
        C * (T : ℝ) ^ 3 * (Q27MaxCore.L T) ^ (-50 : ℝ) ∧
      Q27MaxCore.majorSet T ⊆ Set.Ioc (-2 * Q27MaxCore.Δ T) (1 - 2 * Q27MaxCore.Δ T) ∧
      MeasurableSet (Q27MaxCore.majorSet T) ∧
      MeasureTheory.IntegrableOn (P.integrand T)
        (Set.Ioc (-2 * Q27MaxCore.Δ T) (1 - 2 * Q27MaxCore.Δ T)) := by
  obtain ⟨C_P, hCP_pos, hP_approx⟩ := h_major
  have hVpos : (0 : ℝ) < P.V := by exact_mod_cast h4_V_pos P
  set B₁ : ℝ := 1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(P.b₁ : ℝ)|)
  set B₂ : ℝ := 1 + 4 * Real.pi * (5 * (P.trip.A : ℝ) + |(P.b₂ : ℝ)|)
  set B₃ : ℝ := 1 + 4 * Real.pi * (5 * (P.trip4.A : ℝ) + |(P.b₃ : ℝ)|)
  set C_S : ℝ := 3 * (B₁ + B₂ + B₃)
  set C_tot : ℝ := 2 * (P.V : ℝ) * (C_S + C_P)
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [hP_approx, h_bounded, h4_eventually_L_ge 2, eventually_ge_atTop (max P.V 2),
    h4_eventually_L_rpow_le 60 2 (1 / 4) (by norm_num) (by norm_num),
    h4_eventually_L_rpow_le 153 1 1 (by norm_num) (by norm_num)]
    with T hP_T hboundT hL2 hTge hL60 hL153
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hTge
  have hTV : P.V ≤ T := le_trans (le_max_left _ _) hTge
  have hT1 : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hL1 : (1 : ℝ) ≤ L T := by linarith
  have hLpos : 0 < L T := by linarith
  have hΔpos : 0 < Δ T := by unfold Δ; positivity
  have hQ1 : 1 ≤ Qcut T := Nat.le_floor (by exact_mod_cast one_le_pow₀ hL1 (n := 20))
  have hQle : (Qcut T : ℝ) ≤ (L T) ^ (20 : ℕ) := Nat.floor_le (by positivity)
  have hQpos : (0 : ℝ) < Qcut T := by exact_mod_cast (by omega : 0 < Qcut T)
  have hΔQ2 : 4 * Δ T * ((Qcut T : ℝ) ^ 2) ≤ 1 := by
    unfold Δ
    have h60 : (L T) ^ (20 : ℕ) * ((L T) ^ (20 : ℕ)) ^ 2 = (L T) ^ (60 : ℝ) := by
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [Real.rpow_two] at hL60
    calc 4 * ((L T) ^ (20 : ℕ) / (T : ℝ) ^ (2 : ℕ)) * (Qcut T : ℝ) ^ 2
        ≤ 4 * ((L T) ^ (20 : ℕ) / (T : ℝ) ^ (2 : ℕ)) * ((L T) ^ (20 : ℕ)) ^ 2 := by gcongr
      _ = 4 * (L T) ^ (60 : ℝ) / (T : ℝ) ^ (2 : ℕ) := by rw [← h60]; ring
      _ ≤ 4 * ((1 / 4 : ℝ) * (T : ℝ) ^ (2 : ℕ)) / (T : ℝ) ^ (2 : ℕ) := by gcongr
      _ = 1 := by field_simp [hTpos.ne']
  have hsep2 : 2 * Δ T < 1 / ((Qcut T : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (sq_pos_of_pos hQpos)]; linarith [show 0 < Δ T * (Qcut T : ℝ) ^ 2 by positivity]
  have hsep3 : 3 * Δ T ≤ 1 / (Qcut T : ℝ) := by
    rw [le_div_iff₀ hQpos]
    have hQge1 : (1 : ℝ) ≤ Qcut T := by exact_mod_cast hQ1
    have := mul_le_mul_of_nonneg_left (show (Qcut T : ℝ) ≤ (Qcut T : ℝ) ^ 2 by nlinarith) hΔpos.le
    linarith
  refine ⟨?_, h4_majorSet_subset T hΔpos hQ1 hsep3, h4_measurableSet_majorSet T,
    (h4_continuous_integrand P T).integrableOn_Ioc⟩
  have hint_union : ∫ α in majorSet T, P.integrand T α =
      ∑ p ∈ h4_arcPairs T, ∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β) := by
    rw [h4_majorSet_eq_biUnion, MeasureTheory.integral_biUnion_finset (s := fun p => majorArc T p.2 p.1)
      (h4_arcPairs T) (fun _ _ => measurableSet_Icc) (h4_majorArcs_pairwiseDisjoint T hQ1 hsep2)
      (fun _ _ => (h4_continuous_integrand P T).integrableOn_Icc)]
    refine sum_congr rfl fun p _ => ?_
    unfold majorArc; rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (p.2 : ℝ) / p.1 - Δ T ≤ (p.2 : ℝ) / p.1 + Δ T)]
    have hsh := intervalIntegral.integral_comp_add_left (f := P.integrand T)
      (d := (p.2 : ℝ) / p.1) (a := -Δ T) (b := Δ T)
    rw [show (p.2 : ℝ) / p.1 + -Δ T = (p.2 : ℝ) / p.1 - Δ T by ring] at hsh
    exact hsh.symm
  let model : ℕ → ℕ → ℝ → ℂ := fun q a β =>
    e ((P.c : ℝ) * ((a : ℝ) / q + β)) *
      ((P.Gsum P.b₁ a q / (q : ℂ)) * P.Iint P.b₁ T β) *
      ((P.trip.Gsum P.b₂ a q / (q : ℂ)) * P.trip.Iint P.b₂ T β) *
      ((P.trip4.Gsum P.b₃ a q / (q : ℂ)) * P.trip4.Iint P.b₃ T β) *
      (M q a * P.Jint T β)
  have hmain_sum : (∑ q ∈ Icc 1 (Qcut T), P.cq M q) * P.archMain T =
      ∑ p ∈ h4_arcPairs T, ∫ β in (-Δ T)..(Δ T), model p.1 p.2 β := by
    rw [h4_sum_arcPairs T (fun q a => ∫ β in (-Δ T)..(Δ T), model q a β), sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    unfold QuadParams.cq
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    unfold QuadParams.archMain
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    dsimp only [model]
    simp only [QuadParams.c, Int.cast_zero, zero_mul, h4_e_zero, one_mul]
    exact h4_model_factor _ _ _ _ _ _ _ _ _ hqne
  rw [hint_union, hmain_sum, ← sum_sub_distrib]
  have hUeq : (P.U T : ℝ) = (P.V : ℝ) * (T : ℝ) ^ 2 := by unfold QuadParams.U; push_cast; ring
  have hUge1 : 1 ≤ P.U T := by unfold QuadParams.U; have := h4_V_pos P; nlinarith
  have hTU : (T : ℝ) ^ 2 ≤ (P.U T : ℝ) := by
    rw [hUeq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast h4_V_pos P)
  set E_pt : ℝ := C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) +
      C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-110 : ℝ)
  have hcont_Iint : ∀ (P : QuadParams) (b : ℤ), Continuous (fun β : ℝ => P.Iint b T β) := fun P b => by
    unfold QuadParams.Iint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β x => e (β * P.f b x)) ?_ _ _
    have hcomp : Function.uncurry (fun β x => e (β * P.f b x)) =
        fun p : ℝ × ℝ => e (p.1 * P.f b p.2) := rfl
    rw [hcomp]
    exact h4_continuous_e.comp (by unfold QuadParams.f; fun_prop)
  have hcont_Jint : Continuous (fun β : ℝ => P.Jint T β) := by
    unfold QuadParams.Jint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β t => e (-β * t)) ?_ _ _
    have hcomp : Function.uncurry (fun β t => e (-β * t)) =
        fun p : ℝ × ℝ => e (-p.1 * p.2) := rfl
    rw [hcomp]
    exact h4_continuous_e.comp (by fun_prop)
  have hpt : ∀ p ∈ h4_arcPairs T,
      ‖(∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β)) -
        (∫ β in (-Δ T)..(Δ T), model p.1 p.2 β)‖ ≤ E_pt * (2 * Δ T) := by
    intro p hp; rw [h4_arcPairs, mem_biUnion] at hp
    obtain ⟨q, hq, hp'⟩ := hp; obtain ⟨a, ha, rfl⟩ := mem_image.mp hp'
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq_le : (q : ℝ) ≤ (L T) ^ (20 : ℕ) :=
      (by exact_mod_cast (mem_Icc.mp hq).2 : (q : ℝ) ≤ Qcut T).trans hQle
    have hc1 : Continuous (fun β : ℝ => P.integrand T ((a : ℝ) / q + β)) :=
      (h4_continuous_integrand P T).comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun β : ℝ => model q a β) := by
      dsimp only [model]
      exact ((((h4_continuous_e.comp (by fun_prop)).mul (continuous_const.mul (hcont_Iint P P.b₁))).mul
        (continuous_const.mul (hcont_Iint P.trip P.b₂))).mul (continuous_const.mul (hcont_Iint P.trip4 P.b₃))).mul
        (continuous_const.mul hcont_Jint)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hbound : ∀ β ∈ Set.uIoc (-Δ T) (Δ T), ‖P.integrand T ((a : ℝ) / q + β) - model q a β‖ ≤ E_pt := by
      intro β hβmem
      have hβ : |β| ≤ Δ T := by
        rw [Set.uIoc_of_le (by linarith : -Δ T ≤ Δ T)] at hβmem
        exact abs_le.mpr ⟨hβmem.1.le, hβmem.2⟩
      have hβT2 : |β| * (T : ℝ) ^ 2 ≤ (L T) ^ (20 : ℕ) := by
        calc |β| * (T : ℝ) ^ 2 ≤ Δ T * (T : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
          _ = (L T) ^ (20 : ℕ) := by unfold Δ; field_simp [hTpos.ne']
      have hL20_ge1 : (1 : ℝ) ≤ (L T) ^ (20 : ℕ) := one_le_pow₀ hL1
      set α : ℝ := (a : ℝ) / q + β
      set s₁ := P.S P.b₁ T α; set s₂ := P.trip.S P.b₂ T α; set s₃ := P.trip4.S P.b₃ T α; set s₄ := P.Psum T α
      set m₁ := (P.Gsum P.b₁ a q / (q : ℂ)) * P.Iint P.b₁ T β
      set m₂ := (P.trip.Gsum P.b₂ a q / (q : ℂ)) * P.trip.Iint P.b₂ T β
      set m₃ := (P.trip4.Gsum P.b₃ a q / (q : ℂ)) * P.trip4.Iint P.b₃ T β
      set m₄ := M q a * P.Jint T β
      have hS_err : ∀ (P : QuadParams) (b : ℤ),
          ‖P.S b T α - (P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖ ≤
            (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (40 : ℕ) := fun P b => by
        have h1 := h4_S_major_approx P b T a q β hT1 hq1
        have h2 : 1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2 ≤
            (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (20 : ℕ) := by
          have := mul_le_mul_of_nonneg_left hβT2 (by positivity : 0 ≤ 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|))
          nlinarith
        have h40 : (L T) ^ (20 : ℕ) * (L T) ^ (20 : ℕ) = (L T) ^ (40 : ℕ) := by ring
        calc ‖P.S b T α - (P.Gsum b a q / (q : ℂ)) * P.Iint b T β‖
            ≤ (q : ℝ) * (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|) * |β| * (T : ℝ) ^ 2) := h1
          _ ≤ (L T) ^ (20 : ℕ) * ((1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (20 : ℕ)) :=
              mul_le_mul hq_le h2 (by positivity) (by positivity)
          _ = (1 + 4 * Real.pi * (5 * (P.A : ℝ) + |(b : ℝ)|)) * (L T) ^ (40 : ℕ) := by rw [← h40]; ring
      have hs4 : ‖s₄‖ ≤ 3 * (P.U T : ℝ) * (L T) ^ 3 :=
        h4_norm_Psum_le P T α hUge1 hLpos hboundT
      have hfac : P.integrand T α - model q a β = e ((P.c : ℝ) * α) * (s₁ * s₂ * s₃ * s₄ - m₁ * m₂ * m₃ * m₄) := by
        unfold QuadParams.integrand; dsimp only [model, s₁, s₂, s₃, s₄, m₁, m₂, m₃, m₄]; ring
      rw [hfac, norm_mul, h4_norm_e, one_mul, h4_four_factor_diff]
      have hL43 : (L T) ^ (40 : ℕ) * (L T) ^ 3 = (L T) ^ (43 : ℕ) := by ring
      have ht1 : ‖(s₁ - m₁) * s₂ * s₃ * s₄‖ ≤ 3 * B₁ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) := by
        simp only [norm_mul]
        calc ‖s₁ - m₁‖ * ‖s₂‖ * ‖s₃‖ * ‖s₄‖
            ≤ (B₁ * (L T) ^ (40 : ℕ)) * T * T * (3 * (P.U T : ℝ) * (L T) ^ 3) := by
              gcongr; exact hS_err P P.b₁; exact h4_norm_S_le P.trip P.b₂ T α; exact h4_norm_S_le P.trip4 P.b₃ T α
          _ = 3 * B₁ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) := by rw [← hL43]; ring
      have ht2 : ‖m₁ * (s₂ - m₂) * s₃ * s₄‖ ≤ 3 * B₂ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) := by
        simp only [norm_mul]
        calc ‖m₁‖ * ‖s₂ - m₂‖ * ‖s₃‖ * ‖s₄‖
            ≤ T * (B₂ * (L T) ^ (40 : ℕ)) * T * (3 * (P.U T : ℝ) * (L T) ^ 3) := by
              gcongr; exact h4_norm_Smodel_le P P.b₁ T a q β hq1; exact hS_err P.trip P.b₂; exact h4_norm_S_le P.trip4 P.b₃ T α
          _ = 3 * B₂ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) := by rw [← hL43]; ring
      have ht3 : ‖m₁ * m₂ * (s₃ - m₃) * s₄‖ ≤ 3 * B₃ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) := by
        simp only [norm_mul]
        calc ‖m₁‖ * ‖m₂‖ * ‖s₃ - m₃‖ * ‖s₄‖
            ≤ T * T * (B₃ * (L T) ^ (40 : ℕ)) * (3 * (P.U T : ℝ) * (L T) ^ 3) := by
              gcongr; exact h4_norm_Smodel_le P P.b₁ T a q β hq1; exact h4_norm_Smodel_le P.trip P.b₂ T a q β hq1
              exact hS_err P.trip4 P.b₃
          _ = 3 * B₃ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) := by rw [← hL43]; ring
      have ht4 : ‖m₁ * m₂ * m₃ * (s₄ - m₄)‖ ≤ C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-110 : ℝ) := by
        simp only [norm_mul]
        calc ‖m₁‖ * ‖m₂‖ * ‖m₃‖ * ‖s₄ - m₄‖
            ≤ T * T * T * (C_P * (P.U T : ℝ) * (L T) ^ (-110 : ℝ)) := by
              gcongr; exact h4_norm_Smodel_le P P.b₁ T a q β hq1; exact h4_norm_Smodel_le P.trip P.b₂ T a q β hq1
              exact h4_norm_Smodel_le P.trip4 P.b₃ T a q β hq1; exact (hP_T q hq a ha β hβ).trans (by
                rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, show (110:ℝ) = ((110:ℕ):ℝ) by norm_num,
                  Real.rpow_natCast]
                gcongr)
          _ = C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-110 : ℝ) := by ring
      have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
      have hsum_eq : 3 * B₁ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) +
          3 * B₂ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) +
          3 * B₃ * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ) +
          C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-110 : ℝ) = E_pt := by dsimp [E_pt, C_S]; ring
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |Δ T - -Δ T| = 2 * Δ T := by
      rw [show Δ T - -Δ T = 2 * Δ T by ring, abs_of_pos (by positivity)]
    rw [hlen] at hint
    exact hint
  have hcard_le : ((h4_arcPairs T).card : ℝ) ≤ (L T) ^ (40 : ℕ) := by
    have h1 : ((h4_arcPairs T).card : ℝ) ≤ (Qcut T : ℝ) ^ 2 := by exact_mod_cast h4_card_arcPairs_le T
    have h40 : ((L T) ^ (20 : ℕ)) ^ 2 = (L T) ^ (40 : ℕ) := by ring
    nlinarith [hQle]
  have hS_part : (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ)) ≤
      2 * (P.V : ℝ) * C_S * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) := by
    have hsimp : (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ)) =
        2 * (P.V : ℝ) * C_S * (T : ℝ) ^ 2 * (L T) ^ (103 : ℝ) := by
      unfold Δ; rw [hUeq]
      have h103 : (L T) ^ (40 : ℕ) * (L T) ^ (20 : ℕ) * (L T) ^ (43 : ℕ) = (L T) ^ (103 : ℝ) := by
        rw [show (103 : ℝ) = ((103 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      field_simp [hTpos.ne']; rw [← h103]; ring
    rw [hsimp]
    have hcomp : (T : ℝ) ^ 2 * (L T) ^ (103 : ℝ) ≤ (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) := by
      rw [Real.rpow_neg hLpos.le 50, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hLpos 50)]
      have h153 : (L T) ^ (103 : ℝ) * (L T) ^ (50 : ℝ) = (L T) ^ (153 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [Real.rpow_one, one_mul] at hL153
      calc (T : ℝ) ^ 2 * (L T) ^ (103 : ℝ) * (L T) ^ (50 : ℝ)
          = (T : ℝ) ^ 2 * (L T) ^ (153 : ℝ) := by rw [mul_assoc, h153]
        _ ≤ (T : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hL153 (sq_nonneg _)
        _ = (T : ℝ) ^ 3 := by ring
    nlinarith [show 0 ≤ 2 * (P.V : ℝ) * C_S by positivity]
  have hP_part : (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-110 : ℝ)) =
      2 * (P.V : ℝ) * C_P * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) := by
    unfold Δ; rw [hUeq]
    have hexp : (L T) ^ (40 : ℕ) * (L T) ^ (20 : ℕ) * (L T) ^ (-110 : ℝ) = (L T) ^ (-50 : ℝ) := by
      rw [← Real.rpow_natCast (L T) 40, ← Real.rpow_natCast (L T) 20,
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; norm_num
    field_simp [hTpos.ne']; rw [← hexp]; ring
  calc ‖∑ p ∈ h4_arcPairs T,
        ((∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β)) -
          (∫ β in (-Δ T)..(Δ T), model p.1 p.2 β))‖
      ≤ ∑ p ∈ h4_arcPairs T,
          ‖(∫ β in (-Δ T)..(Δ T), P.integrand T ((p.2 : ℝ) / p.1 + β)) -
            (∫ β in (-Δ T)..(Δ T), model p.1 p.2 β)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ h4_arcPairs T, (E_pt * (2 * Δ T)) := sum_le_sum hpt
    _ = ((h4_arcPairs T).card : ℝ) * (E_pt * (2 * Δ T)) := by simp
    _ ≤ (L T) ^ (40 : ℕ) * (E_pt * (2 * Δ T)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_S * (T : ℝ) ^ 2 * (P.U T : ℝ) * (L T) ^ (43 : ℕ)) +
        (L T) ^ (40 : ℕ) * (2 * Δ T) * (C_P * (T : ℝ) ^ 3 * (P.U T : ℝ) * (L T) ^ (-110 : ℝ)) := by
        dsimp [E_pt]; ring
    _ ≤ 2 * (P.V : ℝ) * C_S * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) +
        2 * (P.V : ℝ) * C_P * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) := by rw [hP_part]; exact add_le_add hS_part le_rfl
    _ = C_tot * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) := by dsimp [C_tot]; ring

private lemma h4_tendsto_L_rpow_neg (k : ℝ) (hk : 0 < k) :
    Tendsto (fun T : ℕ => (L T) ^ (-k)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hk).comp h4_tendsto_L

theorem assembly_from_tracks (P : QuadParams) (M : ℕ → ℕ → ℂ)
    (h_bounded : ∀ᶠ T : ℕ in atTop, P.Bounded T)
    (h_major : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Δ T →
        ‖P.Psum T ((a : ℝ) / q + β) - M q a * P.Jint T β‖ ≤
          C * (T : ℝ)^2 / (L T)^110)
    (h_arch : ∀ᶠ T : ℕ in Filter.atTop,
        (P.archMain T).im = 0 ∧ (1 / 5 : ℝ) * (T : ℝ) ^ 3 ≤ (P.archMain T).re)
    (h_minor : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in Filter.atTop,
        ‖∫ α in (Set.Ioc (-2 * Q27MaxCore.Δ T) (1 - 2 * Q27MaxCore.Δ T) \ Q27MaxCore.majorSet T),
          P.integrand T α‖ ≤ C * (T : ℝ) ^ 3 * (Q27MaxCore.L T) ^ (-2 : ℝ))
    (h_sing : ∀ᶠ T : ℕ in Filter.atTop,
        (1 / 2 : ℝ) ≤ (∑ q ∈ Finset.Icc 1 (Q27MaxCore.Qcut T), P.cq M q).re) :
    ∀ᶠ T : ℕ in Filter.atTop, 0 < (P.Rcount T).re := by
  classical
  obtain ⟨C₁, _, hmaj⟩ := major_arc_total_approx P M h_bounded h_major
  obtain ⟨C₂, _, hmin⟩ := h_minor
  have hs₁ : ∀ᶠ T : ℕ in atTop, C₁ * (L T) ^ (-50 : ℝ) < 1 / 20 := by
    have h1 := (h4_tendsto_L_rpow_neg 50 (by norm_num)).const_mul C₁
    rw [mul_zero] at h1; exact h1.eventually (gt_mem_nhds (by norm_num))
  have hs₂ : ∀ᶠ T : ℕ in atTop, C₂ * (L T) ^ (-2 : ℝ) < 1 / 20 := by
    have h1 := (h4_tendsto_L_rpow_neg 2 (by norm_num)).const_mul C₂
    rw [mul_zero] at h1; exact h1.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hmaj, hmin, h_arch, h_sing, hs₁, hs₂, eventually_ge_atTop 1]
    with T hmajT hminT harchT hsingT hs₁T hs₂T hT1
  obtain ⟨hmaj_err, hsub, hmeas, hint_Ioc⟩ := hmajT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  set Iset : Set ℝ := Set.Ioc (-2 * Δ T) (1 - 2 * Δ T)
  have hRcount_eq : P.Rcount T =
      (∫ α in majorSet T, P.integrand T α) + (∫ α in Iset \ majorSet T, P.integrand T α) := by
    unfold QuadParams.Rcount
    rw [intervalIntegral.integral_of_le (by linarith : -2 * Δ T ≤ 1 - 2 * Δ T)]
    change ∫ α in Iset, P.integrand T α = _
    conv_lhs => rw [(Set.union_sdiff_cancel hsub).symm]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff hmeas)
      (hint_Ioc.mono_set hsub) (hint_Ioc.mono_set Set.sdiff_subset)
  set S_sing : ℂ := ∑ q ∈ Icc 1 (Qcut T), P.cq M q
  set M_main : ℂ := S_sing * P.archMain T
  have herr : ‖P.Rcount T - M_main‖ ≤
      C₁ * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) + C₂ * (T : ℝ) ^ 3 * (L T) ^ (-2 : ℝ) := by
    rw [hRcount_eq, show (∫ α in majorSet T, P.integrand T α) +
      (∫ α in Iset \ majorSet T, P.integrand T α) - M_main =
      ((∫ α in majorSet T, P.integrand T α) - M_main) +
      (∫ α in Iset \ majorSet T, P.integrand T α) by ring]
    exact (norm_add_le _ _).trans (add_le_add hmaj_err hminT)
  have hre_diff : |(P.Rcount T).re - M_main.re| ≤ ‖P.Rcount T - M_main‖ := by
    rw [show (P.Rcount T).re - M_main.re = (P.Rcount T - M_main).re by simp]
    exact Complex.abs_re_le_norm _
  have hM_re : (1 / 10 : ℝ) * (T : ℝ) ^ 3 ≤ M_main.re := by
    rw [Complex.mul_re, harchT.1, mul_zero, sub_zero]
    nlinarith [hsingT, harchT.2, show (0 : ℝ) ≤ (T : ℝ) ^ 3 by positivity]
  have htot_err : C₁ * (T : ℝ) ^ 3 * (L T) ^ (-50 : ℝ) + C₂ * (T : ℝ) ^ 3 * (L T) ^ (-2 : ℝ) <
      (1 / 10 : ℝ) * (T : ℝ) ^ 3 := by
    nlinarith [show (0 : ℝ) < (T : ℝ) ^ 3 by positivity]
  linarith [(abs_le.mp hre_diff).1]

end Q27MaxTrack4
