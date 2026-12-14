import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Common

-- Apache-2.0. Adapted from the Goldbach community AgocQuatThreeFiveAllspaceOddprimeIffConjecture.

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

open scoped BigOperators

namespace Q311MaxTrack4

open scoped BigOperators
open Q311MaxCore Finset Filter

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
      ‖(∫ α in Q311MaxCore.majorSet T, P.integrand T α) -
        (∑ q ∈ Finset.Icc 1 (Q311MaxCore.Qcut T), P.cq M q) * P.archMain T‖ ≤
        C * (T : ℝ) ^ 3 * (Q311MaxCore.L T) ^ (-50 : ℝ) ∧
      Q311MaxCore.majorSet T ⊆ Set.Ioc (-2 * Q311MaxCore.Δ T) (1 - 2 * Q311MaxCore.Δ T) ∧
      MeasurableSet (Q311MaxCore.majorSet T) ∧
      MeasureTheory.IntegrableOn (P.integrand T)
        (Set.Ioc (-2 * Q311MaxCore.Δ T) (1 - 2 * Q311MaxCore.Δ T)) := by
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
        ‖∫ α in (Set.Ioc (-2 * Q311MaxCore.Δ T) (1 - 2 * Q311MaxCore.Δ T) \ Q311MaxCore.majorSet T),
          P.integrand T α‖ ≤ C * (T : ℝ) ^ 3 * (Q311MaxCore.L T) ^ (-2 : ℝ))
    (h_sing : ∀ᶠ T : ℕ in Filter.atTop,
        (1 / 2 : ℝ) ≤ (∑ q ∈ Finset.Icc 1 (Q311MaxCore.Qcut T), P.cq M q).re) :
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

end Q311MaxTrack4

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

open scoped BigOperators

namespace Q311MaxTrack1

open MeasureTheory Set Filter
open scoped BigOperators Interval

private theorem h1_e_add (s t : ℝ) :
    Q311MaxCore.e (s + t) = Q311MaxCore.e s * Q311MaxCore.e t := by
  unfold Q311MaxCore.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem h1_cont_e_mul (k : ℝ) : Continuous (fun α : ℝ => Q311MaxCore.e (k * α)) := by
  unfold Q311MaxCore.e
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private theorem h1_one_sub_two_div_pi_le_integral_sinc {v : ℝ} (hv : Real.pi / 2 ≤ v) :
    1 - 2 / Real.pi ≤ ∫ x in (0 : ℝ)..v, Real.sinc x := by
  let a : ℝ := Real.pi / 2
  have ha : 0 < a := half_pos Real.pi_pos
  have hav : a ≤ v := hv
  have hfirst : 1 ≤ ∫ x in (0 : ℝ)..a, Real.sinc x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ha.le
      (intervalIntegrable_const (c := 2 / Real.pi))
      (Real.continuous_sinc.intervalIntegrable 0 a)
      (fun x hx => by
        by_cases hz : x = 0
        · subst x
          simpa only [Real.sinc_zero] using
            (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ 1 * Real.pi)
        · rw [Real.sinc_of_ne_zero hz]
          exact (le_div_iff₀ (lt_of_le_of_ne hx.1 (Ne.symm hz))).2
            (Real.mul_le_sin hx.1 hx.2))
    rw [intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul, a] at h
    have hval : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    simpa only [hval] using h
  have hnonzero : ∀ x ∈ Icc a v, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a v) :=
    continuousOn_id.inv₀ hnonzero
  have hip : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Icc a v) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hnonzero x hx))).neg
  have he :
      (∫ x in a..v, x⁻¹ * Real.sin x) =
        v⁻¹ * (1 - Real.cos v) - a⁻¹ * (1 - Real.cos a) -
          ∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x) := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hav] using hi
    · exact (continuous_const.sub Real.continuous_cos).continuousOn
    · intro x hx
      rw [min_eq_left hav, max_eq_right hav] at hx
      simpa [one_div] using (hasDerivAt_inv ((ha.trans hx.1).ne'))
    · intro x _
      simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
    · exact (by simpa [uIcc_of_le hav] using hip :
          ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) [[a, v]]).intervalIntegrable
    · exact Real.continuous_sin.intervalIntegrable a v
  have hnonpos : (∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x)) ≤ 0 := by
    have hn : 0 ≤ ∫ x in a..v, -((-(x ^ 2)⁻¹) * (1 - Real.cos x)) :=
      intervalIntegral.integral_nonneg hav fun x _ =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))) (sub_nonneg.mpr (Real.cos_le_one x)))
    rw [intervalIntegral.integral_neg] at hn
    linarith
  have hsecond : -(2 / Real.pi) ≤ ∫ x in a..v, Real.sinc x := by
    have hv' : 0 ≤ v := ha.le.trans hav
    have hv0 : 0 ≤ v⁻¹ * (1 - Real.cos v) :=
      mul_nonneg (inv_nonneg.mpr hv') (sub_nonneg.mpr (Real.cos_le_one v))
    have hcos : Real.cos a = 0 := Real.cos_pi_div_two
    have hinv : a⁻¹ = 2 / Real.pi := by dsimp [a]; field_simp [Real.pi_ne_zero]
    rw [hcos, hinv, sub_zero, mul_one] at he
    have hc : (∫ x in a..v, Real.sinc x) = ∫ x in a..v, x⁻¹ * Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hav] at hx
      rw [Real.sinc_of_ne_zero (hnonzero x hx), div_eq_mul_inv, mul_comm]
    rw [hc, he]
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable 0 a) (Real.continuous_sinc.intervalIntegrable a v)]
  linarith

private theorem h1_swap_of_cont (F : ℝ → ℝ → ℂ) {a b c d : ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F)
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private theorem h1_cont_paramC (f : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_paramR (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_I {u v : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun β : ℝ => ∫ x in u..v, Q311MaxCore.e (β * g x)) := by
  refine h1_cont_paramC (fun β x => Q311MaxCore.e (β * g x)) ?_ u v
  unfold Q311MaxCore.e
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.mul (hg.comp continuous_snd))))

private theorem h1_pull_and_swap {δ u v : ℝ} {A B : ℝ → ℂ} {g : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hg : Continuous g) :
    (∫ β in (-δ)..δ, A β * (∫ x in u..v, Q311MaxCore.e (β * g x)) * B β) =
      ∫ x in u..v, ∫ β in (-δ)..δ, (A β * Q311MaxCore.e (β * g x)) * B β := by
  have hp : ∀ β : ℝ, A β * (∫ x in u..v, Q311MaxCore.e (β * g x)) * B β =
      ∫ x in u..v, (A β * Q311MaxCore.e (β * g x)) * B β := fun β => by
    rw [← intervalIntegral.integral_const_mul (A β), ← intervalIntegral.integral_mul_const (B β)]
  simp_rw [hp]
  refine h1_swap_of_cont (fun β x => (A β * Q311MaxCore.e (β * g x)) * B β) ?_
  have he : Continuous (fun p : ℝ × ℝ => Q311MaxCore.e (p.1 * g p.2)) := by
    unfold Q311MaxCore.e
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.mul (hg.comp continuous_snd))))
  exact ((hA.comp continuous_fst).mul he).mul (hB.comp continuous_fst)

private theorem h1_box_bounds (P : Q311MaxCore.QuadParams) (T : ℕ)
    (hTB : 4 * (P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs) ≤ T)
    {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₂ : x₂ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₃ : x₃ ∈ Icc (T : ℝ) (2 * (T : ℝ))) :
    (T : ℝ) ^ 2 / 4 ≤ (P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip4.f P.b₃ x₃ -
       (P.lo T : ℝ) ∧
    (T : ℝ) ^ 2 / 4 ≤ (P.hi T : ℝ) -
       ((P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip4.f P.b₃ x₃) := by
  let a : ℝ := T
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hQ (m : ℕ) (x : ℝ) (hx : x ∈ Icc a (2 * a)) :
      (m:ℝ) * a^2 ≤ (m:ℝ)*x^2 ∧ (m:ℝ)*x^2 ≤ (m:ℝ)*(4*a^2) := by
    have h1 : a^2 ≤ x^2 := pow_le_pow_left₀ ha hx.1 _
    have h2 : x^2 ≤ (2*a)^2 := pow_le_pow_left₀ (ha.trans hx.1) hx.2 _
    exact ⟨mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (by linarith only [h2]) (Nat.cast_nonneg _)⟩
  have hL (b : ℤ) (x : ℝ) (hx : x ∈ Icc a (2 * a)) :
      -((b.natAbs:ℝ) * (2*a)) ≤ (b:ℝ)*x ∧ (b:ℝ)*x ≤ (b.natAbs:ℝ) * (2*a) := by
    rw [← abs_le, abs_mul, abs_of_nonneg (ha.trans hx.1)]
    have hb : |(b:ℝ)| = (b.natAbs:ℝ) := by simp
    rw [hb]
    exact mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)
  have hw : (3:ℝ) ≤ (P.W:ℝ) := by
    exact_mod_cast (show 3 ≤ P.W by
      unfold Q311MaxCore.QuadParams.W Q311MaxCore.QuadParams.A
      have := P.hB
      have := P.hB4
      have := P.hD
      omega)
  have hw' := mul_le_mul_of_nonneg_right hw (sq_nonneg a)
  have hb : 4 * ((P.b₁.natAbs:ℝ) + P.b₂.natAbs + P.b₃.natAbs) ≤ a := by
    dsimp [a]
    exact_mod_cast hTB
  have hb' := mul_le_mul_of_nonneg_right hb ha
  have hlo : 4 * (P.lo T : ℝ) ≤ 3 * (P.W:ℝ) * a^2 := by
    dsimp [a]
    exact_mod_cast (show 4 * P.lo T ≤ 3 * P.W * T^2 by
      unfold Q311MaxCore.QuadParams.lo; omega)
  have hhi : (P.hi T : ℝ) = 5 * (P.W:ℝ) * a^2 := by
    unfold Q311MaxCore.QuadParams.hi
    push_cast
    rfl
  have hW : (P.W:ℝ) = (P.A:ℝ) + (P.B:ℝ) + (P.B4:ℝ) := by
    unfold Q311MaxCore.QuadParams.W
    push_cast
    rfl
  rw [hW] at hw' hlo hhi
  have hc : (P.c:ℝ) = 0 := by simp [Q311MaxCore.QuadParams.c]
  unfold Q311MaxCore.QuadParams.f
  rw [Q311MaxCore.QuadParams.tripA, Q311MaxCore.QuadParams.trip4A, hc]
  change a ^ 2 / 4 ≤ _ ∧ a ^ 2 / 4 ≤ _
  constructor
  · linarith only [(hQ P.A x₁ hx₁).1, (hQ P.B x₂ hx₂).1, (hQ P.B4 x₃ hx₃).1,
      (hL P.b₁ x₁ hx₁).1, (hL P.b₂ x₂ hx₂).1, (hL P.b₃ x₃ hx₃).1, hw', hb', hlo]
  · linarith only [(hQ P.A x₁ hx₁).2, (hQ P.B x₂ hx₂).2, (hQ P.B4 x₃ hx₃).2,
      (hL P.b₁ x₁ hx₁).2, (hL P.b₂ x₂ hx₂).2, (hL P.b₃ x₃ hx₃).2, hw', hb', hhi,
      sq_nonneg a]

private theorem h1_integral_e_symm_sinc (δ y : ℝ) (hδ : 0 < δ) :
    (∫ β in (-δ)..δ, Q311MaxCore.e (β * y)) =
      ((2 * δ * Real.sinc (2 * Real.pi * δ * y) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    have he0 : ∀ β : ℝ, Q311MaxCore.e (β * 0) = 1 := fun β => by
      unfold Q311MaxCore.e; simp
    simp_rw [he0, mul_zero, Real.sinc_zero, mul_one]
    rw [intervalIntegral.integral_const]
    simp [Complex.real_smul]
    ring
  · let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)
    have hω : ω ≠ 0 := by
      dsimp [ω]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hy
    have hcont : Continuous (fun β : ℝ => Q311MaxCore.e (β * y)) := by
      simpa [mul_comm] using h1_cont_e_mul y
    have hderiv : ∀ β ∈ uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
          (Q311MaxCore.e (β * y)) β := by
      intro β _
      have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) β :=
        ((hasDerivAt_id β).ofReal_comp).const_mul ω
      have h2 := (h1.cexp).div_const ω
      have heq : Complex.exp (ω * (β : ℂ)) * (ω * 1) / ω = Q311MaxCore.e (β * y) := by
        rw [mul_one, mul_div_cancel_right₀ _ hω]
        unfold Q311MaxCore.e; congr 1; push_cast; ring
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (-δ) δ)]
    let u : ℝ := 2 * Real.pi * δ * y
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hδ.ne') hy
    have hexp_pos : Complex.exp (ω * (δ : ℂ)) = Complex.exp ((u : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (ω * ((-δ : ℝ) : ℂ)) = Complex.exp ((-(u : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    rw [hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    have hdiff : (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I -
        (Complex.cos (u : ℂ) + -Complex.sin (u : ℂ) * Complex.I)) / ω =
        (2 * Complex.I) * ((Real.sin u : ℝ) : ℂ) / ((2 * Complex.I) * ((Real.pi * y : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sin]
      dsimp [ω]
      push_cast
      ring
    rw [← sub_div, hdiff, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    rw [← Complex.ofReal_div, Real.sinc_of_ne_zero hu]
    congr 1
    dsimp [u]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0, hy]

private theorem h1_kernel_lower {δ D U Φ : ℝ} (hδ : 0 < δ)
    (hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * (Φ - D))
    (hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - Φ)) :
    (1 / 5 : ℝ) ≤ ∫ t in D..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t)) := by
  let c : ℝ := 2 * Real.pi * δ
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hrew : (∫ t in D..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t))) =
      2 * δ * ∫ t in D..U, Real.sinc (c * Φ - c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [c]; ring_nf
  rw [hrew, intervalIntegral.integral_comp_sub_mul Real.sinc hc_ne (c * Φ)]
  simp only [smul_eq_mul]
  let v1 : ℝ := c * (Φ - D)
  let v2 : ℝ := c * (U - Φ)
  have hlim : c * Φ - c * U = -v2 := by dsimp [v2]; ring
  have hstart : c * Φ - c * D = v1 := by dsimp [v1]; ring
  rw [hlim, hstart]
  have hsplit : (∫ u in (-v2)..v1, Real.sinc u) =
      (∫ u in (-v2)..(0 : ℝ), Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (-v2) 0)
      (Real.continuous_sinc.intervalIntegrable 0 v1)).symm
  have hneg : (∫ u in (-v2)..(0 : ℝ), Real.sinc u) = ∫ u in (0 : ℝ)..v2, Real.sinc u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v2) Real.sinc
    simp only [Real.sinc_neg, neg_zero] at hcomp
    exact hcomp.symm
  rw [hsplit, hneg]
  have hb1 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv1
  have hb2 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v2, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv2
  have hcoef : 2 * δ * (c⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u)) =
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    dsimp [c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0]
  rw [hcoef]
  have hsum_le : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) ≤
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.pi_pos.le)
  have hnum : (1 / 5 : ℝ) ≤ Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    have heq : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) = (2 * Real.pi - 4) / Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq, le_div_iff₀ hpi_sq]
    nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  exact hnum.trans hsum_le

private theorem h1_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  rw [hexp1]
  nlinarith

private noncomputable def h1_K (δ D U y : ℝ) : ℝ :=
  ∫ t in D..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))

private theorem h1_cont_K (δ D U : ℝ) : Continuous (h1_K δ D U) := by
  unfold h1_K
  refine h1_cont_paramR (fun y t => 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))) ?_ D U
  exact continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul (continuous_fst.sub continuous_snd)))

private noncomputable def h1_Φ (P : Q311MaxCore.QuadParams) (x₁ x₂ x₃ : ℝ) : ℝ :=
  (P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip4.f P.b₃ x₃

private theorem h1_archMain_eq (P : Q311MaxCore.QuadParams) (T : ℕ)
    (hδ_pos : 0 < Q311MaxCore.Δ T) :
    P.archMain T =
      ((∫ x₁ in (T : ℝ)..(2 * (T : ℝ)),
          ∫ x₂ in (T : ℝ)..(2 * (T : ℝ)),
            ∫ x₃ in (T : ℝ)..(2 * (T : ℝ)),
              h1_K (Q311MaxCore.Δ T) (P.lo T : ℝ) (P.hi T : ℝ) (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
  let δ : ℝ := Q311MaxCore.Δ T
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  let D : ℝ := (P.lo T : ℝ)
  let U : ℝ := (P.hi T : ℝ)
  have hf1_cont : Continuous (P.f P.b₁) := by unfold Q311MaxCore.QuadParams.f; fun_prop
  have hf2_cont : Continuous (P.trip.f P.b₂) := by unfold Q311MaxCore.QuadParams.f; fun_prop
  have hf3_cont : Continuous (P.trip4.f P.b₃) := by unfold Q311MaxCore.QuadParams.f; fun_prop
  have hneg_cont : Continuous (fun t : ℝ => -t) := continuous_neg
  have hI2_cont : Continuous (fun β : ℝ => P.trip.Iint P.b₂ T β) := h1_cont_I hf2_cont
  have hI3_cont : Continuous (fun β : ℝ => P.trip4.Iint P.b₃ T β) := h1_cont_I hf3_cont
  have hJ_eq : ∀ β : ℝ, P.Jint T β = ∫ t in D..U, Q311MaxCore.e (β * (-t)) := fun β => by
    unfold Q311MaxCore.QuadParams.Jint
    dsimp [D,U]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring_nf
  have hJ_cont : Continuous (fun β : ℝ => P.Jint T β) := by
    simp_rw [hJ_eq]; exact h1_cont_I hneg_cont
  have hc_e : Continuous (fun β : ℝ => Q311MaxCore.e ((P.c : ℝ) * β)) := h1_cont_e_mul (P.c : ℝ)
  have hce : ∀ (k : ℝ), Continuous (fun β : ℝ => Q311MaxCore.e (β * k)) := fun k => by
    simpa [mul_comm] using h1_cont_e_mul k
  unfold Q311MaxCore.QuadParams.archMain
  change (∫ β in (-δ)..δ,
      Q311MaxCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) =
      ((∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ)
  have hassoc1 : ∀ β : ℝ,
      Q311MaxCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β =
      Q311MaxCore.e ((P.c : ℝ) * β) * (∫ x₁ in a..b, Q311MaxCore.e (β * P.f P.b₁ x₁)) *
        (P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) := fun β => by
    unfold Q311MaxCore.QuadParams.Iint; dsimp [a, b]; ring
  simp_rw [hassoc1]
  have hB1 : Continuous (fun β : ℝ => P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) :=
    (hI2_cont.mul hI3_cont).mul hJ_cont
  rw [h1_pull_and_swap (A := fun β => Q311MaxCore.e ((P.c : ℝ) * β))
      (B := fun β => P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) hc_e hB1 hf1_cont]
  have hstep1 : (∫ x₁ in a..b, ∫ β in (-δ)..δ,
      (Q311MaxCore.e ((P.c : ℝ) * β) * Q311MaxCore.e (β * P.f P.b₁ x₁)) *
        (P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β)) =
      ∫ x₁ in a..b, ((∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x₁ _ => ?_
    let A1 : ℝ → ℂ := fun β => Q311MaxCore.e ((P.c : ℝ) * β) * Q311MaxCore.e (β * P.f P.b₁ x₁)
    have hA1 : Continuous A1 := hc_e.mul (hce (P.f P.b₁ x₁))
    have hassoc2 : ∀ β : ℝ,
        (Q311MaxCore.e ((P.c : ℝ) * β) * Q311MaxCore.e (β * P.f P.b₁ x₁)) *
          (P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) =
        A1 β * (∫ x₂ in a..b, Q311MaxCore.e (β * P.trip.f P.b₂ x₂)) *
          (P.trip4.Iint P.b₃ T β * P.Jint T β) := fun β => by
      dsimp [A1, a, b]; unfold Q311MaxCore.QuadParams.Iint; ring
    simp_rw [hassoc2]
    have hB2 : Continuous (fun β : ℝ => P.trip4.Iint P.b₃ T β * P.Jint T β) := hI3_cont.mul hJ_cont
    rw [h1_pull_and_swap (A := A1) (B := fun β => P.trip4.Iint P.b₃ T β * P.Jint T β) hA1 hB2 hf2_cont]
    have hstep2 : (∫ x₂ in a..b, ∫ β in (-δ)..δ,
        (A1 β * Q311MaxCore.e (β * P.trip.f P.b₂ x₂)) * (P.trip4.Iint P.b₃ T β * P.Jint T β)) =
        ∫ x₂ in a..b, ((∫ x₃ in a..b, h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x₂ _ => ?_
      let A2 : ℝ → ℂ := fun β => A1 β * Q311MaxCore.e (β * P.trip.f P.b₂ x₂)
      have hA2 : Continuous A2 := hA1.mul (hce (P.trip.f P.b₂ x₂))
      have hassoc3 : ∀ β : ℝ,
          (A1 β * Q311MaxCore.e (β * P.trip.f P.b₂ x₂)) * (P.trip4.Iint P.b₃ T β * P.Jint T β) =
          A2 β * (∫ x₃ in a..b, Q311MaxCore.e (β * P.trip4.f P.b₃ x₃)) * P.Jint T β := fun β => by
        dsimp [A2, a, b]; unfold Q311MaxCore.QuadParams.Iint; ring
      simp_rw [hassoc3]
      rw [h1_pull_and_swap (A := A2) (B := fun β => P.Jint T β) hA2 hJ_cont hf3_cont]
      have hstep3 : (∫ x₃ in a..b, ∫ β in (-δ)..δ,
          (A2 β * Q311MaxCore.e (β * P.trip4.f P.b₃ x₃)) * P.Jint T β) =
          ∫ x₃ in a..b, ((h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun x₃ _ => ?_
        let A3 : ℝ → ℂ := fun β => A2 β * Q311MaxCore.e (β * P.trip4.f P.b₃ x₃)
        have hA3 : Continuous A3 := hA2.mul (hce (P.trip4.f P.b₃ x₃))
        have hassoc4 : ∀ β : ℝ,
            (A2 β * Q311MaxCore.e (β * P.trip4.f P.b₃ x₃)) * P.Jint T β =
            A3 β * (∫ t in D..U, Q311MaxCore.e (β * (-t))) * (1 : ℂ) := fun β => by
          rw [hJ_eq β]; dsimp [A3]; ring
        simp_rw [hassoc4]
        rw [h1_pull_and_swap (A := A3) (B := fun _ => (1 : ℂ)) hA3 continuous_const hneg_cont]
        have hinner : ∀ t : ℝ,
            (∫ β in (-δ)..δ, (A3 β * Q311MaxCore.e (β * (-t))) * (1 : ℂ)) =
              ((2 * δ * Real.sinc (2 * Real.pi * δ * (h1_Φ P x₁ x₂ x₃ - t)) : ℝ) : ℂ) := by
          intro t
          have heq : ∀ β : ℝ, (A3 β * Q311MaxCore.e (β * (-t))) * (1 : ℂ) =
              Q311MaxCore.e (β * (h1_Φ P x₁ x₂ x₃ - t)) := fun β => by
            dsimp [A3, A2, A1, h1_Φ]
            rw [mul_one, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
            congr 1; ring
          simp_rw [heq]
          exact h1_integral_e_symm_sinc δ (h1_Φ P x₁ x₂ x₃ - t) hδ_pos
        simp_rw [hinner]
        exact intervalIntegral.integral_ofReal
      rw [hstep3, intervalIntegral.integral_ofReal]
    rw [hstep2, intervalIntegral.integral_ofReal]
  rw [hstep1, intervalIntegral.integral_ofReal]

private noncomputable def h1_G1 (a b : ℝ) (g : ℝ → ℝ) (P : Q311MaxCore.QuadParams) (u : ℝ) : ℝ :=
  ∫ x₃ in a..b, g (u + P.trip4.f P.b₃ x₃)

private noncomputable def h1_G2 (a b : ℝ) (g : ℝ → ℝ) (P : Q311MaxCore.QuadParams) (v : ℝ) : ℝ :=
  ∫ x₂ in a..b, h1_G1 a b g P (v + P.trip.f P.b₂ x₂)

private theorem h1_triple_lower {a b c : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (P : Q311MaxCore.QuadParams)
    (hlow : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      c ≤ g (h1_Φ P x₁ x₂ x₃)) :
    c * (b - a) ^ 3 ≤
      ∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
  have hf1 : Continuous (P.f P.b₁) := by unfold Q311MaxCore.QuadParams.f; fun_prop
  have hf2 : Continuous (P.trip.f P.b₂) := by unfold Q311MaxCore.QuadParams.f; fun_prop
  have hf3 : Continuous (P.trip4.f P.b₃) := by unfold Q311MaxCore.QuadParams.f; fun_prop
  have hG1 : Continuous (h1_G1 a b g P) := by
    unfold h1_G1
    exact h1_cont_paramR (fun u x₃ => g (u + P.trip4.f P.b₃ x₃))
      (hg.comp (continuous_fst.add (hf3.comp continuous_snd))) a b
  have hG2 : Continuous (h1_G2 a b g P) := by
    unfold h1_G2
    exact h1_cont_paramR (fun v x₂ => h1_G1 a b g P (v + P.trip.f P.b₂ x₂))
      (hG1.comp (continuous_fst.add (hf2.comp continuous_snd))) a b
  have hc1 : Continuous (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
    have heq : (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
        fun x₁ : ℝ => h1_G2 a b g P ((P.c : ℝ) + P.f P.b₁ x₁) := by
      ext x₁; rfl
    rw [heq]
    exact hG2.comp (continuous_const.add hf1)
  have hlow3 : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b,
      c * (b - a) ≤ ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂
    have hcont : Continuous (fun x₃ : ℝ => g (h1_Φ P x₁ x₂ x₃)) := by
      unfold h1_Φ
      exact hg.comp (continuous_const.add hf3)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c))
      (hcont.intervalIntegrable a b)
      (fun x₃ hx₃ => hlow x₁ hx₁ x₂ hx₂ x₃ hx₃)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    linarith
  have hlow2 : ∀ x₁ ∈ Icc a b,
      c * (b - a) ^ 2 ≤ ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁
    have hcont : Continuous (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
      have heq : (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
          fun x₂ : ℝ => h1_G1 a b g P ((P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂) := by
        ext x₂; rfl
      rw [heq]
      exact hG1.comp (continuous_const.add hf2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c * (b - a)))
      (hcont.intervalIntegrable a b)
      (fun x₂ hx₂ => hlow3 x₁ hx₁ x₂ hx₂)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    nlinarith
  have hm1 := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := c * (b - a) ^ 2))
    (hc1.intervalIntegrable a b)
    (fun x₁ hx₁ => hlow2 x₁ hx₁)
  rw [intervalIntegral.integral_const] at hm1
  simp only [smul_eq_mul] at hm1
  nlinarith

theorem archMain_real_and_lower (P : Q311MaxCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (P.archMain T).im = 0 ∧ (1 / 5 : ℝ) * (T : ℝ) ^ 3 ≤ (P.archMain T).re := by
  let Bnat : ℕ := 4 * (P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs)
  let T0 : ℕ := max 2 (Bnat)
  refine Filter.eventually_atTop.mpr ⟨T0, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left 2 (Bnat)).trans hT
  have hTB : Bnat ≤ T := (le_max_right 2 (Bnat)).trans hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hT2)
  have hL_ge1 : 1 ≤ Q311MaxCore.L T := by
    unfold Q311MaxCore.L
    have h4 : Real.exp 1 ≤ 2 * (T : ℝ) := by
      have h2T : (4 : ℝ) ≤ 2 * (T : ℝ) := by
        have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        linarith
      exact h1_exp_one_le_four.trans h2T
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hL20_ge1 : 1 ≤ (Q311MaxCore.L T) ^ 20 := one_le_pow₀ hL_ge1
  let δ : ℝ := Q311MaxCore.Δ T
  have hδ_pos : 0 < δ := by
    dsimp [δ, Q311MaxCore.Δ]
    exact div_pos (lt_of_lt_of_le zero_lt_one hL20_ge1) (sq_pos_of_pos hTR_pos)
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let D : ℝ := (P.lo T : ℝ)
  let U : ℝ := (P.hi T : ℝ)
  rw [h1_archMain_eq P T hδ_pos]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have hK_low : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      (1 / 5 : ℝ) ≤ h1_K δ D U (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    have hbnd := h1_box_bounds P T hTB hx₁ hx₂ hx₃
    have hΦ_ge : a ^ 2 / 4 ≤ h1_Φ P x₁ x₂ x₃ - D := hbnd.1
    have hU_sub_ge : a ^ 2 / 4 ≤ U - h1_Φ P x₁ x₂ x₃ := hbnd.2
    have hδa2 : 1 ≤ δ * a ^ 2 := by
      dsimp [δ, a, Q311MaxCore.Δ]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hTR_pos).ne']
      exact hL20_ge1
    have hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * (h1_Φ P x₁ x₂ x₃ - D) := by
      have h1 : δ * (a ^ 2 / 4) ≤ δ * (h1_Φ P x₁ x₂ x₃ - D) := mul_le_mul_of_nonneg_left hΦ_ge hδ_pos.le
      linarith only [mul_le_mul_of_nonneg_left hδa2 Real.pi_pos.le,
        mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    have hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - h1_Φ P x₁ x₂ x₃) := by
      have h1 : δ * (a ^ 2 / 4) ≤ δ * (U - h1_Φ P x₁ x₂ x₃) := mul_le_mul_of_nonneg_left hU_sub_ge hδ_pos.le
      linarith only [mul_le_mul_of_nonneg_left hδa2 Real.pi_pos.le,
        mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    exact h1_kernel_lower hδ_pos hv1 hv2
  have htri := h1_triple_lower hab (h1_cont_K δ D U) P hK_low
  have hba : b - a = (T : ℝ) := by dsimp [a, b]; ring
  rw [hba] at htri
  exact htri

end Q311MaxTrack1

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311

open Finset
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

noncomputable def quadComplete (a b k : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (k * (a*x^2 + b*x))

lemma quadComplete_vanish (a b k t : ZMod q) (hat : a*t = 0) (ht : k*(b*t) ≠ 0) :
    quadComplete a b k = 0 := by
  have hχ : ZMod.stdAddChar (k*(b*t)) ≠ 1 :=
    fun h => ht (((ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q _).mp h)
  have hmul : quadComplete a b k * ZMod.stdAddChar (k*(b*t)) = quadComplete a b k := by
    unfold quadComplete
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight t)
    intro x
    rw [← AddChar.map_add_eq_mul]
    change ZMod.stdAddChar _ = ZMod.stdAddChar (k * (a*(x+t)^2 + b*(x+t)))
    apply congrArg ZMod.stdAddChar
    linear_combination -k * (2*x+t) * hat
  by_contra hn
  exact hχ (mul_left_cancel₀ hn (hmul.trans (mul_one _).symm))

lemma firstGauss_zero (P : Params) (k : ZMod q) (hk : IsUnit k) (h : ¬q.Coprime P.D) :
    quadComplete (P.a : ZMod q) 1 k = 0 := by
  obtain ⟨p,hp,hpq,hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hq : 0 < q := NeZero.pos q
  apply quadComplete_vanish _ _ _ ((q/p : ℕ) : ZMod q)
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨m,hm⟩ := P.hbad p hp hpD
    exact ⟨m, by rw [hm,mul_right_comm p m (q/p),Nat.mul_div_cancel' hpq]⟩
  · rw [one_mul, ne_eq, hk.mul_right_eq_zero, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.not_le.mpr (Nat.div_lt_self hq hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos) hd)

lemma norm_quadComplete (a b k : ZMod q) (h : IsUnit (2 * k * a)) :
    ‖quadComplete a b k‖ = Real.sqrt q := by
  let f := fun x : ZMod q => ZMod.stdAddChar (k*(a*x^2+b*x))
  have hs : quadComplete a b k * conj (quadComplete a b k) = (q : ℂ) := by
    calc
      _ = ∑ y : ZMod q, ∑ t : ZMod q, f (y+t) * conj (f y) := by
        change (∑ x, f x) * conj (∑ y, f y) = _
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact (Fintype.sum_equiv (Equiv.addLeft y)
          (fun t => f (y+t)*conj (f y)) (fun x => f x*conj (f y)) (fun _ => rfl)).symm
      _ = ∑ t : ZMod q, f t * (∑ y : ZMod q, ZMod.stdAddChar (y*((2*k*a)*t))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [f]
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        apply congrArg ZMod.stdAddChar
        ring
      _ = (q : ℂ) := by
        simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), h.mul_right_eq_zero]
        rw [Finset.sum_eq_single 0]
        · simp [f, ZMod.card]
        · intro t _ ht
          simp [ht]
        · simp
  rw [Complex.mul_conj'] at hs
  have hr : ‖quadComplete a b k‖ ^ 2 = (q : ℝ) := by exact_mod_cast hs
  rw [← hr, Real.sqrt_sq (norm_nonneg _)]

omit [NeZero q] in
lemma goodUnits (P : Params) (h : q.Coprime P.D) :
    IsUnit (2 : ZMod q) ∧ IsUnit (P.a : ZMod q) ∧ IsUnit (P.b : ZMod q) ∧
    IsUnit (P.A : ZMod q) := by
  have u (x : ℕ) (hx : x ∣ P.a * P.b * P.A) : IsUnit (x : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_of_dvd fun p hp hd he =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt he (P.hsupp p hp (dvd_trans hd hx)) h
  have h2 : IsUnit ((2:ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (h.symm.of_dvd_left (P.hsmall _ Nat.prime_two (by decide)))
  exact ⟨by simpa using h2, u _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    u _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), u _ (dvd_mul_left _ _)⟩

noncomputable def pairComplete (x y k : ZMod q) : ℂ := by
  classical
  exact ∑ n : ZMod q, if IsUnit (x+n) ∧ IsUnit (y+n) then ZMod.stdAddChar (k*n) else 0

private def red (p : ℕ) (x : ZMod q) : ZMod p := (x.val : ZMod p)

private lemma red_add {p : ℕ} (hp : p ∣ q) (x y : ZMod q) :
    red p (x+y) = red p x + red p y := by
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, red] using
    (ZMod.castHom hp (ZMod p)).map_add x y

private lemma red_sub {p : ℕ} (hp : p ∣ q) (x y : ZMod q) :
    red p (x-y) = red p x - red p y := by
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, red] using
    (ZMod.castHom hp (ZMod p)).map_sub x y

private lemma red_nat {p m : ℕ} (hp : p ∣ q) (hm : p ∣ m) : red p (m : ZMod q) = 0 := by
  rw [red, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hp), map_natCast,
    ZMod.natCast_eq_zero_iff]
  exact hm

private lemma unit_iff_red (x : ZMod q) :
    IsUnit x ↔ ∀ p ∈ q.primeFactors, red p x ≠ 0 := by
  have hc : IsUnit x ↔ x.val.Coprime q := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val q
  rw [hc]
  constructor
  · intro h p hp he
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.not_coprime_of_dvd_of_dvd hp'.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp he) hd h
  · intro h
    exact Nat.coprime_of_dvd fun p hp hv hd => h p
      (Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩) ((ZMod.natCast_eq_zero_iff _ _).mpr hv)

private noncomputable def mask (x y n : ZMod q) (p : ℕ) : ℂ :=
  if red p (x+n) = 0 ∨ red p (y+n) = 0 then -1 else 0

private lemma pairExpand (x y k : ZMod q) :
    pairComplete x y k =
      ∑ S ∈ q.primeFactors.powerset,
        ∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p := by
  classical
  rw [Finset.sum_comm]
  unfold pairComplete
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, ← Finset.prod_one_add]
  by_cases h : IsUnit (x+n) ∧ IsUnit (y+n)
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro p hp
    simp [mask, (unit_iff_red _).mp h.1 p hp, (unit_iff_red _).mp h.2 p hp]
  · rw [ite_eq_right h]
    obtain ⟨p,hp,hz⟩ : ∃ p ∈ q.primeFactors, red p (x+n) = 0 ∨ red p (y+n) = 0 := by
      by_contra! he
      exact h ⟨(unit_iff_red _).mpr fun p hp => (he p hp).1,
        (unit_iff_red _).mpr fun p hp => (he p hp).2⟩
    rw [Finset.prod_eq_zero hp (by simp [mask,hz]), mul_zero]

private lemma maskSum_zero (x y k : ZMod q) (hk : IsUnit k)
    {S : Finset ℕ} (hS : S ⊆ q.primeFactors) (h : ¬(S = q.primeFactors ∧ Squarefree q)) :
    (∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p) = 0 := by
  let m := ∏ p ∈ S, p
  have hmq : m ∣ q := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hS)
      (Nat.prod_primeFactors_dvd q)
  have hmq' : ¬ q ∣ m := by
    intro hd
    have he : m = q := Nat.dvd_antisymm hmq hd
    have hpf : m.primeFactors = S :=
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
    rw [he] at hpf
    apply h
    refine ⟨hpf.symm, ?_⟩
    have he' : (∏ p ∈ q.primeFactors, p) = q := by rw [hpf]; exact he
    exact he' ▸ Nat.squarefree_prod_primeFactors q
  have hχ : ZMod.stdAddChar (k*(m : ZMod q)) ≠ 1 := by
    rw [ne_eq, (ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q _,
      hk.mul_right_eq_zero, ZMod.natCast_eq_zero_iff]
    exact hmq'
  have hperiod (n : ZMod q) :
      (∏ p ∈ S, mask x y (n + (m : ZMod q)) p) = ∏ p ∈ S, mask x y n p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpd : p ∣ q := (Nat.mem_primeFactors.mp (hS hp)).2.1
    have hpm : p ∣ m := Finset.dvd_prod_of_mem (fun i => i) hp
    unfold mask
    rw [← add_assoc, ← add_assoc, red_add hpd (x+n), red_add hpd (y+n),
      red_nat hpd hpm, add_zero, add_zero]
  have hmul :
      (∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p) *
        ZMod.stdAddChar (k*(m : ZMod q)) =
      (∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p) := by
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (m : ZMod q))
    intro n
    simp only [Equiv.coe_addRight, hperiod, mul_add, AddChar.map_add_eq_mul]
    ring
  by_contra hn
  exact hχ (mul_left_cancel₀ hn (hmul.trans (mul_one _).symm))

lemma pairComplete_nonsquarefree (x y k : ZMod q) (hk : IsUnit k) (hq : ¬Squarefree q) :
    pairComplete x y k = 0 := by
  rw [pairExpand]
  exact Finset.sum_eq_zero fun _ hS => maskSum_zero x y k hk
    (Finset.mem_powerset.mp hS) (fun h => hq h.2)

private lemma red_ext (h : Squarefree q) (u v : ZMod q)
    (he : ∀ p ∈ q.primeFactors, red p u = red p v) : u = v := by
  have hd : q ∣ (u-v).val := by
    by_cases hz : (u-v).val = 0
    · rw [hz]; exact dvd_zero _
    have hs : q.primeFactors ⊆ (u-v).val.primeFactors := by
      intro p hp
      obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
      refine Nat.mem_primeFactors.mpr ⟨hp',?_,hz⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change red p (u-v) = 0
      rw [red_sub hpd, he _ hp, sub_self]
    simpa only [Nat.prod_primeFactors_of_squarefree h] using
      (Nat.prod_primeFactors_dvd_iff hz).mpr hs
  have he' := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [ZMod.natCast_zmod_val] at he'
  exact sub_eq_zero.mp he'

private lemma card_mask_support (x y : ZMod q) (h : Squarefree q) :
    (Finset.univ.filter (fun n : ZMod q =>
      (∏ p ∈ q.primeFactors, mask x y n p) ≠ 0)).card ≤ 2 ^ q.primeFactors.card := by
  let code (n : ZMod q) := q.primeFactors.filter fun p => red p (x+n) = 0
  have hor (n : ZMod q) (hn : (∏ p ∈ q.primeFactors, mask x y n p) ≠ 0)
      (p : ℕ) (hp : p ∈ q.primeFactors) : red p (x+n) = 0 ∨ red p (y+n) = 0 := by
    by_contra hno
    exact hn (Finset.prod_eq_zero hp (by simp [mask,hno]))
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn code
  · intro n _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro n hn m hm he
    apply red_ext h
    intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have hiff : red p (x+n) = 0 ↔ red p (x+m) = 0 := by
      simpa only [code, Finset.mem_filter, hp, true_and] using
        (show p ∈ code n ↔ p ∈ code m by rw [he])
    by_cases hx : red p (x+n) = 0
    · have hh := hx.trans (hiff.mp hx).symm
      rw [red_add hd, red_add hd] at hh
      exact add_left_cancel hh
    · have hy := (hor _ (Finset.mem_filter.mp hn).2 _ hp).resolve_left hx
      have hy' := (hor _ (Finset.mem_filter.mp hm).2 _ hp).resolve_left (mt hiff.mpr hx)
      have hh := hy.trans hy'.symm
      rw [red_add hd, red_add hd] at hh
      exact add_left_cancel hh

lemma norm_pairComplete_le (x y k : ZMod q) (hk : IsUnit k) :
    ‖pairComplete x y k‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
  by_cases hq : Squarefree q
  swap
  · rw [pairComplete_nonsquarefree x y k hk hq, norm_zero]
    positivity
  rw [pairExpand, Finset.sum_eq_single q.primeFactors]
  · let S := Finset.univ.filter (fun n : ZMod q =>
      (∏ p ∈ q.primeFactors, mask x y n p) ≠ 0)
    let f := fun n : ZMod q => ZMod.stdAddChar (k*n) * ∏ p ∈ q.primeFactors, mask x y n p
    change ‖∑ n, f n‖ ≤ _
    have hr : (∑ n ∈ S, f n) = ∑ n, f n := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn hno
      simp only [S, Finset.mem_filter, hn, true_and, not_ne_iff] at hno
      simp [f,hno]
    rw [← hr]
    calc
      _ ≤ ∑ n ∈ S, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, (1:ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [show f n = ZMod.stdAddChar (k*n) * ∏ p ∈ q.primeFactors, mask x y n p from rfl,
          norm_mul, AddChar.norm_apply, one_mul, norm_prod]
        apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        intro p _
        unfold mask
        split_ifs <;> simp
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_mask_support x y hq
  · exact fun S hs he => maskSum_zero x y k hk (Finset.mem_powerset.mp hs)
      (fun h => he h.1)
  · simp

noncomputable def primeComplete (P : Params) (t k : ZMod q) : ℂ := by
  classical
  exact ∑ n : ZMod q, if IsUnit ((P.c : ZMod q) + P.D*n) ∧
    IsUnit ((P.c' : ZMod q) + P.D*(n-P.A*t)) then ZMod.stdAddChar (k*n) else 0

lemma primeComplete_estimates (P : Params) (t k : ZMod q) (hk : IsUnit k)
    (h : q.Coprime P.D) :
    ‖primeComplete P t k‖ ≤ (2 : ℝ) ^ q.primeFactors.card ∧
    (¬Squarefree q → primeComplete P t k = 0) := by
  classical
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  let x : ZMod q := ↑(u⁻¹) * (P.c : ZMod q)
  let y : ZMod q := ↑(u⁻¹) * (P.c' : ZMod q) - P.A*t
  have he : primeComplete P t k = pairComplete x y k := by
    unfold primeComplete pairComplete
    refine Finset.sum_congr rfl fun n _ => ?_
    have hx : (P.c : ZMod q) + P.D*n = (u : ZMod q)*(x+n) := by
      dsimp only [x]
      rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, hu]
    have hy : (P.c' : ZMod q) + P.D*(n-P.A*t) = (u : ZMod q)*(y+n) := by
      dsimp only [y]
      rw [mul_add, mul_sub (u : ZMod q), ← mul_assoc (u : ZMod q), Units.mul_inv, one_mul, hu]
      ring
    simp only [hx, hy, u.isUnit.mul_left_iff]
  rw [he]
  exact ⟨norm_pairComplete_le _ _ _ hk, pairComplete_nonsquarefree _ _ _ hk⟩

noncomputable def arcNumerator (P : Params) (t k : ZMod q) : ℂ :=
  ZMod.stdAddChar (k*((P.d : ZMod q)*t^2+(P.bt : ZMod q)*t)) *
  quadComplete P.a 1 k * quadComplete P.b P.b₂ k * quadComplete P.b4 P.b₃ k *
  primeComplete P t (-k)

private lemma totientSix (P : Params) (h : q.Coprime P.D) (hs : Squarefree q) :
    ((2:ℕ)^q.primeFactors.card)^6 * q^5 ≤ q.totient^6 := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hphi : q.totient = ∏ p ∈ q.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self (NeZero.pos q), one_mul]
  have h1 : ∀ p ∈ q.primeFactors, (2:ℕ)^6 * p^5 ≤ (p-1)^6 := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hh : 10^12 < p := lt_of_not_ge fun he =>
      Nat.not_coprime_of_dvd_of_dvd hp'.one_lt hd (P.hsmall p hp' he) h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^6 by decide)
    calc
      2^6 * (2^6 * p^5) = 4096 * p^5 := by ring
      _ ≤ p * p^5 := Nat.mul_le_mul_right _ (by omega)
      _ = p^6 := by ring
      _ ≤ (2*(p-1))^6 := Nat.pow_le_pow_left (by omega) _
      _ = 2^6 * (p-1)^6 := mul_pow _ _ _
  have h2 := Finset.prod_le_prod h1
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow, hprod,
    Finset.prod_pow, ← hphi, ← pow_mul, Nat.mul_comm 6, pow_mul] at h2

private noncomputable def root3 (n : ℕ) : ℝ := (n:ℝ)^((3:ℝ)⁻¹)

private lemma cube_root3 (n : ℕ) : (root3 n)^3 = (n:ℝ) := by
  simpa [root3] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n)
    (show (3:ℕ) ≠ 0 by decide)

private lemma root3_pos (n : ℕ) (hn : 0 < n) : 0 < root3 n := by
  unfold root3
  positivity

private lemma coeffSix (P : Params) (h : q.Coprime P.D) (hs : Squarefree q) :
    (2:ℝ)^q.primeFactors.card / ((q.totient:ℝ)*Real.sqrt q) ≤ 1 / ((q:ℝ)*root3 q) := by
  have hq : 0 < q := NeZero.pos q
  have ht := Nat.totient_pos.mpr hq
  have hr := root3_pos q hq
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp
  have h6 : ((2:ℝ)^q.primeFactors.card)^6 * (q:ℝ)^5 ≤ (q.totient:ℝ)^6 := by
    exact_mod_cast totientSix P h hs
  calc
    _ = ((2:ℝ)^q.primeFactors.card)^6 * (q:ℝ)^6 * ((root3 q)^3)^2 := by ring
    _ = ((2:ℝ)^q.primeFactors.card)^6 * (q:ℝ)^5 * (q:ℝ)^3 := by rw [cube_root3]; ring
    _ ≤ (q.totient:ℝ)^6 * (q:ℝ)^3 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (q.totient:ℝ)^6 * ((Real.sqrt q)^2)^3 := by rw [Real.sq_sqrt (by positivity)]
    _ = _ := by ring

lemma norm_arcNumerator (P : Params) (t k : ZMod q) (hk : IsUnit k)
    (h : q.Coprime P.D) :
    ‖arcNumerator P t k‖ ≤ Real.sqrt q ^ 3 * (2:ℝ)^q.primeFactors.card := by
  obtain ⟨h2,ha,hb,_⟩ := goodUnits P h
  have hb4 : IsUnit (P.b4 : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_of_dvd fun p hp hd he =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt he (P.hsupp4 p hp hd) h
  have h2k := h2.mul hk
  unfold arcNumerator
  rw [norm_mul, norm_mul, norm_mul, norm_mul, AddChar.norm_apply, one_mul,
    norm_quadComplete _ _ _ (h2k.mul ha), norm_quadComplete _ _ _ (h2k.mul hb),
    norm_quadComplete _ _ _ (h2k.mul hb4)]
  rw [show Real.sqrt q ^ 3 = Real.sqrt q * Real.sqrt q * Real.sqrt q by ring]
  exact mul_le_mul_of_nonneg_left (primeComplete_estimates P t _ hk.neg h).1 (by positivity)

lemma arcNumerator_bad (P : Params) (t k : ZMod q) (hk : IsUnit k)
    (h : ¬q.Coprime P.D ∨ ¬Squarefree q) : arcNumerator P t k = 0 := by
  by_cases hd : q.Coprime P.D
  · simp only [arcNumerator, (primeComplete_estimates P t _ hk.neg hd).2
      (h.resolve_left (not_not.mpr hd)), mul_zero]
  · simp only [arcNumerator, firstGauss_zero P k hk hd, mul_zero, zero_mul]

noncomputable def arcMass (P : Params) (t : ZMod q) : ℝ :=
  (∑ k : (ZMod q)ˣ, ‖arcNumerator P t k‖) /
    ((q : ℝ)^2 * (q.totient : ℝ)^2)

lemma arcMass_bad (P : Params) (t : ZMod q) (h : ¬ q.Coprime P.D ∨ ¬ Squarefree q) :
    arcMass P t = 0 := by
  have hz (k : (ZMod q)ˣ) : arcNumerator P t k = 0 := arcNumerator_bad P t _ k.isUnit h
  simp [arcMass,hz]

private lemma arcMass_le (P : Params) (t : ZMod q) :
    arcMass P t ≤ 1 / ((q:ℝ) * root3 q) := by
  have hq : 0 < q := NeZero.pos q
  have ht := Nat.totient_pos.mpr hq
  have hr := root3_pos q hq
  by_cases h : q.Coprime P.D ∧ Squarefree q
  swap
  · rw [arcMass_bad P t (not_and_or.mp h)]
    positivity
  have hqp : 0 < (q : ℝ) := by positivity
  have hφp : 0 < (q.totient : ℝ) := by positivity
  have hs : 0 < Real.sqrt q := by positivity
  apply le_trans _ (coeffSix P h.1 h.2)
  unfold arcMass
  calc
    _ ≤ (∑ _k : (ZMod q)ˣ, Real.sqrt q ^ 3 * (2:ℝ)^q.primeFactors.card) /
          ((q : ℝ)^2 * (q.totient : ℝ)^2) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ =>
          norm_arcNumerator P t _ k.isUnit h.1) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      field_simp
      ring_nf
      rw [show Real.sqrt q ^ 4 = (q:ℝ)^2 by
        rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hqp.le]]

noncomputable def majorWeight (n : ℕ) : ℝ :=
  if n ≤ 10^12 then 0 else 1 / ((n:ℝ) * root3 n)

lemma arcMass_le_majorWeight (P : Params) (t : ZMod q) (hq : 1 < q) :
    arcMass P t ≤ majorWeight q := by
  unfold majorWeight
  split_ifs with hs
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq.ne'
    have hb : ¬q.Coprime P.D := Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd
      (P.hsmall _ hp ((Nat.le_of_dvd (by omega) hd).trans hs))
    exact (arcMass_bad P t (.inl hb)).le
  · exact arcMass_le P t

private lemma rootStep (n : ℕ) (hn : 0 < n) :
    1 / (((n+1:ℕ):ℝ) * root3 (n+1)) ≤ 3/root3 n - 3/root3 (n+1) := by
  let r := root3 n
  let s := root3 (n+1)
  have hr : 0 < r := root3_pos n hn
  have hs : 0 < s := root3_pos _ (Nat.succ_pos _)
  have hr3 : r^3 = (n:ℝ) := cube_root3 _
  have hs3 : s^3 = ((n+1:ℕ):ℝ) := cube_root3 _
  have hd : s^3-r^3 = 1 := by rw [hs3,hr3]; push_cast; ring
  have hrs : r ≤ s := (pow_le_pow_iff_left₀ hr.le hs.le (by decide : (3:ℕ) ≠ 0)).mp
    (by linarith)
  have hu : r*s^2 + r^2*s + r^3 ≤ 3*s^3 := by
    have h1 := mul_le_mul_of_nonneg_right hrs (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrs 2) hs.le
    linarith [pow_le_pow_left₀ hr.le hrs 3]
  have hb : r ≤ 3*s^3*(s-r) := by
    calc
      r = (r*s^2+r^2*s+r^3)*(s-r) := by linear_combination -r*hd
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hrs)
  change 1 / (((n+1:ℕ):ℝ) * s) ≤ 3/r - 3/s
  rw [← hs3]
  field_simp
  linarith

private lemma tail_from (Q : ℕ) (hQ : 10^12 ≤ Q) :
    (∑ n ∈ Ioc (10^12) Q, majorWeight n) ≤ 3 / 10000 - 3 / root3 Q := by
  refine Nat.le_induction ?_ ?_ Q hQ
  · have he : root3 (10^12) = 10000 := by
      have hp := root3_pos (10^12) (by decide)
      apply le_antisymm
      · apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
        rw [cube_root3]
        norm_num
      · apply (pow_le_pow_iff_left₀ (by positivity) hp.le (by decide : (3:ℕ) ≠ 0)).mp
        rw [cube_root3]
        norm_num
    rw [Ioc_self, sum_empty, he, sub_self]
  · intro n hn ih
    rw [sum_Ioc_succ_top hn]
    have hd : majorWeight (n+1) ≤ 3 / root3 n - 3 / root3 (n+1) := by
      rw [majorWeight, ite_eq_right (show ¬ n+1 ≤ 10^12 by omega)]
      exact rootStep n (by omega)
    linarith

lemma majorWeight_sum (Q : ℕ) :
    (∑ q ∈ Ioc 1 Q, majorWeight q) ≤ 3 / 10000 := by
  have he : (∑ q ∈ Ioc (10^12) Q, majorWeight q) = ∑ q ∈ Ioc 1 Q, majorWeight q := by
    apply Finset.sum_subset
    · intro q hq
      simp only [mem_Ioc] at *
      omega
    · intro q hq hno
      simp only [mem_Ioc] at hq hno
      exact ite_eq_left (show q ≤ 10^12 by omega)
  rw [← he]
  by_cases hQ : 10^12 ≤ Q
  · have hp := root3_pos Q (by omega)
    exact (tail_from _ hQ).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega : Q ≤ 10^12), sum_empty]
    norm_num

noncomputable def arcMean (P : Params) (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    (∑ t : ZMod n, arcMass P t) / (n:ℝ)

lemma arcMean_spec (P : Params) :
    arcMean P q = (∑ t : ZMod q, arcMass P t) / (q:ℝ) := by
  simp [arcMean, NeZero.ne q]

theorem majorTail (P : Params) (Q : ℕ) :
    (∑ n ∈ Ioc 1 Q, arcMean P n) ≤ 3 / 10000 := by
  apply le_trans _ (majorWeight_sum Q)
  apply Finset.sum_le_sum
  intro n hn
  have h1 := (Finset.mem_Ioc.mp hn).1
  have hn' : 0 < n := by omega
  have : NeZero n := ⟨hn'.ne'⟩
  rw [arcMean_spec, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _t : ZMod n, majorWeight n := Finset.sum_le_sum fun t _ =>
      arcMass_le_majorWeight P t h1
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

noncomputable def arcCoeff (P : Params) (n : ℕ) : ℂ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    (∑ t : ZMod n, ∑ k : (ZMod n)ˣ, arcNumerator P t k) /
      ((n : ℂ)^3 * (n.totient : ℂ)^2)

lemma arcCoeff_spec (P : Params) :
    arcCoeff P q = (∑ t : ZMod q, ∑ k : (ZMod q)ˣ, arcNumerator P t k) /
      ((q : ℂ)^3 * (q.totient : ℂ)^2) := by
  simp [arcCoeff, NeZero.ne q]

lemma arcCoeff_one (P : Params) : arcCoeff P 1 = 1 := by
  have hu (x : ZMod 1) : IsUnit x := by rw [Subsingleton.elim x 1]; exact isUnit_one
  have hz (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
    rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one]
  rw [arcCoeff_spec]
  simp only [arcNumerator, primeComplete, quadComplete, hu, hz, and_self, ite_true]
  simp

lemma norm_arcCoeff_le (P : Params) : ‖arcCoeff P q‖ ≤ arcMean P q := by
  rw [arcCoeff_spec, arcMean_spec, norm_div, norm_mul, norm_pow, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  unfold arcMass
  rw [← Finset.sum_div, div_div]
  have hh : (q : ℝ)^3 * (q.totient : ℝ)^2 =
      (q : ℝ)^2 * (q.totient : ℝ)^2 * q := by ring
  rw [hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => norm_sum_le _ _)

theorem majorSeries_close (P : Params) (Q : ℕ) (hQ : 1 ≤ Q) :
    ‖(∑ n ∈ Icc 1 Q, arcCoeff P n) - 1‖ ≤ 3 / 10000 := by
  rw [Finset.Icc_eq_cons_Ioc hQ, Finset.sum_cons, arcCoeff_one, add_sub_cancel_left]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (majorTail P Q)
  refine Finset.sum_le_sum fun n hn => ?_
  have : NeZero n := ⟨by have := (Finset.mem_Ioc.mp hn).1; omega⟩
  exact norm_arcCoeff_le P

theorem majorSeries_pos (P : Params) (Q : ℕ) (hQ : 1 ≤ Q) :
    9997 / 10000 ≤ (∑ n ∈ Icc 1 Q, arcCoeff P n).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (majorSeries_close P Q hQ))).1
  rw [Complex.sub_re, Complex.one_re] at h
  linarith

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311

open Finset Q311MaxCore
open scoped Classical

private lemma paD (P : Params) (p : ℕ) (hp : p.Prime) (hd : p ∣ P.A) : p ∣ P.D :=
  P.hsupp p hp (dvd_mul_of_dvd_right hd _)

private lemma intUnit (n : ℕ) (x : ℤ) :
    IsUnit (x : ZMod n) ↔ n.Coprime x.natAbs := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

private lemma unitRed (B D q : ℕ) (c n : ℤ) (hc : D.Coprime c.natAbs)
    (hb : ∀ p, Nat.Prime p → p ∣ B → p ∣ D) :
    IsUnit ((c + D*n : ℤ) : ZMod (B*q)) ↔ IsUnit ((c : ZMod q) + D * (n : ZMod q)) := by
  have h : B.Coprime (c + D*n).natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hd he
    have hv := hb _ hp hd
    have hx : (p : ℤ) ∣ c + D*n := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he)
    have hy : (p : ℤ) ∣ D*n := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hv) _
    have hz : (p : ℤ) ∣ c := (dvd_add_left hy).mp hx
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hv
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz)) hc
  rw [intUnit, Nat.coprime_mul_iff_left, and_iff_right h, ← intUnit]
  push_cast
  rfl

variable {q : ℕ} [NeZero q]

lemma totient_DA (P : Params) :
    (P.D*P.A*q).totient = P.A * (P.D*q).totient := by
  have hd : 0 < P.D*q := Nat.mul_pos P.hD (NeZero.pos q)
  have he : (P.D * P.A * q).primeFactors = (P.D*q).primeFactors := by
    rw [show P.D*P.A*q = (P.D*q)*P.A by ring,
      Nat.primeFactors_mul hd.ne' P.hA.ne', Finset.union_eq_left]
    intro p hp
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp', dvd_mul_of_dvd_left (paD P p hp' hd') _, hd.ne'⟩
  have h := Nat.totient_mul_prod_primeFactors (P.D * P.A * q)
  rw [he] at h
  apply Nat.mul_right_cancel (show 0 < ∏ p ∈ (P.D*q).primeFactors, p from
    Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos))
  rw [h, mul_assoc P.A, Nat.totient_mul_prod_primeFactors]
  ring

lemma e_eq_std (a : ℕ) (n : ℤ) :
    Q311MaxCore.e ((a:ℝ) * (n:ℝ) / (q:ℝ)) = ZMod.stdAddChar ((a:ZMod q) * (n:ZMod q)) := by
  rw [show (a:ZMod q) * (n:ZMod q) = ((a*n : ℤ) : ZMod q) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold Q311MaxCore.e
  push_cast
  congr 1
  ring

lemma sum_range_zmod (f : ZMod q → ℂ) :
    (∑ i ∈ range q, f i) = ∑ i : ZMod q, f i := by
  symm
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.val_lt
  · exact fun _ _ _ _ he => ZMod.val_injective q he
  · intro i hi
    exact ⟨(i : ZMod q),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro i _
    rw [ZMod.natCast_zmod_val]

lemma sum_range_units (f : ℕ → ℂ) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q).val)
  · intro a _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime a⟩
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective q he)
  · intro a ha
    obtain ⟨hr,hc⟩ := mem_filter.mp ha
    obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hc
    exact ⟨u,mem_univ _, by rw [hu,ZMod.val_natCast_of_lt (mem_range.mp hr)]⟩
  · exact fun _ _ => rfl

lemma gsum_spec (W : QuadParams) (b : ℤ) (a : ℕ) :
    W.Gsum b a q = quadComplete (W.A : ZMod q) b a := by
  unfold QuadParams.Gsum quadComplete
  rw [← sum_range_zmod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e_eq_std]
  simp only [QuadParams.fInt, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

private lemma phase_split (P : Params) (a i j : ℕ) :
    e ((a:ℝ) / q * ((P.g j:ℝ) - (i:ℝ))) =
      ZMod.stdAddChar ((a:ZMod q)*((P.d:ZMod q)*(j:ZMod q)^2+(P.bt:ZMod q)*(j:ZMod q))) *
      ZMod.stdAddChar (-(a:ZMod q)*(i:ZMod q)) := by
  rw [show (a:ℝ) / q * ((P.g j:ℝ) - (i:ℝ)) =
    (a:ℝ) * ((P.g j - i : ℤ):ℝ) / q by push_cast; ring,
    e_eq_std, ← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  unfold Params.g
  push_cast
  ring

private lemma phasesNF (a b c : ℂ) (X Y : Prop) [Decidable X] [Decidable Y] [Decidable (X ∧ Y)] :
    a * b * (if Y then c else 0) * (if X then c else 0) =
      c^2 * (a * (if X ∧ Y then b else 0)) := by
  by_cases h : X <;> by_cases h' : Y <;> simp [h,h']
  ring

lemma M_spec (P : Params) (a : ℕ) :
    M P q a = ((P.D:ℂ)/(P.D*q).totient)^2 *
      ∑ t : ZMod q, ZMod.stdAddChar ((a:ZMod q)*((P.d:ZMod q)*t^2+(P.bt:ZMod q)*t)) *
          primeComplete P t (-(a:ZMod q)) := by
  have hA : (P.A:ℂ) ≠ 0 := by exact_mod_cast P.hA.ne'
  have hφ : ((P.D:ℂ)*P.A)/(P.D*P.A*q).totient = (P.D:ℂ)/(P.D*q).totient := by
    rw [totient_DA, Nat.cast_mul, mul_comm (P.D:ℂ), mul_div_mul_left _ _ hA]
  unfold M
  rw [Finset.sum_comm, ← sum_range_zmod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold primeComplete
  rw [← sum_range_zmod, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := unitRed P.D P.D q P.c i P.hcop (fun _ _ h => h)
  have h2 := unitRed (P.D*P.A) P.D q P.c' (i-P.A*(j:ℤ)) P.hcop'
    (fun p hp hd => (hp.dvd_mul.mp hd).elim id (paD P p hp))
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h1 h2
  simp only [phase_split (q:=q), hφ, h1, h2]
  exact phasesNF _ _ _ _ _

lemma cq_spec (P : Params) (w : ℕ → ℤ → ℂ) :
    (P.plan w).cq (M P) q =
      ((P.D : ℂ) / P.D.totient)^2 * arcCoeff P q := by
  rw [QuadParams.cq, sum_range_units, arcCoeff_spec, Finset.sum_comm
    (s := (Finset.univ : Finset (ZMod q))) (t := (Finset.univ : Finset (ZMod q)ˣ)),
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [gsum_spec, ZMod.natCast_zmod_val, QuadParams.b₁, QuadParams.trip, QuadParams.trip4,
    QuadParams.A, Params.plan, Int.cast_one]
  by_cases h : q.Coprime P.D
  · rw [M_spec, Nat.totient_mul h.symm, Nat.cast_mul, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_div,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ZMod.natCast_zmod_val]
    unfold arcNumerator
    ring
  · have hz (t : ZMod q) : arcNumerator P t k = 0 :=
      arcNumerator_bad P t k k.isUnit (.inl h)
    simp only [firstGauss_zero P k k.isUnit h, hz, Finset.sum_const_zero,
      zero_div, zero_mul, mul_zero]

theorem cq_lower (P : Params) (w : ℕ → ℤ → ℂ) (Q : ℕ) (hQ : 1 ≤ Q) :
    (1/2 : ℝ) ≤ (∑ q ∈ Icc 1 Q, (P.plan w).cq (M P) q).re := by
  let s : ℝ := P.D / (P.D.totient : ℝ)
  have hs : 1 ≤ s := (one_le_div (show (0:ℝ) < (P.D.totient:ℝ) by
    exact_mod_cast Nat.totient_pos.mpr P.hD)).mpr (by exact_mod_cast Nat.totient_le P.D)
  have he : (∑ q ∈ Icc 1 Q, (P.plan w).cq (M P) q) =
      ((s^2:ℝ):ℂ) * (∑ q ∈ Icc 1 Q, arcCoeff P q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : NeZero n := ⟨by have := (mem_Icc.mp hn).1; omega⟩
    rw [cq_spec]
    dsimp only [s]
    push_cast
    rfl
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp := majorSeries_pos P Q hQ
  exact (le_trans (by norm_num : (1/2:ℝ) ≤ 9997/10000) hp).trans
    (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hs))

theorem cq_eventually (P : Params) (w : ℕ → ℤ → ℂ) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (1/2 : ℝ) ≤ (∑ q ∈ Icc 1 (Qcut T), (P.plan w).cq (M P) q).re := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with T hT
  apply cq_lower
  unfold Qcut
  apply Nat.le_floor
  rw [Nat.cast_one]
  apply one_le_pow₀
  unfold L
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  linarith [Real.exp_one_lt_d9, show (2:ℝ) ≤ T by exact_mod_cast hT]

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q311
open MeasureTheory Set Filter
open scoped BigOperators Interval

private theorem h1_e_add (s t : ℝ) :
    Q311MaxCore.e (s + t) = Q311MaxCore.e s * Q311MaxCore.e t := by
  unfold Q311MaxCore.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem h1_cont_e_mul (k : ℝ) : Continuous (fun α : ℝ => Q311MaxCore.e (k * α)) := by
  unfold Q311MaxCore.e
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private theorem h1_integral_e_int_ne_zero (a : ℝ) (m : ℤ) (hm : m ≠ 0) :
    (∫ α in a..(a + 1), Q311MaxCore.e ((m : ℝ) * α)) = 0 := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hω : ω ≠ 0 := by
    dsimp [ω]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Int.cast_ne_zero.mpr hm
  have hderiv : ∀ α ∈ uIcc a (a + 1),
      HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (Q311MaxCore.e ((m : ℝ) * α)) α := by
    intro α _
    have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) α :=
      ((hasDerivAt_id α).ofReal_comp).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω) α :=
      (h1.cexp).div_const ω
    have heq : Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω = Q311MaxCore.e ((m : ℝ) * α) := by
      rw [mul_one, mul_div_cancel_right₀ _ hω]
      unfold Q311MaxCore.e
      congr 1
      push_cast
      ring
    rwa [heq] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((h1_cont_e_mul (m : ℝ)).intervalIntegrable a (a + 1))]
  have hper : Complex.exp (ω * ((a + 1 : ℝ) : ℂ)) = Complex.exp (ω * (a : ℂ)) := by
    have hsplit : ω * ((a + 1 : ℝ) : ℂ) =
        ω * (a : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [ω]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

private theorem h1_cont_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem extract_weight (P : Q311MaxCore.QuadParams) {T : ℕ}
    (hpos : 0 < (P.Rcount T).re) :
    ∃ x₁ x₂ x₃ : ℤ, P.w T (P.FInt x₁ x₂ x₃) ≠ 0 := by
  by_contra hno
  let I : Finset ℤ := Finset.Ioc (T : ℤ) (2 * (T : ℤ))
  let Pr : Finset ℤ := Finset.Icc 0 (P.U T : ℤ)
  let a : ℝ := -2 * Q311MaxCore.Δ T
  have hb : 1 - 2 * Q311MaxCore.Δ T = a + 1 := by dsimp [a]; ring
  have hexp : ∀ α : ℝ, P.integrand T α =
      ∑ p ∈ Pr, ∑ x₃ ∈ I, ∑ x₂ ∈ I, ∑ x₁ ∈ I,
        P.w T p *
          Q311MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold Q311MaxCore.QuadParams.integrand Q311MaxCore.QuadParams.S Q311MaxCore.QuadParams.Psum
    change Q311MaxCore.e ((P.c : ℝ) * α) *
        (∑ t ∈ I, Q311MaxCore.e (α * (P.fInt P.b₁ t : ℝ))) *
        (∑ t ∈ I, Q311MaxCore.e (α * (P.trip.fInt P.b₂ t : ℝ))) *
        (∑ t ∈ I, Q311MaxCore.e (α * (P.trip4.fInt P.b₃ t : ℝ))) *
        (∑ p ∈ Pr, P.w T p * Q311MaxCore.e (-(p : ℝ) * α)) = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun p _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₃ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₂ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₁ _ => ?_
    have he : Q311MaxCore.e ((P.c : ℝ) * α) *
        Q311MaxCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
        Q311MaxCore.e (α * (P.trip.fInt P.b₂ x₂ : ℝ)) *
        Q311MaxCore.e (α * (P.trip4.fInt P.b₃ x₃ : ℝ)) *
        (P.w T p * Q311MaxCore.e (-(p : ℝ) * α)) =
        P.w T p * (Q311MaxCore.e ((P.c : ℝ) * α) *
          Q311MaxCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
          Q311MaxCore.e (α * (P.trip.fInt P.b₂ x₂ : ℝ)) *
          Q311MaxCore.e (α * (P.trip4.fInt P.b₃ x₃ : ℝ)) *
          Q311MaxCore.e (-(p : ℝ) * α)) := by ring
    rw [he, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
    congr 2
    unfold Q311MaxCore.QuadParams.FInt
    push_cast
    ring
  have hterm_cont : ∀ (x₁ x₂ x₃ : ℤ) (p : ℤ),
      Continuous (fun α : ℝ => P.w T p *
        Q311MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) := by
    intro x₁ x₂ x₃ p
    exact continuous_const.mul
      (h1_cont_e_mul ((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ))
  have hterm_zero : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I, ∀ p ∈ Pr,
      (∫ α in a..(a + 1), P.w T p *
        Q311MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) = 0 := by
    intro x₁ _ x₂ _ x₃ _ p hpPr

    by_cases hw : P.w T p = 0
    · simp [hw]
    have hne : P.FInt x₁ x₂ x₃ - (p : ℤ) ≠ 0 := by
      intro hsub
      have heq : P.FInt x₁ x₂ x₃ = p := sub_eq_zero.mp hsub
      exact hno ⟨x₁, x₂, x₃, by rwa [heq]⟩
    rw [intervalIntegral.integral_const_mul, h1_integral_e_int_ne_zero a _ hne, mul_zero]
  have hRzero : P.Rcount T = 0 := by
    unfold Q311MaxCore.QuadParams.Rcount
    change (∫ α in a..(1 - 2 * Q311MaxCore.Δ T), P.integrand T α) = 0
    rw [hb]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun x₃ hx₃ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun x₂ hx₂ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · exact Finset.sum_eq_zero fun x₁ hx₁ => hterm_zero x₁ hx₁ x₂ hx₂ x₃ hx₃ p hp
          · intro x₁ _; exact (hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
        · intro x₂ _
          exact (h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
      · intro x₃ _
        exact (h1_cont_sum I _ fun x₂ _ =>
          h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
    · intro p _
      exact (h1_cont_sum I _ fun x₃ _ =>
        h1_cont_sum I _ fun x₂ _ =>
          h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
  rw [hRzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem recover_pair (P : Params) {T : ℕ} {s : ℤ} (hw : P.ww T s ≠ 0) :
    ∃ t ∈ Ts T, ∃ n ∈ P.Ns T, P.freq n t = s ∧ P.mass n t ≠ 0 := by
  by_contra hno
  apply hw
  unfold Params.ww
  have hz : (∑ t ∈ Ts T, ∑ n ∈ P.Ns T, if P.freq n t = s then P.mass n t else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun n hn => ?_
    split
    · next hf =>
        by_contra hm
        exact hno ⟨t,ht,n,hn,hf,hm⟩
    · rfl
  rw [hz, zero_div]

theorem extract (P : Params) {T : ℕ} (h : Ready P T)
    (hpos : 0 < (P.poly.Rcount T).re) : Success P := by
  obtain ⟨x,y,z,hw⟩ := extract_weight P.poly hpos
  obtain ⟨t,ht,n,hn,hf,hm⟩ := recover_pair P (T := T) (s := P.poly.FInt x y z) hw
  have he : P.F x y z t = (n:ℤ) := by
    simp only [Params.freq, Params.poly, Params.plan, Params.g, Q311MaxCore.QuadParams.FInt,
      Q311MaxCore.QuadParams.fInt, Q311MaxCore.QuadParams.c, Q311MaxCore.QuadParams.b₁,
      Q311MaxCore.QuadParams.trip, Q311MaxCore.QuadParams.trip4, Q311MaxCore.QuadParams.A] at hf
    unfold Params.F
    linear_combination -hf
  have hpn : (P.pn n).natAbs.Prime := by
    by_contra hp
    exact hm (by simp [Params.mass, θ, hp])
  have hpt : (P.pt n t).natAbs.Prime := by
    by_contra hp
    exact hm (by simp [Params.mass, θ, hp])
  obtain ⟨hn₁, hn₂⟩ := h.size n hn t ht
  refine ⟨x,y,z,t,?_⟩
  unfold Params.left Params.right
  rw [he]
  exact ⟨hn₁.1, hpn, hn₂.1, hpt⟩

end Q311

end
