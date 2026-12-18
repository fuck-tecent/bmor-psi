import Mathlib

open MeasureTheory Set

private lemma shortMoment (H a b : ℝ) (hh : 0 < H) (hab : a ≤ b) (h : b-a ≤ H)
    (f g : ℝ → ℝ) (hi : IntegrableOn g (Ioc a b))
    (hb : ∀ t : ℝ, |f t| ^ 2 ≤ (2/H)^2 * g t) :
    (∫ t in Ioc a b, f t)^2 ≤ 4 / H * ∫ t in Ioc a b, g t := by
  let M := ‖∫ t in Ioc a b, f t‖
  have hm : 0 ≤ M := norm_nonneg _
  have h0 : M ≤ ∫ t in Ioc a b, ‖f t‖ := norm_integral_le_integral_norm _
  have he : (∫ t in Ioc a b, (2*H*M)*‖f t‖) ≤ ∫ t in Ioc a b, 4*g t + M^2 := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (by positivity) (norm_nonneg _))
      ((hi.const_mul _).add (integrable_const _))
    apply Filter.Eventually.of_forall
    intro t
    change 2*H*M*‖f t‖ ≤ 4*g t + M^2
    have hx := hb t
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hx
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (H*|f t|-M)]
  rw [integral_const_mul, integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul] at he
  rw [← sq_abs, ← Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hh]
  change M^2*H ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2*H*M by positivity),
    mul_le_mul_of_nonneg_right h (sq_nonneg M)]

private lemma combineEnergy (H C : ℝ) (E S : ℝ → ℝ) (hp : 0 < H)
    (hi₀ : IntervalIntegrable (fun t => E t ^ 2) volume 0 (3*H))
    (hit : IntervalIntegrable (fun t => E t ^ 2) volume (-H) (3*H))
    (he : (∫ t in (0:ℝ)..3*H, E t^2) ≤ C*H^2)
    (ht : (∫ t in -H..3*H, E t^2) ≤ C*H^2)
    (hpw : ∀ x ∈ Icc (-H) (2*H), (S x)^2 ≤ 3 * ((E (x+H))^2 + (E x)^2 + 4*C*H)) :
    (∫ x in -H..2*H, (S x)^2) ≤ 42*C*H^2 := by
  have hh2 : -H ≤ 2*H := by linarith
  have hh3 : -H ≤ 3*H := by linarith
  have hi₂ : IntervalIntegrable (fun t => E t^2) volume (-H) (2*H) :=
    hit.mono_set (by rw [uIcc_of_le hh2,uIcc_of_le hh3]; exact Icc_subset_Icc le_rfl (by linarith))
  have hi₃ := hi₀.comp_add_right H
  rw [zero_sub, show 3*H-H = 2*H by ring] at hi₃
  have hg := ((hi₃.add hi₂).add (intervalIntegrable_const (c := 4*C*H))).const_mul 3
  rw [intervalIntegral.integral_of_le hh2]
  apply (integral_mono_of_nonneg (f := fun t => (S t)^2) (μ := volume.restrict (Ioc (-H) (2*H))) (Filter.Eventually.of_forall (fun t => sq_nonneg (S t)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh2).mp hg)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hpw x (Ioc_subset_Icc_self hx))).trans
  rw [← intervalIntegral.integral_of_le hh2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi₃.add hi₂) intervalIntegrable_const,
    intervalIntegral.integral_add hi₃ hi₂, intervalIntegral.integral_comp_add_right (fun t => E t^2) H,
    neg_add_cancel, show 2*H+H = 3*H by ring, intervalIntegral.integral_const, smul_eq_mul]
  have hu := intervalIntegral.integral_mono_interval le_rfl hh2 (by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hit
  linarith

theorem Conjectures.TriangleLogSaving.Z02b : (∀ (H C : ℝ) (z : ℕ → ℝ) (v : ℝ → ℝ),
  1 ≤ H → 0 ≤ C →
  ContDiff ℝ 1 v →
  (∀ x : ℝ, 0 ≤ v x ∧ v x ≤ 1) →
  (∀ x : ℝ, |deriv v x| ≤ 2 / H) →
  let E : ℝ → ℝ := fun t =>
    if t < 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, z n
  let S : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc (if x < 0 then 1 else ⌊x⌋₊ + 1) ⌊x + H⌋₊, z n * v (n : ℝ)
  (∫ t in (0 : ℝ)..(3 * H), (E t) ^ 2) ≤ C * H ^ 2 →
  (∫ x in (-H)..(2 * H), (S x) ^ 2) ≤ 42 * C * H ^ 2) := by
  intro H C z v hh hc hv h0 h1 E S he
  have hp : 0 < H := by linarith
  let c := fun n : ℕ => if n = 0 then (0:ℝ) else z n
  have hE (t : ℝ) : E t = ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i := by
    rw [show Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega, Finset.sum_insert (by simp), show c 0 = 0 by simp [c], zero_add]
    unfold E
    split
    · rename_i ht
      simp [Nat.floor_of_nonpos ht.le]
    · exact Finset.sum_congr rfl (fun i hi => by
        have h := (Finset.mem_Icc.mp hi).1
        simp [c, show i ≠ 0 by omega])
  have hi : IntegrableOn (fun t => E t ^ 2) (Icc 0 (3*H)) := by
    have ha := integrableOn_mul_sum_Icc c (m := 0) (le_refl (0:ℝ))
      (show IntegrableOn (fun _ => (1:ℝ)) (Icc 0 (3*H)) from
        integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have hb := integrableOn_mul_sum_Icc c (m := 0) (le_refl (0:ℝ)) ha
    simp_rw [hE, sq]
    simpa only [one_mul] using hb
  have hi₀ : IntervalIntegrable (fun t => E t ^ 2) volume 0 (3*H) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr hi
  have hneg (t : ℝ) (ht : t ≤ 0) : E t = 0 := by simp [hE, Nat.floor_of_nonpos ht, c]
  have hq : EqOn (fun t => E t^2) (fun _ => 0) (uIcc (-H) 0) := by
    rw [uIcc_of_le (by linarith)]
    exact fun t ht => by simp [hneg t ht.2]
  have hin : IntervalIntegrable (fun t => E t ^ 2) volume (-H) 0 :=
    IntervalIntegrable.congr (hq.symm.mono uIoc_subset_uIcc) intervalIntegrable_const
  have hit := hin.trans hi₀
  have ht : (∫ t in -H..3*H, E t^2) ≤ C*H^2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hin hi₀, intervalIntegral.integral_congr hq]
    simpa using he
  have hpw (x : ℝ) (hx : x ∈ Icc (-H) (2*H)) :
      (S x)^2 ≤ 3 * ((E (x+H))^2 + (E x)^2 + 4*C*H) := by
    let a := max x 0
    let b := x+H
    have ha : 0 ≤ a := le_max_right _ _
    have hab : a ≤ b := max_le (by unfold b; linarith) (by unfold b; linarith [hx.1])
    have ht' : b ≤ 3*H := by unfold b; linarith [hx.2]
    have hf : (if x < 0 then 1 else ⌊x⌋₊+1) = ⌊a⌋₊+1 := by
      by_cases h : x < 0
      · simp [a, h, max_eq_right h.le]
      · simp [a, h, max_eq_left (not_lt.mp h)]
    have hq' : S x = v b * E b - v a * E a - ∫ t in Ioc a b, deriv v t * E t := by
      simp_rw [hE]
      rw [← sum_mul_eq_sub_sub_integral_mul c ha hab
        (fun t _ => hv.differentiable (by simp) t)
        ((hv.continuous_deriv le_rfl).continuousOn.integrableOn_compact isCompact_Icc)]
      unfold S
      rw [hf, show Finset.Icc (⌊a⌋₊+1) ⌊x+H⌋₊ = Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ from
        Finset.Icc_succ_left_eq_Ioc _ _]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have ht := (Finset.mem_Ioc.mp hi).1
      rw [show c i = z i from ite_eq_right (by omega), mul_comm]
    have hh' : (∫ t in Ioc a b, deriv v t * E t)^2 ≤ 4*C*H := by
      have hs : Ioc a b ⊆ Icc 0 (3*H) := fun _ h => ⟨ha.trans h.1.le, h.2.trans ht'⟩
      apply (shortMoment H a b hp hab (by unfold b a; linarith [le_max_left x (0:ℝ)])
        _ _ (hi.mono_set hs) (fun t => by
          rw [abs_mul, mul_pow, sq_abs (E t)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h1 t) 2)
            (sq_nonneg _))).trans
      rw [← intervalIntegral.integral_of_le hab]
      have hu := intervalIntegral.integral_mono_interval ha hab ht'
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hi₀
      apply (mul_le_mul_of_nonneg_left (hu.trans he) (by positivity : 0 ≤ 4 / H)).trans
      exact le_of_eq (by field_simp)
    have hw (y) : (v y * E y)^2 ≤ E y ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h0 y).1 (h0 y).2)
    have he' : E a = E x := by
      rcases le_total x 0 with h|h
      · rw [hneg x h, hneg a (max_le h le_rfl)]
      · rw [show a = x from max_eq_left h]
    rw [hq']
    have hy := hw a
    rw [he'] at hy
    rw [he']
    let U := v b * E b
    let V := v a * E x
    let T := ∫ t in Ioc a b, deriv v t * E t
    change (U-V-T)^2 ≤ 3 * (E b^2 + E x^2 + 4*C*H)
    change V^2 ≤ _ at hy
    change T^2 ≤ _ at hh'
    have hu : U^2 ≤ E b^2 := hw b
    nlinarith [sq_nonneg (U+V), sq_nonneg (U+T), sq_nonneg (V-T)]
  exact combineEnergy H C E S hp hi₀ hit he ht hpw
