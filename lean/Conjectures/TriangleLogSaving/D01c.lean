import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology intervalIntegral

theorem Conjectures.TriangleLogSaving.D01c : (∀ (φ : ℝ → ℝ),
  ContDiff ℝ ⊤ φ →
  (∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (Y t c A : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      2 ≤ Y → 2 ≤ t → t ≤ 16 * Y ^ 4 → 0 < c → 0 ≤ A →
      (∀ D : ℝ, 0 < D →
        (((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => |γ p.1 - γ p.2| ≤ D)).card : ℝ)
          ≤ A * (1 + D * Real.log t)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      let F : ℝ → ℝ := fun u =>
        ∑ j : Fin n, ∑ k : Fin n,
          (w (γ j - γ k) : ℂ).re *
            (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log (c * u) : ℂ))).re
      |∫ u in Y..(Y ^ 2), φ (Real.log u / Real.log Y) * F u / u|
        ≤ C * A * Real.log Y) := by
  intro φ smooth supp ran
  have diff := smooth.differentiable (by simp)
  have c0 := smooth.continuous
  have c1 := smooth.continuous_deriv (by simp)
  have sd : ContDiff ℝ 1 (deriv φ) := (smooth.of_le (show 1+1 ≤ ⊤ by exact le_top)).deriv'
  have diff' := sd.differentiable (by simp)
  have c2 := sd.continuous_deriv (by simp)
  have endpoints (f : ℝ → ℝ) (cf : Continuous f) (hf : ∀ x, x < 1 ∨ 2 < x → f x = 0) :
      f 1 = 0 ∧ f 2 = 0 := by
    have hl : Set.EqOn f (fun _ => 0) (Set.Iio 1) := fun x hx => hf x (.inl hx)
    have hr : Set.EqOn f (fun _ => 0) (Set.Ioi 2) := fun x hx => hf x (.inr hx)
    exact ⟨hl.closure cf continuous_const (by simp), hr.closure cf continuous_const (by simp)⟩
  obtain ⟨e1,e2⟩ := endpoints φ c0 supp
  have dsupp (x : ℝ) (hx : x < 1 ∨ 2 < x) : deriv φ x = 0 := by
    have he : φ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      rcases hx with h|h
      · filter_upwards [gt_mem_nhds h] with u hu
        exact supp u (.inl hu)
      · filter_upwards [lt_mem_nhds h] with u hu
        exact supp u (.inr hu)
    exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he).deriv
  obtain ⟨d1,d2⟩ := endpoints (deriv φ) c1 dsupp
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn c2.continuousOn
  let B := |b|+1
  have b1 : 1 ≤ B := by unfold B; linarith [abs_nonneg b]
  have bp : 0 < B := by linarith
  refine ⟨50*B, by positivity, ?_⟩
  intro Y t c A n γ hy ht hty hc ha count w F
  let L := Real.log Y
  have yp : 0 < Y := by linarith
  have lp : 0 < L := Real.log_pos (by linarith)
  have logt : Real.log t ≤ 8*L := by
    have h := Real.log_le_log (by linarith : 0 < t) hty
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
    unfold L
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hy]
  let P := fun d s : ℝ => d * (Real.log c + L*s)
  let J := fun d : ℝ => ∫ s in (1:ℝ)..2, φ s * Real.cos (P d s)
  have cp (d : ℝ) : Continuous (P d) := by unfold P; fun_prop
  have j0 (d : ℝ) : |J d| ≤ B := by
    have h : ∀ s ∈ Set.uIoc (1:ℝ) 2, ‖φ s * Real.cos (P d s)‖ ≤ 1 := by
      intro s _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ran _).1]
      exact (mul_le_of_le_one_right (ran s).1 (Real.abs_cos_le_one _)).trans (ran s).2
    have hi := norm_integral_le_of_norm_le_const h
    norm_num [Real.norm_eq_abs] at hi
    exact hi.trans b1
  have j2 (d : ℝ) : |J d| * (d*L)^2 ≤ B := by
    let r := d*L
    let S := fun s => Real.sin (P d s)
    let C := fun s => Real.cos (P d s)
    have dp (s : ℝ) : HasDerivAt (P d) r s := by
      simpa [P, r] using (((hasDerivAt_id' s).const_mul L).const_add (Real.log c)).const_mul d
    have cs : Continuous S := Real.continuous_sin.comp (cp d)
    have cc : Continuous C := Real.continuous_cos.comp (cp d)
    have ds (s : ℝ) : HasDerivAt S (C s * r) s := (dp s).sin
    have dc (s : ℝ) : HasDerivAt C (-S s * r) s := (dp s).cos
    have u := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      c0.continuousOn cs.continuousOn (fun x _ => (diff x).hasDerivAt)
      (v' := fun s => C s * r) (fun x _ => ds x)
      (c1.intervalIntegrable 1 2) (cc.mul continuous_const |>.intervalIntegrable _ _)
    have v := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      c1.continuousOn cc.continuousOn (fun x _ => (diff' x).hasDerivAt)
      (v' := fun s => -S s * r) (fun x _ => dc x)
      (c2.intervalIntegrable 1 2) (cs.neg.mul continuous_const |>.intervalIntegrable _ _)
    simp only [e1,e2,d1,d2,zero_mul,sub_zero,zero_sub, ← mul_assoc, integral_mul_const,
      mul_neg,integral_neg] at u v
    let I := ∫ s in (1:ℝ)..2, deriv φ s * S s
    let Q := ∫ s in (1:ℝ)..2, deriv (deriv φ) s * C s
    change J d * r = -I at u
    have eq : J d * r^2 = -Q := by
      rw [sq, ← mul_assoc, u]
      exact v
    have h : ∀ s ∈ Set.uIoc (1:ℝ) 2, ‖deriv (deriv φ) s * C s‖ ≤ B := by
      intro s hs
      rw [Set.uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hs
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖C s‖ ≤ 1 from Real.abs_cos_le_one _)).trans
        ((hb s ⟨hs.1.le,hs.2⟩).trans ((le_abs_self b).trans (by unfold B; linarith)))
    have hq : |Q| ≤ B := by
      have hx := norm_integral_le_of_norm_le_const h
      norm_num [Real.norm_eq_abs] at hx
      exact hx
    change |J d| * r^2 ≤ B
    rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, eq, abs_neg]
    exact hq
  let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  let D := fun p : Fin n × Fin n => γ p.1 - γ p.2
  let V := fun k : ℕ => U.filter (fun p => |D p| ≤ (2:ℝ)^k/L)
  have vc (k : ℕ) : ((V k).card:ℝ) ≤ A*(9*2^k) := by
    refine (count ((2:ℝ)^k/L) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ ha)
    have h := mul_le_mul_of_nonneg_left logt (by positivity : 0 ≤ (2:ℝ)^k/L)
    rw [show (2:ℝ)^k/L*(8*L) = 8*2^k by field_simp] at h
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  have step (k : ℕ) : V k ⊆ V (k+1) := by
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h,h'.trans (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) lp.le)⟩
  let G := fun p => |J (D p)|
  have estimates (k : ℕ) : ∑ p ∈ V k, G p ≤ 45*B*A - 36*B*A/2^k := by
    induction k with
    | zero =>
      have h := Finset.sum_le_card_nsmul (V 0) G B (fun p _ => j0 _)
      rw [nsmul_eq_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (vc 0) bp.le).trans_eq (by ring))
    | succ k ih =>
      let W := V (k+1) \ V k
      have hc : (W.card:ℝ) ≤ A*(9*2^(k+1)) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (vc _)
      have bound (p) (hp : p ∈ W) : G p ≤ B / ((2:ℝ)^k)^2 := by
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
        have gt : (2:ℝ)^k/L < |D p| := lt_of_not_ge fun h =>
          h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1,h⟩)
        have le : (2:ℝ)^k ≤ |D p*L| := by
          rw [abs_mul,abs_of_pos lp]
          exact ((div_lt_iff₀ lp).mp gt).le
        apply (le_div_iff₀ (by positivity : 0 < ((2:ℝ)^k)^2)).mpr
        have h := pow_le_pow_left₀ (by positivity) le 2
        rw [sq_abs] at h
        exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (j2 _)
      have hw := Finset.sum_le_card_nsmul W G _ bound
      rw [nsmul_eq_mul] at hw
      rw [← Finset.sum_sdiff (step k)]
      refine (add_le_add (hw.trans (mul_le_mul_of_nonneg_right hc (by positivity))) ih).trans_eq ?_
      rw [pow_succ]
      field_simp
      <;> ring
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (∑ p ∈ U, |D p| * L) (by norm_num : (1:ℝ)<2)
  have vm : V m = U := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [le_div_iff₀ lp]
    exact (Finset.single_le_sum (f := fun p => |D p| * L) (fun _ _ => by positivity) hp).trans hm.le
  have full : ∑ p ∈ U, G p ≤ 50*B*A := by
    have h := estimates m
    rw [vm] at h
    exact h.trans ((sub_le_self _ (by positivity)).trans (by nlinarith [mul_nonneg bp.le ha]))
  let T := fun (p : Fin n × Fin n) (s : ℝ) => w (D p) * (φ s * Real.cos (P (D p) s))
  let H := fun s : ℝ => ∑ p ∈ U, T p s
  have ct (p) : Continuous (T p) :=
    continuous_const.mul (c0.mul (Real.continuous_cos.comp (cp _)))
  have ch : Continuous H := continuous_finsetSum _ (fun p _ => ct p)
  have jint : |∫ s in (1:ℝ)..2, H s| ≤ 50*B*A := by
    unfold H
    rw [integral_finsetSum (fun p _ => (ct p).intervalIntegrable _ _)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans full)
    intro p _
    unfold T G J
    rw [integral_const_mul, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    unfold w
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (D p)])
  let Z := fun u : ℝ => Real.log u/L
  let Z' := fun u : ℝ => u⁻¹/L
  have hy2 : Y ≤ Y^2 := by nlinarith
  have pu (u) (hu : u ∈ Set.uIcc Y (Y^2)) : 0 < u := by
    rw [Set.uIcc_of_le hy2] at hu
    exact yp.trans_le hu.1
  have sub := integral_comp_mul_deriv (f := Z) (f' := Z') (a := Y) (b := Y^2)
    (fun u hu => (Real.hasDerivAt_log (pu u hu).ne').div_const _)
    ((continuousOn_id.inv₀ (fun u hu => (pu u hu).ne')).div_const _) ch
  have z1 : Z Y = 1 := div_self lp.ne'
  have z2 : Z (Y^2) = 2 := by unfold Z; rw [Real.log_pow, Nat.cast_ofNat]; change 2*L/L = 2; field_simp
  rw [z1,z2] at sub
  have rep : (∫ u in Y..Y^2, φ (Z u) * F u / u) = (∫ s in (1:ℝ)..2, H s) * L := by
    rw [← sub, ← integral_mul_const]
    apply integral_congr
    intro u hu
    have up := pu u hu
    have h : H (Z u) = φ (Z u) * F u := by
      unfold H U F
      rw [Finset.sum_product,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hz : L*Z u = Real.log u := by unfold Z; field_simp
      simp only [T, D, P, hz, Complex.ofReal_re, Complex.exp_re,
        Real.log_mul hc.ne' up.ne']
      simp
      <;> ring
    simp only [Function.comp_apply,h,Z']
    field_simp
    <;> ring
  rw [rep, abs_mul, abs_of_pos lp]
  exact mul_le_mul_of_nonneg_right jint lp.le
