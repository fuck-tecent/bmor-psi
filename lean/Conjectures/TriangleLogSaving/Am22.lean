import Mathlib
import Conjectures.TriangleLogSaving.D02dV2
/- The D02a and D02d bounds used here are the verified TriangleLogSaving results.
   For a full-length window we keep the individual dyadic logarithms before summing,
   rather than replacing all of them by log X as in the general short-window bound. -/
open MeasureTheory Finset ZUpper
namespace AMSharp

lemma risk_upper {B : ℝ} (hb : 1 ≤ B) (Y : ℝ) :
    risk Y B ≤ 5*crudeC*Real.log (4*B)^2 := by
  have hc := crudeC_pos
  let R := crudeC*Real.log (4*B)^2
  have hr : 0 ≤ R := by unfold R; positivity
  have hb0 : 0 < B := by linarith
  have h₂ : B ≤ 2*B := by linarith
  have hpt : ∀ t ∈ Set.Icc B (2*B), F Y t ≤ R*t := by
    intro t ht
    have ht1 := hb.trans ht.1
    have htt : 0 < t := by linarith
    have hlog := Real.log_le_log (show 0 < 2*t by positivity)
      (show 2*t ≤ 4*B by linarith [ht.2])
    refine (f_crude Y ht1).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2*t)) hlog 2)
      (show 0 ≤ crudeC*t by positivity)).trans_eq (by unfold R; ring)
  have h1 := hpt B ⟨le_rfl,h₂⟩
  have h2 := hpt (2*B) ⟨h₂,le_rfl⟩
  have h3 : (F Y (2*B)+F Y B)/B ≤ 3*R := (div_le_iff₀ hb0).mpr (by linarith)
  have h4 : (∫ u in B..2*B, (F Y u+F Y B)/u^2) ≤ 2*R := by
    calc
      _ ≤ ∫ _u in B..2*B, (2*R)/B := by
        apply intervalIntegral.integral_mono_on h₂ (f_int Y B hb0 h₂) intervalIntegrable_const
        intro u hu
        have hu0 := hb0.trans_le hu.1
        have h5 := h1.trans (mul_le_mul_of_nonneg_left hu.1 hr)
        calc
          _ ≤ (2*R*u)/u^2 := div_le_div_of_nonneg_right (by linarith [hpt u hu]) (sq_nonneg _)
          _ = (2*R)/u := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb0 hu.1
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring
  exact (add_le_add h3 h4).trans_eq (by unfold R; ring)

lemma flat_budget : ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, ∀ L : ℕ, budget Y 1 L ≤ D := by
  let r := 1/Real.sqrt 2
  have hr : 0 < r := by unfold r; positivity
  have h1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact (div_lt_one (by positivity : (0:ℝ) < Real.sqrt 2)).mpr
      ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  let f := fun j : ℕ => (j:ℝ)^2 * r^j + 4 * r^j
  have hf : Summable f := (summable_pow_mul_geometric_of_norm_lt_one 2 h1).add
    ((summable_geometric_of_norm_lt_one h1).mul_left 4)
  have hp : ∀ j, 0 ≤ f j := by intro j; unfold f; positivity
  have ht : 0 ≤ ∑' j, f j := tsum_nonneg hp
  have hc := crudeC_pos
  refine ⟨crudeC + 10 * crudeC * (∑' j, f j), by positivity, ?_⟩
  intro Y L
  unfold budget
  apply add_le_add
  · have h := f_crude Y (T:=1) le_rfl
    rw [mul_one,mul_one] at h
    rw [div_one]
    exact h.trans (mul_le_of_le_one_right hc.le
      (pow_le_one₀ (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9])))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum (range L) (fun i _ => hp i)) (by positivity : 0 ≤ 10*crudeC))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_one]
    have hu := risk_upper (B:=(2:ℝ)^j) (one_le_pow₀ (by norm_num)) Y
    have hlog : Real.log (4*(2:ℝ)^j)^2 ≤ 2*((j:ℝ)^2+4) := by
      rw [show 4*(2:ℝ)^j = 2^(j+2) by ring, Real.log_pow]
      push_cast
      have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hw := pow_le_pow_left₀ (show 0 ≤ ((j:ℝ)+2)*Real.log 2 by positivity)
        (mul_le_of_le_one_right (by positivity) h2) 2
      linarith only [hw,sq_nonneg ((j:ℝ)-2)]
    exact (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (pow_nonneg hr.le j)).trans_eq
      (by unfold f; ring)

lemma Jsharp (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → Jc X X ≤ C*X^2 := by
  obtain ⟨C,hc,he⟩ := final_est hRH
  obtain ⟨D,hd,hd'⟩ := flat_budget
  refine ⟨C*(2*D+4), by positivity, ?_⟩
  intro X hx
  have hx0 : 0 < X := by linarith
  obtain ⟨L,hL,hL'⟩ := dyadic_ceil hx
  have hmain := (he X X 0 L hx (by linarith) le_rfl
    (by rw [pow_zero, div_lt_iff₀ (by positivity)]; linarith)
    (by rw [pow_zero, div_self hx0.ne']) hL hL').2.2
  rw [pow_zero, Nat.sub_zero] at hmain
  have hsum := add_le_add (hd' X L) (hd' (2*X) L)
  have hlog := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ 2*X by linarith))
    ((Real.log_le_sub_one_of_pos (by positivity : 0 < 2*X)).trans (by linarith : 2*X-1 ≤ 2*X)) 2
  exact hmain.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ X*X)) hlog) hc.le).trans_eq
      (by ring))

lemma sharp (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → edgeE h ≤ C*(h:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := Jsharp hRH
  obtain ⟨A,hA,hA'⟩ : ∃ A : ℝ, 0 ≤ A ∧ edgeE 100 ≤ A :=
    ⟨edgeE 100,Finset.sum_nonneg (fun _ _ => sq_nonneg _),le_rfl⟩
  let D := 1000*C + A
  have hd : 0 < D := by unfold D; positivity
  have hd' : 1000*C ≤ D := le_add_of_nonneg_right hA
  refine ⟨D,hd,?_⟩
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hh
    by_cases hsmall : h ≤ 100
    · have hdA : A ≤ D := le_add_of_nonneg_left (by positivity)
      exact (edgeE_mono hsmall).trans (hA'.trans (hdA.trans
        (le_mul_of_one_le_right hd.le (one_le_pow₀ (by exact_mod_cast hh)))))
    let k := h/3+1
    let n := 2*k-1
    have hk : 2 ≤ k := by unfold k; omega
    have hnh : n < h := by unfold n k;omega
    have hn : 1 ≤ n := by unfold n;omega
    have hstep := edge_step (h:=h) (k:=k) (by omega) (by unfold k;omega)
    have hfactor : (n:ℝ) ≤ 17/25*(h:ℝ) := by
      have : 25*n ≤ 17*h := by unfold n k;omega
      have h' : 25*(n:ℝ) ≤ 17*(h:ℝ) := by exact_mod_cast this
      linarith
    have hmid := (ih n hnh hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hfactor 2) hd.le)
    have hk0 : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hkh : k ≤ h := by unfold k;omega
    have hhJ := (hc k hk0).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hkh) 2) hC.le)
    change edgeE h ≤ 17/8 * edgeE n + 9*Jc k k at hstep
    linarith only [hstep,hmid,hhJ,mul_le_mul_of_nonneg_right hd' (sq_nonneg (h:ℝ)),
      mul_nonneg hC.le (sq_nonneg (h:ℝ))]
end AMSharp


open MeasureTheory Finset
namespace AMSharp
open intervalIntegral

lemma variation_step (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (x s : ℝ) (hs : 0 ≤ s) :
    |w x - w (x+s) - (w (x+s) - w (x+s+s))| ≤
      s * (∫ u in x..(x+s+s), |deriv (deriv w) u|) := by
  have ht : ContDiff ℝ 1 (deriv w) := hw.deriv'
  have h1 := hw.continuous_deriv (by norm_num)
  have h2 := ht.continuous_deriv le_rfl
  let V := ∫ u in x..(x+s+s), |deriv (deriv w) u|
  have he : (∫ u in x..(x+s), deriv w (u+s) - deriv w u) =
      w x - w (x+s) - (w (x+s) - w (x+s+s)) := by
    rw [intervalIntegral.integral_sub
        ((show Continuous (fun u => deriv w (u+s)) from h1.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
        (h1.intervalIntegrable _ _),
      integral_comp_add_right, integral_deriv_eq_sub (fun y _ => hw.differentiable (by norm_num) y)
        (h1.intervalIntegrable _ _),
      integral_deriv_eq_sub (fun y _ => hw.differentiable (by norm_num) y)
        (h1.intervalIntegrable _ _)]
    ring
  rw [← he, ← Real.norm_eq_abs]
  have hub : ∀ y ∈ Set.uIoc x (x+s), ‖deriv w (y+s) - deriv w y‖ ≤ V := by
    rw [Set.uIoc_of_le (by linarith)]
    intro y hy
    rw [Real.norm_eq_abs, ← integral_deriv_eq_sub
      (fun z _ => ht.differentiable (by norm_num) z) (h2.intervalIntegrable y (y+s))]
    exact (abs_integral_le_integral_abs (by linarith : y ≤ y+s)).trans
      (integral_mono_interval hy.1.le (by linarith) (by linarith [hy.2])
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (h2.abs.intervalIntegrable _ _))
  exact (norm_integral_le_of_norm_le_const hub).trans_eq
    (by rw [add_sub_cancel_left, abs_of_nonneg hs, mul_comm])

lemma d_zero {f : ℝ → ℝ} (h : ∀ x, 1 < x → f x = 0) (x : ℝ) (hx : 1 < x) :
    deriv f x = 0 := by
  have he : f =ᶠ[nhds x] fun _ => 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 1,Ioi_mem_nhds hx,fun t ht => h t ht⟩
  rw [he.deriv_eq, deriv_const']

lemma segment (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (hz : ∀ x : ℝ, 1 ≤ x → w x = 0)
    (N M : ℕ) (hN : 2 ≤ N) (hM : N ≤ M) :
    (∑ j ∈ Finset.range M, ∫ u in ((j:ℝ)/N)..(((j+1:ℕ):ℝ)/N), |deriv (deriv w) u|) =
      ∫ u in Set.Icc (0:ℝ) 1, |deriv (deriv w) u| := by
  have ht : ContDiff ℝ 1 (deriv w) := hw.deriv'
  have h2 := (ht.continuous_deriv le_rfl).abs
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : 1 ≤ (M:ℝ)/N := (one_le_div hn).mpr (by exact_mod_cast hM)
  have he : (∫ u in (1:ℝ)..((M:ℝ)/N), |deriv (deriv w) u|) = 0 := by
    rw [integral_of_le hr]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact abs_eq_zero.mpr (d_zero (d_zero (fun y hy => hz y hy.le)) x hx.1)
  rw [sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/N)
      (fun _ _ => h2.intervalIntegrable _ _), Nat.cast_zero, zero_div,
    ← integral_add_adjacent_intervals (h2.intervalIntegrable 0 1)
      (h2.intervalIntegrable 1 ((M:ℝ)/N)), he, add_zero,
    integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma diff_sum (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (hz : ∀ x : ℝ, 1 ≤ x → w x = 0)
    (N : ℕ) (hN : 2 ≤ N) :
    let W := fun j : ℕ => w ((j:ℝ)/N)
    (∑ j ∈ range (2*N+1), |W j - W (j+1) - (W (j+1)-W (j+2))|) ≤
      (2/(N:ℝ)) * ∫ u in Set.Icc (0:ℝ) 1, |deriv (deriv w) u| := by
  intro W
  have ht : ContDiff ℝ 1 (deriv w) := hw.deriv'
  have h2 := (ht.continuous_deriv le_rfl).abs
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let s := 1/(N:ℝ)
  let B := fun j : ℕ => ∫ u in ((j:ℝ)/N)..(((j+1:ℕ):ℝ)/N), |deriv (deriv w) u|
  have hp : 0 ≤ B 0 := by
    apply intervalIntegral.integral_nonneg (by simp)
    exact fun _ _ => abs_nonneg _
  have hstep : ∀ j : ℕ, |W j - W (j+1) - (W (j+1)-W (j+2))| ≤ s*(B j + B (j+1)) := by
    intro j
    unfold B W
    rw [integral_add_adjacent_intervals (h2.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    have h1 : ((j+1:ℕ):ℝ)/N = (j:ℝ)/N+s := by unfold s;push_cast;ring
    have h2' : ((j+2:ℕ):ℝ)/N = (j:ℝ)/N+s+s := by unfold s;push_cast;ring
    rw [h1,h2']
    exact variation_step w hw _ _ (by unfold s;positivity)
  have hid : ∀ M, N ≤ M → (∑ j ∈ range M, B j) =
      ∫ u in Set.Icc (0:ℝ) 1, |deriv (deriv w) u| := fun M h => segment w hw hz N M hN h
  have hsh : (∑ j ∈ range (2*N+1), B (j+1)) ≤
      ∫ u in Set.Icc (0:ℝ) 1, |deriv (deriv w) u| := by
    have hh := hid (2*N+1+1) (by omega)
    rw [sum_range_succ',add_comm] at hh
    exact (le_add_of_nonneg_left hp).trans_eq hh
  refine (sum_le_sum (fun j _ => hstep j)).trans ?_
  rw [← mul_sum, sum_add_distrib, hid _ (by omega)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsh) (by unfold s; positivity : 0 ≤ s)).trans_eq
    (by unfold s; ring)
end AMSharp


open Finset ZUpper
namespace AMSharp
noncomputable def centered (a : ℕ) := ArithmeticFunction.vonMangoldt a - 1
lemma abel (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Icc 1 N, centered i * f i) =
      (∑ i ∈ Icc 1 N, prefixE i * (f i-f (i+1))) + prefixE N*f (N+1) := by
  induction N with
  | zero => simp [prefixE]
  | succ n ih =>
    have hp : prefixE (n+1) = prefixE n + centered (n+1) :=
      sum_Icc_succ_top (by omega : 1 ≤ n+1) _
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_Icc_succ_top (by omega : 1 ≤ n+1)
      (fun i => prefixE i * (f i-f (i+1))), ih,hp]
    ring

lemma twice (N : ℕ) (W : ℕ → ℝ) (hW : ∀ j, N ≤ j → W j = 0) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), centered a * centered b * W (a+b)) =
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, prefixE a * prefixE b *
      (W (a+b)-W (a+b+1)-(W (a+b+1)-W (a+b+2))) := by
  let V := fun j => W j-W (j+1)
  have hv : ∀ j, N ≤ j → V j = 0 := by
    intro j hj
    unfold V
    rw [hW j hj,hW _ (by omega),sub_zero]
  have hs : ∀ a, (∑ b ∈ Icc 1 (N-a), centered a * centered b * W (a+b)) =
      ∑ b ∈ Icc 1 N, prefixE b * (centered a * V (a+b)) := by
    intro a
    have he : (∑ b ∈ Icc 1 (N-a), centered a * centered b * W (a+b)) =
        centered a * ∑ b ∈ Icc 1 N, centered b * W (a+b) := by
      rw [mul_sum]
      simp_rw [← mul_assoc]
      apply sum_subset (by intro x hx; simp only [mem_Icc] at *; omega)
      intro b hb hnb
      rw [hW _ (by simp only [mem_Icc] at hb hnb; omega),mul_zero]
    rw [he, abel (fun b => W (a+b)) N, hW (a+(N+1)) (by omega), mul_zero, add_zero, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← add_assoc]
    unfold V
    ring
  simp_rw [hs]
  rw [sum_comm, sum_comm (s:=Icc 1 N) (t:=Icc 1 N)
    (f:= fun a b => prefixE a * prefixE b *
      (W (a+b)-W (a+b+1)-(W (a+b+1)-W (a+b+2))))]
  apply sum_congr rfl
  intro b _
  rw [← mul_sum, abel (fun a => V (a+b)) N, hv (N+1+b) (by omega),mul_zero,add_zero,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [show a+1+b = a+b+1 by omega]
  unfold V
  ring

lemma pair (N : ℕ) (D : ℕ → ℝ) :
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, prefixE a * prefixE b * D (a+b)| ≤
      edgeE N * (∑ i ∈ range (2*N+1), |D i|) := by
  let T := fun a b => prefixE a ^ 2 * |D (a+b)|
  have hs : (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, T a b) ≤
      edgeE N * (∑ i ∈ range (2*N+1), |D i|) := by
    unfold edgeE
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    unfold T
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show Icc 1 N = Ico 1 (N+1) by ext; simp,
      sum_Ico_add (fun i => |D i|)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro i hi
    simp only [mem_Icc,mem_Ico,mem_range] at ha hi ⊢
    omega
  have ht : (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, T b a) ≤
      edgeE N * (∑ i ∈ range (2*N+1), |D i|) := by rw [sum_comm]; exact hs
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (show ((∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, T a b) +
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, T b a))/2 ≤ _ by linarith only [hs,ht])
  rw [← sum_add_distrib, sum_div]
  apply sum_le_sum
  intro a _
  rw [← sum_add_distrib, sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  unfold T
  rw [add_comm b a, abs_mul]
  have hb : |prefixE a * prefixE b| ≤ (prefixE a ^ 2 + prefixE b ^ 2)/2 := by
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (prefixE a + prefixE b)],
      by nlinarith [sq_nonneg (prefixE a - prefixE b)]⟩
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)
end AMSharp


open AMSharp
theorem Conjectures.TriangleLogSaving.Am22 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
∀ w : ℝ → ℝ, ContDiff ℝ 2 w → (∀ x : ℝ, 1 ≤ x → w x = 0) →
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
|∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
  z a*z b*w (((a+b:ℕ):ℝ)/N)| ≤
C*N*(∫ u in Set.Icc (0:ℝ) 1, |deriv (deriv w) u|)) := by
  intro hRH
  obtain ⟨C,hC,hm⟩ := sharp hRH
  refine ⟨2*C, by positivity, ?_⟩
  intro N hN w hw hz z
  let W := fun j : ℕ => w ((j:ℝ)/N)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hw0 : ∀ j, N ≤ j → W j = 0 :=
    fun j hj => hz _ ((one_le_div hn).mpr (by exact_mod_cast hj))
  let D := fun j => W j - W (j+1) - (W (j+1)-W (j+2))
  have he := twice N W hw0
  change |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a),
    centered a * centered b * W (a+b)| ≤ _
  rw [he]
  exact (pair N D).trans ((mul_le_mul (hm N (by omega)) (diff_sum w hw hz N hN)
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).trans_eq (by field_simp))
