import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Set intervalIntegral

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.D066 : (∀ (C1 C2 C3 η1 η2 : ℝ),
  0 < C1 → 0 < C2 → 0 < C3 → 0 < η1 → η1 < 1 → 0 < η2 → η2 < 1 →
  ∃ C : ℝ, 0 < C ∧
    let η : ℝ := min η1 η2
    ∀ (X : ℕ) (S : ℕ → ℝ) (SU : ℝ → ℝ) (P : ℝ → ℂ),
      3 ≤ X →
      ContinuousOn SU (Set.Icc (X : ℝ) (2 * (X : ℝ))) →
      ContinuousOn P (Set.Icc (X : ℝ) (2 * (X : ℝ))) →
      (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), (S ⌊u⌋₊ - SU u) ^ 2 / (u ^ 3)) ≤ C1 →
      (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), (SU u / u - 2 * (P u).re) ^ 2 / u)
        ≤ C2 * Real.rpow (Real.log (X : ℝ)) (4 - η1) →
      (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), ‖P u‖ ^ 2 / u)
        ≤ C3 * Real.rpow (Real.log (X : ℝ)) (4 - η2) →
      ((1 / (X : ℝ)) * ∑ n ∈ Finset.Ico X (2 * X), (S n / (n : ℝ)) ^ 2)
        ≤ C * Real.rpow (Real.log (X : ℝ)) (4 - η) ∧
      (∀ c : ℝ, 0 < c →
        (((Finset.Ico X (2 * X)).filter (fun n : ℕ =>
            c * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 < |S n|)).card : ℝ)
          ≤ C * (c ^ (-2 : ℤ)) * (X : ℝ) * Real.rpow (Real.log (X : ℝ)) (-η))) := by
  intro A B C d e a b c hd hd' he he'
  let D := 96*(A+B+C)
  have dp : 0 < D := by unfold D;positivity
  refine ⟨D,dp,?_⟩
  intro η X S U P hx cu cp ha hb hc
  let x := (X:ℝ)
  have x3 : 3 ≤ x := by unfold x;exact_mod_cast hx
  have xp : 0 < x := by linarith
  let l := Real.log x
  have l1 : 1 ≤ l := (Real.le_log_iff_exp_le xp).mpr (by linarith [Real.exp_one_lt_d9])
  have lp : 0 < l := by linarith
  let y := l^(4-η)
  have yp : 1 ≤ y := Real.one_le_rpow l1 (by linarith [show η ≤ d from min_le_left _ _])
  let I := Icc x (2*x)
  let T := Finset.Ico X (2*X)
  let F (t : ℝ) := (S ⌊t⌋₊ - U t)^2/t^3
  let G (t : ℝ) := (U t/t - 2*(P t).re)^2/t
  let H (t : ℝ) := ‖P t‖^2/t
  let W (t : ℝ) := F t + G t + H t
  have nz (t) (ht : t ∈ I) : t ≠ 0 := (xp.trans_le ht.1).ne'
  have ig : IntegrableOn G I volume := by
    apply ContinuousOn.integrableOn_Icc
    unfold G
    exact (((cu.div continuousOn_id nz).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cp))).pow 2).div continuousOn_id nz
  have ih : IntegrableOn H I volume :=
    ((cp.norm.pow 2).div continuousOn_id nz).integrableOn_Icc
  let J := fun n : ℕ => Ico (n:ℝ) ((n+1:ℕ):ℝ)
  have sub (n) (hn : n ∈ T) : Icc (n:ℝ) ((n+1:ℕ):ℝ) ⊆ I := by
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp hn
    apply Icc_subset_Icc (by unfold x;exact_mod_cast u)
    unfold x
    exact_mod_cast (show n+1 ≤ 2*X by omega)
  have fl (n) (t) (ht : t ∈ J n) : ⌊t⌋₊ = n :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht.1)).mpr ⟨ht.1,by simpa using ht.2⟩
  have le (n : ℕ) : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by simp
  have fi (n : ℕ) (hn : n ∈ T) : IntervalIntegrable F volume (n:ℝ) ((n+1:ℕ):ℝ) := by
    apply (intervalIntegrable_iff_integrableOn_Ico_of_le (le n)).mpr
    have co : ContinuousOn (fun t => (S n-U t)^2/t^3) I :=
      ((continuousOn_const.sub cu).pow 2).div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ (nz t ht))
    exact ((co.mono (sub n hn)).integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun t ht => by unfold F;rw [fl n t ht]) measurableSet_Ico
  have side : X ≤ 2*X := by omega
  have intf : IntegrableOn F I volume := by
    have z := IntervalIntegrable.trans_iterate_Ico (a:=fun i : ℕ => (i:ℝ)) side
      (fun i hi => fi i (Finset.mem_Ico.mpr hi))
    push_cast at z
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : x ≤ 2*x)).mp z
  have iw : IntegrableOn W I volume := (intf.add ig).add ih
  have pieces (n) (hn : n ∈ T) : IntervalIntegrable W volume (n:ℝ) ((n+1:ℕ):ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le n)).mpr (iw.mono_set (sub n hn))
  have all : (∫ t in I, W t) ≤ (A+B+C)*y := by
    unfold W
    have fg : IntegrableOn (fun t => F t + G t) I volume := intf.add ig
    rw [MeasureTheory.integral_add fg ih,MeasureTheory.integral_add intf ig]
    have eq1 : (∫ t in I, F t) ≤ A*y := ha.trans (le_mul_of_one_le_right a.le yp)
    have eq2 : (∫ t in I, G t) ≤ B*y := hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le l1 (sub_le_sub_left (min_le_left _ _) _)) b.le)
    have eq3 : (∫ t in I, H t) ≤ C*y := hc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le l1 (sub_le_sub_left (min_le_right _ _) _)) c.le)
    linarith only [eq1,eq2,eq3]
  let V (n : ℕ) := (S n / (n:ℝ))^2
  have point (n) (hn : n ∈ T) (t) (ht : t ∈ J n) : 1/x * V n ≤ 96*W t := by
    have xt := sub n hn (Ico_subset_Icc_self ht)
    have tp := xp.trans_le xt.1
    have xn : x ≤ (n:ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
    have np := xp.trans_le xn
    have aux (a b z p : ℝ) (h : |z| ≤ p) :
        a^2 ≤ 12*((a-b)^2 + (b-2*z)^2 + p^2) := by
      have hz := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hz
      nlinarith only [hz,sq_nonneg ((a-b)-(b-2*z)),sq_nonneg ((a-b)-2*z),
        sq_nonneg ((b-2*z)-2*z),sq_nonneg (a-b),sq_nonneg (b-2*z)]
    have q : (S n)^2 / t^3 ≤ 12 * W t := by
      have m := aux (S n/t) (U t/t) (P t).re ‖P t‖ (Complex.abs_re_le_norm _)
      unfold W F G H
      rw [fl n t ht]
      field_simp at m ⊢
      linarith only [m]
    have p : t^3 ≤ 8*(x*(n:ℝ)^2) := by
      apply (pow_le_pow_left₀ tp.le xt.2 3).trans
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xn 2) xp.le]
    calc
      _ = (S n)^2 / (x*(n:ℝ)^2) := by unfold V;field_simp
      _ ≤ 8*((S n)^2 / t^3) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (S n))]
      _ ≤ _ := by linarith only [q]
  have bound (n) (hn : n ∈ T) :
      1/x*V n ≤ 96*(∫ t in (n:ℝ)..((n+1:ℕ):ℝ), W t) := by
    rw [intervalIntegral.integral_of_le (le n),setIntegral_congr_set
      (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm),← MeasureTheory.integral_const_mul]
    have z := setIntegral_mono_on
      (show IntegrableOn (fun _ => 1/x*V n) (J n) volume from integrableOn_const (by simp [J]))
      ((iw.mono_set (Ico_subset_Icc_self.trans (sub n hn))).const_mul 96) measurableSet_Ico (point n hn)
    rw [setIntegral_const,smul_eq_mul,show volume.real (J n) = 1 by
      unfold J;rw [Real.volume_real_Ico];push_cast;simp,one_mul] at z
    exact z
  have mean : 1/x * ∑ n ∈ T, V n ≤ D*y := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum bound).trans
    rw [← Finset.mul_sum]
    have sum := sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n:ℝ)) side
      (fun n hn => pieces n (Finset.mem_Ico.mpr hn))
    change 96 * (∑ n ∈ Finset.Ico X (2*X), ∫ t in (n:ℝ)..((n+1:ℕ):ℝ), W t) ≤ _
    rw [sum]
    push_cast
    rw [intervalIntegral.integral_of_le (by change x ≤ 2*x;linarith),setIntegral_congr_set Ioc_ae_eq_Icc]
    exact (mul_le_mul_of_nonneg_left all (by norm_num : (0:ℝ) ≤ 96)).trans_eq (by unfold D;ring)
  refine ⟨mean,?_⟩
  intro r rp
  let bad := T.filter (fun n : ℕ => r*(n:ℝ)*(Real.log n)^2 < |S n|)
  have lb : (bad.card:ℝ) * (r^2*l^4) ≤ ∑ n ∈ T, V n := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (show bad ⊆ T from Finset.filter_subset _ _) (f:=V) (fun _ _ _ => sq_nonneg _))
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hn
    have xn : x ≤ (n:ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp h1).1
    have np := xp.trans_le xn
    have ll : l ≤ Real.log n := Real.log_le_log xp xn
    have r1 : r*l^2 ≤ |S n|/n := by
      apply (le_div_iff₀ np).mpr
      linarith only [h2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le ll 2)
        (by positivity : 0 ≤ r*n)]
    have z := pow_le_pow_left₀ (by positivity) r1 2
    rw [div_pow,sq_abs] at z
    unfold V
    rw [div_pow]
    linarith only [z]
  have u := lb.trans (show (∑ n ∈ T, V n) ≤ D*y*x from by
    rw [one_div,inv_mul_eq_div] at mean
    exact (div_le_iff₀ xp).mp mean)
  change (bad.card:ℝ) ≤ D * r ^ (-2:ℤ) * x * l ^ (-η)
  have yh : y = l^4 * l^(-η) := by
    unfold y
    rw [sub_eq_add_neg,Real.rpow_add lp]
    norm_num
  rw [yh] at u
  rw [zpow_neg,zpow_ofNat]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^2*l^4)
  exact u.trans_eq (by field_simp <;> ring)
