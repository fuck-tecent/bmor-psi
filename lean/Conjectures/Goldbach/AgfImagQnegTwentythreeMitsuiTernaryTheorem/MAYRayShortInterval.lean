import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealShortInterval

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardIdealAnalytic

open NumberField CMGold MaynardHeckeBoundary OAI.LargePrimeGaps Finset Filter
open scoped Classical Topology

variable (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K) → Prop) [DecidablePred P]
    {μ : ℝ} (hμ : 0 ≤ μ) (hu : μ ≤ 1)
    (hw : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ I ∈ (idealBall K ⌊x⌋₊).filter P, vm I) - μ*x| ≤ C*x/(Real.log x)^A)

theorem degree_one_error (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Ideal (𝓞 K) → Prop, ∀ [DecidablePred P],
      |(∑ I ∈ (degreeOneBall K x).filter P, Real.log I.absNorm) -
       (∑ I ∈ (idealBall K ⌊x⌋₊).filter P, vm I)| ≤ C*x/(Real.log x)^A := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d*|D|,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_log_rpow_le_rpow A (by norm_num : (0:ℝ)<1/2)] with x hx hp
  intro P inst
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let T := (idealBall K ⌊x⌋₊).filter P
  let S := T.filter (fun I => ¬ I.absNorm.Prime)
  have hid : (∑ I ∈ (degreeOneBall K x).filter P, Real.log I.absNorm) =
      (∑ I ∈ T, vm I) - ∑ I ∈ S, vm I := by
    rw [← sum_filter_add_sum_filter_not T (fun I => I.absNorm.Prime) vm]
    change _ = _ + ∑ I ∈ S, vm I - ∑ I ∈ S, vm I
    rw [add_sub_cancel_right]
    have he : (degreeOneBall K x).filter P = T.filter (fun I => I.absNorm.Prime) := by
      ext I
      simp only [degreeOneBall,T,mem_filter]
      tauto
    rw [he]
    apply sum_congr rfl
    intro I hI
    have hi : Prime I := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (mem_filter.mp hI).2))
    exact (vm_prime hi).symm
  have hbound : (∑ I ∈ S, vm I) ≤ d * |D| * x/(Real.log x)^A := by
    have hsub : S ⊆ (idealBall K ⌊x⌋₊).filter (fun I => ¬ I.absNorm.Prime) :=
      filter_subset_filter _ (filter_subset P _)
    calc
      _ ≤ d*(Chebyshev.psi x-Chebyshev.theta x) :=
        (sum_le_sum_of_subset_of_nonneg hsub fun I _ _ => vm_nonneg I).trans (nonprime_norm_mass K x)
      _ ≤ d*(D*Real.sqrt x) := mul_le_mul_of_nonneg_left (hD x) hd
      _ ≤ (d*|D|)*Real.sqrt x := by rw [← mul_assoc]; gcongr; exact le_abs_self _
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity),mul_assoc]
        rw [← Real.sqrt_eq_rpow] at hp
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt hx0.le)) (by positivity)
  rw [hid,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (sum_nonneg (s:=S) fun I _ => vm_nonneg I)]
  exact hbound

theorem weighted_window_of_prefix {x t C A : ℝ} (hx1 : 1 < x)
    (ht : 0 ≤ t) (ht' : t ≤ x) (hC : 0 ≤ C) (hA : 0 < A)
    (hX : ∀ y : ℝ, x ≤ y →
      |(∑ I ∈ (degreeOneBall K y).filter P, Real.log I.absNorm) - μ*y| ≤ C*y/(Real.log y)^A) :
    |(∑ I ∈ (degreeOneWindow K x t).filter P, Real.log I.absNorm) - μ*t| ≤
      3*C*x/(Real.log x)^A := by
  have hx0 := zero_lt_one.trans hx1
  have hxt : x ≤ x+t := le_add_of_nonneg_right ht
  have hsub : degreeOneBall K x ⊆ degreeOneBall K (x+t) := by
    intro I hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨hn,hb⟩ := mem_idealBall.mp hi
    exact mem_filter.mpr ⟨mem_idealBall.mpr ⟨hn,hb.trans (Nat.floor_mono hxt)⟩,hp⟩
  have hlog := Real.log_pos hx1
  have hlog' := Real.log_le_log hx0 hxt
  have hl : C*(x+t)/(Real.log (x+t))^A ≤ C*(2*x)/(Real.log x)^A :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hC)
      (by positivity) (Real.rpow_le_rpow hlog.le hlog' hA.le)
  have heq : (degreeOneWindow K x t).filter P =
      (degreeOneBall K (x+t)).filter P \ (degreeOneBall K x).filter P := by
    ext I
    simp only [degreeOneWindow,mem_filter,Finset.mem_sdiff]
    tauto
  rw [heq,sum_sdiff_eq_sub (filter_subset_filter P hsub)]
  have hmain := (hX _ hxt).trans hl
  have hsmall := hX x le_rfl
  rw [show ∀ a b : ℝ, a-b-μ*t = (a-μ*(x+t))-(b-μ*x) by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add hmain hsmall).trans_eq (by ring))

include hw

theorem ray_theta_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ I ∈ (degreeOneBall K x).filter P, Real.log I.absNorm) - μ*x| ≤
        C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := hw A hA
  obtain ⟨D,hD,h'⟩ := degree_one_error K A
  refine ⟨D+C,by positivity,?_⟩
  filter_upwards [h,h'] with x hmain herr
  rw [add_mul,add_div]
  exact (abs_sub_le _ (∑ I ∈ (idealBall K ⌊x⌋₊).filter P, vm I) _).trans
    (add_le_add (herr P) hmain)

theorem ray_window_weighted (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ x →
      |(∑ I ∈ (degreeOneWindow K x t).filter P, Real.log I.absNorm) - μ*t| ≤
        C*x/(Real.log x)^A := by
  obtain ⟨C,hC,h⟩ := ray_theta_log_saving K P hw A hA
  obtain ⟨X,hX⟩ := eventually_atTop.mp h
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop (1:ℝ)] with x hx hx1
  intro t ht ht'
  exact weighted_window_of_prefix K P hx1 ht ht' hC.le hA (fun y hy => hX y (hx.trans hy))

omit hw in
include hμ in
private theorem convert_mass {x t L U N W E : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hr : 0 < L) (hlog : L ≤ U) (hlip : U-L ≤ t/x) (he : 0 ≤ E)
    (hl : N*L ≤ W) (hU : W ≤ N*U) (hw' : |W-μ*t| ≤ E) :
    |N - μ*t/L| ≤ E/L + μ*t^2/(x*L^2) := by
  have hp := hr.trans_le hlog
  have herr := abs_le.mp hw'
  have hg : μ*t*(U-L) ≤ μ*t^2/(x*L)*U := by
    calc
      _ ≤ μ*t*(t/x) := mul_le_mul_of_nonneg_left hlip (mul_nonneg hμ ht)
      _ = μ*t^2/(x*L)*L := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hlower : μ*t-N*L ≤ E + μ*t^2/(x*L) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hg,mul_le_mul_of_nonneg_right hlog he,
      mul_le_mul_of_nonneg_right (by linarith only [herr,hU] : μ*t-E ≤ N*U) hr.le]
  have hupper : N*L-μ*t ≤ E+μ*t^2/(x*L) := by
    linarith only [hl,herr,show 0 ≤ μ*t^2/(x*L) by positivity]
  have hz : E/L + μ*t^2/(x*L^2) = (E+μ*t^2/(x*L))/L := by field_simp
  rw [hz, ← mul_div_cancel_right₀ N hr.ne', ← sub_div,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [abs_le]
  exact ⟨by linarith only [hlower], hupper⟩

omit hw in
include hμ in
theorem window_count_of_weight {x t E : ℝ} (hx : 1 < x) (ht : 0 ≤ t) (he : 0 ≤ E)
    (hmain : |(∑ I ∈ (degreeOneWindow K x t).filter P, Real.log I.absNorm) - μ*t| ≤ E) :
    |(((degreeOneWindow K x t).filter P).card:ℝ) - μ*t/Real.log x| ≤
      E/Real.log x + μ*t^2/(x*(Real.log x)^2) := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hxy := le_add_of_nonneg_right (a:=x) ht
  have hlog := Real.log_le_log hx0 hxy
  have hlip : Real.log (x+t)-Real.log x ≤ t/x := by
    rw [← Real.log_div (hx0.trans_le hxy).ne' hx0.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos (hx0.trans_le hxy) hx0)).trans_eq (by field_simp; ring)
  let S := (degreeOneWindow K x t).filter P
  have hbounds (I) (hI : I ∈ S) : Real.log x ≤ Real.log I.absNorm ∧
      Real.log I.absNorm ≤ Real.log (x+t) := by
    obtain ⟨_,h₁,h₂⟩ := (mem_degreeOneWindow K hx0.le ht I).mp (mem_filter.mp hI).1
    exact ⟨Real.log_le_log hx0 h₁.le,Real.log_le_log (hx0.trans h₁) h₂⟩
  have hlow := sum_le_sum (s:=S) fun I hI => (hbounds I hI).1
  have hupp := sum_le_sum (s:=S) fun I hI => (hbounds I hI).2
  rw [sum_const,nsmul_eq_mul] at hlow hupp
  exact convert_mass hμ hx0 ht hl hlog hlip he hlow hupp hmain

include hμ hu

theorem ray_window_count (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ x →
      |(((degreeOneWindow K x t).filter P).card:ℝ) - μ*t/Real.log x| ≤
        C*x/(Real.log x)^(A+1) + t^2/(x*(Real.log x)^2) := by
  obtain ⟨C,hC,h⟩ := ray_window_weighted K P hw A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hmain hx
  intro t ht ht'
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [Real.rpow_add hl, Real.rpow_one,← div_div]
  apply (window_count_of_weight K P hμ hx ht (by positivity) (hmain t ht ht')).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hu)
    (by positivity))

theorem ray_short_count (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(((degreeOneWindow K x (x/(Real.log x)^B)).filter P).card:ℝ) - μ*x/(Real.log x)^(B+1)| ≤
        C*x/(Real.log x)^(2*B+2) := by
  obtain ⟨C,hC,h⟩ := ray_window_count K P hμ hu hw (2*B+1) (by positivity)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hmain hx hl
  have hx0 := zero_lt_one.trans hx
  have hp := Real.log_pos hx
  have h' := hmain _ (by positivity : 0 ≤ x/(Real.log x)^B)
    (div_le_self hx0.le (Real.one_le_rpow hl hB.le))
  have hrew : μ*x/(Real.log x)^(B+1) = μ*(x/(Real.log x)^B)/Real.log x := by
    rw [Real.rpow_add hp,Real.rpow_one,← div_div,mul_div_assoc]
  rw [hrew]
  refine h'.trans_eq ?_
  have hpow : (Real.log x)^(2*B+2) = ((Real.log x)^B)^2 * (Real.log x)^2 := by
    rw [Real.rpow_add hp, mul_comm (2:ℝ) B, Real.rpow_mul hp.le,Real.rpow_two,Real.rpow_two]
  rw [show 2*B+1+(1:ℝ) = 2*B+2 by ring,hpow]
  field_simp

theorem ray_short_limit (B : ℝ) (hB : 0 < B) :
    Tendsto (fun x : ℝ =>
      (((degreeOneWindow K x (x/(Real.log x)^B)).filter P).card:ℝ) * (Real.log x)^(B+1)/x)
      atTop (𝓝 μ) := by
  obtain ⟨C,_,h⟩ := ray_short_count K P hμ hu hw B hB
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_
    (((tendsto_rpow_atTop (by linarith : 0 < B+1)).comp Real.tendsto_log_atTop).const_div_atTop C)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x he hx
  have hx0 := zero_lt_one.trans hx
  have hp := Real.log_pos hx
  let D := (Real.log x)^(B+1)
  have hd : 0 < D := by unfold D; positivity
  have hr : (Real.log x)^(2*B+2) = D^2 := by
    rw [show 2*B+(2:ℝ) = (B+1)*2 by ring,Real.rpow_mul hp.le,Real.rpow_two]
  rw [hr] at he
  have hn : ∀ N : ℝ, |N*D/x-μ| = |N-μ*x/D| * (D/x) := by
    intro N
    rw [← abs_of_pos (div_pos hd hx0),← abs_mul]
    congr 1
    field_simp
  simp only [Function.comp_apply,Real.norm_eq_abs]
  rw [hn]
  exact (mul_le_mul_of_nonneg_right he (div_pos hd hx0).le).trans_eq (by
    change C*x/D^2*(D/x) = C/D
    field_simp)

end MaynardIdealAnalytic
