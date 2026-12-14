import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part002
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part027
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part030
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part034

/- Dec12ResidueMass.  -/
section
open Finset HalfGapEuler
open scoped Classical
namespace PrimeHalfGap

noncomputable def goodRows (w a : ℕ) : Finset ℕ :=
  (range (Wheel.wheelModulus w)).filter (Wheel.wheelPass (Wheel.primes w) a)

theorem goodRows_dvd_six {w a b : ℕ} (hw : 5 ≤ w) (h : b ∈ goodRows w a) : 6 ∣ a := by
  have hpass := (mem_filter.mp h).2
  have h₂ := hpass 2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩, Nat.prime_two⟩)
  have h₃ := hpass 3 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, Nat.prime_three⟩)
  have two : ∀ x y : ZMod 2, y ≠ 0 ∧ x-y ≠ 0 ∧ x+y ≠ 0 → x = 0 := by decide
  have three : ∀ x y : ZMod 3, y ≠ 0 ∧ x-y ≠ 0 ∧ x+y ≠ 0 → x = 0 := by decide
  have hd₂ := (ZMod.natCast_eq_zero_iff a 2).mp (two a b h₂)
  have hd₃ := (ZMod.natCast_eq_zero_iff a 3).mp (three a b h₃)
  omega

private theorem full_period_count {W d : ℕ} (hd : d ∣ W) :
    ((range W).filter (d ∣ ·)).card = W / d := by
  have hp : Function.Periodic (fun n : ℕ => d ∣ n) W := fun n => propext (Nat.dvd_add_left hd)
  have h := Nat.filter_Ico_card_eq_of_periodic 1 W (d ∣ ·) hp
  rw [Nat.count_eq_card_filter_range, show Ico 1 (1+W) = Ioc 0 W by
    ext n; simp only [mem_Ico, mem_Ioc]; omega, Nat.Ioc_filter_dvd_card_eq_div] at h
  exact h.symm

theorem Z_period_moments (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, ∑ a ∈ range (Wheel.wheelModulus w), Z w a ^ k ≤
      C * (Wheel.wheelModulus w:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := momentWeight_rankin k
  refine ⟨C,hC,?_⟩
  intro w
  let W := Wheel.wheelModulus w
  let A := (primeSupport w 0).powerset
  let D (T : Finset ℕ) := ∏ p ∈ T, p
  let F (T : Finset ℕ) := ∏ p ∈ T, momentWeight k p
  have hterm (T : Finset ℕ) (hT : T ∈ A) :
      (∑ a ∈ range W, if D T ∣ a then F T else 0) ≤ F T / (D T:ℝ)^(1/4:ℝ) * W := by
    have hs : T ⊆ Wheel.primes w := by
      intro p hp
      obtain ⟨hl,hu,hp',_⟩ := mem_primeSupport.mp (mem_powerset.mp hT hp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hp'⟩
    have hdiv : D T ∣ W := prod_dvd_prod_of_subset T (Wheel.primes w) id hs
    have hd : 0 < D T := prod_pos fun _ hp => (mem_filter.mp (hs hp)).2.pos
    have hf : 0 ≤ F T := prod_nonneg fun _ hp =>
      (momentWeight_bounds (mem_primeSupport.mp (mem_powerset.mp hT hp)).1 k).1
    have h₁ : (1:ℝ) ≤ D T := by exact_mod_cast hd
    have h₂ : (D T:ℝ)^(1/4:ℝ) ≤ D T := Real.rpow_le_self_of_one_le h₁ (by norm_num)
    rw [← sum_filter, sum_const, nsmul_eq_mul, full_period_count hdiv,
      Nat.cast_div hdiv (by positivity : (D T:ℝ) ≠ 0)]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by positivity) h₂) hf).trans_eq (by ring)
  calc
    _ = ∑ a ∈ range W, ∑ T ∈ A, if D T ∣ a then F T else 0 :=
      sum_congr rfl (fun a _ => Z_pow_divisor_sum w k a)
    _ ≤ ∑ T ∈ A, F T / (D T:ℝ)^(1/4:ℝ) * W := by rw [sum_comm]; exact sum_le_sum hterm
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hbound w) (by positivity)

theorem goodRows_mass_eq {w a : ℕ} (hw : 5 ≤ w) (ha : 6 ∣ a) :
    ((goodRows w a).card:ℝ) * (Wheel.normalizer w)^3 =
      localModel w a * (Wheel.wheelModulus w:ℝ) := by
  have hW : 0 < Wheel.wheelModulus w := prod_pos (fun _ hp => (mem_filter.mp hp).2.pos)
  have h := Wheel.weighted_period_density hw ha
  rw [Nat.count_eq_card_filter_range, div_eq_iff (by positivity : (Wheel.wheelModulus w:ℝ) ≠ 0)] at h
  rw [mul_comm]
  exact h

theorem residue_mass : ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, 5 ≤ w →
    (∑ a ∈ range (Wheel.wheelModulus w), ((goodRows w a).card:ℝ)) *
      (Wheel.normalizer w)^3 ≤ C*(Wheel.wheelModulus w:ℝ)^2 := by
  obtain ⟨C,hC,hb⟩ := Z_period_moments 1
  refine ⟨9*C,by positivity,?_⟩
  intro w hw
  let W := Wheel.wheelModulus w
  have hrow (a : ℕ) : ((goodRows w a).card:ℝ) * (Wheel.normalizer w)^3 ≤
      9 * Z w a ^ 1 * W := by
    have hz : 0 ≤ Z w a := zero_le_one.trans (one_le_Z w a)
    by_cases ha : 6 ∣ a
    · rw [goodRows_mass_eq hw ha, pow_one, localModel_eq_Z]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) (B_bounds w).2) hz) (by positivity)
    · have hem : goodRows w a = ∅ := eq_empty_iff_forall_notMem.mpr
        fun b hh => ha (goodRows_dvd_six hw hh)
      rw [hem,card_empty,Nat.cast_zero,zero_mul]
      positivity
  rw [sum_mul]
  apply (sum_le_sum (s:=range W) (fun a _ => hrow a)).trans
  rw [← sum_mul, ← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb w) (by norm_num : (0:ℝ) ≤ 9))
    (Nat.cast_nonneg W)).trans_eq (by unfold W; ring)

end PrimeHalfGap
end

/- Dec12GapSplit.  -/
section
open Finset Filter
open scoped Topology
namespace PrimeHalfGap

noncomputable def gapBlock (w H : ℕ) (B : Finset ℕ) (a b : ℕ) : ℝ :=
  let W := Wheel.wheelModulus w
  let h := H/W
  ∑ m ∈ B.filter (fun m => m % W=a), ∑ t ∈ Ioc h (2*h), gapTerm w m (W*t+b)

private def aligned (H W : ℕ) := Ico ((H/W+1)*W) ((2*(H/W)+1)*W)

private theorem mem_aligned {H W d : ℕ} (hw : 0 < W) :
    d ∈ aligned H W ↔ d/W ∈ Ioc (H/W) (2*(H/W)) := by
  rw [aligned,mem_Ico,mem_Ioc, ← Nat.le_div_iff_mul_le hw, ← Nat.div_lt_iff_lt_mul hw]
  omega

private theorem sum_aligned (H W : ℕ) (hW : 0 < W) (f : ℕ → ℝ) :
    (∑ d ∈ aligned H W, f d) =
      ∑ b ∈ range W, ∑ t ∈ Ioc (H/W) (2*(H/W)), f (W*t+b) := by
  rw [← sum_product']
  apply sum_nbij' (fun d => (d % W,d/W)) (fun p => W*p.2+p.1)
  · exact fun d hd => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt d hW), (mem_aligned hW).mp hd⟩
  · intro p hp
    have hb := mem_range.mp (mem_product.mp hp).1
    rw [mem_aligned hW, add_comm, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hb, zero_add]
    exact (mem_product.mp hp).2
  · intro d _
    rw [add_comm,Nat.mod_add_div]
  · intro p hp
    have hb := mem_range.mp (mem_product.mp hp).1
    rw [add_comm (W*p.2), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hb, zero_add]
  · intro d _
    rw [add_comm,Nat.mod_add_div]

private theorem sum_aligned_blocks (w H : ℕ) (B : Finset ℕ) :
    let W := Wheel.wheelModulus w
    (∑ m ∈ B, ∑ d ∈ aligned H W, gapTerm w m d) =
      ∑ a ∈ range W, ∑ b ∈ range W, gapBlock w H B a b := by
  intro W
  have hW : 0 < W := prod_pos (fun _ hp => (mem_filter.mp hp).2.pos)
  rw [← sum_fiberwise_of_maps_to (g:= fun m : ℕ => m % W) (t:=range W)
    (fun m _ => mem_range.mpr (Nat.mod_lt m hW))]
  apply sum_congr rfl
  intro a _
  simp_rw [sum_aligned H W hW]
  rw [sum_comm]
  rfl

private theorem aligned_estimate (H W : ℕ) (hW : 0 < W) (f : ℕ → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ d ≤ 2*H+W, |f d| ≤ L) :
    (∑ d ∈ Ioc H (2*H), f d) ≤ (∑ d ∈ aligned H W, f d) + 3*W*L := by
  let S := Ioc H (2*H)
  let T := aligned H W
  have hl := Nat.div_mul_le_self H W
  have hu := Nat.mod_add_div H W
  rw [mul_comm W] at hu
  have hr := Nat.mod_lt H hW
  have ht (d : ℕ) : d ∈ T ↔ H/W*W+W ≤ d ∧ d < 2*(H/W*W)+W := by
    simp only [T,aligned,mem_Ico,add_mul,one_mul,mul_assoc]
  have hst : S \ T ⊆ Ioc H (H+W) ∪ Ioc (2*H-W) (2*H) := by
    intro d hd
    simp only [Finset.mem_sdiff,S,mem_Ioc,ht] at hd
    simp only [mem_union,mem_Ioc]
    omega
  have hts : T \ S ⊆ Ioc (2*H) (2*H+W) := by
    intro d hd
    simp only [Finset.mem_sdiff,S,mem_Ioc,ht] at hd
    rw [mem_Ioc]
    omega
  have hs : ((S \ T).card:ℝ) ≤ 2*W := by
    exact_mod_cast (card_le_card hst).trans ((card_union_le ..).trans (by
      simp only [Nat.card_Ioc]; omega))
  have ht' : ((T \ S).card:ℝ) ≤ W := by
    exact_mod_cast (card_le_card hts).trans (by simp)
  have bd (U : Finset ℕ) (hu : ∀ d ∈ U, d ≤ 2*H+W) : |∑ d ∈ U, f d| ≤ U.card*L := by
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun d hd => hf d (hu d hd)).trans_eq
      (by rw [sum_const, nsmul_eq_mul]))
  have h₁ := (bd (S \ T) (fun d hd => (mem_Ioc.mp (Finset.mem_sdiff.mp hd).1).2.trans
    (Nat.le_add_right _ _))).trans (mul_le_mul_of_nonneg_right hs hL)
  have h₂ := (bd (T \ S) (fun d hd => (mem_Ioc.mp (hts hd)).2)).trans
    (mul_le_mul_of_nonneg_right ht' hL)
  change (∑ d ∈ S, f d) ≤ (∑ d ∈ T, f d) + _
  rw [add_comm (∑ d ∈ T, f d), ← sub_le_iff_le_add, ← sum_sdiff_sub_sum_sdiff]
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
private theorem boundary_log3_le_width (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X:ℝ))^3 ≤ η*(width X:ℝ) := by
  have b := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ) < 11/20)).bound
    (show 0 < η/2 by positivity)
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/20)).eventually_ge_atTop 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually b,tendsto_natCast_atTop_atTop.eventually t] with X hx hlarge
  change 2 ≤ (X : ℝ)^(11/20 : ℝ) at hlarge
  change ‖(Real.log X)^(3 : ℝ)‖ ≤ η/2 * ‖(X : ℝ)^(11/20 : ℝ)‖ at hx
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  have hp : (X:ℝ)^(11/20:ℝ) ≤ 2*(width X:ℝ) := by
    have := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ)); unfold width; linarith
  linarith [mul_le_mul_of_nonneg_left hp hη.le]

theorem gap_boundary (w : ℕ) (hw : 5 ≤ w) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let H := width X; let W := Wheel.wheelModulus w
    ∀ M, X ≤ M → M ≤ 2*X → ∀ B : Finset ℕ, B ⊆ centers M H →
      (∑ m ∈ B, ∑ d ∈ Ioc H (2*H), gapTerm w m d) ≤
        (∑ a ∈ range W, ∑ b ∈ range W, gapBlock w H B a b) + ε*(H:ℝ)^2 := by
  have hW : 0 < Wheel.wheelModulus w := prod_pos (fun _ hp => (mem_filter.mp hp).2.pos)
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [boundary_log3_le_width (ε/(36*Wheel.wheelModulus w)) (by positivity),
    hl.eventually_ge_atTop (w:ℝ), eventually_ge_atTop (16:ℕ), eventually_ge_atTop (Wheel.wheelModulus w)]
    with X hx hwX hX hwheel
  intro H W M _ hhi B hB
  have hhc : 2*H ≤ X := Wheel.twice_width_le hX
  have hw' : W ≤ X := hwheel
  have hwp : (0:ℝ) < W := by exact_mod_cast hW
  let L := Real.log (X:ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg X
  have hn : |Wheel.normalizer w| ≤ L := by
    obtain ⟨hn₀,hn₁⟩ := Wheel.normalizer_bounds (by omega : 1 ≤ w)
    exact (abs_of_nonneg hn₀).le.trans (hn₁.trans hwX)
  have hcard : (B.card:ℝ) ≤ H := by
    exact_mod_cast (card_le_card hB).trans ((card_filter_le ..).trans (by simp))
  have hrow (m : ℕ) (hm : m ∈ B) :
      (∑ d ∈ Ioc H (2*H), gapTerm w m d) ≤
        (∑ d ∈ aligned H W, gapTerm w m d) + 3*W*(12*L^3) := by
    apply aligned_estimate H W hW _ (by positivity)
    intro d hd
    have hm' := (mem_Ioc.mp (mem_filter.mp (hB hm)).1).2
    have hθ (n : ℕ) (h : n ≤ 5*X) : |weight n| ≤ 2*L := by
      obtain ⟨hl,hu⟩ := weight_bounds (by omega : 5 ≤ X) h
      exact (abs_of_nonneg hl).le.trans hu
    rw [gapTerm,abs_mul,abs_mul]
    have hleft : |weight d - Wheel.weight w d| ≤ 3*L := by
      apply (abs_sub ..).trans
      exact (add_le_add (hθ d (by omega)) ((Wheel.abs_weight_le w d).trans hn)).trans_eq (by ring)
    exact (mul_le_mul (mul_le_mul hleft (hθ (m-d) (by omega)) (abs_nonneg _) (by positivity))
      (hθ (m+d) (by omega)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  apply (sum_le_sum hrow).trans
  rw [sum_add_distrib,sum_aligned_blocks, sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ (H:ℝ)*(3*W*(12*L^3)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (H:ℝ)*(3*W*(12*(ε/(36*W)*H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity)) (by positivity)
    _ = ε*(H:ℝ)^2 := by field_simp; ring

end PrimeHalfGap
end

/- Dec12GapGeometry.  -/
section
open Finset Filter GreenTao
namespace PrimeHalfGap

private theorem ten_width_le : ∀ᶠ X : ℕ in atTop, 10 * width X ≤ X := by
  have hpow : Tendsto (fun X : ℕ => (X : ℝ)^(9/20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop 10, eventually_ge_atTop (1 : ℕ)] with X h4 hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf : (width X : ℝ) ≤ (X : ℝ)^(11/20 : ℝ) := Nat.floor_le (by positivity)
  have bound : 10 * (width X : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^(9/20 : ℝ) * (X : ℝ)^(11/20 : ℝ) :=
      mul_le_mul h4 hf (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = X := by rw [← Real.rpow_add hx, show (9/20 + 11/20 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast bound

private theorem scale_dominates (W : ℕ) :
    ∀ᶠ X : ℕ in atTop, W^2*(5*X) ≤ (width X)^2 := by
  have hpow : Tendsto (fun X : ℕ => (X:ℝ)^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (20*(W:ℝ)^2),eventually_ge_atTop (1:ℕ),
    Wheel.width_tendsto_atTop.eventually_ge_atTop 1] with X hk hx hw
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hw' : (1:ℝ) ≤ width X := by exact_mod_cast hw
  have hf : (X:ℝ)^(11/20:ℝ) ≤ 2*(width X:ℝ) := by
    have h : (X:ℝ)^(11/20:ℝ) < (width X:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h : 20*(W:ℝ)^2*X ≤ (2*(width X:ℝ))^2 := calc
    _ ≤ (X:ℝ)^(1/10:ℝ)*X := mul_le_mul_of_nonneg_right hk hp.le
    _ = ((X:ℝ)^(11/20:ℝ))^2 := by
      rw [sq,←Real.rpow_add hp,show (11/20:ℝ)+11/20 = 1/10+1 by norm_num,
        Real.rpow_add hp,Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hf _
  exact_mod_cast (show (W:ℝ)^2*(5*X) ≤ (width X:ℝ)^2 by linarith only [h])

theorem gap_geometry (W : ℕ) (hw : 0 < W) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, let H := width X; let h := H/W
      10*H ≤ X ∧ 20 ≤ h ∧ K ≤ h ∧
      ∃ N : ℕ, N.Prime ∧ 10*h < N ∧ N ≤ 20*h ∧ 5*X ≤ N^2 ∧ gtR 4 N < h := by
  filter_upwards [ten_width_le,scale_dominates W,
    Wheel.width_tendsto_atTop.eventually_ge_atTop ((K+21)*W)] with X hx hs hk
  intro H h
  have hk' : K+21 ≤ h := (Nat.le_div_iff_mul_le hw).mpr hk
  obtain ⟨N,hN,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (10*h) (by omega)
  refine ⟨hx,by omega,by omega,N,hN,hl,by omega,?_,?_⟩
  · have he := Nat.lt_mul_div_succ H hw
    have hNW : H ≤ W*N :=
      he.le.trans (Nat.mul_le_mul_left _ (show h+1 ≤ N by omega))
    apply le_of_mul_le_mul_left _ (pow_pos hw 2)
    rw [← mul_pow]
    exact hs.trans (Nat.pow_le_pow_left hNW _)
  · have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.one_le
    have hn : (N:ℝ) < (h:ℝ)^2 := by exact_mod_cast (show N < h^2 by nlinarith)
    have hr : (N:ℝ)^(1/(gtExpo 4:ℝ)) < (h:ℝ) := calc
      _ ≤ (N:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [gtExpo])
      _ = Real.sqrt (N:ℝ) := (Real.sqrt_eq_rpow _).symm
      _ < (h:ℝ) := (Real.sqrt_lt (by positivity) (by positivity)).mpr hn
    exact Nat.floor_lt (by positivity) |>.mpr hr

end PrimeHalfGap
end

/- Dec12AdmissibleBlocks.  -/
section
open Finset Filter
open scoped Classical
namespace PrimeHalfGap

theorem goodRows_coprime {w a b : ℕ} (hb : b ∈ goodRows w a) :
    b.Coprime (Wheel.wheelModulus w) := by
  rw [Wheel.wheelModulus,Nat.coprime_prod_right_iff]
  intro p hp
  exact Nat.Coprime.symm ((mem_filter.mp hp).2.coprime_iff_not_dvd.mpr
    (fun h => ((mem_filter.mp hb).2 p hp).1 ((ZMod.natCast_eq_zero_iff _ _).mpr h)))

private theorem prime_avoids {w n : ℕ} (hn : w < n) (h : weight n ≠ 0)
    (p : ℕ) (hp : p ∈ Wheel.primes w) : (n:ZMod p) ≠ 0 := by
  have hn' : n.Prime := by by_contra hh; exact h (by simp [weight,hh])
  have hp' : p.Prime := (mem_filter.mp hp).2
  have hlt := (mem_Icc.mp (mem_filter.mp hp).1).2.trans_lt hn
  exact fun hh => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp' hn').mp ((ZMod.natCast_eq_zero_iff n p).mp hh))

private theorem term_support {w m d : ℕ} (hd : w < d) (hmd : w < m-d)
    (h : gapTerm w m d ≠ 0) : Wheel.wheelPass (Wheel.primes w) m d := by
  intro p hp
  have hn := left_ne_zero_of_mul h
  have hl := prime_avoids hmd (right_ne_zero_of_mul hn) p hp
  have hr := prime_avoids (show w < m+d by omega) (right_ne_zero_of_mul h) p hp
  refine ⟨?_,by rwa [←Nat.cast_sub (show d ≤ m by omega)],by rwa [←Nat.cast_add]⟩
  by_cases h₁ : weight d = 0
  · have h₂ : Wheel.weight w d ≠ 0 := fun e => left_ne_zero_of_mul hn (by rw [h₁,e,sub_zero])
    intro he
    have hnz : ¬ (∀ r ∈ Wheel.primes w, ¬ r ∣ d) :=
      fun H => H p hp ((ZMod.natCast_eq_zero_iff d p).mp he)
    exact h₂ (by rw [Wheel.weight,ite_eq_right hnz])
  · exact prime_avoids hd h₁ p hp

theorem block_zero {w a b X M H : ℕ} (B : Finset ℕ) (hB : B ⊆ Ioc M (M+H))
    (hW : Wheel.wheelModulus w ≤ H) (hw : w < H) (hX : 10*H ≤ X) (hM : X ≤ M)
    (hb : b < Wheel.wheelModulus w) (hbad : b ∉ goodRows w a) :
    gapBlock w H B a b = 0 := by
  let W := Wheel.wheelModulus w
  have hw' : 0 < W := Wheel.wheelModulus_pos w
  apply sum_eq_zero
  intro m hm
  obtain ⟨hmB,ha⟩ := mem_filter.mp hm
  have hm' := (mem_Ioc.mp (hB hmB)).1
  apply sum_eq_zero
  intro t ht
  obtain ⟨htl,htu⟩ := mem_Ioc.mp ht
  have hlo : H < W*t :=
    (Nat.lt_mul_div_succ H hw').trans_le (Nat.mul_le_mul_left _ htl)
  have hhi : W*t ≤ 2*H := calc
    _ ≤ W*(2*(H/W)) := Nat.mul_le_mul_left _ htu
    _ = 2*(W*(H/W)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  by_contra hn
  change gapTerm w m (W*t+b) ≠ 0 at hn
  have hv := term_support (by omega : w < W*t+b) (by omega : w < m-(W*t+b)) hn
  apply hbad
  refine mem_filter.mpr ⟨mem_range.mpr hb,?_⟩
  intro p hp
  have hd : p ∣ W := dvd_prod_of_mem (fun r : ℕ => r) hp
  have e : (W:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff W p).mpr hd
  have em : (m:ZMod p) = a := by
    have ev := congrArg (fun u : ℕ => (u:ZMod p)) (Nat.mod_add_div m W)
    change m % W = a at ha
    simpa only [ha,Nat.cast_add,Nat.cast_mul,e,zero_mul,add_zero] using ev.symm
  simpa only [HalfGapEuler.admissible,Nat.cast_add,Nat.cast_mul,e,zero_mul,zero_add,em]
    using hv p hp

end PrimeHalfGap
end
