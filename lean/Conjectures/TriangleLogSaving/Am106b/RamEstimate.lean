import Conjectures.TriangleLogSaving.Am106b.RamSpectral
import Mathlib.MeasureTheory.Measure.Basic
namespace RamPrefix
open Finset
noncomputable section

def G (m : ℕ) : ℝ := ∑ h ∈ Icc 1 m, (h:ℝ)^2 * mass h

def remMass (m : ℕ) : ℝ := 1 - ∑ h ∈ Icc 1 m, mass h

theorem divisors_floor (m : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ h ∈ Icc 1 m, ∑ d ∈ h.divisors, f h d) =
      ∑ d ∈ Icc 1 m, ∑ j ∈ Icc 1 (m/d), f (d*j) d := by
  rw [sum_divisor_swap]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd₀,_⟩ := mem_Icc.mp hd
  rw [←sum_filter]
  symm
  apply sum_bij (fun j _ => d*j)
  · intro j hj
    obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd₀ hj₀,
      by rw [mul_comm];exact (Nat.le_div_iff_mul_le hd₀).mp hj₁⟩,dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd₀ hab
  · intro h hh
    obtain ⟨hh₁,⟨j,rfl⟩⟩ := mem_filter.mp hh
    obtain ⟨hh₀,hh₂⟩ := mem_Icc.mp hh₁
    exact ⟨j,mem_Icc.mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hh₀)),
      (Nat.le_div_iff_mul_le hd₀).mpr (by rwa [mul_comm])⟩,rfl⟩
  · intro j _
    rfl

theorem G_base (m : ℕ) : G m = 4*twin * ∑ d ∈ Icc 1 (m/2), base d := by
  rw [G,←sum_filter_of_ne (p:=fun h : ℕ => 2 ∣ h)
    (by intro h _ hn;exact (mass_support (right_ne_zero_of_mul hn)).1),mul_sum]
  symm
  apply sum_bij (fun d _ => 2*d)
  · intro d hd
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),dvd_mul_right _ _⟩
  · intro a _ b _ hab
    omega
  · intro h hh
    obtain ⟨hh₁,⟨j,rfl⟩⟩ := mem_filter.mp hh
    obtain ⟨hh₀,hh₂⟩ := mem_Icc.mp hh₁
    exact ⟨j,mem_Icc.mpr (by omega),rfl⟩
  · intro d hd
    have hd₀ : (0:ℝ)<d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [mass_even,weight,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring

theorem base_prefix (m : ℕ) :
    (∑ n ∈ Icc 1 m, base n) =
      ∑ d ∈ Icc 1 m, correction d * ((m/d:ℕ):ℝ) := by
  have he := divisors_floor m (fun _ d => correction d)
  apply Eq.trans _ (he.trans _)
  · exact sum_congr rfl (fun _ hn => (base_div (mem_Icc.mp hn).1).symm)
  apply sum_congr rfl
  intro d _
  simp [Nat.card_Icc,mul_comm]

theorem G_series (m : ℕ) :
    HasSum (fun d => correction d * ((m/(2*d):ℕ):ℝ)) (G m / (4*twin)) := by
  have ht := twin_pos
  rw [G_base,base_prefix,mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [←Nat.div_div_eq_div_mul]
  apply hasSum_sum_of_ne_finset_zero
  intro d hd
  by_cases h : d = 0
  · simp [h]
  have h₀ : m/2 < d := by simp at hd;omega
  simp [Nat.div_eq_of_lt h₀]

theorem rem_floor (m d : ℕ) :
    |((m/d:ℕ):ℝ) - (m:ℝ) / d| ≤ ((m:ℝ)/d)^(3/4:ℝ) := by
  by_cases hd : d=0
  · simp [hd,Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)]
  have hd₀ : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h₀ : ((m/d:ℕ):ℝ) ≤ (m:ℝ)/d := by
    rw [le_div_iff₀ hd₀,mul_comm]
    exact_mod_cast Nat.mul_div_le m d
  rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
  by_cases h : m < d
  · rw [Nat.div_eq_of_lt h,Nat.cast_zero,zero_sub,neg_neg]
    by_cases hm : m=0
    · simp [hm,Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)]
    have hm₀ : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos hm₀ hd₀)
      ((div_le_one hd₀).mpr (by exact_mod_cast h.le)) (by norm_num : (3/4:ℝ)≤1)
    rwa [Real.rpow_one] at hh
  have h₁ : (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ hd₀,mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ m (Nat.pos_of_ne_zero hd)
  exact le_trans (by linarith : -(((m/d:ℕ):ℝ)-(m:ℝ)/d) ≤ 1)
    (Real.one_le_rpow ((one_le_div hd₀).mpr (by exact_mod_cast le_of_not_gt h)) (by norm_num))

def magnitude := ∑' d : ℕ, |correction d| / (d:ℝ)^(3/4:ℝ)

def constant := 4*twin*magnitude+1

theorem magnitude_nonneg : 0 ≤ magnitude := tsum_nonneg (fun _ => by positivity)

theorem constant_ge : 1 ≤ constant := by
  unfold constant
  have := twin_pos
  have := magnitude_nonneg
  exact le_add_of_nonneg_left (by positivity)

theorem G_bound (m : ℕ) : |G m - m| ≤ constant * (m:ℝ)^(3/4:ℝ) := by
  have h₁ := G_series m
  have h₂ := corr_l1.hasSum.mul_right ((m:ℝ)/2)
  rw [corr_value] at h₂
  have ht := twin_pos
  have hn : (1/2:ℝ)*(∑' n, weight n)*((m:ℝ)/2) = (m:ℝ)/(4*twin) := by
    unfold twin
    rw [div_mul_eq_div_div,div_inv_eq_mul]
    ring
  rw [hn] at h₂
  have h₃ := (h₁.sub h₂).norm_le_of_bounded (correction_sum.hasSum.mul_right
    ((m:ℝ)^(3/4:ℝ)))
  rw [←sub_div,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 4*twin)] at h₃
  have hd := fun d => rem_floor m (2*d)
  have hh : |G m - m| / (4*twin) ≤ magnitude * (m:ℝ)^(3/4:ℝ) := by
    apply h₃
    intro d
    rw [Real.norm_eq_abs,
      show correction d * ((m/(2*d):ℕ):ℝ)-correction d / (d:ℝ)*((m:ℝ)/2) =
        correction d*(((m/(2*d):ℕ):ℝ)-(m:ℝ)/((2*d:ℕ):ℝ)) by push_cast; ring,abs_mul]
    apply (mul_le_mul_of_nonneg_left (hd d) (abs_nonneg _)).trans
    have hle : (m:ℝ)/((2*d:ℕ):ℝ) ≤ (m:ℝ)/d := by
      by_cases h : d=0
      · simp [h]
      have hd₀ : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero h
      exact div_le_div_of_nonneg_left (by positivity) hd₀
        (by exact_mod_cast (show d ≤ 2*d by omega))
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle
      (by norm_num : (0:ℝ)≤3/4)) (abs_nonneg _)).trans
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (by positivity)] at hh
  unfold constant
  linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) m) (3/4:ℝ)]

end
end RamPrefix

namespace RamPrefix
open Finset Filter
noncomputable section

def ratio (D : ℕ) : ℝ := constant / (D:ℝ)^(1/4:ℝ)

def remainder (m : ℕ) : ℝ := remMass m + G m/(m:ℝ)^2 - 2/(m:ℝ)

variable {D m : ℕ}

theorem ratio_nonneg (D : ℕ) : 0 ≤ ratio D :=
  div_nonneg (zero_le_one.trans constant_ge) (by positivity)

theorem ratio_le (hD : 0 < D) : ratio D ≤ constant :=
  div_le_self (zero_le_one.trans constant_ge)
    (Real.one_le_rpow (by exact_mod_cast hD) (by norm_num))

theorem inv_ratio (hD : 0 < D) : 1/(D:ℝ) ≤ ratio D := by
  have hD₁ : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have he := Real.rpow_le_rpow_of_exponent_le hD₁ (by norm_num : (1/4:ℝ)≤1)
  rw [Real.rpow_one] at he
  exact div_le_div₀ (zero_le_one.trans constant_ge) constant_ge (by positivity) he

theorem G_close (hD : 0 < D) (hm : D ≤ m) :
    |G m-m| ≤ ratio D * m := by
  have hm₁ : 0 < (m:ℝ) := by exact_mod_cast hD.trans_le hm
  have hd₁ : 0 < (D:ℝ) := by exact_mod_cast hD
  have he : (m:ℝ)^(3/4:ℝ) = (m:ℝ)/(m:ℝ)^(1/4:ℝ) := by
    rw [show (3/4:ℝ) = 1-1/4 by norm_num,Real.rpow_sub hm₁,Real.rpow_one]
  apply (G_bound m).trans
  rw [he,ratio,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans constant_ge)
  exact div_le_div_of_nonneg_left hm₁.le (by positivity)
    (Real.rpow_le_rpow hd₁.le (by exact_mod_cast hm) (by norm_num))

theorem rem_lim : Tendsto remMass atTop (nhds 0) := by
  have ht := mass_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards with n
  change 1-(∑ i ∈ range (n+1), mass i) = _
  rw [←sum_erase _ mass_zero,remMass]
  congr 2
  ext i
  simp
  omega

theorem G_lim : Tendsto (fun n : ℕ => G n/(n:ℝ)^2) atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => (constant+1)/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ ht
  · filter_upwards with n
    exact div_nonneg (sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (mass_nonneg _))) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    have hb := (abs_le.mp (G_close (D:=1) (by decide) hn)).2
    have he : ratio 1 = constant := by simp [ratio]
    rw [he] at hb
    field_simp
    linarith

theorem remainder_lim : Tendsto remainder atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold remainder
  simpa only [zero_add,sub_zero] using (rem_lim.add G_lim).sub ht

theorem remainder_step (hm : 0 < m) :
    remainder m - remainder (m+1) =
    (((G m - m)/m) * (2-1/((m:ℝ)+1)) - 1/((m:ℝ)+1)) *
      (1/(m:ℝ) - 1/((m:ℝ)+1)) := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hg : G (m+1) = G m + ((m:ℝ)+1)^2*mass (m+1) := by
    rw [G,G,sum_Icc_succ_top (by omega)]
    push_cast
    rfl
  have he : remMass (m+1) = remMass m - mass (m+1) := by
    rw [remMass,remMass,sum_Icc_succ_top (by omega)];ring
  rw [remainder,remainder,hg,he,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem remainder_step_bound (hD : 0 < D) (hm : D ≤ m) :
    |remainder m - remainder (m+1)| ≤
      3*ratio D * (1/(m:ℝ) - 1/((m:ℝ)+1)) := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hD.trans_le hm
  have hd₀ : 0 < (D:ℝ) := by exact_mod_cast hD
  have hm₁ : (D:ℝ) ≤ m := by exact_mod_cast hm
  have ha : |(G m - m)/m| ≤ ratio D := by
    rw [abs_div,abs_of_pos hm₀,div_le_iff₀ hm₀]
    exact G_close hD hm
  have hb : 1/((m:ℝ)+1) ≤ ratio D :=
    (one_div_le_one_div_of_le hd₀ (by linarith)).trans (inv_ratio hD)
  have h₀ : 0 < 1/((m:ℝ)+1) := by positivity
  have h₁ : 1/((m:ℝ)+1) ≤ 1 := (div_le_self (by norm_num) (by linarith))
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hm₀
    (show (m:ℝ) ≤ m+1 by linarith))
  rw [remainder_step (hD.trans_le hm),abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_right _ hp
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos h₀,abs_of_nonneg (by linarith : 0 ≤ 2-1/((m:ℝ)+1))]
  have hx := mul_le_mul ha (show 2-1/((m:ℝ)+1) ≤ 2 by linarith)
    (by linarith) (ratio_nonneg D)
  linarith

theorem remainder_bound (hD : 0 < D) : |remainder D| ≤ 3*ratio D * (1/(D:ℝ)) := by
  have hu (m : ℕ) (hm : D ≤ m) : |remainder D - remainder m| ≤
      3*ratio D * (1/(D:ℝ) - 1/(m:ℝ)) := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      apply (abs_sub_le _ (remainder m) _).trans
      push_cast
      linarith only [ih,remainder_step_bound hD hm]
  have hl : Tendsto (fun n : ℕ => |remainder D - remainder n|) atTop (nhds |remainder D|) :=
    by simpa using ((tendsto_const_nhds (x:=remainder D)).sub remainder_lim).abs
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop D] with m hm
  exact (hu m hm).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (mul_nonneg (by norm_num) (ratio_nonneg D)))

theorem rem_bound (hD : 0 < D) :
    |remMass D - 1/(D:ℝ)| ≤ 4*ratio D/(D:ℝ) := by
  have hd₀ : 0 < (D:ℝ) := by exact_mod_cast hD
  have he : remMass D - 1/(D:ℝ) = remainder D - (G D - D)/(D:ℝ)^2 := by
    rw [remainder];field_simp;ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < (D:ℝ)^2)]
  apply (add_le_add (remainder_bound hD) (div_le_div_of_nonneg_right
    (G_close hD le_rfl) (sq_nonneg _))).trans
  exact le_of_eq (by field_simp;ring)

theorem rem_nonneg (D : ℕ) : 0 ≤ remMass D := by
  apply sub_nonneg.mpr
  rw [←mass_sum.tsum_eq]
  exact mass_sum.summable.sum_le_tsum _ (fun _ _ => mass_nonneg _)

theorem rem_upper (hD : 0 < D) : remMass D ≤ 5*ratio D := by
  have hr : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have ht := (abs_le.mp (rem_bound hD)).2
  have hl := div_le_self (mul_nonneg (by norm_num : (0:ℝ)≤4) (ratio_nonneg D)) hr
  linarith [inv_ratio hD]

end
end RamPrefix

namespace RamPrefix
open Finset
noncomputable section

def tri (m : ℕ) : ℝ := (m:ℝ)*(m+1)/2

def wt (h : ℕ) : ℝ := (h:ℝ)^2 * mass h

def bottom (D n : ℕ) := ∑ h ∈ Icc 1 D, wt h * tri (n/h)

def upper (D n : ℕ) := ∑ j ∈ Icc 1 (n/D), (j:ℝ)*(G (n/j)-G D)

def raw (n : ℕ) := ∑ k ∈ Icc 1 n, (k:ℝ) * S twin k

def linear (n : ℕ) := ∑ k ∈ Icc 1 n, S twin k

variable {D n : ℕ}

theorem sum_tri (n : ℕ) : (∑ k ∈ Icc 1 n, (k:ℝ)) = tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,tri,tri]
    push_cast
    ring

theorem mass_prefix (D : ℕ) : (∑ d ∈ Icc 1 D, mass d) = 1 - remMass D := by
  rw [remMass,sub_sub_cancel]

theorem raw_div (n : ℕ) : raw n = ∑ h ∈ Icc 1 n, wt h * tri (n/h) := by
  have he := divisors_floor n (fun k h => (k:ℝ)*((h:ℝ)*mass h))
  apply Eq.trans _ (he.trans _)
  · apply sum_congr rfl
    intro k hk
    rw [S_div (mem_Icc.mp hk).1,mul_sum]
  apply sum_congr rfl
  intro h _
  rw [←sum_tri,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [wt,Nat.cast_mul]
  ring

theorem linear_div (n : ℕ) : linear n =
    ∑ h ∈ Icc 1 n, (h:ℝ)*((n/h:ℕ):ℝ)*mass h := by
  have he := divisors_floor n (fun _ h => (h:ℝ)*mass h)
  apply Eq.trans _ (he.trans _)
  · exact sum_congr rfl (fun _ hk => S_div (mem_Icc.mp hk).1)
  apply sum_congr rfl
  intro h _
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

theorem split_Icc (hd : D ≤ n) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 n, f k) = (∑ k ∈ Icc 1 D, f k) + ∑ k ∈ Ioc D n, f k := by
  have he : Icc 1 n = Icc 1 D ∪ Ioc D n := by
    ext k
    simp
    omega
  have hs : Disjoint (Icc 1 D) (Ioc D n) := by
    rw [disjoint_left]
    intro k hk hk'
    exact (not_lt.mpr (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1
  rw [he,sum_union hs]

theorem high_block (hD : 0<D) (n : ℕ) :
    (∑ h ∈ Ioc D n, wt h * tri (n/h)) = upper D n := by
  have he (h : ℕ) (hh : h ∈ Ioc D n) : wt h * tri (n/h) =
      ∑ j ∈ Icc 1 (n/D), if j*h ≤ n then (j:ℝ)*wt h else 0 := by
    have hh₁ := (mem_Ioc.mp hh).1
    rw [←sum_filter,←sum_tri,mul_sum]
    apply sum_congr _ (fun _ _ => mul_comm _ _)
    ext j
    rw [mem_Icc,mem_filter,mem_Icc,Nat.le_div_iff_mul_le (hD.trans hh₁),
      Nat.le_div_iff_mul_le hD]
    exact ⟨fun hj => ⟨⟨hj.1,(Nat.mul_le_mul_left _ hh₁.le).trans hj.2⟩,hj.2⟩,
      fun hj => ⟨hj.1.1,hj.2⟩⟩
  rw [sum_congr rfl he,sum_comm,upper]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hd : D ≤ n/j := by
    rw [Nat.le_div_iff_mul_le hj₀,mul_comm]
    exact (Nat.le_div_iff_mul_le hD).mp hj₁
  have he' : (Ioc D n).filter (fun h => j*h ≤ n) = Ioc D (n/j) := by
    ext h
    rw [mem_filter,mem_Ioc,mem_Ioc,Nat.le_div_iff_mul_le hj₀,mul_comm h j]
    have ht : h ≤ j*h := Nat.le_mul_of_pos_left _ hj₀
    omega
  rw [←sum_filter,he',←mul_sum]
  have hg := split_Icc hd wt
  change G (n/j) = G D + _ at hg
  rw [hg,add_sub_cancel_left]

theorem hyperbola (hD : 0<D) (hd : D≤n) :
    raw n = bottom D n + upper D n := by
  rw [raw_div,split_Icc hd,high_block hD,bottom]

theorem linear_gap (n : ℕ) : (n:ℝ)-linear n =
    n*remMass n + ∑ h ∈ Icc 1 n, ((n % h:ℕ):ℝ)*mass h := by
  rw [linear_div]
  have he : (∑ h ∈ Icc 1 n, (h:ℝ)*((n/h:ℕ):ℝ)*mass h) +
      (∑ h ∈ Icc 1 n, ((n % h:ℕ):ℝ)*mass h) = n*(1-remMass n) := by
    rw [←sum_add_distrib,←mass_prefix,mul_sum]
    apply sum_congr rfl
    intro h _
    rw [←add_mul,←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod]
  linarith

theorem linear_bound (hd : D≤n) :
    |(n:ℝ)-linear n| ≤ D+n*remMass D := by
  rw [linear_gap]
  have hp : 0 ≤ ∑ h ∈ Icc 1 n, ((n % h:ℕ):ℝ)*mass h :=
    sum_nonneg (fun h _ => mul_nonneg (by positivity) (mass_nonneg h))
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (rem_nonneg n)) hp),split_Icc hd]
  have hl : (∑ h ∈ Icc 1 D, ((n % h:ℕ):ℝ)*mass h) ≤ (D:ℝ)*(1-remMass D) := by
    rw [←mass_prefix,mul_sum]
    apply sum_le_sum
    intro h hh
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (Nat.mod_lt n (mem_Icc.mp hh).1).le.trans (mem_Icc.mp hh).2) (mass_nonneg h)
  have hu : (∑ h ∈ Ioc D n, ((n % h:ℕ):ℝ)*mass h) ≤ (n:ℝ)*(remMass D-remMass n) := by
    have he := split_Icc hd mass
    rw [mass_prefix,mass_prefix] at he
    rw [show remMass D-remMass n = ∑ h ∈ Ioc D n, mass h by linarith,mul_sum]
    exact sum_le_sum (fun h _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.mod_le n h) (mass_nonneg h))
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (rem_nonneg D)]

theorem U_raw (hn : 0 < n) :
    (n:ℝ)*(U twin n + 1/2) = raw n - (n:ℝ)^2/2 + ((n:ℝ)-linear n) := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [U,mul_add,mul_div_cancel₀ _ h₀.ne']
  have he (k : ℕ) : ((k:ℝ)-1)*(S twin k -1) = (k:ℝ)*S twin k - S twin k - k + 1 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_tri,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,tri,raw,linear]
  ring

end
end RamPrefix

namespace RamPrefix
open Finset
noncomputable section

variable {D n h j : ℕ}

theorem divrem (n h : ℕ) :
    (h:ℝ)*((n/h:ℕ):ℝ) + ((n % h:ℕ):ℝ) = n := by
  rw [←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod]

theorem bottom_pt (hh : 0 < h) (n : ℕ) :
    |wt h*tri (n/h) - mass h*((n:ℝ)^2/2+n*(saw h n + 1/2))| ≤ wt h := by
  let r := ((n % h:ℕ):ℝ)
  have hr : r ≤ (h:ℝ) := by dsimp [r];exact_mod_cast (Nat.mod_lt n hh).le
  have hr₀ : 0 ≤ r := Nat.cast_nonneg _
  have he : (h:ℝ)^2*tri (n/h) - ((n:ℝ)^2/2+n*(saw h n + 1/2)) = -(r*(h-r)/2) := by
    unfold tri saw
    change _ - ((n:ℝ)^2/2+n*(((h:ℝ)-1)/2-r+1/2)) = _
    have hn : (n:ℝ) = (h:ℝ)*((n/h:ℕ):ℝ) + r := (divrem n h).symm
    rw [hn]
    ring
  have hm := mass_nonneg h
  have hb : |-(r*(h-r)/2)| ≤ (h:ℝ)^2 := by
    rw [abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg hr₀ (sub_nonneg.mpr hr)) (by norm_num))]
    nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr)]
  rw [wt,mul_comm _ (mass h),mul_assoc,←mul_sub,he,abs_mul,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left hb hm

theorem bottom_bound (hD : 0 < D) (n : ℕ) :
    |bottom D n - ((1-remMass D)*((n:ℝ)^2/2+n/2)+n*approx D n)| ≤
      (constant+1)*D := by
  have he : (1-remMass D)*((n:ℝ)^2/2+n/2)+n*approx D n =
      ∑ h ∈ Icc 1 D, mass h*((n:ℝ)^2/2+n*(saw h n+1/2)) := by
    rw [←mass_prefix,approx,sum_mul,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he,bottom,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun h hh => bottom_pt (mem_Icc.mp hh).1 n)).trans
  change G D ≤ _
  have hu := (abs_le.mp (G_close hD le_rfl)).2
  linarith [mul_le_mul_of_nonneg_right (ratio_le hD) (Nat.cast_nonneg (α:=ℝ) D)]

theorem upper_pt (hD : 0<D) (hj : j ∈ Icc 1 (n/D)) :
    |(j:ℝ)*(G (n/j)-G D) - ((n:ℝ)-j*D)| ≤ 3*ratio D*n := by
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hj' := (Nat.le_div_iff_mul_le hD).mp hj₁
  have hd : D ≤ n/j := (Nat.le_div_iff_mul_le hj₀).mpr (by rwa [mul_comm])
  have hjD : (j:ℝ)*D ≤ n := by exact_mod_cast hj'
  have hjn : (j:ℝ)*((n/j:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n j
  have ht := ratio_nonneg D
  have hr : ((n % j:ℕ):ℝ) ≤ ratio D * n := by
    have hdp : (0:ℝ)<D := by exact_mod_cast hD
    have hle : ((n % j:ℕ):ℝ) ≤ j := by exact_mod_cast (Nat.mod_lt n hj₀).le
    apply hle.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (inv_ratio hD) (Nat.cast_nonneg n))
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hdp]
    exact hjD
  have h₁ := mul_le_mul_of_nonneg_left (G_close hD hd) (Nat.cast_nonneg (α:=ℝ) j)
  have h₂ := mul_le_mul_of_nonneg_left (G_close hD le_rfl) (Nat.cast_nonneg (α:=ℝ) j)
  have hm (x : ℝ) : (j:ℝ)*|x| = |(j:ℝ)*x| := by simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
  rw [hm] at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  have h₃ := mul_le_mul_of_nonneg_left hjD ht
  have h₄ := mul_le_mul_of_nonneg_left hjn ht
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,divrem n j,hr,
    Nat.cast_nonneg (α:=ℝ) (n % j)]

theorem model_upper (hD : 0<D) (n : ℕ) :
    |(∑ j ∈ Icc 1 (n/D), ((n:ℝ)-j*D)) - ((n:ℝ)^2/(2*D)-n/2)| ≤ (D:ℝ) := by
  let r := ((n % D:ℕ):ℝ)
  have hr : r ≤ (D:ℝ) := by dsimp [r];exact_mod_cast (Nat.mod_lt n hD).le
  have hr₀ : 0 ≤ r := Nat.cast_nonneg _
  have hd₀ : (0:ℝ)<D := by exact_mod_cast hD
  have he : (∑ j ∈ Icc 1 (n/D), ((n:ℝ)-j*D)) - ((n:ℝ)^2/(2*D)-n/2) =
      r*(D-r)/(2*D) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,←sum_mul,sum_tri,tri]
    have hn : (n:ℝ) = (D:ℝ)*((n/D:ℕ):ℝ) + r := (divrem n D).symm
    rw [hn]
    field_simp
    ring
  rw [he,abs_of_nonneg (div_nonneg (mul_nonneg hr₀ (sub_nonneg.mpr hr)) (by positivity)),
    div_le_iff₀ (by positivity)]
  nlinarith

theorem upper_bound (hD : 0<D) (n : ℕ) :
    |upper D n - ((n:ℝ)^2/(2*D)-n/2)| ≤ 3*(n:ℝ)^2*ratio D/D+D := by
  apply (abs_sub_le _ (∑ j ∈ Icc 1 (n/D), ((n:ℝ)-j*D)) _).trans
  apply add_le_add _ (model_upper hD n)
  rw [upper,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun _ hj => upper_pt hD hj)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hd₀ : (0:ℝ)<D := by exact_mod_cast hD
  have hh : ((n/D:ℕ):ℝ) ≤ (n:ℝ)/D := by
    rw [le_div_iff₀ hd₀,mul_comm]
    exact_mod_cast Nat.mul_div_le n D
  have := ratio_nonneg D
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 3*ratio D*n)).trans
  exact le_of_eq (by ring)

end
end RamPrefix

namespace RamPrefix
open Finset
noncomputable section

variable {D n : ℕ}

theorem residual_bound (hD : 0<D) (hd : D≤n) :
    |((n:ℝ)-linear n) - (n:ℝ)/2*remMass D| ≤ D + 8*(n:ℝ)^2*ratio D/D := by
  have h₀ : (0:ℝ)<D := by exact_mod_cast hD
  have hn : (D:ℝ)≤n := by exact_mod_cast hd
  have hne : (n:ℝ)*ratio D ≤ (n:ℝ)^2*ratio D/D := by
    rw [le_div_iff₀ h₀]
    linarith only [mul_le_mul_of_nonneg_left hn
      (mul_nonneg (Nat.cast_nonneg n) (ratio_nonneg D))]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ (n:ℝ)/2) (rem_nonneg D))]
  have hlo := mul_le_mul_of_nonneg_left (rem_upper hD) (Nat.cast_nonneg (α:=ℝ) n)
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (ratio_nonneg D)
  simp only [div_eq_mul_inv] at hne ⊢
  linarith only [linear_bound hd,hne,hlo,hp]

theorem raw_bound (hD : 0<D) (hd : D≤n) :
    |(n:ℝ) * (U twin n + 1/2 - approx D n)| ≤
      (constant+3)*D + 13*(n:ℝ)^2*ratio D/D := by
  let L := bottom D n - ((1-remMass D)*((n:ℝ)^2/2+n/2)+n*approx D n)
  let H := upper D n - ((n:ℝ)^2/(2*D)-n/2)
  let M := (n:ℝ)^2/2 * (remMass D - 1/(D:ℝ))
  let E := ((n:ℝ)-linear n) - (n:ℝ)/2 * remMass D
  have he : (n:ℝ)*(U twin n+1/2-approx D n) = (L+H)-M+E := by
    rw [mul_sub,U_raw (hD.trans_le hd),hyperbola hD hd]
    unfold L H M E
    ring
  have hL : |L| ≤ (constant+1)*D := bottom_bound hD n
  have hH : |H| ≤ 3*(n:ℝ)^2*ratio D/D+D := upper_bound hD n
  have hM : |M| ≤ 2*(n:ℝ)^2*ratio D/D := by
    rw [show M = _ from rfl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^2/2)]
    apply (mul_le_mul_of_nonneg_left (rem_bound hD) (by positivity : 0 ≤ (n:ℝ)^2/2)).trans
    exact le_of_eq (by ring)
  have hE : |E| ≤ D+8*(n:ℝ)^2*ratio D/D := residual_bound hD hd
  rw [he]
  apply (abs_add_le _ _).trans
  simp only [div_eq_mul_inv] at hH hM hE ⊢
  linarith only [hL,hH,hM,hE,abs_sub (L+H) M,abs_add_le L H]

theorem point_bound (hD : 0<D) (hd : D≤n) :
    |U twin n+1/2 - approx D n| ≤ (constant+3)*D/(n:ℝ) + 13*n*ratio D/D := by
  have hn : (0:ℝ)<n := by exact_mod_cast hD.trans_le hd
  apply le_of_mul_le_mul_left _ hn
  rw [←abs_of_pos hn,←abs_mul]
  rw [abs_of_pos hn]
  apply (raw_bound hD hd).trans
  exact le_of_eq (by field_simp)

end
end RamPrefix

namespace RamPrefix
open Finset Filter
noncomputable section

def root (X : ℕ) : ℝ := (X:ℝ)^(1/24:ℝ)

def cut (X : ℕ) : ℕ := ⌈root X ^ 20⌉₊

theorem root_pow (X : ℕ) : root X ^ 24 = X := by
  rw [root,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_inf : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp tendsto_natCast_atTop_atTop

theorem cut_lo (X : ℕ) : root X ^ 20 ≤ (cut X:ℝ) := Nat.le_ceil _

theorem cut_inf : Tendsto cut atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [root_inf.eventually (eventually_ge_atTop (max 1 (b:ℝ)))] with X h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have ht : root X ≤ root X ^ 20 :=
    by simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 20)
  exact Nat.cast_le.mp (h₂.trans (ht.trans (cut_lo X)))

structure Large (X : ℕ) : Prop where
  h : 2 ≤ root X

variable {X n : ℕ}

theorem Large.h₁ (h : Large X) : 1 ≤ root X := by linarith [h.h]

theorem Large.hp (h : Large X) : 0 < root X := by linarith [h.h]

theorem Large.xp (h : Large X) : 0 < (X:ℝ) := by
  rw [←root_pow]
  exact pow_pos h.hp _

theorem Large.dp (h : Large X) : 0 < (cut X:ℝ) :=
  (pow_pos h.hp _).trans_le (cut_lo X)

theorem Large.d₀ (h : Large X) : 0 < cut X := by exact_mod_cast h.dp

theorem Large.d₁ (h : Large X) : 1 ≤ (cut X:ℝ) := by exact_mod_cast h.d₀

theorem Large.cut_hi (h : Large X) : (cut X:ℝ) ≤ 2*root X^20 := by
  have hl := one_le_pow₀ (n:=20) h.h₁
  have he : (cut X:ℝ) < root X^20+1 := Nat.ceil_lt_add_one (zero_le_one.trans hl)
  linarith

theorem Large.cut_half (h : Large X) (hn : X/2 < n) : cut X ≤ n := by
  have hn₁ : (X:ℝ) ≤ 2*n := by exact_mod_cast (show X ≤ 2*n by omega)
  have he : 4*root X^20 ≤ (X:ℝ) := by
    rw [←root_pow,show 24 = 4+20 by decide,pow_add]
    have h₄ : (4:ℝ) ≤ root X ^ 4 :=
      (show (4:ℝ)≤2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h.h 4)
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  exact Nat.cast_le.mp (show (cut X:ℝ) ≤ n by linarith [h.cut_hi])

theorem Large.d_quarter (h : Large X) :
    root X ^ 5 ≤ (cut X:ℝ)^(1/4:ℝ) := by
  have ht := Real.rpow_le_rpow (by positivity) (cut_lo X) (by norm_num : (0:ℝ)≤1/4)
  rw [←Real.rpow_natCast_mul h.hp.le,
    show ((20:ℕ):ℝ)*(1/4) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
  exact ht

theorem Large.d_sixteenth (h : Large X) :
    (cut X:ℝ)^(1/16:ℝ) ≤ 2*root X^2 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ (0:ℕ))).mp
  rw [←Real.rpow_mul_natCast h.dp.le,
    show (1/16:ℝ)*((16:ℕ):ℝ)=1 by norm_num, Real.rpow_one,mul_pow,←pow_mul]
  exact h.cut_hi.trans (mul_le_mul (by norm_num)
    (pow_le_pow_right₀ h.h₁ (by decide)) (by positivity) (by positivity))

theorem Large.log_hi (h : Large X) : 1+Real.log (cut X) ≤ 23*root X := by
  have ht := Real.log_le_log h.dp h.cut_hi
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ h.hp.ne'),Real.log_pow] at ht
  have h₁ := Real.log_le_sub_one_of_pos h.hp
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at ht
  linarith [h.h]

theorem Large.cut_ratio (h : Large X) : ratio (cut X) ≤ constant / root X^5 :=
  div_le_div_of_nonneg_left (zero_le_one.trans constant_ge) (pow_pos h.hp _) h.d_quarter

theorem Large.first (h : Large X) (hn : X/2 < n) :
    (cut X:ℝ)/n ≤ 4/root X := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn₁ : (X:ℝ) ≤ 2*n := by exact_mod_cast (show X ≤ 2*n by omega)
  rw [div_le_div_iff₀ hn₀ h.hp]
  have ht := mul_le_mul_of_nonneg_right h.cut_hi h.hp.le
  have he : root X ^ 21 ≤ (X:ℝ) := (pow_le_pow_right₀ h.h₁ (by decide : 21≤24)).trans_eq
    (root_pow X)
  linarith only [hn₁,ht,he]

theorem Large.second (h : Large X) (hn : n ≤ X) :
    (n:ℝ)*ratio (cut X)/cut X ≤ constant / root X := by
  have hb := zero_le_one.trans constant_ge
  have hc := h.hp
  have ht : (n:ℝ) ≤ root X ^ 24 := by rw [root_pow];exact_mod_cast hn
  apply (div_le_div₀ (show 0 ≤ root X^24*(constant/root X^5) by positivity)
    (mul_le_mul ht h.cut_ratio (ratio_nonneg _) (by positivity))
    (pow_pos h.hp 20) (cut_lo X)).trans
  exact le_of_eq (by field_simp)

theorem Large.off (h : Large X) :
    (cut X:ℝ)*(1+Real.log (cut X))*(cut X:ℝ)^(1/16:ℝ) ≤
      92/root X * X := by
  have hc := h.hp
  have hl := Real.log_nonneg h.d₁
  apply (mul_le_mul (mul_le_mul h.cut_hi h.log_hi (by positivity) (by positivity))
    h.d_sixteenth (by positivity) (by positivity)).trans
  rw [←root_pow X]
  exact le_of_eq (by field_simp; ring)

def fixed := 4*(constant+3)+13*constant

theorem Large.pointwise (h : Large X) (hn : n ∈ Ioc (X/2) X) :
    |U twin n+1/2 - approx (cut X) n| ≤ fixed / root X := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  apply (point_bound h.d₀ (h.cut_half hn₁)).trans
  have hp : 0 ≤ constant+3 := by linarith [constant_ge]
  have ht := mul_le_mul_of_nonneg_left (h.first hn₁) hp
  have ht₂ := h.second hn₂
  unfold fixed
  simp only [div_eq_mul_inv] at ht ht₂ ⊢
  linarith only [ht,ht₂]

end
end RamPrefix

namespace RamPrefix
open Finset Filter
noncomputable section

def err (Q n : ℕ) := ‖(U twin n:ℂ)+1/2 - B Q n‖^2

theorem point_err {X n : ℕ} (h : Large X) (hn : n ∈ Ioc (X/2) X) (Q : ℕ) :
    err Q n ≤ 2*(fixed/root X)^2 + 2*‖(approx (cut X) n:ℂ)-B Q n‖^2 := by
  have he : (U twin n:ℂ)+1/2 - B Q n =
      ((U twin n+1/2-approx (cut X) n:ℝ):ℂ) + ((approx (cut X) n:ℂ)-B Q n) := by
    push_cast
    ring
  rw [err,he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (h.pointwise hn) 2
  nlinarith only [hb,sq_nonneg (|U twin n+1/2-approx (cut X) n| -
    ‖(approx (cut X) n:ℂ)-B Q n‖)]

theorem half_err {X : ℕ} (h : Large X) (Q : ℕ) :
    (∑ n ∈ Ioc (X/2) X, err Q n) ≤ 2*(fixed/root X)^2 * X +
      2*(∑ n ∈ Icc 1 X, ‖(approx (cut X) n:ℂ)-B Q n‖^2) := by
  apply (sum_le_sum (fun n hn => point_err h hn Q)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,←mul_sum]
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le X (X/2)) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  exact mem_Icc.mpr ⟨by omega,h₂⟩

theorem half_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ Q : ℕ, M ≤ Q → ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Ioc (X/2) X, err Q n) ≤ ε*X := by
  obtain ⟨C,hC,hS⟩ := sieve
  have hs := squares_nonneg
  let δ := ε / (4*(squares+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 2*squares*δ ≤ ε/2 := by
    have he : δ*(4*(squares+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨M,hM⟩ := diag_limit δ hd
  have ha : Tendsto (fun X => fixed/root X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop root_inf
  have hb : Tendsto (fun X => (C*92)/root X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop root_inf
  have hl : Tendsto (fun X => 2*(fixed/root X)^2 + 2*((C*92)/root X)) atTop (nhds 0) := by
    simpa using ((ha.pow 2).const_mul 2).add (hb.const_mul 2)
  refine ⟨M,?_⟩
  intro Q hQ
  filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)),
    root_inf.eventually (eventually_ge_atTop 2),cut_inf.eventually (eventually_ge_atTop Q),
    cut_inf.eventually (hM Q hQ)] with X hx hr hc hdiag
  have h : Large X := ⟨hr⟩
  have hd₁ := mul_le_mul_of_nonneg_left hdiag
    (mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) X))
  have hd₂ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) X)
  have hx' := mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) X)
  have ho := mul_le_mul_of_nonneg_left h.off hC.le
  have hu := hS (X:=X) h.d₀ hc
  apply (half_err h Q).trans
  simp only [div_eq_mul_inv] at hd₁ hd₂ hx' ho hu ⊢
  linarith only [hd₁,hd₂,hx',ho,hu]

theorem double_up {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {ε : ℝ} (he : 0 < ε)
    (ht : ∀ᶠ X : ℕ in atTop, (∑ n ∈ Ioc (X/2) X, f n) ≤ (ε/4)*X) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ X : ℕ, N ≤ X → (∑ n ∈ Icc 1 X, f n) ≤ ε*X := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ht
  let H := ∑ n ∈ Icc 1 K, f n
  have hmain (X : ℕ) : (∑ n ∈ Icc 1 X, f n) ≤ H + (ε/2)*X := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      by_cases hk : X ≤ K
      · have hs : Icc 1 X ⊆ Icc 1 K := fun _ h => mem_Icc.mpr
          ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hk⟩
        exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _)).trans
          (le_add_of_nonneg_right (by positivity))
      have hh : X/2 < X := Nat.div_lt_self (by omega) (by decide)
      have hx : 2*((X/2:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X 2
      rw [split_Icc hh.le]
      have hu := mul_le_mul_of_nonneg_left hx he.le
      linarith only [hu,hK X (by omega),ih _ hh]
  obtain ⟨L,hL⟩ := exists_nat_gt (2*H/ε)
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro X hX
  have hLX : (L:ℝ) ≤ X := by exact_mod_cast (le_max_right 1 L).trans hX
  have hxe := (div_lt_iff₀ he).mp (hL.trans_le hLX)
  linarith only [hmain X,hxe]

theorem complete :
    ∃ C : ℝ, 0 < C ∧ HasProd w C ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ Q : ℕ, M ≤ Q → ∃ N : ℕ, 1 ≤ N ∧
      ∀ X : ℕ, N ≤ X →
        (∑ n ∈ Icc 1 X, ‖(U C n:ℂ)+1/2-B Q n‖^2) ≤ ε*X := by
  refine ⟨twin,twin_pos,inverse_product,?_⟩
  intro ε hε
  obtain ⟨M,hM⟩ := half_uniform (ε/4) (by positivity)
  exact ⟨M,fun Q hQ => double_up (f:=err Q) (fun _ => sq_nonneg _) hε (hM Q hQ)⟩

end
end RamPrefix
