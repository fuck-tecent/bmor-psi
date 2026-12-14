import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjProfile
import Mathlib.Algebra.BigOperators.Field

/- Quadrature -/
section SourceQuadrature

namespace WangSieve.Block
open Finset Filter
noncomputable section

def pp (n : ℕ) (t : ℝ) := (max 0 t)^n

lemma pp_deriv (j : ℕ) (hj : 0 < j) (t : ℝ) :
    HasDerivAt (pp (j+1)) (((j:ℝ)+1)*pp j t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [pp,max_eq_left ht.le,zero_pow hj.ne',mul_zero]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with x hx
    simp [pp,max_eq_left (le_of_lt hx)]
  · simp only [pp,max_self,zero_pow hj.ne',mul_zero]
    have hl : HasDerivWithinAt (pp (j+1)) 0 (Set.Iic 0) 0 := by
      refine (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr ?_ (by simp [pp])
      intro x hx
      simp [pp,max_eq_left (show x ≤ 0 from hx)]
    have hr : HasDerivWithinAt (pp (j+1)) 0 (Set.Ici 0) 0 := by
      have h := (hasDerivAt_id' (0:ℝ)).fun_pow (j+1)
      simp only [Nat.add_sub_cancel,zero_pow hj.ne',mul_zero,zero_mul] at h
      exact h.hasDerivWithinAt.congr (fun x hx => by rw [pp,max_eq_right (show 0 ≤ x from hx)])
        (by simp [pp])
    have hu := hl.union hr
    rwa [Set.Iic_union_Ici,hasDerivWithinAt_univ] at hu
  · unfold pp
    rw [max_eq_right ht.le]
    have h := (hasDerivAt_id' t).fun_pow (j+1)
    simp only [Nat.add_sub_cancel,mul_one,Nat.cast_add,Nat.cast_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [max_eq_right (le_of_lt hx)]

/-- Integer-mesh quadrature with a monotone variation bound. -/
lemma quadrature (f F J : ℝ → ℝ)
    (hF : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (f t) t)
    (hJ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |f b-f a| ≤ J b-J a)
    (K : ℕ) :
    |(∑ k ∈ Icc 1 K, f k) - (F K - F 0)| ≤ J K - J 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hh : (K:ℝ) < ↑(K+1:ℕ) := by simp
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F f hh
      (fun x hx => (hF x ((Nat.cast_nonneg K).trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hF x ((Nat.cast_nonneg K).trans hx.1.le))
    have h0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
    have h1 := hJ c _ (h0.trans hc.1.le) hc.2.le
    have h2 := (abs_nonneg _).trans (hJ K c h0 hc.1.le)
    rw [show (↑(K+1:ℕ):ℝ)-K = 1 by simp,div_one] at he
    rw [he] at h1
    rw [sum_Icc_succ_top (by omega : 1 ≤ K+1)]
    rw [abs_le] at h1 ih ⊢
    constructor <;> linarith

end
end WangSieve.Block

end SourceQuadrature

/- PowerQuad -/
section SourcePowerQuad

namespace WangSieve.Block
open Finset Filter
noncomputable section

lemma pp_quad (j K : ℕ) (hj : 0 < j) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (hK : x ≤ t*(K+1)) :
    |(∑ k ∈ Icc 1 K, pp j (1-t*k/x)) - x/(((j:ℝ)+1)*t)| ≤ 2 := by
  let f : ℝ → ℝ := fun a => pp j (1-t*a/x)
  let F : ℝ → ℝ := fun a => -pp (j+1) (1-t*a/x) * x/(((j:ℝ)+1)*t)
  have hf (a : ℝ) : HasDerivAt F (f a) a := by
    have h := ((((pp_deriv j hj _).comp a
      ((((hasDerivAt_id' a).const_mul t).div_const x).const_sub 1)).neg.mul_const x).div_const
        (((j:ℝ)+1)*t))
    convert h using 1
    · rfl
    unfold f
    field_simp
  have h := quadrature f F (fun a => -f a) (fun a _ => hf a) (fun a b _ hab => ?_) (K+1)
  · have hv : 1 - t*↑(K+1:ℕ)/x ≤ 0 := by
      push_cast
      exact sub_nonpos.mpr ((one_le_div hx).mpr hK)
    have hf0 : f 0 = 1 := by simp [f,pp]
    have hF0 : F 0 = - (x/(((j:ℝ)+1)*t)) := by simp [F,pp,neg_div]
    have hf1 : f ↑(K+1:ℕ) = 0 := by simp only [f,pp,max_eq_left hv,zero_pow hj.ne']
    have hF1 : F ↑(K+1:ℕ) = 0 := by unfold F pp; rw [max_eq_left hv]; simp
    rw [sum_Icc_succ_top (by omega : 1 ≤ K+1),hf1,hF1,hF0,hf0,add_zero] at h
    change |(∑ k ∈ Icc 1 K, f k) - x/(((j:ℝ)+1)*t)| ≤ _
    simpa using le_trans h (by norm_num : - (0:ℝ) - -1 ≤ 2)
  · have he : f b ≤ f a := by
      unfold f pp
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
        (sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab ht.le) hx.le) _)) _
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith

def raw (K : ℕ) (t : ℝ) (j : ℕ) (x : ℝ) := ∑ k ∈ Icc 1 K, pp j (1-t*k/x)

lemma raw_deriv (K : ℕ) (t : ℝ) (j : ℕ) (hj : 0 < j) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (raw K t (j+1)) (((j:ℝ)+1)/x * (raw K t j x - raw K t (j+1) x)) x := by
  unfold raw
  rw [← sum_sub_distrib,mul_sum]
  refine HasDerivAt.fun_sum (A:=fun (k : ℕ) x => pp (j+1) (1-t*k/x)) ?_
  intro k _
  have hd := ((hasDerivAt_const x (t*(k:ℝ))).div (hasDerivAt_id' x) hx.ne').const_sub 1
  have hh := (pp_deriv j hj _).comp x hd
  convert hh using 1
  · rfl
  simp only [Pi.div_apply]
  by_cases h : 1 - t*k/x ≤ 0
  · simp [pp,max_eq_left h,zero_pow hj.ne']
  · simp only [pp,max_eq_right (le_of_not_ge h),pow_succ]
    field_simp
    ring

end
end WangSieve.Block

end SourcePowerQuad

/- JetRemainder -/
section SourceJetRemainder

namespace WangSieve.Block
open Finset
noncomputable section

def errorTerm (K : ℕ) (t : ℝ) (j : ℕ) (x : ℝ) := raw K t j x - x/(((j:ℝ)+1)*t)

lemma error_deriv (K : ℕ) {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : 0 < j) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (errorTerm K t (j+1))
      (((j:ℝ)+1)/x * (errorTerm K t j x - errorTerm K t (j+1) x)) x := by
  have hd := (raw_deriv K t j hj hx).sub ((hasDerivAt_id' x).div_const ((((j+1:ℕ):ℝ)+1)*t))
  convert hd using 1
  · rfl
  unfold errorTerm
  push_cast
  field_simp
  ring

def jet (K : ℕ) (t : ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,j,p,x => errorTerm K t j x / x^(p+1)
  | n+1,j,p,x => (j:ℝ)*jet K t n (j-1) (p+1) x - ((j:ℝ)+p+1)*jet K t n j (p+1) x

set_option maxHeartbeats 500000 in
lemma jet_deriv (K : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (n j p : ℕ)
    (hj : n+1 < j) :
    HasDerivAt (jet K t n j p) (jet K t (n+1) j p x) x := by
  induction n generalizing j p with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hd := (error_deriv K ht j (by omega) hx).div
      ((hasDerivAt_id' x).fun_pow (p+1)) (by positivity)
    convert hd using 1
    · rfl
    simp only [jet,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    field_simp
    ring
  | succ n ih =>
    have hd := ((ih (j-1) (p+1) (by omega)).const_mul (j:ℝ)).sub
      ((ih j (p+1) (by omega)).const_mul ((j:ℝ)+p+1))
    exact hd

lemma jet_le (K : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 1 ≤ x) (hK : x ≤ t*(K+1))
    (n j p : ℕ) (hj : n < j) (hj' : j ≤ 5) (hp : n+p ≤ 4) :
    |jet K t n j p x| ≤ 2 * 15^n := by
  induction n generalizing j p with
  | zero =>
    rw [jet,abs_div,abs_of_pos (by positivity : 0 < x^(p+1)),pow_zero,mul_one]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hx)).trans
      (pp_quad j K hj ht (zero_lt_one.trans_le hx) hK)
  | succ n ih =>
    rw [jet]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ j),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ j+p+1)]
    have hj5 : (j:ℝ) ≤ 5 := by exact_mod_cast hj'
    have hp4 : (p:ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    have h10 : (j:ℝ)+p+1 ≤ 10 := by linarith
    refine le_trans (add_le_add
      (mul_le_mul hj5 (ih (j-1) (p+1) (by omega) (by omega) (by omega)) (abs_nonneg _) (by norm_num))
      (mul_le_mul h10 (ih j (p+1) (by omega) hj' (by omega)) (abs_nonneg _) (by norm_num))) ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

end
end WangSieve.Block

end SourceJetRemainder

/- WindowRemainder -/
section SourceWindowRemainder

namespace WangSieve.Block
open Finset Filter
noncomputable section

def z (x : ℝ) := if x ≤ 1 then 0 else 1-x⁻¹

lemma z_nonneg (x : ℝ) : 0 ≤ z x := by
  unfold z
  split_ifs with h
  · exact le_rfl
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_not_ge h))

lemma z_le (x : ℝ) : z x ≤ 1 := by
  unfold z
  split_ifs with h
  · norm_num
  · have : 0 < x := by linarith
    exact sub_le_self _ (by positivity)

lemma z_mono : Monotone z := by
  intro a b hab
  by_cases h : a ≤ 1
  · rw [z,ite_eq_left h]; exact z_nonneg _
  have ha : 0 < a := by linarith
  rw [z,z,ite_eq_right h,ite_eq_right (by linarith : ¬ b ≤ 1)]
  exact sub_le_sub_left (inv_anti₀ ha hab) _

lemma block_z (x : ℝ) : blockW x = (z x)^5 + (z x)^7 - 2*(z x)^6 := by
  unfold blockW z
  split_ifs with h h'
  · rw [show x = 1 from le_antisymm h' h]; norm_num
  · ring
  · norm_num
  · linarith

def cost (x : ℝ) := (z x)^5 + (z x)^7 + 2*(z x)^6

lemma bw_cost {a b : ℝ} (hab : a ≤ b) : |blockW b-blockW a| ≤ cost b-cost a := by
  have h (n : ℕ) := pow_le_pow_left₀ (z_nonneg a) (z_mono hab) n
  rw [block_z,block_z,cost,cost,abs_le]
  constructor <;> linarith only [h 5,h 6,h 7]

lemma cost_le (x : ℝ) : cost x ≤ 4 := by
  have h (n : ℕ) := pow_le_one₀ (z_nonneg x) (z_le x) (n:=n)
  unfold cost
  linarith only [h 5,h 6,h 7]

lemma z_prim (x : ℝ) :
    HasDerivAt (fun t => (z t)^6 / 6) (blockW x) x := by
  by_cases hx : x < 1
  · rw [blockW,ite_eq_right (not_le.mpr hx)]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [z,le_of_lt ht]
  have hx1 := le_of_not_gt hx
  have hx0 := zero_lt_one.trans_le hx1
  have hd := ((hasDerivAt_id' x).inv hx0.ne').const_sub 1
  have hh := ((pp_deriv 5 (by decide) _).comp x hd).div_const 6
  rw [blockW,ite_eq_left hx1]
  have h0 := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx1)
  simp only [pp,Pi.inv_apply,max_eq_right h0] at hh
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t => pp 6 (1-t⁻¹)/6) ?_ ?_
  · convert hh using 1
    norm_num
    field_simp; ring
  · filter_upwards [lt_mem_nhds hx0] with t ht
    unfold z pp
    by_cases h : t ≤ 1
    · rw [ite_eq_left h,max_eq_left (sub_nonpos.mpr (one_le_inv₀ ht |>.mpr h))]
    · rw [ite_eq_right h,max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_not_ge h)))]

lemma window_quad {s : ℝ} (hs : 0 < s) (K : ℕ) :
    |(∑ k ∈ Icc 1 K, blockW (s*k)) - (z (s*K))^6/(6*s)| ≤ 4 := by
  have h := quadrature (fun x => blockW (s*x)) (fun x => (z (s*x))^6 / 6 / s)
    (fun x => cost (s*x)) (fun x _ => ?_)
    (fun _ _ _ hab => bw_cost (mul_le_mul_of_nonneg_left hab hs.le)) K
  · have hz : z 0 = 0 := by simp [z]
    have hc : cost 0 = 0 := by norm_num [cost,hz]
    simp only [mul_zero,hz,hc,zero_pow (by decide : 6 ≠ 0),zero_div,sub_zero] at h
    rw [div_div] at h
    exact h.trans (cost_le _)
  · have he := ((z_prim (s*x)).comp x ((hasDerivAt_id' x).const_mul s)).div_const s
    simpa [Function.comp_def,hs.ne'] using he

lemma z_error {x : ℝ} (hx : 0 < x) : 1 - z x ^ 6 ≤ 6*x⁻¹ := by
  have he : 1 - z x ≤ x⁻¹ := by
    unfold z
    split_ifs with h
    · rw [sub_zero]; exact (one_le_inv₀ hx).mpr h
    · linarith
  have hp (n : ℕ) : 1 - z x ^ n ≤ (n:ℝ)*x⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : z x ^ n ≤ 1 := pow_le_one₀ (z_nonneg _) (z_le _)
      have hh := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (z_le x))
      rw [pow_succ,Nat.cast_succ]
      linarith
  simpa using hp 6

lemma window_error {s : ℝ} {K : ℕ} (hs : 0 < s) (hk : 0 < K) (hsk : 1 ≤ 2*s^2*K) :
    |(∑ k ∈ Icc 1 K, blockW (s*k)) - 1/(6*s)| ≤ 6 := by
  have h := window_quad hs K
  have hx : 0 < s*(K:ℝ) := by positivity
  have hh := z_error hx
  have he : 6*(s*(K:ℝ))⁻¹ ≤ 2*(6*s) := by
    rw [← div_eq_mul_inv,div_le_iff₀ hx]
    linarith
  have hu : 1/(6*s) - (z (s*K))^6/(6*s) ≤ 2 := by
    rw [← sub_div,div_le_iff₀ (by positivity)]
    exact hh.trans he
  have hl : (z (s*K))^6/(6*s) ≤ 1/(6*s) :=
    div_le_div_of_nonneg_right (pow_le_one₀ (z_nonneg _) (z_le _)) (by positivity)
  rw [abs_le] at h ⊢
  constructor <;> linarith

end
end WangSieve.Block

end SourceWindowRemainder

/- BlockIdentity -/
section SourceBlockIdentity

namespace WangSieve.Block
open Finset Filter
noncomputable section

lemma block_entry {x R U m k : ℝ} (hx : 0 < x) (hr : 0 < R) (hu : 0 < U)
    (hm : 0 < m) (hk : 0 < k) :
    U*x/(m*k)^2*blockW (U*x/(R*m*k)) =
      (R^2/U)*pp 5 (1-(R*m/U)*k/x) / x := by
  have he : 1 - (R*m/U)*k/x = 1 - (U*x/(R*m*k))⁻¹ := by field_simp
  rw [he,pp,blockW]
  have ha : 0 < U*x/(R*m*k) := by positivity
  split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))]
    field_simp
  · rw [max_eq_left (sub_nonpos.mpr ((one_le_inv₀ ha).mpr (le_of_not_ge h)))]
    simp

def remainder (K : ℕ) (s : ℝ) := (∑ k ∈ Icc 1 K, blockW (s*k)) - 1/(6*s)

lemma block_identity {x R U : ℝ} {m P : ℕ} (hx : 0 < x) (hr : 0 < R) (hu : 0 < U) (hm : 0 < m) :
    blockDiff R P m (U*x) = (R^2/U)*jet (P/m) (R*m/U) 0 5 0 x - remainder (P/m) (m/R) := by
  rw [blockDiff,sum_sub_distrib]
  have he : (∑ k ∈ Icc 1 (P/m), U*x/((m:ℝ)*k)^2*blockW (U*x/(R*m*k))) =
      R^2/U * raw (P/m) (R*m/U) 5 x / x := by
    rw [raw,mul_sum,sum_div]
    exact sum_congr rfl fun k hk => block_entry hx hr hu (by positivity)
      (Nat.cast_pos.mpr (mem_Icc.mp hk).1)
  rw [he, remainder, jet, errorTerm]
  simp only [div_mul_eq_mul_div,Nat.cast_ofNat]
  field_simp
  ring

lemma scales {R U : ℝ} {m P : ℕ} (hr : 1 ≤ R) (hu : 0 < U)
    (hp : R^2 ≤ P) (hp' : 16*U ≤ R*P) (hm : 1 ≤ m) (hm' : m ≤ P) :
    1 ≤ 2*((m:ℝ)/R)^2*↑(P/m) ∧ (16:ℝ) ≤ R*m/U*(↑(P/m)+1) := by
  have hr0 := zero_lt_one.trans_le hr
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : (P:ℝ) < (m:ℝ)*(↑(P/m)+1) := by
    have hd : P < (P/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    rw [mul_comm] at hd
    exact_mod_cast hd
  have hk : (1:ℝ) ≤ ↑(P/m) := by exact_mod_cast (Nat.one_le_div_iff hm |>.mpr hm')
  constructor
  · have hc : (P:ℝ) ≤ 2*m*↑(P/m) := by nlinarith
    have hh' := mul_le_mul_of_nonneg_right hm1 (show (0:ℝ) ≤ m*↑(P/m) by positivity)
    field_simp
    nlinarith only [hp,hc,hh']
  · rw [div_mul_eq_mul_div,le_div_iff₀ hu]
    exact hp'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh.le hr0.le)

end
end WangSieve.Block

end SourceBlockIdentity

/- SmoothBlock -/
section SourceSmoothBlock

namespace WangSieve
open Block Filter

theorem smooth_block_estimate : SmoothBlockEstimate := by
  refine ⟨101250,by norm_num,?_⟩
  intro R U P m hr hu hu' hp hp' hm hm'
  have hr0 := zero_lt_one.trans_le hr
  let t : ℝ := R*m/U
  let B := R^2/U
  let K := P/m
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < B := by unfold B; positivity
  have hb16 : 1 ≤ 16*B := by unfold B; rw [← mul_div_assoc,le_div_iff₀ hu,one_mul]; exact hu'
  have hk : 1 ≤ K := (Nat.one_le_div_iff hm).mpr hm'
  obtain ⟨hs,hs'⟩ := scales hr hu hp hp' hm hm'
  have he : |remainder K (m/R)| ≤ 6 := window_error (by positivity) hk hs
  let F (n : ℕ) (x : ℝ) := B * jet K t n 5 0 x
  refine ⟨F 1,F 2,F 3,F 4,?_⟩
  intro x hx hx'
  have hx0 := zero_lt_one.trans_le hx
  have hjet (n : ℕ) (hn : n < 4) : HasDerivAt (F n) (F (n+1) x) x :=
    (jet_deriv K ht hx0 n 5 0 (by omega)).const_mul B
  have hbound (n : ℕ) (hn : n ≤ 4) : |F n x| ≤ 101250 * B := by
    have hpow : (15:ℝ)^n ≤ 15^4 := pow_le_pow_right₀ (by norm_num) hn
    have hj := jet_le K ht hx (hx'.trans hs') n 5 0 (by omega) le_rfl (by omega)
    rw [show F n x = B * jet K t n 5 0 x from rfl,abs_mul,abs_of_pos hb,mul_comm]
    exact mul_le_mul_of_nonneg_right (hj.trans (by linarith only [hpow])) hb.le
  refine ⟨?_,hjet 1 (by decide),hjet 2 (by decide),hjet 3 (by decide),?_,
    hbound 1 (by decide),hbound 2 (by decide),hbound 3 (by decide),hbound 4 le_rfl⟩
  · refine ((hjet 0 (by decide)).sub_const (remainder K (m/R))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx0] with y hy
    exact block_identity hy hr0 hu hm
  · change |blockDiff R P m (U*x)| ≤ _
    rw [block_identity hx0 hr0 hu hm]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hb]
    have hj : |jet K t 0 5 0 x| ≤ 2 := by
      simpa using jet_le K ht hx (hx'.trans hs') 0 5 0 (by decide) le_rfl (by decide)
    change B * |jet K t 0 5 0 x| + |remainder K (m/R)| ≤ 101250 * B
    linarith only [he,hb16,mul_le_mul_of_nonneg_left hj hb.le]

end WangSieve

end SourceSmoothBlock
