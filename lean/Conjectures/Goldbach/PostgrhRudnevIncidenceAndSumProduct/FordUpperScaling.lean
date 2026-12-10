import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Ford

namespace Conjectures.Goldbach.Ford

open Finset Filter

private noncomputable def halfInterval (t : ℝ) : Finset ℕ := by
  classical
  exact (Icc 0 ⌊2*t⌋₊).filter (fun u => t < u ∧ (u : ℝ) ≤ 2*t)

private theorem mem_halfInterval {t : ℝ} {u : ℕ} :
    u ∈ halfInterval t ↔ t < u ∧ (u : ℝ) ≤ 2*t := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor h.2⟩, h⟩

/-- Squarefree products whose two factors belong to specified half-open intervals. -/
noncomputable def squarefreeRect (t s : ℝ) : Finset ℕ := by
  classical
  exact (((halfInterval t) ×ˢ (halfInterval s)).image (fun uv => uv.1 * uv.2)).filter Squarefree

theorem mem_squarefreeRect {t s : ℝ} {n : ℕ} :
    n ∈ squarefreeRect t s ↔ Squarefree n ∧ ∃ u v : ℕ,
      n = u*v ∧ t < u ∧ (u : ℝ) ≤ 2*t ∧ s < v ∧ (v : ℝ) ≤ 2*s := by
  classical
  constructor
  · intro h
    obtain ⟨hp,hn⟩ := mem_filter.mp h
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact ⟨hn, u, v, rfl, (mem_halfInterval.mp hu).1,
      (mem_halfInterval.mp hu).2, mem_halfInterval.mp hv⟩
  · rintro ⟨hn,u,v,rfl,hu,hu',hv,hv'⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(u,v), mem_product.mpr
      ⟨mem_halfInterval.mpr ⟨hu,hu'⟩, mem_halfInterval.mpr ⟨hv,hv'⟩⟩, rfl⟩, hn⟩

def SquarefreeRectEstimate : Prop :=
  ∃ C T : ℝ, 0 < C ∧ ∀ t s : ℝ, T ≤ t → T ≤ s →
    ((squarefreeRect t s).card : ℝ) ≤ C*t*s*(1/logWeight t + 1/logWeight s)

private noncomputable def strip (t : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact (((halfInterval t) ×ˢ (Icc 0 m)).image (fun uv => uv.1 * uv.2)).filter Squarefree

private theorem mem_strip {t : ℝ} {m n : ℕ} :
    n ∈ strip t m ↔ Squarefree n ∧ ∃ u v : ℕ,
      n = u*v ∧ t < u ∧ (u : ℝ) ≤ 2*t ∧ v ≤ m := by
  classical
  constructor
  · intro h
    obtain ⟨hp,hn⟩ := mem_filter.mp h
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact ⟨hn, u, v, rfl, (mem_halfInterval.mp hu).1,
      (mem_halfInterval.mp hu).2, (mem_Icc.mp hv).2⟩
  · rintro ⟨hn,u,v,rfl,hu,hu',hv⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(u,v), mem_product.mpr
      ⟨mem_halfInterval.mpr ⟨hu,hu'⟩, mem_Icc.mpr ⟨Nat.zero_le _, hv⟩⟩, rfl⟩, hn⟩

private theorem strip_trivial {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ((strip t m).card : ℝ) ≤ 2*t*m := by
  have hsub : strip t m ⊆ Icc 1 ⌊2*t*m⌋₊ := by
    intro n hn
    obtain ⟨hs,u,v,rfl,_,hu,hv⟩ := mem_strip.mp hn
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_floor ?_⟩
    push_cast
    exact mul_le_mul hu (by exact_mod_cast hv) (Nat.cast_nonneg _) (by positivity)
  have h := card_le_card hsub
  simp at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

private theorem strip_step (t : ℝ) (m : ℕ) :
    ((strip t m).card : ℝ) ≤ (strip t (m/2)).card + ((squarefreeRect t (m/2)).card : ℝ) := by
  have hsub : strip t m ⊆ strip t (m/2) ∪ squarefreeRect t (m/2) := by
    intro n hn
    obtain ⟨hs,u,v,rfl,hu,hu',hv⟩ := mem_strip.mp hn
    by_cases h : v ≤ m / 2
    · exact mem_union_left _ (mem_strip.mpr ⟨hs,u,v,rfl,hu,hu',h⟩)
    · have hv' : m < 2*v := by omega
      have hr : (m : ℝ) < 2*v := by exact_mod_cast hv'
      exact mem_union_right _ (mem_squarefreeRect.mpr ⟨hs,u,v,rfl,hu,hu',by linarith,
        by linarith [show (v : ℝ) ≤ m by exact_mod_cast hv]⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

private theorem strip_bound {C T t S W A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hrect : ∀ t s : ℝ, T ≤ t → T ≤ s →
      ((squarefreeRect t s).card : ℝ) ≤ C*t*s*(1/logWeight t + 1/logWeight s))
    (hS : 16 ≤ S) (hTS : T ≤ S) (htS : S ≤ t) (hW : 0 < W)
    (hwt : ∀ z ≥ S, W ≤ A*logWeight z) (m : ℕ) :
    ((strip t m).card : ℝ) ≤ (2*A*C*t/W)*m + 4*t*S := by
  have ht : 0 < t := by linarith
  have coeff : 0 ≤ 2*A*C*t/W := by positivity
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : (m : ℝ) ≤ 2*S
    · have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t)
      linarith [strip_trivial ht.le m, mul_nonneg coeff (Nat.cast_nonneg m)]
    have hm : 0 < m := by exact_mod_cast (show 0 < (m : ℝ) by linarith)
    have hs : S ≤ (m : ℝ)/2 := by linarith
    have point (z : ℝ) (hz : S ≤ z) : 1/logWeight z ≤ A/W := by
      rw [div_le_div_iff₀ (logWeight_pos (hS.trans hz)) hW]
      simpa using hwt z hz
    have hr := hrect t (m/2) (hTS.trans htS) (hTS.trans hs)
    have hsum := add_le_add (point t htS) (point _ hs)
    have hrec := ih (m/2) (Nat.div_lt_self hm (by decide))
    have hmdiv : ((m/2 : ℕ) : ℝ) ≤ (m:ℝ)/2 := by
      apply (le_div_iff₀ (by norm_num)).mpr
      exact_mod_cast Nat.div_mul_le_self m 2
    have hsize := mul_le_mul_of_nonneg_left hmdiv coeff
    have hrect' := hr.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have hid : C*t*((m:ℝ)/2)*(A/W + A/W) = (2*A*C*t/W)*((m:ℝ)/2) := by ring
    rw [hid] at hrect'
    linarith [strip_step t m]


private theorem exponent_range : 0 ≤ fordExponent ∧ fordExponent ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hll := Real.log_le_log (by norm_num : 0 < (1 : ℝ)/2) hh
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hll
  constructor
  · unfold fordExponent
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hl).mpr
    linarith [Real.log_le_sub_one_of_pos hl]
  · unfold fordExponent
    have : 0 ≤ (1 + Real.log (Real.log 2)) / Real.log 2 :=
      div_nonneg (by linarith [Real.log_two_lt_d9]) hl.le
    linarith

private theorem two_le_log {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^4)
    (show (2 : ℝ)^4 ≤ x by norm_num; exact hx)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem logWeight_sq_bound {x : ℝ} (hx : 16 ≤ x) :
    logWeight (x^2) ≤ 8 * logWeight x := by
  have hl := two_le_log hx
  have hll := Real.log_le_log (by norm_num : (0:ℝ) < 2) hl
  have ha : (2:ℝ)^fordExponent ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) exponent_range.2
  have hb : (2:ℝ)^((3:ℝ)/2) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hll' : 0 < Real.log (Real.log x) := hlog2.trans_le hll
  unfold logWeight
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num) (by linarith),
    Real.log_mul (by norm_num) (by linarith : Real.log x ≠ 0)]
  have hb' := Real.rpow_le_rpow (add_nonneg hlog2.le hll'.le)
    (show Real.log 2 + Real.log (Real.log x) ≤ 2 * Real.log (Real.log x) by linarith)
    (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by norm_num) hll'.le] at hb'
  calc
    _ ≤ (2*Real.log x^fordExponent) * (4*Real.log (Real.log x)^((3:ℝ)/2)) := by
      gcongr
      exact hb'.trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hll'.le _))
    _ = _ := by ring

private theorem logWeight_le_log_cube {x : ℝ} (hx : 16 ≤ x) :
    logWeight x ≤ (Real.log x)^3 := by
  have hl := two_le_log hx
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have ha : Real.log x^fordExponent ≤ Real.log x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Real.log x by linarith) exponent_range.2
  have hb : Real.log (Real.log x)^((3:ℝ)/2) ≤ (Real.log x)^2 := by
    calc
      _ ≤ (Real.log x)^((3:ℝ)/2) := Real.rpow_le_rpow hll
        (by linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith)]) (by norm_num)
      _ ≤ (Real.log x)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_two _
  calc
    logWeight x ≤ Real.log x * (Real.log x)^2 :=
      mul_le_mul ha hb (Real.rpow_nonneg hll _) (by linarith)
    _ = _ := by ring

private theorem scale_threshold (T : ℝ) :
    ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      16 ≤ (y:ℝ) ∧ max 16 T ≤ Real.sqrt y ∧ (logWeight y + 1)^3 ≤ Real.sqrt y := by
  have ho := (isLittleO_log_rpow_rpow_atTop 9 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨R,hR⟩ := eventually_atTop.mp ho
  let M := max 16 T
  refine ⟨⌈max 16 (max R (M^2))⌉₊, ?_⟩
  intro y hy
  have hY : max 16 (max R (M^2)) ≤ (y:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hy)
  have hy' := (le_max_left _ _).trans hY
  have hR' := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hM := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  refine ⟨hy', ?_, ?_⟩
  · change M ≤ Real.sqrt y
    rw [← Real.sqrt_sq (show 0 ≤ M by dsimp [M]; linarith [le_max_left (16:ℝ) T])]
    exact Real.sqrt_le_sqrt hM
  have hl := two_le_log hy'
  have h := hR (y:ℝ) hR'
  change ‖Real.log (y:ℝ)^(9:ℝ)‖ ≤ (1/8) * ‖(y:ℝ)^((1:ℝ)/2)‖ at h
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  norm_cast at h
  have hc : 1 ≤ (Real.log (y:ℝ))^3 := one_le_pow₀ (by linarith)
  have h1 : logWeight y + 1 ≤ 2*(Real.log (y:ℝ))^3 := by
    linarith [logWeight_le_log_cube hy']
  have hp := pow_le_pow_left₀ (by linarith [logWeight_pos hy']) h1 3
  nlinarith only [h,hp]


private theorem squarefreeWindow_strip {y b f : ℕ} (hy : 0 < y) (hb : 0 < b) (hf : 0 < f) :
    squarefreeWindow (4*y^2/b^2) y f ⊆
      strip ((y:ℝ)/f) ⌊4*(y:ℝ)*f/(b:ℝ)^2⌋₊ := by
  classical
  intro n hn
  obtain ⟨hn',hs,e,⟨v,rfl⟩,he,he'⟩ := mem_filter.mp hn
  obtain ⟨_, hnX⟩ := mem_Icc.mp hn'
  have hsize := (Nat.le_div_iff_mul_le (pow_pos hb 2)).mp hnX
  have hprod : y*(v*b^2) ≤ y*(4*y*f) := calc
    _ ≤ (f*e)*(v*b^2) := Nat.mul_le_mul_right _ he.le
    _ = f*((e*v)*b^2) := by ring
    _ ≤ f*(4*y^2) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring
  have hv := Nat.le_of_mul_le_mul_left hprod hy
  have hfr : 0 < (f:ℝ) := by exact_mod_cast hf
  refine mem_strip.mpr ⟨hs,e,v,rfl,(div_lt_iff₀ hfr).mpr ?_,?_, Nat.le_floor ?_⟩
  · exact_mod_cast (show y < e*f by simpa [Nat.mul_comm] using he)
  · rw [← mul_div_assoc, le_div_iff₀ hfr]
    exact_mod_cast (show e*f ≤ 2*y by simpa [Nat.mul_comm] using he')
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hv

private theorem squarefreeWindow_from_rect {C T : ℝ} (hC : 0 < C)
    (hrect : ∀ t s : ℝ, T ≤ t → T ≤ s →
      ((squarefreeRect t s).card : ℝ) ≤ C*t*s*(1/logWeight t + 1/logWeight s))
    {y B b f : ℕ} (hy : 16 ≤ (y:ℝ)) (hS : max 16 T ≤ Real.sqrt y)
    (hB : 0 < B) (hwB : logWeight y ≤ B) (hBS : (B:ℝ)^3 ≤ Real.sqrt y)
    (hb : b ∈ Icc 1 B) (hf : f ∈ (b^2).divisors) :
    ((squarefreeWindow (4*y^2/b^2) y f).card : ℝ) ≤
      ((64*C+4)*(y:ℝ)^2 / logWeight y) / (b:ℝ)^2 := by
  let S := Real.sqrt (y:ℝ)
  let W := logWeight y
  let t := (y:ℝ)/f
  let V := 4*(y:ℝ)*f/(b:ℝ)^2
  have hS16 : 16 ≤ S := (le_max_left _ _).trans hS
  have hST : T ≤ S := (le_max_right _ _).trans hS
  have hSpos : 0 < S := by linarith
  have hSS : S^2 = (y:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hW : 0 < W := logWeight_pos hy
  have hypos : 0 < y := by exact_mod_cast (show 0 < (y:ℝ) by linarith)
  obtain ⟨hb0,hbB⟩ := mem_Icc.mp hb
  have hf0 := Nat.pos_of_mem_divisors hf
  have hfr : 0 < (f:ℝ) := by exact_mod_cast hf0
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb0
  have hB₁ : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hbsq : (b:ℝ)^2 ≤ (B:ℝ)^2 := by gcongr
  have hfsmall : (f:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.le_of_dvd (pow_pos hb0 2) (Nat.dvd_of_mem_divisors hf)
  have hBsq : (B:ℝ)^2 ≤ S := by
    have h₁ := mul_le_mul_of_nonneg_left hB₁ (sq_nonneg (B:ℝ))
    nlinarith only [h₁,hBS]
  have htS : S ≤ t := by
    apply (le_div_iff₀ hfr).mpr
    calc
      _ ≤ S*S := mul_le_mul_of_nonneg_left (hfsmall.trans (hbsq.trans hBsq)) hSpos.le
      _ = _ := by nlinarith only [hSS]
  have htpos : 0 < t := hSpos.trans_le htS
  have hwb : W*(b:ℝ)^2 ≤ S := calc
    _ ≤ (B:ℝ)*(B:ℝ)^2 := mul_le_mul hwB hbsq (sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ S := by nlinarith only [hBS]
  have hwt (z : ℝ) (hz : S ≤ z) : W ≤ 8*logWeight z := calc
    W = logWeight (S^2) := by rw [hSS]
    _ ≤ 8*logWeight S := logWeight_sq_bound hS16
    _ ≤ 8*logWeight z := by gcongr; exact logWeight_mono hS16 hz
  have hs := strip_bound hC (by norm_num : (0:ℝ) < 8) hrect hS16 hST htS hW hwt ⌊V⌋₊
  have cover := card_le_card (squarefreeWindow_strip hypos hb0 hf0)
  have hsmall : t ≤ (y:ℝ) := by
    apply (div_le_iff₀ hfr).mpr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hf0)
  have hsq : 4*t*S ≤ (4*(y:ℝ)^2 / W)/(b:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), le_div_iff₀ hW]
    calc
      (4*t*S*(b:ℝ)^2)*W = 4*t*S*(W*(b:ℝ)^2) := by ring
      _ ≤ 4*(y:ℝ)*S*S := by gcongr
      _ = 4*(y:ℝ)^2 := by rw [show 4*(y:ℝ)*S*S = 4*(y:ℝ)*S^2 by ring, hSS]; ring
  have hVpos : 0 ≤ V := by dsimp [V]; positivity
  have hfloor := mul_le_mul_of_nonneg_left (Nat.floor_le hVpos)
    (by positivity : 0 ≤ 2*(8:ℝ)*C*t/W)
  calc
    _ ≤ ((strip t ⌊V⌋₊).card : ℝ) := Nat.cast_le.mpr cover
    _ ≤ _ := hs
    _ ≤ (2*8*C*t/W)*V + (4*(y:ℝ)^2 / W)/(b:ℝ)^2 := add_le_add hfloor hsq
    _ = _ := by
      unfold t V W
      field_simp
      ring

/-- Transfer a single uniform rectangle estimate to the full diagonal divisor count. -/
theorem divisorDiagonal_upper_of_squarefreeRect (h : SquarefreeRectEstimate) :
    ∃ b : ℝ, 0 < b ∧ ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      ((divisorInterval (4*y^2) y).card : ℝ) ≤ b*(y:ℝ)^2 / logWeight y := by
  obtain ⟨C,T,hC,hrect⟩ := h
  obtain ⟨Y,hY⟩ := scale_threshold T
  refine ⟨8*(64*C+4)+4, by positivity, Y, ?_⟩
  intro y hy
  obtain ⟨hy16,hS,hscale⟩ := hY y hy
  let W := logWeight y
  let B := ⌈W⌉₊
  let K := (64*C+4)*(y:ℝ)^2 / W
  have hW : 0 < W := logWeight_pos hy16
  have hwB : W ≤ (B:ℝ) := Nat.le_ceil W
  have hB : 0 < B := by exact_mod_cast hW.trans_le hwB
  have hBS : (B:ℝ)^3 ≤ Real.sqrt y :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hW.le).le 3).trans hscale
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbnd (b : ℕ) (hb : b ∈ Icc 1 B) (f : ℕ) (hf : f ∈ (b^2).divisors) :=
    squarefreeWindow_from_rect hC hrect hy16 hS hB hwB hBS hb hf
  have hsum : (∑ b ∈ Icc 1 B, ∑ f ∈ (b^2).divisors,
      ((squarefreeWindow (4*y^2/b^2) y f).card : ℝ)) ≤ K*8 := calc
    _ ≤ ∑ b ∈ Icc 1 B, ∑ _f ∈ (b^2).divisors, K/(b:ℝ)^2 :=
      sum_le_sum (fun b hb => sum_le_sum (hbnd b hb))
    _ = K * ∑ b ∈ Icc 1 B, ((b^2).divisors.card:ℝ)/(b:ℝ)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      simp
      ring
    _ ≤ K*8 := mul_le_mul_of_nonneg_left (sum_square_divisor_weights _) hK
  have htail : (4*(y:ℝ)^2)/(B:ℝ) ≤ (4*(y:ℝ)^2)/W :=
    div_le_div_of_nonneg_left (by positivity) hW hwB
  have hdiv := divisorInterval_squarefree_upper (4*y^2) y B hB
  push_cast at hdiv
  calc
    _ ≤ _ := hdiv
    _ ≤ K*8 + (4*(y:ℝ)^2)/W := add_le_add hsum htail
    _ = _ := by dsimp [K,W]; ring

end Conjectures.Goldbach.Ford