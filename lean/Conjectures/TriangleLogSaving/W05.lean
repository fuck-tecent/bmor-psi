import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TriangleW05
open Set Finset
noncomputable section

def mid (k : ℕ) : ℕ := 2^(8*k)
def N (k : ℕ) : ℕ := 2*mid k
def B (k : ℕ) : ℕ := 2^(6*k)
def A (k : ℕ) : ℝ := (2:ℝ)^(4*k)*k
def radius (k : ℕ) (i : Fin k) : ℕ := 2^(5*k+i.val)
def center (k : ℕ) (i : Fin k × Bool) : ℤ :=
  if i.2 then (mid k:ℤ)+8*(radius k i.1:ℤ) else (mid k:ℤ)-7*(radius k i.1:ℤ)
def cell (k : ℕ) (i : Fin k × Bool) : Set ℤ :=
  Set.Icc (center k i-radius k i.1) (center k i+radius k i.1)

def tent (a : ℝ) (r : ℕ) (c x : ℤ) : ℝ :=
  a*max 0 (1-|((x:ℝ)-(c:ℝ))|/r)

def packet (k : ℕ) (i : Fin k × Bool) (x : ℤ) : ℝ :=
  tent (A k) (radius k i.1) (center k i) x

def E (k : ℕ) (x : ℤ) : ℝ := ∑ i : Fin k × Bool, packet k i x
def Z (k : ℕ) (x : ℕ) : ℝ := E k x-E k ((x:ℤ)-1)
def D (k h x : ℕ) : ℝ := E k x-E k ((x:ℤ)-h)

theorem radius_pos (k : ℕ) (i : Fin k) : 0 < radius k i := by unfold radius; positivity
theorem B_pos (k : ℕ) : 0 < B k := by unfold B; positivity
theorem A_nonneg (k : ℕ) : 0 ≤ A k := by unfold A; positivity
theorem A_pos {k : ℕ} (hk : 0 < k) : 0 < A k := by unfold A; positivity

theorem radius_le_B (k : ℕ) (i : Fin k) : radius k i ≤ B k := by
  unfold radius B
  apply pow_le_pow_right' (by norm_num)
  omega

theorem radius_ratio {k : ℕ} {i j : Fin k} (h : i < j) :
    2*radius k i ≤ radius k j := by
  have hh : i.val < j.val := h
  unfold radius
  rw [mul_comm,←pow_succ]
  exact pow_le_pow_right' (by norm_num) (by omega)

theorem radius_cast_ratio {k : ℕ} {i j : Fin k} (h : i < j) :
    (2:ℤ)*radius k i ≤ radius k j := by exact_mod_cast radius_ratio h

theorem radius_even {k : ℕ} (_hk : 0 < k) (i : Fin k) : 2 ∣ radius k i := by
  unfold radius
  exact dvd_pow_self _ (by omega)

theorem radius_ge (k : ℕ) (i : Fin k) : (2:ℝ)^(5*k) ≤ radius k i := by
  have h : (2:ℕ)^(5*k) ≤ 2^(5*k+i.val) := pow_le_pow_right' (by norm_num) (by omega)
  unfold radius
  exact_mod_cast h

theorem slope_le_one (k : ℕ) (i : Fin k) : A k/radius k i ≤ 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (radius_pos k i))).mpr
  rw [one_mul]
  have he : (k:ℝ) ≤ 2^k := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^(4*k) by positivity)
  unfold A
  refine h.trans ?_
  rw [←pow_add,show 4*k+k=5*k by omega]
  exact radius_ge k i

theorem mid_large {k : ℕ} (hk : 3 ≤ k) : 32*B k ≤ mid k := by
  unfold B mid
  rw [show (32:ℕ)=2^5 by norm_num,←pow_add]
  exact pow_le_pow_right' (by norm_num) (by omega)

theorem tent_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (c x : ℤ) : 0 ≤ tent a r c x :=
  mul_nonneg ha (le_max_left _ _)

theorem tent_le {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (c x : ℤ) : tent a r c x ≤ a := by
  unfold tent
  calc
    _ ≤ a*1 := mul_le_mul_of_nonneg_left
      (max_le (by norm_num) (sub_le_self _ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg r)))) ha
    _ = a := mul_one _

theorem tent_nonzero_dist {a : ℝ} {r : ℕ} {c x : ℤ} (hr₀ : 0 < r) (hn : tent a r c x ≠ 0) :
    |x-c| < (r:ℤ) := by
  have hp : 0 < 1-|((x:ℝ)-(c:ℝ))|/r := by
    by_contra h
    exact hn (by unfold tent; rw [max_eq_left (le_of_not_gt h),mul_zero])
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr hr₀
  have hq : |((x:ℝ)-(c:ℝ))| < r := by
    simpa only [one_mul] using (div_lt_iff₀ hr).mp (show |((x:ℝ)-(c:ℝ))|/r < 1 by linarith)
  exact_mod_cast hq


theorem tent_delta_bound {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : 0 < r) (c x y : ℤ) :
    |tent a r c x-tent a r c y| ≤ a*(min 1 (|(x:ℝ)-(y:ℝ)|/r)) := by
  have hrR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hp : |tent a r c x-tent a r c y| ≤ a := by
    exact abs_le.mpr ⟨by linarith [tent_le ha r c y,tent_nonneg ha r c x],
      by linarith [tent_le ha r c x,tent_nonneg ha r c y]⟩
  have hs : |tent a r c x-tent a r c y| ≤ a*(|(x:ℝ)-(y:ℝ)|/r) := by
    unfold tent
    rw [←mul_sub,abs_mul,abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    let u := |(x:ℝ)-(c:ℝ)|/(r:ℝ)
    let v := |(y:ℝ)-(c:ℝ)|/(r:ℝ)
    have hU : |u-v| ≤ |(x:ℝ)-(y:ℝ)|/r := by
      unfold u v
      rw [←sub_div,abs_div,abs_of_pos hrR]
      apply div_le_div_of_nonneg_right _ hrR.le
      calc
        _ ≤ |((x:ℝ)-(c:ℝ))-((y:ℝ)-(c:ℝ))| := abs_abs_sub_abs_le_abs_sub _ _
        _ = _ := by congr 1; ring
    change |max 0 (1-u)-max 0 (1-v)| ≤ _
    have hm : |max 0 (1-u)-max 0 (1-v)| ≤ |u-v| := by
      rcases le_total 0 (1-u) with h₁|h₁ <;> rcases le_total 0 (1-v) with h₂|h₂
      · rw [max_eq_right h₁,max_eq_right h₂,show 1-u-(1-v)=v-u by ring,abs_sub_comm]
      · rw [max_eq_right h₁,max_eq_left h₂,sub_zero,abs_of_nonneg h₁,
          abs_of_nonpos (by linarith : u-v≤0)]
        linarith
      · rw [max_eq_left h₁,max_eq_right h₂,zero_sub,abs_neg,abs_of_nonneg h₂,
          abs_of_nonneg (by linarith : 0≤u-v)]
        linarith
      · rw [max_eq_left h₁,max_eq_left h₂,sub_self,abs_zero]
        positivity
    exact hm.trans hU
  rw [mul_min_of_nonneg _ _ ha,mul_one]
  exact le_min hp hs

theorem packet_nonneg (k : ℕ) (i : Fin k × Bool) (x : ℤ) :
    0 ≤ packet k i x := tent_nonneg (A_nonneg k) _ _ _

theorem packet_le (k : ℕ) (i : Fin k × Bool) (x : ℤ) :
    packet k i x ≤ A k := tent_le (A_nonneg k) _ _ _

theorem packet_nonzero_cell {k : ℕ} {i : Fin k × Bool} {x : ℤ}
    (h : packet k i x ≠ 0) : x ∈ cell k i := by
  have hh := abs_lt.mp (tent_nonzero_dist (radius_pos k i.1) h)
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem packet_step_cell {k : ℕ} {i : Fin k × Bool} {x : ℤ}
    (h : packet k i (x-1) ≠ 0) : x ∈ cell k i := by
  have hh := abs_lt.mp (tent_nonzero_dist (radius_pos k i.1) h)
  exact ⟨by omega,by omega⟩

theorem cell_left {k : ℕ} {i : Fin k} {x : ℤ} (h : x ∈ cell k (i,false)) :
    (mid k:ℤ)-8*(radius k i:ℤ) ≤ x ∧ x ≤ (mid k:ℤ)-6*(radius k i:ℤ) := by
  rcases h with ⟨h₁,h₂⟩
  simp only [center,Bool.false_eq_true,ite_false] at h₁ h₂
  exact ⟨by omega,by omega⟩

theorem cell_right {k : ℕ} {i : Fin k} {x : ℤ} (h : x ∈ cell k (i,true)) :
    (mid k:ℤ)+7*(radius k i:ℤ) ≤ x ∧ x ≤ (mid k:ℤ)+9*(radius k i:ℤ) := by
  rcases h with ⟨h₁,h₂⟩
  simp only [center,ite_true] at h₁ h₂
  exact ⟨by omega,by omega⟩

theorem cell_same {k : ℕ} {i j : Fin k × Bool} {x : ℤ}
    (hi : x ∈ cell k i) (hj : x ∈ cell k j) : i=j := by
  rcases i with ⟨i,bi⟩
  rcases j with ⟨j,bj⟩
  have hi0 : 0 < (radius k i:ℤ) := by exact_mod_cast radius_pos k i
  have hj0 : 0 < (radius k j:ℤ) := by exact_mod_cast radius_pos k j
  cases bi <;> cases bj
  · obtain ⟨hui,hvi⟩ := cell_left hi
    obtain ⟨huj,hvj⟩ := cell_left hj
    have he : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · have hh := radius_cast_ratio h
        omega
      · exact h
      · have hh := radius_cast_ratio h
        omega
    simp [he]
  · obtain ⟨hui,hvi⟩ := cell_left hi
    obtain ⟨huj,hvj⟩ := cell_right hj
    omega
  · obtain ⟨hui,hvi⟩ := cell_right hi
    obtain ⟨huj,hvj⟩ := cell_left hj
    omega
  · obtain ⟨hui,hvi⟩ := cell_right hi
    obtain ⟨huj,hvj⟩ := cell_right hj
    have he : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · have hh := radius_cast_ratio h
        omega
      · exact h
      · have hh := radius_cast_ratio h
        omega
    simp [he]

theorem cell_band {k : ℕ} {i : Fin k × Bool} {x : ℤ} (h : x ∈ cell k i) :
    (mid k:ℤ)-9*(B k:ℤ) ≤ x ∧ x ≤ (mid k:ℤ)+9*(B k:ℤ) := by
  rcases i with ⟨i,b⟩
  have hm : (radius k i:ℤ) ≤ B k := by exact_mod_cast radius_le_B k i
  have hn : 0 ≤ (radius k i:ℤ) := by positivity
  cases b
  · have hh := cell_left h
    omega
  · have hh := cell_right h
    omega

theorem E_nonneg (k : ℕ) (x : ℤ) : 0 ≤ E k x :=
  Finset.sum_nonneg (fun i _ => packet_nonneg k i x)

theorem E_of_cell {k : ℕ} {i : Fin k × Bool} {x : ℤ} (h : x ∈ cell k i) :
    E k x = packet k i x := by
  unfold E
  apply Finset.sum_eq_single i
  · intro j hj hji
    by_contra hN
    exact hji (cell_same (packet_nonzero_cell hN) h)
  · simp

theorem Z_of_cell {k x : ℕ} {i : Fin k × Bool} (h : (x:ℤ) ∈ cell k i) :
    Z k x = packet k i x-packet k i ((x:ℤ)-1) := by
  unfold Z
  rw [E_of_cell h]
  congr 1
  unfold E
  apply Finset.sum_eq_single i
  · intro j hj hji
    by_contra hN
    exact hji (cell_same (packet_step_cell hN) h)
  · simp

theorem E_zero_of_no_cell {k : ℕ} {x : ℤ} (h : ∀ i : Fin k × Bool, x ∉ cell k i) :
    E k x = 0 := by
  unfold E
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hn
  exact h i (packet_nonzero_cell hn)

theorem Z_zero_of_no_cell {k x : ℕ} (h : ∀ i : Fin k × Bool, (x:ℤ) ∉ cell k i) :
    Z k x = 0 := by
  unfold Z
  rw [E_zero_of_no_cell h]
  have he : E k ((x:ℤ)-1)=0 := by
    unfold E
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hn
    exact h i (packet_step_cell hn)
  rw [he,sub_self]

theorem E_le (k : ℕ) (x : ℤ) : E k x ≤ A k := by
  by_cases h : ∃ i : Fin k × Bool, x ∈ cell k i
  · obtain ⟨i,hi⟩ := h
    rw [E_of_cell hi]
    exact packet_le k i x
  · rw [E_zero_of_no_cell (fun i hi => h ⟨i,hi⟩)]
    exact A_nonneg k

theorem E_band {k : ℕ} {x : ℤ} (h : E k x ≠ 0) :
    (mid k:ℤ)-9*(B k:ℤ) ≤ x ∧ x ≤ (mid k:ℤ)+9*(B k:ℤ) := by
  by_contra hh
  exact h (E_zero_of_no_cell (fun i hi => hh (cell_band hi)))

theorem E_out_lo {k : ℕ} (hk : 3 ≤ k) {x : ℤ} (hx : x ≤ 0) : E k x = 0 := by
  by_contra h
  have hb := (E_band h).1
  have hm : (32:ℤ)*B k ≤ mid k := by exact_mod_cast mid_large hk
  have hB : 0 < (B k:ℤ) := by exact_mod_cast B_pos k
  omega

theorem E_out_hi {k : ℕ} (hk : 3 ≤ k) {x : ℤ} (hx : (N k:ℤ) ≤ x) : E k x = 0 := by
  by_contra h
  have hb := (E_band h).2
  have hm : (32:ℤ)*B k ≤ mid k := by exact_mod_cast mid_large hk
  have hB : 0 < (B k:ℤ) := by exact_mod_cast B_pos k
  unfold N at hx
  push_cast at hx
  omega

theorem D_band {k h x : ℕ} (hd : D k h x ≠ 0) :
    (mid k:ℤ)-9*(B k:ℤ) ≤ (x:ℤ) ∧ (x:ℤ) ≤ (mid k:ℤ)+9*(B k:ℤ)+h := by
  by_cases hE : E k x = 0
  · have hh : E k ((x:ℤ)-h) ≠ 0 := by
      intro hh
      exact hd (by unfold D; rw [hE,hh,sub_self])
    have hb := E_band hh
    omega
  · have hb := E_band hE
    omega

theorem Z_abs (k x : ℕ) : |Z k x| ≤ 1 := by
  by_cases h : ∃ i : Fin k × Bool, (x:ℤ)∈cell k i
  · obtain ⟨i,hi⟩ := h
    rw [Z_of_cell hi]
    have hs := tent_delta_bound (A_nonneg k) (radius_pos k i.1) (center k i)
      (x:ℤ) ((x:ℤ)-1)
    unfold packet
    refine hs.trans ?_
    rw [Int.cast_sub,Int.cast_one,sub_sub_cancel,abs_one]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (A_nonneg k)).trans ?_
    rw [mul_one_div]
    exact slope_le_one k i.1
  · rw [Z_zero_of_no_cell (fun i hi => h ⟨i,hi⟩),abs_zero]
    norm_num

theorem Z_support {k : ℕ} (hk : 3 ≤ k) (x : ℕ)
    (hx : x < N k/4 ∨ 3*N k/4 < x) : Z k x = 0 := by
  apply Z_zero_of_no_cell
  intro i hi
  have hh := cell_band hi
  have hm : (32:ℤ)*B k ≤ mid k := by exact_mod_cast mid_large hk
  have hB : 0 < (B k:ℤ) := by exact_mod_cast B_pos k
  unfold N at hx
  omega

end
end TriangleW05

namespace TriangleW05
open Finset
noncomputable section

def dyadic (b : ℝ) (j : ℕ) : ℝ := b*2^j

theorem sum_dyadic (b : ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range j, dyadic b i) = dyadic b j-b := by
  induction j with
  | zero => simp [dyadic]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    unfold dyadic
    rw [pow_succ]
    ring

theorem sum_inverse_dyadic (j : ℕ) :
    (∑ i ∈ Finset.range j, ((2:ℝ)^i)⁻¹) = 2-2*((2:ℝ)^j)⁻¹ := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,mul_inv]
    ring

theorem dyadic_lt {b : ℝ} (hb : 0 < b) {i j : ℕ} (h : i ≤ j) :
    dyadic b i ≤ dyadic b j := by
  unfold dyadic
  have hh : (2:ℕ)^i ≤ 2^j := pow_le_pow_right' (by norm_num) h
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hb.le

theorem sum_min_dyadic {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (k : ℕ) :
    (∑ i ∈ Finset.range k, min (dyadic b i) (h^2/dyadic b i)) ≤ 4*h := by
  let f := fun i : ℕ => min (dyadic b i) (h^2/dyadic b i)
  change (∑ i ∈ Finset.range k, f i) ≤ _
  have hD (i : ℕ) : 0 < dyadic b i := by unfold dyadic; positivity
  by_cases hex : ∃ j < k, h ≤ dyadic b j
  · obtain ⟨r,hr,hr'⟩ := hex
    let hE : ∃ j : ℕ, h ≤ dyadic b j := ⟨r,hr'⟩
    let j := Nat.find hE
    have hjr : j ≤ r := Nat.find_min' hE hr'
    have hj : j ≤ k := by omega
    have hj' : h ≤ dyadic b j := Nat.find_spec hE
    have hprev (i : ℕ) (hi : i < j) : dyadic b i < h :=
      lt_of_not_ge (Nat.find_min hE hi)
    have hs₁ : (∑ i ∈ Finset.range j, f i) ≤ 2*h := by
      have he : (∑ i ∈ Finset.range j, f i) ≤ dyadic b j-b := by
        rw [←sum_dyadic]
        exact Finset.sum_le_sum fun i _ => min_le_left _ _
      rcases Nat.eq_zero_or_pos j with hj0|hj0
      · simp [hj0,hh.le]
      · obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
        have ht := hprev v (by omega)
        have hR : dyadic b j = 2*dyadic b v := by
          rw [hv,dyadic,dyadic,pow_succ]
          ring
        rw [hR] at he
        linarith
    have hs₂ : (∑ i ∈ Finset.range (k-j), f (j+i)) ≤ 2*h := by
      let G := h^2/dyadic b j
      have hG : 0 ≤ G := div_nonneg (sq_nonneg _) (hD j).le
      have hGl : G ≤ h := by
        unfold G
        apply (div_le_iff₀ (hD j)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hj' hh.le]
      calc
        _ ≤ ∑ i ∈ Finset.range (k-j), h^2/dyadic b (j+i) :=
          Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = G*(∑ i ∈ Finset.range (k-j), ((2:ℝ)^i)⁻¹) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          unfold G dyadic
          rw [pow_add]
          ring
        _ ≤ G*2 := by
          rw [sum_inverse_dyadic]
          exact mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr (show 0≤(2:ℝ)^(k-j) by positivity)]) hG
        _ ≤ _ := by linarith
    have he := Finset.sum_range_add f j (k-j)
    rw [Nat.add_sub_of_le hj] at he
    linarith only [he,hs₁,hs₂]
  · rcases Nat.eq_zero_or_pos k with hk|hk
    · simp [hk, hh.le]
    · obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hv' : dyadic b v < h := lt_of_not_ge (fun hle => hex ⟨v,by omega,hle⟩)
      have hbnd : dyadic b k = 2*dyadic b v := by
        rw [hv,dyadic,dyadic,pow_succ]
        ring
      refine (Finset.sum_le_sum (fun i _ => min_le_left (dyadic b i) (h^2/dyadic b i))).trans ?_
      rw [sum_dyadic,hbnd]
      linarith

theorem radius_dyadic (k : ℕ) (i : Fin k) : (radius k i:ℝ) = dyadic ((2:ℝ)^(5*k)) i.val := by
  unfold radius dyadic
  push_cast
  rw [pow_add]

theorem sum_radius (k : ℕ) : (∑ i : Fin k, (radius k i:ℝ)) ≤ B k := by
  simp_rw [radius_dyadic]
  rw [Fin.sum_univ_eq_sum_range,sum_dyadic]
  unfold dyadic B
  push_cast
  rw [←pow_add,show 5*k+k=6*k by omega]
  exact sub_le_self _ (by positivity)

theorem sum_radius_min (k : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ i : Fin k, min (radius k i:ℝ) (h^2/radius k i)) ≤ min (4*h) (B k:ℝ) := by
  apply le_min
  · simp_rw [radius_dyadic]
    let f := fun i : ℕ => min (dyadic ((2:ℝ)^(5*k)) i) (h^2/dyadic ((2:ℝ)^(5*k)) i)
    change (∑ i : Fin k, f i.val) ≤ _
    rw [Fin.sum_univ_eq_sum_range f]
    exact sum_min_dyadic (by positivity) hh k
  · exact (Finset.sum_le_sum (fun i _ => min_le_left _ _)).trans (sum_radius k)

end
end TriangleW05

namespace TriangleW05
open Set Finset
noncomputable section

theorem prefix_telescope {k : ℕ} (hk : 3 ≤ k) (x : ℕ) :
    (∑ a ∈ Finset.Icc 1 x, Z k a) = E k x := by
  induction x with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num : ¬ (1:ℕ)≤0),Finset.sum_empty]
    exact (E_out_lo hk (by norm_num : (0:ℤ)≤0)).symm
  | succ x ih =>
    have he : Finset.Icc 1 (x+1) = insert (x+1) (Finset.Icc 1 x) := by
      ext a
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert]
    · rw [ih,Z,Nat.cast_succ]
      ring_nf
    · simp

theorem window_telescope {k : ℕ} (hk : 3 ≤ k) (h x : ℕ) :
    (∑ a ∈ Finset.Ioc (x-h) x, Z k a) = D k h x := by
  let y := x-h
  have hy : y ≤ x := Nat.sub_le _ _
  have hs : Disjoint (Finset.Icc 1 y) (Finset.Ioc y x) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (not_lt_of_ge (Finset.mem_Icc.mp ha).2) (Finset.mem_Ioc.mp hb).1
  have he : Finset.Icc 1 y ∪ Finset.Ioc y x = Finset.Icc 1 x := by
    ext a
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have h1 := Finset.sum_union (f:=Z k) hs
  rw [he,prefix_telescope hk x,prefix_telescope hk y] at h1
  have h2 : E k y = E k ((x:ℤ)-h) := by
    by_cases hle : h≤x
    · unfold y
      rw [Int.ofNat_sub hle]
    · have hn : (x:ℤ) - h ≤ 0 := by omega
      have he : y=0 := Nat.sub_eq_zero_of_le (by omega)
      rw [he,E_out_lo hk hn]
      exact E_out_lo hk (by norm_num)
  rw [h2] at h1
  unfold D
  linarith

theorem sum_packet_sq (k : ℕ) (x : ℤ) :
    (E k x)^2 = ∑ i : Fin k × Bool, (packet k i x)^2 := by
  classical
  by_cases h : ∃ i : Fin k × Bool, x ∈ cell k i
  · obtain ⟨i,hi⟩ := h
    rw [E_of_cell hi]
    symm
    apply Finset.sum_eq_single i
    · intro j hj hji
      have he : packet k j x=0 := by
        by_contra hn
        exact hji (cell_same (packet_nonzero_cell hn) hi)
      simp [he]
    · simp
  · have he (i : Fin k × Bool) : packet k i x=0 := by
      by_contra hn
      exact h ⟨i,packet_nonzero_cell hn⟩
    simp only [E,he,Finset.sum_const_zero,zero_pow (by norm_num : 2≠0)]

theorem delta_sq_sum (k : ℕ) (x y : ℤ) :
    (E k x-E k y)^2 ≤ ∑ i : Fin k × Bool, (packet k i x-packet k i y)^2 := by
  have hc : (∑ i : Fin k × Bool, packet k i x*packet k i y) ≤ E k x*E k y := by
    unfold E
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (packet_nonneg _ _ _)
    exact Finset.single_le_sum (f:=fun j => packet k j y) (fun i _ => packet_nonneg _ _ _) (Finset.mem_univ i)
  have he (i : Fin k × Bool) : (packet k i x-packet k i y)^2 =
      (packet k i x)^2+(packet k i y)^2-2*(packet k i x*packet k i y) := by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←sum_packet_sq]
  nlinarith only [hc]

theorem card_int_band {S : Finset ℕ} {a b : ℤ} (ha : a ≤ b)
    (h : ∀ x ∈ S, (x:ℤ) ∈ Finset.Icc a b) :
    (S.card:ℤ) ≤ b-a+1 := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  have hh : S.map f ⊆ Finset.Icc a b := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    exact h t ht
  have hcard := Finset.card_le_card hh
  rw [Finset.card_map] at hcard
  have he : ((Finset.Icc a b).card:ℤ) = b-a+1 := by
    rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
    omega
  exact (Int.ofNat_le.mpr hcard).trans_eq he

theorem card_two_int_bands {S : Finset ℕ} {a b c d : ℤ}
    (ha : a ≤ b) (hc : c ≤ d)
    (h : ∀ x ∈ S, (x:ℤ) ∈ Finset.Icc a b ∪ Finset.Icc c d) :
    (S.card:ℤ) ≤ (b-a+1)+(d-c+1) := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  have hh : S.map f ⊆ Finset.Icc a b ∪ Finset.Icc c d := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    exact h t ht
  have hcard := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  rw [Finset.card_map] at hcard
  have he (a b : ℤ) (hab : a ≤ b) : ((Finset.Icc a b).card:ℤ) = b-a+1 := by
    rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
    omega
  have hne : (S.card:ℤ) ≤ ((Finset.Icc a b).card:ℤ)+((Finset.Icc c d).card:ℤ) := by exact_mod_cast hcard
  rwa [he a b ha,he c d hc] at hne

theorem E_square (k : ℕ) (S : Finset ℕ) : (∑ x ∈ S, (E k x)^2) ≤ 19*(A k)^2*B k := by
  let U := S.filter (fun x : ℕ => E k x≠0)
  have hE : (∑ x ∈ S, (E k x)^2) = ∑ x ∈ U, (E k x)^2 := by
    rw [show U = _ from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    split
    · exact rfl
    · simp_all
  have hc0 := card_int_band (S:=U) (a:=(mid k:ℤ)-9*(B k:ℤ)) (b:=(mid k:ℤ)+9*(B k:ℤ))
    (by
      have hB : (0:ℤ)≤B k := by positivity
      omega)
    (fun x hx => Finset.mem_Icc.mpr (E_band (Finset.mem_filter.mp hx).2))
  have hc : (U.card:ℝ) ≤ 19*B k := by
    have he : (U.card:ℤ) ≤ 19*(B k:ℤ) := by
      have hb : 0 < (B k:ℤ) := by exact_mod_cast B_pos k
      omega
    exact_mod_cast he
  rw [hE]
  calc
    _ ≤ ∑ _ ∈ U, (A k)^2 := Finset.sum_le_sum (fun x _ =>
      pow_le_pow_left₀ (E_nonneg _ _) (E_le _ _) 2)
    _ = (U.card:ℝ)*(A k)^2 := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring)

theorem packet_delta_square (k h : ℕ) (i : Fin k × Bool) (S : Finset ℕ) :
    (∑ x ∈ S, (packet k i x-packet k i ((x:ℤ)-h))^2) ≤
      6*(A k)^2*min (radius k i.1:ℝ) ((h:ℝ)^2/radius k i.1) := by
  let m := radius k i.1
  let c := center k i
  let g := fun x : ℕ => packet k i x-packet k i ((x:ℤ)-h)
  let U := S.filter (fun x => g x ≠ 0)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (radius_pos _ _)
  have hmZ : 0 < (m:ℤ) := by exact_mod_cast radius_pos k i.1
  have hc₀ := card_two_int_bands (S:=U) (a:=c-m) (b:=c+m) (c:=c-m+h) (d:=c+m+h)
    (by omega) (by omega) (fun x hx => by
      rw [Finset.mem_union]
      by_cases ha : packet k i x = 0
      · right
        have hn : packet k i ((x:ℤ)-h) ≠ 0 := by
          intro he
          exact (Finset.mem_filter.mp hx).2 (by unfold g; rw [ha,he,sub_self])
        have hmem := packet_nonzero_cell hn
        change ((c:ℤ)-(m:ℤ) ≤ (x:ℤ)-h ∧ (x:ℤ)-h ≤ c+m) at hmem
        exact Finset.mem_Icc.mpr (by omega)
      · exact Or.inl (Finset.mem_Icc.mpr (packet_nonzero_cell ha)))
  have hc : (U.card:ℝ) ≤ 6*m := by
    have hh : (U.card:ℤ) ≤ 6*(m:ℤ) := by omega
    exact_mod_cast hh
  have he : (∑ x ∈ S, (g x)^2) = ∑ x ∈ U, (g x)^2 := by
    rw [show U = _ from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    split
    · exact rfl
    · simp_all
  have ha := A_nonneg k
  let R := min 1 ((h:ℝ)/m)
  have hR : 0 ≤ R := le_min (by norm_num) (by positivity)
  have hnorm (x : ℕ) : |g x| ≤ A k*R := by
    have h0 := tent_delta_bound ha (radius_pos k i.1) c (x:ℤ) ((x:ℤ)-h)
    simpa only [g,packet,R,m,c,Int.cast_sub,Int.cast_natCast,sub_sub_cancel,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h)] using h0
  have hpow : (m:ℝ)*R^2 = min (m:ℝ) ((h:ℝ)^2/m) := by
    unfold R
    rcases le_total (m:ℝ) (h:ℝ) with hh|hh
    · rw [min_eq_left ((le_div_iff₀ hm).mpr (by simpa using hh))]
      have he : (m:ℝ) ≤ (h:ℝ)^2/m := by
        apply (le_div_iff₀ hm).mpr
        simpa only [pow_two] using pow_le_pow_left₀ hm.le hh 2
      rw [min_eq_left he]
      norm_num
    · rw [min_eq_right ((div_le_iff₀ hm).mpr (by simpa using hh))]
      have h' : (h:ℝ)^2/m ≤ m := by
        apply (div_le_iff₀ hm).mpr
        simpa only [pow_two] using pow_le_pow_left₀ (Nat.cast_nonneg h) hh 2
      rw [min_eq_right h']
      field_simp
  change (∑ x ∈ S, (g x)^2) ≤ _
  rw [he]
  calc
    _ ≤ ∑ _ ∈ U, (A k*R)^2 := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hnorm x) 2
    _ = (U.card:ℝ)*(A k*R)^2 := by simp
    _ ≤ 6*(m:ℝ)*(A k*R)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by rw [←hpow]; ring

theorem D_square (k h : ℕ) (hh : 0 < h) (S : Finset ℕ) :
    (∑ x ∈ S, (D k h x)^2) ≤ 48*(A k)^2*(min h (B k):ℕ) := by
  have hsum : (∑ i : Fin k, min (radius k i:ℝ) ((h:ℝ)^2/radius k i)) ≤
      min (4*(h:ℝ)) (B k:ℝ) := sum_radius_min k (Nat.cast_pos.mpr hh)
  have hm : min (4*(h:ℝ)) (B k:ℝ) ≤ 4*((min h (B k):ℕ):ℝ) := by
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤4)]
    apply le_min (min_le_left _ _)
    exact (min_le_right _ _).trans (by linarith [show 0 ≤ (B k:ℝ) by positivity])
  calc
    _ ≤ ∑ x ∈ S, ∑ i : Fin k × Bool, (packet k i x-packet k i ((x:ℤ)-h))^2 :=
      Finset.sum_le_sum fun x hx => delta_sq_sum k x ((x:ℤ)-h)
    _ = ∑ i : Fin k × Bool, ∑ x ∈ S, (packet k i x-packet k i ((x:ℤ)-h))^2 := Finset.sum_comm
    _ ≤ ∑ i : Fin k × Bool, 6*(A k)^2*min (radius k i.1:ℝ) ((h:ℝ)^2/radius k i.1) :=
      Finset.sum_le_sum fun i hi => packet_delta_square k h i S
    _ = 12*(A k)^2*(∑ i : Fin k, min (radius k i:ℝ) ((h:ℝ)^2/radius k i)) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hsum.trans hm) (by positivity : 0 ≤ 12*(A k)^2)).trans_eq (by ring)

end
end TriangleW05

namespace TriangleW05
open Set Finset
noncomputable section

theorem tent_rise_mono {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (c : ℤ) {x y : ℤ}
    (hxy : x ≤ y) (hy : y ≤ c) : tent a r c x ≤ tent a r c y := by
  have hx : ((x:ℝ)-(c:ℝ)) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hxy.trans hy)
  have hy' : ((y:ℝ)-(c:ℝ)) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hy)
  unfold tent
  rw [abs_of_nonpos hx,abs_of_nonpos hy']
  apply mul_le_mul_of_nonneg_left _ ha
  apply max_le_max_left
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right
    (neg_le_neg (sub_le_sub_right (by exact_mod_cast hxy) _)) (Nat.cast_nonneg r)

theorem tent_rise {a : ℝ} {r : ℕ} (hr : 0 < r) {c x : ℤ}
    (hx : c-(r:ℤ) ≤ x) (hx' : x ≤ c) :
    tent a r c x = a*(((x:ℝ)-(c:ℝ)+r)/r) := by
  have hrR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hxR : (c:ℝ)-(r:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ c := by exact_mod_cast hx'
  unfold tent
  rw [abs_of_nonpos (sub_nonpos.mpr hxR'),max_eq_right]
  · congr 1
    field_simp
    ring
  · rw [sub_nonneg,div_le_iff₀ hrR,one_mul]
    linarith

theorem reflected_cell {k : ℕ} {i j : Fin k × Bool} {x : ℤ}
    (hi : x ∈ cell k i) (hj : (N k:ℤ)-x ∈ cell k j) :
    i.1=j.1 ∧ x ≤ center k i := by
  rcases i with ⟨i,bi⟩
  rcases j with ⟨j,bj⟩
  have hi0 : 0 < (radius k i:ℤ) := by exact_mod_cast radius_pos k i
  have hj0 : 0 < (radius k j:ℤ) := by exact_mod_cast radius_pos k j
  have he : (N k:ℤ) = 2*(mid k:ℤ) := by unfold N; push_cast; rfl
  rw [he] at hj
  cases bi <;> cases bj
  · obtain ⟨hai,hbi⟩ := cell_left hi
    obtain ⟨haj,hbj⟩ := cell_left hj
    omega
  · obtain ⟨hai,hbi⟩ := cell_left hi
    obtain ⟨haj,hbj⟩ := cell_right hj
    have hj' : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · have hh := radius_cast_ratio h
        omega
      · exact h
      · have hh := radius_cast_ratio h
        omega
    refine ⟨hj',?_⟩
    change x ≤ (mid k:ℤ)-7*(radius k i:ℤ)
    subst j
    omega
  · obtain ⟨hai,hbi⟩ := cell_right hi
    obtain ⟨haj,hbj⟩ := cell_left hj
    have hj' : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · have hh := radius_cast_ratio h
        omega
      · exact h
      · have hh := radius_cast_ratio h
        omega
    refine ⟨hj',?_⟩
    change x ≤ (mid k:ℤ)+8*(radius k i:ℤ)
    subst j
    omega
  · obtain ⟨hai,hbi⟩ := cell_right hi
    obtain ⟨haj,hbj⟩ := cell_right hj
    omega

theorem peak_nonneg {k x : ℕ} (hx : x ≤ N k) :
    0 ≤ Z k x*E k (N k-x:ℕ) := by
  by_cases hE : E k (N k-x:ℕ)=0
  · rw [hE,mul_zero]
  by_cases h : ∃ i : Fin k × Bool, (x:ℤ) ∈ cell k i
  · obtain ⟨i,hi⟩ := h
    have hN : ∃ j : Fin k × Bool, (N k:ℤ)-(x:ℤ) ∈ cell k j := by
      by_contra hh
      exact hE (by rw [Int.ofNat_sub hx]; exact E_zero_of_no_cell (fun j hj => hh ⟨j,hj⟩))
    obtain ⟨j,hj⟩ := hN
    have hu := (reflected_cell hi hj).2
    rw [Z_of_cell hi]
    apply mul_nonneg _ (E_nonneg _ _)
    unfold packet
    exact sub_nonneg.mpr (tent_rise_mono (A_nonneg k) _ _ (by omega) hu)
  · rw [Z_zero_of_no_cell (fun i hi => h ⟨i,hi⟩),zero_mul]

def start (k : ℕ) (i : Fin k) := mid k-8*radius k i
def tests (k : ℕ) (i : Fin k) : Finset ℕ := Finset.Ioc (start k i) (start k i+radius k i/2)

theorem tests_arith {k : ℕ} (hk : 3 ≤ k) {i : Fin k} {x : ℕ} (hx : x ∈ tests k i) :
    let m := radius k i
    let d := x-start k i
    0 < d ∧ d ≤ m/2 ∧ 1 ≤ x ∧ x ≤ N k ∧
    (x:ℤ)=(mid k:ℤ)-8*(m:ℤ)+(d:ℤ) ∧
    ((N k-x:ℕ):ℤ)=(mid k:ℤ)+8*(m:ℤ)-(d:ℤ) := by
  let m := radius k i
  let d := x-start k i
  have hB := radius_le_B k i
  have hL := mid_large hk
  have h8 : 8*m ≤ mid k := by omega
  have hx' := Finset.mem_Ioc.mp hx
  have hd : 0 < d := by unfold d; omega
  have hd' : d ≤ m/2 := by unfold d; omega
  have hX : x ≤ N k := by
    have hh := hx'.2
    unfold start N at *
    omega
  have hstart : (start k i:ℤ) = (mid k:ℤ)-8*(m:ℤ) := by
    unfold start
    rw [Int.ofNat_sub h8]
    push_cast
    rfl
  have hex : (x:ℤ)=(mid k:ℤ)-8*(m:ℤ)+(d:ℤ) := by
    rw [←hstart]
    unfold d
    rw [Int.ofNat_sub hx'.1.le]
    ring
  have hN : ((N k-x:ℕ):ℤ)=(mid k:ℤ)+8*(m:ℤ)-(d:ℤ) := by
    rw [Int.ofNat_sub hX,hex]
    unfold N
    push_cast
    ring
  exact ⟨hd,hd',by omega,hX,hex,hN⟩

theorem tests_mem_cell {k : ℕ} (hk : 3 ≤ k) {i : Fin k} {x : ℕ} (hx : x ∈ tests k i) :
    (x:ℤ) ∈ cell k (i,false) := by
  obtain ⟨hd,hm,_,_,he,_⟩ := tests_arith hk hx
  unfold cell center
  simp only [Bool.false_eq_true,ite_false]
  constructor <;> omega

theorem tests_pairwise {k : ℕ} (hk : 3 ≤ k) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (tests k) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hij (congrArg Prod.fst (cell_same (tests_mem_cell hk hx) (tests_mem_cell hk hy)))

theorem tests_lower {k : ℕ} (hk : 3 ≤ k) {i : Fin k} {x : ℕ} (hx : x ∈ tests k i) :
    (A k)^2/(2*(radius k i:ℝ)) ≤ Z k x*E k (N k-x:ℕ) := by
  obtain ⟨hd,hd',hx1,hxN,he,hN⟩ := tests_arith hk hx
  let m := radius k i
  let d := x-start k i
  have hd0 : 0 < d := hd
  have hdm : 2*d ≤ m := by omega
  change (x:ℤ)=(mid k:ℤ)-8*(m:ℤ)+(d:ℤ) at he
  change ((N k-x:ℕ):ℤ)=(mid k:ℤ)+8*(m:ℤ)-(d:ℤ) at hN
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (radius_pos _ _)
  have hL₁ : center k (i,false)-(m:ℤ) ≤ (x:ℤ)-1 := by
    change (mid k:ℤ)-7*(m:ℤ)-m ≤ (x:ℤ)-1
    omega
  have hL₂ : (x:ℤ) ≤ center k (i,false) := by
    change (x:ℤ) ≤ (mid k:ℤ)-7*(m:ℤ)
    omega
  have hR₁ : center k (i,true)-(m:ℤ) ≤ ((N k-x:ℕ):ℤ) := by
    change (mid k:ℤ)+8*(m:ℤ)-m ≤ ((N k-x:ℕ):ℤ)
    omega
  have hR₂ : ((N k-x:ℕ):ℤ) ≤ center k (i,true) := by
    change ((N k-x:ℕ):ℤ) ≤ (mid k:ℤ)+8*(m:ℤ)
    omega
  have hR : ((N k-x:ℕ):ℤ) ∈ cell k (i,true) := ⟨hR₁,by linarith [show 0 ≤ (m:ℤ) by positivity]⟩
  have hz : Z k x=A k/m := by
    rw [Z_of_cell (tests_mem_cell hk hx)]
    unfold packet
    rw [tent_rise (radius_pos _ _) (by omega : center k (i,false)-(m:ℤ) ≤ (x:ℤ)) hL₂,
      tent_rise (radius_pos _ _) hL₁ (by omega : (x:ℤ)-1≤center k (i,false))]
    push_cast [Int.cast_sub]
    change A k*(((x:ℝ)-((center k (i,false):ℤ):ℝ)+m)/m) -
      A k*(((x:ℝ)-1-((center k (i,false):ℤ):ℝ)+m)/m) = A k/m
    ring
  have hEr : A k/2 ≤ E k (N k-x:ℕ) := by
    rw [E_of_cell hR]
    unfold packet
    rw [tent_rise (radius_pos _ _) hR₁ hR₂]
    have heR : (((N k-x:ℕ):ℤ):ℝ) = (mid k:ℝ)+8*(m:ℝ)-(d:ℝ) := by exact_mod_cast hN
    have hCR : (center k (i,true):ℝ) = (mid k:ℝ)+8*(m:ℝ) := by
      simp only [center,ite_true,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,m]
    rw [heR,hCR,div_eq_mul_inv (A k) 2]
    apply mul_le_mul_of_nonneg_left _ (A_nonneg k)
    change (2:ℝ)⁻¹ ≤ ((mid k:ℝ)+8*m-d-((mid k:ℝ)+8*m)+m)/m
    rw [le_div_iff₀ hm]
    have hh : (2:ℝ)*(d:ℝ) ≤ m := by exact_mod_cast hdm
    linarith
  rw [hz]
  calc
    _ = (A k/m)*(A k/2) := by
      change (A k)^2/(2*(m:ℝ)) = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hEr (div_nonneg (A_nonneg k) hm.le)

theorem peak_lower {k : ℕ} (hk : 3 ≤ k) :
    (A k)^2*k/4 ≤ ∑ x ∈ Finset.Icc 1 (N k), Z k x*E k (N k-x:ℕ) := by
  let f := fun x : ℕ => Z k x*E k (N k-x:ℕ)
  let J := (Finset.univ : Finset (Fin k)).biUnion (tests k)
  have hs : J ⊆ Finset.Icc 1 (N k) := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_,_,h1,hN,_,_⟩ := tests_arith hk hi
    exact Finset.mem_Icc.mpr ⟨h1,hN⟩
  have hsub : (∑ x ∈ J, f x) ≤ ∑ x ∈ Finset.Icc 1 (N k), f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun x hx _ => peak_nonneg (Finset.mem_Icc.mp hx).2)
  refine le_trans ?_ hsub
  unfold J
  rw [Finset.sum_biUnion (tests_pairwise hk)]
  calc
    _ = ∑ i : Fin k, (A k)^2/4 := by simp [mul_div_assoc,mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 : (∑ x ∈ tests k i, (A k)^2/(2*(radius k i:ℝ))) ≤ ∑ x ∈ tests k i, f x :=
        Finset.sum_le_sum fun x hx => tests_lower hk hx
      refine le_trans ?_ h1
      rw [Finset.sum_const,nsmul_eq_mul,tests,Nat.card_Ioc,Nat.add_sub_cancel_left]
      have hm := radius_even (show 0<k by omega) i
      have he : 2*(radius k i/2)=radius k i := Nat.mul_div_cancel' hm
      have heR : (2:ℝ)*((radius k i/2:ℕ):ℝ) = radius k i := by exact_mod_cast he
      have hr : (radius k i:ℝ)≠0 := (Nat.cast_pos.mpr (radius_pos k i)).ne'
      rw [show ((radius k i/2:ℕ):ℝ)=(radius k i:ℝ)/2 by linarith]
      field_simp
      norm_num

end
end TriangleW05

namespace TriangleW05
open Finset
noncomputable section

theorem fourth_bound (n c b : ℕ) (hn : n=2*c) (hb : 1≤b) (K : ℝ) (hK : 0≤K)
    (D : ℕ→ℕ→ℝ)
    (henergy : ∀ h : ℕ, 1≤h → h≤n → (∑ x ∈ Icc 1 (2*n), (D h x)^2) ≤ K*(min h b:ℕ))
    (hsupp : ∀ h x : ℕ, D h x≠0 → (c:ℤ)-9*(b:ℤ)≤(x:ℤ) ∧
      (x:ℤ)≤(c:ℤ)+9*(b:ℤ)+(h:ℤ))
    (hn0 : 0<n) (h : ℕ) (hh1 : 1≤h) (hh2 : h≤n) :
    let M := fun y : ℕ => ∑ x ∈ Ico 1 y, D h x*D h (y-x)
    (∑ y ∈ Icc (n/2) (2*n), (M y/((h:ℝ)*n))^2) ≤ 39*(b:ℝ)*(K/n)^2 := by
  let M := fun y : ℕ => ∑ x ∈ Ico 1 y, D h x*D h (y-x)
  let F := (Icc (n/2) (2*n)).filter (fun y => M y≠0)
  let U := K*(min h b:ℕ)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  have hh' : (0:ℝ)<h := by exact_mod_cast hh1
  have hu : 0≤U := by dsimp [U]; positivity
  have hd (y : ℕ) (hy : y∈Icc (n/2) (2*n)) :
      (M y/((h:ℝ)*n))^2 ≤ (U/((h:ℝ)*n))^2 := by
    have hy' := (mem_Icc.mp hy).2
    have hi : Ico 1 y ⊆ Icc 1 (2*n) := by
      intro x hx
      exact mem_Icc.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.le.trans hy'⟩
    have h₁ := (sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => sq_nonneg (D h x))).trans (henergy h hh1 hh2)
    have himage : ((Ico 1 y).image (fun x => y-x)) ⊆ Icc 1 (2*n) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have hz' := (mem_Ico.mp hz).2
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans hy'⟩
    have hinj : Set.InjOn (fun x => y-x) (Ico 1 y : Finset ℕ) := by
      intro a ha b hb he
      have ha' := (mem_Ico.mp ha).2
      have hb' := (mem_Ico.mp hb).2
      change y-a=y-b at he
      omega
    have h₂ : (∑ x∈Ico 1 y, (D h (y-x))^2)≤U := by
      rw [←sum_image (f:=fun x => (D h x)^2) hinj]
      exact (sum_le_sum_of_subset_of_nonneg himage
        (fun x _ _ => sq_nonneg (D h x))).trans (henergy h hh1 hh2)
    have hC := sum_mul_sq_le_sq_mul_sq (Ico 1 y) (D h) (fun x => D h (y-x))
    have hSQ : (M y)^2≤U^2 :=
      hC.trans (by
        rw [pow_two]
        exact mul_le_mul h₁ h₂ (sum_nonneg (fun x _ => sq_nonneg _)) hu)
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right hSQ (by positivity)
  let I : Finset ℤ := Icc ((n:ℤ)-18*(b:ℤ)) ((n:ℤ)+18*(b:ℤ)+2*(h:ℤ))
  have hSupp : (F.image (fun y : ℕ => (y:ℤ)))⊆I := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have hne := (mem_filter.mp hy).2
    have hh : ∃ x∈Ico 1 y, D h x * D h (y-x)≠0 := by
      by_contra he
      push Not at he
      exact hne (sum_eq_zero he)
    obtain ⟨x,hx,hx'⟩ := hh
    have hx₁ := hsupp h x (left_ne_zero_of_mul hx')
    have hx₂ := hsupp h (y-x) (right_ne_zero_of_mul hx')
    have hyx := (mem_Ico.mp hx).2.le
    have hE : (y:ℤ) = (x:ℤ)+((y-x:ℕ):ℤ) := by rw [Nat.cast_sub hyx]; ring
    have hnI : (n:ℤ)=2*(c:ℤ) := by exact_mod_cast hn
    exact mem_Icc.mpr ⟨by linarith only [hx₁.1,hx₂.1,hE,hnI],
      by linarith only [hx₁.2,hx₂.2,hE,hnI]⟩
  have hCard : F.card ≤ 39*max b h := by
    have hI := card_le_card hSupp
    rw [card_image_of_injective _ (Nat.cast_injective (R:=ℤ))] at hI
    have hIC : I.card=36*b+2*h+1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    rw [hIC] at hI
    have hM₁ := le_max_left b h
    have hM₂ := le_max_right b h
    omega
  have hQ : 0≤(U/((h:ℝ)*n))^2 := sq_nonneg _
  change (∑ y∈Icc (n/2) (2*n), (M y/((h:ℝ)*n))^2) ≤ _
  have hToF :
      (∑ y∈Icc (n/2) (2*n), (M y/((h:ℝ)*n))^2) =
      ∑ y∈F, (M y/((h:ℝ)*n))^2 := by
    symm
    dsimp only [F]
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h₀ : M y=0 <;> simp [h₀]
  rw [hToF]
  calc
    _ ≤ ∑ _ ∈ F, (U/((h:ℝ)*n))^2 := sum_le_sum (fun y hy => hd y (mem_filter.mp hy).1)
    _ = (F.card:ℝ)*(U/((h:ℝ)*n))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 39*(max b h:ℕ)*(U/((h:ℝ)*n))^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hQ
    _ ≤ _ := by
      by_cases hl : h≤b
      · rw [max_eq_left hl]
        dsimp [U]
        rw [min_eq_left hl]
        apply le_of_eq
        field_simp
      · have hl' : b≤h := by omega
        rw [max_eq_right hl']
        dsimp [U]
        rw [min_eq_right hl']
        have hB : (b:ℝ)≤h := by exact_mod_cast hl'
        calc
          _ = (39*(b:ℝ)*(K/n)^2)*((b:ℝ)/h) := by field_simp
          _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hh').mpr hB)

end
end TriangleW05

namespace TriangleW05
open Finset Filter Set
open scoped Topology
noncomputable section

theorem good_eventually : ∀ᶠ k : ℕ in atTop,
    (k:ℝ)^2 ≤ (2:ℝ)^k ∧ (k:ℝ)^5 ≤ (2:ℝ)^(2*k) := by
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (r:=1/2) (by norm_num) (by norm_num)).eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have h₅ := (tendsto_pow_const_mul_const_pow_of_lt_one 5
    (r:=1/4) (by norm_num) (by norm_num)).eventually_lt_const (show (0:ℝ)<1 by norm_num)
  filter_upwards [h₂,h₅] with k hk₂ hk₅
  constructor
  · rw [div_pow,one_pow,←div_eq_mul_one_div] at hk₂
    exact ((div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mp hk₂).le.trans_eq (one_mul _)
  · rw [div_pow,one_pow,←div_eq_mul_one_div,show (4:ℝ)=2^2 by norm_num,←pow_mul] at hk₅
    exact ((div_lt_iff₀ (by positivity : (0:ℝ)<2^(2*k))).mp hk₅).le.trans_eq (one_mul _)

theorem N_pos (k : ℕ) : 0 < N k := by unfold N mid; positivity
theorem mid_N (k : ℕ) : mid k ≤ N k := by unfold N; omega

theorem A_sq_eq (k : ℕ) : 2*(A k)^2 = (N k:ℝ)*(k:ℝ)^2 := by
  unfold A N mid
  push_cast
  rw [mul_pow,←pow_mul,show 4*k*2=8*k by omega]
  ring

theorem log_N (k : ℕ) : Real.log (N k:ℝ) = (8*(k:ℝ)+1)*Real.log 2 := by
  unfold N mid
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  ring

theorem log_N_low {k : ℕ} (hk : 1 ≤ k) : (k:ℝ) ≤ Real.log (N k:ℝ) := by
  rw [log_N]
  have hkl : (1:ℝ)≤k := by exact_mod_cast hk
  have hl : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*(k:ℝ)+1 by positivity)
  nlinarith only [hp,hkl]

theorem log_N_high {k : ℕ} (hk : 1 ≤ k) : Real.log (N k:ℝ) ≤ 9*k := by
  rw [log_N]
  have hkl : (1:ℝ)≤k := by exact_mod_cast hk
  have hl : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)
  have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*(k:ℝ)+1 by positivity)
  linarith only [hp,hkl]

theorem B_mul_pow_eq (k : ℕ) : (B k:ℝ)*(2:ℝ)^k = 2^(7*k) := by
  unfold B
  push_cast
  rw [←pow_add,show 6*k+k=7*k by omega]

theorem B_mul_pow₂_eq (k : ℕ) : (B k:ℝ)*(2:ℝ)^(2*k) = mid k := by
  unfold B mid
  push_cast
  rw [←pow_add,show 6*k+2*k=8*k by omega]

theorem D_target {k h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ N k)
    (hg : (k:ℝ)^2 ≤ (2:ℝ)^k) :
    (∑ x ∈ Finset.Icc 1 (2*N k), (D k h x)^2) ≤
      96*(h:ℝ)*(N k:ℝ)*(Real.log (2*(N k:ℝ)/h))^2 := by
  have hb := D_square k h (by omega) (Finset.Icc 1 (2*N k))
  have hhp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hn : (0:ℝ)<N k := by exact_mod_cast N_pos k
  have hh' : (h:ℝ) ≤ N k := by exact_mod_cast hh2
  have hR : (2:ℝ) ≤ 2*(N k:ℝ)/h := by
    apply (le_div_iff₀ hhp).mpr
    linarith
  have hL := Real.log_le_log (by norm_num : (0:ℝ)<2) hR
  have hl : (1/2:ℝ) ≤ Real.log (2*(N k:ℝ)/h) := by linarith [Real.log_two_gt_d9]
  refine hb.trans ?_
  have hA : 48*(A k)^2 = 24*(N k:ℝ)*(k:ℝ)^2 := by linarith only [A_sq_eq k]
  rw [hA]
  by_cases hsmall : h ≤ 2^(7*k)
  · have hc : (2:ℝ)^k ≤ 2*(N k:ℝ)/h := by
      apply (le_div_iff₀ hhp).mpr
      have hm : (h:ℝ) ≤ (2:ℝ)^(7*k) := by exact_mod_cast hsmall
      refine (mul_le_mul_of_nonneg_left hm (show (0:ℝ)≤2^k by positivity)).trans ?_
      rw [←pow_add,show k+7*k=8*k by omega]
      unfold N mid
      push_cast
      nlinarith only [show 0 ≤ (2:ℝ)^(8*k) by positivity]
    have hl' := Real.log_le_log (by positivity : (0:ℝ)<2^k) hc
    rw [Real.log_pow] at hl'
    have hkL : (k:ℝ) ≤ 2*Real.log (2*(N k:ℝ)/h) := by
      have hh := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2)
        (show 0≤(k:ℝ) by positivity)
      linarith only [hl',hh]
    have hkL₂ : (k:ℝ)^2 ≤ 4*(Real.log (2*(N k:ℝ)/h))^2 := by
      have q := pow_le_pow_left₀ (Nat.cast_nonneg k) hkL 2
      nlinarith only [q]
    have hmin : ((min h (B k):ℕ):ℝ) ≤ h := by exact_mod_cast min_le_left h (B k)
    calc
      _ ≤ 24*(N k:ℝ)*(k:ℝ)^2*h := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hkL₂ (show 0 ≤ 24*(N k:ℝ)*h by positivity)
        convert h using 1 <;> ring
  · have hmin : ((min h (B k):ℕ):ℝ) ≤ B k := by exact_mod_cast min_le_right h (B k)
    have hm : (B k:ℝ)*(k:ℝ)^2 ≤ h := by
      have hh : (2:ℝ)^(7*k) ≤ h := by exact_mod_cast le_of_lt (lt_of_not_ge hsmall)
      calc
        _ ≤ (B k:ℝ)*(2:ℝ)^k := mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ _ := by rwa [B_mul_pow_eq]
    have hl₂ : 1/4 ≤ (Real.log (2*(N k:ℝ)/h))^2 := by
      have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hl 2
      linarith
    calc
      _ ≤ 24*(N k:ℝ)*(k:ℝ)^2*B k := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ ≤ 24*(N k:ℝ)*h := by
        have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 24*(N k:ℝ) by positivity)
        convert h using 1 ; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ 96*(N k:ℝ)*h by positivity)
        convert h using 1 <;> ring

theorem sum_fourth {k : ℕ} (hk : 1 ≤ k) (hg : (k:ℝ)^5 ≤ (2:ℝ)^(2*k)) :
    let M := fun h y : ℕ => ∑ x ∈ Finset.Ico 1 y, D k h x*D k h (y-x)
    (∑ y ∈ Finset.Icc (N k/2) (2*N k),
     ∑ i ∈ (Finset.range (N k)).filter (fun i => 2*2^i≤N k),
       (M (2^i) y/((2:ℝ)^i*(N k:ℝ)))^2) ≤ 1000000*(N k:ℝ) := by
  let powerSet := (Finset.range (N k)).filter (fun i => 2*2^i≤N k)
  let M := fun h y : ℕ => ∑ x ∈ Finset.Ico 1 y, D k h x*D k h (y-x)
  let F := fun h y : ℕ => (M h y/((h:ℝ)*N k))^2
  have hn : (0:ℝ)<N k := by exact_mod_cast N_pos k
  have hcard : (powerSet.card:ℝ) ≤ 10*k := by
    have hsub : powerSet ⊆ Finset.range (8*k+1) := by
      intro i hi
      have hpow := (Finset.mem_filter.mp hi).2
      change 2*2^i≤N k at hpow
      unfold N mid at hpow
      have he : (2:ℕ)^i≤2^(8*k) := by omega
      have h : i ≤ 8*k := (pow_le_pow_iff_right₀ (by norm_num : 1<(2:ℕ))).mp he
      exact Finset.mem_range.mpr (by omega)
    have hC := Finset.card_le_card hsub
    rw [Finset.card_range] at hC
    exact_mod_cast (show powerSet.card ≤ 10*k by omega)
  have he₄ (i : ℕ) (hi : i ∈ powerSet) :
      (∑ y ∈ Finset.Icc (N k/2) (2*N k), F (2^i) y) ≤ 39*(B k:ℝ)*(48*(A k)^2/(N k:ℝ))^2 := by
    have hp : 0 < (2:ℕ)^i := by positivity
    have upper : (2:ℕ)^i ≤ N k := by
      have hh := (Finset.mem_filter.mp hi).2
      omega
    exact fourth_bound (N k) (mid k) (B k) rfl (B_pos k) _
      (by positivity) (D k)
      (fun h hh _ => D_square k h hh (Finset.Icc 1 (2*N k)))
      (fun _ _ => D_band) (N_pos k) _ hp upper
  have hN : (B k:ℝ)*(k:ℝ)^5 ≤ N k := by
    have he : (mid k:ℝ) ≤ N k := by exact_mod_cast mid_N k
    refine ((mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (B k))).trans_eq (B_mul_pow₂_eq k)).trans he
  have hR : 48*(A k)^2/(N k:ℝ) = 24*(k:ℝ)^2 := by
    have he : 48*(A k)^2 = 24*(N k:ℝ)*(k:ℝ)^2 := by linarith only [A_sq_eq k]
    rw [he]
    field_simp
  change (∑ y ∈ Finset.Icc (N k/2) (2*N k), ∑ i ∈ powerSet,
    (M (2^i) y/((2:ℝ)^i*(N k:ℝ)))^2) ≤ _
  simp_rw [←Nat.cast_ofNat (n:=2) (R:=ℝ),←Nat.cast_pow]
  change (∑ y ∈ Finset.Icc (N k/2) (2*N k), ∑ i ∈ powerSet, F (2^i) y) ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ powerSet, 39*(B k:ℝ)*(48*(A k)^2/(N k:ℝ))^2 := Finset.sum_le_sum he₄
    _ = (powerSet.card:ℝ)*(39*(B k:ℝ)*(48*(A k)^2/(N k:ℝ))^2) := by simp
    _ ≤ (10*k)*(39*(B k:ℝ)*(48*(A k)^2/(N k:ℝ))^2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 224640*((B k:ℝ)*(k:ℝ)^5) := by rw [hR]; ring
    _ ≤ _ := by linarith only [hN,hn]

end
end TriangleW05
/-!
  W05, a concentrated peak for bounded model sequences.
  Source: the Triangle Log Saving desk, https://www.goldbach.tech/problems/triangle-log-saving/
  A geometrically spaced family of disjoint triangular packets supplies one
  contribution at each scale. The first differences are bounded, and the
  signed convolution is localized for the fourth-moment calculation.
-/
theorem Conjectures.TriangleLogSaving.W05 : (
∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧ 16 ≤ N ∧
 ∃ z : ℕ → ℝ,
 (∀ a, |z a| ≤ 1) ∧
 (∀ a, a < N/4 ∨ 3*N/4 < a → z a = 0) ∧
 (∑ a ∈ Finset.Icc 1 N, z a) = 0 ∧
 let E := fun j => ∑ a ∈ Finset.Icc 1 j, z a
 let L := Real.log N
 let S := ∑ a ∈ Finset.Icc 1 N, z a * E (N-a)
 let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
 let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
 (∀ j ≤ 2*N, |E j| ≤ C*Real.sqrt N*L^2) ∧
 (∑ j ∈ Finset.Icc 1 (2*N), (E j)^2) ≤ C*(N:ℝ)^2 ∧
 (∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D h x)^2) ≤ C*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
 (∑ n ∈ Finset.Icc (N/2) (2*N),
  ∑ i ∈ (Finset.range N).filter (fun i => 2*2^i ≤ N),
    (M (2^i) n / ((2:ℝ)^i*N))^2) ≤ C*N ∧
 c*N*L^3 ≤ |S|
) := by
  classical
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp TriangleW05.good_eventually
  refine ⟨1000000, 1/6000, by norm_num, by norm_num, fun X => ?_⟩
  let k := max 3 (max X K)
  have hk : 3 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hX : X ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hK' : K ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have ⟨h₂,h₅⟩ := hK k hK'
  have hN : (0:ℝ)<TriangleW05.N k := by exact_mod_cast TriangleW05.N_pos k
  have hxN : X ≤ TriangleW05.N k := by
    refine hX.trans ?_
    calc
      k ≤ 2^k := (Nat.lt_two_pow_self (n:=k)).le
      _ ≤ TriangleW05.mid k := by unfold TriangleW05.mid; exact pow_le_pow_right' (by norm_num) (by omega)
      _ ≤ _ := TriangleW05.mid_N k
  have h16 : 16 ≤ TriangleW05.N k := by
    have hm : 2^4 ≤ TriangleW05.mid k := by unfold TriangleW05.mid; exact pow_le_pow_right' (by norm_num) (by omega)
    exact hm.trans (TriangleW05.mid_N k)
  refine ⟨TriangleW05.N k,hxN,h16,TriangleW05.Z k,TriangleW05.Z_abs k,fun a => TriangleW05.Z_support hk a,?_,?_⟩
  · rw [TriangleW05.prefix_telescope hk,TriangleW05.E_out_hi hk le_rfl]
  simp only [TriangleW05.prefix_telescope hk,TriangleW05.window_telescope hk]
  have hL := TriangleW05.log_N_low hk1
  have hL' := TriangleW05.log_N_high hk1
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk1
  have ha := TriangleW05.A_nonneg k
  have hR : (TriangleW05.A k)^2 = (TriangleW05.N k:ℝ)*(k:ℝ)^2/2 := by
    linarith only [TriangleW05.A_sq_eq k]
  refine ⟨?_,?_,?_,TriangleW05.sum_fourth hk1 h₅,?_⟩
  · intro j hj
    rw [abs_of_nonneg (TriangleW05.E_nonneg _ _)]
    refine (TriangleW05.E_le k j).trans ?_
    have hs : (2:ℝ)^(4*k) ≤ Real.sqrt (TriangleW05.N k:ℝ) := by
      apply (Real.le_sqrt (by positivity) hN.le).mpr
      rw [←pow_mul,show 4*k*2=8*k by omega]
      have hm : (TriangleW05.mid k:ℝ) ≤ TriangleW05.N k := by exact_mod_cast TriangleW05.mid_N k
      simpa [TriangleW05.mid] using hm
    have he : (k:ℝ) ≤ (Real.log (TriangleW05.N k:ℝ))^2 := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg k) hL 2
      nlinarith only [hh,mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0≤(k:ℝ)-1 by linarith)]
    unfold TriangleW05.A
    apply le_trans (mul_le_mul hs he (by positivity) (by positivity))
    nlinarith only [show 0 ≤ Real.sqrt (TriangleW05.N k:ℝ)*(Real.log (TriangleW05.N k:ℝ))^2 by positivity]
  · refine (TriangleW05.E_square k _).trans ?_
    rw [hR]
    have hs : (TriangleW05.B k:ℝ)*(k:ℝ)^2 ≤ TriangleW05.N k := by
      have he := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (TriangleW05.B k:ℝ) by positivity)
      rw [TriangleW05.B_mul_pow_eq] at he
      have hm : (2:ℝ)^(7*k) ≤ TriangleW05.mid k := by
        have hb : (2:ℕ)^(7*k) ≤ TriangleW05.mid k := by
          unfold TriangleW05.mid
          exact pow_le_pow_right' (by norm_num) (by omega)
        exact_mod_cast hb
      exact he.trans (hm.trans (by exact_mod_cast TriangleW05.mid_N k))
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (19/2:ℝ)*(TriangleW05.N k:ℝ) by positivity)
    nlinarith only [h1,sq_nonneg (TriangleW05.N k:ℝ)]
  · intro h h1 h2
    refine (TriangleW05.D_target h1 h2 h₂).trans ?_
    nlinarith only [show 0 ≤ (h:ℝ)*(TriangleW05.N k:ℝ)*(Real.log (2*(TriangleW05.N k:ℝ)/h))^2 by positivity]
  · refine le_trans ?_ ((TriangleW05.peak_lower hk).trans (le_abs_self _))
    rw [hR]
    have hl : 0 ≤ Real.log (TriangleW05.N k:ℝ) := (show 0≤(k:ℝ) by positivity).trans hL
    have he := pow_le_pow_left₀ hl hL' 3
    have hm := mul_le_mul_of_nonneg_left he (show 0≤(1/6000:ℝ)*(TriangleW05.N k:ℝ) by positivity)
    nlinarith only [hm,show 0 ≤ (TriangleW05.N k:ℝ)*(k:ℝ)^3 by positivity]
