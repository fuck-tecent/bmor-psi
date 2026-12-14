import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Charge104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Rate104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.FineCDF

open Finset
open SieveCertificate (everyBelow everyBelow_spec subtotal subtotal_eq)
noncomputable section
namespace FineCert

def cellOK (t : ℕ) := Nat.beq (cdfNat t) 0 ||
  (Nat.ble 4 t && Nat.ble (cdfNat t * 1000000000000 + 10000000000000000)
    (prob (15*t-50+1)))

def massOK (i : ℕ) :=
  let k := 250+i
  Nat.beq (prevNat (k+1)) (prevNat k + lowW k) &&
    (Nat.blt (6*(k+1)*lowW k) (share k*1000000000) &&
    Nat.blt (share k*1000000000) (6*k*highW k))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem bridge_ok :
    everyBelow cellOK 2650 = true ∧ everyBelow massOK 1075 = true ∧
    cdfNat 0 = 0 ∧ prevNat 250 = 0 := by decide +kernel

def lowR (k : ℕ) : ℝ := lowW k / (1000000000:ℝ)
def prevR (k : ℕ) : ℝ := prevNat k / (1000000000:ℝ)
def tabR (t : ℕ) : ℝ := cdfNat t / (1000000000:ℝ)
def shareR (k : ℕ) : ℝ := share k / (6:ℝ)
def smallR (k u : ℕ) : ℝ :=
  tabR u + prevR (cap k) * tabR (u-2*cap k) +
    (prevR k-prevR (cap k)) * tabR (u-2*k)
def grantR (t j : ℕ) : ℝ :=
  tabR t + ∑ k ∈ Ico 250 j, lowR k * smallR k (t-2*(k+1))

theorem cap_eq (k : ℕ) : cap k = min k 310 := by
  unfold cap
  by_cases hk : k < 310
  · rw [show Nat.blt k 310 = true from Nat.blt_eq.mpr hk,min_eq_left hk.le]
    rfl
  rw [show Nat.blt k 310 = false from Bool.eq_false_iff.mpr (fun e => hk (Nat.blt_eq.mp e)),
    min_eq_right (le_of_not_gt hk)]
  rfl

theorem tab_nonneg (t : ℕ) : 0 ≤ tabR t := by unfold tabR; positivity
theorem low_nonneg (t : ℕ) : 0 ≤ lowR t := by unfold lowR; positivity
theorem prev_nonneg (t : ℕ) : 0 ≤ prevR t := by unfold prevR; positivity
theorem tab_zero : tabR 0 = 0 := by rw [tabR,bridge_ok.2.2.1];norm_num
theorem small_zero (k : ℕ) : smallR k 0 = 0 := by simp [smallR,tab_zero]

theorem tab_valid {t : ℕ} (ht : t < 2650) :
    tabR t = 0 ∨ (4 ≤ t ∧ tabR t ≤ F (15*t-50)) := by
  have h := everyBelow_spec bridge_ok.1 t ht
  simp only [cellOK,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with h|⟨hj,hh⟩
  · left; rw [tabR,h];norm_num
  right
  refine ⟨hj,?_⟩
  have he := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at he
  unfold tabR F
  linarith only [he]

theorem bounds {k : ℕ} (hk : k ∈ Ico 250 1325) :
    prevR (k+1) = prevR k + lowR k ∧
    lowR k < shareR k / (k+1:ℝ) ∧ shareR k / (k:ℝ) < highR k := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  have h := everyBelow_spec bridge_ok.2.1 (k-250) (by omega)
  simp only [massOK,Nat.add_sub_of_le ha,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  refine ⟨?_,?_,?_⟩
  · rw [prevR,prevR,lowR,h.1,Nat.cast_add,add_div]
  · have he := (Nat.cast_lt (α := ℝ)).mpr h.2.1
    push_cast at he
    rw [lt_div_iff₀ (by positivity),lowR,shareR]
    linarith only [he]
  have he := (Nat.cast_lt (α := ℝ)).mpr h.2.2
  push_cast at he
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k) : (0:ℝ)<k),highR,shareR]
  linarith only [he]

theorem prev_eq {i j : ℕ} (hi : 250 ≤ i) (hij : i ≤ j) (hj : j ≤ 1325) :
    (∑ k ∈ Ico i j, lowR k) = prevR j - prevR i := by
  have h (k : ℕ) (hk : k ∈ Ico i j) : lowR k = prevR (k+1) - prevR k := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hk
    rw [(bounds (mem_Ico.mpr ⟨hi.trans ha,hb.trans_le hj⟩)).1,add_sub_cancel_left]
  rw [sum_congr rfl h,sum_Ico_sub prevR hij]

theorem prev_start : prevR 250 = 0 := by rw [prevR,bridge_ok.2.2.2];norm_num

theorem prev_le {i j : ℕ} (hi : 250 ≤ i) (hij : i ≤ j) (hj : j ≤ 1325) :
    prevR i ≤ prevR j := by
  rw [← sub_nonneg,← prev_eq hi hij hj]
  exact sum_nonneg fun k _ => low_nonneg k

theorem small_nonneg {k : ℕ} (hk : k ∈ Ico 250 1325) (u : ℕ) : 0 ≤ smallR k u := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  have ht : prevR (cap k) ≤ prevR k :=
    prev_le (by rw [cap_eq];omega) (by rw [cap_eq];omega) hb.le
  exact add_nonneg (add_nonneg (tab_nonneg _) (mul_nonneg (prev_nonneg _) (tab_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr ht) (tab_nonneg _))

theorem grant_nonneg {j : ℕ} (hj : j ≤ 1325) (t : ℕ) : 0 ≤ grantR t j := by
  refine add_nonneg (tab_nonneg _) (sum_nonneg fun k hk => ?_)
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  exact mul_nonneg (low_nonneg _) (small_nonneg (mem_Ico.mpr ⟨ha,hb.trans_le hj⟩) _)

theorem small_eq {k : ℕ} (hk : k ∈ Ico 250 1325) (u : ℕ) :
    smallR k u = (smallNat k u:ℝ) / 1000000000000000000 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  have ht : prevR (cap k) ≤ prevR k :=
    prev_le (by rw [cap_eq];omega) (by rw [cap_eq];omega) hb.le
  have hn : prevNat (cap k) ≤ prevNat k := by
    unfold prevR at ht
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1000000000)).mp ht)
  simp only [smallR,smallNat,prevR,tabR,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn]
  push_cast
  ring

theorem grant_eq {j : ℕ} (hj : j ∈ Ico 250 1325) (t : ℕ) :
    grantR t j = (grantSum t j:ℝ) / 1000000000000000000000000000 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  have he (k : ℕ) (hk : k ∈ Ico 250 j) :
      lowR k * smallR k (t-2*(k+1)) =
        (grantNat t k:ℝ)/1000000000000000000000000000 := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    rw [lowR,small_eq (mem_Ico.mpr ⟨h₁,h₂.trans hb⟩),grantNat,Nat.cast_mul]
    ring
  rw [grantR,sum_congr rfl he,← sum_div]
  have hr (f : ℕ → ℝ) : (∑ k ∈ Ico 250 j, f k) = ∑ i ∈ range (j-250), f (250+i) := by
    simpa only [Nat.add_sub_of_le ha] using sum_offset f 250 (j-250)
  rw [hr]
  simp only [Nat.add_comm 250,subtotal_eq,grantSum,Nat.cast_add,Nat.cast_mul,tabR]
  push_cast
  ring

theorem fee_cover {j : ℕ} (hj : j ∈ Ico 250 1325) :
    1/1000000 ≤ feeR j ∧ 1 ≤ (feeR j - 1/1000000) * grantR (slot j) j := by
  obtain ⟨h₁,h₂⟩ := rate_ineq j hj
  have ht := (Nat.cast_lt (α := ℝ)).mpr h₁
  have hu := (Nat.cast_le (α := ℝ)).mpr h₂
  rw [Nat.cast_mul,Nat.cast_sub h₁.le] at hu
  push_cast at ht hu
  rw [grant_eq hj,feeR]
  constructor <;> linarith only [ht,hu]

end FineCert
end
