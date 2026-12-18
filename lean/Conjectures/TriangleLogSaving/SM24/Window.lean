import Conjectures.TriangleLogSaving.SM24.Translate
import Conjectures.TriangleLogSaving.SM24.Reassemble
import Conjectures.TriangleLogSaving.SM24.SingleDisk

namespace Mesh24
open Finset Filter

set_option maxHeartbeats 1200000 in
theorem window : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
    ∀ (Z Y : ℂ → ℂ) (t l a c L : ℝ), 4 ≤ a → a ≤ 6 → q^16 ≤ L → L ≤ 3*q^16 →
    t+a+2 ≤ c → c+a+2 ≤ t+l → Local q a c Z Y → Counted q c Z →
    WeightBound q a c L → DiskBound q a c L Z Y →
    ‖W t l a c L Z - W t l a c L Y‖ ≤ C * q^8 := by
  refine ⟨100000*2000001,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (3000000000:ℝ)] with q hq
  intro Z Y t l a c L ha ha' hL hL' ht hl hlocal hc hw hb
  obtain ⟨s,r,hr,hr',hs,hs',he,he',hclear⟩ := mesh_translate hq ha ha' hc
  have hrp : 0 < r := by linarith
  have hm : 0 < (100000:ℕ) := by norm_num
  have hcent (i : ℕ) (hi : i ∈ range 100000) :
      |mid s r i - c| + r ≤ a+1/q^4 ∧
      Clear q Z (mid s r i-r) ∧ Clear q Z (mid s r i+r) := by
    have hi' := mem_range.mp hi
    refine ⟨?_,by rw [mid_left]; exact hclear i hi'.le,
      by rw [mid_right]; exact hclear (i+1) hi'⟩
    have h₁ := edge_le s r hrp (Nat.zero_le i)
    rw [edge_zero,←mid_left s r i] at h₁
    have h₂ := edge_le s r hrp (show i+1 ≤ 100000 from hi')
    rw [←mid_right s r i] at h₂
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  have hfin (i : ℕ) (hi : i ∈ range 100000) := by
    obtain ⟨hd,h₁,h₂⟩ := hcent i hi
    exact disk_support_finite (by linarith : 100 ≤ q) hlocal hd hrp hr'
      (hb _ _ hd hr hr' h₁ h₂).1
  have hn (z : ℂ) (hz : |z.re-c| ≤ a+1/2) (hi : |z.im| ≤ 1/10000)
      (hne : Z z = 0 ∨ Y z = 0) : |z.im| < 1/q^22 ∧ ¬Away q Z z.re := by
    have h : ¬(1/q^22 ≤ |z.im| ∨ Away q Z z.re) := by
      intro h
      obtain ⟨h₁,h₂,_⟩ := (hlocal z hz hi).2.2 h
      exact hne.elim h₁ h₂
    exact ⟨lt_of_not_ge (fun e => h (.inl e)), fun e => h (.inr e)⟩
  rw [reassemble hq hm hrp hr' hL hL' ht hl hs hs' he he' hclear hw
      (fun z hz hi hf => hn z hz hi (.inl hf)) (fun i hi => (hfin i hi).1),
    reassemble hq hm hrp hr' hL hL' ht hl hs hs' he he' hclear hw
      (fun z hz hi hf => hn z hz hi (.inr hf)) (fun i hi => (hfin i hi).2),
    ←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hsingle : 1+2*(1000*q^16)*(1000/q^8) ≤ 2000001*q^8 := by
    have hq' : 1 ≤ q := by linarith
    have hv : q ≠ 0 := by linarith
    rw [show 2*(1000*q^16)*(1000/q^8) = 2000000*q^8 by field_simp; norm_num]
    linarith [one_le_pow₀ hq' (n:=8)]
  calc
    _ ≤ ∑ _i ∈ range 100000, 2000001*q^8 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hd,h₁,h₂⟩ := hcent i hi
      exact (single_disk hq ha ha' ht hl hL hL' hd hr hr' h₁ h₂ hlocal hw hb hc).trans hsingle
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

end Mesh24
