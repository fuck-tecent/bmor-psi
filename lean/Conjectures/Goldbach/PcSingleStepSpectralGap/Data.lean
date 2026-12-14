import Conjectures.Goldbach.PcSingleStepSpectralGap.Variance

open Finset
noncomputable section
namespace CarryGap

abbrev Pt := ℕ × ℕ

structure Params where
  b : ℕ
  d : ℕ
  K : ℕ
  l : ℕ
  r₀ : ℕ
  p : ℝ
  hb : 100 ≤ b
  hd : d = 1 ∨ d = 2
  hk : 1 ≤ K
  hr : r₀ ≤ K
  hp : 0 < p
  hq : p ≤ 3 / 4
  small : 2 * (d * (l + K)) ≤ b

namespace Params
variable (s : Params)

def m (r : ℕ) := s.b - s.d * (s.l + r)
def prob (r : ℕ) : ℝ := if r = s.r₀ then 1-s.p else s.p / s.K
def w (r : ℕ) := s.prob r / ((s.m r : ℝ)^2)
def lo := s.p / (4 * (s.K:ℝ) * (s.b:ℝ)^2)
def sqr (r : ℕ) := range (s.m r) ×ˢ range (s.m r)
def ok (r : ℕ) (z : Pt) : Prop := z.1 < s.m r ∧ z.2 < s.m r
instance decOk (r : ℕ) (z : Pt) : Decidable (s.ok r z) :=
  inferInstanceAs (Decidable (_ < _ ∧ _ < _))
def flip (r : ℕ) (z : Pt) : Pt := (s.m r - 1 - z.1, s.m r - 1 - z.2)
def mass (z : Pt) : ℝ := ∑ r ∈ range (s.K+1), if s.ok r z then s.w r else 0
def trans (G : Pt → ℝ) (z : Pt) : ℝ :=
  if s.mass z = 0 then 0 else (s.mass z)⁻¹ * ∑ r ∈ range (s.K+1),
    if s.ok r z then s.w r * G (s.flip r z) else 0

lemma m_mono (r : ℕ) : s.m r ≤ s.m 0 :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left s.d (by omega : s.l+0 ≤ s.l+r)) _
lemma m_le (r : ℕ) : s.m r ≤ s.b := Nat.sub_le ..
lemma half {r : ℕ} (hr : r ≤ s.K) : s.b ≤ 2*s.m r := by
  have := Nat.mul_le_mul_left s.d (show s.l+r ≤ s.l+s.K by omega)
  have := s.small
  unfold m
  omega
lemma m_pos {r : ℕ} (hr : r ≤ s.K) : 0 < (s.m r:ℝ) := by
  have := s.half hr
  have := s.hb
  exact_mod_cast (show 0 < s.m r by omega)
lemma rel {r : ℕ} (hr : r ≤ s.K) : s.m r + s.d*r = s.m 0 := by
  have h := Nat.mul_le_mul_left s.d (show s.l+r ≤ s.l+s.K by omega)
  have ha := s.small
  unfold m
  rw [Nat.mul_add] at h
  rw [Nat.add_zero, Nat.mul_add]
  omega

lemma kpos : 0 < (s.K:ℝ) := by exact_mod_cast s.hk
lemma bpos : 0 < (s.b:ℝ) := by
  have := s.hb
  exact_mod_cast (show 0<s.b by omega)
lemma lo_pos : 0 < s.lo := by
  have := s.hp
  have := s.kpos
  have := s.bpos
  unfold lo
  positivity

lemma prob_floor (r : ℕ) : s.p / (4 * (s.K:ℝ)) ≤ s.prob r := by
  have hk : (1:ℝ) ≤ s.K := by exact_mod_cast s.hk
  have := s.kpos
  have := s.hp
  unfold prob
  split
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [s.hq,mul_nonneg (sub_nonneg.mpr (show s.p ≤ 1 by linarith [s.hq]))
      (sub_nonneg.mpr hk)]
  · exact div_le_div_of_nonneg_left s.hp.le s.kpos (by linarith)

lemma prob_nn (r : ℕ) : 0 ≤ s.prob r :=
  (div_nonneg s.hp.le (mul_nonneg (by norm_num) s.kpos.le)).trans (s.prob_floor r)

lemma w_floor (r : ℕ) (hr : r ≤ s.K) : s.lo ≤ s.w r := by
  unfold lo w
  rw [← div_div]
  have := s.m_pos hr
  exact div_le_div₀ (s.prob_nn r) (s.prob_floor r) (by positivity)
    (by gcongr;exact s.m_le _)

lemma w_nn (r : ℕ) : 0 ≤ s.w r := div_nonneg (s.prob_nn r) (sq_nonneg _)

lemma mem_sqr (z : Pt) (r : ℕ) : z ∈ s.sqr r ↔ s.ok r z := by
  simp only [sqr,mem_product,mem_range,ok]

end Params
end CarryGap
