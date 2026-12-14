import Conjectures.Tfc.Tf047.Data
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

namespace Family
variable (s : Family N p q₀)
include s in
theorem md : 1 < 2/p ∧ 2/p < 2 := by
  have h := s.hp
  have hp := zero_lt_one.trans h
  exact ⟨(one_lt_div hp).mpr s.hp',(div_lt_iff₀ hp).mpr (by linarith)⟩
include s in
theorem nlow : 2 < q₀/p :=
  (lt_div_iff₀ (zero_lt_one.trans s.hp)).mpr s.hq
theorem nq (i : ℕ) : q₀/p ≤ s.n i :=
  div_le_div_of_nonneg_right (s.hq' i) (zero_lt_one.trans s.hp).le

theorem theta_formula (i : ℕ) :
    s.θ i = (2/p)/2*((1+s.α i/N)*s.n i-2)/(s.n i-2/p) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by have := s.hN;omega)
  have hp := zero_lt_one.trans s.hp
  have hq : 0 < s.q i - 2 := sub_pos.mpr (s.adm i).q_gt_two
  unfold θ n par
  simp only [massExponent]
  rw [← sub_div]
  field_simp

private theorem scalar {m l n t : ℝ} (hm : 1< m) (hm' : m<2) (hl : 2< l) (hn : l≤n)
    (ht : 0< t) (hu : t < (2-m)*(l-2)/(2*m*l)) :
    let a := m/2*((1+t)*n-2)/(n-m)
    m/2*((l-2)/l) ≤ a ∧ (2-m)/4 ≤ 1-a ∧
      (2-m)*(l-2)/4 ≤ a*(m-2)+(1-a)*(n-2) := by
  intro a
  have hp : 0< m := by linarith
  have hl' : 0< l := by linarith
  have hn' : 0< n := hl'.trans_le hn
  have hd : 0< n-m := by linarith
  have hlt := (lt_div_iff₀ (by positivity)).mp hu
  have hmt : 2*m*t < 2-m := by
    apply lt_of_mul_lt_mul_right _ hl'.le
    linarith only [hlt,hm']
  have hnt : 2*m*t*n ≤ (2-m)*(n-2) := by
    linarith only [hlt,mul_nonneg (sub_nonneg.mpr hmt.le) (sub_nonneg.mpr hn)]
  refine ⟨?_,?_,?_⟩
  · unfold a
    field_simp
    nlinarith only [hn,mul_pos hp (sub_pos.mpr hl),mul_pos (mul_pos ht hn') hl']
  · unfold a
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hmt.le hn'.le,mul_pos hp (sub_pos.mpr hm')]
  · have h : a*(m-2)+(1-a)*(n-2) = (n-2)-m/2*((1+t)*n-2) := by
      unfold a
      field_simp
      ring
    rw [h]
    linarith only [hnt,mul_nonneg (sub_nonneg.mpr hm'.le) (sub_nonneg.mpr hn)]

theorem weights : ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop, d ≤ s.θ i ∧ d ≤ 1-s.θ i ∧
    d ≤ s.θ i*(2/p-2)+(1-s.θ i)*(s.n i-2) := by
  have hm := s.md.1
  have hm' := sub_pos.mpr s.md.2
  have hl := sub_pos.mpr s.nlow
  have hp := zero_lt_one.trans s.hp
  have hq := (show (0:ℝ)<2 by norm_num).trans s.nlow
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by have := s.hN;omega)
  let m := 2/p
  let l := q₀/p
  refine ⟨min (m/2*((l-2)/l)) (min ((2-m)/4) ((2-m)*(l-2)/4)),?_,?_⟩
  · unfold l m
    positivity
  have tt := s.ta.div_const (N:ℝ)
  rw [zero_div] at tt
  filter_upwards [tt.eventually (gt_mem_nhds (show 0<(2-m)*(l-2)/(2*m*l)
    by unfold l m; positivity))] with i hi
  obtain ⟨ha,hb,hc⟩ := scalar hm s.md.2 s.nlow (s.nq i) (div_pos (s.ha i) hn) hi
  rw [s.theta_formula i]
  exact ⟨min_le_of_left_le ha,min_le_of_right_le (min_le_of_left_le hb),
    min_le_of_right_le (min_le_of_right_le hc)⟩
end Family
end TF47
