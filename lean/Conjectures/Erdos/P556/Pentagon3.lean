import Conjectures.Erdos.P556.Pentagon2
import Mathlib
-- Adapted from @Oceanswave, Open Math Agents, dd4c89f5 (Apache-2.0).
-- Reorganized for 4.36, using a graph cover. Credits and license in P556.

namespace Erdos556C5
open SimpleGraph Finset
open scoped SimpleGraph
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d6_simple_e0_zero {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 x y z w : ℕ}
    (hnot : ¬ ((a0 = 3 ∧ b0 = 4) ∨ (a0 = 3 ∧ b0 = 5) ∨
      (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4) ∨
      (a0 = 6 ∧ b0 = 2) ∨ (a0 = 6 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 6)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 10) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 5)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 30) (hxy : x + y ≤ b2s * 6)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 4)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 6)
    (hyzw_deg : y + z + w ≤ b0 * 6) (heB : y + z + w + eB1 ≤ 25)
    (hdeg_tot : 2 * (6 + eA + 2 * b2p + b1 + x + eB1 + y + z + w) ≤ 102) :
    6 + eA + 2 * b2p + b1 + x + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 7 := le_of_add_le_r h0a
  have ha0_le : a0 ≤ 6 := a0_le_d_of_sum hA_sum
  interval_cases b0
  · have hx_a0m : x ≤ 6 * b2s := xmul hx_a0 ha0_le
    exact fc (13+19*b1_0+12*b1_k2+13*b1_sl+14*b2p+5*k2+5*sc) (f4 (f4 (fm 5 hA_sum.le) (fm 5 heA.le) (fm 3 hrem.le) (fm 2 hB1_sum.symm.le)) (f4 hb1sl_lo (fm 5 heB1.le) (fm 21 hs0B1.symm.le) (fm 21 hB1_ind)) (f4 (fm 4 hx_a0m) hx_degA0 (fm 5 hy_le) (fm 5 hz_le)) (fa (fm 5 hw_le) (fm 5 h46))) (by ring)
  · by_cases ha0_m : a0 ≤ 5
    · have hx_a0m : x ≤ 5 * b2s := xmul hx_a0 ha0_m
      exact fc (4+15*b1_0+10*b1_k2+10*b1_sl+10*b2p+5*k2+5*sc) (f3 (f4 (fm 5 hA_sum.le) (fm 5 heA.le) (fm 5 hrem.le) (fm 5 heB1.le)) (f4 (fm 15 hs0B1.symm.le) (fm 15 hB1_ind) (fm 4 hx_a0m) hx_degA0) (fa (fm 5 hyzw_deg) (fm 5 h46))) (by ring)
    · have ha0_lo : 6 ≤ a0 := nat_gt_of_not_le ha0_m
      have ha0_eq : a0 = 6 := nat_eq_of_le_le ha0_lo ha0_le; subst ha0_eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hb2s_le : b2s ≤ 6 := le_of_add_le_l hb2_le
      interval_cases b2s
      · exact fc (12+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
      · exact fc (9+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (6+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (3+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem.le) hB1_sum.le heB1.le) (f4 hxy hz_le hw_le h46)) (by ring)
      · exact fc (1+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
      · exact fc (5+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (fa (f4 (fm 2 hrem.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fm 6 hB1_ind)) (by ring)
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (11+3*b1_0+3*b1_k2+3*b1_sc+3*k2+3*sc) (f3 (f4 (fm 3 hA_sum.le) (fm 3 heA.le) (fm 6 hrem.le) (fm 3 hB1_sum.le)) (f4 (fm 3 heB1.le) (fm 2 hx_a0m) hx_degA0 (fm 3 hyzw_deg)) (fa (fm 3 h46) (fm 2 ha0_m))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
        exact fc (3*b1_0+2*b1_k2+2*b1_sl+2*b2p) (fa (f4 heA.le hrem.le heB1.le (fm 3 hs0B1.symm.le)) (f4 (fm 3 hB1_ind) hx_a0 hyzw_deg h46)) (by ring)
      · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact False.elim (hnot (by decide))
  · by_cases ha0_m : a0 ≤ 2
    · have hx_a0m : x ≤ 2 * b2s := xmul hx_a0 ha0_m
      exact fc (1+a0+b1_0+b1_k2+b1_sc+k2+sc) (fa (f4 hA_sum.le heA.le (fm 2 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0m hyzw_deg h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have ht3 : b1_t3 ≤ 2 := b1_t3_le_two hB1_sum hrem (by decide)
          interval_cases b1_t3
          · exact fc (1+16*b1_0+15*b1_k2) (f3 (f4 (fm 17 heA.le) (fm 33 hrem.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 11 hx_a0) (fm 6 hx_degA0)) (fa (fm 17 hyzw_deg) (fm 17 h46))) (by ring)
          · exact fc (2*b1_0+3*b1_k2+2*b1_sc+b1_sl+b2p) (fa (f4 heA.le (fm 3 hrem.le) (fm 2 hB1_sum.le) heB1.le) (f3 hx_a0 hyzw_deg h46)) (by ring)
          · exact fc (2*b1_0+3*b1_k2+2*b1_sc+b1_sl+b2p) (f3 (f4 heA.le (fm 6 hrem.le) (fm 2 hB1_sum.le) heB1.le) (f4 hx_a0 hy_le hz_le hw_le) h46) (by ring)
        · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
      · exact False.elim (hnot (by decide))
      · exact fc (7+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact False.elim (hnot (by decide))
  · interval_cases a0
    · rcases min2_cases (k2 + t3) with ⟨h0, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hs2A; exact fc (2+2*k2) (fa (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 3 hs0A.symm.le) (fm 3 h0a)) (fm 3 h0.le)) (by ring)
      · rw [h2] at hs2A; exact fc 7 (f4 (f4 (fm 4 hA_sum.symm.le) (fm 2 hsl_lo) (fm 4 heA.le) (fm 10 hs0A.symm.le)) (f4 (fm 22 hrem.le) (fm 2 hb2p_k2) hx_lo hx_a0) (f4 (fm 4 hxy) (fm 4 hz_le) (fm 2 hw_le) (fm 2 hw_deg)) (f3 (fm 10 h0a) (fm 4 h46) (fm 14 h1.le))) (by ring)
      · rw [h2] at hs2A; exact fc (3+14*sl) (f4 (f4 (fm 4 hA_sum.symm.le) (fm 2 hsl_lo) (fm 4 heA.le) (fm 24 hs0A.symm.le)) (f4 (fm 22 hrem.le) (fm 2 hb2p_k2) hx_lo hx_a0) (f4 (fm 4 hxy) (fm 4 hz_le) (fm 2 hw_le) (fm 2 hw_deg)) (f3 (fm 4 h46) (fm 24 h0c) (fm 24 hs2A.symm.le))) (by ring)
    · rcases min2_cases (k2 + t3) with ⟨h0, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hs2A; exact fc (3+2*k2) (fa (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 3 hs0A.symm.le) (fm 3 h0a)) (fm 3 h0.le)) (by ring)
      · rw [h2] at hs2A; exact fc (5+eB1) (f4 (f4 (fm 3 heA.le) (fm 3 hs0A.symm.le) (fm 17 hrem.le) hb2p_k2) (f4 hx_lo hx_a0 (fm 3 hxy) (fm 3 hz_le)) (f4 hw_le (fm 2 hw_deg) (fm 3 h0a) (fm 3 h46)) (fm 6 h1.le)) (by ring)
      · rw [h2] at hs2A; exact fc (17+b1+12*sl) (f4 (f4 (fm 6 heA.le) (fm 18 hs0A.symm.le) (fm 34 hrem.le) (fm 2 hb2p_k2)) (f4 (fm 2 hx_lo) (fm 2 hx_a0) (fm 6 hxy) (fm 6 hz_le)) (f4 (fm 3 hw_le) (fm 3 hw_deg) (fm 6 h46) (fm 18 h0c)) (fm 18 hs2A.symm.le)) (by ring)
    · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
    · exact False.elim (hnot (by decide))
    · exact False.elim (hnot (by decide))
    · exact fc (1+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
    · exact False.elim (hnot (by decide))
  · by_cases ha0_m : a0 ≤ 2
    · exact fc (1+9*a0+2*b1+2*b2s+3*eB1+6*sl) (f3 (f4 (fm 3 heA.le) (fm 9 hs0A.symm.le) (fm 20 hrem.le) hb2p_k2) (f4 (fm 3 hxy) (fm 3 hz_le) (fm 3 hw_deg) (fm 9 h0a)) (fm 3 h46)) (by ring)
    · have ha0_lo : 3 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact fc (15+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
      · exact fc (2+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
      · exact fc (3+k2+sl+t3) (fa hs0A.symm.le h0a) (by ring)
  · exact fc (5+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)
  · exact fc (11+4*a0+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 h0a)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d6_simple_e0_pos {a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hnot : ¬ ((a0 = 3 ∧ b0 = 4) ∨ (a0 = 3 ∧ b0 = 5) ∨
      (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4) ∨
      (a0 = 6 ∧ b0 = 2) ∨ (a0 = 6 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = 6)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 10) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl) (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_lo : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (hb2 : 2 ≤ b0) (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * 5)
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ 30) (hxy : x + y ≤ b2s * 6)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * 4)
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * 6)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * 6) (heB : y + z + w + e0 + eB1 ≤ 25)
    (hdeg_tot : 2 * (6 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 102) :
    6 + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  have hb0_le : b0 ≤ 10 := le_of_add_eq_r hrem
  have ha0_le : a0 ≤ 6 := a0_le_d_of_sum hA_sum
  interval_cases b0
  · by_cases ha0_m : a0 ≤ 4
    · have hx_a0m : x ≤ 4 * b2s := xmul hx_a0 ha0_m
      exact fc (1+2*b1_0+2*b1_k2+2*b1_sc+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 4 hrem.le) (fm 2 hB1_sum.le)) (f4 (fm 2 heB1.le) hx_a0m hx_degA0 (fm 2 he0_lo)) (f3 (fm 2 hyzw_deg) (fm 2 h46) (fm 3 ha0_m))) (by ring)
    · have ha0_lo : 5 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact a_profile_1 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      · exact False.elim (hnot (by decide))
  · by_cases ha0_m : a0 ≤ 3
    · have hx_a0m : x ≤ 3 * b2s := xmul hx_a0 ha0_m
      exact fc (2+3*b1_0+3*b1_k2+3*b1_sc+3*k2+3*sc) (f3 (f4 (fm 3 hA_sum.le) (fm 3 heA.le) (fm 6 hrem.le) (fm 3 hB1_sum.le)) (f4 (fm 3 heB1.le) (fm 2 hx_a0m) hx_degA0 (fm 3 he0_lo)) (f3 (fm 3 hyzw_deg) (fm 3 h46) (fm 2 ha0_m))) (by ring)
    · have ha0_lo : 4 ≤ a0 := nat_gt_of_not_le ha0_m
      interval_cases a0
      · exact False.elim (hnot (by decide))
      · exact a_profile_1 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      · exact False.elim (hnot (by decide))
  · interval_cases a0
    · rcases a_profile_6_k2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with rfl | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (1+b2s+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 7 hrem.le) hb2p_k2) (f4 hx_a0 hxy hz_le hw_deg) (fa hyzw_deg (fm 2 h46))) (by ring)
      · exact fc (b1_0+b1_k2+b1_sc+2*b2s) (fa (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 he0_lo hyzw_deg h46)) (by ring)
      · exact fc (1+b1_0+b1_k2+b1_sc+2*b2s) (fa (f4 heA.le (fm 2 hrem.le) hB1_sum.le heB1.le) (f4 hx_a0 he0_lo hyzw_deg h46)) (by ring)
    · exact fc (3+4*b1_0+4*b1_k2+4*b1_sc+4*b2s+6*sc) (f4 (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 15 hrem.le) hb2p_k2) (f4 (fm 4 hB1_sum.le) (fm 4 heB1.le) (fm 5 hx_a0) hxy) (f4 hz_le hw_deg (fm 4 he0_lo) (fm 5 hyzw_deg)) (fm 6 h46)) (by ring)
    · exact fc (b1_0+b1_k2+b1_sc+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 2 hrem.le) hB1_sum.le) (f4 heB1.le hx_a0 he0_lo hyzw_deg) h46) (by ring)
    · exact False.elim (hnot (by decide))
    · exact False.elim (hnot (by decide))
    · exact a_profile_1 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    · exact False.elim (hnot (by decide))
  · have hB0' : s0_A + 2 ≤ 7 := b0_s0_le hB0_s0 (by simp)
    have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    interval_cases a0
    · rcases a_profile_6_k2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with rfl | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (2+b2s+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 7 hrem.le) (fm 2 hb2p_k2)) (f4 hx_a0 hxy hz_le hw_deg) (fa hyzw_deg (fm 2 h46))) (by ring)
      · exact fc (1+b1+2*b2s) (fa (f4 (fm 2 heA.le) (fm 8 hrem.le) hx_a0 hxy) (f4 hz_deg hw_deg hyzw_deg (fm 2 h46))) (by ring)
      · exact fc (3+b1+2*b2s) (fa (f4 (fm 2 heA.le) (fm 8 hrem.le) hx_a0 hxy) (f4 hz_deg hw_deg hyzw_deg (fm 2 h46))) (by ring)
    · exact fc (4+2*b1+2*b2s+6*sc) (f3 (f4 (fm 6 hA_sum.le) (fm 6 heA.le) (fm 23 hrem.le) hb2p_k2) (f4 (fm 3 hx_a0) (fm 3 hxy) (fm 3 hz_deg) (fm 3 hw_deg)) (fa (fm 3 hyzw_deg) (fm 6 h46))) (by ring)
    · exact fc (1+b1+2*k2+2*sc) (f3 (f4 (fm 2 hA_sum.le) (fm 2 heA.le) (fm 8 hrem.le) hx_a0) (f4 hxy hz_deg hw_deg hyzw_deg) (fm 2 h46)) (by ring)
    · exact False.elim (hnot (by decide))
    · exact fc (eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
    · exact fc (1+2*k2+3*sl) (f4 (fm 2 hA_sum.symm.le) hsl_lo (fm 6 hs0A.symm.le) (fm 6 hB0')) (by ring)
    · exact fc (k2+sl+t3) (fa hs0A.symm.le hB0') (by ring)
  · have he0' : e0 ≤ 9 := le_rhs he0_le (by simp [exC5])
    exact fc (a0+eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
  · have he0' : e0 ≤ 12 := le_rhs he0_le (by simp [exC5])
    exact fc (3+a0+eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
  · have he0' : e0 ≤ 16 := le_rhs he0_le (by simp [exC5])
    exact fc (5+a0+eB1+k2+sc) (fa (f4 hA_sum.le heA.le (fm 6 hrem.le) hxy) (f4 hz_deg hw_deg he0' h46)) (by ring)
  · have he0' : e0 ≤ 20 := le_rhs he0_le (by simp [exC5])
    exact fc (2+a0+b1_0+b1_k2+b1_sc+5*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 11 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)
  · have he0' : e0 ≤ 25 := le_rhs he0_le (by simp [exC5])
    exact fc (8+a0+b1_0+b1_k2+b1_sc+6*b2s+k2+sc) (f3 (f4 hA_sum.le heA.le (fm 12 hrem.le) hB1_sum.le) (f4 heB1.le hxy hz_le hw_le) (fa he0' h46)) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_d678_simple {d a0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b0 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 e0 x y z w : ℕ}
    (hd_lo : 6 ≤ d) (hd_hi : d ≤ 8)
    (hnot_tight : ¬ ((d = 8 ∧ a0 = 5 ∧ b0 = 1) ∨
      (d = 7 ∧ a0 = 5 ∧ b0 = 1) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4)))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs0_le : s0_A ≤ 7) (hs2_le : s2_A ≤ 8)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6)
    (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_le : e0 ≤ exC5 b0)
    (he0_zero : e0 = 0 → s0_A + b0 ≤ 7 ∧ s1_A + b0 ≤ 8 ∧ s2_A + b0 ≤ 8)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_le : w ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hs0_le hs2_le
  interval_cases d
  · have heB' := le_rhs heB (by simp [exC5] : exC5 (16 - 6) = 25)
    have hnot6 : ¬ ((a0 = 3 ∧ b0 = 4) ∨ (a0 = 3 ∧ b0 = 5) ∨
        (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4) ∨
        (a0 = 6 ∧ b0 = 2) ∨ (a0 = 6 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 4)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        exact hnot_tight (by simp [h1, h2])
    by_cases he0 : e0 = 0
    · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0; subst he0
      simpa using arith_d6_simple_e0_zero hnot6 hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind h0a h0b h0c
        hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy hy_le hz_le (le_rhs hz_deg rfl)
        hw_le hw_deg (le_of_add_zero_mul hyzw_deg) (le_of_add_zero_mid heB')
        (by simpa using (le_rhs hdeg_tot rfl : _ ≤ 102))
    · have he0p : 1 ≤ e0 := Nat.pos_of_ne_zero he0
      obtain ⟨hb2, hs06, hs16, hs27, _⟩ := he0_pos he0p
      exact arith_d6_simple_e0_pos hnot6 hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0
        he0p he0_le hb2 hs06 hs16 hs27 hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy
        hy_le hz_le (le_rhs hz_deg rfl) hw_le hw_deg hyzw_deg heB' (le_rhs hdeg_tot rfl)
  · have heB' := le_rhs heB (by simp [exC5] : exC5 (16 - 7) = 20)
    have hnot7 : ¬ ((a0 = 5 ∧ b0 = 1) ∨ (a0 = 4 ∧ b0 = 2) ∨
        (a0 = 3 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 3) ∨ (a0 = 4 ∧ b0 = 4)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        exact hnot_tight (by simp [h1, h2])
    by_cases he0 : e0 = 0
    · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0; subst he0
      simpa using arith_d7_simple_e0_zero hnot7 hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind h0a h0b h0c
        hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy hy_le hz_le (le_rhs hz_deg rfl)
        hw_le hw_deg (le_of_add_zero_mul hyzw_deg) (le_of_add_zero_mid heB')
        (by simpa using (le_rhs hdeg_tot rfl : _ ≤ 119))
    · have he0p : 1 ≤ e0 := Nat.pos_of_ne_zero he0
      obtain ⟨hb2, hs06, hs16, hs27, _⟩ := he0_pos he0p
      exact arith_d7_simple_e0_pos (fun h => hnot7 (Or.inr h)) hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0
        he0p he0_le hb2 hs06 hs16 hs27 hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy
        hy_le hz_le (le_rhs hz_deg rfl) hw_le hw_deg hyzw_deg heB' (le_rhs hdeg_tot rfl)
  · have heB' := le_rhs heB (by simp [exC5] : exC5 (16 - 8) = 16)
    by_cases he0 : e0 = 0
    · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0; subst he0
      simpa using arith_d8_simple_e0_zero (fun ⟨h1, h2⟩ => hnot_tight (Or.inl ⟨rfl, h1, h2⟩))
        hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind h0a h0b h0c
        hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy hy_le hz_le (le_rhs hz_deg rfl)
        hw_le hw_deg (le_of_add_zero_mul hyzw_deg) (le_of_add_zero_mid heB')
        (by simpa using (le_rhs hdeg_tot rfl : _ ≤ 136))
    · have he0p : 1 ≤ e0 := Nat.pos_of_ne_zero he0
      obtain ⟨hb2, hs06, hs16, hs27, _⟩ := he0_pos he0p
      exact arith_d8_simple_e0_pos hA_sum hsl_lo hsl_hi heA hs0A hs1A hs2A
        (eq_rhs hrem rfl) hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1 hs0B1 hB1_ind hB0_s0
        he0p he0_le hb2 hs06 hs16 hs27 hx_lo hx_a0 (le_rhs hx_degA0 rfl) (le_rhs hx_degA rfl) hxy
        hy_le hz_le (le_rhs hz_deg rfl) hw_le hw_deg hyzw_deg heB' (le_rhs hdeg_tot rfl)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_tight_8_5_1 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (hd8 : d = 8) (ha5 : a0 = 5) (hb1 : b0 = 1)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs0_le : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7) (hs2_le : s2_A ≤ 8)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (he0 : e0 = 0)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w + 2 * b0 * b1_t3 ≤ b0 * b1)
    (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d) (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hspecial : (k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧ b1 = 2 ∧ eB1 = 1) → (w = 0 ∨ x + y ≤ 5 * b2s)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hs1A hs2A hs2_le
  apply le_45_of_not_ge_46; intro h46
  subst hd8 ha5 hb1 he0
  have hs0_le' : s0_A + 1 ≤ 7 := b0_s0_le hs0_le (by simp)
  have hrem' : b2s + b2p + b1 + 1 = 8 := eq_rhs hrem rfl
  rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases min2_cases (b1_k2 + b1_t3) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hs2B1; exact fc (2+4*b1_0+6*b1_k2+3*b2p) (f4 (f4 heA.le (fm 4 hrem'.symm.le) (fm 6 hB1_sum.symm.le) (fm 3 hb1sl_lo)) (f4 heB1.le (fm 10 hs0B1.symm.le) (fm 10 hB1_ind) hx_a0) (f4 hy_le hz_le hw_le h46) (fm 9 h1.le)) (by ring)
    · rw [h2] at hs2B1
      have hb1_2 : b1 = 2 := nat_eq_of_lt_gt
        (fun h => by exact fc (2+b1_0+3*b2p) (f3 (f4 heA.le (fm 5 hrem'.le) heB1.le hs0B1.symm.le) (f4 hB1_ind hx_a0 hy_le hz_le) (f3 hw_le h46 (fm 3 h))) (by ring))
        (fun h => by exact fc (1+4*b1_0+2*b1_k2+3*b1_sl) (fa (f4 (fm 6 hrem'.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 6 hs0B1.symm.le)) (fa (fm 6 hB1_ind) (fm 4 h))) (by ring))
      have he1 : eB1 = 1 := nat_eq_of_lt_gt
        (fun h => by exact fc (32*b1_0+30*b1_k2+9*b2p) (f3 (f4 (fm 3 heA.le) (fm 18 hrem'.le) (fm 32 hB1_sum.le) (fm 2 hb1sl_hi)) (f4 (fm 34 heB1.le) (fm 3 hx_a0) (fm 3 hy_le) (fm 3 hz_le)) (f4 (fm 3 hw_le) (fm 3 h46) (fm 20 hb1_2.le) (fm 31 h))) (by ring))
        (fun h => by exact fc (1+b1_sl+2*b1_t3) (fa (f4 (fm 2 hrem'.symm.le) (fm 2 hB1_sum.symm.le) hb1sl_lo (fm 2 heB1.symm.le)) (f3 (fm 2 hs0B1.symm.le) (fm 2 hB1_ind) (fm 2 h))) (by ring))
      rcases hspecial ⟨rfl, rfl, rfl, rfl, hb1_2, he1⟩ with hw0 | hxy5
      · exact fc (1+3*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) hx_a0 hy_le) (f4 hz_le h46 (fm 5 hb1_2.symm.le) he1.le) hw0.le) (by ring)
      · exact fc (4+2*b1_t3+2*b2p) (fa (f4 heA.le (fm 5 hrem'.le) hz_le hw_le) (f4 h46 (fm 3 hb1_2.symm.le) he1.le hxy5)) (by ring)
    · rw [h2] at hs2B1; exact fc (2+4*b1_0+3*b1_sl+3*b2p) (f3 (f4 heA.le (fm 2 hrem'.le) heB1.le (fm 4 hs0B1.symm.le)) (f4 (fm 4 hB1_ind) hx_a0 hy_le hz_le) (f3 hw_le h46 (fm 3 h1))) (by ring)
  · exact fc 0 (fa hs0A.symm.le hs0_le') (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_tight_e0_zero {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (htight : (d = 7 ∧ a0 = 5 ∧ b0 = 1) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (he0 : e0 = 0)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (h0a : s0_A + b0 ≤ 7) (h0b : s1_A + b0 ≤ 8) (h0c : s2_A + b0 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d) (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  apply le_45_of_not_ge_46; intro h46
  subst he0
  rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hrem' : b2s + b2p + b1 + 1 = 9 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    exact fc (3+16*b1_0+6*b1_k2+9*b1_sl+12*b2p) (f3 (f4 (fm 4 heA.le) (fm 2 hrem'.le) (fm 6 hB1_sum.symm.le) (fm 3 hb1sl_lo)) (f4 (fm 4 heB1.le) (fm 22 hs0B1.symm.le) (fm 22 hB1_ind) (fm 4 hx_a0)) (f4 (fm 4 h46) (fm 4 hy_le) (fm 4 hz_le) (fm 4 hw_W1))) (by ring)
  · have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases min2_cases (b1_k2 + b1_t3) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hs2B1; exact fc (3*b1_0+6*b1_k2+2*b2p) (f3 (f4 heA.le (fm 3 hrem'.symm.le) (fm 4 hB1_sum.symm.le) (fm 2 hb1sl_lo)) (f4 heB1.le (fm 7 hs0B1.symm.le) (fm 7 hB1_ind) hx_a0) (f3 hyzw_deg h46 (fm 8 h1.le))) (by ring)
      · rw [h2] at hs2B1
        by_cases hyb : b2s < y
        · have hwb := hw_b0_2 ⟨rfl, hyb⟩; exact fc (3*b1_0+2*b1_sc+2*b1_sl+2*b2p) (f3 (f4 heA.le (fm 3 hrem'.le) (fm 2 hB1_sum.le) heB1.le) (f4 hs0B1.symm.le (fm 3 hB1_ind) hx_a0 h46) (f4 hy_le hz_le (fm 4 h1.symm.le) hwb)) (by ring)
        · have hyb' : y ≤ b2s := Nat.le_of_not_lt hyb; exact fc (7+4*b1_0+b1_sl+2*b1_t3+2*b2p) (f3 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 hw_W1) (fm 2 hyb'))) (by ring)
      · rw [h2] at hs2B1; exact fc (3+3*b1_0+3*b1_sc+2*b1_sl+5*b1_t3+2*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) (fm 3 hB1_sum.le) heB1.le) (f4 hx_a0 h46 hy_le hz_le) (fa hw_W1 (fm 5 h1))) (by ring)
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 2 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 0 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fc 1 (fa hs0A.symm.le h0a) (by ring)
    · exact fc 2 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    exact fc 0 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc 0 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc 1 (fa hs0A.symm.le h0a) (by ring)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc 2 (fa hs0A.symm.le h0a) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_tight_A1 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w u_cnt eU : ℕ}
    (htight : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_pos1 : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hzw_k4 : (b0 = 4 ∧ e0 = 6) → z ≤ b2p ∧ w ≤ b1)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hu_lt : u_cnt < b0)
    (he0_u : e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2)
    (hnot60 : ¬ (b2s = 6 ∧ b2p = 0))
    (heU_lo : e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2)
    (hy_u : y ≤ u_cnt * b2s) (hyU : y + eU ≤ u_cnt * d)
    (hyzwU : y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1))
    (hP3 : (b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hw_b0_2 hs2B1 hB1_s2
  apply le_45_of_not_ge_46; intro h46
  obtain ⟨_, hs06, hs16, hs27, h6a, h6b, h6c, _, _⟩ := he0_pos he0_pos1
  clear he0_pos
  have hnot60' := not_six_zero hb2_le hnot60
  rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · interval_cases u_cnt
      · exact fc (1+2*b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (5+4*b1_0+b1_sl+2*b1_t3+2*b2p) (f4 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 hw_W1) (fm 2 he0')) (fm 2 hy_u)) (by ring)
    · rcases hnot60' with h60 | h60
      · exact fc (1+64*b1_0+60*b1_k2) (f4 (f4 (fm 68 heA.le) (fm 138 hrem'.le) (fm 4 hb2p_k2) (fm 64 hB1_sum.le)) (f4 (fm 4 hb1sl_hi) (fm 68 heB1.le) (fm 68 hx_a0) (fm 65 hyzw_deg)) (f4 (fm 68 h46) (fm 3 hy_le) (fm 3 hz_le) (fm 3 hw_W1)) (fa (fm 62 he0_pos1) (fm 140 h60))) (by ring)
      · exact fc 0 (fa hb2p_k2 h60) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have he0_ge : 2 ≤ e0 := h6b hs1_6 rfl
      rcases hnot60' with h60 | h60
      · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hyzw_deg h46 he0_ge) h60) (by ring)
      · exact fc (b1+b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 3 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hyzw_deg h46 he0_ge) h60) (by ring)
    · have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
      rcases hnot60' with h60 | h60
      · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 2 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hyzw_deg h46 he0_ge) h60) (by ring)
      · exact fc 0 (fa hb2p_k2 h60) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have he0_ge : 2 ≤ e0 := h6b hs1_6 rfl
      interval_cases u_cnt
      · exact fc (2+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (2+b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0' hy_u)) (by ring)
      · have he0_u' : e0 ≤ 2 := le_rhs he0_u rfl
        have he0_2 : e0 = 2 := nat_eq_of_le_le he0_ge he0_u'
        rcases hP3 ⟨rfl, he0_2, rfl⟩ with hP | hP
        · rcases hnot60' with h60 | h60
          · exact fc (68+16*b1_0+15*b1_k2+99*b1_t3) (f4 (f4 (fm 17 heA.le) (fm 84 hrem'.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 17 hx_a0) (fm 17 h46)) (f4 (fm 17 hz_le) (fm 17 hw_W1) (fm 17 he0_u') (fm 17 hP)) h60) (by ring)
          · exact fc 0 (fa hb2p_k2 h60) (by ring)
        · rcases hnot60' with h60 | h60
          · exact fc (32*b1_0+30*b1_k2) (f4 (f4 (fm 34 heA.le) (fm 135 hrem'.le) (fm 35 hb2p_k2) (fm 32 hB1_sum.le)) (f4 (fm 2 hb1sl_hi) (fm 34 heB1.le) (fm 34 hx_a0) (fm 34 h46)) (f4 (fm 34 hz_le) hw_W1 (fm 34 he0_u') (fm 34 hy_u)) (fa (fm 33 hP) (fm 69 h60))) (by ring)
          · exact fc 0 (fa hb2p_k2 h60) (by ring)
    · have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
      interval_cases u_cnt
      · exact fc (4+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (1+4*b2p+eB1) (f3 (f4 (fm 5 heA.le) (fm 23 hrem'.le) (fm 5 hx_a0) (fm 3 hw_deg)) (f4 (fm 2 hyzw_deg) (fm 5 h46) (fm 3 hz_le) he0') (fm 3 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 2 := le_rhs he0_u rfl
        exact fc 0 (fa he0_ge he0_u') (by ring)
  · have he0' : e0 ≤ 6 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have he0_ge : 4 ≤ e0 := h6c hs1_6 rfl
      interval_cases u_cnt
      · exact fc 3 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (2+b2p+eB1) (f3 (f4 (fm 5 heA.le) (fm 23 hrem'.le) (fm 5 hx_a0) (fm 3 hw_deg)) (f4 (fm 2 hyzw_deg) (fm 5 h46) (fm 3 hz_le) he0') (fm 3 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 5 := le_rhs he0_u rfl
        exact fc (1+8*b1_t3) (f3 (f4 (fm 2 heA.le) (fm 12 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 (fm 2 h46) (fm 2 hz_le) hw_W1 (fm 2 he0_u')) (fm 2 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
        exact fc 0 (fa he0_ge he0_u') (by ring)
    · have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
      interval_cases u_cnt
      · exact fc 5 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · exact fc (7+b2p+eB1) (f3 (f4 (fm 5 heA.le) (fm 23 hrem'.le) (fm 5 hx_a0) (fm 3 hw_deg)) (f4 (fm 2 hyzw_deg) (fm 5 h46) (fm 3 hz_le) he0') (fm 3 hy_u)) (by ring)
      · have he0_u' : e0 ≤ 5 := le_rhs he0_u rfl
        exact fc 0 (fa he0_ge he0_u') (by ring)
      · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
        exact fc 2 (fa he0_ge he0_u') (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · interval_cases u_cnt
      · exact fc (7+b2s) (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc 7 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · have he0_u' : e0 ≤ 5 := le_rhs he0_u rfl
        exact fc (3+eB1) (f3 (f4 (fm 3 heA.le) (fm 13 hrem'.le) hb2p_k2 (fm 3 hx_a0)) (f4 (fm 2 hw_deg) hyzw_deg (fm 3 h46) (fm 2 hz_le)) (fa he0_u' (fm 2 hy_u))) (by ring)
      · have heU_lo' : e0 ≤ eU + 0 := le_rhs heU_lo rfl
        have hyzwU' : y + z + w + eU ≤ 18 + 1 * (b2p + b1) := le_rhs hyzwU rfl
        exact fc (b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 3 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 heU_lo' hyzwU')) (by ring)
    · interval_cases u_cnt
      · exact fc (9+b2s) (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc 9 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc (3+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
      · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
        have heU_lo' : e0 ≤ eU + 0 := le_rhs heU_lo rfl
        have hyzwU' : y + z + w + eU ≤ 18 + 1 * (b2p + b1) := le_rhs hyzwU rfl
        exact fc (6+w) (f3 (f4 (fm 8 heA.le) (fm 33 hrem'.le) (fm 5 hx_a0) (fm 3 hxy)) (f4 (fm 4 hw_deg) (fm 8 h46) (fm 3 hz_le) (fm 3 he0_u')) (fa (fm 5 heU_lo') (fm 5 hyzwU'))) (by ring)
  · have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 5 = 10 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · interval_cases u_cnt
      · exact fc (8+b2s) (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc 8 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_u) (by ring)
      · exact fc (8+eB1) (f3 (f4 (fm 3 heA.le) (fm 13 hrem'.le) (fm 3 hb2p_k2) (fm 3 hx_a0)) (f4 (fm 2 hw_deg) hyzw_deg (fm 3 h46) (fm 2 hz_le)) (fa he0' (fm 2 hy_u))) (by ring)
      · have heU_lo' : e0 ≤ eU + 1 := le_rhs heU_lo rfl
        have hyU' : y + eU ≤ 18 := le_rhs hyU rfl
        exact fc (2+2*eB1) (f3 (f4 (fm 8 heA.le) (fm 33 hrem'.le) (fm 8 hb2p_k2) (fm 5 hx_a0)) (f4 (fm 3 hxy) (fm 5 hw_deg) (fm 3 hyzw_deg) (fm 8 h46)) (f3 (fm 5 hz_le) (fm 2 heU_lo') (fm 2 hyU'))) (by ring)
      · have he0_u' : e0 ≤ 4 := le_rhs he0_u rfl
        exact fc (2+eB1) (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0_u')) (by ring)
    · exact fc eB1 (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0')) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    have hx_degA0' : x ≤ 20 := le_rhs hx_degA0 rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    interval_cases u_cnt
    · exact fc (3+b1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
    · exact fc (2+4*b1_0+b1_sl+2*b2p) (f4 (f4 (fm 2 heA.le) (fm 3 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 hyzw_deg (fm 2 h46) hz_le hw_W1) hy_u) (by ring)
    · have he0_u' : e0 ≤ 2 := le_rhs he0_u rfl
      have heU_lo' : e0 ≤ eU + 0 := le_rhs heU_lo rfl
      have hyzwU' : y + z + w + eU ≤ 12 + 1 * (b2p + b1) := le_rhs hyzwU rfl
      exact fc (7+12*b1_0) (f4 (f4 (fm 12 heA.le) (fm 32 hrem'.le) (fm 12 heB1.le) (fm 12 hs0B1.symm.le)) (f4 (fm 12 hB1_ind) (fm 5 hx_a0) (fm 3 hx_degA0') (fm 4 hxy)) (f4 (fm 12 h46) (fm 4 hz_le) (fm 4 hw_W1) (fm 4 he0_u')) (fa (fm 8 heU_lo') (fm 8 hyzwU'))) (by ring)
  · have he0' : e0 ≤ 6 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
    have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
    have he0_ge : 4 ≤ e0 := h6c hs1_6 rfl
    interval_cases u_cnt
    · exact fc (5+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u)) (by ring)
    · exact fc (2+b1+eB1) (f3 (f4 (fm 3 heA.le) (fm 14 hrem'.le) (fm 3 hx_a0) (fm 2 hw_deg)) (f4 hyzw_deg (fm 3 h46) (fm 2 hz_le) he0') (fm 2 hy_u)) (by ring)
    · have heU_lo' : e0 ≤ eU + 1 := le_rhs heU_lo rfl
      have hyzwU' : y + z + w + eU ≤ 12 + 2 * (b2p + b1) := le_rhs hyzwU rfl
      exact fc (1+b1_0+b1_k2+b1_sc) (fa (f4 heA.le (fm 4 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 heU_lo' hyzwU')) (by ring)
    · have he0_u' : e0 ≤ 3 := le_rhs he0_u rfl
      exact fc 0 (fa he0_ge he0_u') (by ring)
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc (3*b1_0+b1_sl+2*b2p) (f3 (f4 heA.le hrem'.le (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 heB1.le (fm 5 hs0B1.symm.le) (fm 5 hB1_ind) hxy) (f4 h46 hz_le hw_W1 he0')) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
    have he0_3 : e0 = 3 := nat_eq_of_le_le he0_ge he0'
    have hwk := hw_k3 ⟨rfl, he0_3⟩
    rcases hnot60' with h60 | h60
    · exact fc (b1_k2+b1_sc+2*b1_sl) (f4 (f4 (fm 2 heA.le) (fm 5 hrem'.le) (fm 2 hb2p_k2) (fm 3 hB1_sum.le)) (f4 (fm 2 heB1.le) (fm 3 hs0B1.symm.le) (fm 3 hB1_ind) (fm 2 hxy)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 he0') (fm 2 hwk)) (fm 4 h60)) (by ring)
    · exact fc 0 (fa hb2p_k2 h60) (by ring)
  · have he0' : e0 ≤ 6 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have he0_ge : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
    have he0_6 : e0 = 6 := nat_eq_of_le_le he0_ge he0'
    have hw4 := (hzw_k4 ⟨rfl, he0_6⟩).2
    rcases hnot60' with h60 | h60
    · exact fc (b1_0+b1_k2+b1_sc) (f3 (f4 heA.le (fm 3 hrem'.le) (fm 3 hb2p_k2) hB1_sum.le) (f4 heB1.le hxy h46 hz_le) (f3 he0' hw4 (fm 3 h60))) (by ring)
    · exact fc 0 (fa hb2p_k2 h60) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma u1_le_of_sum {u1 u2 b0 m : ℕ} (h : u1 + u2 ≤ b0) (hm : m + u2 = b0) : u1 ≤ m := by omega
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma e0_u_le_max {e0 b0 u1 u2 c : ℕ}
    (h : e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2))
    (hu1 : 2 ≤ u1) (hc : (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - 2 - u2) = c) : e0 ≤ c := by
  have hle : b0 - u1 - u2 ≤ b0 - 2 - u2 := by omega
  have hm := Nat.mul_le_mul_left u2 hle
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_tight_A2 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w u1 u2 : ℕ}
    (htight : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
      (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_pos1 : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hnotk4 : ¬ (b0 = 4 ∧ e0 = 6)) (hb2s_pos : 1 ≤ b2s)
    (hu1_lo : 2 ≤ u1) (hu12_le : u1 + u2 ≤ b0)
    (he0_u : e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2))
    (hu2_min : 6 ≤ s1_A → b0 = 4 → u2 = 0)
    (hq_not60 : 1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0))
    (hy_u : y ≤ u1 + u2 * b2s) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hw_b0_2 hq_not60 hs2B1 hB1_s2
  apply le_45_of_not_ge_46; intro h46
  obtain ⟨_, hs06, hs16, hs27, h6a, _, h6c, _, _⟩ := he0_pos he0_pos1
  clear he0_pos
  have h_nk4 : b0 = 4 → e0 ≤ 5 := fun hb4 => by
    have h6 : e0 ≤ 6 := by rw [hb4] at he0_le; exact le_rhs he0_le (by simp [exC5])
    exact nat_le_five_of_le_six_ne h6 fun h => hnotk4 ⟨hb4, h⟩
  rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 0 := u2_le_of_sum hu1_lo hu12_le rfl
      have hu2_0 : u2 = 0 := Nat.eq_zero_of_le_zero hu2_hi; subst hu2_0
      have hu1_hi : u1 ≤ 2 := le_of_add_le_l hu12_le
      have hy_b0 : y ≤ 2 := le_of_le_add_zero_mul hy_u hu1_hi
      exact fc (5+b1_0+2*b1_t3) (f3 (f4 heA.le (fm 3 hrem'.le) heB1.le hs0B1.symm.le) (f4 hB1_ind hx_a0 h46 hz_le) (f3 hw_W1 he0' hy_b0)) (by ring)
    · have hu2_hi : u2 ≤ 0 := u2_le_of_sum hu1_lo hu12_le rfl
      have hu2_0 : u2 = 0 := Nat.eq_zero_of_le_zero hu2_hi; subst hu2_0
      have hu1_hi : u1 ≤ 2 := le_of_add_le_l hu12_le
      have hy_b0 : y ≤ 2 := le_of_le_add_zero_mul hy_u hu1_hi
      exact fc (1+2*b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_b0)) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_4 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (3+b2p) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le (fm 2 hb2s_pos)) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (9+12*b1_t3+2*b2p) (f3 (f4 (fm 4 heA.le) (fm 22 hrem'.le) (fm 4 hx_a0) (fm 2 hw_deg)) (f4 (fm 4 h46) (fm 3 hy_le) (fm 4 hz_le) (fm 2 hw_W1)) (fa (fm 4 he0_um) hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (1+b2p) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le (fm 2 hb2s_pos)) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (72+16*b1_0+15*b1_k2+99*b1_t3) (f4 (f4 (fm 17 heA.le) (fm 84 hrem'.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 17 hx_a0) (fm 17 h46)) (f4 (fm 8 hy_le) (fm 17 hz_le) (fm 17 hw_W1) (fm 17 he0_um)) (fm 9 hy_um)) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (f3 he0' hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (2+b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0_um hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (3+b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0_um hy_um)) (by ring)
  · have heB' : y + z + w + e0 + eB1 ≤ 20 := le_rhs heB (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
    have hnk := h_nk4 rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (2+eB1) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 heB' (fm 2 h46) hz_le hnk) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 4 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (139+48*b1_0+45*b1_k2+399*b1_t3) (f4 (f4 (fm 67 heA.le) (fm 319 hrem'.le) (fm 19 hb2p_k2) (fm 48 hB1_sum.le)) (f4 (fm 3 hb1sl_hi) (fm 51 heB1.le) (fm 67 hx_a0) (fm 16 heB')) (f4 (fm 67 h46) (fm 51 hz_le) (fm 51 hw_W1) (fm 51 he0_um)) (fm 51 hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 2 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (5+8*b1_t3) (f3 (f4 (fm 2 heA.le) (fm 12 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 (fm 2 h46) (fm 2 hz_le) hw_W1 (fm 2 he0_um)) (fm 2 hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 1 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 4 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (206+48*b1_0+45*b1_k2+399*b1_t3) (f4 (f4 (fm 67 heA.le) (fm 319 hrem'.le) (fm 19 hb2p_k2) (fm 48 hB1_sum.le)) (f4 (fm 3 hb1sl_hi) (fm 51 heB1.le) (fm 67 hx_a0) (fm 16 heB')) (f4 (fm 67 h46) (fm 51 hz_le) (fm 51 hw_W1) (fm 51 he0_um)) (fm 51 hy_um)) (by ring)
      · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        exact fc (b2p+eB1) (fa (f4 heA.le (fm 7 hrem'.le) hxy hw_deg) (f3 h46 hz_le he0_um)) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    have hx_degA0' : x ≤ 15 := le_rhs hx_degA0 rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) (fa hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_um) (by ring)
      · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
        have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        have hy_um : y ≤ 2 + 2 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (6+32*b1_t3) (f3 (f4 (fm 8 heA.le) (fm 44 hrem'.le) (fm 4 hb2p_k2) hx_degA0') (f4 (fm 7 hxy) (fm 4 hw_deg) (fm 8 h46) (fm 8 hz_le)) (f3 (fm 4 hw_W1) (fm 8 he0_um) hy_um)) (by ring)
    · have hu2_hi : u2 ≤ 2 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 6 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) hb2p_k2 (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) (fa hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 3 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc (4+4*b1_0+4*b1_k2+4*b1_sc+16*b1_t3) (f3 (f4 (fm 4 heA.le) (fm 16 hrem'.le) (fm 4 hB1_sum.le) (fm 4 heB1.le)) (f4 (fm 3 hx_a0) hxy (fm 2 hyzw_deg) (fm 4 h46)) (f3 (fm 2 hz_le) (fm 2 hw_W1) hy_um)) (by ring)
      · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        exact fc eB1 (fa (f4 heA.le (fm 6 hrem'.le) hxy hw_deg) (f3 h46 hz_le he0_um)) (by ring)
  · have he0' : e0 ≤ 7 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 5 = 10 := eq_rhs hrem rfl
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hu2_hi : u2 ≤ 3 := u2_le_of_sum hu1_lo hu12_le rfl
      interval_cases u2
      · have hu1_hi : u1 ≤ 5 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 5 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) (fa hb2s_pos hy_um)) (by ring)
      · have hu1_hi : u1 ≤ 4 := u1_le_of_sum hu12_le rfl
        have hy_um : y ≤ 4 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
        exact fc 4 (f3 (f4 (fm 2 heA.le) (fm 7 hrem'.le) (fm 2 hb2p_k2) (fm 2 hx_a0)) (f4 hw_deg hyzw_deg (fm 2 h46) hz_le) hy_um) (by ring)
      · have he0_um : e0 ≤ 5 := e0_u_le_max he0_u hu1_lo rfl
        exact fc (1+eB1) (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0_um)) (by ring)
      · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
        exact fc (5+eB1) (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0_um)) (by ring)
    · exact fc eB1 (fa (f4 heA.le (fm 6 hrem'.le) hb2p_k2 hxy) (f4 hw_deg h46 hz_le he0')) (by ring)
  · have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
    interval_cases u2
    · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
      have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
      exact fc (9+4*b1_0+2*b1_k2+3*b1_sl+4*b2p) (f3 (f4 (fm 8 heA.le) (fm 26 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 8 hx_a0) (fm 4 hw_deg)) (f4 (fm 4 hyzw_deg) (fm 8 h46) (fm 4 hz_le) (fm 4 hy_um))) (by ring)
    · have hu1_hi : u1 ≤ 2 := u1_le_of_sum hu12_le rfl
      have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
      have hy_um : y ≤ 2 + 1 * b2s := hy_u.trans (fa hu1_hi le_rfl)
      exact fc (b1_0+b1_k2+b1_sc+6*b1_t3) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 h46 hz_le hw_W1) (fa he0_um hy_um)) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
    have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
    have hu2_0 : u2 = 0 := hu2_min (Nat.le_of_eq hs1_6.symm) rfl
    have hy_u4 : y ≤ 4 := by rw [hu2_0] at hy_u; exact le_of_le_add_zero_mul hy_u (le_of_add_le_l hu12_le)
    exact fc (1+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy_u4)) (by ring)
  · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 2 = 10 := eq_rhs hrem rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    exact fc (3*b1_0+b1_sl+2*b2p) (f3 (f4 heA.le hrem'.le (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 heB1.le (fm 5 hs0B1.symm.le) (fm 5 hB1_ind) hxy) (f4 h46 hz_le hw_W1 he0')) (by ring)
  · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
    have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
    have hx_degA' : x + 2 * eA + 2 * b2p + b1 ≤ 30 := le_rhs hx_degA rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
    have he0_3 : e0 = 3 := nat_eq_of_le_le he0_ge he0'
    have hwk := hw_k3 ⟨rfl, he0_3⟩
    have hu2_hi : u2 ≤ 1 := u2_le_of_sum hu1_lo hu12_le rfl
    interval_cases u2
    · have hu1_hi : u1 ≤ 3 := u1_le_of_sum hu12_le rfl
      have hy_um : y ≤ 3 + 0 * b2s := hy_u.trans (fa hu1_hi le_rfl)
      exact fc (2+5*b1_sc+20*b1_sl) (f4 (f4 (fm 6 heA.le) (fm 63 hrem'.le) (fm 18 hb2p_k2) (fm 30 hB1_sum.le)) (f4 (fm 30 heB1.le) (fm 45 hs0B1.symm.le) (fm 45 hB1_ind) (fm 12 hx_degA')) (f4 (fm 18 hxy) (fm 30 h46) (fm 30 hz_le) (fm 5 hw_W1)) (f3 (fm 30 he0') (fm 25 hwk) (fm 12 hy_um))) (by ring)
    · have he0_um : e0 ≤ 1 := e0_u_le_max he0_u hu1_lo rfl
      exact fc 1 (fa he0_ge he0_um) (by ring)
  · have hnk := h_nk4 rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    have hs0_6 : s0_A = 6 := hs0A
    have h6 : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
    exact fc 0 (fa h6 hnk) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_tight_BK4 {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w g m1 : ℕ}
    (htight : (d = 7 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 6))
    (hb4 : b0 = 4) (he6 : e0 = 6)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs06 : s0_A ≤ 6) (hs16 : s1_A ≤ 6) (hs27 : s2_A ≤ 7)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hz_k4 : z ≤ b2p) (hw_k4 : w ≤ b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hy_lo : 2 ≤ y) (hy_hi : y ≤ b2s)
    (hg_lo : 2 ≤ g) (hg_hi : g ≤ 4) (h2g : 2 * g ≤ a0)
    (hy_gd : y ≤ g * (d - 3)) (hm1_y : m1 + 1 ≤ y) (hm1_d : m1 ≤ d - 3)
    (hx_k4 : x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hs1A hs2A hs06 hs16 hs27 hs2B1 hB1_s2 hg_hi
  apply le_45_of_not_ge_46; intro h46
  subst hb4 he6
  rcases htight with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
    have hg_le : g ≤ 2 := le_of_two_mul_le_even h2g
    rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hg2 : g = 2 := nat_eq_of_le_le hg_lo hg_le; subst hg2
      exact fc (11+b1+b1_0+b1_k2+b1_sc+b2p) (f3 (f4 heA.le (fm 4 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 hy_lo hx_k4) h46) (by ring)
    · have hg2 : g = 2 := nat_eq_of_le_le hg_lo hg_le; subst hg2
      exact fc (12+b1+b1_0+b1_k2+b1_sc+b2p) (f3 (f4 heA.le (fm 4 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 hy_lo hx_k4) h46) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    have hg_le : g ≤ 2 := le_of_two_mul_le_even h2g
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
    have hg2 : g = 2 := nat_eq_of_le_le hg_lo hg_le; subst hg2
    exact fc (2+2*b1+b1_0+b1_k2+b1_sc+2*b2p) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 hx_a0 hz_k4 hw_k4 hy_hi) h46) (by ring)
  · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
    have hg_le : g ≤ 3 := le_of_two_mul_le_even h2g
    obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
    interval_cases g
    · exact fc (1+3*b1+b1_0+b1_k2+b1_sc+3*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 hy_lo (fm 2 hm1_y)) (fa hx_k4 h46)) (by ring)
    · exact fc (3+3*b1+b1_0+b1_k2+b1_sc+3*b2p) (f3 (f4 heA.le (fm 6 hrem'.le) hB1_sum.le heB1.le) (f4 hz_k4 hw_k4 (fm 3 hy_lo) hx_k4) h46) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma r_le_k {k r p qv : ℕ}
    (h : k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0)) : r ≤ k := by omega
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k_le_r_add_two {k r p qv : ℕ}
    (h : k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0)) : k ≤ r + 2 := by
  split_ifs at h <;> omega
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma rp_le_k {k r hp qv : ℕ}
    (h : k = r + hp + (if 0 < qv then 1 else 0)) : r + hp ≤ k := by omega
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k_le_rp_add_one {k r hp qv : ℕ}
    (h : k = r + hp + (if 0 < qv then 1 else 0)) : k ≤ r + (hp + 1) := by
  split_ifs at h <;> omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma arith_tight_Bedge {d a0 b0 k2 t3 sl sc s0_A s1_A s2_A eA
    b2s b2p b1 b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (htight : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
      (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4))
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc)
    (heA : eA = k2 + 3 * t3 + sl) (hs0A : s0_A = a0 + k2 + t3 + sl)
    (hs1A : s1_A = s0_A + min 1 (k2 + t3)) (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1 : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (he0_pos1 : 1 ≤ e0) (he0_le : e0 ≤ exC5 b0)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hz_deg : z ≤ b2p * (d - 2))
    (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1) (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (hdeg_tot : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hnotk4 : ¬ (b0 = 4 ∧ e0 = 6))
    (hBedge : (b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨ (b0 = 4 ∧ 6 ≤ s1_A ∧ y ≤ 4) ∨
      (∃ p qv r k mx : ℕ,
        p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
        k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
        2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
        x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
        (b0 = 2 → y ≤ p + qv + r + r) ∧ ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
        ((b0 = 4 ∧ 6 ≤ s1_A) → y ≤ 2 * (p + qv + r + r)) ∧ y ≤ p + qv + r + r + (b0 - 2) * b2s)) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  clear hw_b0_2
  apply le_45_of_not_ge_46; intro h46
  obtain ⟨_, hs06, hs16, hs27, h6a, _, h6c, _, _⟩ := he0_pos he0_pos1
  clear he0_pos
  have h_nk4 : b0 = 4 → e0 ≤ 5 := fun hb4 => by
    have h6 : e0 ≤ 6 := by rw [hb4] at he0_le; exact le_rhs he0_le (by simp [exC5])
    exact nat_le_five_of_le_six_ne h6 fun h => hnotk4 ⟨hb4, h⟩
  rcases hBedge with ⟨hb3, he3, hy3⟩ | ⟨hb4, hs1_6, hy4⟩ |
    ⟨p, qv, r, k, mx, hm_le, hm_ge2, hpr, hqr, hk_eq, hk_ge2, h2k, hmx_eq, hx_b, hy2, hy3, hy4, hygen⟩
  · have hwk := hw_k3 ⟨hb3, he3⟩
    rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd hb3 (by decide)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (5+16*b1_0+15*b1_k2+99*b1_t3+16*b2s) (f3 (f4 (fm 17 heA.le) (fm 84 hrem'.le) hb2p_k2 (fm 16 hB1_sum.le)) (f4 hb1sl_hi (fm 17 heB1.le) (fm 17 hx_a0) (fm 17 h46)) (f4 (fm 17 hz_le) (fm 17 hw_W1) (fm 17 he0') (fm 17 hy3))) (by ring)
      · exact fc (1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy3)) (by ring)
    · exact absurd hb3 (by decide)
    · have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      exact fc (b1+b2p) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy3)) (by ring)
    · exact absurd hb3 (by decide)
    · exact absurd hb3 (by decide)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      have hx_degA' : x + 2 * eA + 2 * b2p + b1 ≤ 30 := le_rhs hx_degA rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      exact fc (2+5*b1_sc+20*b1_sl) (f4 (f4 (fm 6 heA.le) (fm 63 hrem'.le) (fm 18 hb2p_k2) (fm 30 hB1_sum.le)) (f4 (fm 30 heB1.le) (fm 45 hs0B1.symm.le) (fm 45 hB1_ind) (fm 12 hx_degA')) (f4 (fm 18 hxy) (fm 30 h46) (fm 30 hz_le) (fm 5 hw_W1)) (f3 (fm 30 he0') (fm 12 hy3) (fm 25 hwk))) (by ring)
    · exact absurd hb3 (by decide)
  · have hnk := h_nk4 hb4
    rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd hb4 (by decide)
    · exact absurd hb4 (by decide)
    · have heB' : y + z + w + e0 + eB1 ≤ 20 := le_rhs heB (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact fc (2+eB1) (f3 (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 heB' (fm 2 h46) hz_le hnk) hy4) (by ring)
      · exact fc 1 (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy4)) (by ring)
    · exact absurd hb4 (by decide)
    · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      exact fc (1+b1) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) (fm 2 hx_a0) hw_deg) (f4 hyzw_deg (fm 2 h46) hz_le hy4)) (by ring)
    · exact absurd hb4 (by decide)
    · exact absurd hb4 (by decide)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hs0_6 : s0_A = 6 := hs0A
      have h6 : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
      exact fc 0 (fa h6 hnk) (by ring)
  · rcases htight with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 2 = 9 := eq_rhs hrem rfl
      have hx_degA0' : x ≤ 24 := le_rhs hx_degA0 rfl
      have hygen' : y ≤ p + qv + r + r + 0 * b2s := le_rhs hygen rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        have hr_le_k : r ≤ 2 := r_le_k hk_eq
        exact fc (1+4*b1_0+b1_sl+2*b1_t3+2*b2p) (f4 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 (fm 2 heB1.le) (fm 6 hs0B1.symm.le) (fm 6 hB1_ind) (fm 2 hx_a0)) (f4 (fm 2 h46) (fm 2 hz_le) (fm 2 hw_W1) (fm 2 he0')) (f3 (fm 2 hm_le) (fm 2 hygen') (fm 2 hr_le_k))) (by ring)
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        have hr_le_k : r ≤ 2 := r_le_k hk_eq
        exact fc (1+32*b1_0+30*b1_k2+130*b1_t3) (f4 (f4 (fm 34 heA.le) (fm 134 hrem'.le) (fm 2 hb2p_k2) (fm 32 hB1_sum.le)) (f4 (fm 2 hb1sl_hi) (fm 34 heB1.le) (fm 25 hx_a0) (fm 9 hx_degA0')) (f4 (fm 34 h46) (fm 34 hz_le) (fm 34 hw_W1) (fm 34 he0')) (f3 (fm 34 hm_le) (fm 34 hygen') (fm 34 hr_le_k))) (by ring)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 9 := eq_rhs hrem rfl
      have hygen' : y ≤ p + qv + r + r + 1 * b2s := le_rhs hygen rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (2+b1_0+b1_k2+b1_sc+6*b1_t3+p+qv) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 h46 hz_le hw_W1 he0') (fa hygen' hx_b)) (by ring)
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (3+b1_0+b1_k2+b1_sc+6*b1_t3+p+qv) (f3 (f4 heA.le (fm 5 hrem'.le) hB1_sum.le heB1.le) (f4 h46 hz_le hw_W1 he0') (fa hygen' hx_b)) (by ring)
    · have heB' : y + z + w + e0 + eB1 ≤ 20 := le_rhs heB (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 4 = 9 := eq_rhs hrem rfl
      have hygen' : y ≤ p + qv + r + r + 2 * b2s := le_rhs hygen rfl
      have hnk := h_nk4 rfl
      rcases a_profile_3 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (b1_0+b1_k2+b1_sc+8*b1_t3+p+qv) (f3 (f4 heA.le (fm 6 hrem'.le) hB1_sum.le heB1.le) (f4 h46 hz_le hw_W1 hygen') (fa hnk hx_b)) (by ring)
      · have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
        have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
        exact fc (3*b1+2*b2p) (fa (f4 heA.le (fm 4 hrem'.le) heB' h46) (fa (fm 2 hm_ge2) hx_b)) (by ring)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      have hygen' : y ≤ p + qv + r + r + 1 * b2s := le_rhs hygen rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
      have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
      exact fc (1+b1_0+4*b1_t3+p+qv) (f3 (f4 heA.le (fm 4 hrem'.le) heB1.le hs0B1.symm.le) (f4 hB1_ind h46 hz_le hw_W1) (f3 he0' hygen' hx_b)) (by ring)
    · have hrem' : b2s + b2p + b1 + 4 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_2 k2 t3 sl sc (a_rem_eq hA_sum rfl) hsl_lo hsl_hi
      have hs1A' : s1_A = s0_A + 1 := eq_rhs hs1A (by simp [min_nat_eq_ite])
      have hs1_6 : s1_A = 6 := by rw [hs1A', hs0A]
      have hhy4 := hy4 ⟨rfl, Nat.le_of_eq hs1_6.symm⟩
      have hk_le : k ≤ 2 := le_of_two_mul_le_even h2k
      have hk2 : k = 2 := nat_eq_of_le_le hk_ge2 hk_le; subst hk2
      exact fc (5+b1+2*p+2*qv) (fa (f4 (fm 2 heA.le) (fm 8 hrem'.le) hw_deg hyzw_deg) (f4 (fm 2 h46) hz_le hhy4 (fm 2 hx_b))) (by ring)
    · have he0' : e0 ≤ 1 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 2 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      exact fc (3*b1_0+b1_sl+2*b2p) (f3 (f4 heA.le hrem'.le (fm 2 hB1_sum.symm.le) hb1sl_lo) (f4 heB1.le (fm 5 hs0B1.symm.le) (fm 5 hB1_ind) hxy) (f4 h46 hz_le hw_W1 he0')) (by ring)
    · have he0' : e0 ≤ 3 := le_rhs he0_le (by simp [exC5])
      have hrem' : b2s + b2p + b1 + 3 = 10 := eq_rhs hrem rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hs0_6 : s0_A = 6 := hs0A
      have he0_ge : 3 ≤ e0 := (h6a hs0_6).2 (by decide)
      have he0_3 : e0 = 3 := nat_eq_of_le_le he0_ge he0'
      have hhy3 := hy3 ⟨rfl, he0_3⟩
      have hhw3 := hw_k3 ⟨rfl, he0_3⟩
      have hk_le : k ≤ 3 := le_of_two_mul_le_even h2k
      interval_cases k
      · rcases max3_cases p qv with ⟨hm, hma, hmb⟩ | ⟨hm, hma, hmb⟩ | ⟨hm, hma, hmb⟩
        · rw [hm] at hmx_eq
          exact fc (3+8*b1_0+6*b1_k2+11*b1_sl+4*b2p+6*qv) (f4 (f4 (fm 4 heA.le) (fm 6 hrem'.le) (fm 2 hB1_sum.le) hb1sl_lo) (f4 (fm 4 heB1.le) (fm 18 hs0B1.symm.le) (fm 18 hB1_ind) (fm 4 h46)) (f4 (fm 4 hz_le) (fm 4 he0') (fm 2 hm_ge2) (fm 2 hqr)) (f4 (fm 2 hhy3) (fm 4 hhw3) (fm 4 hx_b) (fm 8 hmx_eq.le))) (by ring)
        · rw [hm] at hmx_eq
          exact fc (11+24*b1_0+12*b1_k2+27*b1_sl+12*b2p+18*p) (f4 (f4 (fm 12 heA.le) (fm 18 hrem'.le) (fm 5 hb1sl_lo) (fm 12 heB1.le)) (f4 (fm 54 hs0B1.symm.le) (fm 54 hB1_ind) (fm 12 h46) (fm 12 hz_le)) (f4 (fm 2 hw_W1) (fm 12 he0') (fm 6 hm_ge2) (fm 6 hpr)) (f4 (fm 6 hhy3) (fm 10 hhw3) (fm 12 hx_b) (fm 24 hmx_eq.le))) (by ring)
        · rw [hm] at hmx_eq
          rcases pos_or_zero p with ⟨hp1, hpif⟩ | ⟨hp0, hpif⟩
          · exact fc (11+24*b1_0+12*b1_k2+27*b1_sl+12*b2p+18*qv) (f4 (f4 (fm 12 heA.le) (fm 18 hrem'.le) (fm 5 hb1sl_lo) (fm 12 heB1.le)) (f4 (fm 54 hs0B1.symm.le) (fm 54 hB1_ind) (fm 12 h46) (fm 12 hz_le)) (f4 (fm 2 hw_W1) (fm 12 he0') (fm 12 hm_ge2) (fm 6 hhy3)) (f4 (fm 10 hhw3) (fm 12 hx_b) (fm 24 hmx_eq.le) (fm 18 hp1))) (by ring)
          · rcases pos_or_zero qv with ⟨hq1, hqif⟩ | ⟨hq0, hqif⟩
            · rw [hpif, hqif] at hk_eq; exact fc (2*b1_0+2*b1_k2+4*b1_sl+2*b2p+5*p+2*s0_B1) (f4 (f4 (fm 2 heA.le) (fm 4 hrem'.le) (fm 2 hB1_sum.le) (fm 2 heB1.le)) (f4 (fm 6 hs0B1.symm.le) (fm 8 hB1_ind) (fm 2 h46) (fm 2 hz_le)) (f4 (fm 2 he0') hhy3 (fm 2 hhw3) (fm 2 hx_b)) (f3 (fm 4 hmx_eq.le) (fm 5 hq1) (fm 2 hk_eq.le))) (by ring)
            · rw [hpif, hqif] at hk_eq
              rcases min2_cases (b1_k2 + b1_t3) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h2] at hs2B1; exact fc (4+2*b1_0+7*b1_k2+b2p) (f4 (f4 heA.le (fm 4 hrem'.symm.le) (fm 5 hB1_sum.symm.le) (fm 3 hb1sl_lo)) (f4 heB1.le (fm 10 hs0B1.symm.le) (fm 10 hB1_ind) hxy) (f4 h46 hz_le he0' hhw3) (fm 11 h1.le)) (by ring)
              · rw [h2] at hs2B1; exact fc (2*b1_0+4*b1_sc+3*b1_sl+3*b1_t3+b2p) (f3 (f4 heA.le (fm 6 hrem'.le) (fm 5 hB1_sum.le) heB1.le) (f4 hxy h46 hz_le he0') (fa hhw3 (fm 6 h1.symm.le))) (by ring)
              · rw [h2] at hs2B1; exact fc (2*b1_0+2*b1_sc+b1_sl+6*b1_t3+b2p) (f3 (f4 heA.le (fm 6 hrem'.le) (fm 2 hB1_sum.le) heB1.le) (f4 hxy h46 hz_le hw_W1) (fa he0' (fm 3 h1))) (by ring)
      · exact fc (17+24*b1_0+12*b1_k2+27*b1_sl+12*b2p+18*p+18*qv) (f4 (f4 (fm 12 heA.le) (fm 18 hrem'.le) (fm 5 hb1sl_lo) (fm 12 heB1.le)) (f4 (fm 54 hs0B1.symm.le) (fm 54 hB1_ind) (fm 12 h46) (fm 12 hz_le)) (f4 (fm 2 hw_W1) (fm 12 he0') (fm 12 hm_ge2) (fm 6 hhy3)) (fa (fm 10 hhw3) (fm 12 hx_b))) (by ring)
    · have hnk := h_nk4 rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := a_profile_0 k2 t3 sl sc (a_rem_eq hA_sum rfl)
      have hs0_6 : s0_A = 6 := hs0A
      have h6 : 6 ≤ e0 := (h6a hs0_6).2 (by decide)
      exact fc 0 (fa h6 hnk) (by ring)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma exists_card_eq_edgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ edgeCount G T ≤ edgeCount G S := by
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hk
  exact ⟨T, hTS, hTc, edgeCount_mono G hTS⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b2_b1_structural_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    {v : V} {A B A0 A2 A3 Asl Asc B2 B1 B2s B2p : Finset V} {k2 : ℕ}
    (hv_adj : ∀ u ∈ A, G.Adj v u) (hv_notB : v ∉ B) (hAB_disj : Disjoint A B)
    (hA0A : A0 ⊆ A) (hA2A : A2 ⊆ A) (hA3A : A3 ⊆ A) (hAslA : Asl ⊆ A) (hAscA : Asc ⊆ A)
    (hA2c : A2.card = 2 * k2)
    (hp2 : ∀ u ∈ A2, ∃ u' ∈ A2, u' ≠ u ∧ G.Adj u u' ∧ ∀ z ∈ A, G.Adj u z → z = u')
    (hp3 : ∀ u ∈ A3, ∃ x ∈ A3, ∃ y ∈ A3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y)
    (hpsc : ∀ c ∈ Asc, 2 ≤ (G.neighborFinset c ∩ A).card)
    (hpsl : ∀ l ∈ Asl, ∃ c ∈ Asc, G.Adj l c ∧ 2 ≤ (G.neighborFinset c ∩ A).card)
    (hApart : ∀ u ∈ A, u ∈ A0 ∨ u ∈ A2 ∨ u ∈ A3 ∨ u ∈ Asl ∨ u ∈ Asc)
    (hB2B : B2 ⊆ B) (hB2_ge2 : ∀ b ∈ B2, 2 ≤ (G.neighborFinset b ∩ A).card)
    (hB1B : B1 ⊆ B) (hB1_eq1 : ∀ z ∈ B1, (G.neighborFinset z ∩ A).card = 1)
    (hB2sB2 : B2s ⊆ B2) (hB2s_sub : ∀ b ∈ B2s, G.neighborFinset b ∩ A ⊆ A0)
    (hB2pB2 : B2p ⊆ B2) (hB2p_nsub : ∀ b ∈ B2p, ¬ (G.neighborFinset b ∩ A ⊆ A0)) :
    (∀ b ∈ B2p, (G.neighborFinset b ∩ A).card = 2) ∧
    (1 ≤ B2p.card → 1 ≤ k2) ∧
    (∀ b ∈ B2s, G.neighborFinset b ∩ A = G.neighborFinset b ∩ A0) ∧
    (∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card) ∧
    edgeCount G B2 = 0 ∧
    crossSum G B2 B1 = 0 ∧
    (∀ z ∈ B1, ∃ a ∈ A, G.Adj z a) ∧
    (∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 →
      ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2) ∧
    P4FreeOn G B1 := by
  have hv_ne : ∀ u ∈ A, v ≠ u := fun u hu => G.ne_of_adj (hv_adj u hu)
  have hneBA : ∀ p ∈ B, ∀ a ∈ A, p ≠ a := fun p hp a ha h => Finset.disjoint_right.mp hAB_disj hp (h ▸ ha)
  have hneBv : ∀ p ∈ B, p ≠ v := fun p hp h => hv_notB (h ▸ hp)
  have hB2_no_A3 : ∀ b ∈ B2, ∀ a ∈ A3, ¬ G.Adj b a := by
    intro b hb a ha hba
    obtain ⟨w, hw, hwa⟩ := exists_mem_ne (hB2_ge2 b hb) a
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
    obtain ⟨x, hx3, y, hy3, hxa, hya, hxy, hax, hay, _⟩ := hp3 a ha
    by_cases hwx : w = x
    · subst w
      exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) a (hA3A ha)) (hneBA b (hB2B hb) y (hA3A hy3)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) x (hA3A hx3))
        hya.symm (hv_ne a (hA3A ha)).symm hxa.symm
        (hv_ne y (hA3A hy3)).symm hxy.symm (hv_ne x (hA3A hx3))
        hba hay (hv_adj y (hA3A hy3)).symm (hv_adj x (hA3A hx3)) hbw.symm)
    · exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) a (hA3A ha)) (hneBA b (hB2B hb) x (hA3A hx3)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
        hxa.symm (hv_ne a (hA3A ha)).symm hwa.symm
        (hv_ne x (hA3A hx3)).symm (Ne.symm hwx) (hv_ne w hwA)
        hba hax (hv_adj x (hA3A hx3)).symm (hv_adj w hwA) hbw.symm)
  have hB2_no_Asc : ∀ b ∈ B2, ∀ c ∈ Asc, ¬ G.Adj b c := by
    intro b hb c hc hbc
    obtain ⟨w, hw, hwc⟩ := exists_mem_ne (hB2_ge2 b hb) c
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
    obtain ⟨l, hl, hlw⟩ := exists_mem_ne (hpsc c hc) w
    have hlA : l ∈ A := (Finset.mem_inter.mp hl).2
    have hcl : G.Adj c l := (SimpleGraph.mem_neighborFinset G c l).mp (Finset.mem_inter.mp hl).1
    exact hfree (five_cycle_of_vertices
      (hneBA b (hB2B hb) c (hAscA hc)) (hneBA b (hB2B hb) l hlA) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
      (G.ne_of_adj hcl) (hv_ne c (hAscA hc)).symm hwc.symm
      (hv_ne l hlA).symm hlw (hv_ne w hwA)
      hbc hcl (hv_adj l hlA).symm (hv_adj w hwA) hbw.symm)
  have hB2_no_Asl : ∀ b ∈ B2, ∀ l ∈ Asl, ¬ G.Adj b l := by
    intro b hb l hl hbl
    obtain ⟨c, hcAsc, hlc, _⟩ := hpsl l hl
    obtain ⟨w, hw, hwl⟩ := exists_mem_ne (hB2_ge2 b hb) l
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
    by_cases hwc : w = c
    · subst w; exact hB2_no_Asc b hb c hcAsc hbw
    · exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) l (hAslA hl)) (hneBA b (hB2B hb) c (hAscA hcAsc)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
        (G.ne_of_adj hlc) (hv_ne l (hAslA hl)).symm hwl.symm
        (hv_ne c (hAscA hcAsc)).symm (Ne.symm hwc) (hv_ne w hwA)
        hbl hlc (hv_adj c (hAscA hcAsc)).symm (hv_adj w hwA) hbw.symm)
  have hB2_A2_pair : ∀ b ∈ B2, ∀ u ∈ A2, G.Adj b u →
      ∃ u' ∈ A2, u' ≠ u ∧ G.neighborFinset b ∩ A = {u, u'} := by
    intro b hb u hu hbu
    obtain ⟨u', hu'2, hu'u, huu', _⟩ := hp2 u hu
    have hsub : G.neighborFinset b ∩ A ⊆ {u, u'} := by
      intro w hw
      have hwA := (Finset.mem_inter.mp hw).2
      have hbw := (SimpleGraph.mem_neighborFinset G b w).mp (Finset.mem_inter.mp hw).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      exact hfree (five_cycle_of_vertices
        (hneBA b (hB2B hb) u (hA2A hu)) (hneBA b (hB2B hb) u' (hA2A hu'2)) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) w hwA)
        hu'u.symm (hv_ne u (hA2A hu)).symm hnot.1.symm
        (hv_ne u' (hA2A hu'2)).symm hnot.2.symm (hv_ne w hwA)
        hbu huu' (hv_adj u' (hA2A hu'2)).symm (hv_adj w hwA) hbw.symm)
    have heq : G.neighborFinset b ∩ A = {u, u'} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hu'u.symm]; exact hB2_ge2 b hb)
    exact ⟨u', hu'2, hu'u, heq⟩
  have hB2p_deg2 : ∀ b ∈ B2p, (G.neighborFinset b ∩ A).card = 2 := by
    intro b hb
    have hb2 := hB2pB2 hb
    have hex : ∃ a ∈ G.neighborFinset b ∩ A, a ∉ A0 := by
      by_contra hno; push Not at hno; exact hB2p_nsub b hb hno
    obtain ⟨a, ha, ha_not0⟩ := hex
    have haA := (Finset.mem_inter.mp ha).2
    have hba := (SimpleGraph.mem_neighborFinset G b a).mp (Finset.mem_inter.mp ha).1
    rcases hApart a haA with h0 | h2 | h3 | hsl | hsc
    · exact False.elim (ha_not0 h0)
    · obtain ⟨u', _, hu'a, heq⟩ := hB2_A2_pair b hb2 a h2 hba
      rw [heq, Finset.card_pair hu'a.symm]
    · exact False.elim (hB2_no_A3 b hb2 a h3 hba)
    · exact False.elim (hB2_no_Asl b hb2 a hsl hba)
    · exact False.elim (hB2_no_Asc b hb2 a hsc hba)
  have hB2p_k2_pos : 1 ≤ B2p.card → 1 ≤ k2 := by
    intro hpos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B2p.card)
    have hb2 := hB2pB2 hb
    have hex : ∃ a ∈ G.neighborFinset b ∩ A, a ∉ A0 := by
      by_contra hno; push Not at hno; exact hB2p_nsub b hb hno
    obtain ⟨a, ha, ha_not0⟩ := hex
    have haA := (Finset.mem_inter.mp ha).2
    have hba := (SimpleGraph.mem_neighborFinset G b a).mp (Finset.mem_inter.mp ha).1
    rcases hApart a haA with h0 | h2 | h3 | hsl | hsc
    · exact False.elim (ha_not0 h0)
    · have : 0 < A2.card := Finset.card_pos.mpr ⟨a, h2⟩; omega
    · exact False.elim (hB2_no_A3 b hb2 a h3 hba)
    · exact False.elim (hB2_no_Asl b hb2 a hsl hba)
    · exact False.elim (hB2_no_Asc b hb2 a hsc hba)
  have hB2s_nbr_eq : ∀ b ∈ B2s, G.neighborFinset b ∩ A = G.neighborFinset b ∩ A0 := by
    intro b hb
    have hsub := hB2s_sub b hb
    ext a; simp only [Finset.mem_inter]
    constructor
    · intro h; exact ⟨h.1, hsub (Finset.mem_inter.mpr h)⟩
    · intro h; exact ⟨h.1, hA0A h.2⟩
  have hdeg2_B2s : ∀ b ∈ B2s, 2 ≤ (G.neighborFinset b ∩ A0).card := by
    intro b hb; rw [← hB2s_nbr_eq b hb]; exact hB2_ge2 b (hB2sB2 hb)
  have hB2_no_B21 : ∀ b ∈ B2, ∀ z ∈ B2 ∪ B1, ¬ G.Adj b z := by
    intro b hb z hz hbz
    have hz1 : 1 ≤ (G.neighborFinset z ∩ A).card := by
      rw [Finset.mem_union] at hz
      rcases hz with h | h
      · have := hB2_ge2 z h; omega
      · have := hB1_eq1 z h; omega
    obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z ∩ A).card)
    obtain ⟨a1, ha1, h12⟩ := exists_mem_ne (hB2_ge2 b hb) a2
    have ha1A := (Finset.mem_inter.mp ha1).2
    have ha2A := (Finset.mem_inter.mp ha2).2
    have hba1 := (SimpleGraph.mem_neighborFinset G b a1).mp (Finset.mem_inter.mp ha1).1
    have hza2 := (SimpleGraph.mem_neighborFinset G z a2).mp (Finset.mem_inter.mp ha2).1
    have hzB : z ∈ B := by rw [Finset.mem_union] at hz; rcases hz with h | h; exact hB2B h; exact hB1B h
    exact hfree (five_cycle_of_vertices
      (G.ne_of_adj hbz) (hneBA b (hB2B hb) a2 ha2A) (hneBv b (hB2B hb)) (hneBA b (hB2B hb) a1 ha1A)
      (hneBA z hzB a2 ha2A) (hneBv z hzB) (hneBA z hzB a1 ha1A)
      (hv_ne a2 ha2A).symm h12.symm (hv_ne a1 ha1A)
      hbz hza2 (hv_adj a2 ha2A).symm (hv_adj a1 ha1A) hba1.symm)
  have heB2 : edgeCount G B2 = 0 :=
    (edgeCount_eq_zero_iff G B2).mpr fun a ha b hb => hB2_no_B21 a ha b (Finset.mem_union_left B1 hb)
  have hcB2B1 : crossSum G B2 B1 = 0 :=
    (crossSum_eq_zero_iff G B2 B1).mpr fun a ha b hb => hB2_no_B21 a ha b (Finset.mem_union_right B2 hb)
  have hB1_uniqA : ∀ z ∈ B1, ∃ a ∈ A, G.Adj z a := by
    intro z hz
    have h1 := hB1_eq1 z hz
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z ∩ A).card)
    exact ⟨a, (Finset.mem_inter.mp ha).2, (SimpleGraph.mem_neighborFinset G z a).mp (Finset.mem_inter.mp ha).1⟩
  have hB1_sameA : ∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 →
      ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2 := by
    intro z1 hz1 z2 hz2 hz12 a1 ha1 a2 ha2 he1 he2
    by_contra h12
    exact hfree (five_cycle_of_vertices
      (G.ne_of_adj hz12) (hneBA z1 (hB1B hz1) a2 ha2) (hneBv z1 (hB1B hz1)) (hneBA z1 (hB1B hz1) a1 ha1)
      (hneBA z2 (hB1B hz2) a2 ha2) (hneBv z2 (hB1B hz2)) (hneBA z2 (hB1B hz2) a1 ha1)
      (hv_ne a2 ha2).symm (Ne.symm h12) (hv_ne a1 ha1)
      hz12 he2 (hv_adj a2 ha2).symm (hv_adj a1 ha1) he1.symm)
  have hP4B1 : P4FreeOn G B1 := by
    intro z1 h1 z2 h2 z3 h3 z4 h4 d12 d13 d14 d23 d24 d34 e12 e23 e34
    obtain ⟨a1, ha1, hz1a⟩ := hB1_uniqA z1 h1
    obtain ⟨a2, ha2, hz2a⟩ := hB1_uniqA z2 h2
    obtain ⟨a3, ha3, hz3a⟩ := hB1_uniqA z3 h3
    obtain ⟨a4, ha4, hz4a⟩ := hB1_uniqA z4 h4
    have eq12 := hB1_sameA z1 h1 z2 h2 e12 a1 ha1 a2 ha2 hz1a hz2a
    have eq23 := hB1_sameA z2 h2 z3 h3 e23 a2 ha2 a3 ha3 hz2a hz3a
    have eq34 := hB1_sameA z3 h3 z4 h4 e34 a3 ha3 a4 ha4 hz3a hz4a
    subst eq12; subst eq23; subst eq34
    have hne : ∀ z ∈ B1, a1 ≠ z := fun z hz h => Finset.disjoint_left.mp hAB_disj ha1 (hB1B (h ▸ hz))
    exact hfree (five_cycle_of_vertices
      (hne z1 h1) (hne z2 h2) (hne z3 h3) (hne z4 h4)
      d12 d13 d14 d23 d24 d34 hz1a.symm e12 e23 e34 hz4a)
  exact ⟨hB2p_deg2, hB2p_k2_pos, hB2s_nbr_eq, hdeg2_B2s, heB2, hcB2B1, hB1_uniqA, hB1_sameA, hP4B1⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma b0_independence_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (halpha : ∀ I : Finset V, I.card = 8 → 1 ≤ edgeCount G I)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    {A B0 IA0 IA1 IA2 : Finset V} {s0_A s1_A s2_A : ℕ}
    (hdisj_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, Disjoint S1 S2)
    (hcross_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, crossSum G S1 S2 = 0)
    (hIA0A : IA0 ⊆ A) (hIA0c : IA0.card = s0_A) (hIA0e : edgeCount G IA0 = 0)
    (hIA1A : IA1 ⊆ A) (hIA1c : IA1.card = s1_A) (hIA1e : edgeCount G IA1 ≤ 1)
    (hIA2A : IA2 ⊆ A) (hIA2c : IA2.card = s2_A) (hIA2e : edgeCount G IA2 ≤ 2)
    (hs0_le : s0_A ≤ 7) :
    (s0_A + (if 5 ≤ B0.card then 2 else if 1 ≤ B0.card then 1 else 0) ≤ 7) ∧
    (edgeCount G B0 = 0 → s0_A + B0.card ≤ 7 ∧ s1_A + B0.card ≤ 8 ∧ s2_A + B0.card ≤ 8) ∧
    (B0.card = 4 → 6 ≤ s1_A → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card) ∧
    (1 ≤ edgeCount G B0 → 2 ≤ B0.card ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → B0.card ≤ 4 ∧ (3 ≤ B0.card → B0.card * (B0.card - 1) / 2 ≤ edgeCount G B0)) ∧
      (s1_A = 6 → B0.card = 3 → 2 ≤ edgeCount G B0) ∧
      (s1_A = 6 → B0.card = 4 → 4 ≤ edgeCount G B0) ∧
      (s1_A + B0.card = 9 → 2 ≤ edgeCount G B0) ∧
      (s0_A + B0.card = 9 → 3 ≤ edgeCount G B0)) := by
  have hB0_s0 : s0_A + (if 5 ≤ B0.card then 2 else if 1 ≤ B0.card then 1 else 0) ≤ 7 := by
    by_cases h5 : 5 ≤ B0.card
    · rw [if_pos h5]
      obtain ⟨u1, hu1, u2, hu2, hu12, hnot12⟩ := exists_non_adj_of_five hfree h5
      have hsub2 : ({u1, u2} : Finset V) ⊆ B0 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      have he2 : edgeCount G {u1, u2} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact G.ne_of_adj hpq rfl
        · exact hnot12 hpq
        · exact hnot12 hpq.symm
        · exact G.ne_of_adj hpq rfl
      have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2)
      rw [hIA0e, he2, hcross_AB0 IA0 hIA0A {u1, u2} hsub2] at hU
      have hUc : (IA0 ∪ {u1, u2}).card = s0_A + 2 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2), hIA0c, Finset.card_pair hu12]
      by_contra hgt; push Not at hgt
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0 ∪ {u1, u2}) (k := 8) (by omega)
      have := halpha T hTc; omega
    · rw [if_neg h5]
      by_cases h1 : 1 ≤ B0.card
      · rw [if_pos h1]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
        have hsub1 : ({u} : Finset V) ⊆ B0 := Finset.singleton_subset_iff.mpr hu
        have he1 : edgeCount G {u} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
          rw [Finset.mem_singleton] at hp hq; subst p; subst q; exact G.ne_of_adj hpq rfl
        have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A {u} hsub1)
        rw [hIA0e, he1, hcross_AB0 IA0 hIA0A {u} hsub1] at hU
        have hUc : (IA0 ∪ {u}).card = s0_A + 1 := by
          rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A {u} hsub1), hIA0c, Finset.card_singleton]
        by_contra hgt; push Not at hgt
        obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0 ∪ {u}) (k := 8) (by omega)
        have := halpha T hTc; omega
      · rw [if_neg h1]; omega
  have he0_zero : edgeCount G B0 = 0 → s0_A + B0.card ≤ 7 ∧ s1_A + B0.card ≤ 8 ∧ s2_A + B0.card ≤ 8 := by
    intro he0z
    refine ⟨?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl)
      rw [hIA0e, he0z, hcross_AB0 IA0 hIA0A B0 Finset.Subset.rfl] at hU
      have hUc : (IA0 ∪ B0).card = s0_A + B0.card := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl), hIA0c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0 ∪ B0) (k := 8) (by omega)
      have := halpha T hTc; omega
    · by_contra hgt; push Not at hgt
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl)
      rw [he0z, hcross_AB0 IA1 hIA1A B0 Finset.Subset.rfl] at hU
      have hUc : (IA1 ∪ B0).card = s1_A + B0.card := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl), hIA1c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA1 ∪ B0) (k := 9) (by omega)
      have := hthmA T hTc; omega
    · by_contra hgt; push Not at hgt
      have hU := edgeCount_union G (hdisj_AB0 IA2 hIA2A B0 Finset.Subset.rfl)
      rw [he0z, hcross_AB0 IA2 hIA2A B0 Finset.Subset.rfl] at hU
      have hUc : (IA2 ∪ B0).card = s2_A + B0.card := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA2 hIA2A B0 Finset.Subset.rfl), hIA2c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA2 ∪ B0) (k := 9) (by omega)
      have := hthmA T hTc; omega
  have hmindeg2_4 : B0.card = 4 → 6 ≤ s1_A → ∀ u ∈ B0, 2 ≤ (G.neighborFinset u ∩ B0).card := by
    intro hb4 hs1 u hu
    by_contra hlt; push Not at hlt
    let Non := (B0.erase u) \ (G.neighborFinset u ∩ B0)
    have hNonc : 2 ≤ Non.card := by
      have hsub : G.neighborFinset u ∩ B0 ⊆ B0.erase u := fun t ht => by
        have ht' := Finset.mem_inter.mp ht
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u t).mp ht'.1)).symm, ht'.2⟩
      have h1 : Non.card = (B0.erase u).card - (G.neighborFinset u ∩ B0).card := Finset.card_sdiff_of_subset hsub
      have h2 := Finset.card_erase_add_one hu
      omega
    obtain ⟨x, hxN, y, hyN, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Non.card)
    have hx_er := (Finset.mem_sdiff.mp hxN).1; have hy_er := (Finset.mem_sdiff.mp hyN).1
    have hxB0 := Finset.mem_of_mem_erase hx_er; have hyB0 := Finset.mem_of_mem_erase hy_er
    have hxu := Finset.ne_of_mem_erase hx_er; have hyu := Finset.ne_of_mem_erase hy_er
    have hnot_ux : ¬ G.Adj u x := fun h =>
      (Finset.mem_sdiff.mp hxN).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr h, hxB0⟩)
    have hnot_uy : ¬ G.Adj u y := fun h =>
      (Finset.mem_sdiff.mp hyN).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u y).mpr h, hyB0⟩)
    let T3 : Finset V := {u, x, y}
    have hT3B0 : T3 ⊆ B0 := by
      intro t ht; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hT3c : T3.card = 3 := by
      simp only [T3]; rw [Finset.card_insert_of_notMem (by simp [hxu.symm, hyu.symm]), Finset.card_pair hxy]
    have hT3e : edgeCount G T3 ≤ 1 := by
      have hu_not : u ∉ ({x, y} : Finset V) := by simp [hxu.symm, hyu.symm]
      have hsp := edgeCount_insert G (x := u) (S := {x, y}) hu_not
      have hu0 : (G.neighborFinset u ∩ {x, y}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; have ht' := Finset.mem_inter.mp ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
        rcases ht'.2 with htx | hty
        · rw [htx] at ht'; exact hnot_ux ((SimpleGraph.mem_neighborFinset G u x).mp ht'.1)
        · rw [hty] at ht'; exact hnot_uy ((SimpleGraph.mem_neighborFinset G u y).mp ht'.1)
      have hxye : edgeCount G {x, y} ≤ 1 := by
        have := two_mul_edgeCount_le G {x, y}; rw [Finset.card_pair hxy] at this; omega
      change edgeCount G (insert u {x, y}) ≤ 1; omega
    have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A T3 hT3B0)
    rw [hcross_AB0 IA1 hIA1A T3 hT3B0] at hU
    have hUc : (IA1 ∪ T3).card = s1_A + 3 := by
      rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A T3 hT3B0), hIA1c, hT3c]
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA1 ∪ T3) (k := 9) (by omega)
    have := hthmA T hTc; omega
  have he0_pos : 1 ≤ edgeCount G B0 → 2 ≤ B0.card ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → B0.card ≤ 4 ∧ (3 ≤ B0.card → B0.card * (B0.card - 1) / 2 ≤ edgeCount G B0)) ∧
      (s1_A = 6 → B0.card = 3 → 2 ≤ edgeCount G B0) ∧
      (s1_A = 6 → B0.card = 4 → 4 ≤ edgeCount G B0) ∧
      (s1_A + B0.card = 9 → 2 ≤ edgeCount G B0) ∧
      (s0_A + B0.card = 9 → 3 ≤ edgeCount G B0) := by
    intro h1
    have hb2 : 2 ≤ B0.card := by
      have hle := two_mul_edgeCount_le G B0
      by_contra hlt
      have hmul0 : B0.card * (B0.card - 1) = 0 := by
        rcases (show B0.card = 0 ∨ B0.card = 1 by omega) with h0 | h1'
        · rw [h0]
        · rw [h1']
      omega
    have hs06 : s0_A ≤ 6 := by
      have := hB0_s0; by_cases h5 : 5 ≤ B0.card <;> simp [h5, show 1 ≤ B0.card by omega] at this <;> omega
    have hs16 : s1_A ≤ 6 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T2, hT2B0, hT2c⟩ := Finset.exists_subset_card_eq hb2
      have hT2e : edgeCount G T2 ≤ 1 := by
        have := two_mul_edgeCount_le G T2; rw [hT2c] at this; omega
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A T2 hT2B0)
      rw [hcross_AB0 IA1 hIA1A T2 hT2B0] at hU
      have hUc : (IA1 ∪ T2).card = s1_A + 2 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A T2 hT2B0), hIA1c, hT2c]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA1 ∪ T2) (k := 9) (by omega)
      have := hthmA T hTc; omega
    have hs27 : s2_A ≤ 7 := by
      by_contra hgt; push Not at hgt
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
      have hsub1 : ({u} : Finset V) ⊆ B0 := Finset.singleton_subset_iff.mpr hu
      have he1 : edgeCount G {u} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
        rw [Finset.mem_singleton] at hp hq; subst p; subst q; exact G.ne_of_adj hpq rfl
      have hU := edgeCount_union G (hdisj_AB0 IA2 hIA2A {u} hsub1)
      rw [he1, hcross_AB0 IA2 hIA2A {u} hsub1] at hU
      have hUc : (IA2 ∪ {u}).card = s2_A + 1 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA2 hIA2A {u} hsub1), hIA2c, Finset.card_singleton]
      obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA2 ∪ {u}) (k := 9) (by omega)
      have := hthmA T hTc; omega
    refine ⟨hb2, hs06, hs16, hs27, ?_, ?_, ?_, ?_, ?_⟩
    · intro hs0eq
      have hb4 : B0.card ≤ 4 := by
        by_contra hgt; have := hB0_s0; simp [show 5 ≤ B0.card by omega] at this; omega
      refine ⟨hb4, fun _ => ?_⟩
      have hcliq : IsCliqueOn G B0 := by
        intro u1 hu1 u2 hu2 hu12
        by_contra hnot
        have hsub2 : ({u1, u2} : Finset V) ⊆ B0 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
        have he2 : edgeCount G {u1, u2} = 0 := (edgeCount_eq_zero_iff G _).mpr fun p hp q hq hpq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact G.ne_of_adj hpq rfl
          · exact hnot hpq
          · exact hnot hpq.symm
          · exact G.ne_of_adj hpq rfl
        have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2)
        rw [hIA0e, he2, hcross_AB0 IA0 hIA0A {u1, u2} hsub2] at hU
        have hUc : (IA0 ∪ {u1, u2}).card = 8 := by
          rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A {u1, u2} hsub2), hIA0c, Finset.card_pair hu12]; omega
        have := halpha (IA0 ∪ {u1, u2}) hUc; omega
      have := two_mul_edgeCount_of_clique G hcliq; omega
    · intro hs1eq hb3
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl)
      rw [hcross_AB0 IA1 hIA1A B0 Finset.Subset.rfl] at hU
      have hUc : (IA1 ∪ B0).card = 9 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl), hIA1c]; omega
      have := hthmA (IA1 ∪ B0) hUc; omega
    · intro hs1eq hb4
      have h2e := two_mul_edgeCount G B0
      unfold degSum at h2e
      have h8 : 8 ≤ ∑ u ∈ B0, (G.neighborFinset u ∩ B0).card := by
        calc 8 = B0.card * 2 := by omega
          _ = ∑ _u ∈ B0, 2 := by simp
          _ ≤ ∑ u ∈ B0, (G.neighborFinset u ∩ B0).card :=
            Finset.sum_le_sum fun u hu => hmindeg2_4 hb4 (by omega) u hu
      omega
    · intro h9
      have hU := edgeCount_union G (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl)
      rw [hcross_AB0 IA1 hIA1A B0 Finset.Subset.rfl] at hU
      have hUc : (IA1 ∪ B0).card = 9 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA1 hIA1A B0 Finset.Subset.rfl), hIA1c]; omega
      have := hthmA (IA1 ∪ B0) hUc; omega
    · intro h9
      have hU := edgeCount_union G (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl)
      rw [hIA0e, hcross_AB0 IA0 hIA0A B0 Finset.Subset.rfl] at hU
      have hUc : (IA0 ∪ B0).card = 9 := by
        rw [Finset.card_union_of_disjoint (hdisj_AB0 IA0 hIA0A B0 Finset.Subset.rfl), hIA0c]; omega
      have := hthmA (IA0 ∪ B0) hUc; omega
  exact ⟨hB0_s0, he0_zero, hmindeg2_4, he0_pos⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma tight_8_5_1_special {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    {A B A0 A2 A3 Asl Asc B2 B1 B0 B2s : Finset V}
    (hAB_disj : Disjoint A B) (hd_10 : Disjoint B1 B0) (hd_20 : Disjoint B2 B0) (hd_21 : Disjoint B2 B1)
    (hB0B : B0 ⊆ B) (hB1B : B1 ⊆ B) (hB2sB2 : B2s ⊆ B2) (hB2sB : B2s ⊆ B)
    (hA0A : A0 ⊆ A) (hA3A : A3 ⊆ A)
    (hA0c : A0.card = 5) (hA2c : A2.card = 0) (hAslc : Asl.card = 0) (hAscc : Asc.card = 0)
    (hp0 : ∀ u ∈ A0, ∀ w ∈ A, ¬ G.Adj u w)
    (hp3 : ∀ u ∈ A3, ∃ x ∈ A3, ∃ y ∈ A3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y)
    (hApart : ∀ u ∈ A, u ∈ A0 ∨ u ∈ A2 ∨ u ∈ A3 ∨ u ∈ Asl ∨ u ∈ Asc)
    (hB1_uniqA : ∀ z ∈ B1, ∃ a ∈ A, G.Adj z a)
    (hB1_sameA : ∀ z1 ∈ B1, ∀ z2 ∈ B1, G.Adj z1 z2 →
      ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj z1 a1 → G.Adj z2 a2 → a1 = a2)
    (hB1_eq1 : ∀ z ∈ B1, (G.neighborFinset z ∩ A).card = 1)
    (hb0_1 : B0.card = 1) (hb1_2 : B1.card = 2) (heB1_1 : edgeCount G B1 = 1) :
    crossSum G B0 B1 = 0 ∨ crossSum G B2s A0 + crossSum G B0 B2s ≤ 5 * B2s.card := by
  obtain ⟨z1, z2, hz12, hB1eq⟩ := Finset.card_eq_two.mp hb1_2
  have hB1cliq : IsCliqueOn G B1 := clique_of_two_mul_edgeCount_eq G (by rw [hb1_2, heB1_1])
  have hz1 : z1 ∈ B1 := by rw [hB1eq]; simp
  have hz2 : z2 ∈ B1 := by rw [hB1eq]; simp
  have hez12 : G.Adj z1 z2 := hB1cliq z1 hz1 z2 hz2 hz12
  obtain ⟨a, haA, hz1a⟩ := hB1_uniqA z1 hz1
  obtain ⟨a', ha'A, hz2a'⟩ := hB1_uniqA z2 hz2
  have ha_eq : a = a' := hB1_sameA z1 hz1 z2 hz2 hez12 a haA a' ha'A hz1a hz2a'
  subst ha_eq
  rcases hApart a haA with ha0 | ha2 | ha3 | hasl | hasc
  · by_cases hw0 : crossSum G B0 B1 = 0
    · exact Or.inl hw0
    · right
      obtain ⟨u, hB0eq⟩ := Finset.card_eq_one.mp hb0_1
      have huB0 : u ∈ B0 := by rw [hB0eq]; simp
      have hex_z : ∃ p ∈ B1, ∃ q ∈ B1, p ≠ q ∧ G.Adj p q ∧ G.Adj u p ∧ G.Adj p a ∧ G.Adj q a := by
        have hpos : 0 < (G.neighborFinset u ∩ B1).card := by
          unfold crossSum at hw0
          rw [hB0eq, Finset.sum_singleton] at hw0; omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
        have hpB1 := (Finset.mem_inter.mp hp).2
        have hup := (SimpleGraph.mem_neighborFinset G u p).mp (Finset.mem_inter.mp hp).1
        rw [hB1eq] at hpB1; simp only [Finset.mem_insert, Finset.mem_singleton] at hpB1
        rcases hpB1 with hp1 | hp2
        · rw [hp1] at hup; exact ⟨z1, hz1, z2, hz2, hz12, hez12, hup, hz1a, hz2a'⟩
        · rw [hp2] at hup; exact ⟨z2, hz2, z1, hz1, hz12.symm, hez12.symm, hup, hz2a', hz1a⟩
      obtain ⟨p, hpB1, q, hqB1, hpq, hepq, hup, hpa, hqa⟩ := hex_z
      have hno_ba : ∀ b ∈ B2s, G.Adj u b → ¬ G.Adj b a := by
        intro b hb hub hba
        have hne01 : ∀ t ∈ B1, u ≠ t := fun t ht h => Finset.disjoint_right.mp hd_10 huB0 (h ▸ ht)
        have hne0A : u ≠ a := fun h => Finset.disjoint_right.mp hAB_disj (hB0B huB0) (h ▸ haA)
        have hne02 : u ≠ b := fun h => Finset.disjoint_left.mp (hd_20.mono_left hB2sB2) hb (h ▸ huB0)
        have hne1A : ∀ t ∈ B1, t ≠ a := fun t ht h => Finset.disjoint_right.mp hAB_disj (hB1B ht) (h ▸ haA)
        have hne12 : ∀ t ∈ B1, t ≠ b := fun t ht h => Finset.disjoint_left.mp (hd_21.mono_left hB2sB2) hb (h ▸ ht)
        have hne2A : b ≠ a := fun h => Finset.disjoint_right.mp hAB_disj (hB2sB hb) (h ▸ haA)
        exact hfree (five_cycle_of_vertices
          (hne01 p hpB1) (hne01 q hqB1) hne0A hne02
          hpq (hne1A p hpB1) (hne12 p hpB1)
          (hne1A q hqB1) (hne12 q hqB1) hne2A.symm
          hup hepq hqa hba.symm hub.symm)
      have hstep_b : ∀ b ∈ B2s, (G.neighborFinset b ∩ A0).card + (G.neighborFinset b ∩ B0).card ≤ 5 := by
        intro b hb
        by_cases hub : G.Adj u b
        · have hsub : G.neighborFinset b ∩ A0 ⊆ A0.erase a := fun t ht => by
            have ht' := Finset.mem_inter.mp ht
            refine Finset.mem_erase.mpr ⟨?_, ht'.2⟩
            intro h; rw [h] at ht'; exact hno_ba b hb hub ((SimpleGraph.mem_neighborFinset G b a).mp ht'.1)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha0, hA0c] at h1
          have h2 : (G.neighborFinset b ∩ B0).card ≤ 1 := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset b) (s₂ := B0)); omega
          omega
        · have h2 : (G.neighborFinset b ∩ B0).card = 0 := by
            rw [hB0eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht; have ht' := Finset.mem_inter.mp ht
            have htu : t = u := Finset.mem_singleton.mp ht'.2
            subst t; exact hub ((SimpleGraph.mem_neighborFinset G b u).mp ht'.1).symm
          have h1 : (G.neighborFinset b ∩ A0).card ≤ 5 := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset b) (s₂ := A0)); omega
          omega
      rw [crossSum_comm G B0 B2s]; unfold crossSum
      rw [← Finset.sum_add_distrib]
      calc ∑ b ∈ B2s, ((G.neighborFinset b ∩ A0).card + (G.neighborFinset b ∩ B0).card)
          ≤ ∑ _b ∈ B2s, 5 := Finset.sum_le_sum hstep_b
        _ = 5 * B2s.card := by simp [mul_comm]
  · have : 0 < A2.card := Finset.card_pos.mpr ⟨a, ha2⟩; omega
  · exfalso
    obtain ⟨k2', hk2'3, k3', hk3'3, hk2'a, hk3'a, hk23, hak2', _, hk23_e⟩ := hp3 a ha3
    have hk2'_not0 : k2' ∉ A0 := fun h => hp0 k2' h k3' (hA3A hk3'3) hk23_e
    have hk3'_not0 : k3' ∉ A0 := fun h => hp0 k3' h k2' (hA3A hk2'3) hk23_e.symm
    let K2 : Finset V := {k2', k3'}
    have hK2A : K2 ⊆ A := by
      intro t ht; simp only [K2, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact hA3A hk2'3; exact hA3A hk3'3
    have hd_A0_K2 : Disjoint A0 K2 := by
      rw [Finset.disjoint_right]; intro t ht
      simp only [K2, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact hk2'_not0; exact hk3'_not0
    have hd_AK_B1 : Disjoint (A0 ∪ K2) B1 :=
      (hAB_disj.mono_right hB1B).mono_left (Finset.union_subset hA0A hK2A)
    let S9 := (A0 ∪ K2) ∪ B1
    have hS9c : S9.card = 9 := by
      dsimp only [S9, K2]
      rw [Finset.card_union_of_disjoint hd_AK_B1, Finset.card_union_of_disjoint hd_A0_K2,
        Finset.card_pair hk23, hA0c, hb1_2]
    have ha_not_A0K2 : a ∉ A0 ∪ K2 := by
      simp only [Finset.mem_union, K2, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hp0 a h k2' (hA3A hk2'3) hak2', hk2'a.symm, hk3'a.symm⟩
    have hno_B1_A0K2 : ∀ z' ∈ B1, ∀ t ∈ A0 ∪ K2, ¬ G.Adj z' t := by
      intro z' hz' t ht hzt
      have h1 := hB1_eq1 z' hz'
      have hz'a : G.Adj z' a := by
        rw [hB1eq] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl; exact hz1a; exact hz2a'
      have htA : t ∈ A := Finset.union_subset hA0A hK2A ht
      have hteq : t = a := Finset.card_le_one.mp (by omega : (G.neighborFinset z' ∩ A).card ≤ 1)
        t (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z' t).mpr hzt, htA⟩)
        a (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z' a).mpr hz'a, haA⟩)
      exact ha_not_A0K2 (hteq ▸ ht)
    have hS9e : edgeCount G S9 ≤ 2 := by
      dsimp only [S9]
      rw [edgeCount_union G hd_AK_B1, edgeCount_union G hd_A0_K2]
      have heA0 : edgeCount G A0 = 0 := (edgeCount_eq_zero_iff G A0).mpr fun p hp q hq => hp0 p hp q (hA0A hq)
      have hcA0K2 : crossSum G A0 K2 = 0 := (crossSum_eq_zero_iff G A0 K2).mpr fun p hp q hq => hp0 p hp q (hK2A hq)
      have hcB1 : crossSum G (A0 ∪ K2) B1 = 0 := by
        rw [crossSum_comm]; exact (crossSum_eq_zero_iff G B1 (A0 ∪ K2)).mpr hno_B1_A0K2
      have heK2 : edgeCount G K2 ≤ 1 := by
        have := two_mul_edgeCount_le G K2
        dsimp only [K2] at this ⊢; rw [Finset.card_pair hk23] at this; omega
      omega
    have := hthmA S9 hS9c; omega
  · have : 0 < Asl.card := Finset.card_pos.mpr ⟨a, hasl⟩; omega
  · have : 0 < Asc.card := Finset.card_pos.mpr ⟨a, hasc⟩; omega

end Erdos556C5
