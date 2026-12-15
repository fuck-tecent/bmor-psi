import Conjectures.Erdos.P556.Pentagon3
import Mathlib
-- Adapted from @Oceanswave, Open Math Agents, dd4c89f5 (Apache-2.0).
-- Reorganized for 4.36, using a graph cover. Credits and license in P556.

namespace Erdos556C5
open SimpleGraph Finset
open scoped SimpleGraph
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem no_c5_arith_dispatch
    {d a0 k2 t3 sl sc eA s0_A s1_A s2_A b2s b2p b1 b0
      b1_0 b1_k2 b1_t3 b1_sl b1_sc eB1 s0_B1 s2_B1 e0 x y z w : ℕ}
    (hd_lo : 6 ≤ d) (hd_hi : d ≤ 16)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc) (heA_eq : eA = k2 + 3 * t3 + sl)
    (hs0A : s0_A = a0 + k2 + t3 + sl) (hs1A : s1_A = s0_A + min 1 (k2 + t3))
    (hs2A : s2_A = s0_A + min 2 (k2 + t3))
    (hs0_le : s0_A ≤ 7) (hs2_le : s2_A ≤ 8)
    (hrem : b2s + b2p + b1 + b0 = 16 - d) (hb2_le : b2s + b2p ≤ 6) (hb2p_k2 : b2p ≤ 6 * k2)
    (hB1_sum : b1_0 + 2 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc = b1)
    (hb1sl_lo : 2 * b1_sc ≤ b1_sl) (hb1sl_hi : b1_sl ≤ 16 * b1_sc)
    (heB1_eq : eB1 = b1_k2 + 3 * b1_t3 + b1_sl)
    (hs0B1 : s0_B1 = b1_0 + b1_k2 + b1_t3 + b1_sl)
    (hs2B1 : s2_B1 = s0_B1 + min 2 (b1_k2 + b1_t3))
    (hB1_ind : 1 + b2s + b2p + s0_B1 ≤ 7) (hB1_s2 : 1 + b2s + b2p + s2_B1 ≤ 8)
    (hB0_s0 : s0_A + (if 5 ≤ b0 then 2 else if 1 ≤ b0 then 1 else 0) ≤ 7)
    (he0_zero : e0 = 0 → s0_A + b0 ≤ 7 ∧ s1_A + b0 ≤ 8 ∧ s2_A + b0 ≤ 8)
    (he0_pos : 1 ≤ e0 → 2 ≤ b0 ∧ s0_A ≤ 6 ∧ s1_A ≤ 6 ∧ s2_A ≤ 7 ∧
      (s0_A = 6 → b0 ≤ 4 ∧ (3 ≤ b0 → b0 * (b0 - 1) / 2 ≤ e0)) ∧
      (s1_A = 6 → b0 = 3 → 2 ≤ e0) ∧ (s1_A = 6 → b0 = 4 → 4 ≤ e0) ∧
      (s1_A + b0 = 9 → 2 ≤ e0) ∧ (s0_A + b0 = 9 → 3 ≤ e0))
    (hx_lo : 2 * b2s ≤ x) (hx_a0 : x ≤ a0 * b2s) (hx_degA0 : x ≤ a0 * (d - 1))
    (hx_degA : x + 2 * eA + 2 * b2p + b1 ≤ d * (d - 1))
    (hxy : x + y ≤ b2s * d)
    (hy_le : y ≤ b0 * b2s) (hz_le : z ≤ b0 * b2p) (hw_le : w ≤ b0 * b1)
    (hz_deg : z ≤ b2p * (d - 2)) (hw_W1 : w + 2 * b0 * b1_t3 ≤ b0 * b1)
    (hw_deg : w + b1 + 2 * eB1 ≤ b1 * d)
    (hyzw_deg : y + z + w + 2 * e0 ≤ b0 * d)
    (heB_turan : y + z + w + e0 + eB1 ≤ exC5 (16 - d))
    (he0_turan : e0 ≤ exC5 b0)
    (hzw_k4 : (b0 = 4 ∧ e0 = 6) → z ≤ b2p ∧ w ≤ b1)
    (hw_k3 : (b0 = 3 ∧ e0 = 3) → w ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc)
    (hw_b0_2 : (b0 = 2 ∧ b2s < y) → w ≤ 2 * s0_B1)
    (htot_deg : 2 * (d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w) ≤ 17 * d)
    (hsp_851 : (d = 8 ∧ a0 = 5 ∧ b0 = 1 ∧ k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧ b1 = 2 ∧ eB1 = 1) →
      (w = 0 ∨ x + y ≤ 5 * b2s))
    (hdich_fn : 1 ≤ e0 →
      (∃ u_cnt eU : ℕ, u_cnt < b0 ∧
        e0 ≤ u_cnt * (b0 - u_cnt) + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
        ¬ (b2s = 6 ∧ b2p = 0) ∧
        e0 ≤ eU + (b0 - u_cnt) * (b0 - u_cnt - 1) / 2 ∧
        y ≤ u_cnt * b2s ∧ y + eU ≤ u_cnt * d ∧
        y + z + w + eU ≤ u_cnt * d + (b0 - u_cnt) * (b2p + b1) ∧
        ((b0 = 3 ∧ e0 = 2 ∧ u_cnt = 2) → (y ≤ b2s ∨ w ≤ 2 * b1))) ∨
      (¬ (b0 = 4 ∧ e0 = 6) ∧ 1 ≤ b2s ∧
        ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ b0 ∧
        e0 ≤ (b0 - u2) * (b0 - u2 - 1) / 2 + u2 * (b0 - u1 - u2) ∧
        (6 ≤ s1_A → b0 = 4 → u2 = 0) ∧
        (1 ≤ b0 - u1 - u2 → ¬ (b2s = 6 ∧ b2p = 0)) ∧
        y ≤ u1 + u2 * b2s) ∨
      (b0 = 4 ∧ e0 = 6 ∧ 2 ≤ y ∧ y ≤ b2s ∧
        ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
        y ≤ g * (d - 3) ∧ m1 + 1 ≤ y ∧ m1 ≤ d - 3 ∧
        x + y * a0 + 2 * g * m1 ≤ b2s * a0 + m1 * a0 + 2 * y) ∨
      (¬ (b0 = 4 ∧ e0 = 6) ∧ 4 ≤ a0 ∧
        ((b0 = 3 ∧ e0 = 3 ∧ y ≤ 3) ∨
         (b0 = 4 ∧ 6 ≤ s1_A ∧ y ≤ 4) ∨
         (∃ p qv r k mx : ℕ,
           p + qv + r ≤ b2s ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
           k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
           2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
           x + (p + qv + r) * a0 + 2 * k * mx ≤ b2s * a0 + mx * a0 + 2 * (p + qv + r) ∧
           (b0 = 2 → y ≤ p + qv + r + r) ∧
           ((b0 = 3 ∧ e0 = 3) → 2 * y ≤ 3 * (p + qv + r + r)) ∧
           ((b0 = 4 ∧ 6 ≤ s1_A) → y ≤ 2 * (p + qv + r + r)) ∧
           y ≤ p + qv + r + r + (b0 - 2) * b2s)))) :
    d + eA + 2 * b2p + b1 + x + e0 + eB1 + y + z + w ≤ 45 := by
  by_cases hd12 : 12 ≤ d
  · exact arith_d12_16 hd12 hd_hi hs0_le
      (by clear * - hA_sum hsl_lo hs0A; omega)
      (by clear * - hA_sum heA_eq; omega)
      hrem hx_lo hx_a0 (by clear * - heB_turan; omega)
  · by_cases hd9 : 9 ≤ d
    · exact arith_d9_11 hd9 (by clear * - hd12; omega) hA_sum hsl_lo hsl_hi heA_eq hs0A hs0_le hrem hb2_le hb2p_k2
        hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hB1_ind hB0_s0 hx_lo hx_a0 hx_degA0 hx_degA hxy
        (by clear * - heB_turan; omega) he0_turan hy_le hz_le hw_le
    · have hd_hi8 : d ≤ 8 := by clear * - hd9; omega
      by_cases htight : (d = 8 ∧ a0 = 5 ∧ b0 = 1) ∨
          (d = 7 ∧ a0 = 5 ∧ b0 = 1) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
          (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
          (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
          (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
          (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4)
      · rcases htight with ⟨hd8, ha5, hb1⟩ | htight12
        · have he0_0 : e0 = 0 := by have := he0_turan; rw [hb1] at this; simpa [exC5] using this
          have hsp : (k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧ b1 = 2 ∧ eB1 = 1) → (w = 0 ∨ x + y ≤ 5 * b2s) :=
            fun ⟨h1, h2, h3, h4, h5, h6⟩ => hsp_851 ⟨hd8, ha5, hb1, h1, h2, h3, h4, h5, h6⟩
          exact arith_tight_8_5_1 hd8 ha5 hb1 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A hB0_s0 hs2_le
            hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
            he0_0 hx_lo hx_a0 hx_degA0 hx_degA hxy hy_le hz_le hw_W1 hw_deg hyzw_deg heB_turan hsp
        · by_cases he0 : e0 = 0
          · obtain ⟨h0a, h0b, h0c⟩ := he0_zero he0
            exact arith_tight_e0_zero htight12 he0 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
              hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
              h0a h0b h0c hx_lo hx_a0 hx_degA0 hx_degA hxy hy_le hz_le hz_deg hw_W1 hw_deg
              hw_b0_2 hyzw_deg heB_turan htot_deg
          · have he0_pos1 : 1 ≤ e0 := Nat.pos_of_ne_zero he0
            have hb0_ge2 : 2 ≤ b0 := (he0_pos he0_pos1).1
            have htight11 : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨
                (d = 7 ∧ a0 = 3 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
                (d = 6 ∧ a0 = 3 ∧ b0 = 4) ∨ (d = 6 ∧ a0 = 3 ∧ b0 = 5) ∨
                (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
                (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4) := by
              rcases htight12 with ⟨_, _, hb1⟩ | h
              · exact absurd hb0_ge2 (by rw [hb1]; decide)
              · exact h
            rcases hdich_fn he0_pos1 with
              ⟨u_cnt, eU, hu_lt, he0_u, hnot60, heU_lo, hy_u, hyU, hyzwU, hP3⟩ |
              ⟨hnotk4, hb2s_pos, u1, u2, hu1_lo, hu12_le, he0_u, hu2_min, hq_not60, hy_u⟩ |
              ⟨hb4, he6, hy_lo, hy_hi, g, m1, hg_lo, hg_hi, h2g, hy_gd, hm1_y, hm1_d, hx_k4⟩ |
              ⟨hnotk4, ha0_ge4, hBedge⟩
            · exact arith_tight_A1 htight11 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
                hB0_s0 he0_pos1 he0_turan he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
                hy_le hz_le hz_deg hw_W1 hw_deg hzw_k4 hw_k3 hw_b0_2 hyzw_deg heB_turan htot_deg
                hu_lt he0_u hnot60 heU_lo hy_u hyU hyzwU hP3
            · exact arith_tight_A2 htight11 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
                hB0_s0 he0_pos1 he0_turan he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
                hy_le hz_le hz_deg hw_W1 hw_deg hw_k3 hw_b0_2 hyzw_deg heB_turan htot_deg
                hnotk4 hb2s_pos hu1_lo hu12_le he0_u hu2_min hq_not60 hy_u
            · have htight_k4 : (d = 7 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 4) ∨ (d = 6 ∧ a0 = 6) := by
                rcases htight11 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                  ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                  ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact Or.inl ⟨h1, h2⟩
                · exfalso; clear * - hg_lo h2g h2; omega
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact absurd hb4 (by rw [h3]; decide)
                · exact Or.inr (Or.inr ⟨h1, h2⟩)
              obtain ⟨_, hs06, hs16, hs27, _⟩ := he0_pos he0_pos1
              obtain ⟨hz_k4, hw_k4⟩ := hzw_k4 ⟨hb4, he6⟩
              exact arith_tight_BK4 htight_k4 hb4 he6 hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hs06 hs16 hs27 hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1
                hB1_ind hB1_s2 hx_lo hx_a0 hx_degA0 hx_degA hxy hz_k4 hw_k4 hw_deg
                hyzw_deg heB_turan htot_deg hy_lo hy_hi hg_lo hg_hi h2g hy_gd hm1_y hm1_d hx_k4
            · have htight_be : (d = 7 ∧ a0 = 4 ∧ b0 = 2) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 7 ∧ a0 = 4 ∧ b0 = 4) ∨
                  (d = 6 ∧ a0 = 4 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 4 ∧ b0 = 4) ∨
                  (d = 6 ∧ a0 = 6 ∧ b0 = 2) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 3) ∨ (d = 6 ∧ a0 = 6 ∧ b0 = 4) := by
                rcases htight11 with h | ⟨_, h2, _⟩ | h | h | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | h | h | h | h | h
                · exact Or.inl h
                · exact absurd ha0_ge4 (by rw [h2]; decide)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact absurd ha0_ge4 (by rw [h2]; decide)
                · exact absurd ha0_ge4 (by rw [h2]; decide)
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              exact arith_tight_Bedge htight_be hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
                hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hs2B1 hB1_ind hB1_s2
                he0_pos1 he0_turan he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
                hy_le hz_le hz_deg hw_W1 hw_deg hw_k3 hw_b0_2 hyzw_deg heB_turan htot_deg
                hnotk4 hBedge
      · exact arith_d678_simple hd_lo hd_hi8 htight hA_sum hsl_lo hsl_hi heA_eq hs0A hs1A hs2A
          hs0_le hs2_le hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq hs0B1 hB1_ind
          hB0_s0 he0_turan he0_zero he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy
          hy_le hz_le hz_deg hw_le hw_deg hyzw_deg heB_turan htot_deg

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem no_c5_from_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (halpha : ∀ I : Finset V, I.card = 8 → 1 ≤ edgeCount G I)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S)
    (v : V) (d : ℕ) (hd_lo : 6 ≤ d) (hd_hi : d ≤ 16)
    (hdeg_le : ∀ u : V, G.degree u ≤ d)
    (htot_deg : 2 * edgeCount G Finset.univ ≤ 17 * d)
    (A B : Finset V) (hA_eq : A = G.neighborFinset v)
    (hAc : A.card = d) (hBc : B.card = 16 - d)
    (hv_notA : v ∉ A) (hv_notB : v ∉ B) (hAB_disj : Disjoint A B)
    (htot_split : edgeCount G Finset.univ = d + edgeCount G A + crossSum G A B + edgeCount G B)
    (a0 k2 t3 sl sc : ℕ) (A0 A2 A3 Asl Asc IA0 IA1 IA2 : Finset V)
    (hA0A : A0 ⊆ A) (hA2A : A2 ⊆ A) (hA3A : A3 ⊆ A) (hAslA : Asl ⊆ A) (hAscA : Asc ⊆ A)
    (hA0c : A0.card = a0) (hA2c : A2.card = 2 * k2) (hAslc : Asl.card = sl) (hAscc : Asc.card = sc)
    (hA_sum : a0 + 2 * k2 + 3 * t3 + sl + sc = d)
    (hsl_lo : 2 * sc ≤ sl) (hsl_hi : sl ≤ 16 * sc) (heA_eq : edgeCount G A = k2 + 3 * t3 + sl)
    (hp0 : ∀ u ∈ A0, ∀ w ∈ A, ¬ G.Adj u w)
    (hp2 : ∀ u ∈ A2, ∃ w ∈ A2, w ≠ u ∧ G.Adj u w ∧ ∀ z ∈ A, G.Adj u z → z = w)
    (hp3 : ∀ u ∈ A3, ∃ x ∈ A3, ∃ y ∈ A3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y)
    (hpsc : ∀ u ∈ Asc, 2 ≤ (G.neighborFinset u ∩ A).card)
    (hpsl : ∀ u ∈ Asl, ∃ c ∈ Asc, G.Adj u c ∧ 2 ≤ (G.neighborFinset c ∩ A).card)
    (hApart : ∀ u ∈ A, u ∈ A0 ∨ u ∈ A2 ∨ u ∈ A3 ∨ u ∈ Asl ∨ u ∈ Asc)
    (hIA0A : IA0 ⊆ A) (hIA0c : IA0.card = a0 + k2 + t3 + sl) (hIA0e : edgeCount G IA0 = 0)
    (hIA1A : IA1 ⊆ A) (hIA1c : IA1.card = a0 + k2 + t3 + sl + min 1 (k2 + t3)) (hIA1e : edgeCount G IA1 ≤ 1)
    (hIA2A : IA2 ⊆ A) (hIA2c : IA2.card = a0 + k2 + t3 + sl + min 2 (k2 + t3)) (hIA2e : edgeCount G IA2 ≤ 2)
    (hs0_le : a0 + k2 + t3 + sl ≤ 7) (hs2_le : a0 + k2 + t3 + sl + min 2 (k2 + t3) ≤ 8)
    (B2 B1 B0 B2s B2p : Finset V)
    (hB2B : B2 ⊆ B) (hB1B : B1 ⊆ B) (hB0B : B0 ⊆ B)
    (hB2sB2 : B2s ⊆ B2) (hB2pB2 : B2p ⊆ B2) (hB2sB : B2s ⊆ B) (hB2pB : B2p ⊆ B)
    (hd_2s2p : Disjoint B2s B2p) (hu_2s2p : B2s ∪ B2p = B2)
    (hd_21 : Disjoint B2 B1) (hd_20 : Disjoint B2 B0) (hd_10 : Disjoint B1 B0)
    (hBpart : B2 ∪ (B1 ∪ B0) = B)
    (hB2_spec : ∀ b ∈ B2, 2 ≤ (G.neighborFinset b ∩ A).card)
    (hB1_spec : ∀ z ∈ B1, (G.neighborFinset z ∩ A).card = 1)
    (hB0_spec : ∀ u ∈ B0, (G.neighborFinset u ∩ A).card = 0)
    (hB2s_spec : ∀ b ∈ B2s, G.neighborFinset b ∩ A ⊆ A0)
    (hB2p_spec : ∀ b ∈ B2p, ¬ (G.neighborFinset b ∩ A ⊆ A0))
    (hB2c : B2.card = B2s.card + B2p.card)
    (hrem : B2s.card + B2p.card + B1.card + B0.card = 16 - d) :
    edgeCount G Finset.univ ≤ 45 := by
  have hA_adj : ∀ u ∈ A, G.Adj v u := fun u hu => (SimpleGraph.mem_neighborFinset G v u).mp (hA_eq ▸ hu)
  obtain ⟨hB2p_deg2, hB2p_k2_pos, hB2s_nbr_eq, hdeg2_B2s, heB2, hcB2B1, hB1_uniqA, hB1_sameA, hP4B1⟩ :=
    b2_b1_structural_props hfree hA_adj
      hv_notB hAB_disj hA0A hA2A hA3A hAslA hAscA hA2c hp2 hp3 hpsc hpsl hApart
      hB2B hB2_spec hB1B hB1_spec hB2sB2 hB2s_spec hB2pB2 hB2p_spec
  obtain ⟨b1_0, b1_k2, b1_t3, b1_sl, b1_sc, IB0, IB1, IB2,
    hB1_sum, hb1sl_lo, hb1sl_hi', heB1_eq,
    hIB0B1, hIB0c, hIB0e, hIB1B1, hIB1c, hIB1e, hIB2B1, hIB2c, hIB2e,
    hw_W1, hw_W2, hw_W3⟩ :=
    b1_profile_with_bounds hfree (hAB_disj.mono_right hB0B) B1 (hAB_disj.mono_right hB1B) hd_10.symm
      hP4B1 hB1_uniqA hB1_sameA
  have hb1sl_hi : b1_sl ≤ 16 * b1_sc :=
    hb1sl_hi'.trans (Nat.mul_le_mul_right b1_sc (by clear * - hrem; omega))
  let s0_A := a0 + k2 + t3 + sl
  let s1_A := s0_A + min 1 (k2 + t3)
  let s2_A := s0_A + min 2 (k2 + t3)
  let s0_B1 := b1_0 + b1_k2 + b1_t3 + b1_sl
  let s2_B1 := s0_B1 + min 2 (b1_k2 + b1_t3)
  have hcross_AB : crossSum G A B = crossSum G B2s A0 + 2 * B2p.card + B1.card := by
    rw [crossSum_comm, ← hBpart,
      crossSum_union_left G (Finset.disjoint_union_right.mpr ⟨hd_21, hd_20⟩),
      crossSum_union_left G hd_10, ← hu_2s2p, crossSum_union_left G hd_2s2p]
    have hx_eq : crossSum G B2s A = crossSum G B2s A0 :=
      Finset.sum_congr rfl fun b hb => by rw [hB2s_nbr_eq b hb]
    have h2p_eq : crossSum G B2p A = 2 * B2p.card := by
      unfold crossSum; rw [Finset.sum_congr rfl hB2p_deg2]; simp [mul_comm]
    have h1_eq : crossSum G B1 A = B1.card := by
      unfold crossSum
      rw [Finset.sum_congr rfl hB1_spec, Finset.sum_const, smul_eq_mul, mul_one]
    have h0_eq : crossSum G B0 A = 0 := Finset.sum_eq_zero hB0_spec
    rw [hx_eq, h2p_eq, h1_eq, h0_eq, add_zero, add_assoc]
  have heB_eq : edgeCount G B = edgeCount G B0 + edgeCount G B1 +
      crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 := by
    rw [← hBpart, edgeCount_union G (Finset.disjoint_union_right.mpr ⟨hd_21, hd_20⟩),
      edgeCount_union G hd_10, heB2, crossSum_union_right G hd_10, hcB2B1, zero_add, zero_add,
      crossSum_comm G B2 B0, ← hu_2s2p, crossSum_union_right G hd_2s2p, crossSum_comm G B1 B0]
    ring
  have htot_eq : edgeCount G Finset.univ = d + edgeCount G A + 2 * B2p.card + B1.card +
      crossSum G B2s A0 + edgeCount G B0 + edgeCount G B1 +
      crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 := by
    rw [htot_split, hcross_AB, heB_eq]; ring
  have hB1_ind : 1 + B2s.card + B2p.card + s0_B1 ≤ 7 := by
    let S := insert v (B2 ∪ IB0)
    have hdisj : Disjoint B2 IB0 := hd_21.mono_right hIB0B1
    have hv_not : v ∉ B2 ∪ IB0 := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hv_notB (hB2B h), fun h => hv_notB (hB1B (hIB0B1 h))⟩
    have hSc : S.card = 1 + B2s.card + B2p.card + s0_B1 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, hB2c, hIB0c]
      dsimp only [s0_B1]; ring
    have hSe : edgeCount G S = 0 := by
      dsimp only [S]
      rw [edgeCount_insert G hv_not, edgeCount_union G hdisj, heB2, hIB0e]
      have hc0 : crossSum G B2 IB0 = 0 :=
        Nat.eq_zero_of_le_zero ((crossSum_mono_right G hIB0B1).trans hcB2B1.le)
      have hv0 : (G.neighborFinset v ∩ (B2 ∪ IB0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; have hu' := Finset.mem_inter.mp hu
        have huA : u ∈ A := hA_eq.symm ▸ hu'.1
        have huB : u ∈ B := by
          rw [Finset.mem_union] at hu'
          rcases hu'.2 with h | h; exact hB2B h; exact hB1B (hIB0B1 h)
        exact Finset.disjoint_left.mp hAB_disj huA huB
      rw [hc0, hv0]
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := S) (k := 8) (by clear * - hSc hgt; omega)
    have := halpha T hTc; clear * - hSe hTe this; omega
  have hB1_s2 : 1 + B2s.card + B2p.card + s2_B1 ≤ 8 := by
    let S := insert v (B2 ∪ IB2)
    have hdisj : Disjoint B2 IB2 := hd_21.mono_right hIB2B1
    have hv_not : v ∉ B2 ∪ IB2 := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hv_notB (hB2B h), fun h => hv_notB (hB1B (hIB2B1 h))⟩
    have hSc : S.card = 1 + B2s.card + B2p.card + s2_B1 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, hB2c, hIB2c]
      dsimp only [s2_B1, s0_B1]; ring
    have hSe : edgeCount G S ≤ 2 := by
      dsimp only [S]
      rw [edgeCount_insert G hv_not, edgeCount_union G hdisj, heB2]
      have hc0 : crossSum G B2 IB2 = 0 :=
        Nat.eq_zero_of_le_zero ((crossSum_mono_right G hIB2B1).trans hcB2B1.le)
      have hv0 : (G.neighborFinset v ∩ (B2 ∪ IB2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; have hu' := Finset.mem_inter.mp hu
        have huA : u ∈ A := hA_eq.symm ▸ hu'.1
        have huB : u ∈ B := by
          rw [Finset.mem_union] at hu'
          rcases hu'.2 with h | h; exact hB2B h; exact hB1B (hIB2B1 h)
        exact Finset.disjoint_left.mp hAB_disj huA huB
      rw [hc0, hv0, zero_add, add_zero, add_zero]; exact hIB2e
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := S) (k := 9) (by clear * - hSc hgt; omega)
    have := hthmA T hTc; clear * - hSe hTe this; omega
  have hb2_le : B2s.card + B2p.card ≤ 6 := by clear * - hB1_ind; omega
  have hb2p_k2 : B2p.card ≤ 6 * k2 := by
    by_cases h0 : B2p.card = 0
    · rw [h0]; exact Nat.zero_le _
    · have := hB2p_k2_pos (Nat.pos_of_ne_zero h0); clear * - hb2_le this; omega
  have hno_AB0 : ∀ a ∈ A, ∀ u ∈ B0, ¬ G.Adj a u := by
    intro a ha u hu hau
    have h0 : (G.neighborFinset u ∩ A).card = 0 := hB0_spec u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
    exact h0 a (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u a).mpr hau.symm, ha⟩)
  have hcross_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, crossSum G S1 S2 = 0 := fun S1 h1 S2 h2 =>
    (crossSum_eq_zero_iff G S1 S2).mpr fun a ha u hu => hno_AB0 a (h1 ha) u (h2 hu)
  have hdisj_AB0 : ∀ S1 ⊆ A, ∀ S2 ⊆ B0, Disjoint S1 S2 := fun S1 h1 S2 h2 =>
    (hAB_disj.mono_right hB0B).mono h1 h2
  obtain ⟨hB0_s0, he0_zero, hmindeg2_4, he0_pos⟩ :=
    b0_independence_bounds (s0_A := s0_A) (s1_A := s1_A) (s2_A := s2_A)
      hfree halpha hthmA hdisj_AB0 hcross_AB0
      hIA0A hIA0c hIA0e hIA1A hIA1c hIA1e hIA2A hIA2c hIA2e hs0_le
  have hno_empty_B2_6 : B2s.card = 6 → B2p.card = 0 → ∀ u ∈ B0, 0 < (G.neighborFinset u ∩ B2s).card := by
    intro h6 _ u hu
    by_contra hnot
    have hu0 : (G.neighborFinset u ∩ B2s).card = 0 := Nat.eq_zero_of_not_pos hnot
    have hu_notB2s : u ∉ B2s := fun h => Finset.disjoint_right.mp (hd_20.mono_left hB2sB2) hu h
    have hv_notuB2s : v ∉ insert u B2s := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hv_notB (h ▸ hB0B hu), fun h => hv_notB (hB2sB h)⟩
    let S := insert v (insert u B2s)
    have hSc : S.card = 8 := by
      dsimp only [S]; rw [Finset.card_insert_of_notMem hv_notuB2s, Finset.card_insert_of_notMem hu_notB2s, h6]
    have hSe : edgeCount G S = 0 := by
      dsimp only [S]
      rw [edgeCount_insert G hv_notuB2s, edgeCount_insert G hu_notB2s, hu0]
      have he2s : edgeCount G B2s = 0 := Nat.eq_zero_of_le_zero ((edgeCount_mono G hB2sB2).trans heB2.le)
      have hv0 : (G.neighborFinset v ∩ insert u B2s).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; have ht' := Finset.mem_inter.mp ht
        simp only [Finset.mem_insert] at ht'
        have htB : t ∈ B := by rcases ht'.2 with rfl | h; exact hB0B hu; exact hB2sB h
        exact Finset.disjoint_left.mp hAB_disj (hA_eq.symm ▸ ht'.1) htB
      rw [he2s, hv0]
    have := halpha S hSc; rw [hSe] at this; exact absurd this (by decide)
  have hx_lo : 2 * B2s.card ≤ crossSum G B2s A0 := by
    unfold crossSum
    calc 2 * B2s.card = ∑ _b ∈ B2s, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ B2s, (G.neighborFinset b ∩ A0).card := Finset.sum_le_sum hdeg2_B2s
  have hx_a0 : crossSum G B2s A0 ≤ a0 * B2s.card := by
    rw [crossSum_comm, ← hA0c]; exact crossSum_le_mul G A0 B2s
  have hx_degA0 : crossSum G B2s A0 ≤ a0 * (d - 1) := by
    rw [crossSum_comm, ← hA0c]; unfold crossSum
    have h1 : ∀ a ∈ A0, (G.neighborFinset a ∩ B2s).card + 1 ≤ d := by
      intro a ha
      have hva : G.Adj a v := (hA_adj a (hA0A ha)).symm
      have hv_not : v ∉ G.neighborFinset a ∩ B2s := fun h => hv_notB (hB2sB (Finset.mem_inter.mp h).2)
      have hsub : insert v (G.neighborFinset a ∩ B2s) ⊆ G.neighborFinset a :=
        Finset.insert_subset ((SimpleGraph.mem_neighborFinset G a v).mpr hva) Finset.inter_subset_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans (hdeg_le a)
    calc ∑ a ∈ A0, (G.neighborFinset a ∩ B2s).card
        ≤ ∑ _a ∈ A0, (d - 1) := Finset.sum_le_sum fun a ha => Nat.le_sub_of_add_le (h1 a ha)
      _ = A0.card * (d - 1) := by simp
  have hx_degA : crossSum G B2s A0 + 2 * edgeCount G A + 2 * B2p.card + B1.card ≤ d * (d - 1) := by
    have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card + 1 ≤ d := by
      intro a ha
      have hva : G.Adj a v := (hA_adj a ha).symm
      have hv_not : v ∉ (G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B) := by
        simp only [Finset.mem_union, Finset.mem_inter, not_or]
        exact ⟨fun h => hv_notA h.2, fun h => hv_notB h.2⟩
      have hd : Disjoint (G.neighborFinset a ∩ A) (G.neighborFinset a ∩ B) :=
        hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsub : insert v ((G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B)) ⊆ G.neighborFinset a :=
        Finset.insert_subset ((SimpleGraph.mem_neighborFinset G a v).mpr hva)
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd,
        SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans (hdeg_le a)
    have hsum : degSum G A + crossSum G A B ≤ d * (d - 1) := by
      unfold degSum crossSum
      rw [← Finset.sum_add_distrib]
      calc ∑ a ∈ A, ((G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card)
          ≤ ∑ _a ∈ A, (d - 1) := Finset.sum_le_sum fun a ha => Nat.le_sub_of_add_le (h1 a ha)
        _ = d * (d - 1) := by simp [hAc]
    have h2e := two_mul_edgeCount G A
    rw [hcross_AB, ← h2e] at hsum; clear * - hsum; omega
  have hxy : crossSum G B2s A0 + crossSum G B0 B2s ≤ B2s.card * d := by
    rw [crossSum_comm G B0 B2s]; unfold crossSum
    rw [← Finset.sum_add_distrib]
    calc ∑ b ∈ B2s, ((G.neighborFinset b ∩ A0).card + (G.neighborFinset b ∩ B0).card)
        ≤ ∑ _b ∈ B2s, d := Finset.sum_le_sum fun b _ => by
          have hd : Disjoint (G.neighborFinset b ∩ A0) (G.neighborFinset b ∩ B0) :=
            (hAB_disj.mono hA0A hB0B).mono Finset.inter_subset_right Finset.inter_subset_right
          have hsub : (G.neighborFinset b ∩ A0) ∪ (G.neighborFinset b ∩ B0) ⊆ G.neighborFinset b :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree] at hle
          exact hle.trans (hdeg_le b)
      _ = B2s.card * d := by simp
  have hy_le : crossSum G B0 B2s ≤ B0.card * B2s.card := crossSum_le_mul G B0 B2s
  have hz_le : crossSum G B0 B2p ≤ B0.card * B2p.card := crossSum_le_mul G B0 B2p
  have hw_le : crossSum G B0 B1 ≤ B0.card * B1.card := crossSum_le_mul G B0 B1
  have hz_deg : crossSum G B0 B2p ≤ B2p.card * (d - 2) := by
    rw [crossSum_comm]; unfold crossSum
    calc ∑ b ∈ B2p, (G.neighborFinset b ∩ B0).card
        ≤ ∑ _b ∈ B2p, (d - 2) := Finset.sum_le_sum fun b hb => by
          have hd : Disjoint (G.neighborFinset b ∩ A) (G.neighborFinset b ∩ B0) :=
            (hAB_disj.mono_right hB0B).mono Finset.inter_subset_right Finset.inter_subset_right
          have hsub : (G.neighborFinset b ∩ A) ∪ (G.neighborFinset b ∩ B0) ⊆ G.neighborFinset b :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, hB2p_deg2 b hb, SimpleGraph.card_neighborFinset_eq_degree] at hle
          have hle' := hle.trans (hdeg_le b)
          exact Nat.le_sub_of_add_le (by rw [add_comm]; exact hle')
      _ = B2p.card * (d - 2) := by simp
  have hw_deg : crossSum G B0 B1 + B1.card + 2 * edgeCount G B1 ≤ B1.card * d := by
    have h2e := two_mul_edgeCount G B1
    have hsum : crossSum G B1 B0 + degSum G B1 + B1.card ≤ B1.card * d := by
      unfold crossSum degSum
      have h1 : ∑ u ∈ B1, ((G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B1).card + 1) ≤ B1.card * d := by
        calc ∑ u ∈ B1, ((G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B1).card + 1)
            ≤ ∑ _u ∈ B1, d := Finset.sum_le_sum fun u hu => by
              have hu1 : (G.neighborFinset u ∩ A).card = 1 := hB1_spec u hu
              have hd1 : Disjoint (G.neighborFinset u ∩ B0) (G.neighborFinset u ∩ B1) :=
                hd_10.symm.mono Finset.inter_subset_right Finset.inter_subset_right
              have hd2 : Disjoint ((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B1)) (G.neighborFinset u ∩ A) :=
                Finset.disjoint_union_left.mpr
                  ⟨(hAB_disj.mono_right hB0B).symm.mono Finset.inter_subset_right Finset.inter_subset_right,
                   (hAB_disj.mono_right hB1B).symm.mono Finset.inter_subset_right Finset.inter_subset_right⟩
              have hsub : ((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B1)) ∪ (G.neighborFinset u ∩ A) ⊆ G.neighborFinset u :=
                Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left
              have hle := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hu1,
                SimpleGraph.card_neighborFinset_eq_degree] at hle
              exact hle.trans (hdeg_le u)
          _ = B1.card * d := by simp
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1
    rw [crossSum_comm G B0 B1]; rw [← h2e] at hsum; clear * - hsum; omega
  have hdeg_B0 : ∀ u ∈ B0,
      (G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card +
        (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card ≤ d := by
    intro u _
    have hd_0_2s : Disjoint (G.neighborFinset u ∩ B0) (G.neighborFinset u ∩ B2s) :=
      (hd_20.mono_left hB2sB2).symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd_02s_2p : Disjoint ((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B2s)) (G.neighborFinset u ∩ B2p) :=
      Finset.disjoint_union_left.mpr
        ⟨(hd_20.mono_left hB2pB2).symm.mono Finset.inter_subset_right Finset.inter_subset_right,
         hd_2s2p.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hd_all_1 : Disjoint (((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B2s)) ∪ (G.neighborFinset u ∩ B2p))
        (G.neighborFinset u ∩ B1) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hd_10.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
           (hd_21.mono_left hB2sB2).mono Finset.inter_subset_right Finset.inter_subset_right⟩,
         (hd_21.mono_left hB2pB2).mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hsub : (((G.neighborFinset u ∩ B0) ∪ (G.neighborFinset u ∩ B2s)) ∪ (G.neighborFinset u ∩ B2p)) ∪
        (G.neighborFinset u ∩ B1) ⊆ G.neighborFinset u :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left) Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_all_1, Finset.card_union_of_disjoint hd_02s_2p,
      Finset.card_union_of_disjoint hd_0_2s, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans (hdeg_le u)
  have hyzw_deg : crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 + 2 * edgeCount G B0 ≤ B0.card * d := by
    have h2e := two_mul_edgeCount G B0
    have hsum : degSum G B0 + crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 ≤ B0.card * d := by
      unfold degSum crossSum
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ u ∈ B0, (((G.neighborFinset u ∩ B0).card + (G.neighborFinset u ∩ B2s).card) +
              (G.neighborFinset u ∩ B2p).card + (G.neighborFinset u ∩ B1).card)
          ≤ ∑ _u ∈ B0, d := Finset.sum_le_sum hdeg_B0
        _ = B0.card * d := by simp
    rw [← h2e] at hsum; clear * - hsum; omega
  have heB_turan : crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 + edgeCount G B0 + edgeCount G B1 ≤ exC5 (16 - d) := by
    have h := ex_c5_le hfree B (by rw [hBc]; clear * - hd_lo; omega)
    rw [hBc, heB_eq] at h; clear * - h; omega
  have he0_turan : edgeCount G B0 ≤ exC5 B0.card :=
    ex_c5_le hfree B0 (by clear * - hrem hd_lo; omega)
  have hzw_k4 : (B0.card = 4 ∧ edgeCount G B0 = 6) → crossSum G B0 B2p ≤ B2p.card ∧ crossSum G B0 B1 ≤ B1.card := by
    rintro ⟨hb4, he6⟩
    have hcliq : IsCliqueOn G B0 := clique_of_two_mul_edgeCount_eq G (by rw [hb4, he6])
    constructor
    · rw [crossSum_comm]; unfold crossSum
      calc ∑ b ∈ B2p, (G.neighborFinset b ∩ B0).card
          ≤ ∑ _b ∈ B2p, 1 := Finset.sum_le_sum fun b hb =>
            k4_ext_le_one hfree hb4 hcliq (fun h => Finset.disjoint_left.mp (hd_20.mono_left hB2pB2) hb h)
        _ = B2p.card := by simp
    · rw [crossSum_comm]; unfold crossSum
      calc ∑ u ∈ B1, (G.neighborFinset u ∩ B0).card
          ≤ ∑ _u ∈ B1, 1 := Finset.sum_le_sum fun u hu =>
            k4_ext_le_one hfree hb4 hcliq (fun h => Finset.disjoint_left.mp hd_10 hu h)
        _ = B1.card := by simp
  have hw_k3 : (B0.card = 3 ∧ edgeCount G B0 = 3) →
      crossSum G B0 B1 ≤ 3 * b1_0 + 3 * b1_k2 + 3 * b1_t3 + b1_sl + b1_sc := by
    rintro ⟨hb3, he3⟩
    exact hw_W2 ⟨hb3, clique_of_two_mul_edgeCount_eq G (by rw [hb3, he3])⟩
  have hw_b0_2 : (B0.card = 2 ∧ B2s.card < crossSum G B0 B2s) → crossSum G B0 B1 ≤ 2 * s0_B1 := by
    rintro ⟨hb2, hygt⟩
    have hex_bs : ∃ bs ∈ B2s, 2 ≤ (G.neighborFinset bs ∩ B0).card := by
      by_contra hall; push Not at hall
      have hle : crossSum G B0 B2s ≤ B2s.card := by
        rw [crossSum_comm]; unfold crossSum
        calc ∑ b ∈ B2s, (G.neighborFinset b ∩ B0).card
            ≤ ∑ _b ∈ B2s, 1 := Finset.sum_le_sum fun b hb => Nat.lt_succ_iff.mp (hall b hb)
          _ = B2s.card := by simp
      exact absurd hle (not_le_of_gt hygt)
    obtain ⟨bs, hbs, hdeg2⟩ := hex_bs
    have heq : G.neighborFinset bs ∩ B0 = B0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hb2.symm ▸ hdeg2)
    refine hw_W3 ⟨hb2, bs, fun h => Finset.disjoint_left.mp (hd_20.mono_left hB2sB2) hbs h,
      fun h => Finset.disjoint_left.mp (hd_21.mono_left hB2sB2) hbs h, fun u hu => ?_⟩
    have : u ∈ G.neighborFinset bs ∩ B0 := by rw [heq]; exact hu
    exact ((SimpleGraph.mem_neighborFinset G bs u).mp (Finset.mem_inter.mp this).1).symm
  have hsp_851 : (d = 8 ∧ a0 = 5 ∧ B0.card = 1 ∧ k2 = 0 ∧ t3 = 1 ∧ sl = 0 ∧ sc = 0 ∧
      B1.card = 2 ∧ edgeCount G B1 = 1) →
      (crossSum G B0 B1 = 0 ∨ crossSum G B2s A0 + crossSum G B0 B2s ≤ 5 * B2s.card) := by
    rintro ⟨_, ha5, hb1, hk2_0, _, hsl_0, hsc_0, hb1_2, heB1_1⟩
    exact tight_8_5_1_special hfree hthmA hAB_disj hd_10 hd_20 hd_21
      hB0B hB1B hB2sB2 hB2sB hA0A hA3A
      (hA0c.trans ha5) (by rw [hA2c, hk2_0]) (hAslc.trans hsl_0) (hAscc.trans hsc_0)
      hp0 hp3 hApart hB1_uniqA hB1_sameA hB1_spec hb1 hb1_2 heB1_1
  have hdich_fn : 1 ≤ edgeCount G B0 →
      (∃ u_cnt eU : ℕ, u_cnt < B0.card ∧
        edgeCount G B0 ≤ u_cnt * (B0.card - u_cnt) + (B0.card - u_cnt) * (B0.card - u_cnt - 1) / 2 ∧
        ¬ (B2s.card = 6 ∧ B2p.card = 0) ∧
        edgeCount G B0 ≤ eU + (B0.card - u_cnt) * (B0.card - u_cnt - 1) / 2 ∧
        crossSum G B0 B2s ≤ u_cnt * B2s.card ∧ crossSum G B0 B2s + eU ≤ u_cnt * d ∧
        crossSum G B0 B2s + crossSum G B0 B2p + crossSum G B0 B1 + eU ≤ u_cnt * d + (B0.card - u_cnt) * (B2p.card + B1.card) ∧
        ((B0.card = 3 ∧ edgeCount G B0 = 2 ∧ u_cnt = 2) → (crossSum G B0 B2s ≤ B2s.card ∨ crossSum G B0 B1 ≤ 2 * B1.card))) ∨
      (¬ (B0.card = 4 ∧ edgeCount G B0 = 6) ∧ 1 ≤ B2s.card ∧
        ∃ u1 u2 : ℕ, 2 ≤ u1 ∧ u1 + u2 ≤ B0.card ∧
        edgeCount G B0 ≤ (B0.card - u2) * (B0.card - u2 - 1) / 2 + u2 * (B0.card - u1 - u2) ∧
        (6 ≤ s1_A → B0.card = 4 → u2 = 0) ∧
        (1 ≤ B0.card - u1 - u2 → ¬ (B2s.card = 6 ∧ B2p.card = 0)) ∧
        crossSum G B0 B2s ≤ u1 + u2 * B2s.card) ∨
      (B0.card = 4 ∧ edgeCount G B0 = 6 ∧ 2 ≤ crossSum G B0 B2s ∧ crossSum G B0 B2s ≤ B2s.card ∧
        ∃ g m1 : ℕ, 2 ≤ g ∧ g ≤ 4 ∧ 2 * g ≤ a0 ∧
        crossSum G B0 B2s ≤ g * (d - 3) ∧ m1 + 1 ≤ crossSum G B0 B2s ∧ m1 ≤ d - 3 ∧
        crossSum G B2s A0 + crossSum G B0 B2s * a0 + 2 * g * m1 ≤ B2s.card * a0 + m1 * a0 + 2 * crossSum G B0 B2s) ∨
      (¬ (B0.card = 4 ∧ edgeCount G B0 = 6) ∧ 4 ≤ a0 ∧
        ((B0.card = 3 ∧ edgeCount G B0 = 3 ∧ crossSum G B0 B2s ≤ 3) ∨
         (B0.card = 4 ∧ 6 ≤ s1_A ∧ crossSum G B0 B2s ≤ 4) ∨
         (∃ p qv r k mx : ℕ,
           p + qv + r ≤ B2s.card ∧ 2 ≤ p + qv + r ∧ 1 ≤ p + r ∧ 1 ≤ qv + r ∧
           k = r + (if 0 < p then 1 else 0) + (if 0 < qv then 1 else 0) ∧
           2 ≤ k ∧ 2 * k ≤ a0 ∧ mx = max p (max qv 1) ∧
           crossSum G B2s A0 + (p + qv + r) * a0 + 2 * k * mx ≤ B2s.card * a0 + mx * a0 + 2 * (p + qv + r) ∧
           (B0.card = 2 → crossSum G B0 B2s ≤ p + qv + r + r) ∧
           ((B0.card = 3 ∧ edgeCount G B0 = 3) → 2 * crossSum G B0 B2s ≤ 3 * (p + qv + r + r)) ∧
           ((B0.card = 4 ∧ 6 ≤ s1_A) → crossSum G B0 B2s ≤ 2 * (p + qv + r + r)) ∧
           crossSum G B0 B2s ≤ p + qv + r + r + (B0.card - 2) * B2s.card))) := fun he0_pos1 => by
    have hd := b0_structure_dichotomy hfree
      (hd_20.mono_left hB2sB2).symm (hd_20.mono_left hB2pB2).symm hd_10.symm
      (hd_21.mono_left hB2sB2) (hAB_disj.mono hA0A hB2sB).symm (hAB_disj.mono hA0A hB0B).symm
      hdeg_B0 hdeg2_B2s hno_empty_B2_6 (6 ≤ s1_A) hmindeg2_4 he0_pos1
    dsimp only at hd
    rw [hA0c] at hd
    exact hd
  rw [htot_eq]
  rw [htot_eq] at htot_deg
  exact @no_c5_arith_dispatch d a0 k2 t3 sl sc (edgeCount G A) s0_A s1_A s2_A
    B2s.card B2p.card B1.card B0.card b1_0 b1_k2 b1_t3 b1_sl b1_sc
    (edgeCount G B1) s0_B1 s2_B1 (edgeCount G B0)
    (crossSum G B2s A0) (crossSum G B0 B2s) (crossSum G B0 B2p) (crossSum G B0 B1)
    hd_lo hd_hi hA_sum hsl_lo hsl_hi heA_eq rfl rfl rfl hs0_le hs2_le
    hrem hb2_le hb2p_k2 hB1_sum hb1sl_lo hb1sl_hi heB1_eq rfl rfl hB1_ind hB1_s2
    hB0_s0 he0_zero he0_pos hx_lo hx_a0 hx_degA0 hx_degA hxy hy_le hz_le hw_le
    hz_deg hw_W1 hw_deg hyzw_deg heB_turan he0_turan hzw_k4 hw_k3 hw_b0_2
    htot_deg hsp_851 hdich_fn

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem no_c5_free_fin17_ge_46 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 17)
    (hfree : ¬ cycleGraph 5 ⊑ G)
    (halpha : ∀ I : Finset V, I.card = 8 → 1 ≤ edgeCount G I)
    (hthmA : ∀ S : Finset V, S.card = 9 → 3 ≤ edgeCount G S) :
    edgeCount G Finset.univ ≤ 45 := by
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, hV]; omega)
  obtain ⟨v, _, hmax_deg⟩ := Finset.univ.exists_max_image (fun u => G.degree u) huniv_ne
  let d := G.degree v
  have hdeg_le : ∀ u : V, G.degree u ≤ d := fun u => hmax_deg u (Finset.mem_univ u)
  have htot_deg : 2 * edgeCount G Finset.univ ≤ 17 * d := by
    rw [two_mul_edgeCount]; unfold degSum
    calc ∑ u : V, (G.neighborFinset u ∩ Finset.univ).card
        = ∑ u : V, G.degree u :=
          Finset.sum_congr rfl fun u _ => by rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _u : V, d := Finset.sum_le_sum fun u _ => hdeg_le u
      _ = 17 * d := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hV]
  by_cases hd5 : d ≤ 5
  · omega
  have hd_lo : 6 ≤ d := by omega
  have hd_hi : d ≤ 16 := by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm, Finset.mem_univ u⟩
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hV] at this
    exact this
  let A := G.neighborFinset v
  let B := (Finset.univ.erase v) \ A
  have hAc : A.card = d := SimpleGraph.card_neighborFinset_eq_degree G v
  have hv_notA : v ∉ A := by simp [A]
  have hv_notB : v ∉ B := fun h => Finset.notMem_erase v Finset.univ (Finset.sdiff_subset h)
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hA_sub_er : A ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm, Finset.mem_univ u⟩
  have hBc : B.card = 16 - d := by
    rw [Finset.card_sdiff_of_subset hA_sub_er, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hV, hAc]
  have huniv_eq : insert v (A ∪ B) = Finset.univ := by
    ext u; simp only [Finset.mem_insert, Finset.mem_union, B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]
    by_cases huv : u = v
    · simp [huv]
    · by_cases huA : u ∈ A <;> simp [huv, huA]
  have hv_notAB : v ∉ A ∪ B := by simp [hv_notA, hv_notB]
  have hv_nbr_AB : (G.neighborFinset v ∩ (A ∪ B)).card = d := by
    have heq : G.neighborFinset v ∩ (A ∪ B) = A := by
      ext u; simp only [A, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩
    rw [heq, hAc]
  have htot_split : edgeCount G Finset.univ = d + edgeCount G A + crossSum G A B + edgeCount G B := by
    rw [← huniv_eq, edgeCount_insert G hv_notAB, edgeCount_union G hAB_disj, hv_nbr_AB]
    ring
  have hP4A : P4FreeOn G A := p4_free_of_neighbor hfree v
  obtain ⟨a0, k2, t3, sl, sc, A0, A2, A3, Asl, Asc, IA0, IA1, IA2,
    hA0A, hA2A, hA3A, hAslA, hAscA,
    hA0c, hA2c, _hA3c, hAslc, hAscc, hA_sum, hsl_lo, hsl_hi', heA_eq,
    hp0, hp2, hp3, hpsc, hpsl, hApart,
    hIA0A, hIA0c, hIA0e, hIA1A, hIA1c, hIA1e, hIA2A, hIA2c, hIA2e⟩ := p4_free_profile A hP4A
  rw [hAc] at hA_sum hsl_hi'
  have hsl_hi : sl ≤ 16 * sc := hsl_hi'.trans (Nat.mul_le_mul_right sc hd_hi)
  have hs0_le : a0 + k2 + t3 + sl ≤ 7 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA0) (k := 8) (by clear * - hIA0c hgt; omega)
    have := halpha T hTc; clear * - hIA0e hTe this; omega
  have hs2_le : a0 + k2 + t3 + sl + min 2 (k2 + t3) ≤ 8 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, _, hTc, hTe⟩ := exists_card_eq_edgeCount_le (G := G) (S := IA2) (k := 9) (by clear * - hIA2c hgt; omega)
    have := hthmA T hTc; clear * - hIA2e hTe this; omega
  let B2 := B.filter (fun b => 2 ≤ (G.neighborFinset b ∩ A).card)
  let B1 := B.filter (fun b => (G.neighborFinset b ∩ A).card = 1)
  let B0 := B.filter (fun b => (G.neighborFinset b ∩ A).card = 0)
  let B2s := B2.filter (fun b => G.neighborFinset b ∩ A ⊆ A0)
  let B2p := B2 \ B2s
  have hB2B : B2 ⊆ B := Finset.filter_subset _ B
  have hB1B : B1 ⊆ B := Finset.filter_subset _ B
  have hB0B : B0 ⊆ B := Finset.filter_subset _ B
  have hB2sB2 : B2s ⊆ B2 := Finset.filter_subset _ B2
  have hB2pB2 : B2p ⊆ B2 := Finset.sdiff_subset
  have hB2sB : B2s ⊆ B := hB2sB2.trans hB2B
  have hB2pB : B2p ⊆ B := hB2pB2.trans hB2B
  have hd_2s2p : Disjoint B2s B2p := Finset.disjoint_sdiff
  have hu_2s2p : B2s ∪ B2p = B2 := Finset.union_sdiff_of_subset hB2sB2
  have hd_21 : Disjoint B2 B1 := by
    rw [Finset.disjoint_left]; intro b h2 h1
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hd_20 : Disjoint B2 B0 := by
    rw [Finset.disjoint_left]; intro b h2 h0
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h0).2; omega
  have hd_10 : Disjoint B1 B0 := by
    rw [Finset.disjoint_left]; intro b h1 h0
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
  have hBpart : B2 ∪ (B1 ∪ B0) = B := by
    ext b; simp only [B2, B1, B0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb
      rcases (show 2 ≤ (G.neighborFinset b ∩ A).card ∨ (G.neighborFinset b ∩ A).card = 1 ∨
          (G.neighborFinset b ∩ A).card = 0 by omega) with h | h | h
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr (Or.inl ⟨hb, h⟩)
      · exact Or.inr (Or.inr ⟨hb, h⟩)
  have hB2c : B2.card = B2s.card + B2p.card := by rw [← hu_2s2p, Finset.card_union_of_disjoint hd_2s2p]
  have hrem : B2s.card + B2p.card + B1.card + B0.card = 16 - d := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_21, hd_20⟩)
    have h2 := Finset.card_union_of_disjoint hd_10
    rw [hBpart, hBc, hB2c] at h1; omega
  exact no_c5_from_partition G hfree halpha hthmA v d hd_lo hd_hi hdeg_le htot_deg
    A B rfl hAc hBc hv_notA hv_notB hAB_disj htot_split
    a0 k2 t3 sl sc A0 A2 A3 Asl Asc IA0 IA1 IA2
    hA0A hA2A hA3A hAslA hAscA hA0c hA2c hAslc hAscc hA_sum hsl_lo hsl_hi heA_eq
    hp0 hp2 hp3 hpsc hpsl hApart
    hIA0A hIA0c hIA0e hIA1A hIA1c hIA1e hIA2A hIA2c hIA2e hs0_le hs2_le
    B2 B1 B0 B2s B2p hB2B hB1B hB0B hB2sB2 hB2pB2 hB2sB hB2pB
    hd_2s2p hu_2s2p hd_21 hd_20 hd_10 hBpart
    (fun b hb => (Finset.mem_filter.mp hb).2)
    (fun z hz => (Finset.mem_filter.mp hz).2)
    (fun u hu => (Finset.mem_filter.mp hu).2)
    (fun b hb => (Finset.mem_filter.mp hb).2)
    (fun b hb h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hB2pB2 hb, h⟩))
    hB2c hrem

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_c5_17 :
    ∀ c : Fin 3 → SimpleGraph (Fin 17),
      (⊤ : SimpleGraph (Fin 17)) = (⨆ i, c i) → ∃ i, cycleGraph 5 ⊑ c i := by
  intro c hc
  haveI : ∀ i : Fin 3, DecidableRel (c i).Adj := fun i => Classical.decRel (c i).Adj
  by_contra hno
  have hno' : ∀ i : Fin 3, ¬ cycleGraph 5 ⊑ c i := fun i hi => hno ⟨i, hi⟩
  have hcov_all : ∀ u v : Fin 17, u ≠ v → (c 0).Adj u v ∨ (c 1).Adj u v ∨ (c 2).Adj u v := by
    intro u v huv
    have h : (⊤ : SimpleGraph (Fin 17)).Adj u v := (SimpleGraph.top_adj u v).mpr huv
    rw [hc, SimpleGraph.iSup_adj] at h
    rcases h with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hcover_deg : ∀ v : Fin 17, 16 ≤ ∑ i : Fin 3, (c i).degree v := by
    intro v
    have hsub : (Finset.univ.erase v : Finset (Fin 17)) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v) := by
      intro u hu
      have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      have hadj : ∃ i : Fin 3, (c i).Adj v u := by
        apply SimpleGraph.iSup_adj.mp
        rw [← hc]
        exact (SimpleGraph.top_adj v u).mpr hne
      rcases hadj with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (SimpleGraph.mem_neighborFinset (c i) v u).mpr hi⟩
    have hcard : 16 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := by
      have h16 : (Finset.univ.erase v : Finset (Fin 17)).card = 16 := by simp
      rw [← h16]
      exact Finset.card_le_card hsub
    calc 16 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := hcard
      _ ≤ ∑ i : Fin 3, ((c i).neighborFinset v).card := Finset.card_biUnion_le
      _ = ∑ i : Fin 3, (c i).degree v :=
        Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  have htot : 272 ≤ ∑ i : Fin 3, ∑ v : Fin 17, (c i).degree v := by
    rw [Finset.sum_comm]
    calc 272 = ∑ _v : Fin 17, 16 := by decide
      _ ≤ ∑ v : Fin 17, ∑ i : Fin 3, (c i).degree v := Finset.sum_le_sum fun v _ => hcover_deg v
  have hex : ∃ i : Fin 3, 91 ≤ ∑ v : Fin 17, (c i).degree v := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin 3, ∑ v : Fin 17, (c i).degree v ≤ ∑ _i : Fin 3, 90 :=
      Finset.sum_le_sum fun i _ => by have := hall i; omega
    have h270 : ∑ _i : Fin 3, 90 = 270 := by decide
    omega
  rcases hex with ⟨i, hi⟩
  have hedge46 : 46 ≤ edgeCount (c i) Finset.univ := by
    have h2 := two_mul_edgeCount (c i) Finset.univ
    unfold degSum at h2
    have hdeg_eq : ∑ u : Fin 17, ((c i).neighborFinset u ∩ Finset.univ).card =
        ∑ v : Fin 17, (c i).degree v :=
      Finset.sum_congr rfl fun u _ => by rw [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hkill_color : ∀ (i0 i1 i2 : Fin 3),
      (∀ u v : Fin 17, u ≠ v → (c i0).Adj u v ∨ (c i1).Adj u v ∨ (c i2).Adj u v) →
      46 ≤ edgeCount (c i0) Finset.univ → False := by
    intro i0 i1 i2 hcov_ijk hge46
    have halpha : ∀ I : Finset (Fin 17), I.card = 8 → 1 ≤ edgeCount (c i0) I := fun I hIc =>
      alpha_le_seven_k17 (hno' i0) (hno' i1) (hno' i2) hcov_ijk hIc
    have hthmA : ∀ S : Finset (Fin 17), S.card = 9 → 3 ≤ edgeCount (c i0) S := fun S hSc =>
      k9_minus_le2_edges_ramsey (hno' i0) (hno' i1) (hno' i2) hcov_ijk hSc
    have hle45 := no_c5_free_fin17_ge_46 (c i0) (Fintype.card_fin 17) (hno' i0) halpha hthmA
    omega
  fin_cases i
  · exact hkill_color 0 1 2 hcov_all hedge46
  · exact hkill_color 1 0 2 (fun u v huv => by
      rcases hcov_all u v huv with h0 | h1 | h2
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)) hedge46
  · exact hkill_color 2 0 1 (fun u v huv => by
      rcases hcov_all u v huv with h0 | h1 | h2
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h2) hedge46

end Erdos556C5
