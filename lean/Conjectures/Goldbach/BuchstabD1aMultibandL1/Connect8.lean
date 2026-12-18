import Conjectures.Goldbach.BuchstabD1aMultibandL1.Bounds
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r0s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r0s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r0s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r1s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r1s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r1s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r2s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r2s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r2s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r3s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg8r3s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt8r0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt8r1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt8r2
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem connect8 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (hz : Scaled m H) (hm : m ≤ 332800*(1/1000000)) (hl : 333000*(1/1000000) ≤ ν)
    (hu : ν ≤ 500000*(1/1000000))
    (h0 : (v (f 0)) ≤ 90000*(1/1000000))
    (h1 : (v (f 1)) ≤ (v (f 0)))
    (h2 : (v (f 2)) ≤ (v (f 1)))
    (h3 : (v (f 3)) ≤ (v (f 2)))
    (h4 : (v (f 4)) ≤ (v (f 3)))
    (h5 : (v (f 5)) ≤ (v (f 4)))
    (h6 : (v (f 6)) ≤ (v (f 5)))
    (h7 : (v (f 7)) ≤ (v (f 6)))
    (h8 : 0 ≤ (v (f 7)))
    (h9 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) + (v (f 7)) ≤ H)
    (h10 : 2*(499835*(1/1000000) + (1248617*(1/1000000)-2*H)) < 2*m + 2*((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) + 3*(v (f 7)))
    (h11 : m + (0) + 3*(v (f 0)) ≤ H)
    (h12 : m + ((v (f 0)) + (v (f 1))) + 3*(v (f 2)) ≤ H)
    (h13 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3))) + 3*(v (f 4)) ≤ H)
    (h14 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) + 3*(v (f 6)) ≤ H) :
    Good v ([0,1,2,3,4,5,6,7].map f) m H ν := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  have hb : 499970*(1/1000000)-ν ≤ max 0 (0.49997-ν) := by
    exact le_trans (by norm_num) (le_max_right 0 (0.49997-ν))
  have hw := le_max_left 0 (0.49997-ν)
  unfold Scaled at hz
  have exclude : ¬ ((190000*(1/1000000) ≤ m ∧ m ≤ 200000*(1/1000000) ∧ H = 574750*(1/1000000)) ∨
    (200000*(1/1000000) ≤ m ∧ m ≤ 210000*(1/1000000) ∧ H = 572250*(1/1000000)) ∨
    (210000*(1/1000000) ≤ m ∧ m ≤ 220000*(1/1000000) ∧ H = 570750*(1/1000000)) ∨
    (220000*(1/1000000) ≤ m ∧ m ≤ 230000*(1/1000000) ∧ H = 571500*(1/1000000)) ∨
    (230000*(1/1000000) ≤ m ∧ m ≤ 240000*(1/1000000) ∧ H = 572750*(1/1000000)) ∨
    (240000*(1/1000000) ≤ m ∧ m ≤ 250000*(1/1000000) ∧ H = 574000*(1/1000000)) ∨
    (250000*(1/1000000) ≤ m ∧ m ≤ 260000*(1/1000000) ∧ H = 575250*(1/1000000)) ∨
    (260000*(1/1000000) ≤ m ∧ m ≤ 270000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (270000*(1/1000000) ≤ m ∧ m ≤ 280000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (300000*(1/1000000) ≤ m ∧ m ≤ 310000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (310000*(1/1000000) ≤ m ∧ m ≤ 320000*(1/1000000) ∧ H = 576500*(1/1000000)) ∨
    (320000*(1/1000000) ≤ m ∧ m ≤ 330000*(1/1000000) ∧ H = 574500*(1/1000000)) ∨
    (330000*(1/1000000) ≤ m ∧ m ≤ 340000*(1/1000000) ∧ H = 575250*(1/1000000))) := by
    intro hy
    exact (series8_10 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hy).elim
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · rcases series8_0 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc
    · exact opt8_00001222 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
    · exact opt8_30000000 v f m H ν hc
    · exact opt8_02300000 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
  · rcases series8_1 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc
    · exact opt8_30000000 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
    · exact opt8_00000222 v f m H ν hc
    · exact opt8_00001222 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
  · rcases series8_2 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc
    · exact opt8_00000223 v f m H ν hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_00113000 v f m H ν hc
    · exact opt8_30000000 v f m H ν hc
    · exact opt8_00011330 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
  · rcases series8_3 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
    · exact opt8_00113300 v f m H ν hc
    · exact opt8_00012222 v f m H ν hc
    · exact opt8_00000223 v f m H ν hc
    · exact opt8_00112003 v f m H ν hc
    · exact opt8_02300000 v f m H ν hc
    · exact opt8_00002222 v f m H ν hc
    · exact opt8_00000003 v f m H ν hc
    · exact opt8_00222201 v f m H ν hc
  · rcases series8_4 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_00023002 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
    · exact opt8_00201222 v f m H ν hc
    · exact opt8_00002222 v f m H ν hc
    · exact opt8_00000223 v f m H ν hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_20000002 v f m H ν hc
    · exact opt8_02300000 v f m H ν hc
    · exact opt8_00113300 v f m H ν hc
    · exact opt8_00112003 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
    · exact opt8_30000000 v f m H ν hc
    · exact opt8_00000003 v f m H ν hc
    · exact opt8_01122300 v f m H ν hc
    · exact opt8_01330000 v f m H ν hc
    · exact opt8_02000023 v f m H ν hc
  · rcases series8_5 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_00023111 v f m H ν hc
    · exact opt8_00300222 v f m H ν hc
    · exact opt8_00112003 v f m H ν hc
    · exact opt8_01001133 v f m H ν hc
    · exact opt8_00112222 v f m H ν hc
    · exact opt8_00113300 v f m H ν hc
    · exact opt8_00222201 v f m H ν hc
    · exact opt8_00201222 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
    · exact opt8_00012222 v f m H ν hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_00123000 v f m H ν hc
    · exact opt8_02300000 v f m H ν hc
    · exact opt8_00000223 v f m H ν hc
    · exact opt8_01022301 v f m H ν hc
    · exact opt8_01122300 v f m H ν hc
    · exact opt8_02000023 v f m H ν hc
    · exact opt8_00002223 v f m H ν hc
    · exact opt8_00000233 v f m H ν hc
    · exact opt8_30000000 v f m H ν hc
    · exact opt8_00000003 v f m H ν hc
    · exact opt8_00011330 v f m H ν hc
    · exact opt8_02000123 v f m H ν hc
    · exact opt8_00002222 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
    · exact opt8_00133011 v f m H ν hc
    · exact opt8_00123002 v f m H ν hc
    · exact opt8_00022222 v f m H ν hc
    · exact opt8_00122222 v f m H ν hc
  · rcases series8_6 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_00201222 v f m H ν hc
    · exact opt8_10000223 v f m H ν hc
    · exact opt8_00000003 v f m H ν hc
    · exact opt8_00023002 v f m H ν hc
    · exact opt8_00113300 v f m H ν hc
    · exact opt8_01001133 v f m H ν hc
    · exact opt8_01220003 v f m H ν hc
    · exact opt8_02300000 v f m H ν hc
    · exact opt8_10002223 v f m H ν hc
    · exact opt8_00000223 v f m H ν hc
    · exact opt8_00123002 v f m H ν hc
    · exact opt8_02000023 v f m H ν hc
    · exact opt8_00000233 v f m H ν hc
    · exact opt8_00000222 v f m H ν hc
    · exact opt8_00011330 v f m H ν hc
    · exact opt8_00022222 v f m H ν hc
    · exact opt8_00002223 v f m H ν hc
    · exact opt8_00012222 v f m H ν hc
    · exact opt8_20000002 v f m H ν hc
    · exact opt8_00133011 v f m H ν hc
    · exact opt8_00222201 v f m H ν hc
    · exact opt8_13300000 v f m H ν hc
    · exact opt8_01022301 v f m H ν hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_00331111 v f m H ν hc
    · exact opt8_30000000 v f m H ν hc
    · exact opt8_01122003 v f m H ν hc
    · exact opt8_00002222 v f m H ν hc
    · exact opt8_00001222 v f m H ν hc
    · exact opt8_02000123 v f m H ν hc
    · exact opt8_01330000 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
    · exact opt8_00112222 v f m H ν hc
    · exact opt8_00122222 v f m H ν hc
  · rcases series8_7 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_00123002 v f m H ν hc
    · exact opt8_00012222 v f m H ν hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_20000002 v f m H ν hc
    · exact opt8_00123000 v f m H ν hc
    · exact opt8_00000223 v f m H ν hc
    · exact opt8_00000003 v f m H ν hc
    · exact opt8_01220003 v f m H ν hc
    · exact opt8_10000223 v f m H ν hc
    · exact opt8_10000233 v f m H ν hc
    · exact opt8_00122222 v f m H ν hc
    · exact opt8_00011330 v f m H ν hc
    · exact opt8_13300000 v f m H ν hc
    · exact opt8_02300000 v f m H ν hc
    · exact opt8_00022222 v f m H ν hc
    · exact opt8_01122003 v f m H ν hc
    · exact opt8_00112003 v f m H ν hc
    · exact opt8_00002223 v f m H ν hc
    · exact opt8_00002222 v f m H ν hc
    · exact opt8_02000023 v f m H ν hc
    · exact opt8_01330000 v f m H ν hc
    · exact opt8_00112222 v f m H ν hc
    · exact opt8_00331111 v f m H ν hc
    · exact opt8_01122300 v f m H ν hc
    · exact opt8_30000002 v f m H ν hc
    · exact opt8_00230001 v f m H ν hc
    · exact opt8_01222301 v f m H ν hc
    · exact opt8_01022301 v f m H ν hc
    · exact opt8_00000233 v f m H ν hc
    · exact opt8_10002223 v f m H ν hc
    · exact opt8_00023002 v f m H ν hc
    · exact opt8_00222201 v f m H ν hc
    · exact opt8_02000123 v f m H ν hc
    · exact opt8_30000000 v f m H ν hc
  · exact (exclude (Or.inl hz)).elim
  · exact (exclude (Or.inr (Or.inl hz))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inl hz)))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inl hz))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))).elim
  · rcases series8_8 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_10002223 v f m H ν hc
    · exact opt8_00000233 v f m H ν hc
    · exact opt8_00022222 v f m H ν hc
    · exact opt8_00112233 v f m H ν hc
    · exact opt8_01222301 v f m H ν hc
    · exact opt8_00000033 v f m H ν hc
    · exact opt8_02311122 v f m H ν hc
    · exact opt8_33000001 v f m H ν hc
    · exact opt8_10000233 v f m H ν hc
    · exact opt8_01122300 v f m H ν hc
    · exact opt8_00123002 v f m H ν hc
    · exact opt8_00300222 v f m H ν hc
    · exact opt8_00122222 v f m H ν hc
    · exact opt8_13300000 v f m H ν hc
    · exact opt8_10033112 v f m H ν hc
    · exact opt8_10122222 v f m H ν hc
    · exact opt8_01122003 v f m H ν hc
    · exact opt8_01222222 v f m H ν hc
    · exact opt8_33000000 v f m H ν hc
  · rcases series8_9 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt8_00000233 v f m H ν hc
    · exact opt8_01330000 v f m H ν hc
    · exact opt8_02000023 v f m H ν hc
    · exact opt8_33000000 v f m H ν hc
    · exact opt8_00113300 v f m H ν hc
    · exact opt8_01122300 v f m H ν hc
    · exact opt8_01122222 v f m H ν hc
    · exact opt8_00300222 v f m H ν hc
    · exact opt8_00022222 v f m H ν hc
    · exact opt8_01222301 v f m H ν hc
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz)))))))))))))).elim

end ChenMass.Pack.Hybrid
