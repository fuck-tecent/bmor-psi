import Conjectures.Goldbach.BuchstabD1aMultibandL1.Bounds
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r0s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r0s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r0s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r0s3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r0s4
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r1s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r1s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r1s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r1s3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r2s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r2s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r2s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r2s3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r3s0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r3s1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r3s2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg6r3s3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt6r0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt6r1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt6r2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt6r3
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem connect6 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (hz : Scaled m H) (hm : m ≤ 332800*(1/1000000)) (hl : 333000*(1/1000000) ≤ ν)
    (hu : ν ≤ 500000*(1/1000000))
    (h0 : (v (f 0)) ≤ 90000*(1/1000000))
    (h1 : (v (f 1)) ≤ (v (f 0)))
    (h2 : (v (f 2)) ≤ (v (f 1)))
    (h3 : (v (f 3)) ≤ (v (f 2)))
    (h4 : (v (f 4)) ≤ (v (f 3)))
    (h5 : (v (f 5)) ≤ (v (f 4)))
    (h6 : 0 ≤ (v (f 5)))
    (h7 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) + (v (f 5)) ≤ H)
    (h8 : 2*(499835*(1/1000000) + (1248617*(1/1000000)-2*H)) < 2*m + 2*((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) + 3*(v (f 5)))
    (h9 : m + (0) + 3*(v (f 0)) ≤ H)
    (h10 : m + ((v (f 0)) + (v (f 1))) + 3*(v (f 2)) ≤ H)
    (h11 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3))) + 3*(v (f 4)) ≤ H) :
    Good v ([0,1,2,3,4,5].map f) m H ν := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  have hb : 499970*(1/1000000)-ν ≤ max 0 (0.49997-ν) := by
    exact le_trans (by norm_num) (le_max_right 0 (0.49997-ν))
  have hw := le_max_left 0 (0.49997-ν)
  unfold Scaled at hz
  have exclude : ¬ ((200000*(1/1000000) ≤ m ∧ m ≤ 210000*(1/1000000) ∧ H = 572250*(1/1000000)) ∨
    (210000*(1/1000000) ≤ m ∧ m ≤ 220000*(1/1000000) ∧ H = 570750*(1/1000000)) ∨
    (220000*(1/1000000) ≤ m ∧ m ≤ 230000*(1/1000000) ∧ H = 571500*(1/1000000)) ∨
    (230000*(1/1000000) ≤ m ∧ m ≤ 240000*(1/1000000) ∧ H = 572750*(1/1000000)) ∨
    (240000*(1/1000000) ≤ m ∧ m ≤ 250000*(1/1000000) ∧ H = 574000*(1/1000000)) ∨
    (320000*(1/1000000) ≤ m ∧ m ≤ 330000*(1/1000000) ∧ H = 574500*(1/1000000)) ∨
    (330000*(1/1000000) ≤ m ∧ m ≤ 340000*(1/1000000) ∧ H = 575250*(1/1000000))) := by
    intro hy
    exact (series6_16 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hy).elim
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · rcases series6_0 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_000023 v f m H ν hc
    · exact opt6_000222 v f m H ν hc
    · exact opt6_030001 v f m H ν hc
  · rcases series6_1 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_030001 v f m H ν hc
    · exact opt6_000023 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_003002 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
  · rcases series6_2 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_122000 v f m H ν hc
    · exact opt6_003011 v f m H ν hc
    · exact opt6_000023 v f m H ν hc
    · exact opt6_030001 v f m H ν hc
    · exact opt6_000222 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
  · rcases series6_3 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_300002 v f m H ν hc
    · exact opt6_000023 v f m H ν hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_222000 v f m H ν hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_001222 v f m H ν hc
    · exact opt6_300112 v f m H ν hc
    · exact opt6_000222 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_300012 v f m H ν hc
  · rcases series6_4 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_000023 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_000133 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_300012 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_001222 v f m H ν hc
    · exact opt6_300002 v f m H ν hc
    · exact opt6_000222 v f m H ν hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_001133 v f m H ν hc
    · exact opt6_300112 v f m H ν hc
  · rcases series6_5 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_122000 v f m H ν hc
    · exact opt6_300002 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_001223 v f m H ν hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_000302 v f m H ν hc
    · exact opt6_001133 v f m H ν hc
    · exact opt6_001222 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_210003 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_000223 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
    · exact opt6_022011 v f m H ν hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_300012 v f m H ν hc
    · exact opt6_300112 v f m H ν hc
    · exact opt6_000222 v f m H ν hc
  · rcases series6_6 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_122000 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_003002 v f m H ν hc
    · exact opt6_022011 v f m H ν hc
    · exact opt6_300112 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_300012 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
    · exact opt6_210003 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_201130 v f m H ν hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_001133 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_001223 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_000223 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_000302 v f m H ν hc
  · rcases series6_7 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_201130 v f m H ν hc
    · exact opt6_000133 v f m H ν hc
    · exact opt6_000222 v f m H ν hc
    · exact opt6_120023 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_000223 v f m H ν hc
    · exact opt6_030001 v f m H ν hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_210003 v f m H ν hc
    · exact opt6_001222 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_122000 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_001223 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_003002 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_000302 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_022011 v f m H ν hc
    · exact opt6_300002 v f m H ν hc
    · exact opt6_000023 v f m H ν hc
  · rcases series6_8 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_210003 v f m H ν hc
    · exact opt6_001222 v f m H ν hc
    · exact opt6_000302 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_030003 v f m H ν hc
    · exact opt6_030001 v f m H ν hc
    · exact opt6_120003 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
  · exact (exclude (Or.inl hz)).elim
  · exact (exclude (Or.inr (Or.inl hz))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inl hz)))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inl hz))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))).elim
  · rcases series6_9 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc
    · exact opt6_000003 v f m H ν hc
    · exact opt6_001223 v f m H ν hc
    · exact opt6_122200 v f m H ν hc
    · exact opt6_222201 v f m H ν hc
    · exact opt6_003300 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_003301 v f m H ν hc
  · rcases series6_10 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_222001 v f m H ν hc
    · exact opt6_122200 v f m H ν hc
    · exact opt6_001133 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_011223 v f m H ν hc
    · exact opt6_133011 v f m H ν hc
    · exact opt6_000133 v f m H ν hc
    · exact opt6_000302 v f m H ν hc
    · exact opt6_222000 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
  · rcases series6_11 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_030003 v f m H ν hc
    · exact opt6_122200 v f m H ν hc
    · exact opt6_030000 v f m H ν hc
    · exact opt6_003300 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
    · exact opt6_222201 v f m H ν hc
    · exact opt6_130022 v f m H ν hc
    · exact opt6_003301 v f m H ν hc
  · rcases series6_12 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_300112 v f m H ν hc
    · exact opt6_001133 v f m H ν hc
    · exact opt6_011233 v f m H ν hc
    · exact opt6_130022 v f m H ν hc
    · exact opt6_300012 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_003300 v f m H ν hc
    · exact opt6_000223 v f m H ν hc
    · exact opt6_030003 v f m H ν hc
    · exact opt6_003301 v f m H ν hc
    · exact opt6_122200 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
    · exact opt6_222201 v f m H ν hc
    · exact opt6_133011 v f m H ν hc
    · exact opt6_122220 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_103003 v f m H ν hc
    · exact opt6_002223 v f m H ν hc
    · exact opt6_222000 v f m H ν hc
    · exact opt6_222001 v f m H ν hc
    · exact opt6_120023 v f m H ν hc
    · exact opt6_300002 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_222011 v f m H ν hc
    · exact opt6_230000 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_301112 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_110233 v f m H ν hc
    · exact opt6_000233 v f m H ν hc
  · rcases series6_13 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_300011 v f m H ν hc
    · exact opt6_122200 v f m H ν hc
    · exact opt6_022222 v f m H ν hc
    · exact opt6_013312 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_300112 v f m H ν hc
    · exact opt6_211222 v f m H ν hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_222201 v f m H ν hc
    · exact opt6_113302 v f m H ν hc
    · exact opt6_330000 v f m H ν hc
    · exact opt6_130022 v f m H ν hc
    · exact opt6_330011 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
    · exact opt6_120023 v f m H ν hc
    · exact opt6_300111 v f m H ν hc
    · exact opt6_000233 v f m H ν hc
    · exact opt6_001223 v f m H ν hc
    · exact opt6_000223 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_011233 v f m H ν hc
    · exact opt6_111233 v f m H ν hc
    · exact opt6_300012 v f m H ν hc
    · exact opt6_300110 v f m H ν hc
    · exact opt6_001133 v f m H ν hc
    · exact opt6_220000 v f m H ν hc
    · exact opt6_300002 v f m H ν hc
    · exact opt6_222000 v f m H ν hc
    · exact opt6_201130 v f m H ν hc
    · exact opt6_301112 v f m H ν hc
    · exact opt6_003300 v f m H ν hc
    · exact opt6_002223 v f m H ν hc
    · exact opt6_122220 v f m H ν hc
    · exact opt6_331111 v f m H ν hc
    · exact opt6_222001 v f m H ν hc
  · rcases series6_14 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_300001 v f m H ν hc
    · exact opt6_300000 v f m H ν hc
    · exact opt6_330011 v f m H ν hc
    · exact opt6_222000 v f m H ν hc
    · exact opt6_330000 v f m H ν hc
    · exact opt6_003301 v f m H ν hc
    · exact opt6_122200 v f m H ν hc
    · exact opt6_222201 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_211222 v f m H ν hc
  · rcases series6_15 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz with hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt6_111233 v f m H ν hc
    · exact opt6_000033 v f m H ν hc
    · exact opt6_000233 v f m H ν hc
    · exact opt6_222300 v f m H ν hc
    · exact opt6_222301 v f m H ν hc
    · exact opt6_002223 v f m H ν hc
    · exact opt6_330000 v f m H ν hc
    · exact opt6_220002 v f m H ν hc
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz)))))))).elim

end ChenMass.Pack.Hybrid
