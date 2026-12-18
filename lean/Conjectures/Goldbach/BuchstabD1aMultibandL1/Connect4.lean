import Conjectures.Goldbach.BuchstabD1aMultibandL1.Bounds
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg4r0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg4r1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg4r2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg4r3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt4r0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt4r1
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem connect4 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (hz : Scaled m H) (hm : m ≤ 332800*(1/1000000)) (hl : 333000*(1/1000000) ≤ ν)
    (hu : ν ≤ 500000*(1/1000000))
    (h0 : (v (f 0)) ≤ 90000*(1/1000000))
    (h1 : (v (f 1)) ≤ (v (f 0)))
    (h2 : (v (f 2)) ≤ (v (f 1)))
    (h3 : (v (f 3)) ≤ (v (f 2)))
    (h4 : 0 ≤ (v (f 3)))
    (h5 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3))) + (v (f 3)) ≤ H)
    (h6 : 2*(499835*(1/1000000) + (1248617*(1/1000000)-2*H)) < 2*m + 2*((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3))) + 3*(v (f 3)))
    (h7 : m + (0) + 3*(v (f 0)) ≤ H)
    (h8 : m + ((v (f 0)) + (v (f 1))) + 3*(v (f 2)) ≤ H) :
    Good v ([0,1,2,3].map f) m H ν := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  have hb : 499970*(1/1000000)-ν ≤ max 0 (0.49997-ν) := by
    exact le_trans (by norm_num) (le_max_right 0 (0.49997-ν))
  have hw := le_max_left 0 (0.49997-ν)
  unfold Scaled at hz
  have exclude : ¬ ((210000*(1/1000000) ≤ m ∧ m ≤ 220000*(1/1000000) ∧ H = 570750*(1/1000000))) := by
    intro hy
    exact (series4_22 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hy).elim
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · rcases series4_0 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
  · rcases series4_1 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
  · rcases series4_2 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
  · rcases series4_3 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
  · rcases series4_4 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
  · rcases series4_5 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0122 v f m H ν hc
  · rcases series4_6 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
  · rcases series4_7 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0122 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
  · rcases series4_8 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
  · rcases series4_9 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc
    · exact opt4_0000 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
  · exact (exclude (hz)).elim
  · rcases series4_10 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3002 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
  · rcases series4_11 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_0222 v f m H ν hc
  · rcases series4_12 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc
    · exact opt4_0222 v f m H ν hc
    · exact opt4_3110 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
  · rcases series4_13 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_2201 v f m H ν hc
    · exact opt4_0222 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
  · rcases series4_14 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0222 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
  · rcases series4_15 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0133 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_0302 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_1222 v f m H ν hc
    · exact opt4_2201 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
  · rcases series4_16 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_3111 v f m H ν hc
    · exact opt4_3110 v f m H ν hc
    · exact opt4_1222 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0222 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_0302 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
  · rcases series4_17 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt4_1133 v f m H ν hc
    · exact opt4_3110 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_3111 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_0122 v f m H ν hc
    · exact opt4_2220 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_1222 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_1312 v f m H ν hc
    · exact opt4_2221 v f m H ν hc
  · rcases series4_18 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt4_3110 v f m H ν hc
    · exact opt4_0302 v f m H ν hc
    · exact opt4_2221 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_1133 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_0133 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_3011 v f m H ν hc
    · exact opt4_2220 v f m H ν hc
  · rcases series4_19 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_0302 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_3002 v f m H ν hc
    · exact opt4_0223 v f m H ν hc
    · exact opt4_2220 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
    · exact opt4_2221 v f m H ν hc
    · exact opt4_3001 v f m H ν hc
  · rcases series4_20 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc
    · exact opt4_0003 v f m H ν hc
    · exact opt4_1230 v f m H ν hc
    · exact opt4_0023 v f m H ν hc
    · exact opt4_2200 v f m H ν hc
    · exact opt4_1222 v f m H ν hc
  · rcases series4_21 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 hz with hc | hc | hc | hc | hc | hc
    · exact opt4_1223 v f m H ν hc
    · exact opt4_3110 v f m H ν hc
    · exact opt4_0223 v f m H ν hc
    · exact opt4_0033 v f m H ν hc
    · exact opt4_3000 v f m H ν hc
    · exact opt4_3001 v f m H ν hc

end ChenMass.Pack.Hybrid
