import Conjectures.Goldbach.BuchstabD1aMultibandL1.Bounds
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg10r0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg10r1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg10r2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg10r3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt10r0
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem connect10 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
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
    (h8 : (v (f 8)) ≤ (v (f 7)))
    (h9 : (v (f 9)) ≤ (v (f 8)))
    (h10 : 0 ≤ (v (f 9)))
    (h11 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) + (v (f 9)) ≤ H)
    (h12 : 2*(499835*(1/1000000) + (1248617*(1/1000000)-2*H)) < 2*m + 2*((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7)) + (v (f 8)) + (v (f 9))) + 3*(v (f 9)))
    (h13 : m + (0) + 3*(v (f 0)) ≤ H)
    (h14 : m + ((v (f 0)) + (v (f 1))) + 3*(v (f 2)) ≤ H)
    (h15 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3))) + 3*(v (f 4)) ≤ H)
    (h16 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5))) + 3*(v (f 6)) ≤ H)
    (h17 : m + ((v (f 0)) + (v (f 1)) + (v (f 2)) + (v (f 3)) + (v (f 4)) + (v (f 5)) + (v (f 6)) + (v (f 7))) + 3*(v (f 8)) ≤ H) :
    Good v ([0,1,2,3,4,5,6,7,8,9].map f) m H ν := by
  have he : (0:ℝ) < 1/1000000 := by norm_num
  have hb : 499970*(1/1000000)-ν ≤ max 0 (0.49997-ν) := by
    exact le_trans (by norm_num) (le_max_right 0 (0.49997-ν))
  have hw := le_max_left 0 (0.49997-ν)
  unfold Scaled at hz
  have exclude : ¬ ((110000*(1/1000000) ≤ m ∧ m ≤ 120000*(1/1000000) ∧ H = 574500*(1/1000000)) ∨
    (120000*(1/1000000) ≤ m ∧ m ≤ 130000*(1/1000000) ∧ H = 574500*(1/1000000)) ∨
    (130000*(1/1000000) ≤ m ∧ m ≤ 140000*(1/1000000) ∧ H = 574750*(1/1000000)) ∨
    (140000*(1/1000000) ≤ m ∧ m ≤ 150000*(1/1000000) ∧ H = 575750*(1/1000000)) ∨
    (150000*(1/1000000) ≤ m ∧ m ≤ 160000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (190000*(1/1000000) ≤ m ∧ m ≤ 200000*(1/1000000) ∧ H = 574750*(1/1000000)) ∨
    (200000*(1/1000000) ≤ m ∧ m ≤ 210000*(1/1000000) ∧ H = 572250*(1/1000000)) ∨
    (210000*(1/1000000) ≤ m ∧ m ≤ 220000*(1/1000000) ∧ H = 570750*(1/1000000)) ∨
    (220000*(1/1000000) ≤ m ∧ m ≤ 230000*(1/1000000) ∧ H = 571500*(1/1000000)) ∨
    (230000*(1/1000000) ≤ m ∧ m ≤ 240000*(1/1000000) ∧ H = 572750*(1/1000000)) ∨
    (240000*(1/1000000) ≤ m ∧ m ≤ 250000*(1/1000000) ∧ H = 574000*(1/1000000)) ∨
    (250000*(1/1000000) ≤ m ∧ m ≤ 260000*(1/1000000) ∧ H = 575250*(1/1000000)) ∨
    (260000*(1/1000000) ≤ m ∧ m ≤ 270000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (270000*(1/1000000) ≤ m ∧ m ≤ 280000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (280000*(1/1000000) ≤ m ∧ m ≤ 290000*(1/1000000) ∧ H = 577750*(1/1000000)) ∨
    (290000*(1/1000000) ≤ m ∧ m ≤ 300000*(1/1000000) ∧ H = 577500*(1/1000000)) ∨
    (300000*(1/1000000) ≤ m ∧ m ≤ 310000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (310000*(1/1000000) ≤ m ∧ m ≤ 320000*(1/1000000) ∧ H = 576500*(1/1000000)) ∨
    (320000*(1/1000000) ≤ m ∧ m ≤ 330000*(1/1000000) ∧ H = 574500*(1/1000000)) ∨
    (330000*(1/1000000) ≤ m ∧ m ≤ 340000*(1/1000000) ∧ H = 575250*(1/1000000))) := by
    intro hy
    exact (series10_3 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) (v (f 8)) (v (f 9)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hy).elim
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact (exclude (Or.inl hz)).elim
  · exact (exclude (Or.inr (Or.inl hz))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inl hz)))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inl hz))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))).elim
  · rcases series10_0 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) (v (f 8)) (v (f 9)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt10_0001133012 v f m H ν hc
    · exact opt10_0000000033 v f m H ν hc
    · exact opt10_0000000233 v f m H ν hc
    · exact opt10_0000022222 v f m H ν hc
    · exact opt10_0000123300 v f m H ν hc
    · exact opt10_0000223000 v f m H ν hc
    · exact opt10_3000000002 v f m H ν hc
    · exact opt10_0000001233 v f m H ν hc
    · exact opt10_0000022301 v f m H ν hc
    · exact opt10_0001122003 v f m H ν hc
    · exact opt10_0000331111 v f m H ν hc
  · rcases series10_1 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) (v (f 8)) (v (f 9)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt10_3000000000 v f m H ν hc
    · exact opt10_0001122222 v f m H ν hc
    · exact opt10_0000001233 v f m H ν hc
    · exact opt10_0000022301 v f m H ν hc
    · exact opt10_0001122003 v f m H ν hc
    · exact opt10_0000022222 v f m H ν hc
    · exact opt10_0000223000 v f m H ν hc
    · exact opt10_0000000233 v f m H ν hc
    · exact opt10_0000331111 v f m H ν hc
    · exact opt10_3000000002 v f m H ν hc
    · exact opt10_0001133012 v f m H ν hc
    · exact opt10_0000000033 v f m H ν hc
    · exact opt10_0000033012 v f m H ν hc
    · exact opt10_0001222301 v f m H ν hc
  · rcases series10_2 _ _ m H ν (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5)) (v (f 6)) (v (f 7)) (v (f 8)) (v (f 9)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hz with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact opt10_0000223000 v f m H ν hc
    · exact opt10_0001122222 v f m H ν hc
    · exact opt10_0001122003 v f m H ν hc
    · exact opt10_0001133012 v f m H ν hc
    · exact opt10_0000000033 v f m H ν hc
    · exact opt10_0000000233 v f m H ν hc
    · exact opt10_0001222301 v f m H ν hc
    · exact opt10_0000022222 v f m H ν hc
    · exact opt10_0000123300 v f m H ν hc
    · exact opt10_0000033012 v f m H ν hc
    · exact opt10_3000000002 v f m H ν hc
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))))))))))))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz))))))))))))))))))))).elim

end ChenMass.Pack.Hybrid
