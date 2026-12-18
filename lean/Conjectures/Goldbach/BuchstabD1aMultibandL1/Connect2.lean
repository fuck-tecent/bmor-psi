import Conjectures.Goldbach.BuchstabD1aMultibandL1.Bounds
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg2r0
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg2r1
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg2r2
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Seg2r3
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Opt2r0
namespace ChenMass.Pack.Hybrid
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem connect2 {α : Type*} (v : α → ℝ) (f : ℕ → α) (m H ν : ℝ)
    (hz : Scaled m H) (hm : m ≤ 332800*(1/1000000)) (hl : 333000*(1/1000000) ≤ ν)
    (hu : ν ≤ 500000*(1/1000000))
    (h0 : (v (f 0)) ≤ 90000*(1/1000000))
    (h1 : (v (f 1)) ≤ (v (f 0)))
    (h2 : 0 ≤ (v (f 1)))
    (h3 : m + ((v (f 0)) + (v (f 1))) + (v (f 1)) ≤ H)
    (h4 : 2*(499835*(1/1000000) + (1248617*(1/1000000)-2*H)) < 2*m + 2*((v (f 0)) + (v (f 1))) + 3*(v (f 1)))
    (h5 : m + (0) + 3*(v (f 0)) ≤ H) :
    Good v ([0,1].map f) m H ν := by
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
    (160000*(1/1000000) ≤ m ∧ m ≤ 170000*(1/1000000) ∧ H = 576750*(1/1000000)) ∨
    (170000*(1/1000000) ≤ m ∧ m ≤ 180000*(1/1000000) ∧ H = 577250*(1/1000000)) ∨
    (180000*(1/1000000) ≤ m ∧ m ≤ 190000*(1/1000000) ∧ H = 577250*(1/1000000)) ∨
    (190000*(1/1000000) ≤ m ∧ m ≤ 200000*(1/1000000) ∧ H = 574750*(1/1000000)) ∨
    (200000*(1/1000000) ≤ m ∧ m ≤ 210000*(1/1000000) ∧ H = 572250*(1/1000000)) ∨
    (210000*(1/1000000) ≤ m ∧ m ≤ 220000*(1/1000000) ∧ H = 570750*(1/1000000)) ∨
    (220000*(1/1000000) ≤ m ∧ m ≤ 230000*(1/1000000) ∧ H = 571500*(1/1000000)) ∨
    (230000*(1/1000000) ≤ m ∧ m ≤ 240000*(1/1000000) ∧ H = 572750*(1/1000000)) ∨
    (240000*(1/1000000) ≤ m ∧ m ≤ 250000*(1/1000000) ∧ H = 574000*(1/1000000)) ∨
    (250000*(1/1000000) ≤ m ∧ m ≤ 260000*(1/1000000) ∧ H = 575250*(1/1000000)) ∨
    (260000*(1/1000000) ≤ m ∧ m ≤ 270000*(1/1000000) ∧ H = 576250*(1/1000000)) ∨
    (270000*(1/1000000) ≤ m ∧ m ≤ 280000*(1/1000000) ∧ H = 576250*(1/1000000))) := by
    intro hy
    exact (series2_6 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hy).elim
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact (exclude (Or.inl hz)).elim
  · exact (exclude (Or.inr (Or.inl hz))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inl hz)))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inl hz))))).elim
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))).elim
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
  · exact (exclude (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz)))))))))))))))))).elim
  · rcases series2_0 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hz with hc | hc | hc
    · exact opt2_22 v f m H ν hc
    · exact opt2_00 v f m H ν hc
    · exact opt2_03 v f m H ν hc
  · rcases series2_1 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hz with hc | hc | hc
    · exact opt2_00 v f m H ν hc
    · exact opt2_22 v f m H ν hc
    · exact opt2_03 v f m H ν hc
  · rcases series2_2 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hz with hc | hc | hc
    · exact opt2_03 v f m H ν hc
    · exact opt2_00 v f m H ν hc
    · exact opt2_22 v f m H ν hc
  · rcases series2_3 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hz with hc | hc | hc
    · exact opt2_00 v f m H ν hc
    · exact opt2_22 v f m H ν hc
    · exact opt2_03 v f m H ν hc
  · rcases series2_4 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hz with hc | hc | hc
    · exact opt2_00 v f m H ν hc
    · exact opt2_22 v f m H ν hc
    · exact opt2_03 v f m H ν hc
  · rcases series2_5 _ _ m H ν (v (f 0)) (v (f 1)) he hb hw hm hl hu h0 h1 h2 h3 h4 h5 hz with hc | hc | hc
    · exact opt2_22 v f m H ν hc
    · exact opt2_03 v f m H ν hc
    · exact opt2_00 v f m H ν hc

end ChenMass.Pack.Hybrid
