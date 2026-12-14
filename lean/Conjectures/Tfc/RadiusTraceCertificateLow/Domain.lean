import Conjectures.Tfc.RadiusTraceCertificateLow.CapsDefs
import Conjectures.Tfc.RadiusTraceCertificateLow.Kernel

namespace LowDomain

abbrev Entry := (ℚ × ℚ) × (ℚ × ℚ) × ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
def cells : List Entry := [
      ((0,4/5),(5,10),(160132447, -48954967, 0),(215684, -1113956, 0)),
      ((0,4/5),(10,15),(238251445, -61694462, 0),(198134, -1105380, 0)),
      ((0,4/5),(15,20),(288455494, -67716740, 0),(269114, -1132880, 0)),
      ((0,4/5),(20,25),(315435327, -70196962, 0),(454368, -1179404, 0)),
      ((0,4/5),(25,30),(356584298, -73338244, 0),(626184, -1223929, 0)),
      ((0,4/5),(30,35),(474473070, -86479074, 0),(20581, -1211858, 0)),
      ((4/5,43/50),(5,15/2),(131505340, -43077575, 0),(251581, -1039178, 0)),
      ((4/5,43/50),(15/2,10),(162295052, -48134760, 0),(259301, -1036042, 0)),
      ((4/5,43/50),(10,25/2),(202007872, -54619322, 0),(268194, -1030839, 0)),
      ((4/5,43/50),(25/2,15),(234578689, -60698508, 0),(256747, -1041693, 0)),
      ((4/5,43/50),(15,35/2),(234630658, -60588532, 0),(257703, -1038362, 0)),
      ((4/5,43/50),(35/2,20),(300049215, -70507046, 0),(260623, -1053321, 0)),
      ((4/5,43/50),(20,45/2),(334017470, -75889386, 0),(259007, -1058736, 0)),
      ((4/5,43/50),(45/2,25),(334543991, -75316013, 0),(261674, -1065918, 0)),
      ((4/5,43/50),(25,55/2),(357586479, -78176915, 0),(416443, -1099235, 0)),
      ((4/5,43/50),(55/2,30),(358856986, -77438040, 0),(416955, -1119279, 0)),
      ((4/5,43/50),(30,65/2),(455050244, -90514261, 0),(157149, -1103626, 0)),
      ((4/5,43/50),(65/2,35),(482886419, -92091544, 0),(153501, -1136730, 0))]

noncomputable def eligible := fun (R β μ : ℝ) =>
  0 < μ ∧ μ^4 ≤ 35 ∧ 4*Real.pi*R^3*μ ≤ 3*(132/25) ∧ 5 ≤ β ∧ β ≤ μ^4
noncomputable def inside := fun (row : Entry) (R β : ℝ) =>
  R ∈ Set.Ioc (row.1.1 : ℝ) (row.1.2 : ℝ) ∧
  β ∈ Set.Icc (row.2.1.1 : ℝ) (row.2.1.2 : ℝ)

theorem mass (R β μ : ℝ) (he : eligible R β μ) :
    μ ≤ (LowCaps.M : ℝ) ∧ β ≤ 35 := by
  obtain ⟨hu,h4,_,_,hb⟩ := he
  apply And.intro _ (hb.trans h4)
  apply (pow_le_pow_iff_left₀ hu.le (by norm_num [LowCaps.M] : 0 ≤ (LowCaps.M:ℝ))
    (by decide : 4 ≠ 0)).mp
  exact h4.trans (by norm_num [LowCaps.M])

set_option maxHeartbeats 1800000 in
theorem coverage : ∀ R ∈ Set.Ioc (0 : ℝ) (43/50),
    ∀ β μ, eligible R β μ → ∃ row ∈ cells, inside row R β := by
  intro R hR β μ he
  have h0 := he.2.2.2.1
  have htop := (mass R β μ he).2
  have pick (a c l h : ℚ) (p q : ℤ × ℤ × ℤ)
      (hmem : ((a,c),(l,h),p,q) ∈ cells)
      (hsub : R ∈ Set.Ioc (a:ℝ) (c:ℝ))
      (hl : (l:ℝ) ≤ β) (hh : β ≤ (h:ℝ)) :
      ∃ row ∈ cells, inside row R β :=
    ⟨_,hmem,hsub,hl,hh⟩
  by_cases mid : R ≤ 4/5
  · have hsub : R ∈ Set.Ioc (0:ℝ) (4/5) := ⟨hR.1,mid⟩
    rcases le_total β (10 : ℝ) with hh|h1
    · exact pick (0) (4/5) (5) (10) (160132447,-48954967,0) (215684,-1113956,0)
        (by simp only [cells,List.mem_cons]; exact Or.inl trivial)
        (by push_cast; exact hsub) (by push_cast; exact h0) (by push_cast; exact hh)
    rcases le_total β (15 : ℝ) with hh|h2
    · exact pick (0) (4/5) (10) (15) (238251445,-61694462,0) (198134,-1105380,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inl trivial))
        (by push_cast; exact hsub) (by push_cast; exact h1) (by push_cast; exact hh)
    rcases le_total β (20 : ℝ) with hh|h3
    · exact pick (0) (4/5) (15) (20) (288455494,-67716740,0) (269114,-1132880,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial)))
        (by push_cast; exact hsub) (by push_cast; exact h2) (by push_cast; exact hh)
    rcases le_total β (25 : ℝ) with hh|h4
    · exact pick (0) (4/5) (20) (25) (315435327,-70196962,0) (454368,-1179404,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial))))
        (by push_cast; exact hsub) (by push_cast; exact h3) (by push_cast; exact hh)
    rcases le_total β (30 : ℝ) with hh|h5
    · exact pick (0) (4/5) (25) (30) (356584298,-73338244,0) (626184,-1223929,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))
        (by push_cast; exact hsub) (by push_cast; exact h4) (by push_cast; exact hh)
    exact pick (0) (4/5) (30) (35) (474473070,-86479074,0) (20581,-1211858,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))
        (by push_cast; exact hsub) (by push_cast; exact h5) (by push_cast; exact htop)
  · have hsub : R ∈ Set.Ioc (4/5:ℝ) (43/50) := ⟨lt_of_not_ge mid,hR.2⟩
    rcases le_total β (15/2 : ℝ) with hh|h1
    · exact pick (4/5) (43/50) (5) (15/2) (131505340,-43077575,0) (251581,-1039178,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))
        (by push_cast; exact hsub) (by push_cast; exact h0) (by push_cast; exact hh)
    rcases le_total β (10 : ℝ) with hh|h2
    · exact pick (4/5) (43/50) (15/2) (10) (162295052,-48134760,0) (259301,-1036042,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))
        (by push_cast; exact hsub) (by push_cast; exact h1) (by push_cast; exact hh)
    rcases le_total β (25/2 : ℝ) with hh|h3
    · exact pick (4/5) (43/50) (10) (25/2) (202007872,-54619322,0) (268194,-1030839,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))
        (by push_cast; exact hsub) (by push_cast; exact h2) (by push_cast; exact hh)
    rcases le_total β (15 : ℝ) with hh|h4
    · exact pick (4/5) (43/50) (25/2) (15) (234578689,-60698508,0) (256747,-1041693,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h3) (by push_cast; exact hh)
    rcases le_total β (35/2 : ℝ) with hh|h5
    · exact pick (4/5) (43/50) (15) (35/2) (234630658,-60588532,0) (257703,-1038362,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h4) (by push_cast; exact hh)
    rcases le_total β (20 : ℝ) with hh|h6
    · exact pick (4/5) (43/50) (35/2) (20) (300049215,-70507046,0) (260623,-1053321,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h5) (by push_cast; exact hh)
    rcases le_total β (45/2 : ℝ) with hh|h7
    · exact pick (4/5) (43/50) (20) (45/2) (334017470,-75889386,0) (259007,-1058736,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h6) (by push_cast; exact hh)
    rcases le_total β (25 : ℝ) with hh|h8
    · exact pick (4/5) (43/50) (45/2) (25) (334543991,-75316013,0) (261674,-1065918,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h7) (by push_cast; exact hh)
    rcases le_total β (55/2 : ℝ) with hh|h9
    · exact pick (4/5) (43/50) (25) (55/2) (357586479,-78176915,0) (416443,-1099235,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h8) (by push_cast; exact hh)
    rcases le_total β (30 : ℝ) with hh|h10
    · exact pick (4/5) (43/50) (55/2) (30) (358856986,-77438040,0) (416955,-1119279,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h9) (by push_cast; exact hh)
    rcases le_total β (65/2 : ℝ) with hh|h11
    · exact pick (4/5) (43/50) (30) (65/2) (455050244,-90514261,0) (157149,-1103626,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h10) (by push_cast; exact hh)
    exact pick (4/5) (43/50) (65/2) (35) (482886419,-92091544,0) (153501,-1136730,0)
        (by simp only [cells,List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))))
        (by push_cast; exact hsub) (by push_cast; exact h11) (by push_cast; exact htop)
end LowDomain
