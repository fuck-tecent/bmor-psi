import Conjectures.Tfc.RadiusTraceCertificateLow.Combine
import Conjectures.Tfc.RadiusTraceCertificateLow.Row1
import Conjectures.Tfc.RadiusTraceCertificateLow.Row2
import Conjectures.Tfc.RadiusTraceCertificateLow.Row3
import Conjectures.Tfc.RadiusTraceCertificateLow.Row4
import Conjectures.Tfc.RadiusTraceCertificateLow.Row5
import Conjectures.Tfc.RadiusTraceCertificateLow.Row6
import Conjectures.Tfc.RadiusTraceCertificateLow.Row7
import Conjectures.Tfc.RadiusTraceCertificateLow.Row8
import Conjectures.Tfc.RadiusTraceCertificateLow.Row9
import Conjectures.Tfc.RadiusTraceCertificateLow.Row10
import Conjectures.Tfc.RadiusTraceCertificateLow.Row11
import Conjectures.Tfc.RadiusTraceCertificateLow.Row12
import Conjectures.Tfc.RadiusTraceCertificateLow.Row13
import Conjectures.Tfc.RadiusTraceCertificateLow.Row14
import Conjectures.Tfc.RadiusTraceCertificateLow.Row15
import Conjectures.Tfc.RadiusTraceCertificateLow.Row16
import Conjectures.Tfc.RadiusTraceCertificateLow.Row17
import Conjectures.Tfc.RadiusTraceCertificateLow.Row18

namespace LowData
open LowMain LowDomain
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 2048 in
theorem allRows : ∀ row ∈ cells, Holds row := by
  have hc : cells = [entry rowDataR1P0, entry rowDataR2P0, entry rowDataR3P0, entry rowDataR4P0, entry rowDataR5P0, entry rowDataR6P0, entry rowDataR7P0, entry rowDataR8P0, entry rowDataR9P0, entry rowDataR10P0, entry rowDataR11P0, entry rowDataR12P0, entry rowDataR13P0, entry rowDataR14P0, entry rowDataR15P0, entry rowDataR16P0, entry rowDataR17P0, entry rowDataR18P0] := by decide +kernel
  intro row hrow
  rw [hc] at hrow
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact byrow rowDataR1P0 cap1 lst1 capok1 tailok1 order1 sum1 trees1 gates1
  · exact byrow rowDataR2P0 cap2 lst2 capok2 tailok2 order2 sum2 trees2 gates2
  · exact byrow rowDataR3P0 cap3 lst3 capok3 tailok3 order3 sum3 trees3 gates3
  · exact byrow rowDataR4P0 cap4 lst4 capok4 tailok4 order4 sum4 trees4 gates4
  · exact byrow rowDataR5P0 cap5 lst5 capok5 tailok5 order5 sum5 trees5 gates5
  · exact byrow rowDataR6P0 cap6 lst6 capok6 tailok6 order6 sum6 trees6 gates6
  · exact byrow rowDataR7P0 cap7 lst7 capok7 tailok7 order7 sum7 trees7 gates7
  · exact byrow rowDataR8P0 cap8 lst8 capok8 tailok8 order8 sum8 trees8 gates8
  · exact byrow rowDataR9P0 cap9 lst9 capok9 tailok9 order9 sum9 trees9 gates9
  · exact byrow rowDataR10P0 cap10 lst10 capok10 tailok10 order10 sum10 trees10 gates10
  · exact byrow rowDataR11P0 cap11 lst11 capok11 tailok11 order11 sum11 trees11 gates11
  · exact byrow rowDataR12P0 cap12 lst12 capok12 tailok12 order12 sum12 trees12 gates12
  · exact byrow rowDataR13P0 cap13 lst13 capok13 tailok13 order13 sum13 trees13 gates13
  · exact byrow rowDataR14P0 cap14 lst14 capok14 tailok14 order14 sum14 trees14 gates14
  · exact byrow rowDataR15P0 cap15 lst15 capok15 tailok15 order15 sum15 trees15 gates15
  · exact byrow rowDataR16P0 cap16 lst16 capok16 tailok16 order16 sum16 trees16 gates16
  · exact byrow rowDataR17P0 cap17 lst17 capok17 tailok17 order17 sum17 trees17 gates17
  · exact byrow rowDataR18P0 cap18 lst18 capok18 tailok18 order18 sum18 trees18 gates18
end LowData

theorem Conjectures.Tfc.RadiusTraceCertificateLow : (by
  classical
  exact
    let V := ℚ × ℚ × ℚ
    let M := V × V
    let Row := (ℚ × ℚ) × (ℚ × ℚ) × ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
    let cells : List Row := [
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

    let p₁ : ℕ → ℝ := fun j => ([347758,-234360,-24444,113256,-72930] : List ℝ)[j]?.getD 0
    let p₂ : ℕ → ℝ := fun j => ([-931747,4047380,-5278266,3083652,-790075] : List ℝ)[j]?.getD 0
    let qVal := fun (p : ℕ → ℝ) (t : ℝ) => (∑ i ∈ Finset.range 5, p i*t^(2*i))/128000
    let a := fun (x y : ℝ) => 1/(x^2+x*y+y^2)
    let B := fun (x y : ℝ) => (x^4+x^3*y+x^2*y^2+x*y^3+y^4)*a x y
    let m := fun (x y : ℝ) => (x+y)*(1-1/(x*y)^2)*a x y
    let Δ := fun (z : M) (γ₁ γ₂ : ℝ) =>
      2*(z.1.1 : ℝ)-γ₁*(z.1.2.1 : ℝ)^2-γ₂*(z.1.2.2 : ℝ)^2
    let trace := fun (z : M) (R β c γ₁ γ₂ t x y κ : ℝ) =>
      let h := a x y
      let j := B x y - β*h
      let g₀ := (z.1.1 : ℝ)*h+(z.2.1 : ℝ)*j-κ
      let g₁ := qVal p₁ t+(z.1.2.1 : ℝ)*h+(z.2.2.1 : ℝ)*j
      let g₂ := qVal p₂ t+(z.1.2.2 : ℝ)*h+(z.2.2.2 : ℝ)*j
      (γ₁*g₁^2+γ₂*g₂^2+
        (g₀-γ₁*(z.1.2.1 : ℝ)*g₁-γ₂*(z.1.2.2 : ℝ)*g₂)^2/Δ z γ₁ γ₂)/(m x y/R-c)

    let G := fun (t b : ℝ) => Real.log ((b+t)/(b-t))/(2*Real.pi*t*b)
    let l : ℝ := (5 : ℝ)^(1/4 : ℝ)
    let eligible := fun (R β μ : ℝ) =>
      0 < μ ∧ μ^4 ≤ 35 ∧ 4*Real.pi*R^3*μ ≤ 3*(132/25) ∧ 5 ≤ β ∧ β ≤ μ^4
    let physical := fun (R β μ b : ℝ) (x y κ : ℝ → ℝ) =>
      1 ≤ b ∧ b*R ≤ 917/1000 ∧ b^3 ≤ 1+(μ-β^(1/4 : ℝ))/l ∧
      Measurable x ∧ Measurable y ∧ Measurable κ ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        l ≤ x t ∧ β^(1/4 : ℝ) ≤ y t ∧ x t ≤ (391/200 : ℝ)^2 ∧ y t ≤ (391/200 : ℝ)^2 ∧
        t^3*(x t)^5+(1-t^3)*l^5 ≤ 35*μ ∧
        t^3*(y t)^5+(1-t^3)*(β^(1/4 : ℝ))^5 ≤ 35*μ ∧
        (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ t ∧
        κ t ≤ Real.sqrt β*G t 1
    let inside := fun (row : Row) (R β : ℝ) =>
      R ∈ Set.Ioc (row.1.1 : ℝ) (row.1.2 : ℝ) ∧
      β ∈ Set.Icc (row.2.1.1 : ℝ) (row.2.1.2 : ℝ)
    let coeff := fun (v : ℤ × ℤ × ℤ) =>
      ((v.1 : ℚ) / 10000000, (v.2.1 : ℚ) / 10000000, (v.2.2 : ℚ) / 10000000)
    (∀ R ∈ Set.Ioc (0 : ℝ) (43/50), ∀ β μ, eligible R β μ →
      ∃ row ∈ cells, inside row R β) ∧
    ∀ (row : Row), row ∈ cells → ∀ (R β μ b : ℝ) (x y κ : ℝ → ℝ),
      eligible R β μ → inside row R β → physical R β μ b x y κ →
      let z : M := (coeff row.2.2.1, coeff row.2.2.2)
      let f := fun t : ℝ => t^2*trace z R β (197/1000) (303/1000) 0 t (x t) (y t) (κ t)
      1/100 ≤ Δ z (303/1000) 0 ∧
      MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤ (887299559/1000000000)) := by
  exact ⟨LowDomain.coverage,LowData.allRows⟩
