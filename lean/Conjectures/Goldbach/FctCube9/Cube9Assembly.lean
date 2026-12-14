import Conjectures.Goldbach.FctCube9.ArithmeticBridge
import Conjectures.Goldbach.FctCube9.FrozenReduction
import Conjectures.Goldbach.FctCube9.CDLeaf
import Conjectures.Goldbach.FctCube9.QuadFinish
import Conjectures.Goldbach.FctCube9.RationalFiber
namespace FctCube9
def Shapes : Prop := ∀ x v z : ℤ,
    x ≠ 0 → v ≠ 0 → z ≠ 0 → IsCoprime x v →
    IsCoprime x z → IsCoprime v z → x^3+v^3=z^2 →
    (∃ s t h : ℤ, IsCoprime s t ∧ ¬(3:ℤ)∣s ∧ Quad.Scale s t h ∧
       (s^4+6*s^2*t^2-3*t^4=h^2*v ∨ -s^4+6*s^2*t^2+3*t^4=h^2*v)) ∨
    (∃ s t : ℤ, IsCoprime s t ∧ s % 2=1 ∧
       ((x=CD.C s t ∧ v=CD.D s t) ∨ (v=CD.C s t ∧ x=CD.D s t)))

theorem signed_of_shapes (sh : Shapes) (flt : CD.FLT3) (ap : CD.AP3) : SignedCore := by
  intro x y z hx hy hz hxy hxz hyz h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cube_as_mordell x y z hxy hxz hyz h
  have hxn : x ≠ 0 := by intro e; simp [e] at hx
  have hyn : y^3 ≠ 0 := pow_ne_zero _ (by intro e; simp [e] at hy)
  have hzn : z ≠ 0 := by intro e; simp [e] at hz
  rcases sh x (y^3) z hxn hyn hzn h₁ h₂ h₃ h₄ with hA|hD
  · obtain ⟨s,t,k,hst,hs,hk,hA|hB⟩ := hA
    · have e := Quad.A_unit Rational.proved_fiber hst hs hk hA
      simp [e] at hy
    · have e := Quad.B_unit Rational.proved_fiber hst hs hk hB
      simp [e] at hy
  · obtain ⟨s,t,hst,hs,⟨e,hD⟩|⟨hC,e⟩⟩ := hD
    · obtain ⟨et,ey⟩ := CD.D_class flt ap hst hs hy hD
      have ex : x = -7 := e.trans et
      have ez : z^2=169 := by norm_num [ex,ey] at h; omega
      have eza : z.natAbs^2=(13:ℕ)^2 := by
        have H := congrArg Int.natAbs ez
        simpa [Int.natAbs_pow] using H
      have ez' : z.natAbs=13 := by
        apply (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp eza
      exact ⟨by norm_num [ex],by norm_num [ey],ez'⟩
    · exact False.elim ((not_lt_of_ge (CD.C_small flt hst hs hC)) hy)

end FctCube9
