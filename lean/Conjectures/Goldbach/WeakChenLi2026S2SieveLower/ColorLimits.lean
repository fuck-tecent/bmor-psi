import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FourColor
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Packet

/-!
From four colors to spectral constraints. The upper weight uses the
three-color theorem Profile.pack in RoughSemiprimeJointTenth/RosserAllocation.lean
(goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0)
with the wider range of short exponents and an empty fourth color.
-/

open Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_out term_fin mass mass_nil)
noncomputable section
namespace Wang2.Sort

theorem limits_of_color {α : Type*} {v : α → ℝ} {xs : List α} {Θ ν K : ℝ}
    (hΘ : Θ ≤ 582/1000) (hk : K ≤ 228/1000) (hK : K ≤ 249745/100000 - 4*Θ)
    (p : Color v xs (ν-3/100000) (Θ+2/100000-(ν-3/100000))
      (2*Θ-1+2/10000) K) :
    ∃ l a b c : List α, xs.Perm (l ++ a ++ b ++ c) ∧ Pack.Limits ν
      (1/100000 + mass v l) (mass v a) (mass v b) (mass v c) := by
  obtain ⟨l,a,b,c,he,h₁,h₂,h₃,h₄⟩ := p
  refine ⟨l,a,b,c,he,?_⟩
  constructor <;> norm_num [r6η] <;> linarith

private lemma upper_profile {r : ℕ} {v : Fin r → ℝ}
    (p : Profile v (5676/10000 + 2/100000) true) :
    JointTenth.Sort.Profile v (List.finRange r) (JointTenth.Sort.capacity true)
      (JointTenth.Sort.last true) := by
  have hpos (i : ℕ) : 0 ≤ term v (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact p.pos _
    rw [term_out (le_of_not_gt hi)]
  apply JointTenth.Sort.make_profile hpos
  · intro i
    by_cases hi : i < r
    · rw [term_fin hi]; exact p.cap _
    rw [term_out (le_of_not_gt hi)]; norm_num
  · intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj,term_fin (hij.trans_lt hj)]
      exact p.mono hij
    rw [term_out (le_of_not_gt hj)]
    exact hpos i
  intro i hi ho
  rw [term_fin hi]
  exact p.cube ⟨i,hi⟩ ho

theorem limits_of_upper {r : ℕ} {v : Fin r → ℝ} {ν : ℝ}
    (hl : 24/1000 ≤ ν) (hu : ν ≤ 4175/10000)
    (p : Profile v (5676/10000 + 2/100000) true) :
    ∃ l a b c : List (Fin r), (List.finRange r).Perm (l ++ a ++ b ++ c) ∧ Pack.Limits ν
      (1/100000 + mass v l) (mass v a) (mass v b) (mass v c) := by
  have hp := upper_profile p
  have hr := JointTenth.Sort.parameters true
  rw [← JointTenth.Sort.total true ν] at hp hr
  have hB : JointTenth.Sort.need true ≤ JointTenth.Sort.right true ν := by
    norm_num [JointTenth.Sort.need,JointTenth.Sort.right,JointTenth.Sort.top,JointTenth.Sort.level]
    linarith
  obtain ⟨l,a,b,he,h₁,h₂,h₃,h₄⟩ := hp.pack hr (by unfold JointTenth.Sort.left;linarith) hB
  refine ⟨l,a,b,[],by rw [List.append_nil];exact he,?_⟩
  norm_num [JointTenth.Sort.need,JointTenth.Sort.left,JointTenth.Sort.right,
    JointTenth.Sort.top,JointTenth.Sort.last,JointTenth.Sort.level] at h₁ h₂ h₃ h₄
  constructor <;> norm_num [r6η] <;> linarith

end Wang2.Sort
end
