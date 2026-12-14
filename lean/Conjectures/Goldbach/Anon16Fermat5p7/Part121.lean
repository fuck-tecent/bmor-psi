import Conjectures.Goldbach.Anon16Fermat5p7.Part111
import Conjectures.Goldbach.Anon16Fermat5p7.Part118
import Conjectures.Goldbach.Anon16Fermat5p7.Part120

section
noncomputable section
namespace F57Half.CPole
open LocalTwo (B up)

theorem integral {x z : ℚ} (he : z^2+125*z=x^7+5^6) :
    ∃ a b : B, up a=x ∧ up b=z ∧ b^2+125*b=a^7+5^6 := by
  exact integral_of_near (F:=F57Profile.seedF) COverlap.Fast.seedApprox
    (fun {_} => COverlap.no_infinite_near) he

end F57Half.CPole
end
end

section
namespace F57Half.CPole
open LocalTwo (B up down)

theorem affine_of_finite
    (hf : ∀ x z : B, z^2+125*z=x^7+5^6 → down z=0 → x=5) :
    ∀ u v : ℚ, v^2=20*u^7+5 → u=1 := by
  intro u v he
  have h : (125*(v-1)/2)^2 + 125*(125*(v-1)/2) = (5*u)^7 + 5^6 := by
    linear_combination (15625/4)*he
  obtain ⟨x,z,hx,_,hz⟩ := integral h
  have h5 : x=5 := by
    by_cases hd : down z=0
    · exact hf x z hz hd
    · apply hf x (-125-z)
      · linear_combination hz
      · rw [map_sub,map_neg,map_ofNat]
        exact (by decide : ∀ t : ZMod 2, t ≠ 0 → -125-t=0) _ hd
  rw [h5,map_ofNat] at hx
  linear_combination -hx/5

end F57Half.CPole
end
