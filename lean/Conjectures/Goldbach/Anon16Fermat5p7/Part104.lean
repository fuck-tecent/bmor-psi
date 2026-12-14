import Conjectures.Goldbach.Anon16Fermat5p7.Part103
import Conjectures.Goldbach.Anon16Fermat5p7.Part085

noncomputable section
namespace Fermat57.C7Monic
open F57Half.Ideals Polynomial
local instance irrMonicClass : Fact (Irreducible f) := ⟨irreducible⟩

def P : Ideal (Curve f) := pointIdeal f 5 (625/2)
def Generated (I : Ideal (Curve f)) : Prop := HasHalf I ∨ HasHalf (I*P)

theorem reduced {u v : ℚ[X]} (hu : u.Monic) (lo : 1 ≤ u.natDegree)
    (hi : u.natDegree ≤ 3) (hp : u ∣ f-v^2) :
    Generated (pairIdeal f u v) := by
  rcases square_dichotomy hu hi hp with hs|hs
  · exact Or.inl (halve_four monic degree irreducible hu lo (by omega) hp hs)
  · right
    apply halve_twist monic degree irreducible point (by norm_num) hu hi hp
    rwa [map_ofNat (C : ℚ →+* ℚ[X])]

theorem generate_pair (u v : ℚ[X]) (hp : u ∣ f-v^2) :
    Generated (pairIdeal f u v) := by
  have hd := degree
  have hu : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare hd v) hp
  by_cases hz : u.natDegree=0
  · left
    rw [pairNormalize,eq_one_of_monic_natDegree_zero (monic_normalize hu)
      (by rw [natDegree_normalize,hz])]
    refine ⟨⊤,1,one_ne_zero,?_⟩
    unfold pairIdeal
    rw [map_one,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one,top_sup_eq,
      sq,Ideal.mul_top,Ideal.mul_top]
  obtain ⟨r,hr,hrd,he⟩ := mod_ordinate f u v hz hp
  rw [he]
  by_cases h3 : u.natDegree ≤ 3
  · rw [pairNormalize]
    have hd' : natDegree (normalize u) = u.natDegree := natDegree_normalize
    exact reduced (monic_normalize hu) (by omega) (by omega) (normalize_dvd_iff.mpr hrd)
  obtain ⟨g,hg⟩ := hrd
  have hg0 : g ≠ 0 := by intro h; exact notFSquare hd r (by rw [hg,h,mul_zero])
  have hgd : g.natDegree < u.natDegree := by
    have h := natDegree_sub_le f (r^2)
    rw [hg,natDegree_mul hu hg0,hd,natDegree_pow] at h
    omega
  have hgg : g ∣ f-r^2 := by rw [hg];exact dvd_mul_left _ _
  have hdrop := pairDrop (u:=u) (g:=g) (v:=r) irreducible.separable
    (by linear_combination hg)
  have hl : sectionY f r ≠ 0 := fun h => one_ne_zero
    (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im h)
  rcases generate_pair g r hgg with hh|hh
  · exact Or.inl (halve_reverse_plain hd hl hdrop hh)
  · exact Or.inr (halve_reverse hd hl hdrop hh)
termination_by u.natDegree

theorem generate_all (I : Ideal (Curve f)) (hi : I ≠ ⊥) : Generated I := by
  obtain ⟨b,u,v,hb,hp,hI⟩ := normalPair I hi
  have h0 : embed f b ≠ 0 := fun e => hb (congrArg QuadraticAlgebra.re e)
  rcases generate_pair u v hp with ⟨J,s,hs,he⟩|⟨J,s,hs,he⟩
  · left
    refine ⟨J,embed f b*s,curveMulNe degree h0 hs,?_⟩
    rw [hI,mul_assoc,he,Ideal.span_singleton_mul_span_singleton]
  · right
    refine ⟨J,embed f b*s,curveMulNe degree h0 hs,?_⟩
    rw [hI,mul_assoc _ _ P,mul_assoc,he,Ideal.span_singleton_mul_span_singleton]

end Fermat57.C7Monic
