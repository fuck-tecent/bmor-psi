import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleGapGraph

open Finset
namespace RectangleTripleWedge

abbrev PairBlock := (ℤ × ℤ) × (ℤ × ℤ)
abbrev TripleBlock := PairBlock × (ℤ × ℤ)


def base (V : Finset ℤ) (a : ℤ) : Finset PairBlock :=
  ((V ×ˢ V) ×ˢ (V ×ˢ V)).filter (fun z =>
    z.1.1-z.1.2=z.2.1-z.2.2 ∧ z.1.1≠z.1.2 ∧ a ∣ z.1.1-z.1.2)

def residue (V : Finset ℤ) (a r : ℤ) :=
  V.filter (fun y => a ∣ y-r)

def extended (V : Finset ℤ) (a : ℤ) : Finset TripleBlock :=
  ((base V a) ×ˢ (V ×ˢ V)).filter (fun z =>
    z.2.1-z.2.2=z.1.1.1-z.1.2.1 ∧ a ∣ z.2.1-z.1.1.1 ∧
    z.2.1≠z.1.1.1 ∧ z.2.1≠z.1.1.2)


theorem third_from_residue (V : Finset ℤ) (a : ℤ) (M : ℕ)
    (hr : ∀ y ∈ V,(residue V a y).card ≤ M) :
    (extended V a).card ≤ (base V a).card*M := by
  let P := (base V a).biUnion (fun z =>
    (residue V a z.1.1).image (fun y : ℤ => (z,y)))
  let f (z : TripleBlock) := (z.1,z.2.1)
  have hmap : ∀ z∈extended V a, f z ∈ P := by
    intro z hz
    obtain ⟨h₀,_,hD,_,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨hb,hv⟩ := Finset.mem_product.mp h₀
    exact Finset.mem_biUnion.mpr ⟨z.1,hb,Finset.mem_image.mpr ⟨z.2.1,
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hv).1,hD⟩,rfl⟩⟩
  have hinj : Set.InjOn f (↑(extended V a) : Set TripleBlock) := by
    intro z hz w hw e
    have e₁ : z.1=w.1 := congrArg (fun u : PairBlock × ℤ => u.1) e
    have e₂ : z.2.1=w.2.1 := congrArg (fun u : PairBlock × ℤ => u.2) e
    have hez := (Finset.mem_filter.mp hz).2.1
    have hew := (Finset.mem_filter.mp hw).2.1
    change z.2.1-z.2.2=z.1.1.1-z.1.2.1 at hez
    change w.2.1-w.2.2=w.1.1.1-w.1.2.1 at hew
    rw [e₁,e₂] at hez
    exact Prod.ext e₁ (Prod.ext e₂ (by omega))
  calc
    _ ≤ P.card := Finset.card_le_card_of_injOn f hmap hinj
    _ ≤ ∑ z∈base V a, ((residue V a z.1.1).image (fun y : ℤ => (z,y))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _z∈base V a, M := by
      apply Finset.sum_le_sum
      intro z hz
      have hx := (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1).1
      exact Finset.card_image_le.trans (hr _ hx)
    _ = _ := by simp

theorem pairs_from_diffs (V E : Finset ℤ) (a : ℤ)
    (hE : ∀ z∈base V a, ∃ e∈E,z.1.1-z.1.2=a*e) :
    (base V a).card ≤ ∑ e∈E,(RectangleGapGraph.df V (a*e)).card^2 := by
  let R (e : ℤ) := (RectangleGapGraph.df V (a*e)) ×ˢ (RectangleGapGraph.df V (a*e))
  have hs : base V a ⊆ E.biUnion R := by
    intro z hz
    obtain ⟨e,he,hm⟩ := hE z hz
    obtain ⟨ht,hD,_,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ht
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨h₁,hm⟩,Finset.mem_filter.mpr ⟨h₂,hD.symm.trans hm⟩⟩⟩
  exact ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans_eq
    (Finset.sum_congr rfl (fun _ _ => by simp only [R,Finset.card_product,pow_two]))


theorem reverse_exponents {e u w t n a b q : ℝ}
    (hQ : q≤n+a+b)
    (hW : n+3*a≤1+w)
    (hC : n+b≤3+t)
    (h3 : 2*n+6*b≤6+u+e) :
    3*q≤7+w+3*t/2+(u+e)/4 := by linarith


theorem combined_star_exponents {n a b t u w e y : ℝ}
    (hL : 3*n+6*b≤10+w+3*t/2+(u+e)/4)
    (hH : 6*n+6*b+3*a+2*t≤10+3*y) :
    30*n+9*a+42*b≤70+4*w+u+e+9*y := by linarith

theorem orient_star_exponents {x y e g u w n a b : ℝ}
    (hX : x≤1+n+a+b) (hA : n+3*a≤1+u)
    (hC : n+b≤(11-g)/2)
    (hN : 30*n+9*a+42*b≤70+4*w+u+e+9*y) :
    45*x-e-9*y≤(287:ℝ)/2+4*w+13*u-3*g/2 := by linarith

theorem join_star_orientations {x y e g u w : ℝ}
    (hG : u+w=2*g) (hxE : e≤x) (hyE : e≤y)
    (hx : 45*x-e-9*y≤(287:ℝ)/2+4*w+13*u-3*g/2)
    (hy : 45*y-e-9*x≤(287:ℝ)/2+4*u+13*w-3*g/2) :
    70*e≤287+31*g := by linarith

theorem balance1287 {e g : ℝ}
    (hProj : e≤23/3-(2/3)*g)
    (hStar : 70*e≤287+31*g) : e≤1287/233 := by linarith

theorem gap_epsilon :
    (1287:ℚ)/233-11/2=11/466 ∧
      (2*((1287:ℚ)/233-11/2))*(3/25)=33/5825 := by norm_num

end RectangleTripleWedge
