import Mathlib

open Finset
namespace RectangleControlLift

variable (p : ℕ) [Fact p.Prime]

abbrev Mark (p : ℕ) := (ℤ × ℤ) × ZMod p
abbrev Inc (p : ℕ) := (ZMod p × ZMod p) × (ZMod p × ZMod p)

def marked (A B₀ S : Finset ℤ) (B C : Finset (ZMod p)) : Finset (Mark p) :=
  ((A ×ˢ B₀) ×ˢ B).filter (fun v => v.1.1 + v.1.2 ∈ S ∧ (v.1.1 : ZMod p) * v.2 ∈ C)

def target (B₀ S : Finset ℤ) (B C : Finset (ZMod p)) : Finset (Inc p) :=
  (((S.image (fun z : ℤ => (z : ZMod p))) ×ˢ C) ×ˢ
    ((B ×ˢ (B₀.image (fun z : ℤ => (z : ZMod p)))).image
      (fun l => (l.1, -(l.1 * l.2))))).filter
    (fun v => v.1.2 = v.2.1 * v.1.1 + v.2.2)

def embed (v : Mark p) : Inc p :=
  ((((v.1.1 + v.1.2 : ℤ) : ZMod p), (v.1.1 : ZMod p) * v.2),
    (v.2, -(v.2 * (v.1.2 : ZMod p))))


theorem integer_marks_to_modular_incidence (A B₀ S : Finset ℤ) (B C : Finset (ZMod p))
    (hA : Set.InjOn (fun z : ℤ => (z : ZMod p)) (↑A : Set ℤ))
    (hB : Set.InjOn (fun z : ℤ => (z : ZMod p)) (↑B₀ : Set ℤ))
    (hnz : ∀ b ∈ B, b ≠ 0) :
    (marked p A B₀ S B C).card ≤ (target p B₀ S B C).card := by
  apply Finset.card_le_card_of_injOn (embed p)
  · intro v hv
    obtain ⟨hv,hs,hc⟩ := Finset.mem_filter.mp hv
    obtain ⟨hab,hb⟩ := Finset.mem_product.mp hv
    obtain ⟨_,hb₀⟩ := Finset.mem_product.mp hab
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,hs,rfl⟩, hc⟩
    · exact Finset.mem_image.mpr ⟨(v.2,(v.1.2 : ZMod p)),Finset.mem_product.mpr
        ⟨hb,Finset.mem_image.mpr ⟨_,hb₀,rfl⟩⟩, rfl⟩
    · simp only [embed,Int.cast_add]
      ring
  · intro v hv w hw he
    obtain ⟨hab,hvb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
    obtain ⟨hcd,_⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
    obtain ⟨hva,hvb₀⟩ := Finset.mem_product.mp hab
    obtain ⟨hwa,hwb₀⟩ := Finset.mem_product.mp hcd
    have eb : v.2 = w.2 := congrArg (fun z => z.2.1) he
    have ex : (v.1.1 : ZMod p) * v.2 = (w.1.1 : ZMod p) * w.2 :=
      congrArg (fun z => z.1.2) he
    have ey : -(v.2 * (v.1.2 : ZMod p)) = -(w.2 * (w.1.2 : ZMod p)) :=
      congrArg (fun z => z.2.2) he
    rw [←eb] at ex ey
    have hne := hnz _ hvb
    exact Prod.ext
      (Prod.ext (hA hva hwa (mul_right_cancel₀ hne ex))
        (hB hvb₀ hwb₀ (mul_left_cancel₀ hne (neg_injective ey)))) eb

theorem orientation {θ x y g e u w n a b : ℝ}
    (hE : x ≤ 1+n+a+b) (h3 : n+3*a ≤ 1+u)
    (h2 : n+2*a ≤ 4-θ*(4-u))
    (hL : 238*n+69*a+338*b ≤ (1718:ℝ)/3+32*w+9*u+9*e-(8:ℝ)*g/3+69*y) :
    338*x-69*y-9*e ≤ (3311:ℝ)/3-124*θ+(78+31*θ)*u+32*w-(8:ℝ)*g/3 := by
  nlinarith only [hE,h3,h2,hL]

theorem join {θ x y g e u w : ℝ}
    (hG : u+w=2*g) (hxe : e≤x) (hye : e≤y)
    (hx : 338*x-69*y-9*e ≤ (3311:ℝ)/3-124*θ+(78+31*θ)*u+32*w-(8:ℝ)*g/3)
    (hy : 338*y-69*x-9*e ≤ (3311:ℝ)/3-124*θ+(78+31*θ)*w+32*u-(8:ℝ)*g/3) :
    260*e ≤ (3311:ℝ)/3-124*θ+((322:ℝ)/3+31*θ)*g := by
  have h := congrArg (fun z : ℝ => θ*z) hG
  change θ*(u+w) = θ*(2*g) at h
  nlinarith only [hx,hy,hxe,hye,hG,h]

theorem balance {e g δ : ℝ} (hg : 0≤g) (hδ : 0≤δ)
    (hP : e≤23/3-(2/3)*g)
    (hQ : 260*e ≤ (3311:ℝ)/3-124*((27:ℝ)/50-δ)+
      ((322:ℝ)/3+31*((27:ℝ)/50-δ))*g) :
    e≤(246355:ℝ)/44611+δ := by
  have hm := mul_nonneg hδ hg
  nlinarith only [hP,hQ,hm,hδ]

theorem exponent_check :
    (246355:ℚ)/44611 < (10499:ℚ)/1901 ∧
      (246355:ℚ)/44611-11/2 = 1989/89222 ∧
      (2*((246355:ℚ)/44611-11/2))*(3/25)=5967/1115275 := by norm_num

end RectangleControlLift
