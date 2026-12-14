import Conjectures.Goldbach.Anon16Fermat5p7.Part021
import Conjectures.Goldbach.Anon16Fermat5p7.Part024

namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField
local instance dprimeU : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

noncomputable section

theorem norm_one_isUnit {x : 𝓞 D7Field} (h : Algebra.norm ℤ x = 1) : IsUnit x := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff, Ideal.absNorm_span_singleton, h]
  rfl

def V₁ : Vec := ⟨11,8,4,-1,-5,-4,-1⟩

theorem normV₁ : Algebra.norm ℤ V₁.int = 1 :=
  Vec.norm V₁ ⟨-1, 147, -4431, 40425, 175, 3871, -77⟩ (by decide +kernel) (by decide +kernel)

def eps₁ : U := (norm_one_isUnit normV₁).unit
theorem eps₁_val : (eps₁:𝓞 D7Field) = V₁.int := rfl

def V₂ : Vec := ⟨1,1,3,5,5,3,1⟩

theorem normV₂ : Algebra.norm ℤ V₂.int = 1 :=
  Vec.norm V₂ ⟨-1, 357, -229341, 163205, -38255, -2429, -7⟩ (by decide +kernel) (by decide +kernel)

def eps₂ : U := (norm_one_isUnit normV₂).unit
theorem eps₂_val : (eps₂:𝓞 D7Field) = V₂.int := rfl

def V₃ : Vec := ⟨932366281,408991919,358797109,314792700,276152849,242283874,212549480⟩

theorem normV₃ : Algebra.norm ℤ V₃.int = 1 :=
  Vec.norm V₃ ⟨-1, 78689039247, -1548949906650513933601, 575243782195103041895, -68398081994647926815, -42673529037839, -6526563967⟩ (by decide +kernel) (by decide +kernel)

def eps₃ : U := (norm_one_isUnit normV₃).unit
theorem eps₃_val : (eps₃:𝓞 D7Field) = V₃.int := rfl

abbrev Bits := Bool × Bool × Bool

def rep (s : Bits) : U :=
  (if s.1 then eps₁ else 1)*((if s.2.1 then eps₂ else 1)*(if s.2.2 then eps₃ else 1))

theorem rep_norm (s : Bits) : Algebra.norm ℤ (rep s:𝓞 D7Field) = 1 := by
  unfold rep
  split_ifs <;> simp only [Units.val_mul, Units.val_one, map_mul, map_one, eps₁_val,
    eps₂_val, eps₃_val, normV₁, normV₂, normV₃, one_mul]

private theorem place (p : ℕ) (hp : p.Prime) (v w : Vec) (h1 : v.weight ≠ 0)
    (h2 : v.horner w = Vec.z) (h3 : w.v0.natAbs = p) :
    Nonempty (𝓞 D7Field →+* ZMod p) := by
  let I : Ideal (𝓞 D7Field) := Ideal.span {v.int}
  have hcard : Nat.card ((𝓞 D7Field) ⧸ I) = p := by
    rw [← Ideal.absNorm_eq_natCard]
    change Ideal.absNorm (Ideal.span {v.int}) = p
    rw [Ideal.absNorm_span_singleton,Vec.norm v w h1 h2,Int.natAbs_neg,h3]
  let hi : Finite ((𝓞 D7Field) ⧸ I) := (Nat.card_pos_iff.mp (hcard.symm ▸ hp.pos)).2
  let hf := Fintype.ofFinite ((𝓞 D7Field) ⧸ I)
  rw [Nat.card_eq_fintype_card] at hcard
  exact ⟨(ZMod.ringEquivOfPrime _ hp hcard).symm.toRingHom.comp (Ideal.Quotient.mk I)⟩

theorem place3 : Nonempty (𝓞 D7Field →+* ZMod 3) :=
  place 3 (by decide) ⟨-7,-1,3,0,-2,1,1⟩
    ⟨3,1883,2597,6125,3535,889,49⟩ (by decide +kernel) (by decide +kernel) (by decide)

theorem place11 : Nonempty (𝓞 D7Field →+* ZMod 11) :=
  place 11 (by decide) ⟨-7841,-3437,-3013,-2643,-2320,-2037,-1788⟩
    ⟨11,-20643,15344581,-47227145,35053305,2085111,54887⟩ (by decide +kernel) (by decide +kernel) (by decide)

theorem place23 : Nonempty (𝓞 D7Field →+* ZMod 23) :=
  place 23 (by decide) ⟨107,47,42,37,32,28,24⟩
    ⟨-23,3423,-202447,77315,2835,-3731,-749⟩ (by decide +kernel) (by decide +kernel) (by decide)

end
end Fermat57.DSeptic
