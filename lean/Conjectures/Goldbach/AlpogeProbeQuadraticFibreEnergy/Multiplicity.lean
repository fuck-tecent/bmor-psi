import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

open Finset

namespace ProbeSieve

def edgeSigns (N x y : ℕ) : Bool × Bool := (decide (y ≤ x), decide (x + y ≤ N))

theorem edges_inj {N x y x' y' : ℕ} (he : edges N x y = edges N x' y')
    (hs : edgeSigns N x y = edgeSigns N x' y') : x = x' ∧ y = y' := by
  simp only [edgeSigns, Prod.mk.injEq, decide_eq_decide] at hs
  simp only [edges, Prod.mk.injEq] at he
  omega

def frameSigns (N : ℕ) (t : Quad) : (Bool × Bool) × (Bool × Bool) :=
  (edgeSigns N t.1.1 t.2.1, edgeSigns N t.1.2 t.2.2)

theorem frame_inj {N : ℕ} {t t' : Quad} (he : frame N t = frame N t')
    (hs : frameSigns N t = frameSigns N t') : t = t' := by
  obtain ⟨h₁, h₃⟩ := edges_inj (Prod.mk.inj he).1 (Prod.mk.inj hs).1
  obtain ⟨h₂, h₄⟩ := edges_inj (Prod.mk.inj he).2 (Prod.mk.inj hs).2
  exact Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄)

theorem multiplicity (N : ℕ) :
    (off N).card ≤ 16 * ((off N).image (frame N)).card := by
  let S := (univ : Finset ((Bool × Bool) × (Bool × Bool)))
  have hs : S.card = 16 := by decide
  rw [← hs, ← card_product]
  apply card_le_card_of_injOn (fun t => (frameSigns N t, frame N t))
  · exact fun t ht => mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ ht⟩
  · exact fun _ _ _ _ he => frame_inj (Prod.mk.inj he).2 (Prod.mk.inj he).1

end ProbeSieve
