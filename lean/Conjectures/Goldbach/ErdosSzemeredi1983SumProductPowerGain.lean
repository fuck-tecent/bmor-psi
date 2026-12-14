import Mathlib
import Conjectures.Goldbach.Elekes1997SumProductFiveFourths

namespace ErdosSzemeredi1983

private theorem cast_inj : Function.Injective (fun n : ℤ => (n : ℝ)) :=
  fun _ _ e => Int.cast_injective e

private theorem operation_card (A : Finset ℤ) (f : ℤ → ℤ → ℤ) (g : ℝ → ℝ → ℝ)
    (h : ∀ x y : ℤ, g (x : ℝ) (y : ℝ) = (f x y : ℤ)) :
    let B := A.image (fun x : ℤ => (x : ℝ))
    ((B ×ˢ B).image (fun p : ℝ × ℝ => g p.1 p.2)).card =
      ((A ×ˢ A).image (fun p : ℤ × ℤ => f p.1 p.2)).card := by
  classical
  let e := fun x : ℤ => (x : ℝ)
  let B := A.image e
  have eq : (B ×ˢ B).image (fun p : ℝ × ℝ => g p.1 p.2) =
      ((A ×ˢ A).image (fun p : ℤ × ℤ => f p.1 p.2)).image e := by
    ext v
    constructor
    · rintro hv
      obtain ⟨⟨u,w⟩,hs,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hu,hw⟩ := Finset.mem_product.mp hs
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨f a b,Finset.mem_image.mpr
        ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,(h a b).symm⟩
    · intro hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_image.mpr ⟨(e a,e b),Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem e ha,Finset.mem_image_of_mem e hb⟩,h a b⟩
  change ((B ×ˢ B).image _).card = _
  rw [eq, Finset.card_image_of_injective _ cast_inj]

end ErdosSzemeredi1983

theorem Conjectures.Goldbach.ErdosSzemeredi1983SumProductPowerGain : (letI := Classical.propDecidable;
∃ c ε : ℝ, c > 0 ∧ ε > 0 ∧ ∀ A : Finset ℤ, A.card ≥ 2 →
  max (((Finset.image (fun p : ℤ × ℤ => p.1 + p.2) (A ×ˢ A)).card : ℝ))
      (((Finset.image (fun p : ℤ × ℤ => p.1 * p.2) (A ×ˢ A)).card : ℝ))
    ≥ c * (A.card : ℝ) ^ (1 + ε)) := by
  classical
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.Elekes1997SumProductFiveFourths
  refine ⟨c,1/4,hc,by norm_num,?_⟩
  intro A hA
  let B := A.image (fun z : ℤ => (z : ℝ))
  have card : B.card = A.card := Finset.card_image_of_injective _ ErdosSzemeredi1983.cast_inj
  have sadd := ErdosSzemeredi1983.operation_card A (· + ·) (· + ·) (fun a b => by push_cast; rfl)
  have smul := ErdosSzemeredi1983.operation_card A (· * ·) (· * ·) (fun a b => by push_cast; rfl)
  change ((B.product B).image (fun p : ℝ × ℝ => p.1 + p.2)).card = _ at sadd
  change ((B.product B).image (fun p : ℝ × ℝ => p.1 * p.2)).card = _ at smul
  have main := h B (by omega)
  rw [card,sadd,smul] at main
  rw [show (1+1/4:ℝ) = 5/4 by norm_num]
  have card_congr (d d' : DecidableEq ℤ) (f : ℤ × ℤ → ℤ) :
      (@Finset.image _ _ d f (A.product A)).card = (@Finset.image _ _ d' f (A.product A)).card := by
    rw [Subsingleton.elim d d']
  exact main.trans (max_le_max
    (Nat.cast_le.mpr (card_congr _ _ (fun p => p.1 + p.2)).le)
    (Nat.cast_le.mpr (card_congr _ _ (fun p => p.1 * p.2)).le))
