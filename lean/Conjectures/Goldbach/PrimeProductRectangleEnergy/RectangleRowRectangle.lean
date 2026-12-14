import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleFrozenAssembly
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowColor

namespace RectangleRowRectangle
open Finset

theorem mem_prod {A B : Finset ℕ} {u : ℤ} :
    u∈RectangleFrozenTransport.intProd A B ↔
      ∃ a∈A,∃ b∈B,(a:ℤ)*(b:ℤ)=u := by
  unfold RectangleFrozenTransport.intProd RectangleProjectiveSplit.products
  constructor
  · intro hz
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hz
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    exact ⟨z.1,ha,z.2,hb,by simpa [RectangleProjectiveSplit.val] using ev⟩
  · rintro ⟨a,ha,b,hb,he⟩
    have hh : a*b∈(A×ˢB).image RectangleProjectiveSplit.val :=
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨a*b,hh,by simpa using he⟩

theorem intProd_comm (A B : Finset ℕ) :
    RectangleFrozenTransport.intProd A B = RectangleFrozenTransport.intProd B A := by
  ext u
  simp only [mem_prod]
  exact ⟨fun ⟨a,ha,b,hb,he⟩ => ⟨b,hb,a,ha,(mul_comm _ _).trans he⟩,
    fun ⟨b,hb,a,ha,he⟩ => ⟨a,ha,b,hb,(mul_comm _ _).trans he⟩⟩

theorem card_intProd_le (A B : Finset ℕ) :
    (RectangleFrozenTransport.intProd A B).card ≤ A.card*B.card := by
  unfold RectangleFrozenTransport.intProd RectangleProjectiveSplit.products
  rw [← Finset.card_product]
  exact Finset.card_image_le.trans Finset.card_image_le

theorem cover_by_pins (A B : Finset ℕ) :
    ∀ u∈RectangleFrozenTransport.intProd A B,
      ∃ p∈B,u∈RectangleRowColor.dilated (RectangleFrozenAssembly.ints A) (p:ℤ) := by
  intro u hu
  obtain ⟨a,ha,b,hb,he⟩ := mem_prod.mp hu
  exact ⟨b,hb,Finset.mem_image.mpr ⟨(a:ℤ),Finset.mem_image_of_mem _ ha,
    (mul_comm _ _).trans he⟩⟩

theorem energy_by_pins (A B : Finset ℕ) (hB : ∀ p∈B, p≠0) :
    let X := RectangleFrozenAssembly.ints A
    let V := RectangleFrozenTransport.intProd A B
    RectangleEnergyUnion.energy V ≤ B.card*∑ p∈B,∑ h∈RectangleEnergyUnion.diffs X X,
      RectangleEnergyUnion.count X X h*RectangleEnergyUnion.count V V ((p:ℤ)*h) :=
  RectangleRowColor.colored_dilation _ _ B hB (cover_by_pins A B)

end RectangleRowRectangle
