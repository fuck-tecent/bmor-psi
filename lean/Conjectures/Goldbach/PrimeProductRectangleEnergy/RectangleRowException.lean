import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowRectangle

namespace RectangleRowException
open Finset RectangleEnergyUnion

theorem zero_count (X : Finset ℤ) : count X X 0 = X.card := by
  unfold count pairDiff
  apply Finset.card_bij (fun z _ => z.1)
  · intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  · intro z hz w hw he
    have hz' : z.1-z.2=0 := (Finset.mem_filter.mp hz).2
    have hw' : w.1-w.2=0 := (Finset.mem_filter.mp hw).2
    exact Prod.ext he (by omega)
  · intro x hx
    exact ⟨(x,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hx⟩,sub_self x⟩,rfl⟩

theorem count_le (X V : Finset ℤ) (h : ℤ) : count X V h ≤ X.card := by
  unfold count pairDiff
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  · intro z hz w hw he
    have hz' : z.1-z.2=h := (Finset.mem_filter.mp hz).2
    have hw' : w.1-w.2=h := (Finset.mem_filter.mp hw).2
    change z.1=w.1 at he
    exact Prod.ext he (by omega)

theorem zero_budget {M : ℕ} (X V : Finset ℤ) (P : Finset ℕ)
    (hX : X.card ≤ M) (hV : V.card ≤ M^2) (hP : P.card ≤ M) :
    (∑ p∈P, count X X 0*count V V ((p:ℤ)*0)) ≤ M^4 := by
  simp only [mul_zero,zero_count,Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ M*(M*M^2) := Nat.mul_le_mul hP (Nat.mul_le_mul hX hV)
    _ = _ := by ring

end RectangleRowException
