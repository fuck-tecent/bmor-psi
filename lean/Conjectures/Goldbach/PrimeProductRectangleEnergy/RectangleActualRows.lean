import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowException
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowInputs
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowRectangle

namespace RectangleActualRows
open Finset
open RectangleEnergyUnion (count pairDiff energy)
open RectangleFrozenAssembly (ints)
open RectangleFrozenTransport (intProd)
open RectangleExactResidue (dilate mass tier)
open scoped Classical

def gaps (A : Finset ℕ) : Finset ℤ := (RectangleEnergyUnion.diffs (ints A) (ints A)).erase 0

def keys (A B : Finset ℕ) : Finset (ℕ × ℤ) := B ×ˢ (gaps A)

def weight (A : Finset ℕ) (z : ℕ × ℤ) : ℕ := count (ints A) (ints A) z.2

def residue (a : ℕ) (z : ℕ × ℤ) : ℤ := (-dilate z) % (a:ℤ)

def row (A B : Finset ℕ) (a : ℕ) (z : ℕ × ℤ) :=
  RectangleQuotientControl.row (ints B) (intProd A B) (a:ℤ) (dilate z)

def rowWeight (A B : Finset ℕ) (a : ℕ) (z : ℕ × ℤ) : ℕ := (row A B a z).card

theorem row_count_le (A B : Finset ℕ) (z : ℕ × ℤ) :
    count (intProd A B) (intProd A B) (dilate z) ≤ ∑ a∈A,rowWeight A B a z := by
  simp only [count, rowWeight, ← Finset.card_sigma]
  apply Finset.card_le_card_of_surjOn
    (fun w : Sigma (fun _ : ℕ => ℤ × ℤ) => ((w.1:ℤ)*w.2.1,w.2.2))
  intro w hw
  obtain ⟨hw, he⟩ := Finset.mem_filter.mp hw
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hw
  obtain ⟨a,ha,b,hb,hab⟩ := RectangleRowRectangle.mem_prod.mp hu
  refine ⟨⟨a,((b:ℤ),w.2)⟩,Finset.mem_sigma.mpr ⟨ha,?_⟩,Prod.ext hab rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb,hv⟩,?_⟩
  change (a:ℤ)*(b:ℤ)-w.2=dilate z
  rwa [hab]

theorem weight_le {A : Finset ℕ} {M : ℕ} (hA : A.card ≤ M) (z : ℕ × ℤ) :
    weight A z ≤ M :=
  (RectangleRowException.count_le _ _ _).trans ((RectangleFrozenAssembly.ints_card A).le.trans hA)

theorem rowWeight_le {A B : Finset ℕ} {M : ℕ} (hB : B.card ≤ M) (a : ℕ) (z : ℕ × ℤ) :
    rowWeight A B a z ≤ M :=
  (RectangleRowInputs.row_card_le _ _ _ _).trans ((RectangleFrozenAssembly.ints_card B).le.trans hB)

def S (A B : Finset ℕ) : ℕ :=
  ∑ z∈keys A B, weight A z * ∑ a∈A,rowWeight A B a z

theorem energy_split {A B : Finset ℕ} {M : ℕ}
    (hA : A.card ≤ M) (hB : B.card ≤ M) (hB0 : ∀ p∈B,p≠0) :
    energy (intProd A B) ≤ M^5+M*S A B := by
  let X := ints A
  let V := intProd A B
  let F (p : ℕ) (h : ℤ) := count X X h*count V V ((p:ℤ)*h)
  let H := RectangleEnergyUnion.diffs X X
  have hb (p : ℕ) : (∑ h∈H,F p h) ≤ F p 0+∑ h∈gaps A,F p h := by
    have hs : H ⊆ insert 0 (gaps A) := by
      intro h hh
      by_cases he : h=0
      · simp [he]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hh⟩)
    exact (Finset.sum_le_sum_of_subset (f:=F p) hs).trans (by
      rw [Finset.sum_insert (show (0:ℤ)∉gaps A from Finset.notMem_erase _ _)])
  have hc : V.card ≤ M^2 := (RectangleRowRectangle.card_intProd_le A B).trans
    (by simpa [pow_two] using Nat.mul_le_mul hA hB)
  have h0 : (∑ p∈B,F p 0) ≤ M^4 :=
    RectangleRowException.zero_budget X V B ((RectangleFrozenAssembly.ints_card A).le.trans hA) hc hB
  have hS : (∑ p∈B,∑ h∈gaps A,F p h) ≤ S A B := by
    unfold S keys
    rw [Finset.sum_product B (gaps A) (fun z => weight A z * ∑ a∈A,rowWeight A B a z)]
    exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun h hh =>
      Nat.mul_le_mul_left _ (row_count_le A B (p,h))
  have hcol := RectangleRowRectangle.energy_by_pins A B hB0
  calc
    _ ≤ _ := hcol
    _ ≤ B.card*(∑ p∈B, (F p 0+∑ h∈gaps A,F p h)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => hb p)
    _ ≤ M*(M^4+S A B) := by
      rw [Finset.sum_add_distrib]
      exact Nat.mul_le_mul hB (Nat.add_le_add h0 hS)
    _ = _ := by ring

theorem gap_small {A : Finset ℕ} {K : ℕ}
    (hw : ∀ x∈ints A,∀ y∈ints A,y-x < (K:ℤ)) (z : ℤ) (hz : z∈gaps A) :
    z≠0 ∧ z.natAbs < K := by
  obtain ⟨hn,hs⟩ := Finset.mem_erase.mp hz
  obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hw'
  exact ⟨hn,by
    have gg := hw _ h2 _ h1
    have hh := hw _ h1 _ h2
    change w.1-w.2 < (K:ℤ) at gg
    change w.2-w.1 < (K:ℤ) at hh
    omega⟩

end RectangleActualRows
