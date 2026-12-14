import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleActualResidues
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleRowDyadic

namespace RectangleActualSelection
open Finset
open RectangleActualRows (keys residue rowWeight weight S)
open RectangleExactResidue (mass tier)
open RectangleFrozenTransport (intProd)
open scoped Classical

def rwTier (A B : Finset ℕ) (T a : ℕ) (z : ℕ × ℤ) : ℕ :=
  if residue a z∈tier (intProd A B) (a:ℤ) T then rowWeight A B a z else 0

def wTier (A B : Finset ℕ) (T : ℕ) (z : ℕ × ℤ) : ℕ :=
  ∑ a∈A,rwTier A B T a z

def loss (M : ℕ) : ℕ := 4*(Nat.log 2 M+1)^2*(Nat.log 2 (M^2)+1)

structure Selected (A B : Finset ℕ) (M : ℕ) where
  T : ℕ
  hT : 1 ≤ T
  hTM : T ≤ M
  band : RectangleRowDyadic.Certificate (keys A B) (weight A) (wTier A B T) M (M^2)
  capture : S A B ≤ loss M*band.keys.card*band.k*band.m

theorem select {A B : Finset ℕ} {K M : ℕ} (hM : 1 ≤ M) (hA : A.card ≤ M) (hB : B.card ≤ M)
    (hPrA : ∀ a∈A,a.Prime ∧ K < a) (hPrB : ∀ b∈B,b.Prime) (hAB : Disjoint A B)
    (hwA : ∀ x∈RectangleFrozenAssembly.ints A,∀ y∈RectangleFrozenAssembly.ints A,y-x < (K:ℤ))
    (hwB : ∀ x∈RectangleFrozenAssembly.ints B,∀ y∈RectangleFrozenAssembly.ints B,y-x < (K:ℤ))
    (hS : 0 < S A B) : Nonempty (Selected A B M) := by
  let X := keys A B ×ˢ A
  let r (u : (ℕ×ℤ)×ℕ) := residue u.2 u.1
  let w (u : (ℕ×ℤ)×ℕ) := mass (intProd A B) (u.2:ℤ) (r u)
  let f (u : (ℕ×ℤ)×ℕ) := weight A u.1 * rowWeight A B u.2 u.1
  have hnr (u : (ℕ×ℤ)×ℕ) (hu : u∈X) : r u ≠ 0 := by
    obtain ⟨hz,ha⟩ := Finset.mem_product.mp hu
    exact RectangleActualResidues.residue_nonzero u.1 hz (hPrA _ ha).1 ha (hPrA _ ha).2 hPrB hAB hwA
  have hwX : ∀ u∈X,w u ≤ M := by
    intro u hu
    have ha := (Finset.mem_product.mp hu).2
    exact (RectangleActualResidues.mass_le A B (hPrA _ ha).1 (hPrA _ ha).2
      (fun a ha => (hPrA a ha).1) hwB (hnr u hu)).trans hA
  have hz (u : (ℕ×ℤ)×ℕ) (_hu : u∈X) (he : w u=0) : f u=0 := by
    dsimp [f]
    have hz' : rowWeight A B u.2 u.1=0 := by
      by_contra hh
      have hp := RectangleActualResidues.mass_pos_of_row (Nat.pos_of_ne_zero hh)
      exact hp.ne' he
    rw [hz',mul_zero]
  have heS : (∑ u∈X,f u)=S A B := by
    rw [Finset.sum_product (keys A B) A f]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Finset.mul_sum A (fun a => rowWeight A B a z) (weight A z)).symm
  obtain ⟨j,hj,_,hc⟩ := RectangleDyadic.capture X w f M hwX hz (by rwa [heS])
  rw [heS] at hc
  let T := (2:ℕ)^j
  have hT : 0 < T := by positivity
  have hTM : T ≤ M := (Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self 2 (by omega))
  let v (u : (ℕ×ℤ)×ℕ) := weight A u.1 * rwTier A B T u.2 u.1
  have hcap : (∑ u∈RectangleDyadic.layer X w j,f u) ≤ ∑ z∈keys A B,weight A z*wTier A B T z := by
    calc
      _ = ∑ u∈RectangleDyadic.layer X w j,v u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨huX,hl,hh⟩ := RectangleDyadic.layer_bounds hu
        have hpos : 0 < w u := hT.trans_le hl
        obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
        have hy' := Finset.mem_filter.mp hy
        have hrt : r u∈tier (intProd A B) (u.2:ℤ) T := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,hy'.1,hy'.2⟩,hnr u huX,hl,hh⟩
        change residue u.2 u.1∈tier (intProd A B) (u.2:ℤ) T at hrt
        simp only [f,v,rwTier,if_pos hrt]
      _ ≤ ∑ u∈X,v u :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := by
        rw [Finset.sum_product (keys A B) A v]
        refine Finset.sum_congr rfl fun z _ => ?_
        exact (Finset.mul_sum A (fun a => rwTier A B T a z) (weight A z)).symm
  have hm (z : ℕ×ℤ) : wTier A B T z ≤ M^2 := by
    unfold wTier
    calc
      _ ≤ ∑ _a∈A,M := by
        refine Finset.sum_le_sum fun a ha => ?_
        unfold rwTier
        split
        · exact RectangleActualRows.rowWeight_le hB a z
        · exact Nat.zero_le _
      _ = A.card*M := by simp
      _ ≤ M^2 := by simpa [pow_two] using Nat.mul_le_mul_right M hA
  have hc' := hc.trans (Nat.mul_le_mul_left _ hcap)
  have hpos : 0 < ∑ z∈keys A B,weight A z*wTier A B T z := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hc'
    omega
  obtain ⟨C⟩ := RectangleRowDyadic.two_weights (keys A B) (weight A) (wTier A B T) M (M^2)
    (fun z _ => RectangleActualRows.weight_le hA z) (fun z _ => hm z) hpos
  refine ⟨⟨T,hT,hTM,C,?_⟩⟩
  calc
    _ ≤ _ := hc'
    _ ≤ (Nat.log 2 M+1)*(4*(Nat.log 2 M+1)*(Nat.log 2 (M^2)+1)*C.keys.card*C.k*C.m) :=
      Nat.mul_le_mul_left _ C.capture
    _ = _ := by unfold loss; ring

end RectangleActualSelection
