import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactResidue
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectiveBlock
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleEnergyUnion

namespace RectangleRowInputs
open Finset

theorem addRow_witnesses (A U : Finset ℤ) (d : ℤ) :
    (RectangleQuotientControl.addRow A U d).card =
      (RectangleControlCrop.witnesses A (U.image Neg.neg) d).card := by
  unfold RectangleQuotientControl.addRow RectangleControlCrop.witnesses
  apply Finset.card_bij (fun z _ => -z.2)
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hu⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Neg.neg hu,by
      have hz' : z.1-z.2=d := he
      rwa [show d - -z.2 = z.1 by omega]⟩
  · intro z hz w hw hh
    have ee : z.2=w.2 := by omega
    have hz' : z.1-z.2=d := (Finset.mem_filter.mp hz).2
    have hw' : w.1-w.2=d := (Finset.mem_filter.mp hw).2
    exact Prod.ext (by omega) ee
  · intro y hy
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
    refine ⟨(d-(-u),u),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,hu⟩,?_⟩,rfl⟩
    change (d - -u)-u=d
    ring

theorem additive_budget {K M j : ℕ} (X : Finset ℤ) (hK : 0 < K) (hX : X.card ≤ M)
    (hw : ∀ x∈X, ∀ y∈X, y-x < (K:ℤ))
    (hP : RectangleControlBlocks.Profile K M j X) (U S : Finset ℤ) :
    (∑ d∈S,((RectangleQuotientControl.addRow X U d).card)^3) ≤ 
      (8*max M ((2:ℕ)^j))*U.card^2 := by
  have h := (RectangleControlRatios.block_budgets hK X hX hw hP).1 (U.image Neg.neg) S
  have hcard : (U.image Neg.neg).card=U.card := Finset.card_image_of_injective _ neg_injective
  have he : (∑ d∈S,((RectangleQuotientControl.addRow X U d).card)^3) =
      RectangleControlCrop.moment X (U.image Neg.neg) S := by
    unfold RectangleControlCrop.moment
    exact Finset.sum_congr rfl fun d _ => congrArg (fun n : ℕ => n^3) (addRow_witnesses X U d)
  rw [he]
  rw [hcard] at h
  exact_mod_cast h

theorem row_card_le (B V : Finset ℤ) (a D : ℤ) :
    (RectangleQuotientControl.row B V a D).card ≤ B.card := by
  unfold RectangleQuotientControl.row
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  · intro z hz w hw hh
    change z.1=w.1 at hh
    have hz' : a*z.1-z.2=D := (Finset.mem_filter.mp hz).2
    have hw' : a*w.1-w.2=D := (Finset.mem_filter.mp hw).2
    rw [hh] at hz'
    exact Prod.ext hh (by omega)

theorem bounded_dilation {K p : ℕ} {h : ℤ} (hK : 32 ≤ K) (hp : 0 < p) (hpK : p ≤ 4*K)
    (hh : h≠0) (hhK : h.natAbs < K) :
    RectangleExactResidue.dilate (p,h) ≠ 0 ∧
      (RectangleExactResidue.dilate (p,h)).natAbs < K^3 := by
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨mul_ne_zero hn hh,?_⟩
  change ((p:ℤ)*h).natAbs < K^3
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  have hk0 : 0 < K := by omega
  calc
    _ ≤ (4*K)*K := Nat.mul_le_mul hpK hhK.le
    _ < _ := by
      have h := Nat.mul_le_mul_right (K^2) hK
      have h' : 0 < K^2 := pow_pos hk0 _
      nlinarith only [h,h']

end RectangleRowInputs
