import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.MultilinearFive

namespace RivatSargos2001

open Finset
open PSScratch.HeathBrown (shortMu)
open PSScratch.HeathBrownDyadic (multilinearConv vWeight)

noncomputable section

abbrev FactorTuple (r s : ℕ) := (Fin r → ℕ) × (Fin s → ℕ)

def rankTuples (r s X : ℕ) : Finset (FactorTuple r s) :=
  Fintype.piFinset (fun _ => Icc 1 X) ×ˢ Fintype.piFinset (fun _ => Icc 1 X)

def tupleValue {r s : ℕ} (p : FactorTuple r s) : ℕ := (∏ i, p.1 i)*(∏ j, p.2 j)

def tupleWeight {r s : ℕ} (z : ℕ) (p : FactorTuple r s) : ℝ :=
  (∏ i, shortMu z (p.1 i))*(∏ j, vWeight j (p.2 j))

def tupleBox {r s : ℕ} (p : FactorTuple r s) : FactorTuple r s :=
  (fun i => Nat.log 2 (p.1 i), fun j => Nat.log 2 (p.2 j))

def rankBoxes (r s X : ℕ) : Finset (FactorTuple r s) :=
  Fintype.piFinset (fun _ => range (Nat.log 2 X + 1)) ×ˢ
    Fintype.piFinset (fun _ => range (Nat.log 2 X + 1))

def rankBoxSum {r s : ℕ} (z X : ℕ) (K : Finset ℕ) (ef : FactorTuple r s) (f : ℕ → ℂ) : ℂ :=
  ∑ p ∈ (rankTuples r s X).filter (fun p => tupleValue p ∈ K ∧ tupleBox p = ef),
    (tupleWeight z p : ℂ)*f (tupleValue p)

private theorem tuple_fibre {r s k X : ℕ} (hk : 0 < k) (hkX : k ≤ X) :
    (rankTuples r s k).filter (fun p => tupleValue p = k) =
      (rankTuples r s X).filter (fun p => tupleValue p = k) := by
  ext p
  simp only [rankTuples,mem_filter,mem_product,Fintype.mem_piFinset,mem_Icc]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,he⟩
    exact ⟨⟨fun i => ⟨(h₁ i).1,(h₁ i).2.trans hkX⟩,
      fun j => ⟨(h₂ j).1,(h₂ j).2.trans hkX⟩⟩,he⟩
  · rintro ⟨⟨h₁,h₂⟩,he⟩
    have hd₁ (i : Fin r) : p.1 i ∣ k := he ▸ dvd_mul_of_dvd_left (dvd_prod_of_mem p.1 (mem_univ i)) _
    have hd₂ (j : Fin s) : p.2 j ∣ k := he ▸ dvd_mul_of_dvd_right (dvd_prod_of_mem p.2 (mem_univ j)) _
    exact ⟨⟨fun i => ⟨(h₁ i).1,Nat.le_of_dvd hk (hd₁ i)⟩,
      fun j => ⟨(h₂ j).1,Nat.le_of_dvd hk (hd₂ j)⟩⟩,he⟩

/-- Exact dyadic partition for an arbitrary phase and any rank. Each coordinate
    label is its integer base-two logarithm, so its original half-open bin is retained. -/
theorem multilinear_rank_boxes {r s X : ℕ} (z : ℕ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ k ≤ X) (f : ℕ → ℂ) :
    (∑ k ∈ K, (multilinearConv z r s k : ℂ)*f k) =
      ∑ ef ∈ rankBoxes r s X, rankBoxSum z X K ef f := by
  let w (p : FactorTuple r s) := (tupleWeight z p : ℂ)*f (tupleValue p)
  let S := (rankTuples r s X).filter (fun p => tupleValue p ∈ K)
  have hfib (k : ℕ) (hk : k ∈ K) :
      (multilinearConv z r s k : ℂ)*f k = ∑ p ∈ S.filter (fun p => tupleValue p = k), w p := by
    have hfilter : S.filter (fun p => tupleValue p = k) =
        (rankTuples r s k).filter (fun p => tupleValue p = k) := by
      rw [tuple_fibre (hK k hk).1 (hK k hk).2]
      ext p
      simp only [S,mem_filter]
      constructor
      · rintro ⟨⟨hp,_⟩,he⟩; exact ⟨hp,he⟩
      · rintro ⟨hp,he⟩; exact ⟨⟨hp,he ▸ hk⟩,he⟩
    rw [hfilter]
    have hconv : multilinearConv z r s k =
        ∑ p ∈ (rankTuples r s k).filter (fun p => tupleValue p=k), tupleWeight z p := by
      unfold multilinearConv
      rw [← sum_product']
      symm
      exact sum_filter ..
    rw [hconv,Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← (mem_filter.mp hp).2]
  have hmaps (p : FactorTuple r s) (hp : p ∈ S) : tupleBox p ∈ rankBoxes r s X := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
    apply mem_product.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).2))
    · apply Fintype.mem_piFinset.mpr
      intro j
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Icc.mp (Fintype.mem_piFinset.mp hb j)).2))
  calc
    _ = ∑ k ∈ K, ∑ p ∈ S.filter (fun p => tupleValue p=k), w p := sum_congr rfl hfib
    _ = ∑ p ∈ S, w p := sum_fiberwise_of_maps_to (fun p hp => (mem_filter.mp hp).2) w
    _ = ∑ ef ∈ rankBoxes r s X, ∑ p ∈ S.filter (fun p => tupleBox p=ef), w p :=
      (sum_fiberwise_of_maps_to hmaps w).symm
    _ = _ := by
      apply sum_congr rfl
      intro ef _
      simp only [S,filter_filter,rankBoxSum,w]

theorem rankBoxes_card (r s X : ℕ) :
    (rankBoxes r s X).card = (Nat.log 2 X+1)^(r+s) := by
  simp [rankBoxes,card_product,Fintype.card_piFinset,pow_add]

end
end RivatSargos2001
