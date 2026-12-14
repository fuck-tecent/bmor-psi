import Conjectures.Goldbach.Ogp12FactorWeighted.FwAPartition
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPAllowed
import Conjectures.Goldbach.Ogp12FiWeighted.Transfer

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
noncomputable section

def fwThreeQ (X θ σ α β G : ℝ) (c : ℕ) (W₁ W₂ : Finset (ℤ × ℤ)) :
    Option Bool → ℤ × ℤ → Finset ℕ
  | none => fwReject X θ σ α β G c
  | some false => fun w => if w ∈ W₁ then fwGoodQ X θ σ G c else ∅
  | some true => fun w => if w ∈ W₂ then fwGoodQ X θ σ G c else ∅

lemma fwThreeQ_unique {X θ σ α β G : ℝ} {c : ℕ}
    {W₁ W₂ : Finset (ℤ × ℤ)} (hu : W₁ ∪ W₂ = fwGoodW X α β G) (hs : Disjoint W₁ W₂)
    (w : ℤ × ℤ) {q : ℕ} (hq : q ∈ fwUnits X θ σ c) :
    ∃! i : Option Bool, i ∈ univ ∧ q ∈ fwThreeQ X θ σ α β G c W₁ W₂ i w := by
  by_cases h : w ∈ fwGoodW X α β G ∧ q ∈ fwGoodQ X θ σ G c
  · obtain ⟨hw,hq'⟩ := h
    rcases mem_union.mp (hu.symm ▸ hw : w ∈ W₁ ∪ W₂) with hw₁|hw₂
    · have hw₂ := disjoint_left.mp hs hw₁
      refine ⟨some false, ⟨mem_univ _, by simp [fwThreeQ, hw₁, hq']⟩, ?_⟩
      rintro (_|(_|_)) hi <;> simp [fwThreeQ, fwReject, hw, hw₂, hq'] at hi ⊢
    · have hw₁ := disjoint_right.mp hs hw₂
      refine ⟨some true, ⟨mem_univ _, by simp [fwThreeQ, hw₂, hq']⟩, ?_⟩
      rintro (_|(_|_)) hi <;> simp [fwThreeQ, fwReject, hw, hw₁, hq'] at hi ⊢
  refine ⟨none, ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [fwThreeQ, fwReject]
    split
    next hw => exact mem_sdiff.mpr ⟨hq, fun hq' => h ⟨hw,hq'⟩⟩
    next => exact hq
  intro i hi
  have hi' := hi.2
  match i with
  | none => rfl
  | some false =>
    simp only [fwThreeQ] at hi'
    split at hi'
    next hw => exact (h ⟨hu ▸ mem_union_left W₂ hw,hi'⟩).elim
    next => simp at hi'
  | some true =>
    simp only [fwThreeQ] at hi'
    split at hi'
    next hw => exact (h ⟨hu ▸ mem_union_right W₁ hw,hi'⟩).elim
    next => simp at hi'

lemma fwThreeQ_sub {X θ σ α β G : ℝ} {c : ℕ} {W₁ W₂ : Finset (ℤ × ℤ)}
    (i : Option Bool) (w : ℤ × ℤ) :
    fwThreeQ X θ σ α β G c W₁ W₂ i w ⊆ fwUnits X θ σ c := by
  classical
  match i with
  | none =>
    simp only [fwThreeQ, fwReject]
    split
    · exact sdiff_subset
    · exact Subset.rfl
  | some false =>
    simp only [fwThreeQ]
    split
    · exact filter_subset _ _
    · exact empty_subset _
  | some true =>
    simp only [fwThreeQ]
    split
    · exact filter_subset _ _
    · exact empty_subset _

theorem fwThree (X θ σ α β G : ℝ) (c : ℕ) (η : ℕ → ℂ) (W₁ W₂ : Finset (ℤ × ℤ))
    (d : ℕ → ℕ) (p₁ p₂ : ℕ → ℤ × ℤ → ℤ → ℂ) (hx : 1 ≤ X) (hl : 3 ≤ Real.log X)
    (hu : W₁ ∪ W₂ = fwGoodW X α β G) (hs : Disjoint W₁ W₂)
    (hd : ∀ q ∈ fwGoodQ X θ σ G c, 1 ≤ d q ∧ d q ∣ q)
    (hp₁ : ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β, Kernel X r w (p₁ r w))
    (hp₂ : ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β, Kernel X r w (p₂ r w))
    (j : ℕ)
    (he : (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
      fwEnergy r w idle (fwGrouped X α (fwReject X θ σ α β G c w) c η (fun _ => id) r w)) +
      (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p₁ r w) (fwGrouped X α (if w ∈ W₁ then fwGoodQ X θ σ G c else ∅)
          c η (fun _ => id) r w)) +
      (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p₂ r w) (fwGrouped X α (if w ∈ W₂ then fwGoodQ X θ σ G c else ∅)
          c η (fun _ => d) r w)) ≤ X / Real.log X ^ j) :
    ∃ (ι : Type) (I : Finset ι) (Q : ι → ℤ × ℤ → Finset ℕ) (R : ι → ℤ × ℤ → ℕ → ℕ)
      (p : ι → ℕ → ℤ × ℤ → ℤ → ℂ),
      (I.card : ℝ) ≤ Real.log X ^ (1:ℕ) ∧
      (∀ i ∈ I, ∀ w ∈ fwDirections X α β, Q i w ⊆ fwUnits X θ σ c) ∧
      (∀ w ∈ fwDirections X α β, ∀ q ∈ fwUnits X θ σ c, ∃! i, i ∈ I ∧ q ∈ Q i w) ∧
      (∀ i ∈ I, ∀ w ∈ fwDirections X α β, ∀ q ∈ Q i w, 1 ≤ R i w q ∧ R i w q ∣ q) ∧
      (∀ i ∈ I, ∀ r ∈ unitModuli X θ (fun _ => c), ∀ w ∈ fwDirections X α β,
        Kernel X r w (p i r w)) ∧
      ∑ i ∈ I, ∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
        fwEnergy r w (p i r w) (fwGrouped X α (Q i w) c η (R i) r w) ≤ X / Real.log X ^ j := by
  let R := fun (i : Option Bool) (_ : ℤ × ℤ) => if i = some true then d else id
  let p := fun (i : Option Bool) => match i with
    | none => fun _ _ => idle
    | some false => p₁
    | some true => p₂
  refine ⟨Option Bool, univ, fwThreeQ X θ σ α β G c W₁ W₂, R, p, ?_,
    (fun i _ w _ => fwThreeQ_sub i w),
    (fun w _ _ h => fwThreeQ_unique hu hs w h), ?_, ?_, ?_⟩
  · rw [show (univ : Finset (Option Bool)).card = 3 by decide, pow_one]
    exact_mod_cast hl
  · intro i _ w _ q hq
    unfold R
    split
    next hi =>
      subst i
      simp only [fwThreeQ] at hq
      split at hq
      · exact hd _ hq
      · simp at hq
    next =>
      have hm := (mem_filter.mp (fwThreeQ_sub i w hq)).1
      exact ⟨(mem_Icc.mp (fw_all hx hm)).1, dvd_refl q⟩
  · intro i _ r hr w hw
    match i with
    | none => exact (idle_kernel (by linarith : 0 ≤ X) r w).1
    | some false => exact hp₁ r hr w hw
    | some true => exact hp₂ r hr w hw
  · rw [show (univ : Finset (Option Bool)) = {none, some false, some true} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, ← add_assoc]
    exact he

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
