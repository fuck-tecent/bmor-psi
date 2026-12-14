import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

open Finset

theorem Conjectures.Goldbach.AcantRestrictedG3 : (by
  classical
  exact ∀ (A B : Finset ℤ) (t : ℤ), (((((A.image (fun x => x+t)) ×ˢ (B.image (fun x => x+t))).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2))) = ((((A ×ˢ B).filter (fun x : ℤ × ℤ => x.1 ≠ x.2)).image (fun x => x.1+x.2)).image (fun x => x+2*t))) := by
  intro A B t
  ext z
  constructor
  · intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨p, hp, hz⟩
    rcases p with ⟨u, v⟩
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hprod, hne⟩
    rw [Finset.mem_product] at hprod
    rcases hprod with ⟨hu, hv⟩
    rw [Finset.mem_image] at hu hv
    rcases hu with ⟨a, ha, hau⟩
    rcases hv with ⟨b, hb, hbv⟩
    have hab : a ≠ b := by
      intro h
      apply hne
      rw [← hau, ← hbv, h]
    rw [Finset.mem_image]
    refine ⟨a + b, ?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨(a, b), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    · linarith
  · intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨w, hw, hzw⟩
    rw [Finset.mem_image] at hw
    rcases hw with ⟨q, hq, hqw⟩
    rcases q with ⟨a, b⟩
    rw [Finset.mem_filter] at hq
    rcases hq with ⟨hprod, hne⟩
    rw [Finset.mem_product] at hprod
    rcases hprod with ⟨ha, hb⟩
    rw [Finset.mem_image]
    refine ⟨(a + t, b + t), ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
               Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
      · intro h
        apply hne
        exact add_right_cancel h
    · linarith
