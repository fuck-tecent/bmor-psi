import Mathlib
import Conjectures.Erdos.P345

open scoped Pointwise
namespace CyclicKneser

private theorem stabilizer {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hne : S.Nonempty) :
    Finset.univ.filter (fun g => ∀ s : G, s ∈ S ↔ g+s ∈ S) = S.addStab := by
  classical
  ext g
  simp only [Finset.addStab, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ s, s ∈ S ↔ g+s ∈ S) ↔ g ∈ S-S ∧ S.image (g+·) = S
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hne
    refine ⟨Finset.mem_sub.mpr ⟨g+a,(h a).1 ha,a,ha,by abel⟩,?_⟩
    ext s
    constructor
    · rintro hs
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      exact (h t).1 ht
    · intro hs
      have he : g + (s-g) = s := by abel
      exact Finset.mem_image.mpr ⟨s-g,(h (s-g)).2 (he.symm ▸ hs),he⟩
  · rintro ⟨_,he⟩ s
    have hi : g+s ∈ S.image (g+·) ↔ s∈S := by simp
    rwa [he,iff_comm] at hi

end CyclicKneser

theorem Conjectures.Goldbach.Kneser1953AdditionTheoremAbelianGroups : (letI := Classical.propDecidable;
∀ (n : ℕ) (hn : 1 ≤ n),
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩;
  ∀ (A B : Finset (ZMod n)), A.Nonempty → B.Nonempty →
    let S : Finset (ZMod n) := (A ×ˢ B).image (fun x => x.1 + x.2);
    let H : Finset (ZMod n) := Finset.univ.filter (fun g => ∀ s : ZMod n, s ∈ S ↔ g + s ∈ S);
    let AH : Finset (ZMod n) := (A ×ˢ H).image (fun x => x.1 + x.2);
    let BH : Finset (ZMod n) := (B ×ˢ H).image (fun x => x.1 + x.2);
    AH.card + BH.card ≤ S.card + H.card) := by

  classical
  intro n hn
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro A B hA hB S H AH BH
  have hS : S = A+B := by
    ext z
    simp only [S,Finset.mem_image,Finset.mem_add,Prod.exists,Finset.mem_product]
    aesop
  have H_eq : H = S.addStab := by
    have a := CyclicKneser.stabilizer S (hS ▸ hA.add hB)
    rw [← a]
    ext g
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
  have hAH : AH = A+H := by
    ext z
    simp only [AH,Finset.mem_image,Finset.mem_add,Prod.exists,Finset.mem_product]
    aesop
  have hBH : BH = B+H := by
    ext z
    simp only [BH,Finset.mem_image,Finset.mem_add,Prod.exists,Finset.mem_product]
    aesop
  rw [hAH,hBH,H_eq,hS]
  exact Finset.add_kneser A B
