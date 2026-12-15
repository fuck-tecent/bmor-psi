import Conjectures.Goldbach.PcSphericalMobiusParity.SphRate

open Finset PCDist SpherePC Real
noncomputable section
namespace CheckDD

variable {b d h K : ℕ} {s m x y : Fin h → ℕ} {V : Finset (Fin h)} {F : ℕ → ℝ}

def region (V : Finset (Fin h)) (x s m : Fin h → ℕ) : Box h :=
  fun i => if i ∈ V then {x i} else Ico (s i) (s i + m i)

theorem valid_digits (hb : 100 ≤ b) {n : ℕ} (hm : Fits b d n) :
    4 ≤ n ∧ Dp.Valid b d n := by
  rcases hm with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨by omega,Or.inl ⟨h1,hb,h2⟩⟩
  · refine ⟨?_,Or.inr ⟨h1,?_⟩⟩
    · rcases h2 with ⟨_,_⟩|⟨_,_,_,_,_⟩ <;> omega
    · rcases h2 with ⟨ho,hm⟩|h
      · exact Or.inl ⟨by obtain ⟨k,hk⟩ := ho;omega,ho,hm⟩
      · exact Or.inr h

theorem region_le (hx : ∀ i ∈ V, x i < b)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) (i) (v) (hv : v ∈ region V x s m i) :
    v < b := by
  unfold region at hv
  split at hv
  · next hi => rw [mem_singleton.mp hv];exact hx i hi
  · next hi => exact (mem_Ico.mp hv).2.trans_le (hm i hi).1

theorem region_nonempty (hb : 100 ≤ b) (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) :
    (grid (region V x s m)).Nonempty := by
  refine ⟨fun i => if i ∈ V then x i else s i,mem.mpr fun i => ?_⟩
  by_cases hi : i ∈ V
  · simp [region,hi]
  · have := (valid_digits hb (hm i hi).2).1
    simp only [region,hi,ite_false,mem_Ico]; omega

theorem region_small (hb : 100 ≤ b) (hx : ∀ i ∈ V, x i < b)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) (hf : Flat (b^h) F)
    {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/10000) (hs : U ⊆ Vᶜ) :
    Small (region V x s m) d U (read b F) (gain b h) := by
  refine small hb hu (region_le hx hm) hf ?_
  intro i hi
  have hi' := mem_compl.mp (hs hi)
  exact ⟨s i,m i,(valid_digits hb (hm i hi').2).2,ite_eq_right hi'⟩

theorem all_pins (V : Finset (Fin h)) (x y s m : Fin h → ℕ) :
    Pinned (region V x s m) (region V y s m) V := by
  intro i hi u hu v hv
  simp [region,hi] at hu hv
  exact hu.trans hv.symm

theorem all_gaps {r : ℕ} {hr : 2 ≤ r} {q} (hgap : CycleGap r hr q)
    (hb : 100 ≤ b) (hd : d = 1 ∨ d = 2)
    (hm : ∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) :
    Gaps r d (region V x s m) (region V y s m) V q := by
  intro i hi
  have hi' := mem_compl.mp hi
  simp only [rows,region,ite_eq_right hi']
  exact row_gap hgap hd (valid_digits hb (hm i hi').2).1 (s i)

end CheckDD
