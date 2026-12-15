import Conjectures.Goldbach.PcSphericalMobiusParity.SphSmall

open Finset SpherePC PCDist
noncomputable section
namespace CheckDD

variable {h b d : ℕ} {F : ℕ → ℝ} {U : Finset (Fin h)} {S : Box h}

theorem patch_eq {x y} (hy : y ∈ fiber (grid S) (frozen U) x) (d : ℕ) :
    fiber (grid S) (narrow d U) y =
      fiber (fiber (grid S) (frozen U) x) (Dp.proj d) y := by
  obtain ⟨_,he⟩ := mem_filter.mp hy
  ext z
  simp only [fiber,mem_filter,← he,funext_iff]
  constructor
  · rintro ⟨hz,hh⟩
    refine ⟨⟨hz,fun i => ?_⟩,fun i => ?_⟩
    · by_cases hi : i ∈ U
      · simp [frozen,hi]
      · simpa [frozen,narrow,hi] using hh i
    · by_cases hi : i ∈ U
      · simpa [Dp.proj,narrow,hi] using hh i
      · have h : z i = y i := by simpa [narrow,hi] using hh i
        simp [Dp.proj,h]
  · rintro ⟨⟨hz,h1⟩,h2⟩
    refine ⟨hz,fun i => ?_⟩
    by_cases hi : i ∈ U
    · simpa [Dp.proj,narrow,hi] using h2 i
    · simpa [frozen,narrow,hi] using h1 i

theorem small (hb : 100 ≤ b) (hu : Uᶜ.card ≤ h/10000)
    (hlt : ∀ i, ∀ a ∈ S i, a < b) (hf : Flat (b^h) F)
    (hl : ∀ i ∈ U, ∃ s m, Dp.Valid b d m ∧ S i = Ico s (s+m)) :
    Small S d U (read b F) (gain b h) := by
  intro θ
  rw [mass_le_iff]
  refine partition_bound _ (frozen U) _ _ ?_
  intro x hx
  have hp : mass (fiber (grid S) (frozen U) x) (Dp.proj d) (phased (read b F) θ) ≤
      ((fiber (grid S) (frozen U) x).card:ℝ) * gain b h := by
    rw [cut_fiber U hx]
    exact parity_small hb hu hlt hf hl θ hx
  rw [mass_le_iff] at hp
  exact le_trans (le_of_eq (sum_congr rfl fun y hy => by rw [patch_eq hy d])) hp

end CheckDD
