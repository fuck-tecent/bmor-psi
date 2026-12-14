import Conjectures.Tfc.Tf081.SmallPairSingle

open MeasureTheory Filter Topology Set Tf086LocalProof
open DotSpherical TF082
namespace TF085

structure Winner (τ : ℝ) where
  f : X → ℝ
  r : ℝ → ℝ
  valid : TF086transfer.admissible f
  max : ∀ g, TF086transfer.admissible g → physicalValue τ g ≤ physicalValue τ f
  rep : ∀ᵐ x ∂volume, f x = r ‖x‖
  dec : AntitoneOn r (Ici 0)

theorem Winner.original {τ : ℝ} (f : Winner τ) :
    ∀ g, TF082.valid g → J physicalKappa g - τ*M g/2 ≤ J physicalKappa f.f - τ*M f.f/2 := by
  intro g hg
  have h := (TF086transfer.adm_iff g).mpr hg
  rw [← physicalValue_eq h,← physicalValue_eq f.valid]
  exact f.max _ h

theorem Winner.of_max {τ κ : ℝ} (f : X → ℝ)
    (hf : TF082.valid f)
    (hm : ∀ g, TF082.valid g → J κ g - τ*M g/2 ≤ J κ f - τ*M f/2) :
    ∀ g, TF086transfer.admissible g → physicalValue τ g ≤ physicalValue τ f := by
  intro g hg
  have hv := (TF086transfer.adm_iff g).mp hg
  have h := hm g hv
  rw [physicalValue_eq hg, physicalValue_eq ((TF086transfer.adm_iff f).mpr hf)]
  unfold J at h ⊢
  rw [hf.2.2.2.2.1,hv.2.2.2.2.1] at h ⊢
  linarith only [h]

def UniqueSmall := ∃ b : ℝ, 0 < b ∧ ∀ τ : ℝ, 0 < τ → τ < b →
  ∀ f g : Winner τ, f.f =ᵐ[volume] g.f

theorem of_sequences (h : ∀ {τ : ℕ → ℝ}, (∀ n, 0 < τ n ∧ τ n ≤ 1) →
    Tendsto τ atTop (𝓝 0) → ∀ f g : (n : ℕ) → Winner (τ n),
    (∀ n, ¬ (f n).f =ᵐ[volume] (g n).f) → False) : UniqueSmall := by
  classical
  by_contra h'
  have hx (n : ℕ) : ∃ τ : ℝ, 0 < τ ∧ τ < 1/((n:ℝ)+1) ∧
      ∃ f g : Winner τ, ¬ f.f =ᵐ[volume] g.f := by
    by_contra! hn
    exact h' ⟨1/((n:ℝ)+1),by positivity,hn⟩
  choose τ ht hu f g hne using hx
  refine h (τ:=τ) (fun n => ⟨ht n,(hu n).le.trans (div_le_self zero_le_one (by simp))⟩) ?_ f g hne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ht n).le) (fun n => (hu n).le)

end TF085
