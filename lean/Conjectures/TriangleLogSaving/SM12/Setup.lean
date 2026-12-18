import Conjectures.TriangleLogSaving.SM12.RealDefs
import Conjectures.TriangleLogSaving.SM24.Geometry24
import Conjectures.TriangleLogSaving.SM24.Gamma

open Filter Real Set
open scoped ComplexOrder

namespace Mesh12

private theorem box_neighborhood {K : ℕ} {t : ℝ} (ht : 0 < t)
    (hwin : ∀ u ∈ Icc t (t+2*√t), Mesh24.Fits K u) :
    ∃ V : Set ℂ, IsCompact V ∧ box t (2*√t) ⊆ interior V ∧ V ⊆ SM23.Dom K := by
  let l := 2*√t
  have hl : 0 ≤ l := by unfold l; positivity
  have hf₁ : Mesh24.Fits K t := hwin t ⟨le_rfl, by linarith⟩
  have hf₂ : Mesh24.Fits K (t+l) := hwin (t+l) ⟨by linarith, le_rfl⟩
  have hu₂ : 0 < t+l := by linarith
  have hleft : 2*π*(K:ℝ)^2 ≤ t := by
    have h := Nat.floor_le (Real.sqrt_nonneg (t/(2*π)))
    rw [show ⌊√(t/(2*Real.pi))⌋₊ = K from hf₁] at h
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg K) h 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hs
    linarith
  have hright : t+l < 2*π*((K:ℝ)+1)^2 := by
    have h := Nat.lt_floor_add_one (√((t+l)/(2*π)))
    rw [show ⌊√((t+l)/(2*Real.pi))⌋₊ = K from hf₂,
      Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)] at h
    linarith
  let V : Set ℂ := (Icc (t-1) (t+l+1)) ×ℂ (Icc (-1/4) (1/4))
  refine ⟨V, isCompact_Icc.reProdIm isCompact_Icc, ?_, ?_⟩
  · intro z hz
    change t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/8 at hz
    change z ∈ interior ((Icc (t-1) (t+l+1)) ×ℂ (Icc (-1/4) (1/4)))
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    obtain ⟨h₁, h₂, h₃⟩ := hz
    obtain ⟨h₄, h₅⟩ := abs_le.mp h₃
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro z hz
    change (t-1 ≤ z.re ∧ z.re ≤ t+l+1) ∧ ((-1/4:ℝ) ≤ z.im ∧ z.im ≤ 1/4) at hz
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hz
    exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem setup : ∀ᶠ K : ℕ in atTop, ∀ (t : ℝ), 0 < t → let l := 2 * Real.sqrt t;
    (∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ (G : ℂ → ℂ), SM23.IsLogGamma G →
    let L := 2 * (deriv (SM23.th G) ((t+l/2:ℝ):ℂ)).re + 11/5
    let a := l / K
    0 < a ∧ 100 ≤ L ∧ (∃ V : Set ℂ, IsCompact V ∧ box t l ⊆ interior V ∧ V ⊆ SM23.Dom K) ∧
      ∀ j ∈ Finset.Icc 1 (K-2), let c := t+((j:ℝ)+1/2)*a
        t+a+2 ≤ c ∧ c+a+2 ≤ t+l := by
  have hq : Tendsto (fun K : ℕ => (log K)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [Mesh24.q_parameter, hq.eventually Mesh24.gamma_bounds] with K hK hγ
  obtain ⟨hK₀,hq₀,hlog⟩ := hK
  intro t ht l hwin G hG L a
  have hl : 0 < l := by unfold l; positivity
  have ha := (Mesh24.scale_a hK₀ ht (hwin t ⟨le_rfl, by linarith⟩)).1
  change 4 ≤ a at ha
  let u := t+l/2
  let q := (log K)^(1/16:ℝ)
  have hu : 0 < u := by dsimp [u]; linarith
  have huf : Mesh24.Fits K u := hwin u ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  obtain ⟨hu₁,hu₂,hu₃⟩ := Mesh24.coord hK₀ hlog hu huf
  have hv : q^16 * 3 / 4 ≤ (deriv (SM23.th G) (u:ℂ)).re :=
    (hγ G hG u hu₂ hu₃ (by linarith)).1.1
  have hq₁ : 1 ≤ q := by change 10000 ≤ q at hq₀; linarith
  have hqp : 10000 ≤ q^16 := hq₀.trans (le_self_pow₀ hq₁ (by decide : (16:ℕ) ≠ 0))
  have hL : 100 ≤ L := by unfold L; dsimp [u] at hv; linarith
  refine ⟨by linarith, hL, box_neighborhood ht hwin, ?_⟩
  intro j hj
  exact Mesh24.centers hK₀ ha rfl j hj

end Mesh12
