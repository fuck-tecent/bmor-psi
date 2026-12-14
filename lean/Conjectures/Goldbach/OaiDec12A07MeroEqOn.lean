import Mathlib

theorem Conjectures.Goldbach.OaiDec12A07MeroEqOn : (by
  classical
  exact
    ∀ {f g : ℂ → ℂ} {x : ℂ} , ∀ {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
        (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[nhdsWithin x {x}ᶜ] g)
        {y} (hy : y ∈ U), f =ᶠ[nhdsWithin y {y}ᶜ] g) := by
  intro f g x U hc hf hg hx h y hy
  have hfg : MeromorphicOn (f - g) U := hf.sub hg
  have h0 : meromorphicOrderAt (f - g) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz => by simp [hz])
  have h1 := hfg.meromorphicOrderAt_eq_top_of_isPreconnected hc hx hy h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 h1] with z hz
  simpa [sub_eq_zero] using hz
