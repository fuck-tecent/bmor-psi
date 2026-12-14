import Mathlib

theorem Conjectures.Goldbach.OaiDec12A08MeroEq : (by
  classical
  exact
    ∀ {f g : ℂ → ℂ} {x : ℂ} , ∀ (hf : MeromorphicOn f Set.univ) (hg : MeromorphicOn g Set.univ)
        (h : f =ᶠ[nhdsWithin x {x}ᶜ] g) (y : ℂ), f =ᶠ[nhdsWithin y {y}ᶜ] g) := by
  intro f g x hf hg h y
  have hc : IsPreconnected (Set.univ : Set ℂ) := isPreconnected_univ
  have hx : x ∈ (Set.univ : Set ℂ) := Set.mem_univ x
  have hy : y ∈ (Set.univ : Set ℂ) := Set.mem_univ y
  have key : ∀ {U : Set ℂ}, IsPreconnected U → MeromorphicOn f U → MeromorphicOn g U → x ∈ U → y ∈ U → f =ᶠ[nhdsWithin y {y}ᶜ] g := by
    intro U hc hf hg hx hy
    have hfg : MeromorphicOn (f - g) U := hf.sub hg
    have h0 : meromorphicOrderAt (f - g) x = ⊤ :=
      meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz => by simp [hz])
    have h1 := hfg.meromorphicOrderAt_eq_top_of_isPreconnected hc hx hy h0
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h1] with z hz
    simpa [sub_eq_zero] using hz
  exact key hc hf hg hx hy
