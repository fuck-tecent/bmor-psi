import Mathlib

theorem Conjectures.Goldbach.OaiDec12A10MeroExtend : (by
  classical
  exact
    ∀ {f g : ℂ → ℂ} {x : ℂ} , ∀ (hf : MeromorphicOn f Set.univ) (hg : MeromorphicOn g Set.univ)
        (h : f =ᶠ[nhdsWithin x {x}ᶜ] g), f =ᶠ[Filter.codiscrete ℂ] g) := by
  intro f g x hf hg h
  have hc : IsPreconnected (Set.univ : Set ℂ) := isPreconnected_univ
  have hx : x ∈ (Set.univ : Set ℂ) := Set.mem_univ x
  have hfg : MeromorphicOn (f - g) Set.univ := hf.sub hg
  have h0 : meromorphicOrderAt (f - g) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz => by simp [hz])
  have all : ∀ y : ℂ, f =ᶠ[nhdsWithin y {y}ᶜ] g := by
    intro y
    have h1 := hfg.meromorphicOrderAt_eq_top_of_isPreconnected hc hx (Set.mem_univ y) h0
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h1] with z hz
    simpa [sub_eq_zero] using hz
  exact mem_codiscrete_iff_forall_mem_nhdsNE.2 all
