import Mathlib

theorem Conjectures.Tfc.Q4GroundTranslationTransport : (by
  classical
  exact
    let X := EuclideanSpace ℝ (Fin 3)
    let V := Fin 5 → ℝ
    let low : V → Fin 3 → ℝ := fun c i => c (Fin.castLE (by decide : 3 ≤ 5) i)
    ∀ (K : Set V) (A : V → ℝ) (r : V)
      (ground : (X → ℝ) → Prop) (profile : V → X → ℝ),
      r ∈ K →
      (∀ c ∈ K, ∀ d ∈ K, low c = low d → c = d) →
      (∀ c ∈ K, A c ≤ A r → low c = low r) →
      (∀ u, ground u → ∃ c ∈ K, A c ≤ A r ∧ ∃ a : X,
        ∀ᵐ x ∂MeasureTheory.volume, u x = profile c (x-a)) →
      IsLeast (A '' K) (A r) ∧
      (∀ u w, ground u → ground w → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = w (x-a))) := by
  classical
  intro X V low K A r ground profile hr hinj hlow hground
  have unique (c) (hc : c ∈ K) (hle : A c ≤ A r) :=
    hinj c hc r hr (hlow c hc hle)
  constructor
  · refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rintro _ ⟨c,hc,rfl⟩
    by_contra! h
    exact h.ne (congrArg A (unique c hc h.le))
  intro u w hu hw
  obtain ⟨c,hc,hca,a,ha⟩ := hground u hu
  obtain ⟨d,hd,hda,b,hb⟩ := hground w hw
  rw [unique c hc hca] at ha
  rw [unique d hd hda] at hb
  refine ⟨a-b, ?_⟩
  have hmp := MeasureTheory.measurePreserving_add_right
    (MeasureTheory.volume : MeasureTheory.Measure X) (-(a-b))
  filter_upwards [ha, hmp.quasiMeasurePreserving.ae hb] with x hx hy
  change w (x + -(a-b)) = profile r (x + -(a-b) - b) at hy
  rw [show x + -(a-b) - b = x - a by abel, ← sub_eq_add_neg] at hy
  exact hx.trans hy.symm
