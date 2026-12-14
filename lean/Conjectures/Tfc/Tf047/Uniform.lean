import Conjectures.Tfc.Tf047.UniInterval
import Conjectures.Tfc.Tf047.Flat

open Set Filter Topology
namespace TF47

theorem uniformEventually (I O : ℕ → ℝ → ℝ) (pin pout : ℝ → ℝ) {M : ℝ}
    (hi : ∀ᶠ j in atTop, AntitoneOn (I j) (Ioi 0))
    (ho : ∀ᶠ j in atTop, MonotoneOn (O j) (Ioi 0))
    (hb : ∀ᶠ j in atTop, ∀ t, 0<t → I j t ∈ Icc 0 M ∧ O j t ∈ Icc 0 M)
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (te : Tendsto ε atTop (𝓝 0))
    (ci : ContinuousOn pin (Ioi 0)) (co : ContinuousOn pout (Ioi 0))
    (h : ∀ (φ : ℕ → ℕ) (t : ℕ → ℝ) (s a d : ℝ), StrictMono φ → 0<s →
      Tendsto t atTop (𝓝 s) →
      Tendsto (fun j => I (φ j) (t j - ε (φ j))) atTop (𝓝 a) →
      Tendsto (fun j => I (φ j) (t j + ε (φ j))) atTop (𝓝 a) →
      Tendsto (fun j => O (φ j) (t j - ε (φ j))) atTop (𝓝 d) →
      Tendsto (fun j => O (φ j) (t j + ε (φ j))) atTop (𝓝 d) →
      a=pin s ∧ d=pout s)
    (K : Set ℝ) (hc : IsCompact K) (hK : K ⊆ Ioi 0) :
    TendstoUniformlyOn I pin atTop K ∧ TendstoUniformlyOn O pout atTop K := by
  have both (φ : ℕ → ℕ) (hφ : StrictMono φ) (l r : ℝ) (hl : 0<l) (hr : l<r) :
      ∃ (ψ : ℕ → ℕ) (y : ℕ → ℝ) (s : ℝ), StrictMono ψ ∧ s ∈ Ioo l r ∧
        (∀ j, y j ∈ Ioo l r) ∧ Tendsto (fun j => I (φ (ψ j)) (y j)) atTop (𝓝 (pin s)) ∧
        Tendsto (fun j => O (φ (ψ j)) (y j)) atTop (𝓝 (pout s)) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually (hi.and (ho.and hb)))
    let k := fun i : ℕ => n+i
    have hk : StrictMono k := fun _ _ h' => Nat.add_lt_add_left h' _
    let u := φ ∘ k
    have hu : StrictMono u := hφ.comp hk
    obtain ⟨ψ,t,s,a,d,hψ,hs,tt,ht,il,ir,ol,orr⟩ := flat (I ∘ u) (O ∘ u) hl hr
      (fun j => (hn (k j) (Nat.le_add_right _ _)).1)
      (fun j => (hn (k j) (Nat.le_add_right _ _)).2.1)
      (fun j => (hn (k j) (Nat.le_add_right _ _)).2.2)
      (ε := ε ∘ u) (fun j => he _) (te.comp hu.tendsto_atTop)
    obtain ⟨ea,ed⟩ := h (u ∘ ψ) t s a d (hu.comp hψ) (hl.trans hs.1) tt il ir ol orr
    refine ⟨k ∘ ψ,fun j => t j - ε (u (ψ j)),s,hk.comp hψ,hs,?_,ea ▸ il,ed ▸ ol⟩
    intro j
    have h' : t j + ε (u (ψ j)) < r := (ht j).2
    exact ⟨(ht j).1,by linarith [he (u (ψ j))]⟩
  constructor
  · refine intervalUniform I pin (hi.mono fun _ hi' => .inl hi') ci ?_ K hc hK
    intro φ hφ l r hl hr
    obtain ⟨ψ,y,s,hψ,hs,hy,ih,_⟩ := both φ hφ l r hl hr
    exact ⟨ψ,y,s,hψ,hs,hy,ih⟩
  · refine intervalUniform O pout (ho.mono fun _ ho' => .inr ho') co ?_ K hc hK
    intro φ hφ l r hl hr
    obtain ⟨ψ,y,s,hψ,hs,hy,_,oh⟩ := both φ hφ l r hl hr
    exact ⟨ψ,y,s,hψ,hs,hy,oh⟩

theorem uniform (I O : ℕ → ℝ → ℝ) (pin pout : ℝ → ℝ) {M : ℝ}
    (hi : ∀ j, AntitoneOn (I j) (Ioi 0))
    (ho : ∀ j, MonotoneOn (O j) (Ioi 0))
    (hb : ∀ j, ∀ t, 0<t → I j t ∈ Icc 0 M ∧ O j t ∈ Icc 0 M)
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (te : Tendsto ε atTop (𝓝 0))
    (ci : ContinuousOn pin (Ioi 0)) (co : ContinuousOn pout (Ioi 0))
    (h : ∀ (φ : ℕ → ℕ) (t : ℕ → ℝ) (s a d : ℝ), StrictMono φ → 0<s →
      Tendsto t atTop (𝓝 s) →
      Tendsto (fun j => I (φ j) (t j - ε (φ j))) atTop (𝓝 a) →
      Tendsto (fun j => I (φ j) (t j + ε (φ j))) atTop (𝓝 a) →
      Tendsto (fun j => O (φ j) (t j - ε (φ j))) atTop (𝓝 d) →
      Tendsto (fun j => O (φ j) (t j + ε (φ j))) atTop (𝓝 d) →
      a=pin s ∧ d=pout s)
    (K : Set ℝ) (hc : IsCompact K) (hK : K ⊆ Ioi 0) :
    TendstoUniformlyOn I pin atTop K ∧ TendstoUniformlyOn O pout atTop K :=
  uniformEventually I O pin pout (Eventually.of_forall hi) (Eventually.of_forall ho)
    (Eventually.of_forall hb) he te ci co h K hc hK
end TF47
