import Mathlib
namespace GroundTilt
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]
theorem lower_tilt_near (K : Set X) (hk : IsCompact K) (A c : X → ℝ)
    (ha : Continuous A) (hc : Continuous c) (a m : ℝ) (hA : ∀ x ∈ K, a ≤ A x)
    (hM : ∀ x ∈ K, A x = a → m ≤ c x) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) δ, ∀ x ∈ K,
      a+s*(m-ε) ≤ A x+s*c x := by
  let B := K ∩ c ⁻¹' Iic (m-ε)
  have hb : IsCompact B := hk.inter_right (isClosed_Iic.preimage hc)
  by_cases hn : B.Nonempty
  · obtain ⟨z,hz,hzmin⟩ := hb.exists_isMinOn hn ha.continuousOn
    obtain ⟨y,hy,hymin⟩ := hb.exists_isMinOn hn hc.continuousOn
    have hgap : a < A z := lt_of_le_of_ne (hA _ hz.1) (fun h => by
      have := hM _ hz.1 h.symm
      have hz' : c z ≤ m-ε := hz.2
      linarith)
    let D := |m-ε-c y|+1
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨(A z-a)/D,div_pos (sub_pos.mpr hgap) hD,?_⟩
    intro s hs x hx
    by_cases hx' : x ∈ B
    · have h1 := (le_div_iff₀ hD).mp hs.2
      have h2 : m-ε-c x ≤ D := by
        have hyx : c y ≤ c x := hymin hx'
        dsimp [D]
        linarith [le_abs_self (m-ε-c y)]
      have h3 := mul_le_mul_of_nonneg_left h2 hs.1
      have h4 := hzmin hx'
      change A z ≤ A x at h4
      linarith
    · have hh : m-ε ≤ c x := le_of_not_ge (fun h => hx' ⟨hx,h⟩)
      exact add_le_add (hA x hx) (mul_le_mul_of_nonneg_left hh hs.1)
  · refine ⟨1,zero_lt_one,?_⟩
    intro s hs x hx
    have hh : m-ε ≤ c x := le_of_not_ge (fun h => hn ⟨x,hx,h⟩)
    exact add_le_add (hA x hx) (mul_le_mul_of_nonneg_left hh hs.1)
end GroundTilt
