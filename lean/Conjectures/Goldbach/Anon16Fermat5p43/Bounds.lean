import Conjectures.Goldbach.Anon16Fermat5p43.Arch
import Conjectures.Goldbach.Anon16Fermat5p43.Kernel

/- Based on Parts 2Detect and 2Characters of Anon16Fermat5p29. -/
noncomputable section
namespace Fermat543.Bounds
open NumberField Ideal IsDedekindDomain Fermat529.Certificate
open Fermat529.HalfPlane Complex
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
theorem detects43 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 43)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-73))^2 < Real.sqrt n)
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (hχ₀ : χ ≠ 1) (hq : ∀ x, χ (x^2) = 1) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ n ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => sign χ i * term i x) v := by
    refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
    · simpa [sign] using he x hx
    · simpa only [ite_eq_right hχ₀,add_zero] using he' x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleN hn hf hg hu hv
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 132/16900)) hs
    · have hp := (hf (11/10) (by norm_num)).2
      have hp' := (hg (11/10) (by norm_num)).2
      rw [hu,ofReal_re] at hp
      rw [hv,ofReal_re] at hp'
      linarith
    · linarith [arch43 hd,initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log n * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  exact hasSum_le (fun i => term_boundN hn hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem least43 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 43)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-73))^2 < Real.sqrt n)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ n := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects43 hn d hd hb hs χ (by rintro rfl; exact hχ rfl) hq
  by_contra! hp
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hp))
  exact hne (hx.symm ▸ hq x)

theorem noTwo {n : ℕ}
    (hl : ∀ P : (Ideal (𝓞 K))⁰, Obstruction P → absNorm (P : Ideal (𝓞 K)) ≤ n)
    (hr : ∀ P : (Ideal (𝓞 K))⁰, Prime (P:Ideal (𝓞 K)) →
      absNorm (P : Ideal (𝓞 K)) ≤ n → Relation P)
    (c : ClassGroup (𝓞 K)) (hc : c^2 = 1) : c = 1 := by
  by_contra hn
  obtain ⟨P,h,_⟩ := obstruction_exists (K := K) (n := ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |(discr K:ℝ)|)⌋₊)
    (by
      intro g
      obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le g
      exact ⟨I,rfl,Nat.le_floor hI⟩) hc hn
  exact h.excludes (hr P h.prime (hl P h))

end Fermat543.Bounds
end
