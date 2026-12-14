import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Harmonic
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GridLevel

namespace RadicalSieve.Mesh
open Finset Filter NumberField CMGold MaynardComparison MaynardIdealAnalytic
open scoped Classical Topology
noncomputable section
variable {m : ℕ}

variable {K : Type} [Field K] [NumberField K] {n H : ℕ} {a c : ℝ}

def primes (K : Type) [Field K] [NumberField K] (X : ℝ) :=
  (idealBall K ⌊X⌋₊).filter fun P => P.absNorm.Prime

theorem nz {P : Ideal (𝓞 K)} (hp : P.absNorm.Prime) : P ≠ ⊥ :=
  Ideal.absNorm_eq_zero_iff.not.mp hp.ne_zero

theorem mem_primes {P : Ideal (𝓞 K)} {X : ℝ} (hX : 0≤X) :
    P ∈ primes K X ↔ P.absNorm.Prime ∧ (P.absNorm:ℝ) ≤ X := by
  rw [primes,mem_filter,mem_idealBall,Nat.le_floor_iff hX]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨nz h.1,h.2⟩,h.1⟩⟩

theorem count_scale (K : Type) [Field K] [NumberField K] (hb : 0<a) :
    Tendsto (fun Y : ℝ => ((primes K (a*Y)).card:ℝ) * Real.log Y / Y)
      atTop (𝓝 a) := by
  have htop : Tendsto (fun x : ℝ => a*x) atTop atTop :=
    tendsto_id.const_mul_atTop hb
  have h₁ := (degree_one_prime_ideal_theorem K).comp htop
  have h₂ := (Real.tendsto_log_atTop.comp htop).const_div_atTop (Real.log a)
  have h := ((h₁.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub h₂))).const_mul a
  rw [sub_zero,mul_one,mul_one] at h
  apply h.congr'
  filter_upwards [htop.eventually (eventually_gt_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with y hy hy'
  change a * ((((primes K (a*y)).card:ℝ) * Real.log (a*y)/(a*y)) *
    (1-Real.log a / Real.log (a*y))) = _
  have hl := Real.log_pos hy
  field_simp
  rw [Real.log_mul hb.ne' hy'.ne']
  ring

theorem count_window (K : Type) [Field K] [NumberField K] (ha : 0<a) (hc : a<c) :
    ∀ᶠ X : ℝ in atTop, ∀ S : Finset (Ideal (𝓞 K)),
      (∀ P ∈ S, P.absNorm.Prime ∧ a*X < (P.absNorm:ℝ) ∧ (P.absNorm:ℝ) ≤ c*X) →
        (S.card:ℝ)*Real.log X ≤ (10001/10000)*(c-a)*X := by
  have ht := (count_scale K (ha.trans hc)).sub (count_scale K ha)
  filter_upwards [ht.eventually_le_const
    (show c-a < (10001/10000)*(c-a) by linarith), eventually_gt_atTop (1:ℝ)]
    with X h hX
  intro S hs
  have hp := zero_lt_one.trans hX
  have h₁ := mul_pos ha hp
  have h₂ := mul_pos (ha.trans hc) hp
  have he : S ⊆ primes K (c*X) \ primes K (a*X) := by
    intro P hP
    obtain ⟨hu,hl,hr⟩ := hs P hP
    exact mem_sdiff.mpr ⟨(mem_primes h₂.le).mpr ⟨hu,hr⟩,
      fun he => not_lt.mpr ((mem_primes h₁.le).mp he).2 hl⟩
  have hsub : primes K (a*X) ⊆ primes K (c*X) :=
    filter_subset_filter _ (idealBall_mono (Nat.floor_mono
      (mul_le_mul_of_nonneg_right hc.le hp.le)))
  have hw := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he))
    (Real.log_pos hX).le
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)] at hw
  rw [← sub_div,←sub_mul, div_le_iff₀ hp] at h
  exact hw.trans h

end
end RadicalSieve.Mesh
