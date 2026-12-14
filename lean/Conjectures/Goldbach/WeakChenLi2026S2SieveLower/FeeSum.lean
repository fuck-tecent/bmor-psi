import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeStop
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Tail
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBin
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ChenLayer
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LayerMass
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutMass

/-! Partition the rejected even prefixes by size before changing the
normalisation back to the sieve product. -/

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace Wang2
open Tail

private theorem tail_loss {P : Finset ℕ} {Fs : Finset (Finset ℕ)}
    {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    (hm : Measure P x w 0.16182)
    (h : ∀ s ∈ Fs, Bad P x w F s)
    (hc : ∀ s ∈ Fs, s.card ≠ 2 ∧ s.card ≠ 4 ∧ s.card ≠ 6) :
    (∑ s ∈ Fs, F s) ≤ 0.0028 := by
  refine Tail.bound hm ?_
  intro s hs
  obtain ⟨hP, he, _, p, hp, hmin, _, hgap, hlim, _, hF⟩ := h s hs
  have hpos : 0 < s.card := card_pos.mpr ⟨p,hp⟩
  have h8 : 8 ≤ s.card := by
    rw [Nat.even_iff] at he
    have := hc s hs
    omega
  exact ⟨hP, h8, he, p, hp, hmin, hgap, hlim, hF⟩

private theorem fee_step {P : Finset ℕ} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    {Fs : Finset (Finset ℕ)} {n : ℕ} {b c : ℝ}
    (hn : Estimate n b) (hm : Measure P x w 0.16182)
    (h : ∀ s ∈ Fs, Bad P x w F s)
    (hr : (∑ s ∈ Fs with ¬ s.card = n, F s) ≤ c) :
    (∑ s ∈ Fs, F s) ≤ b + c := by
  rw [← sum_filter_add_sum_filter_not _ (fun s => s.card = n)]
  exact add_le_add (hn hm fun s hs => ⟨(mem_filter.mp hs).2, h s (mem_filter.mp hs).1⟩) hr

theorem fee_sum (h₂ : Estimate 2 0.0018) (h₄ : Estimate 4 0.0053) (h₆ : Estimate 6 0.0043)
    {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    (hm : Measure P x w 0.16182) (h : ∀ s ∈ Fs, Bad P x w F s) :
    (∑ s ∈ Fs, F s) ≤ 0.0142 := by
  rw [show (0.0142:ℝ) = 0.0018 + (0.0053 + (0.0043 + 0.0028)) by norm_num]
  refine fee_step h₂ hm h (fee_step h₄ hm ?_ (fee_step h₆ hm ?_ (tail_loss hm ?_ ?_)))
  · exact fun s hs => h s (mem_filter.mp hs).1
  · exact fun s hs => h s (mem_filter.mp (mem_filter.mp hs).1).1
  · exact fun s hs => h s (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
  · simp only [mem_filter]
    rintro s ⟨⟨⟨_,h2⟩,h4⟩,h6⟩
    exact ⟨h2,h4,h6⟩

private theorem loss_unscale {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {D : ℕ}
    {z δ : ℝ} (hp : ∀ p ∈ P, 2 < p) (hz : 0 < densityLimit z)
    (h : (∑ s ∈ Fs, Cut.lost P D s * densityLimit z / rosserDensityProduct P) ≤ δ) :
    (∑ s ∈ Fs, Cut.lost P D s) ≤ δ / densityLimit z * rosserDensityProduct P := by
  have hv : 0 < rosserDensityProduct P := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    have h2 : (2:ℝ) < p := by exact_mod_cast hp p h
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [← sum_div, ← sum_mul, div_le_iff₀ hv] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hz]
  exact h

theorem chen_loss (h₂ : Estimate 2 0.0018) (h₄ : Estimate 4 0.0053) (h₆ : Estimate 6 0.0043) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ η : ℝ, 0 < η → η ≤ 1/10^10 →
      oddTotientMass (chenLayer.D false L) (chenLayer.large false η L) -
        oddTotientMass (chenLayer.D false L)
          (Sort.outer (Sort.guard chenLayer.Θ) false k (chenLayer.D false L)
            (chenLayer.primes η L)) ≤
        chenLayer.δ / densityLimit chenLayer.z * rosserDensityProduct (chenLayer.primes η L) := by
  filter_upwards [measure_bin, Cut.fee_stop chenLayer rfl] with k hm hf L hL hl hu η hη hη'
  let P := chenLayer.primes η L
  let D := chenLayer.D false L
  let allow := Sort.allow k (Sort.guard chenLayer.Θ)
  have hp : ∀ p ∈ P, p.Prime ∧ Odd p := fun _ h => band_info h
  have hz : chenLayer.z + 1/10^6 ≤ 0.16182 := by norm_num [chenLayer]
  have hm' : Measure P (Sort.bin k) phiWeight 0.16182 :=
    hm L hL hl hu hz (by norm_num [chenLayer]) (Subset.rfl : P ⊆ P)
  change oddTotientMass D (rosserArithmeticWeight P D false) -
    oddTotientMass D (Cut.weight allow P D) ≤ _
  rw [Cut.mass_eq allow P D hp]
  refine loss_unscale (fun _ h => (band_gt h).2) chenLayer.density_pos
    (fee_sum h₂ h₄ h₆ hm' ?_)
  intro s hs
  obtain ⟨hs',hfirst⟩ := mem_filter.mp hs
  exact hf hL hl hu hη hη' (mem_powerset.mp hs') hfirst

end Wang2
