import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack047
import Conjectures.TwinPrimes.RefinedChenCount1715218.CostPack051
import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack048

section ReboundBasePack052

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore Filter

theorem final_budget :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀, ∀ {e : ℝ}, 0 < e →
      ∀ᶠ X : ℕ in atTop,
        (∑ r ∈ marks X, chenG r * density X (Nat.log 2 r)
          (markLevel X (Nat.log 2 r)) (large X u)) *
            exp (-eulerMascheroniConstant) / (2*z) ≤
          (3.39287 + e) * sieveV chenG (large X u) := by
  obtain ⟨u₀,hu₀,h⟩ := Chen1715.Cost.totalCost_bound
  refine ⟨u₀,hu₀,fun u hu e he => budget hu.1 he ?_⟩
  rw [show (0.00312 : ℝ) = 312/100000 by norm_num]
  exact h u hu

end Chen1715.Base
end

end ReboundBasePack052

section ReboundNormalPack053

noncomputable section
namespace Chen1715.Normal

open Chen1715.Base ChenCore Dyadic2k.RI BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve (seedLevel)

def Distribution : Prop :=
  ∃ u₁ : ℝ, 0 < u₁ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₁,
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ) →
      ∀ seed : ArithmeticFunction ℝ, Seed u X U seed → AP u X U seed

theorem apply_err {e u : ℝ} {X U : ℕ} {l h : ArithmeticFunction ℝ}
    (hx : Regular X) (hu : u ≤ z) (hs : SeedPair e u X U l h)
    (hap : AP u X U h) (hl : |auxErr u X U l| ≤ (X:ℝ) / (log X)^4)
    (hh : |auxErr u X U h| ≤ (X:ℝ) / (log X)^4)
    (hm : 1.95185 * Tail.scale X * log X ≤ (X:ℝ) * rawMain X U u l h)
    (he : (3 + ((bins X).card:ℝ) / 2) * ((X:ℝ) / (log X)^4) ≤
      0.00005 * Tail.scale X * log X) :
    1.95180 * Tail.scale X * log X ≤ signal X := by
  have ht : (∑ j ∈ bins X, markedErr u X U h j) ≤
      ((bins X).card:ℝ) * ((X:ℝ) / (log X)^4) := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := bins X) (fun j hj => (le_abs_self _).trans (hap.2 j hj))
  refine le_trans ?_ (signal_main hx hu hs)
  linarith only [hm,he,ht,(neg_le_abs _).trans hap.1,
    (neg_le_abs _).trans hl,(le_abs_self _).trans hh]

theorem signal_lower (hap : Distribution) :
    ∀ᶠ X : ℕ in atTop, 1.95180 * Tail.scale X * log X ≤ signal X := by
  obtain ⟨e,he,hroom⟩ := room_exists
  obtain ⟨M,hM,hs⟩ := seed_pair he
  obtain ⟨u₀,h₀,hcost⟩ := Base.final_budget
  obtain ⟨u₁,h₁,hAP⟩ := hap
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨u,hu,h⟩ := exists_between (lt_min (lt_min h₀ h₁)
    (lt_min Profile.z_pos (show 0 < 1 / 10000000 / (M:ℝ) by positivity)))
  obtain ⟨h,h'⟩ := lt_min_iff.mp h
  obtain ⟨h₀',h₁'⟩ := lt_min_iff.mp h
  obtain ⟨hz,hμ⟩ := lt_min_iff.mp h'
  have hμ : (M:ℝ)*u < 1 / 10000000 := (lt_div_iff₀' hM').mp hμ
  filter_upwards [regular,hs u hu,Profile.lower_bound hu he,hcost u ⟨hu,h₀'⟩ he,
    coarse_upper hu,product_slack,hAP u ⟨hu,h₁'⟩,aux_bounds hμ,err_budget]
    with X hx hseed hl hm ha hp hd he' hb
  obtain ⟨l,h,hs⟩ := hseed
  have hr := raw_lower hx hz.le hs hroom hl hm ha
  have hU : (seedLevel X M u:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ) := by
    refine (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^((M:ℝ)*u))).trans ?_
    exact rpow_le_rpow_of_exponent_le hx.hx.le (by norm_num; exact hμ.le)
  exact apply_err hx hz.le hs (hd _ hU h hs.high) (he' _ hs.low) (he' _ hs.high)
    (main_scale hx hp hr) hb

end Chen1715.Normal
end

end ReboundNormalPack053
