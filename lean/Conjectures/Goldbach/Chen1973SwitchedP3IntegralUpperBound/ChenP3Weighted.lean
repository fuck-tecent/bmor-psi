import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Pool
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3BV
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Budget
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.VendorMass

open Filter Finset ChenP3Count
open scoped Classical
namespace ChenP3Final

theorem residue_eq (X d:ℕ) :
    ChenG3SwitchedUpper.pairRem (poolProd X) X d = ChenP3Remainder.pairRem X d := by
  have ht : ((poolProd X).filter (fun t => Nat.ModEq d (t.1*t.2) X)) =
      (poolProd X).filter (fun t => d∣X-t.1*t.2) := by
    apply filter_congr
    intro t ht
    exact Nat.modEq_iff_dvd' (poolProd_val ht).2.le
  unfold ChenG3SwitchedUpper.pairRem ChenP3Remainder.pairRem ChenP3Remainder.count
  rw [ht,card_poolProd]
  have hc : ((poolProd X).filter (fun t => d∣X-t.1*t.2)).card =
      ((ChenP3Remainder.pool X).filter (fun t => d∣X-ChenP3Remainder.val t)).card := by
    convert! card_filter_poolProd X (fun p m => d∣X-p*m) using 1 <;> congr! 10
  rw [hc]
  unfold ChenP3Remainder.iv ChenP3Remainder.val
  ring

theorem weighted : ∃ B K : ℝ, 0 < B ∧ 0 < K ∧
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → R^2 ≤ 2*N →
      R^2 ≤ ChenMoving.finalLevel (2*N) B →
      ∑ d ∈ ChenG3SwitchedUpper.DsetSquare (2*N) R, (3:ℝ)^d.primeFactors.card *
        |ChenG3SwitchedUpper.pairRem (poolProd (2*N)) (2*N) d| ≤
        K*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^8 := by
  obtain ⟨B,C,hB,hC,hu⟩ := ChenP3Remainder.unweighted 32 (by norm_num)
  refine ⟨B,512*(1+C),hB,by positivity,?_⟩
  have dbl : Tendsto (fun N:ℕ => 2*N) atTop atTop := tendsto_atTop_atTop.mpr
    (fun b => ⟨b,fun n hn => by omega⟩)
  have hlim := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp dbl
  filter_upwards [hu,hlim.eventually_ge_atTop 1] with N hraw hL
  intro R hr hRX hRD
  let X := 2*N
  let S := ChenG3SwitchedUpper.DsetSquare X R
  let rem := ChenG3SwitchedUpper.pairRem (poolProd X) X
  have info (d : ℕ) (hd : d∈S) : 1≤d ∧ d≤R^2 ∧ d.Coprime X := by
    obtain ⟨h₁,h₂,_,h₃⟩ := ChenG3SwitchedUpper.mem_Dset_iff.mp (mem_filter.mp hd).1
    exact ⟨h₁,h₂,h₃⟩
  apply ChenP3Weight.weighted_budget S rem hr hRX hL hC.le
  · intro d hd
    obtain ⟨h₁,h₂,_⟩:=info d hd
    exact ChenP3Weight.crude h₁ (h₂.trans hRX) (fun t ht =>
      mem_Icc.mpr ⟨(poolProd_val ht).1,(poolProd_val ht).2.le⟩) poolProd_injective
  · exact ChenG3SwitchedUpper.sum_nine_pow_div_totient_le ⟨N,by dsimp [X];omega⟩
  · have hs : S ⊆ ChenP3Remainder.moduli X (ChenMoving.finalLevel X B) := by
      intro d hd
      obtain ⟨h₁,h₂,h₃⟩ := info d hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.trans hRD⟩,h₃⟩
    simp only [rem,residue_eq]
    refine (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => abs_nonneg (ChenP3Remainder.pairRem X d))).trans ?_
    have hrpow (x:ℝ) : x^(32:ℝ) = x^(32:ℕ) := Real.rpow_natCast x 32
    simpa only [hrpow] using hraw

end ChenP3Final
