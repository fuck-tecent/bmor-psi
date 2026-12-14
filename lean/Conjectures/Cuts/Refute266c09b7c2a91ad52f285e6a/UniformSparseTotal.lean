import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.SparseAbsoluteTail
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CoeffSummable

open Finset
namespace SignedRamanujan

theorem sparse_absolute_total (B : Finset ℕ) (l : ℕ)
    (hB : ∀ p∈B, p.Prime) (h2 : 2∉B) (hl : l.Prime) (hl2 : l≠2) (hlB : l∉B)
    (hs : ∑ p∈B, 1/((p:ℝ)-1)≤1) :
    let n := ∏ p∈insert 2 (insert l B),p
    (∑' q : ℕ, ‖coeff n q‖)≤68*Real.exp 1 := by
  classical
  dsimp only
  let Z := insert 2 (insert l B)
  let N := ∏ p∈Z,p
  have hZ (p : ℕ) (hp : p∈Z) : p.Prime := by
    rcases mem_insert.mp hp with rfl|hp
    · decide
    · rcases mem_insert.mp hp with rfl|hp
      · exact hl
      · exact hB p hp
  have hn : N≠0 := prod_ne_zero_iff.mpr (fun p hp => (hZ p hp).ne_zero)
  have hnorm := summable_absolute_coeff N hn
  have hts := cutoff_indic_tsum_eq_shift (F:=fun t => ‖t‖) (by simp) N 0 hnorm
  have hs₀ := hnorm.sum_add_tsum_nat_add 1
  have hzero : coeff N 0=0 := by simp [coeff]
  simp only [sum_range_one,hzero,norm_zero,zero_add] at hs₀
  change (∑' q : ℕ, ‖coeff N q‖)≤_
  rw [← hs₀]
  have he : (∑' i : ℕ, ‖coeff N (i+1)‖) =
      ∑' q : {q : ℕ // Squarefree q ∧ 0<q}, ‖coeff N q.val‖ := by simpa using hts.symm
  rw [he,infiniteAbsoluteCutoffSplit N 0 hn]
  change (∑ d∈outerDivisors N, absRest N 0 d/(d.totient:ℝ))≤_
  have hN := Nat.primeFactors_prod hZ
  change N.primeFactors=Z at hN
  let w (p : ℕ) : ℝ := 1/((p:ℝ)-1)
  have huh : (∑ S∈Z.powerset,∏ p∈S,w p)≤4*Real.exp 1 := by
    rw [← prod_one_add]
    have h2Z : 2∉insert l B := by simp [hl2.symm,h2]
    change (∏ p∈insert 2 (insert l B), (1+w p))≤_
    rw [prod_insert h2Z,prod_insert hlB]
    have hL : w l≤1 := by
      have hlr : (2:ℝ)≤l := by exact_mod_cast hl.two_le
      unfold w
      exact (div_le_iff₀ (by linarith : 0<(l:ℝ)-1)).2 (by linarith)
    have hl0 : 0≤w l := by unfold w; exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hl.one_le))
    have hw : ∀ p∈B, 0≤w p := fun p hp =>
      div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (hB p hp).one_le))
    have hprod : (∏ p∈B, (1+w p))≤Real.exp 1 := by
      rw [prod_one_add]
      exact (weighted_powerset_upper B w hw).trans (Real.exp_le_exp.mpr hs)
    have hw2 : w 2=1 := by norm_num [w]
    rw [hw2]
    have ht := mul_le_mul (show 1+w l≤2 by linarith) hprod
      (prod_nonneg fun p hp => add_nonneg zero_le_one (hw p hp)) (by norm_num)
    nlinarith only [ht]
  rw [squarefreeDivisors_powerset_sum N hn,hN]
  calc
    _ ≤ ∑ S∈Z.powerset, 17*(∏ p∈S,w p) := by
      apply sum_le_sum
      intro S hS
      let d := ∏ p∈S,p
      have hd : (1:ℝ)/(d.totient:ℝ)=∏ p∈S,w p :=
        reciprocal_totient_product_primes _ (fun p hp => hZ p ((mem_powerset.mp hS) hp))
      change absRest N 0 d/(d.totient:ℝ)≤_
      rw [← hd,mul_one_div]
      exact div_le_div_of_nonneg_right (absRest_uniform _ _ _) (Nat.cast_nonneg _)
    _ ≤ 17*(4*Real.exp 1) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left huh (by norm_num)
    _ = _ := by ring

end SignedRamanujan
