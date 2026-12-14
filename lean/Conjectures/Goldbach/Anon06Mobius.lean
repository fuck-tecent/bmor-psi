import Mathlib
import Main
import New.Main
import Conjectures.Goldbach.Anon06Mobius.Mean
import Conjectures.Goldbach.Ogp03IntervalOne.Windows
import Conjectures.Goldbach.Anon03Single.AsAtypical
import Conjectures.Goldbach.Anon06Mobius.Prime
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open Finset Filter ChowlaPoolTypeI DeltaMean ASingle ASingle.Atypical ArithmeticFunction
open scoped Classical
noncomputable section
namespace DeltaTransfer

-- Use modulus one and the positive shift orientation on the typical set.
theorem bridge :
    TypicalEstimate ASingle.Typical := by
  intro η he he'
  obtain ⟨k,k',hk,_,hh⟩ := Ogp.progress he he' (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 26 by norm_num)
  refine ⟨k,hk,?_⟩
  have hb : Ogp.Bdd mob := by
    refine ⟨mob_le, by simp [mob], ?_⟩
    intro a b hab
    simp [mob, isMultiplicative_moebius.map_mul_of_coprime hab]
  filter_upwards [hh,Ogp.shift_below he he' (show (0:ℝ) < 1 by norm_num)] with H hprog hbelow
  intro X h hsize hh hd hl f h1 h2 h3
  have hlog : (h:ℝ) ≤ Real.log H ^ (1:ℝ) := by simpa using hl
  have hu := Ogp.factors hb (fun p hpr _ => by simp [mob,moebius_apply_prime hpr]) (hbelow h hh hd hlog).1
  have hv := (hprog 1 X 1 0 h le_rfl hsize hh hd hlog le_rfl
    ((Nat.cast_le.mpr hh).trans hlog) mob f hu ⟨h1,h2,h3⟩).1
  have heq : Ico 1 (1+X) = Icc 1 X := by ext n; simp; omega
  simpa [heq,Nat.mod_one,Real.rpow_ofNat] using hv

open ErdosStraus.PrimeEstimates.Mertens in
theorem mertens_upper : MertensUpper := by
  obtain ⟨C,hc,h⟩ := mertensSecond
  refine ⟨mertensSecondConstant+C,?_⟩
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1] with H hl
  let z := Real.log H ^ (1/2:ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hl (by norm_num)
  have hz2 : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have bound := (abs_le.mp (h _ hz2)).2
  rw [Real.log_exp] at bound
  have hlog : Real.log z = (1/2:ℝ) * Real.log (Real.log H) :=
    Real.log_rpow (by linarith : (0:ℝ) < Real.log H) _
  have eq : small H = primesUpTo ⌊Real.exp z⌋₊ := by
    ext p
    rw [small,mem_filter,mem_Icc,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩
  rw [eq]
  change primeReciprocalSum _ ≤ _
  linarith only [bound,hlog,div_le_self hc.le hz]

-- On the exceptional set, keep only the small prime ranges which were hit.
lemma rem_small {η : ℝ} (he : 0 < η) (he' : η < 1) {H : ℕ}
    (hH : 16 ≤ H) (hl : 1 ≤ Real.log H) (S : Finset ℕ) :
    remaining η H S ⊆ small H := by
  intro p hp
  obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,_,_,hle⟩ := ChowlaPoolTypeI.poolH_mem_bounds he he' hH (mem_range.mp (mem_sdiff.mp hj).1) hjp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,Nat.le_floor (hle.trans
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl (by linarith))))⟩,hpr⟩

lemma cover_sum (η : ℝ) (H k : ℕ) :
    (∑ n ∈ (Icc 1 H).filter (fun n => ¬ Typical η H k n), W n) ≤
    ∑ S ∈ options η H k, ∑ n ∈ (Icc 1 H).filter (fun n => ∀ p ∈ remaining η H S, ¬ p ∣ n), W n := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  have hnn (S : Finset ℕ) (_ : S ∈ options η H k) :
      0 ≤ if ∀ p ∈ remaining η H S, ¬ p ∣ n then W n else 0 := by
    split
    · exact nonneg n
    · exact le_rfl
  split
  next h =>
    let S := (range (poolB η H)).filter fun j => hitH η H j n
    have hs : S ∈ options η H k :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge h⟩
    have hv : ∀ p ∈ remaining η H S, ¬ p ∣ n := by
      intro p hp hpn
      obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact hj' (mem_filter.mpr ⟨hj,(hitH_iff_exists_poolH η H j n).mpr ⟨p,hjp,hpn⟩⟩)
    exact (ite_eq_left hv).symm.le.trans (single_le_sum hnn hs)
  · exact sum_nonneg hnn

theorem single_sift (hd : PrimeBound) {A B η : ℝ} (hB : 0 < B)
    {H : ℕ} (hl : 1 ≤ Real.log H)
    (ha : ∑ p ∈ small H, (1:ℝ) / p ≤ (1/2:ℝ) * Real.log (Real.log H) + A)
    (hb : mass H (small H) ≤ B * (Real.log H)^(1/2:ℝ))
    {P : Finset ℕ} (hP : P ⊆ small H)
    (hmass : (1/2 - 3*η/8) * Real.log (Real.log H) ≤ ∑ p ∈ P, (1:ℝ)/p) :
    ∑ n ∈ sift H P, W n ≤
      ((1+logCost) * Real.exp (8*total*A) * B) * H * Real.log H ^ (-1/2+3*total*η) := by
  have h0 := total_nn
  have h1 := logCost_nn
  have hl0 : 0 < Real.log H := by linarith
  have ht := put_all hd H P (small H \ P)
    (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).2)
  rw [sdiff_union_of_subset hP, sum_sdiff_eq_sub hP] at ht
  have he : 8*total*((∑ p ∈ small H, 1/(p:ℝ)) - ∑ p ∈ P, 1/(p:ℝ)) ≤
      8*total*A + Real.log (Real.log H) * (3*total*η) := by
    have hi : (∑ p ∈ small H, 1/(p:ℝ)) - ∑ p ∈ P, 1/(p:ℝ) ≤
        A + 3*η/8*Real.log (Real.log H) := by linarith
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*total)).trans_eq (by ring)
  refine (mean_by_mass hd hl P).trans ?_
  refine (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul (Real.exp_le_exp.mpr he) hb
    (mass_pos _ _) (Real.exp_pos _).le)) (by positivity : 0 ≤ (1+logCost) * H / Real.log H)).trans_eq ?_
  rw [Real.exp_add, ← Real.rpow_def_of_pos hl0, Real.rpow_add hl0 (-1/2) (3*total*η),
    show (-1/2:ℝ) = 1/2 - 1 by norm_num,Real.rpow_sub hl0,Real.rpow_one]
  ring

theorem from_lower (hd : PrimeBound)
    (hm : MertensUpper) (hs : Lower) : Exceptional Typical := by
  intro ε he he'
  have h0 := total_nn
  have h1 := logCost_nn
  let η := ε / (4*total+1)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η < 1 := by unfold η; rw [div_lt_iff₀ (by positivity)]; linarith
  have hηε : η/8 + (-1/2+3*total*η) ≤ -1/2 + ε := by
    have hh : η * (4*total+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,hη,mul_nonneg h0 hη.le]
  refine ⟨η,hη,hη1,?_⟩
  intro k _
  obtain ⟨A,hA⟩ := hm
  obtain ⟨B,hB,hR⟩ := rough hs
  let C := (1+logCost) * Real.exp (8*total*A) * B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  have hpool := ASingle.Atypical.pool_bounds (B := 1) hη hη1 k (ASingle.mertens_sharp (η := η/16) hη hη1 (by positivity))
  filter_upwards [hA,hR,hpool,eventually_ge_atTop 16] with H ha hr hp' h16
  obtain ⟨hl',ho,hgood⟩ := hp'
  have hl0 := zero_lt_one.trans_le hl'
  have estimate (S : Finset ℕ) (hS : S ∈ options η H k) :
      ∑ n ∈ (Icc 1 H).filter (fun n => ∀ p ∈ remaining η H S, ¬ p ∣ n), W n ≤
        C*H * (Real.log H)^(-1/2+3*total*η) := by
    obtain ⟨_,_,hlo,_⟩ := hgood 1 le_rfl (by simpa using hl') S hS
    exact single_sift hd hB hl' ha hr (rem_small hη hη1 h16 hl' S) hlo
  refine (cover_sum η H k).trans ((sum_le_sum estimate).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have card : ((options η H k).card:ℝ) ≤ Real.log H ^ (η/8) := by
    linarith [Nat.cast_nonneg (α := ℝ) (options η H k).card]
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
  rw [mul_left_comm,← Real.rpow_add hl0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl' hηε) (by positivity)

end DeltaTransfer
end

theorem Conjectures.Goldbach.Anon06Mobius : (by
  classical
  exact
    let τ := fun n : ℕ => (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24).coeff (n-1)
    let a := fun n : ℕ => (τ n : ℝ) / (n : ℝ) ^ (11/2 : ℝ)
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |∑ n ∈ Finset.Icc 1 X, (a n)^2 * (if Squarefree (n+h) then l (n+h) else 0)| ≤ C * X * Real.log X ^ (-1/2+ε)) := by
  have hd : DeltaMean.PrimeBound := DTauPack.allPrimes
  exact DeltaTransfer.reduction hd DeltaTransfer.bridge
    (DeltaTransfer.from_lower hd DeltaTransfer.mertens_upper DeltaHeight.lower)
