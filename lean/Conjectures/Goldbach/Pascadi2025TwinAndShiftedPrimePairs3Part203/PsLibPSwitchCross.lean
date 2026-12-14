import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchAdditive
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchDoubleMass
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSpectral008
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchWFour
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchDispFinal

section PsLibPSwitchDoubleFinalScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDoubleFinal
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of DoubleFinal.
section PartDoublePositive

open TwinSwitch.ETwo Finset

namespace DistributionSwitch.Double
open DistributionSwitch.Additive
noncomputable section

def positiveBlock (D C P : ℝ) (a H : ℕ) (ω : ℝ)
    (V : Finset Triple) (w : Triple → ℂ) : ℂ :=
  ∑ p ∈ V, w p * ∑ n ∈ diWindow (a*P),
    polarColumn a (positiveFreq H) (positiveFreq H) p.2.1 p.2.2 H (a*P) ω (-ω)
      positiveBand positiveBand n * skewKernel D C (level p) ↑n

end
end DistributionSwitch.Double

end PartDoublePositive

section PartDoubleClusterBase

open TwinSwitch.ETwo Finset Erdos287 Erdos287.PairPrimeMoment

namespace DistributionSwitch.Double

noncomputable section

def cluster (V : Finset Triple) (w : Triple → ℂ) (A : Triple → ℕ → ℂ) (u n : ℕ) : ℂ :=
  ∑ p ∈ V.filter (fun p => level p = u), w p * A p n

variable {V : Finset Triple} {U T : ℝ} {w : Triple → ℂ}

 
theorem cluster_card (hU : ∀ p ∈ V, level p ∈ diWindow U)
    (ht : ∀ p ∈ V, ((level p).divisors.card : ℝ) ≤ T) (u : ℕ) :
    ((V.filter (fun p => level p = u)).card : ℝ) ≤ T^2 := by
  let S := V.filter (fun p => level p = u)
  change (S.card : ℝ) ≤ T^2
  by_cases hS : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hS
    obtain ⟨hp₀V, hp₀u⟩ := mem_filter.mp hp₀
    have hu : u ∈ diWindow U := hp₀u ▸ hU p₀ hp₀V
    have hu₀ : u ≠ 0 := (show 0 < u from (mem_Icc.mp (mem_filter.mp hu).1).1).ne'
    have htu : (u.divisors.card : ℝ) ≤ T := hp₀u ▸ ht p₀ hp₀V
    have hcard : S.card ≤ (u.divisors ×ˢ u.divisors).card := by
      apply card_le_card_of_injOn (fun p : Triple => (p.1,p.2.1))
      · intro p hp
        have hpu : level p = u := (mem_filter.mp hp).2
        refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hu₀⟩,
          Nat.mem_divisors.mpr ⟨?_, hu₀⟩⟩
        · exact ⟨p.2.1*p.2.2, hpu.symm.trans (mul_assoc _ _ _)⟩
        · refine ⟨p.1*p.2.2, hpu.symm.trans ?_⟩
          unfold level
          ring
      · intro p hp q hq he
        change (p.1,p.2.1) = (q.1,q.2.1) at he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        have hp' : level p = u := (mem_filter.mp hp).2
        have hq' : level q = u := (mem_filter.mp hq).2
        have hne : p.1*p.2.1 ≠ 0 := fun h =>
          hu₀ (by simpa only [level, h, zero_mul] using hp'.symm)
        have hprod := hp'.trans hq'.symm
        unfold level at hprod
        rw [← h₁, ← h₂] at hprod
        exact Prod.ext h₁ (Prod.ext h₂ (mul_left_cancel₀ hne hprod))
    rw [card_product] at hcard
    have hcard' : (S.card : ℝ) ≤ ((u.divisors.card : ℝ))^2 := by rw [pow_two]; exact_mod_cast hcard
    exact hcard'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) htu _)
  · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    exact sq_nonneg T

 
theorem cluster_mass (A : Triple → ℕ → ℂ) (hU : ∀ p ∈ V, level p ∈ diWindow U)
    (ht : ∀ p ∈ V, ((level p).divisors.card : ℝ) ≤ T)
    (hw : ∀ p ∈ V, ‖w p‖ ≤ 1) (W : ℝ) :
    (∑ u ∈ diWindow U, ∑ n ∈ diWindow W, ‖cluster V w A u n‖^2) ≤
      T^2 * ∑ p ∈ V, ∑ n ∈ diWindow W, ‖A p n‖^2 := by
  let S (u : ℕ) := V.filter fun p => level p = u
  have hterm (u n : ℕ) : ‖cluster V w A u n‖^2 ≤ T^2 * ∑ p ∈ S u, ‖A p n‖^2 := by
    have hnorm : ‖cluster V w A u n‖ ≤ ∑ p ∈ S u, ‖A p n‖ := by
      calc
        _ ≤ ∑ p ∈ S u, ‖w p * A p n‖ := norm_sum_le _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro p hp
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hw p (mem_filter.mp hp).1)
    calc
      _ ≤ (∑ p ∈ S u, ‖A p n‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ ≤ ((S u).card : ℝ) * ∑ p ∈ S u, ‖A p n‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (cluster_card hU ht u) (by positivity)
  calc
    _ ≤ ∑ u ∈ diWindow U, ∑ n ∈ diWindow W, T^2 * ∑ p ∈ S u, ‖A p n‖^2 :=
      sum_le_sum fun u _ => sum_le_sum fun n _ => hterm u n
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ u ∈ diWindow U, ∑ p ∈ S u, ∑ n ∈ diWindow W, ‖A p n‖^2 :=
          sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := sum_fiberwise_of_maps_to (s := V) (t := diWindow U) (g := level)
          hU (fun p => ∑ n ∈ diWindow W, ‖A p n‖^2)

 
theorem cluster_skew (A : Triple → ℕ → ℂ) (hU : ∀ p ∈ V, level p ∈ diWindow U)
    (w : Triple → ℂ) (D C W : ℝ) :
    (∑ u ∈ diWindow U, ∑ n ∈ diWindow W, cluster V w A u n * skewKernel D C u (diSign false n)) =
      ∑ p ∈ V, w p * ∑ n ∈ diWindow W, A p n * skewKernel D C (level p) (n : ℤ) := by
  unfold cluster
  simp only [Finset.sum_mul, diSign, Bool.false_eq_true, ite_false]
  calc
    _ = ∑ u ∈ diWindow U, ∑ p ∈ V.filter (fun p => level p = u), ∑ n ∈ diWindow W,
        w p * A p n * skewKernel D C u (n : ℤ) := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u ∈ diWindow U, ∑ p ∈ V.filter (fun p => level p = u),
        w p * ∑ n ∈ diWindow W, A p n * skewKernel D C (level p) (n : ℤ) := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2, Finset.mul_sum]
      simp only [mul_assoc]
    _ = _ := sum_fiberwise_of_maps_to (s := V) (t := diWindow U) (g := level)
      hU (fun p => w p * ∑ n ∈ diWindow W, A p n * skewKernel D C (level p) (n : ℤ))

end

end DistributionSwitch.Double

end PartDoubleClusterBase

section PartDoublePairs

open Erdos287 Erdos287.ClassicalDI Erdos287.PairPrimeMoment
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open TwinSwitch.ETwo Finset

namespace DistributionSwitch.Double

noncomputable section

variable {U W R T E : ℝ} {V : Finset Triple}

def unitPair {u : ℕ} (hu : u ∈ diWindow U) : coprimeDyadicPairs U 1 :=
  ⟨⟨(u,1),mem_product.mpr ⟨hu,one_mem_di⟩⟩,
    (mem_coprimeDyadicPairs _).mpr (Nat.coprime_one_right u)⟩

def pairAt (hU : ∀ p ∈ V, level p ∈ diWindow U) (p : V) : coprimeDyadicPairs U 1 :=
  unitPair (hU p.val p.property)

theorem pairAt_level (hU : ∀ p ∈ V, level p ∈ diWindow U) (p : V) :
    (pairAt hU p).val.val.1*(pairAt hU p).val.val.2 = level p.val :=
  Nat.mul_one _

theorem pairAt_eq_iff (hU : ∀ p ∈ V, level p ∈ diWindow U) (p : V)
    (q : coprimeDyadicPairs U 1) :
    pairAt hU p = q ↔ level p.val = q.val.val.1 ∧ q.val.val.2 = 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨hu,hv⟩
    exact Subtype.ext (Subtype.ext (Prod.ext hu hv.symm))

def pairFibre (hU : ∀ p ∈ V, level p ∈ diWindow U) (q : coprimeDyadicPairs U 1) : Finset V :=
  V.attach.filter fun p => pairAt hU p = q

theorem pairFibre_card (hU : ∀ p ∈ V, level p ∈ diWindow U) (q : coprimeDyadicPairs U 1) :
    (pairFibre hU q).card ≤ (V.filter fun p => level p = q.val.val.1).card := by
  apply card_le_card_of_injOn (fun p : V => p.val)
  · intro p hp
    exact mem_filter.mpr ⟨p.property,((pairAt_eq_iff hU p q).mp (mem_filter.mp hp).2).1⟩
  · exact fun _ _ _ _ h => Subtype.ext h

theorem pairFibre_sum (hU : ∀ p ∈ V, level p ∈ diWindow U) (q : coprimeDyadicPairs U 1)
    (w : Triple → ℂ) (A : Triple → ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ pairFibre hU q, w p.val*A p.val n) =
      if q.val.val.2 = 1 then ∑ p ∈ V.filter (fun p => level p = q.val.val.1), w p*A p n
      else 0 := by
  rw [pairFibre,sum_filter]
  simp_rw [pairAt_eq_iff hU]
  by_cases hv : q.val.val.2 = 1
  · simp only [hv,and_true,ite_true,sum_filter]
    exact sum_attach V (fun p => if level p = q.val.val.1 then w p*A p n else 0)
  · simp [hv]

theorem aggregate_weighted {w : Triple → ℂ} (A : Triple → ℕ → ℂ)
    (F : coprimeDyadicPairs U 1 → ℕ → ℂ)
    (hR : 0 < R) (hU : ∀ p ∈ V, level p ∈ diWindow U)
    (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (ht : ∀ q, ((pairFibre hU q).card:ℝ) ≤ T^2)
    (hF : ∀ q n, F q n = ∑ p ∈ pairFibre hU q, w p.val*A p.val n)
    (hA : ∀ (C P Y : ℝ) (ξ : ℂ),
      (∑ p ∈ V.attach, rightMass W R
        (typeISecondCBColumn C P W Y (fun _ => A p.val) ξ) (pairAt hU p)) ≤
        MellinBudget.distributionTwistCost ξ^2 * E) :
    WeightedColumn W R (T^2*E) F := by
  intro C P Y ξ
  let M := fun p : V => rightMass W R
    (typeISecondCBColumn C P W Y (fun _ => A p.val) ξ) (pairAt hU p)
  have hp (q : coprimeDyadicPairs U 1) :
      rightMass W R (typeISecondCBColumn C P W Y F ξ) q ≤
        T^2*∑ p ∈ pairFibre hU q, M p := by
    rw [twisted_rightMass_congr (D := fun _ n => ∑ p ∈ pairFibre hU q, w p.val*A p.val n)
      q (hF q) C P Y ξ]
    apply le_trans (rightMass_cauchy hR q (pairFibre hU q) (fun p => w p.val)
      (fun p => A p.val) (fun p _ => hw p.val p.property) C P W Y ξ)
    apply mul_le_mul (ht q) _ (sum_nonneg fun _ _ => rightMass_nonneg hR.le _ _ _)
      (sq_nonneg _)
    refine le_of_eq (sum_congr rfl fun p hi => ?_)
    unfold M
    rw [(mem_filter.mp hi).2]
  apply le_trans (sum_le_sum fun q _ => hp q)
  have hf : (∑ q : coprimeDyadicPairs U 1, ∑ p ∈ pairFibre hU q, M p) =
      ∑ p ∈ V.attach, M p :=
    sum_fiberwise_of_maps_to (g:=pairAt hU) (t:=univ) (fun _ _ => mem_univ _) M
  rw [← mul_sum,hf,mul_left_comm (MellinBudget.distributionTwistCost ξ ^ 2)]
  exact mul_le_mul_of_nonneg_left (hA C P Y ξ) (sq_nonneg _)

end
end DistributionSwitch.Double

end PartDoublePairs

section PartDoubleCluster

open Erdos287 Erdos287.ClassicalDI Erdos287.PairPrimeMoment
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open TwinSwitch.ETwo Finset

namespace DistributionSwitch.Double
open DistributionSwitch.Additive
noncomputable section

variable {U G L H P D T Y α β A B E : ℝ} {a : ℕ} {V : Finset Triple}
  {s t : Finset ℤ} {φ ψ : ℝ → ℂ}

theorem Params.tau_level (b : Params a G L H P D T V)
    (p : Triple) (hp : p ∈ V) : ((level p).divisors.card:ℝ) ≤ T := by
  apply b.tau_right hp (d:=1) (by simpa using b.d_one)
  have h := b.box p hp
  have hL := b.long
  have hg : 0 < (p.1 : ℝ) := b.g_pos.trans_le h.g₁
  have hg₁ : 1 ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.cast_pos.mp hg)
  simp only [level, mul_one,Nat.cast_mul]
  calc
    _ ≤ (p.1:ℝ)*(4*L)*(4*L) := by gcongr; exact h.u₂; exact h.v₂
    _ = 16*(p.1:ℝ)*L^2 := by ring
    _ ≤ 512*(p.1:ℝ)^2*L^4 := by
      have hp' : (p.1:ℝ) ≤ (p.1:ℝ)^2 := by nlinarith
      have hL' : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
      exact mul_le_mul (mul_le_mul (by norm_num) hp' hg.le (by norm_num)) hL'
        (by positivity) (by positivity)

private theorem cluster_bound (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (w : Triple → ℂ)
    (hU : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (X : Triple → ℕ → ℂ)
    (hMass : (∑ p ∈ V, ∑ n ∈ diWindow (a*P), ‖X p n‖^2) ≤ E)
    (hColumn : ∀ (C P' Y' : ℝ) (ξ : ℂ), (∑ p ∈ V.attach, rightMass (a*P) Y
      (typeISecondCBColumn C P' (a*P) Y' (fun _ => X p.val) ξ) (pairAt hU p)) ≤
        MellinBudget.distributionTwistCost ξ^2 * E) :
    WeightedBlock U 1 (a*P) Y (T^2*E) false (unitColumn (cluster V w X)) ∧
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
      (sharedShortSignedWindow false (a*P))
      (fun u v n => unitColumn (cluster V w X) u v n) ≤ T^2*E := by
  constructor
  · apply aggregate_weighted X _ (zero_lt_one.trans_le hY) hU hw _ _ hColumn
    · intro q
      exact (Nat.cast_le.mpr (pairFibre_card hU q)).trans (cluster_card hU b.tau_level _)
    · intro q n
      rw [pairFibre_sum]
      change unitColumn (cluster V w X) q.val.val.1 q.val.val.2 (n:ℤ) = _
      simp only [unitColumn,Int.natAbs_natCast,cluster]
  · rw [unit_mass]
    exact (cluster_mass X hU b.tau_level hw _).trans
      (mul_le_mul_of_nonneg_left hMass (sq_nonneg _))

theorem cluster_single (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : (a:ℝ)*Y ≤ G*L)
    (w : Triple → ℂ) (hU : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    let X := fun p : Triple => polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ
    let E := columnBudget G L H P D A B T Y
    WeightedBlock U 1 (a*P) Y (T^2*E) false (unitColumn (cluster V w X)) ∧
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
      (sharedShortSignedWindow false (a*P))
      (fun u v n => unitColumn (cluster V w X) u v n) ≤ T^2*E := by
  exact cluster_bound b hY w hU hw _
    ((ordinary_bound α β b hφ.cap hφ.radius hψ.radius hbφ hbψ hzero).trans
      (ordinary_le_column b hA hY))
    (polar_single b hY hy (pairAt hU) (pairAt_level hU) hA hφ hψ hbφ hbψ hzero)

theorem cluster_double (b : Params a G L H P D T V)
    (hY : 1 ≤ Y) (hy : Y ≤ G*L) (hHL : H ≤ 8*L) (hPL : L ≤ P)
    (w : Triple → ℂ) (hU : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hA : 1 ≤ A) (hφ : ShortWeight s H α A B φ) (hψ : ShortWeight t H β A B ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h/H)‖ ≤ B) (hbψ : ∀ k ∈ t, ‖ψ (k/H)‖ ≤ B)
    (hzero : ψ 0 = 0) :
    let X := fun p : Triple => polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ
    let E := columnBudget G L H P D A B T Y*(1+a/H)
    WeightedBlock U 1 (a*P) Y (T^2*E) false (unitColumn (cluster V w X)) ∧
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
      (sharedShortSignedWindow false (a*P))
      (fun u v n => unitColumn (cluster V w X) u v n) ≤ T^2*E := by
  have hH := b.short
  have hm := (ordinary_bound α β b hφ.cap hφ.radius hψ.radius hbφ hbψ hzero).trans
    (ordinary_le_column b hA hY)
  have hnn := (sum_nonneg (s:=V) fun p _ =>
    sum_nonneg (s:=frequencyWindow (a*P)) fun n _ => sq_nonneg
      ‖polarColumn a s t p.2.1 p.2.2 H (a*P) α β φ ψ n‖).trans hm
  exact cluster_bound b hY w hU hw _
    (hm.trans (le_mul_of_one_le_right hnn (le_add_of_nonneg_right (by positivity))))
    (polar_double b hY hy hHL hPL (pairAt hU) (pairAt_level hU) hA hφ hψ hbφ hbψ hzero)

end
end DistributionSwitch.Double

end PartDoubleCluster

section PartDoublePhysical

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.PairPrimeMoment
open TwinSwitch.ETwo Finset

namespace DistributionSwitch.Double
open DistributionSwitch.Additive
noncomputable section

 
theorem positive_bound {x U B S G L P D A T R Y Z : ℝ}
    {a H : ℕ} {ω : ℝ} {V : Finset Triple} {w : Triple → ℂ}
    (b : Params a G L H P D T V)
    (hV : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hA : 1 ≤ A) (hω : |ω| * (H:ℝ) ≤ A)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hW : 1 ≤ (a:ℝ)*P) (hWU : (a:ℝ)*P ≤ U)
    (hUx : U ≤ x) (hCx : B * S ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ spectralLoss ≤ B)
    (hUlarge : 15 * x ^ spectralLoss * S ≤ U)
    (hR : 1 ≤ R) (hY : 0 < Y) (hYheight : Y * U ≤ (a:ℝ)*P * R)
    (hcase : ((a:ℝ)*R ≤ G*L ∧ Z = 1) ∨
        (R ≤ G*L ∧ (H:ℝ) ≤ 8*L ∧ L ≤ P ∧ Z = 1+a/(H:ℝ))) :
    ‖positiveBlock B (B*S) P a H ω V w‖^2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        skewKSq U 1 (a*P) (B*S) B (B*S / Real.sqrt Y) *
        (T^2*(columnBudget G L H P D A positiveBudget T R * Z)) := by
  let X := fun p : Triple => polarColumn a (positiveFreq H) (positiveFreq H)
    p.2.1 p.2.2 H (a*P) ω (-ω) positiveBand positiveBand
  let E := T^2*(columnBudget G L H P D A positiveBudget T R * Z)
  obtain ⟨hφ,hψ⟩ := positiveBand_shorts (by exact_mod_cast b.short : 1 ≤ H) hω
  have hcluster : WeightedBlock U 1 (a*P) R E false (unitColumn (cluster V w X)) ∧
      DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
        (sharedShortSignedWindow false (a*P))
        (fun u v n => unitColumn (cluster V w X) u v n) ≤ E := by
    unfold E
    rcases hcase with ⟨hy,hz⟩ | ⟨hy,hHL,hPL,hz⟩
    · rw [hz,mul_one]
      exact cluster_single b hR hy w hV hw hA hφ hψ
        (fun _ _ => positiveBand_size _) (fun _ _ => positiveBand_size _) positiveBand_zero
    · rw [hz]
      exact cluster_double b hR hy hHL hPL w hV hw hA hφ hψ
        (fun _ _ => positiveBand_size _) (fun _ _ => positiveBand_size _) positiveBand_zero
  have hh := physical_skew_block_single hx hU hB hS hW hWU hUx hCx hBlarge hUlarge
    (zero_lt_one.trans_le hR) hY hYheight false (unitColumn (cluster V w X)) hcluster.2 hcluster.1
  rw [unit_block (zero_lt_one.trans_le hB),cluster_skew X hV] at hh
  exact hh

end
end DistributionSwitch.Double

end PartDoublePhysical

section PartDoubleAbsorb

open Filter TwinSwitch.Disp Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

namespace DistributionSwitch.Double
open DistributionSwitch.Additive
noncomputable section

def absorbConstant : ℝ :=
  12*(2^2*(64*columnCost positiveBudget*17^6))*Threshold.spectralConstant

theorem absorbConstant_nonneg : 0 ≤ absorbConstant := by
  have hc := columnCost_one positiveBudget
  have ht := Threshold.spectralConstant_pos
  unfold absorbConstant
  positivity

theorem eventually_absorb_log {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ Z : ℝ, 1 ≤ Z → Z ≤ x →
      absorbConstant*(1+Real.log (2*Z)+Real.log (x^2)) ≤ x^(3*η) := by
  have hh := eventually_power_log_le (5*absorbConstant) 1 0
    (by positivity : 0 < 3*η)
  filter_upwards [eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℝ),hh]
    with x hx hx2 hp Z hZ hZx
  have hx0 : 0 < x := by linarith
  rw [neg_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_neg hx0.le,← div_eq_mul_inv,
    div_le_one (by positivity)] at hp
  have hlog : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
  have hh' : Real.log (2*Z) ≤ Real.log (x^2) := by
    apply Real.log_le_log (by positivity)
    rw [sq]
    exact mul_le_mul hx2 hZx (by positivity) hx0.le
  calc
    _ ≤ absorbConstant*(5*Real.log x) := by
      apply mul_le_mul_of_nonneg_left _ absorbConstant_nonneg
      rw [Real.log_pow] at hh' ⊢
      norm_num at hh' ⊢
      linarith
    _ = _ := (by ring : absorbConstant*(5*Real.log x) = 5*absorbConstant*Real.log x)
    _ ≤ _ := hp

theorem pay_sqrt {x margin t G L : ℝ}
    (hx : 1 ≤ x) (hm : 0 < margin) (ht : 1 ≤ t)
    (htx : t ≤ x^(2*(margin/10000))) (hGL : 1 ≤ G*L)
    (hlog : absorbConstant*(1+Real.log (2*(G*L))+Real.log (x^2)) ≤ x^(3*(margin/10000))) :
    Real.sqrt (12*(2^2*positiveCost t G L (x^2) (12*dispY x margin) (x^(margin/10000)))*
        Threshold.spectralConstant) ≤ x^(306*(margin/10000)) := by
  have hx0 := zero_lt_one.trans_le hx
  let η := margin/10000
  have hd : 1 ≤ dispY x margin := Real.one_le_rpow hx (by positivity)
  have hA : 12*dispY x margin + 5 ≤ 17*x^(margin/100) := by
    unfold dispY at *
    linarith only [hd]
  have hln : 0 ≤ 1+Real.log (2*(G*L))+Real.log (x^2) := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
      (Real.log_nonneg (one_le_pow₀ hx))
  have hconst := columnCost_one positiveBudget
  have hc := Threshold.spectralConstant_pos
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold positiveCost
  calc
    _ ≤ 12 * (2^2 * (64*t*columnCost positiveBudget*(x^η)^7*
        (1+Real.log (2*(G*L))+Real.log (x^2))*(17*x^(margin/100))^6)) *
        Threshold.spectralConstant := by
      dsimp only [η]
      gcongr
    _ = (absorbConstant*(1+Real.log (2*(G*L))+Real.log (x^2))) *
        t * (x^η)^7 * (x^(margin/100))^6 := by unfold absorbConstant; ring
    _ ≤ x^(3*η) * x^(2*η) * (x^η)^7 * (x^(margin/100))^6 := by
      dsimp only [η]
      gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_mul_natCast hx0.le,
        ← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,← Real.rpow_add hx0,
        ← Real.rpow_add hx0]
      congr 1
      dsimp only [η]
      push_cast
      ring

theorem exponent_total {margin : ℝ} (hm : 1/10^12 ≤ margin) :
    306*(margin/10000) + ((30*IntervalMean.d + 10*DITail.omega) +
      (14*(margin/10000) - (17*margin/20)/2))/2 ≤ -(margin*15/100) := by
  unfold IntervalMean.d DITail.omega
  linarith

end
end DistributionSwitch.Double

end PartDoubleAbsorb

section PartDoubleSelect

namespace DistributionSwitch.Double
open DistributionSwitch.Additive
noncomputable section

variable {G L P D T U F : ℝ} {a H : ℕ} {V : Finset Triple}

 
structure Chosen (a H : ℕ) (G L U F P R Y₀ Z : ℝ) : Prop where
  rmin : 1 ≤ R
  rmax : R ≤ G*L
  zmin : 1 ≤ Z
  zmax : Z ≤ 1 + (a:ℝ)/H
  ypos : 0 < Y₀
  height : Y₀/2*U ≤ (a:ℝ)*P*R
  branch : ((a:ℝ)*R ≤ G*L ∧ Z = 1) ∨
        (R ≤ G*L ∧ (H:ℝ) ≤ 8*L ∧ L ≤ P ∧ Z = 1+a/(H:ℝ))
  gain : (P ≤ L ∧ P ≤ Y₀*L) ∨ (F*L ≤ G*L ∧ P ≤ Y₀*L) ∨ F*P ≤ Y₀*L

theorem choose_spectral (b : Params a G L H P D T V) (hF : 1 ≤ F) (ha : F ≤ (a:ℝ))
    (hU : U ≤ 2*(G*L*L)) :
    ∃ R Y₀ Z : ℝ, Chosen a H G L U F P R Y₀ Z := by
  have hL := b.long
  have hG := b.g_pos
  have hP := b.p_pos
  have hH := b.short
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr b.a_pos
  have har := b.a_one
  have hR : 1 ≤ G*L/a := (le_div_iff₀ ha').mpr (by linarith [b.a_small])
  have hRc : G*L/a ≤ G*L := div_le_self (by positivity) har
  by_cases hs : P ≤ L ∨ F ≤ G
  · have hheight : P/L/2*U ≤ a*P*(G*L/a) := by
      calc
        _ ≤ P/L/2*(2*(G*L*L)) := by gcongr
        _ = _ := by field_simp
    have hgain : P ≤ P/L*L := (div_mul_cancel₀ P (by positivity : L ≠ 0)).symm.le
    refine ⟨G*L/a,P/L,1,hR,hRc,le_rfl,le_add_of_nonneg_right (by positivity),
      by positivity,hheight,Or.inl ⟨(mul_div_cancel₀ _ ha'.ne').le,rfl⟩,?_⟩
    exact hs.elim (fun h => Or.inl ⟨h,hgain⟩)
      (fun h => Or.inr (Or.inl ⟨mul_le_mul_of_nonneg_right h (by positivity),hgain⟩))
  · have hgt : G < F := lt_of_not_ge (fun h => hs (Or.inr h))
    have hHL : (H:ℝ) ≤ L := by
      apply le_of_mul_le_mul_left _ hG
      exact (mul_le_mul_of_nonneg_right (hgt.le.trans ha) (Nat.cast_nonneg _)).trans b.height
    have hPL : L ≤ P := le_of_not_ge (fun h => hs (Or.inl h))
    have hheight : F*P/L/2*U ≤ a*P*(G*L) := by
      calc
        _ ≤ F*P/L/2*(2*(G*L*L)) := by gcongr
        _ = F*P*(G*L) := by field_simp
        _ ≤ _ := by gcongr
    refine ⟨G*L,F*P/L,1+(a:ℝ)/H,hR.trans hRc,le_rfl,le_add_of_nonneg_right (by positivity),
      le_rfl,by positivity,hheight,Or.inr ⟨le_rfl,by linarith,hPL,rfl⟩,Or.inr (Or.inr ?_)⟩
    exact (div_mul_cancel₀ _ (by positivity : L ≠ 0)).symm.le

end
end DistributionSwitch.Double

end PartDoubleSelect

section PartDoubleSelected

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open TwinSwitch.ETwo Finset

namespace DistributionSwitch.Double
noncomputable section

 
theorem positive_selected {x U B S S' G L P D A T F F₀ H₀ t δ η : ℝ}
    {a H : ℕ} {ω : ℝ} {V : Finset Triple} {w : Triple → ℂ}
    (b : Params a (t*G) L H P D T V)
    (hV : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hA : 1 ≤ A) (hω : |ω| * (H:ℝ) ≤ A)
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hB : 1 ≤ B) (hS' : 1 ≤ S') (hCS : S' ≤ t*S)
    (hW : 1 ≤ (a:ℝ)*P) (hWU : (a:ℝ)*P ≤ U) (hW₀ : (a:ℝ)*P ≤ (t*S)*L)
    (hUx : U ≤ x) (hCx : B*S' ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ spectralLoss ≤ B)
    (hUlarge : 15 * x ^ spectralLoss * S' ≤ U)
    (hUcap : U ≤ 2*((t*S)*L))
    (hF : 1 ≤ F) (hFtop : F ≤ F₀) (hG : 1 ≤ G)
    (ha : F ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ 4*t*F)
    (hH₀ : 16*(H:ℝ) ≤ H₀) (hF₀ : F₀ ≤ H₀)
    (hS : 1 ≤ S) (hGL : G*L = S) (hFS : F₀*H₀ ≤ S)
    (ht : 1 ≤ t) (htx : t ≤ x^(2*η)) (hηδ : η ≤ δ/2)
    (hpressure : F₀*H₀*Real.sqrt S/B ≤ x^(-δ/2)) :
    F * ‖positiveBlock B (B*S') P a H ω V w‖ ≤
      Real.sqrt (12*(2^2*positiveCost t (t*G) L D A T)*Threshold.spectralConstant) *
        (B^2*S^3) * x^(((30*IntervalMean.d + 10*DITail.omega) + (14*η-δ/2))/2) := by
  have hGL' : (t*G)*L = t*S := by rw [mul_assoc,hGL]
  obtain ⟨R,Y₀,Z,h⟩ := choose_spectral (U:=U) b hF ha (by rw [hGL']; exact hUcap)
  have hheight := h.height
  have hY : 0 < Y₀/2 := half_pos h.ypos
  have hphys := positive_bound b hV hw hA hω hx hU hB hS' hW hWU hUx hCx
    hBlarge hUlarge h.rmin hY hheight h.branch
  obtain ⟨hE,hpay⟩ := positive_payment b ht hF hA ha' h.rmin h.rmax h.zmin h.zmax
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hH := b.short
  have hK := positiveCost_nonneg ht (show 1 ≤ (t*G)*L by
    rw [hGL']; exact one_le_mul_of_one_le_of_one_le ht hS) b.d_one hA b.t_one
  have hgain := h.gain
  rw [hGL'] at hgain
  exact wFour_scaled_fixed_norm hx1 (zero_lt_one.trans_le hB) (by positivity)
    (mul_le_mul_of_nonneg_left hCS (by positivity)) hF hFtop hG (by positivity) hH₀ hF₀
    b.long hS hGL hFS ht htx hηδ hpressure b.p_pos.le b.width (zero_le_one.trans hW)
    hW₀ hY h.ypos hE hK (zero_lt_one.trans hU).le (by norm_num : (1:ℝ) ≤ 2)
    hUcap (by linarith [h.ypos]) hpay hgain (norm_nonneg _) hphys

end
end DistributionSwitch.Double

end PartDoubleSelected

section PartDoubleReady

open Filter TwinSwitch.Disp Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

namespace DistributionSwitch.Double
open DistributionSwitch.Additive
noncomputable section

structure Ready (x margin : ℝ) : Prop where
  margin_le : 1/10^12 ≤ margin
  large : 10^8 ≤ x
  threshold : (ClassicalDI.M0 : ℝ)^(1/4:ℝ) ≤ x
  divisor : ∀ n : ℕ, (n:ℝ) ≤ x^(12:ℕ) → (n.divisors.card:ℝ) ≤ x^(margin/10000)
  log : ∀ Z : ℝ, 1 ≤ Z → Z ≤ x →
    absorbConstant*(1+Real.log (2*Z)+Real.log (x^2)) ≤ x^(3*(margin/10000))

theorem eventually_ready {margin : ℝ} (hm : 1/10^12 ≤ margin) :
    ∀ᶠ x : ℝ in atTop, Ready x margin := by
  have hη : 0 < margin/10000 := by linarith
  filter_upwards [eventually_ge_atTop ((10:ℝ)^8),
    eventually_ge_atTop ((ClassicalDI.M0:ℝ)^(1/4:ℝ)),eventual_tau hη,
    eventually_absorb_log hη] with x hx h₀ hd hl
  exact ⟨hm,hx,h₀,hd,hl⟩

variable {x margin B G L S t : ℝ}

theorem Ready.pay {z : ℂ} {F : ℝ}
    (b : Ready x margin) (ht : 1 ≤ t) (htx : t ≤ x^(2*(margin/10000)))
    (hS : 1 ≤ S) (hGL : G*L = S) (htS : t*S ≤ x)
    (he : F*‖z‖ ≤
      Real.sqrt (12*(2^2*positiveCost t (t*G) L (x^2) (12*dispY x margin)
        (x^(margin/10000)))*Threshold.spectralConstant) *
        (B^2*S^3) * x^(((30*IntervalMean.d + 10*DITail.omega) +
          (14*(margin/10000)-(17*margin/20)/2))/2)) :
    F*‖z‖ ≤ (B^2*S^3)*x^(-(margin*15/100)) := by
  have hx : 1 ≤ x := by linarith [b.large]
  have hm : 0 < margin := by linarith [b.margin_le]
  have hGL' : t*G*L = t*S := by rw [mul_assoc,hGL]
  have hmin : 1 ≤ t*G*L := hGL'.symm ▸ one_le_mul_of_one_le_of_one_le ht hS
  have hq := pay_sqrt hx hm ht htx hmin (b.log _ hmin (hGL'.trans_le htS))
  apply he.trans
  calc
    _ ≤ x^(306*(margin/10000)) * (B^2*S^3) *
        x^(((30*IntervalMean.d+10*DITail.omega)+(14*(margin/10000)-(17*margin/20)/2))/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_comm _ (B^2*S^3),mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hx)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (exponent_total b.margin_le)) (by positivity)

theorem frequency_bounds {a H : ℕ} {F F₀ P H₀ : ℝ} (ht : 1 ≤ t) (hL : 1 ≤ L)
    (_hP : 0 < P) (hPH : P ≤ 16*(H:ℝ)*L) (hF : 1 ≤ F) (hFtop : F ≤ F₀)
    (ha : (a:ℝ) ≤ 4*t*F) (hH : 16*(H:ℝ) ≤ H₀) (hF₀ : F₀ ≤ H₀)
    (hFS : 128*F₀*H₀ ≤ S) :
    8*(a:ℝ) ≤ t*S ∧ (a:ℝ)*H ≤ t*S ∧ (a:ℝ)*P ≤ t*S*L/2 := by
  have hf : 1 ≤ F₀ := hF.trans hFtop
  have hh : 1 ≤ H₀ := hf.trans hF₀
  have ht' := zero_le_one.trans ht
  have hsf := mul_le_mul_of_nonneg_left hFS ht'
  have htop : (a:ℝ) ≤ 4*t*F₀ := ha.trans (by gcongr)
  have hbase : (a:ℝ)*(16*H) ≤ t*S/2 := by
    apply le_trans (mul_le_mul htop hH (by positivity) (by positivity))
    linarith only [hsf, show 0 ≤ t*F₀*H₀ by positivity]
  refine ⟨?_,?_,?_⟩
  · have hle := le_mul_of_one_le_right (by positivity : 0 ≤ t*F₀) hh
    linarith only [htop, hle, hsf,show 0 ≤ t*F₀ by positivity]
  · linarith only [hbase,show 0 ≤ (a:ℝ)*H by positivity]
  · calc
      _ ≤ (a:ℝ)*(16*H*L) := mul_le_mul_of_nonneg_left hPH (Nat.cast_nonneg _)
      _ = (a:ℝ)*(16*H)*L := by ring
      _ ≤ (t*S/2)*L := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = _ := by ring

end
end DistributionSwitch.Double

end PartDoubleReady

section PartDoubleFinal

open TwinSwitch.ETwo TwinSwitch.Disp Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

namespace DistributionSwitch.Double
noncomputable section

 
theorem positive_final {x margin U B S S' G L P F F₀ H₀ t : ℝ}
    {a H : ℕ} {ω : ℝ} {V : Finset Triple} {w : Triple → ℂ}
    (b : Ready x margin)
    (hbox : ∀ p ∈ V, TripleBox (t*G) L p)
    (hcop : ∀ p ∈ V, p.2.1.Coprime p.2.2)
    (hV : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hω : |ω| * (H:ℝ) ≤ 12*dispY x margin)
    (hU : 1 < U) (hB : 1 ≤ B) (hS' : 1 ≤ S') (hCS : S' ≤ t*S)
    (hW : 1 ≤ (a:ℝ)*P)
    (hUx : U ≤ x) (hCx : B*S' ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ spectralLoss ≤ B)
    (hUlarge : 15 * x ^ spectralLoss * S' ≤ U)
    (hUlo : t*S*L/2 ≤ U) (hUcap : U ≤ 2*(t*S*L))
    (hF : 1 ≤ F) (hFtop : F ≤ F₀) (hG : 1 ≤ G) (hL : 1 ≤ L)
    (ha : F ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ 4*t*F)
    (hH : 1 ≤ H) (hH₀ : 16*(H:ℝ) ≤ H₀) (hF₀ : F₀ ≤ H₀)
    (hS : 1 ≤ S) (hGL : G*L = S) (hFS : 128*F₀*H₀ ≤ S)
    (ht : 1 ≤ t) (htx : t ≤ x^(2*(margin/10000))) (htS : t*S ≤ x)
    (hP : 0 < P) (hPH : P ≤ 16*(H:ℝ)*L)
    (hpressure : F₀*H₀*Real.sqrt S/B ≤ x^(-17*margin/40)) :
    F * ‖positiveBlock B (B*S') P a H ω V w‖ ≤ (B^2*S^3)*x^(-(margin*15/100)) := by
  have hm : 0 < margin := by linarith [b.margin_le]
  have hx : 1 ≤ x := by linarith [b.large]
  obtain ⟨hsmall,hheight,hW₀⟩ := frequency_bounds ht hL hP hPH hF hFtop ha' hH₀ hF₀ hFS
  have hWU := hW₀.trans hUlo
  have hW₀' : (a:ℝ)*P ≤ t*S*L := hW₀.trans (half_le_self (by positivity))
  have hh : (t*G)*L = t*S := by rw [mul_assoc,hGL]
  have hLx : L ≤ x := by
    have htG := one_le_mul_of_one_le_of_one_le ht hG
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ L) htG).trans (hh.trans_le htS)
  have hbp := params_of_box b.large (by positivity : 0 < margin/10000)
    (Nat.cast_pos.mp ((zero_lt_one.trans_le hF).trans_le ha)) (by positivity : 0 < t*G) hL
    (by exact_mod_cast hH : (1:ℝ) ≤ H) hP (hh.trans_le htS) hLx (hWU.trans hUx)
    (hsmall.trans_eq hh.symm) (hheight.trans_eq hh.symm) hPH b.divisor hbox hcop
  have hY : 1 ≤ dispY x margin := Real.one_le_rpow hx (by positivity)
  have hA : 1 ≤ 12*dispY x margin := by linarith
  have hFS' : F₀*H₀ ≤ S := by
    have hf := hF.trans hFtop
    have hh' := hf.trans hF₀
    linarith [show 0 ≤ F₀*H₀ by positivity]
  apply b.pay ht htx hS hGL htS
  exact positive_selected hbp hV hw hA hω b.threshold hU hB hS' hCS hW hWU hW₀'
    hUx hCx hBlarge hUlarge hUcap hF hFtop hG ha ha' hH₀ hF₀ hS hGL hFS' ht htx
    (by linarith : margin/10000 ≤ (17*margin/20)/2)
    (by rwa [show -(17*margin/20)/2 = -17*margin/40 by ring])

end
end DistributionSwitch.Double

end PartDoubleFinal

end PsLibPSwitchDoubleFinalScope

section PsLibPSwitchCrossScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchCross
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of Cross.
section PartCrossPhase

open Finset SwitchSqrt
open TwinSwitch.ETwo (phaseInv phaseInv_scale spectralWeight)
open scoped Classical ComplexConjugate
namespace DistributionSwitch.Cross
open Double DistributionSwitch.Additive

noncomputable section

 
def encode (t : ℕ) (s : ℕ × ℕ) : Triple :=
  (t * s.1.gcd s.2, s.1 / s.1.gcd s.2, s.2 / s.1.gcd s.2)

def restore (t : ℕ) (p : Triple) : ℕ × ℕ :=
  (p.1 / t * p.2.1, p.1 / t * p.2.2)

theorem restore_encode {t : ℕ} (ht : 0 < t) (s : ℕ × ℕ) :
    restore t (encode t s) = s := by
  simp only [encode,restore,Nat.mul_div_cancel_left _ ht,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    Prod.mk.eta]

theorem encode_injective {t : ℕ} (ht : 0 < t) : Function.Injective (encode t) :=
  (Function.LeftInverse.injective (g := restore t) (restore_encode ht))

theorem encode_coprime (t : ℕ) {s : ℕ × ℕ} (hs : 0 < s.1) :
    (encode t s).2.1.Coprime (encode t s).2.2 :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s.2 hs)

theorem encode_level (t : ℕ) (s : ℕ × ℕ) :
    level (encode t s) = t * s.1 * (encode t s).2.2 ∧
    level (encode t s) = t * s.2 * (encode t s).2.1 := by
  simp only [encode,level]
  constructor
  · rw [mul_assoc t, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  · rw [mul_right_comm _ (s.1 / _) _, mul_assoc t, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem encode_gcd (t : ℕ) (s : ℕ × ℕ) (h k : ℤ) :
    (s.1.gcd s.2 : ℤ) * step (encode t s).2.1 (encode t s).2.2 h k =
    h * (s.1 : ℤ) - k * (s.2 : ℤ) := by
  simp only [encode,step,mul_sub,← mul_assoc,← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  ring

theorem encode_coprime_iff (t b c : ℕ) (s : ℕ × ℕ) :
    (b * level (encode t s)).Coprime c ↔
    t.Coprime c ∧ b.Coprime c ∧ s.2.Coprime c ∧ s.1.Coprime c := by
  rw [(encode_level t s).1]
  simp only [Nat.coprime_mul_iff_left]
  have he : (encode t s).2.2 ∣ s.2 :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  refine ⟨fun h => ⟨h.2.1.1, h.1, ?_, h.2.1.2⟩,
    fun h => ⟨h.2.1, ⟨h.1,h.2.2.2⟩, h.2.2.1.coprime_dvd_left he⟩⟩
  have hh : (t * s.2 * (encode t s).2.1).Coprime c := by
    rw [← (encode_level t s).2,(encode_level t s).1]
    exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr h.2.1,h.2.2⟩
  exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hh).1).2

theorem merge {c : ℕ} (hc : 0 < c) (t f b : ℕ) (s : ℕ × ℕ)
    (hco : (b * level (encode t s)).Coprime c) (h k : ℤ) :
    phaseInv (b*s.2) c (2*h*f) * conj (phaseInv (b*s.1) c (2*k*f)) =
    phaseInv (b * level (encode t s)) c
      (((2*f*t:ℕ):ℤ) * step (encode t s).2.1 (encode t s).2.2 h k) := by
  have e₁ : b*s.2*(t*(encode t s).2.1) = b * level (encode t s) := by
    rw [(encode_level t s).2]; ring
  have e₂ : b*s.1*(t*(encode t s).2.2) = b * level (encode t s) := by
    rw [(encode_level t s).1]; ring
  have hh := phaseInv_scale (a:=b*s.2) (t:=t*(encode t s).2.1) hc (d:=1)
    (by decide) (by rw [e₁,mul_one]; exact hco) (2*h*f)
  have hk := phaseInv_scale (a:=b*s.1) (t:=t*(encode t s).2.2) hc (d:=1)
    (by decide) (by rw [e₂,mul_one]; exact hco) (2*k*f)
  rw [e₁,mul_one] at hh
  rw [e₂,mul_one] at hk
  rw [hh,hk,phaseInv,phaseInv,phaseInv,star_eC,← eC_add]
  congr 1
  unfold step
  push_cast
  ring

theorem cross_to_kernel (D C : ℝ) (t f : ℕ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (s : ℕ × ℕ) (h k : ℤ) :
    wFourCrossKernel D C t f v g ((h,s.1),(k,s.2)) =
      v s.2 * conj (v s.1) * (g h * conj (g k)) *
        skewKernel D C (level (encode t s))
          (((2*f*t:ℕ):ℤ)*step (encode t s).2.1 (encode t s).2.2 h k) := by
  unfold wFourCrossKernel skewKernel
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  dsimp only [wFourCrossTerm]
  simp only [← encode_coprime_iff t b c s]
  by_cases hco : (b * level (encode t s)).Coprime c
  · rw [ite_eq_left hco, ite_eq_left hco, map_mul, map_mul,
      ← merge (mem_Icc.mp hc).1 t f b s hco h k]
    ring
  · simp [hco]

end
end DistributionSwitch.Cross

end PartCrossPhase

section PartCrossSplit

open Finset
open scoped Classical ComplexConjugate
namespace DistributionSwitch.Cross
open Double DistributionSwitch.Additive
noncomputable section

def sides (S : ℕ) := Icc S (2*S) ×ˢ Icc S (2*S)

def sideWeight (t : ℕ) (v : ℕ → ℂ) (p : Triple) : ℂ :=
  v (restore t p).2 * conj (v (restore t p).1)

def line (D C : ℝ) (a : ℕ) (freq : Finset ℤ) (g : ℤ → ℂ) (p : Triple) : ℂ :=
  ∑ h ∈ freq, ∑ k ∈ freq,
    if 0 < step p.2.1 p.2.2 h k then
      g h * conj (g k) * skewKernel D C (level p) ((a:ℤ) * step p.2.1 p.2.2 h k)
    else 0

theorem step_pos_iff (t : ℕ) (s : ℕ × ℕ) (hs : 0 < s.1) (h k : ℤ) :
    0 < step (encode t s).2.1 (encode t s).2.2 h k ↔
    k * (s.2 : ℤ) < h * (s.1 : ℤ) := by
  have hg : (0 : ℤ) < s.1.gcd s.2 := by exact_mod_cast Nat.gcd_pos_of_pos_left s.2 hs
  rw [← mul_pos_iff_of_pos_left hg,encode_gcd,sub_pos]

theorem cross_reindex {S t : ℕ} (hS : 0 < S) (ht : 0 < t)
    (D C : ℝ) (f : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) :
    smoothFourPositive D C S t f freq v g =
      ∑ s ∈ sides S, sideWeight t v (encode t s) *
        line D C (2*f*t) freq g (encode t s) := by
  simp only [smoothFourPositive, sum_filter, sides, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun s₂ hs₂ => ?_
  conv_lhs =>
    arg 2
    ext h
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun s₁ _ => ?_
  let s := (s₂,s₁)
  have hs : 0 < s.1 := hS.trans_le (mem_Icc.mp hs₂).1
  unfold line sideWeight
  rw [restore_encode ht,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change (if k * (s.2:ℤ) < h * (s.1:ℤ) then
    wFourCrossKernel D C t f v g ((h,s.1),(k,s.2)) else 0) = _
  rw [cross_to_kernel]
  by_cases hp : 0 < step (encode t s).2.1 (encode t s).2.2 h k
  · rw [ite_eq_left ((step_pos_iff t s hs h k).mp hp), ite_eq_left hp, mul_assoc]
  · rw [ite_eq_right (mt (step_pos_iff t s hs h k).mpr hp), ite_eq_right hp, mul_zero]

theorem cross_image {S t : ℕ} (hS : 0 < S) (ht : 0 < t)
    (D C : ℝ) (f : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) :
    smoothFourPositive D C S t f freq v g =
      ∑ p ∈ (sides S).image (encode t),
        sideWeight t v p * line D C (2*f*t) freq g p := by
  rw [cross_reindex hS ht, sum_image (encode_injective ht).injOn]

theorem sideWeight_le {S t : ℕ} (ht : 0 < t) {v : ℕ → ℂ}
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) {p : Triple}
    (hp : p ∈ (sides S).image (encode t)) : ‖sideWeight t v p‖ ≤ 1 := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  rw [sideWeight,restore_encode ht,norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right (hv _ (mem_product.mp hs).2) (norm_nonneg _)).trans
    (by rw [one_mul]; exact hv _ (mem_product.mp hs).1)

end
end DistributionSwitch.Cross

end PartCrossSplit

section PartCrossGrid

open Finset
open TwinSwitch.ETwo (diWindow)
open scoped Classical
namespace DistributionSwitch.Cross
open DistributionSwitch.Double
noncomputable section

def gScale (S i : ℕ) : ℝ := ((min (2^i) S : ℕ) : ℝ)
def lengthScale (S i : ℕ) : ℝ := max 1 ((S:ℝ)/gScale S i)
def grid (S : ℕ) := range (Nat.log 2 (2*S) + 1)

def shell (S t i : ℕ) : Finset Triple :=
  ((sides S).image (encode t)).filter fun p => Nat.log 2 (p.1 / t) = i

def uBase (S t i : ℕ) : ℝ := ((t:ℝ)*S)*lengthScale S i

def cell (S t i : ℕ) (k : Fin 3) : Finset Triple :=
  (shell S t i).filter fun p => wFourUIndex (uBase S t i) (level p) = k

theorem scale_ge {S : ℕ} (hS : 0 < S) (i : ℕ) : 1 ≤ gScale S i := by
  have h : 1 ≤ min (2^i) S := le_min (one_le_pow₀ (by decide)) hS
  unfold gScale
  exact_mod_cast h

theorem length_ge (S i : ℕ) : 1 ≤ lengthScale S i := le_max_left _ _

theorem gl_eq {S : ℕ} (hS : 0 < S) (i : ℕ) : gScale S i * lengthScale S i = S := by
  have hg : 0 < gScale S i := zero_lt_one.trans_le (scale_ge hS i)
  have hs : gScale S i ≤ (S:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  rw [lengthScale,max_eq_right ((one_le_div hg).mpr hs),mul_div_cancel₀ _ hg.ne']

theorem length_le {S : ℕ} (hS : 0 < S) (i : ℕ) : lengthScale S i ≤ S := by
  exact (le_mul_of_one_le_left (zero_le_one.trans (length_ge S i)) (scale_ge hS i)).trans_eq
    (gl_eq hS i)

theorem sum_grid {S t : ℕ} (hS : 0 < S) (ht : 0 < t) (F : Triple → ℂ) :
    ∑ p ∈ (sides S).image (encode t), F p =
      ∑ i ∈ grid S, ∑ k : Fin 3, ∑ p ∈ cell S t i k, F p := by
  have hg : ∀ p ∈ (sides S).image (encode t), Nat.log 2 (p.1/t) ∈ grid S := by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hs).1
    simp only [encode,Nat.mul_div_cancel_left _ ht,grid,mem_range,Nat.lt_succ_iff]
    exact Nat.log_mono_right ((Nat.gcd_le_left _ (hS.trans_le hl)).trans hu)
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro i _
  exact (sum_fiberwise_of_maps_to (s := shell S t i) (t := univ)
    (g := fun p => wFourUIndex (uBase S t i) (level p)) (fun _ _ => mem_univ _) F).symm

theorem shell_bounds {S t i : ℕ} (hS : 0 < S) (ht : 0 < t) {s : ℕ × ℕ}
    (hs : s ∈ sides S) (hi : Nat.log 2 ((encode t s).1 / t) = i) :
    gScale S i ≤ s.1.gcd s.2 ∧ (s.1.gcd s.2:ℝ) ≤ 2 * gScale S i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hs).1
  have hg := Nat.gcd_pos_of_pos_left s.2 (hS.trans_le hl)
  simp only [encode,Nat.mul_div_cancel_left _ ht] at hi
  have h₁ : 2^i ≤ s.1.gcd s.2 := hi ▸ Nat.pow_log_le_self 2 hg.ne'
  have h₂ : s.1.gcd s.2 < 2*2^i := by
    rw [← hi, mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have h₃ : s.1.gcd s.2 ≤ 2 * S :=
    (Nat.gcd_le_left _ (hS.trans_le hl)).trans hu
  have h₄ : s.1.gcd s.2 ≤ 2 * min (2^i) S := by
    rcases le_total (2^i) S with h | h
    · rw [min_eq_left h]; exact h₂.le
    · rw [min_eq_right h]; exact h₃
  unfold gScale
  exact ⟨Nat.cast_le.mpr ((min_le_left _ _).trans h₁),by exact_mod_cast h₄⟩

private theorem cofactor_bounds {S i s d : ℕ} (hS : 0 < S)
    (hs : s ∈ Icc S (2*S)) (hd : d ∣ s)
    (h : gScale S i ≤ d ∧ (d:ℝ) ≤ 2 * gScale S i) :
    lengthScale S i ≤ 4 * ((s/d:ℕ):ℝ) ∧ ((s/d:ℕ):ℝ) ≤ 4 * lengthScale S i := by
  have hg : 0 < gScale S i := zero_lt_one.trans_le (scale_ge hS i)
  have hl : 0 < lengthScale S i := zero_lt_one.trans_le (length_ge S i)
  have he : (d:ℝ) * ((s/d:ℕ):ℝ) = s := by exact_mod_cast Nat.mul_div_cancel' hd
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  have h₁ : (S:ℝ) ≤ s := by exact_mod_cast hs₁
  have h₂ : (s:ℝ) ≤ 2*S := by exact_mod_cast hs₂
  have ha := mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg (α:=ℝ) (s/d))
  have hb := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α:=ℝ) (s/d))
  constructor <;> apply (mul_le_mul_iff_right₀ hg).mp <;> nlinarith only [ha,hb,he,h₁,h₂,
    gl_eq hS i, Nat.cast_nonneg (α:=ℝ) S]

theorem shell_box {S t i : ℕ} (hS : 0 < S) (ht : 0 < t) {p : Triple}
    (hp : p ∈ shell S t i) :
    TripleBox ((t:ℝ)*gScale S i) (lengthScale S i) p ∧ p.2.1.Coprime p.2.2 := by
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  have h := shell_bounds hS ht hs hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  obtain ⟨hu₁,hu₂⟩ := cofactor_bounds hS h₁ (Nat.gcd_dvd_left _ _) h
  obtain ⟨hv₁,hv₂⟩ := cofactor_bounds hS h₂ (Nat.gcd_dvd_right _ _) h
  refine ⟨⟨?_,?_,hu₁,hu₂,hv₁,hv₂⟩, encode_coprime t (hS.trans_le (mem_Icc.mp h₁).1)⟩
  · simp only [encode,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  · simp only [encode,Nat.cast_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)

theorem cell_image {S t i : ℕ} {k : Fin 3} {p : Triple} (hp : p ∈ cell S t i k) :
    p ∈ (sides S).image (encode t) :=
  (mem_filter.mp (mem_filter.mp hp).1).1

theorem cell_box {S t i : ℕ} {k : Fin 3} (hS : 0 < S) (ht : 0 < t) {p : Triple}
    (hp : p ∈ cell S t i k) :
    TripleBox ((t:ℝ)*gScale S i) (lengthScale S i) p ∧ p.2.1.Coprime p.2.2 :=
  shell_box hS ht (mem_filter.mp hp).1

theorem level_ratio (t : ℕ) {s : ℕ × ℕ} (hs : 0 < s.1) :
    (level (encode t s) : ℝ) = t * ((s.1:ℝ)*s.2 / (s.1.gcd s.2 : ℝ)) := by
  have he : level (encode t s) * s.1.gcd s.2 = t * (s.1 * s.2) := by
    rw [(encode_level t s).1,mul_assoc]
    simp only [encode,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),mul_assoc]
  rw [← mul_div_assoc]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left s.2 hs).ne')).mpr
  exact_mod_cast he

theorem shell_range {S t i : ℕ} (hS : 0 < S) (ht : 0 < t) {p : Triple}
    (hp : p ∈ shell S t i) :
    uBase S t i / 2 ≤ (level p:ℝ) ∧ (level p:ℝ) ≤ 4*uBase S t i := by
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  obtain ⟨ha,hb⟩ := mem_Icc.mp h₁
  obtain ⟨hc,hd⟩ := mem_Icc.mp h₂
  have h := shell_bounds hS ht hs hi
  have hle := Nat.gcd_le_left s.2 (hS.trans_le ha)
  have hh := wFour_lcm_window (s₁:=(s.1:ℝ)) (s₂:=(s.2:ℝ))
    (Nat.cast_pos.mpr hS) (zero_lt_one.trans_le (scale_ge hS i)) h.1 h.2
    (by exact_mod_cast hle) (by exact_mod_cast ha) (by exact_mod_cast hc)
    (by exact_mod_cast hb) (by exact_mod_cast hd)
  rw [level_ratio t (hS.trans_le ha)]
  have h₃ := mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg (α:=ℝ) t)
  have h₄ := mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg (α:=ℝ) t)
  unfold uBase lengthScale
  constructor
  · exact le_trans (by ring_nf; exact le_rfl) h₃
  · exact h₄.trans_eq (by ring)

theorem cell_window {S t i : ℕ} {k : Fin 3} (hS : 0 < S) (ht : 0 < t) {p : Triple}
    (hp : p ∈ cell S t i k) : level p ∈ diWindow (wFourUScale (uBase S t i) k) := by
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  have hr := shell_range hS ht hp
  have h := wFourUIndex_bounds hr.1 hr.2
  rw [hk] at h
  have hb : 0 < uBase S t i := by
    have hl := length_ge S i
    unfold uBase
    positivity
  have hpos : 0 < (level p:ℝ) := (half_pos hb).trans_le hr.1
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.cast_pos.mp hpos, Nat.le_floor h.2⟩,h.1⟩

end
end DistributionSwitch.Cross

end PartCrossGrid

section PartCrossCost

open Finset

namespace DistributionSwitch.Cross
open Double DistributionSwitch.Additive

noncomputable section

theorem line_blocks {a H J : ℕ} {L : ℝ} (ha : 0 < a)
    (hJ : 16*(H:ℝ)*L ≤ ((3:ℝ)/2)^J)
    (D C ω : ℝ) (V : Finset Triple) (w : Triple → ℂ)
    (hu : ∀ p ∈ V, (p.2.1 : ℝ) ≤ 4*L) :
    (∑ p ∈ V, w p * line D C a (positiveFreq H) (positiveFreqWeight H ω) p) =
      ∑ j ∈ activeScales H L J, positiveBlock D C (bandScale j) a H ω V w := by
  unfold positiveBlock
  rw [sum_comm (s := activeScales H L J)]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum]
  exact congrArg (w p * ·) (positive_to_polar (H := H) (v := p.2.2)
    ha (hu p hp) hJ ω (skewKernel D C (level p)))

def block (S H : ℕ) (D C ω : ℝ) (v : ℕ → ℂ) (t f i j : ℕ) (k : Fin 3) : ℂ :=
  positiveBlock D C (bandScale j) (2*f*t) H ω (cell S t i k) (sideWeight t v)

def cost (S H : ℕ) (D ω : ℝ) (v : ℕ → ℂ)
    (C : ℝ) (t f i j : ℕ) (k : Fin 3) : ℝ :=
  if bandScale j ≤ 16*(H:ℝ)*lengthScale S i then
    2 * ‖block S H D C ω v t f i j k‖ else 0

theorem positive_blocks {S H t f J : ℕ} (hS : 0 < S) (ht : 0 < t) (hf : 0 < f)
    (hJ : 16*(H:ℝ)*S ≤ ((3:ℝ)/2)^J)
    (D C ω : ℝ) (v : ℕ → ℂ) :
    smoothFourPositive D C S t f (positiveFreq H) v (positiveFreqWeight H ω) =
      ∑ i ∈ grid S, ∑ j ∈ activeScales H (lengthScale S i) J, ∑ k : Fin 3,
        block S H D C ω v t f i j k := by
  rw [cross_image hS ht,sum_grid hS ht]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := activeScales H (lengthScale S i) J)]
  refine sum_congr rfl fun k _ => ?_
  have hi : 16*(H:ℝ)*lengthScale S i ≤ ((3:ℝ)/2)^J :=
    (mul_le_mul_of_nonneg_left (length_le hS i) (by positivity)).trans hJ
  exact line_blocks (a := 2*f*t) (by positivity) hi D C ω _ _
    (fun _ hp => (cell_box hS ht hp).1.u₂)

theorem off_le_blocks {S H t f J : ℕ} (hS : 0 < S) (ht : 0 < t) (hf : 0 < f)
    (hJ : 16*(H:ℝ)*S ≤ ((3:ℝ)/2)^J)
    (D C ω : ℝ) (v : ℕ → ℂ) :
    2 * (smoothFourPositive D C S t f (positiveFreq H) v (positiveFreqWeight H ω)).re ≤
      wFourBlockCost (grid S) (range J) (cost S H D ω v C t f) := by
  rw [positive_blocks hS ht hf hJ,Complex.re_sum,mul_sum]
  unfold wFourBlockCost
  refine sum_le_sum fun i _ => ?_
  rw [Complex.re_sum,mul_sum,activeScales,sum_filter]
  refine sum_le_sum fun j _ => ?_
  unfold cost
  by_cases h : bandScale j ≤ 16*(H:ℝ)*lengthScale S i
  · simp only [h,ite_true,Complex.re_sum,mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
  · simp [h]

theorem smooth_le_blocks {S H t f J : ℕ} (hS : 0 < S) (ht : 0 < t) (hf : 0 < f)
    (hJ : 16*(H:ℝ)*S ≤ ((3:ℝ)/2)^J)
    (D C ω : ℝ) (v : ℕ → ℂ) :
    smoothFour D C S t f (positiveFreq H) v (positiveFreqWeight H ω) ≤
      (smoothFourDiagonal D C S t f (positiveFreq H) v (positiveFreqWeight H ω)).re +
      wFourBlockCost (grid S) (range J) (cost S H D ω v C t f) := by
  rw [smoothFour_eq_diagonal_positive]
  exact add_le_add le_rfl (off_le_blocks hS ht hf hJ D C ω v)

end
end DistributionSwitch.Cross

end PartCrossCost

section PartCrossRange

open Erdos287 Erdos287.ClassicalDI Finset
open scoped Classical
namespace DistributionSwitch.Cross
open DistributionSwitch.Additive

noncomputable section

theorem factor_bounds {N Q m f t : ℕ} (ht : 0 < t)
    (hf : f ∈ wFourFBlock (2*N/Q) m) :
    0 < f ∧ 1 ≤ (2:ℝ)^m ∧ (2:ℝ)^m ≤ 2*N/(Q:ℝ) ∧
    (2:ℝ)^m ≤ ((2*f*t:ℕ):ℝ) ∧ ((2*f*t:ℕ):ℝ) ≤ 4*t*(2:ℝ)^m := by
  obtain ⟨hh,h₁,h₂⟩ := wFourFBlock_bounds hf
  obtain ⟨h₀,h₃⟩ := mem_Icc.mp hh
  refine ⟨h₀,one_le_pow₀ (by norm_num),?_,?_,?_⟩
  · have h₄ := Nat.cast_div_le (α := ℝ) (m := 2*N) (n := Q)
    push_cast at h₄
    exact le_trans (by exact_mod_cast h₁.trans h₃) h₄
  · have h₄ : f ≤ 2*f*t := by
      apply le_trans (b:=2*f) (by omega)
      exact le_mul_of_one_le_right (Nat.zero_le _) ht
    exact_mod_cast h₁.trans h₄
  · have h : 2*f*t ≤ 4*t*2^m := by
      calc
        _ ≤ 2*(2*2^m)*t := by gcongr
        _ = _ := by ring
    exact_mod_cast h

theorem frame {x : ℝ} {t S i : ℕ} {k : Fin 3}
    (hx : 1 ≤ x) (hS : 0 < S)
    (ht : 60*x^spectralLoss ≤ t)
    (htop : 2*(t:ℝ)*S*S ≤ x) :
    let U := wFourUScale (uBase S t i) k
    1 < U ∧ U ≤ x ∧ 15*x^spectralLoss*(2*S) ≤ U ∧
    U ≤ 2*uBase S t i ∧ (t:ℝ)*S ≤ x := by
  have h₁ : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have h₂ : 1 ≤ x^spectralLoss := Real.one_le_rpow hx (by norm_num [spectralLoss])
  have h₃ := length_ge S i
  have hpos : 0 ≤ uBase S t i := by unfold uBase; positivity
  obtain ⟨hlo,hhi⟩ := wFourUScale_caps hpos k
  have a : 15*x^spectralLoss*(2*S) ≤ uBase S t i / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ = 60*x^spectralLoss*S := by ring
      _ ≤ (t:ℝ)*S := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
  have b : 2*uBase S t i ≤ x := by
    unfold uBase
    rw [← mul_assoc,← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (length_le hS i) (by positivity)) htop
  have c : 1 < 15*x^spectralLoss*(2*S) := by
    have := one_le_mul_of_one_le_of_one_le h₂ h₁
    linarith
  exact ⟨c.trans_le (a.trans hlo), hhi.trans b, a.trans hlo, hhi,
    (le_mul_of_one_le_right (by positivity) h₃).trans ((by linarith : uBase S t i ≤ 2*uBase S t i).trans b)⟩

theorem frequency_fits {S t H i j a : ℕ} {F₀ H₀ : ℝ} (k : Fin 3)
    (ha : 2 ≤ a) (ha' : (a:ℝ) ≤ 4*t*F₀)
    (hH : 16*(H:ℝ) ≤ H₀) (hf : 0 ≤ F₀) (hs : 128*F₀*H₀ ≤ S)
    (hj : bandScale j ≤ 16*(H:ℝ)*lengthScale S i) :
    1 ≤ (a:ℝ)*bandScale j ∧ (a:ℝ)*bandScale j ≤ wFourUScale (uBase S t i) k := by
  have hl := length_ge S i
  have h₀ : 0 ≤ uBase S t i := by unfold uBase; positivity
  have hH₀ : 0 ≤ H₀ := le_trans (by positivity) hH
  have hab : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hP := bandScale_half j
  refine ⟨?_,le_trans ?_ (wFourUScale_caps h₀ k).1⟩
  · calc
      1 = (2:ℝ)*(1/2) := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ 4*t*F₀ * (16*(H:ℝ)*lengthScale S i) :=
      mul_le_mul ha' hj (by linarith) (by positivity)
    _ ≤ 4*t*F₀*(H₀*lengthScale S i) := by gcongr
    _ = (t:ℝ)*(4*F₀*H₀)*lengthScale S i := by ring
    _ ≤ (t:ℝ)*((S:ℝ)/2)*lengthScale S i := by
      have : 0 ≤ F₀*H₀ := by positivity
      gcongr; linarith
    _ = _ := by unfold uBase; ring

end
end DistributionSwitch.Cross

end PartCrossRange

section PartCrossEstimate

open Erdos287 Erdos287.ClassicalDI Finset TwinSwitch.Disp
open scoped Classical
namespace DistributionSwitch.Cross
open DistributionSwitch.Additive Double

noncomputable section

theorem unit_cost {N Q S H t f m : ℕ} {x μ B S' H₀ ω : ℝ} {v : ℕ → ℂ}
    (b : Ready x μ) (hS : 0 < S) (hH : 0 < H)
    (hB : 1 ≤ B) (hC : B*(2*S) ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ spectralLoss ≤ B)
    (hH₀ : 16*(H:ℝ) ≤ H₀) (hF₀ : 2*(N:ℝ)/Q ≤ H₀)
    (hFS : 128*(2*(N:ℝ)/Q)*H₀ ≤ S)
    (hpressure : (2*(N:ℝ)/Q)*H₀*Real.sqrt S/B ≤ x^(-17*μ/40))
    (ht : 60*x^spectralLoss ≤ t) (htx : (t:ℝ) ≤ x^(2*(μ/10000)))
    (htop : 2*(t:ℝ)*S*S ≤ x)
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) (hω : |ω| * (H:ℝ) ≤ 12*dispY x μ)
    (hf : f ∈ wFourFBlock (2*N/Q) m) (hS' : 1 ≤ S') (hS₂ : S' ≤ 2*S)
    (i j : ℕ) (k : Fin 3) :
    (2:ℝ)^m * cost S H B ω v (B*S') t f i j k ≤
      2 * ((B^2*S^3)*x^(-(μ*15/100))) := by
  have hx : 1 ≤ x := by linarith [b.large]
  have h1 : 1 ≤ x ^ spectralLoss := Real.one_le_rpow hx (by norm_num [spectralLoss])
  have ht' : 2 ≤ (t:ℝ) := by linarith
  have ht₀ : 0 < t := Nat.cast_pos.mp (by linarith : (0:ℝ) < t)
  have hS₀ : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  unfold cost
  split
  · rename_i hj
    obtain ⟨hf',hF,hFtop,ha,ha'⟩ := factor_bounds ht₀ hf
    obtain ⟨hU,hUx,hUlarge,hUcap,htS⟩ := frame (i:=i) (k:=k) hx hS ht htop
    have hUlo := (wFourUScale_caps (show 0 ≤ uBase S t i by
      have hl := length_ge S i
      unfold uBase; positivity) k).1
    have hW := (frequency_fits (S:=S) (t:=t) (i:=i) (a:=2*f*t) k
      (by have := Nat.mul_pos hf' ht₀; rw [mul_assoc]; omega)
      (ha'.trans (mul_le_mul_of_nonneg_left hFtop (by positivity))) hH₀
      (zero_le_one.trans (hF.trans hFtop)) hFS hj).1
    have hCS : S' ≤ (t:ℝ)*S := hS₂.trans (by gcongr)
    have hpaid : (2:ℝ)^m * ‖block S H B (B*S') ω v t f i j k‖ ≤
        (B^2*S^3)*x^(-(μ*15/100)) :=
      positive_final (V := cell S t i k) (w:=sideWeight t v) (H:=H)
        (a:=2*f*t) (t:=(t:ℝ)) (G:=gScale S i) (L:=lengthScale S i) b
        (fun _ hp => (cell_box hS ht₀ hp).1) (fun _ hp => (cell_box hS ht₀ hp).2)
        (fun _ hp => cell_window hS ht₀ hp)
        (fun _ hp => sideWeight_le ht₀ hv (cell_image hp)) hω
        hU hB hS' hCS hW hUx ((mul_le_mul_of_nonneg_left hS₂ (by positivity)).trans hC)
        hBlarge ((mul_le_mul_of_nonneg_left hS₂ (by positivity)).trans hUlarge)
        hUlo hUcap hF hFtop (scale_ge hS i) (length_ge S i) ha ha' hH hH₀ hF₀
        hS₀ (gl_eq hS i) hFS (by linarith) htx htS (bandScale_pos j) hj hpressure
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hpaid (by norm_num)
  · rw [mul_zero]
    positivity

end
end DistributionSwitch.Cross

end PartCrossEstimate

section PartCrossSum

open Erdos287 Erdos287.ClassicalDI Finset TwinSwitch.Disp
open scoped Classical
namespace DistributionSwitch.Cross
open DistributionSwitch.Additive Double
noncomputable section

def diag (N R S H : ℕ) (ω : ℝ) (v : ℕ → ℂ) (C : ℝ) (t f : ℕ) : ℝ :=
  (smoothFourDiagonal ((N*R:ℕ):ℝ) C S t f (positiveFreq H) v (positiveFreqWeight H ω)).re

theorem fixed_sum {N Q R S H J : ℕ} {x μ ω E : ℝ} (b : Ready x μ)
    (hgeo : WFourGeometry x μ N Q R S H)
    (hN : 0 < N) (hR : 0 < R) (hS : 0 < S) (hH : 0 < H)
    (T : Finset ℕ)
    (hp : ∀ t ∈ T, WFourPaddedGeometry x ((N:ℝ)*R) S t ∧ (t:ℝ) ≤ x^(2*(μ/10000)))
    (hT : ∀ c ∈ Icc (N*R*S) (8*(N*R*S)), ∃ t ∈ T, t.Coprime c)
    (hJ : 16*(H:ℝ)*S ≤ ((3:ℝ)/2)^J)
    (v : ℕ → ℂ) (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) (hω : |ω| * (H:ℝ) ≤ 12*dispY x μ)
    (hdiag : (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
      (diag N R S H ω v ((N*R*S:ℕ):ℝ) t f +
        diag N R S H ω v ((2*(N*R*S):ℕ):ℝ) t f)) ≤ E) :
    wFour N Q R S (positiveFreq H) v (positiveFreqWeight H ω) ≤ E +
      6*(T.card:ℝ)*(Nat.log 2 (2*N/Q) + 1:ℕ)*(Nat.log 2 (2*S) + 1:ℕ)*J*
        2*((N:ℝ)^2*R^2*S^3*x^(-(μ*15/100))) := by
  have hx : 1 ≤ x := by linarith [b.large]
  have hx₀ := zero_lt_one.trans_le hx
  have hb : 1 ≤ (N:ℝ)*R := by exact_mod_cast Nat.mul_pos hN hR
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hpos (t : ℕ) (ht : t ∈ T) : 0 < t := by
    have h := (hp t ht).1.lower_pad
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)
  have h := wFour_le_diagonal_blocks (Q:=Q) hN hR hS T (grid S) (range J) hT
    (positiveFreq H) v (positiveFreqWeight H ω)
    (diag N R S H ω v) (cost S H ((N*R:ℕ):ℝ) ω v)
    (A:=2*((((N:ℝ)*R)^2*S^3)*x^(-(μ*15/100)))) (by positivity)
    (fun f hf t ht C _ => smooth_le_blocks hS (hpos t ht) (mem_Icc.mp hf).1 hJ _ _ _ _)
    hdiag
  have hm : ∀ m ∈ range (Nat.log 2 (2*N/Q)+1), ∀ f ∈ wFourFBlock (2*N/Q) m,
      ∀ t ∈ T, ∀ C ∈ ({((N*R*S:ℕ):ℝ), ((2*(N*R*S):ℕ):ℝ)} : Finset ℝ),
      ∀ i ∈ grid S, ∀ j ∈ range J, ∀ k : Fin 3,
        (2:ℝ)^m * cost S H ((N*R:ℕ):ℝ) ω v C t f i j k ≤
          2*((((N:ℝ)*R)^2*S^3)*x^(-(μ*15/100))) := by
    intro m _ f hf t ht C hC i _ j _ k
    obtain ⟨hg,htx⟩ := hp t ht
    obtain ⟨S',hS',hS₂,hCS⟩ : ∃ S' : ℝ, 1 ≤ S' ∧ S' ≤ 2*S ∧ C = (N:ℝ)*R*S' := by
      simp only [mem_insert,mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact ⟨S,hs,by linarith,by push_cast; ring⟩
      · exact ⟨2*(S:ℝ), by linarith, le_rfl, by push_cast; ring⟩
    rw [hCS,Nat.cast_mul]
    exact unit_cost b hS hH hb
      (by rw [mul_left_comm]; exact hg.cutoff) hgeo.lower_B hgeo.frequency_le hgeo.factor_le
      hgeo.small_frequency (by rw [show -17*μ/40 = -(17*μ/40) by ring];exact hgeo.pressure)
      hg.lower_pad htx hg.window hv hω hf hS' hS₂ i j k
  apply (h hm).trans_eq
  simp only [grid,card_range,mul_pow]
  ring

end
end DistributionSwitch.Cross

end PartCrossSum

section PartWFourInput

open Filter Finset TwinSwitch.Disp
open scoped Classical

namespace DistributionShape

open DistributionSwitch

theorem wFour_input : WFourInput := by
  intro margin hm₀ hm₁
  have hm : 0 < margin := lt_of_lt_of_le (by norm_num) hm₀
  have hη : 0 < margin / 10000 := by positivity
  obtain ⟨K,hpad⟩ := pad_eventually hη
  refine ⟨612 * K + 1,by positivity,?_⟩
  filter_upwards [hpad, Double.eventually_ready (show 1 / 10^12 ≤ margin from
      le_trans (by norm_num) hm₀), wFour_geometry_eventually margin hm₀ hm₁,
    wFour_block_count_eventually margin hm, wFour_diagonal_of_shape margin hm hm₁]
    with x hpad hready hgeometry hcounts hdiagonal
  intro t q r s M N Q R S H ht ht' hshape hNlo hNhi hNM _hNMax hQcap hRcap hScap hlarge
    hM hN hQ hR hS hH hHband σ A ω hA hσ hω
  have hx : 1 ≤ x := by linarith [hready.large]
  have hx₀ := zero_lt_one.trans_le hx
  have hgeo := hgeometry ht ht' hshape hNlo hNhi hNM hQcap hRcap hScap hN hQ hR hS hM hHband hlarge
  obtain ⟨T,hTK,hTp,hcover⟩ := hpad
  have hNR : 1 ≤ (N:ℝ)*R :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (by exact_mod_cast hR)
  have hpadGeo (p : ℕ) (hp : p ∈ T) : WFourPaddedGeometry x ((N:ℝ)*R) S p ∧
      (p:ℝ) ≤ x ^ (2*(margin/10000)) :=
    ⟨wFour_padded_geometry hm₀ hm₁ hNR (by exact_mod_cast hS)
      (hTp p hp).1 (hTp p hp).2 hgeo, (hTp p hp).2⟩
  have hcover' : ∀ c ∈ Icc (N*R*S) (8*(N*R*S)), ∃ p ∈ T, p.Coprime c := by
    have hx3 : (1:ℝ) ≤ x ^ (3:ℕ) := one_le_pow₀ hx
    obtain ⟨p,hp,_⟩ := hcover 1 (by decide) (by simpa only [Nat.cast_one] using hx3)
    intro c hc
    obtain ⟨hclo,hchi⟩ := mem_Icc.mp hc
    apply hcover c ((by positivity : 0 < N*R*S).trans_le hclo)
    exact (show (c:ℝ) ≤ 8*((N:ℝ)*R*S) by exact_mod_cast hchi).trans (hpadGeo p hp).1.pad_cover
  have hFcap : (((2*N/Q:ℕ):ℝ)) ≤ x ^ (3:ℝ) :=
    (Nat.cast_le.mpr (Nat.div_le_self (2*N) Q)).trans
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgeo.factor_count)
  obtain ⟨hJ,hcount⟩ := hcounts (K:=K) (Q:=Q) (N:=N)
    (show 0 < H from hH) (show 0 < S from hS) hFcap
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgeo.gcd_count) hgeo.frequency_count
  let E : ℝ := (N:ℝ)^2*R^2*S^3
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hunit (v : ℕ → ℂ) (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) :
      wFour N Q R S (positiveFreq H) v (positiveFreqWeight H ω) ≤
        (612 * K) * E * x ^ (-(margin/10)) := by
    have hd := hdiagonal ht ht' hshape hNhi hNM hQcap hRcap hScap hN hQ hS hM hHband T v 1 ω
      (by norm_num) hv
    have hd' : (∑ f ∈ Icc 1 (2 * N / Q), ∑ p ∈ T,
        (Cross.diag N R S H ω v ((N*R*S:ℕ):ℝ) p f +
        Cross.diag N R S H ω v ((2*(N*R*S):ℕ):ℝ) p f)) ≤
        600 * (K:ℝ) * E * x ^ (-(margin/10)) := by
      simpa only [Cross.diag, hTK, one_pow, mul_one, E, mul_assoc] using hd
    have hb := Cross.fixed_sum hready hgeo (show 0 < N from hN) (show 0 < R from hR)
      (show 0 < S from hS) (show 0 < H from hH) T hpadGeo hcover' hJ v hv hω hd'
    apply wFour_combined_bound hx₀ he hcount le_rfl
    simpa only [hTK, E, mul_pow, mul_assoc] using hb
  have hw := wFour_le_of_unit N Q R S (positiveFreq H) (positiveFreqWeight H ω) hunit σ hA hσ
  refine hw.trans ?_
  calc
    _ = 612 * (K:ℝ) * A^2 * E * x ^ (-(margin/10)) := by ring
    _ ≤ (612 * (K:ℝ) + 1) * A^2 * E * x ^ (-(margin/10)) := by gcongr; linarith
    _ = _ := by dsimp only [E]; ring

end DistributionShape

end PartWFourInput

section PartTripleDispersion

open Filter Finset DistributionSwitch TwinSwitch TwinSwitch.Disp Dyadic2k.RI
open scoped Classical

namespace DistributionShape

 
theorem triple_rect (A B : ℕ) {margin u : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ} {a b c : ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ‖b v‖ ≤ (v.divisors.card:ℝ)^B) →
      (∀ z ∈ oddModuli D₃, ‖c z‖ ≤ (z.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*z)) →
      (∀ p ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, a p*b v*c z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (p*v*z)) →
      ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a p*b v*c z*(discPrimeRect ((Ioc N V).filter Nat.Prime) J (p*v*z) : ℂ)‖ ≤
        C * X / (Real.log X)^A :=
  triple_rect_of_wFour wFour_input A B hm₀ hm₁ hu

end DistributionShape

end PartTripleDispersion

end PsLibPSwitchCrossScope
