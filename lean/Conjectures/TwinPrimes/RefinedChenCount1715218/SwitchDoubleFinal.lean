import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchDoubleMass
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchAdditive
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSkew
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchWFour
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

open TwinSwitch.Disp

section PartDoublePositive

open TwinSwitch.RChenETwo Finset

namespace ChenSwitch.Double
open ChenSwitch.Additive
noncomputable section

def positiveBlock (D C P : ℝ) (a H : ℕ) (ω : ℝ)
    (V : Finset Triple) (w : Triple → ℂ) : ℂ :=
  ∑ p ∈ V, w p * ∑ n ∈ diWindow (a*P),
    polarColumn a (positiveFreq H) (positiveFreq H) p.2.1 p.2.2 H (a*P) ω (-ω)
      positiveBand positiveBand n * skewKernel D C (level p) ↑n

end
end ChenSwitch.Double

end PartDoublePositive

section PartDoubleClusterBase

open TwinSwitch.RChenETwo Finset Erdos287 Erdos287.PairPrimeMoment

namespace ChenSwitch.Double

noncomputable section

def cluster (V : Finset Triple) (w : Triple → ℂ) (A : Triple → ℕ → ℂ) (u n : ℕ) : ℂ :=
  ∑ p ∈ V.filter (fun p => level p = u), w p * A p n

variable {V : Finset Triple} {U T : ℝ} {w : Triple → ℂ}

/-- Two divisor coordinates determine a triple in each positive level. -/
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

/-- Cauchy–Schwarz controls the ordinary mass of the clustered column. -/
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

/-- Expanding the cluster restores the sum over the original labels. -/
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

end ChenSwitch.Double

end PartDoubleClusterBase

section PartDoublePairs

open Erdos287 Erdos287.ClassicalDI Erdos287.PairPrimeMoment
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open TwinSwitch.RChenETwo Finset

namespace ChenSwitch.Double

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
        MellinBudget.chenTwistCost ξ^2 * E) :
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
  rw [← mul_sum,hf,mul_left_comm (MellinBudget.chenTwistCost ξ ^ 2)]
  exact mul_le_mul_of_nonneg_left (hA C P Y ξ) (sq_nonneg _)

end
end ChenSwitch.Double

end PartDoublePairs

section PartDoubleCluster

open Erdos287 Erdos287.ClassicalDI Erdos287.PairPrimeMoment
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open TwinSwitch.RChenETwo Finset

namespace ChenSwitch.Double
open ChenSwitch.Additive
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
        MellinBudget.chenTwistCost ξ^2 * E) :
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
end ChenSwitch.Double

end PartDoubleCluster

section PartDoublePhysical

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.PairPrimeMoment
open TwinSwitch.RChenETwo Finset

namespace ChenSwitch.Double
open ChenSwitch.Additive
noncomputable section

/-- One frequency window in the physical kernel with the chosen exceptional height. -/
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
end ChenSwitch.Double

end PartDoublePhysical

section PartDoubleAbsorb

open Filter TwinSwitch.RChenDisp Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

namespace ChenSwitch.Double
open ChenSwitch.Additive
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
end ChenSwitch.Double

end PartDoubleAbsorb

section PartDoubleSelect

namespace ChenSwitch.Double
open ChenSwitch.Additive
noncomputable section

variable {G L P D T U F : ℝ} {a H : ℕ} {V : Finset Triple}

/-- The exceptional height, the induced gain and the column cost factor at a given scale. -/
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
end ChenSwitch.Double

end PartDoubleSelect

section PartDoubleSelected

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open TwinSwitch.RChenETwo Finset

namespace ChenSwitch.Double
noncomputable section

/-- Choose between the two exceptional heights and pay the resulting spectral bound. -/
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
end ChenSwitch.Double

end PartDoubleSelected

section PartDoubleReady

open Filter TwinSwitch.RChenDisp Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

namespace ChenSwitch.Double
open ChenSwitch.Additive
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
end ChenSwitch.Double

end PartDoubleReady

section PartDoubleFinal

open TwinSwitch.RChenETwo TwinSwitch.RChenDisp Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.CorrectedBound

namespace ChenSwitch.Double
noncomputable section

/-- A uniform saving for the positive part of one window at a fixed complementary factor. -/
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
end ChenSwitch.Double

end PartDoubleFinal
