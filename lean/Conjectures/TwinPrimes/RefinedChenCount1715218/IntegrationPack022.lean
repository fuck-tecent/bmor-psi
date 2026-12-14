import Conjectures.TwinPrimes.RefinedChenCount1715218.IntegrationPack005
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack006
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenSquaresCount
import Conjectures.TwinPrimes.RefinedChenCount1715218.CoverPack012
import Conjectures.TwinPrimes.RefinedChenCount1715218.AnglePack014
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack019
import Conjectures.TwinPrimes.RefinedChenCount1715218.NormalPack021

section ReboundIntegrationPack007

open Finset Filter Real ChenCore
open scoped Classical

namespace Chen1715.Join

private theorem square_to_complement {X p : ℕ} (hX : 2 ≤ X) (hXpow : (2:ℝ) ≤ (X:ℝ)^(1/20:ℝ)) (hp : p ≤ X) {r : ℕ}
    (hr : ((X:ℝ)^Base.z) ≤ r) (hd : r^2 ∣ p+2) :
    X-p ∈ ChenMass.squareCost (X+2) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hle : ((X+2:ℕ):ℝ) ≤ (X:ℝ)^((21/20:ℝ)) := by
    have hsub : ((X+2:ℕ):ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show X+2 ≤ 2*X by omega)
    refine hsub.trans ?_
    have hh := mul_le_mul_of_nonneg_right hXpow hx₀.le
    calc
      2*(X:ℝ) ≤ (X:ℝ)^(1/20:ℝ)*(X:ℝ) := hh
      _ = _ := by
        calc
          (X:ℝ)^(1/20:ℝ)*(X:ℝ) = (X:ℝ)^(1/20:ℝ)*(X:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
  have hr' : (((X+2:ℕ):ℝ)^(1/10:ℝ)) ≤ r := by
    refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans ?_
    rw [← Real.rpow_mul hx₀.le]
    convert hr using 1 <;> norm_num [Base.z]
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr ⟨r,hr',?_⟩⟩
  rwa [show X+2-(X-p) = p+2 by omega]

private theorem square_card {X : ℕ} (hX : 2 ≤ X) (hXpow : (2:ℝ) ≤ (X:ℝ)^(1/20:ℝ)) :
    (squareLoss X).card ≤ (ChenMass.squareCost (X+2)).card + 1 := by
  let E := (squareLoss X).erase 2
  have hs : squareLoss X ⊆ E ∪ {2} := by
    intro p hp
    by_cases h : p = 2
    · exact mem_union_right E (mem_singleton.mpr h)
    · exact mem_union_left _ (mem_erase.mpr ⟨h,hp⟩)
  have hE : E.card ≤ (ChenMass.squareCost (X+2)).card := by
    refine card_le_card_of_injOn (fun p => X-p) ?_ ?_
    · intro p hp
      obtain ⟨h₂,hp⟩ := mem_erase.mp hp
      obtain ⟨hp, h | ⟨r,hr,hd⟩⟩ := mem_filter.mp hp
      · exact (h₂ h).elim
      · exact square_to_complement hX hXpow (by have := mem_range.mp hp; omega) hr hd
    · intro p hp q hq h
      have hp := mem_range.mp (mem_filter.mp (mem_erase.mp hp).2).1
      have hq := mem_range.mp (mem_filter.mp (mem_erase.mp hq).2).1
      change X-p = X-q at h
      omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by simpa using Nat.add_le_add_right hE 1))

theorem square_loss_upper :
    ∀ᶠ X : ℕ in atTop, ((squareLoss X).card : ℝ) ≤ (1/10000:ℝ)*Tail.scale X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ChenMass.square_small
  have hr := (tendsto_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max T 20), hr.eventually_ge_atTop (2:ℝ),
    Tail.tendsto_scale.eventually_ge_atTop (25000:ℝ)] with X hX hpow hS
  have hTX : T ≤ X+2 := by omega
  have h₂₀ : 20 ≤ X := by omega
  have h₂ : 2 ≤ X := by omega
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hl := log_pos hx
  have hln := Real.log_le_log (zero_lt_one.trans hx)
    (show (X:ℝ) ≤ ((X+2:ℕ):ℝ) by exact_mod_cast (show X ≤ X+2 by omega))
  have hnum : ((X+2:ℕ):ℝ) ≤ (11/10:ℝ)*(X:ℝ) := by
    have h : (20:ℝ) ≤ X := by exact_mod_cast h₂₀
    push_cast
    linarith only [h]
  have htail : ((1/20000:ℝ)*(X+2:ℕ))/log ((X+2:ℕ):ℝ)^2 ≤
      (11/200000:ℝ)*Tail.scale X := by
    have hconst : (1:ℝ) ≤ 2*Tail.twinConstant := by
      change (1:ℝ) ≤ 2*ChenCore.twinConst
      linarith only [ChenCore.twinConst_ge_half]
    unfold Tail.scale
    rw [← mul_div_assoc]
    apply div_le_div₀ (by positivity)
    · have ha := mul_le_mul_of_nonneg_left hnum (show (0:ℝ) ≤ 1/20000 by norm_num)
      have hb := mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg (α:=ℝ) X)
      linarith only [ha,hb]
    · exact sq_pos_of_pos hl
    · exact pow_le_pow_left₀ hl.le hln _
  have hcard : ((squareLoss X).card:ℝ) ≤ (ChenMass.squareCost (X+2)).card + 1 := by
    exact_mod_cast square_card h₂ hpow
  linarith only [hcard,(hT (X+2) hTX).trans htail,hS]

end Chen1715.Join

end ReboundIntegrationPack007

section ReboundCoverPack015

open Filter Real ChenCore
open scoped Classical Topology

namespace Chen1715.Cover

theorem eventually_source_weighted :
    ∀ᶠ X : ℕ in atTop, ((sourcePrimes X false).card:ℝ) + 2*((sourcePrimes X true).card:ℝ) ≤
      (7693/5000:ℝ)*referenceMass X := by
  let L := slabTotal (Angle.grid false) (Angle.slab false)
  let U := slabTotal (Angle.grid true) (Angle.slab true)
  let δ : ℝ := (7693/5000-L-2*U)/3
  have hGap : L+2*U < (7693/5000:ℝ) := Angle.total
  have hδ : 0 < δ := by unfold δ; linarith only [hGap]
  filter_upwards [eventual_cover_upper _ _ false (Angle.covers false) (Angle.price false) hδ,
    eventual_cover_upper _ _ true (Angle.covers true) (Angle.price true) hδ] with X hL hU
  change ((sourcePrimes X false).card:ℝ) ≤ referenceMass X*(L+δ) at hL
  change ((sourcePrimes X true).card:ℝ) ≤ referenceMass X*(U+δ) at hU
  calc
    _ ≤ referenceMass X*(L+δ)+2*(referenceMass X*(U+δ)) := by
      exact add_le_add hL (mul_le_mul_of_nonneg_left hU (by norm_num))
    _ = _ := by unfold δ; ring

end Chen1715.Cover

end ReboundCoverPack015

section ReboundIntegrationPack022

open Finset Filter Real
open scoped Classical

namespace Chen1715.Join

private theorem sum_member {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) (w : ℝ) :
    (∑ p ∈ B, if p ∈ A then w else 0) = (A.card:ℝ)*w := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h, sum_const, nsmul_eq_mul]

private theorem sum_pointBound (X : ℕ) :
    (∑ p ∈ range (X+1), pointBound X p) =
      ((refined X).card:ℝ) + ((Tail.bad X).card:ℝ) +
        ((Cover.sourcePrimes X false).card:ℝ)/2 + ((Cover.sourcePrimes X true).card:ℝ) +
        ((squareLoss X).card:ℝ) := by
  have hA : refined X ⊆ range (X+1) := filter_subset _ _
  have hB : Tail.bad X ⊆ range (X+1) := filter_subset _ _
  have hL : Cover.sourcePrimes X false ⊆ range (X+1) := filter_subset _ _
  have hH : Cover.sourcePrimes X true ⊆ range (X+1) := filter_subset _ _
  have hS : squareLoss X ⊆ range (X+1) := filter_subset _ _
  unfold pointBound
  simp only [sum_add_distrib,sum_member hA,sum_member hB,sum_member hL,sum_member hH,sum_member hS,
    mul_one,mul_one_div]

theorem signal_upper :
    ∀ᶠ X : ℕ in atTop, Normal.signal X ≤
      Real.log X * (((refined X).card:ℝ) + ((Tail.bad X).card:ℝ) +
        ((Cover.sourcePrimes X false).card:ℝ)/2 + ((Cover.sourcePrimes X true).card:ℝ) +
        ((squareLoss X).card:ℝ)) := by
  filter_upwards [eventually_totalExponent,eventually_ge_atTop 2] with X ht hX
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  rw [← sum_pointBound, mul_sum]
  unfold Normal.signal
  apply sum_le_sum
  intro p hp
  by_cases hpr : p.Prime
  · have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
    have hlogp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpr.one_le)
    have hlogpX := log_le_log hp₀
      (show (p:ℝ) ≤ X by exact_mod_cast (show p ≤ X by have := mem_range.mp hp; omega))
    rw [Prime.logPrimeWeight, ite_eq_left hpr]
    exact (mul_le_mul_of_nonneg_left (pointwise hx hp hpr (ht p hp)) hlogp).trans
      (mul_le_mul_of_nonneg_right hlogpX (pointBound_nonneg X p))
  · rw [Prime.logPrimeWeight, ite_eq_right hpr,zero_mul]
    exact mul_nonneg (log_nonneg hx.le) (pointBound_nonneg X p)

theorem eventual_refined
    (hmain : ∀ᶠ X : ℕ in atTop, (1.95180:ℝ)*Tail.scale X*Real.log X ≤ Normal.signal X) :
    ∀ᶠ X : ℕ in atTop, (9/250:ℝ) *Tail.scale X < ((refined X).card:ℝ) := by
  filter_upwards [hmain,signal_upper,Tail.bad_card_upper,Cover.eventually_source_weighted,
    square_loss_upper,eventually_ge_atTop 2] with X hL hU hB hC hS hX
  have hx : 1 < X := by omega
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hl := log_pos hx'
  have htail := Tail.scale_pos hx
  change _ ≤ (7693/5000:ℝ)*Tail.scale X at hC
  have hsum := (le_of_mul_le_mul_left (by simpa only [mul_comm (Real.log X)] using hL.trans hU) hl)
  linarith only [hsum,hB,hC,hS,htail]

theorem target_of_signal
    (hmain : ∀ᶠ X : ℕ in atTop, (1.95180:ℝ)*Tail.scale X*Real.log X ≤ Normal.signal X) :
    (letI := Classical.propDecidable;
    let C₂ : ℝ := ∏' ℓ : Nat.Primes, if 2 < ℓ.1 then 1 - 1 / ((ℓ.1 : ℝ) - 1)^2 else 1;
    let M : ℕ → ℝ := fun X => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2;
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (9 : ℝ) / 250 * M X < (((Finset.range (X + 1)).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
          p + 2 = r * q ∧ r^500000 ≤ q^357609).card : ℝ)) := by
  dsimp only
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventual_refined hmain)
  refine ⟨max 3 T,le_max_left _ _,fun X hX => ?_⟩
  have h := hT X ((le_max_right _ _).trans hX)
  letI := Classical.propDecidable
  have he : refined X = (Finset.range (X+1)).filter (fun p =>
      p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
        p+2 = r*q ∧ r^500000 ≤ q^357609) := by
    unfold refined
    exact Finset.filter_congr_decidable _ _ _
  rw [he] at h
  convert h using 2
  unfold Tail.scale Tail.twinConstant
  congr 3
  apply tprod_congr
  intro ℓ
  by_cases hℓ : 2 < ℓ.val <;> simp only [hℓ, ite_true, ite_false]

end Chen1715.Join

end ReboundIntegrationPack022
