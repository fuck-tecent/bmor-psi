import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridPrice
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Embed
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.FiniteSift
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridCount
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.SieveMass
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Local

/-! A common upper estimate on the two grids of primitive pairs. -/
noncomputable section
namespace PreGcd
open Finset Real Filter
open scoped Classical

theorem grid_upper : ∃ C:ℝ,0<C ∧ ∀ W:ℕ, Suitable W → ∀ᶠ X:ℕ in Filter.atTop,
 (∀ d ∈ unitsTo W X.sqrt, ((low X W d).card:ℝ) ≤
   C * ((X:ℝ)/W) * ((X:ℝ)/d)^2 * loss d / Real.log X ^ 4) ∧
 (∀ v ∈ unitsTo W X.sqrt, ∀ u ∈ unitsTo W (v-1), ((high X W u v).card:ℝ) ≤
   C * ((X:ℝ)/W) * ((X:ℝ)/v) * loss (u*v*(v-u)) / density W / Real.log X ^ 4) := by
  obtain ⟨η,C,hη,hη',hC,hm⟩ := sieve_mass
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  refine ⟨(C+100)*200^4,by positivity,?_⟩
  intro W hw
  let Y := max (max 2 W) N
  have hy : 2 ≤ Y := le_sup_left.trans le_sup_left
  have hwY : W ≤ Y := le_sup_right.trans le_sup_left
  filter_upwards [eventually_ge_atTop (Y^100)] with X hx
  obtain ⟨R,hyR,hrx,hxr⟩ := GridPrice.choose_range hy hx
  have hR := hy.trans hyR
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hmass := hN R ((show N ≤ Y from le_sup_right).trans hyR)
  let z := ⌊(R:ℝ)^η⌋₊
  have hzR : z ≤ R := by
    have hu := (Nat.floor_le (by positivity : 0 ≤ (R:ℝ)^η)).trans
      (Real.rpow_le_rpow_of_exponent_le h1 hη')
    rw [Real.rpow_one] at hu
    exact_mod_cast hu
  have hz : z^16 ≤ X := (Nat.pow_le_pow_left hzR _).trans
    ((pow_le_pow_right₀ (by omega : 1 ≤ R) (by decide : 16 ≤ 100)).trans hrx)
  have hwR : W ≤ X.sqrt := by
    apply Nat.le_sqrt.mpr
    have hw' := hwY.trans hyR
    rw [← sq]
    exact (Nat.pow_le_pow_left hw' _).trans
      ((pow_le_pow_right₀ (by omega : 1 ≤ R) (by decide : 2 ≤ 100)).trans hrx)
  have hwB := GridPrice.range_le_div hR hrx hw.1 hwR
  have estimate {k : ℕ} (hk : k ≤ 3) (B : Fin k → ℕ)
      (bad : (p : ℕ) → (Fin k → ZMod p) → Prop) (hB : ∀ i, R^24 ≤ B i)
      {w D : ℕ} (hw : Suitable w) (hd : 1 ≤ D) (hc : massCond w D (badFrac bad))
      (V : ℝ) (hV : (∏ i, (B i : ℝ)) ≤ V) :
      ((gridSift B z bad).card:ℝ) ≤
        ((C+100)*200^4) * V * loss D / density w / (Real.log X)^4 := by
    have hp : ∀ p ∈ primesTo z, p.Prime ∧ 100 < p ∧
        0 ≤ badFrac bad p ∧ badFrac bad p ≤ 4 / (p:ℝ) := by
      intro p h
      obtain ⟨hi,pr⟩ := mem_filter.mp h
      have hl : 100 < p := (mem_Icc.mp hi).1
      exact ⟨pr,hl,(hc p pr hl).1,(hc p pr hl).2.1⟩
    have hprod : 0 ≤ ∏ i, (B i : ℝ) := by positivity
    have hs := finite_sift (grid B) (hit bad) (primesTo z) (badFrac bad) R
      (∏ i, (B i:ℝ)) hp hR hprod
      (fun s hs hq => grid_count hk B bad hR hB s (fun p h => (hp p (hs h)).1) hq)
    have hpay := GridPrice.price hw.1 hR hrx hxr hC hprod (hmass w D _ hw hd hc)
    have hn := loss_nonneg D
    have hdens : 0 ≤ density w := by unfold density; positivity
    exact (hs.trans hpay).trans (by gcongr)
  constructor
  · intro d hd
    obtain ⟨hd',hcop⟩ := mem_filter.mp hd
    obtain ⟨hd1,hds⟩ := mem_Icc.mp hd'
    have hdB := GridPrice.range_le_div hR hrx hd1 hds
    have hgood : Suitable 1 := by simp [Suitable]
    have he := estimate (by decide : 3 ≤ 3) ![X/W,X/d,X/d] (badLo W d)
      (by intro i; fin_cases i <;> first | exact hwB | exact hdB)
      hgood hd1 (badLo_mass W d hcop) (((X:ℝ)/W)*((X:ℝ)/d)^2) (by
        rw [Fin.prod_univ_three, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul Nat.cast_div_le Nat.cast_div_le
          (Nat.cast_nonneg _) (by positivity)) Nat.cast_div_le (Nat.cast_nonneg _) (by positivity))
    have hlow : ((low X W d).card:ℝ) ≤
        ((gridSift ![X/W,X/d,X/d] z (badLo W d)).card:ℝ) := by exact_mod_cast low_embed hz
    rw [show density 1 = 1 by simp [density], div_one, ← mul_assoc] at he
    exact hlow.trans he
  · intro v hv u hu
    obtain ⟨hv',hcv⟩ := mem_filter.mp hv
    obtain ⟨hu',hcu⟩ := mem_filter.mp hu
    obtain ⟨hv1,hvs⟩ := mem_Icc.mp hv'
    obtain ⟨hu1,huv⟩ := mem_Icc.mp hu'
    have hvB := GridPrice.range_le_div hR hrx hv1 hvs
    have huv' : u < v := by omega
    have hD : 1 ≤ u*v*(v-u) := Nat.mul_pos (Nat.mul_pos hu1 hv1) (Nat.sub_pos_of_lt huv')
    have he := estimate (by decide : 2 ≤ 3) ![X/W,X/v] (badHi W u v)
      (by intro i; fin_cases i <;> first | exact hwB | exact hvB)
      hw hD (badHi_mass W u v hcu hcv huv') (((X:ℝ)/W)*((X:ℝ)/v)) (by
        rw [Fin.prod_univ_two]
        exact mul_le_mul Nat.cast_div_le Nat.cast_div_le (Nat.cast_nonneg _) (by positivity))
    have hhigh : ((high X W u v).card:ℝ) ≤
        ((gridSift ![X/W,X/v] z (badHi W u v)).card:ℝ) := by exact_mod_cast high_embed hz
    rw [← mul_assoc] at he
    exact hhigh.trans he

end PreGcd
