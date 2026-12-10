import Conjectures.Goldbach.Jia1996AlmostAllShortIntervals1over20.PrimeMass

open Finset Filter
open scoped Topology
namespace JiaShort

noncomputable def weightedError (n H : ℕ) : ℝ :=
  |(∑ m ∈ Ioc n (n+H), ArithmeticFunction.vonMangoldt m) - H|

open scoped Classical in
noncomputable def good (X H : ℕ) := (Icc X (2*X)).filter fun n =>
  (1/4:ℝ)*((H:ℝ)/Real.log X) ≤ (((Ioc n (n+H)).filter Nat.Prime).card:ℝ)

open scoped Classical in
noncomputable def bad (X H : ℕ) := (Icc X (2*X)).filter fun n => (1/4:ℝ)*H < weightedError n H

theorem count_cover (X H : ℕ) (hX : 3 ≤ X) (hH : H ≤ X) (hH0 : 0 < H) :
    (X:ℝ) ≤ ((good X H).card:ℝ) + ((bad X H).card:ℝ) +
      4*(Chebyshev.psi (3*X)-Chebyshev.theta (3*X)) := by
  classical
  let P := (Icc X (2*X)).filter fun n => (H:ℝ)/4 < excess n H
  have incl : Icc X (2*X) ⊆ (good X H ∪ bad X H) ∪ P := by
    intro n hn
    by_cases he : (1/4:ℝ)*H < weightedError n H
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,he⟩))
    by_cases hp : (H:ℝ)/4 < excess n H
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hp⟩)
    apply mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,?_⟩))
    let I := Ioc n (n+H)
    let S := I.filter Nat.Prime
    have splitSum : (∑ m ∈ I, ArithmeticFunction.vonMangoldt m) =
        (∑ m ∈ S, Real.log m) + excess n H := by
      unfold excess
      rw [Finset.sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      by_cases hm : m.Prime <;> simp [proper, hm, ArithmeticFunction.vonMangoldt_apply_prime]
    have x1 : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have lpos := Real.log_pos x1
    have ub : (∑ m ∈ S, Real.log m) ≤ (S.card:ℝ)*(2*Real.log X) := calc
      _ ≤ ∑ _ ∈ S, 2*Real.log X := by
        apply sum_le_sum
        intro m hm
        have h := mem_Ioc.mp (mem_filter.mp hm).1
        have hn' := (mem_Icc.mp hn).2
        have hx3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
        have hl := Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
          (show (m:ℝ) ≤ 3*(X:ℝ) by exact_mod_cast (show m ≤ 3*X by omega))
        rw [Real.log_mul (by norm_num) (by linarith)] at hl
        linarith
      _ = _ := by simp
    have low := (abs_le.mp (le_of_not_gt he)).1
    change -((1/4:ℝ)*H) ≤ (∑ m ∈ I, ArithmeticFunction.vonMangoldt m) - H at low
    rw [splitSum] at low
    change (1/4:ℝ)*((H:ℝ)/Real.log X) ≤ (S.card:ℝ)
    rw [← mul_div_assoc,div_le_iff₀ lpos]
    linarith [le_of_not_gt hp]
  have hd := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have hpair := Finset.card_union_le (good X H) (bad X H)
  have hnat : X ≤ (good X H).card+(bad X H).card+P.card := by
    rw [Nat.card_Icc] at hd
    omega
  have hreal : (X:ℝ) ≤ ((good X H).card:ℝ)+((bad X H).card:ℝ)+(P.card:ℝ) := by exact_mod_cast hnat
  exact hreal.trans (by linarith only [high_excess X H hH hH0])

theorem density (α : ℝ) (ha : 0 < α) (ha1 : α < 1)
    (hw : Tendsto (fun X : ℕ => ((bad X ⌊(X:ℝ)^α⌋₊).card:ℝ)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((good X ⌊(X:ℝ)^α⌋₊).card:ℝ)/X) atTop (𝓝 1) := by
  have xTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have triple : Tendsto (fun X : ℕ => 3*(X:ℝ)) atTop atTop := xTop.const_mul_atTop (by norm_num)
  have small : Tendsto (fun X : ℕ => 4*(Chebyshev.psi (3*X)-Chebyshev.theta (3*X))/(X:ℝ)) atTop (𝓝 0) := by
    have hh := (Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp triple).const_mul 12
    simpa only [mul_zero] using hh.congr (fun X => by
      change 12*((Chebyshev.psi (3*X)-Chebyshev.theta (3*X))/(3*(X:ℝ))) = _
      ring)
  have low := (tendsto_const_nhds (x := (1:ℝ))).sub hw |>.sub small
  have upper := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp xTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using low) (by simpa using upper)
  · filter_upwards [eventually_ge_atTop 3] with X hX
    let H := ⌊(X:ℝ)^α⌋₊
    have x1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have xp : (0:ℝ) < X := by linarith
    have Hle : H ≤ X := Nat.floor_le_of_le (by simpa using Real.rpow_le_rpow_of_exponent_le x1 ha1.le)
    have Hpos : 0 < H := Nat.floor_pos.mpr (Real.one_le_rpow x1 ha.le)
    have h := (div_le_div_iff_of_pos_right xp).mpr (count_cover X H hX Hle Hpos)
    rw [div_self xp.ne',add_div,add_div] at h
    change 1 - ((bad X H).card:ℝ)/X - _ ≤ ((good X H).card:ℝ)/X
    linarith
  · filter_upwards [eventually_ge_atTop 1] with X hX
    let H := ⌊(X:ℝ)^α⌋₊
    have hc : (good X H).card ≤ (Icc X (2*X)).card := card_filter_le _ _
    rw [Nat.card_Icc] at hc
    have hb : (good X H).card ≤ X+1 := by omega
    have xp : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    change ((good X H).card:ℝ)/X ≤ 1+(X:ℝ)⁻¹
    rw [div_le_iff₀ xp]
    have := inv_mul_cancel₀ xp.ne'
    have hbr : ((good X H).card:ℝ) ≤ (X:ℝ)+1 := by exact_mod_cast hb
    linarith

end JiaShort
