import Mathlib
import Conjectures.Goldbach.BloomMaynard2022SarkozyNoSquareDifferences.Main

/- The square-difference power bound and helper modules are adapted from OpenAI math,
   revision 231fff3d84657fd4e36282e32c099d048bbe6b68, distributed under Apache-2.0.
   The final argument translates the interval and weakens the exponent to the frozen bound. -/

open Finset Filter

theorem Conjectures.Goldbach.BloomMaynard2022SarkozyNoSquareDifferences : (letI := Classical.propDecidable;
∃ (c_bm C_bm : ℝ) (N₀ : ℕ),
  0 < c_bm ∧ 0 < C_bm ∧ 30 ≤ N₀ ∧
  ∀ (N : ℕ) (A : Finset ℕ),
    N₀ ≤ N → A ⊆ Finset.Icc 1 N →
    (∀ a ∈ A, ∀ b ∈ A, ∀ m : ℕ, 1 ≤ m → a + m ^ 2 ≠ b) →
    (A.card : ℝ) ≤
      C_bm * (N : ℝ) *
        ((Real.log (N : ℝ)) ^
          (-c_bm * Real.log (Real.log (Real.log (N : ℝ)))))) := by
  classical
  obtain ⟨c,C,hc,hcount⟩ := OAI.SquareDifference.nat_power_saving
  have hbudget := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound hc
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    ((hlog.eventually hbudget).and ((Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1))
  let C' := max 1 C
  refine ⟨1,C',max 30 K,by norm_num,lt_of_lt_of_le zero_lt_one (le_max_left ..),le_max_left ..,?_⟩
  intro N A hn hA hf
  have hN := (le_max_left 30 K).trans hn
  obtain ⟨hsmall,hll⟩ := hK N ((le_max_right 30 K).trans hn)
  change 1 ≤ Real.log (Real.log (N:ℝ)) at hll
  have hn1 : (1:ℝ)<N := by exact_mod_cast (by omega : 1<N)
  have hn0 := zero_lt_one.trans hn1
  have hl := Real.log_pos hn1
  have hll0 : 0 < Real.log (Real.log (N:ℝ)) := by linarith
  have hsq : (Real.log (Real.log N))^2 ≤ c * Real.log N := by
    simpa only [Function.comp_apply,Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (Real.log (N:ℝ)))),
      abs_of_pos hl] using hsmall
  have hprod : Real.log (Real.log N) * Real.log (Real.log (Real.log N)) ≤ c * Real.log N := by
    have hh := Real.log_le_sub_one_of_pos hll0
    nlinarith [mul_le_mul_of_nonneg_left hh hll0.le]
  let B := A.image (fun n => n-1)
  have hB : B ⊆ range N := by
    intro k hk
    obtain ⟨n,hnA,rfl⟩ := mem_image.mp hk
    have hh := mem_Icc.mp (hA hnA)
    exact mem_range.mpr (by omega)
  have hfree : OAI.SquareDifference.NatSquareFree B := by
    intro a ha b hb m hm hab
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have h1 := (mem_Icc.mp (hA hu)).1
    have h2 := (mem_Icc.mp (hA hv)).1
    exact hf u hu v hv m hm (by omega)
  have hcard : B.card = A.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have h1 := (mem_Icc.mp (hA ha)).1
    have h2 := (mem_Icc.mp (hA hb)).1
    change a-1=b-1 at he
    omega
  have hbound := hcount N (by omega) B hB hfree
  rw [hcard] at hbound
  have hexp : (N:ℝ)^(-c) ≤ (Real.log (N:ℝ))^(-(1:ℝ)*Real.log (Real.log (Real.log N))) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hl]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ C * (N:ℝ)^(1-c) := hbound
    _ ≤ C' * (N:ℝ)^(1-c) := by gcongr; exact le_max_right ..
    _ = C' * N * (N:ℝ)^(-c) := by rw [sub_eq_add_neg,Real.rpow_add hn0,Real.rpow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg (le_trans zero_le_one (le_max_left ..)) hn0.le)
