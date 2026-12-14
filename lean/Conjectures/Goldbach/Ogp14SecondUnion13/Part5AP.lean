import Conjectures.Goldbach.Dirichlet1837PrimesInApReciprocalDivergence

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry

-- A log-power lower endpoint and a positive-power upper endpoint give an
-- arbitrarily large difference of double logarithms, even after rounding.
lemma ap_gap (M : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      let L := ⌊(log X)^10⌋₊
      let U := ⌊(X:ℝ)^((1:ℝ)/24)⌋₊
      3 ≤ L ∧ L ≤ U ∧ M ≤ log (log U) - log (log L) := by
  let z := max 1 (exp M)
  have hz : 1 ≤ z := le_max_left _ _
  have hz0 : 0 < z := by linarith
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := (tendsto_exp_mul_div_rpow_atTop (10*z) (1/24) (by norm_num)).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 3),
    hd.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with X h3 hg hx
  intro L U
  have hlog : 3 ≤ log X := h3
  have hl : 3 ≤ L := Nat.le_floor (by
    norm_num
    exact hlog.trans (le_self_pow₀ (by linarith) (by decide)))
  have hl3 : (3:ℝ) ≤ L := by exact_mod_cast hl
  have hl1 : (1:ℝ) ≤ L := by linarith
  have hlow : (L:ℝ)^z ≤ ((log X)^10)^z :=
    rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hz0.le
  have hlg : 0 < log X := by linarith
  have hbound : 2 * ((log X)^10)^z ≤ (X:ℝ)^((1:ℝ)/24) := by
    simp only [Function.comp_apply] at hg
    rw [← rpow_natCast_mul hlg.le, rpow_def_of_pos (by positivity : 0 < (X:ℝ)),
      mul_comm (log _)]
    norm_num
    exact (le_div_iff₀ (by positivity : 0 < (log X)^(10*z))).mp hg
  have hu : (L:ℝ)^z ≤ U := by
    have ht' : (X:ℝ)^((1:ℝ)/24) < (U:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [one_le_rpow hl1 hz0.le]
  have hl0 : 0 < (L:ℝ) := by linarith
  have hlpos : 0 < log L := log_pos (by linarith)
  have hcomp := log_le_log (rpow_pos_of_pos hl0 z) hu
  rw [log_rpow hl0] at hcomp
  have hs := log_le_log (mul_pos (exp_pos M) hlpos)
    ((mul_le_mul_of_nonneg_right (show exp M ≤ z from le_max_right _ _) hlpos.le).trans hcomp)
  rw [log_mul (exp_pos _).ne' hlpos.ne', log_exp] at hs
  exact ⟨hl,Nat.cast_le.mp ((self_le_rpow_of_one_le hl1 hz).trans hu),by linarith only [hs]⟩

lemma ap_mertens : Tendsto (fun X : ℕ => ∑ q ∈ (Nat.primesLE ⌊(X:ℝ)^((1:ℝ)/24)⌋₊ \
    Nat.primesLE ⌊(log X)^10⌋₊).filter (fun q => q % 8 = 5), (q:ℝ)⁻¹) atTop atTop := by
  let S := fun N : ℕ => (Nat.primesLE N).filter (fun q => q % 8 = 5)
  obtain ⟨C,_,hc⟩ := (Conjectures.Goldbach.Dirichlet1837Aux.main
    (fun _ _ => inferInstance) 8 5 (by decide) (by decide)).2
  have hbound (N : ℕ) (hN : 3 ≤ N) :
      |(∑ q ∈ S N, (q:ℝ)⁻¹) - 1/4 * log (log N)| ≤ C := by
    have hs : S N = (Icc 2 N).filter
        (fun q : ℕ => Nat.Prime q ∧ Nat.mod q 8 = Nat.mod 5 8) := by
      ext q
      simp only [S,mem_filter,Nat.mem_primesLE,mem_Icc]
      exact ⟨fun h => ⟨⟨h.1.2.two_le,h.1.1⟩,h.1.2,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩⟩
    rw [hs]
    simpa only [show Nat.totient 8 = 4 by decide,Nat.cast_ofNat,one_div] using hc N hN
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [ap_gap (4*(M+2*C))] with X h
  let L := ⌊(log X)^10⌋₊
  let U := ⌊(X:ℝ)^((1:ℝ)/24)⌋₊
  obtain ⟨hl,hu,hgap⟩ := h
  have hs : S L ⊆ S U := filter_subset_filter _ (Nat.primesLE_mono hu)
  have he : (Nat.primesLE U \ Nat.primesLE L).filter (fun q => q % 8 = 5) = S U \ S L := by
    ext q
    constructor
    · intro h
      obtain ⟨h,hmod⟩ := mem_filter.mp h
      obtain ⟨hq,hn⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hq,hmod⟩,fun e => hn (mem_filter.mp e).1⟩
    · intro h
      obtain ⟨hq,hn⟩ := mem_sdiff.mp h
      obtain ⟨hp,hmod⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,fun hl => hn (mem_filter.mpr ⟨hl,hmod⟩)⟩,hmod⟩
  rw [he, sum_sdiff_eq_sub hs]
  linarith only [(abs_le.mp (hbound L hl)).2, (abs_le.mp (hbound U (hl.trans hu))).1,hgap]

end SecondUnion.Geometry
end
