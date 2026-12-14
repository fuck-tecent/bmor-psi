import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SquareFibers

/- The linear ideal count and the power-saving conversion use
   Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIReduction
   (commit 2089407, Apache-2.0). -/

namespace RadicalSieve
open Finset NumberField Filter MaynardComparison MaynardIdealSifting MaynardHighDegree
open CMGold hiding scale
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n H z : ℕ} {a c τ : ℝ}
variable {I D : Ideal (𝓞 K)}

private theorem ball_linear (L : Type) [Field L] [NumberField L] :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 ≤ Y → ((idealBall L ⌊Y⌋₊).card:ℝ) ≤ C*Y := by
  obtain ⟨C,hC,h⟩ := ball_count_real L
  have hr := dedekindZeta_residue_pos L
  refine ⟨dedekindZeta_residue L+C,add_pos hr hC,fun Y hY => ?_⟩
  by_cases h1 : 1 ≤ Y
  · have hpow : Y^(1-saving L) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self 1 (saving_pos L).le)).trans_eq (Real.rpow_one Y)
    rw [add_mul]
    apply sub_le_iff_le_add'.mp
    exact (le_abs_self _).trans ((h Y hY).trans (mul_le_mul_of_nonneg_left hpow hC.le))
  · have hz : idealBall L ⌊Y⌋₊ = ∅ := by
      rw [Nat.floor_eq_zero.mpr (not_le.mp h1)]
      apply eq_empty_iff_forall_notMem.mpr
      intro I hi
      obtain ⟨hne,hbound⟩ := mem_idealBall.mp hi
      exact hne (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hbound))
    rw [hz,card_empty,Nat.cast_zero]
    positivity

def covered (W : Finset (Ideal (𝓞 K))) (z : ℕ) (Y : ℝ) :=
  W.filter fun I => ∃ D, D ∣ I ∧ flagged z D ∧ Y^2 ≤ (D.absNorm:ℝ)

theorem union_bound (W : Finset (Ideal (𝓞 K))) (z : ℕ) (Y : ℝ) {U : ℕ}
    (hw : W ⊆ idealBall K U) :
    let S := (idealBall K U).filter fun D => flagged z D ∧ Y^2 ≤ (D.absNorm:ℝ)
    ((covered W z Y).card:ℝ) ≤ ∑ D ∈ S, (((idealBall K U).filter fun I => D ∣ I).card:ℝ) := by
  intro S
  have hs : covered W z Y ⊆ S.biUnion (fun D => (idealBall K U).filter (fun I => D ∣ I)) := by
    intro I hi
    obtain ⟨hi,D,hd,hD,hy⟩ := mem_filter.mp hi
    obtain ⟨h₀,h₁⟩ := mem_idealBall.mp (hw hi)
    have hN := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h₀))
      (map_dvd Ideal.absNorm hd)
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr
      ⟨mem_idealBall.mpr ⟨hD.1,hN.trans h₁⟩,hD,hy⟩,mem_filter.mpr ⟨hw hi,hd⟩⟩
  exact_mod_cast (card_le_card hs).trans card_biUnion_le

theorem covered_bound (K : Type) [Field K] [NumberField K] (n : ℕ)
    (a : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H → ∀ z : ℕ, ∀ t : ℝ, 0 ≤ t →
      ((covered (window K n a c H) z ((H:ℝ)^t)).card:ℝ) ≤ C * (H:ℝ)^((n:ℝ)-t) := by
  obtain ⟨A,hA,hball⟩ := ball_linear K
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (fiberSize_pos K)
  refine ⟨A*c*((fiberSize K:ℝ)*8),by positivity,?_⟩
  intro H hH z t ht
  let U := c*(H:ℝ)^n
  let Y := (H:ℝ)^t
  have hH' : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr hH
  have hx := zero_lt_one.trans_le hH'
  have hu : 0 < U := by unfold U; positivity
  have hy : 1 ≤ Y := Real.one_le_rpow hH' ht
  let S := (idealBall K ⌊U⌋₊).filter fun D => flagged z D ∧ Y^2 ≤ (D.absNorm:ℝ)
  have hS (D) (hd : D ∈ S) : flagged z D := (mem_filter.mp hd).2.1
  have hm := square_mass S hy (fun D => 1/(D.absNorm:ℝ)) hS (by
    intro D hd p hp _ hsq
    have h₁ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have h₂ : 0 < Y := zero_lt_one.trans_le hy
    have h₃ := Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (hS D hd).1)) hsq
    exact ⟨one_div_le_one_div_of_le (by positivity) (mem_filter.mp hd).2.2,
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h₃)⟩)
  apply (union_bound (window K n a c H) z Y
    (U:=⌊U⌋₊) (show window K n a c H ⊆ idealBall K ⌊U⌋₊ from sdiff_subset)).trans
  calc
    _ ≤ ∑ D ∈ S, A * U * (1/(D.absNorm:ℝ)) := by
      apply sum_le_sum
      intro D hD
      rw [ball_multiples_eq K hu.le (hS D hD).1]
      exact (hball _ (div_nonneg hu.le (Nat.cast_nonneg _))).trans_eq (by ring)
    _ = A*U * ∑ D ∈ S, 1/(D.absNorm:ℝ) := (mul_sum ..).symm
    _ ≤ A*U * ((fiberSize K:ℝ)*8/Y) := mul_le_mul_of_nonneg_left hm (mul_pos hA hu).le
    _ = _ := by rw [Real.rpow_sub hx,Real.rpow_natCast]; unfold U Y; ring

theorem bad_covered (W : Finset (Ideal (𝓞 K))) (hW : ∀ I ∈ W, I ≠ ⊥)
    (H : ℕ) (τ : ℝ) :
    W.filter (bad (cutoff H τ)) ⊆ covered W (cutoff H τ) ((H:ℝ)^τ) := by
  intro I hi
  obtain ⟨h,hb⟩ := mem_filter.mp hi
  obtain ⟨D,hd,hD⟩ := square_witness (hW _ h) hb
  refine mem_filter.mpr ⟨h,D,hd,hD,?_⟩
  obtain ⟨h₀,p,_,hp,hsq,_⟩ := hD
  have h₁ : (H:ℝ)^τ < p := (Nat.floor_lt (by positivity)).mp hp
  have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h₀)) hsq
  exact (pow_le_pow_left₀ (by positivity) h₁.le 2).trans (by exact_mod_cast h₂)

theorem bad_window_limit (K : Type) [Field K] [NumberField K] (n : ℕ)
    (a : ℝ) (hc : 0 < c) (hτ : 0 < τ) :
    negligible n (fun H => (((window K n a c H).filter (bad (cutoff H τ))).card:ℝ)) := by
  obtain ⟨C,_,h⟩ := covered_bound K n a hc
  apply saving_limit n (fun H => ((window K n a c H).filter (bad (cutoff H τ))).card) hτ
    (C:=C)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
  have hs := bad_covered (window K n a c H)
    (fun _ hi => (mem_idealBall.mp (mem_sdiff.mp hi).1).1) H τ
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (h H hH _ τ hτ.le)

theorem large_window_limit (K : Type) [Field K] [NumberField K] (a τ : ℝ)
    (hc : 0 < c) {k : ℕ} (h3 : 3*k < n) :
    negligible (n-k) (fun H =>
      ((covered (window K n a c H) (cutoff H τ) ((H:ℝ)^((n:ℝ)/3))).card:ℝ)) := by
  obtain ⟨C,_,h⟩ := covered_bound K n a hc
  have h₀ : 0 < (n:ℝ)/3-k := by
    have h₁ : 3*(k:ℝ) < n := by exact_mod_cast h3
    linarith
  apply saving_limit (n-k)
    (fun H => (covered (window K n a c H) (cutoff H τ) ((H:ℝ)^((n:ℝ)/3))).card) h₀
    (C:=C)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with H hH
  rw [Nat.cast_sub (show k ≤ n by omega),
    show (n:ℝ) - k - ((n:ℝ)/3-k) = n - (n:ℝ)/3 by ring]
  exact h H hH _ _ (by positivity)


end
end RadicalSieve
