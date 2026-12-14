import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.PoolMass

open private ASingle.Atypical.pool_count from Conjectures.Goldbach.Anon03Single.AsAtypicalPools
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


open ChowlaPoolTypeI ASingle

structure Fit (z : Params) (H : ℕ) : Prop where
  l : 2 ≤ z.L
  c : 2 ≤ z.c
  e : 0 < z.κ
  e1 : z.κ < 1
  lH : z.L ≤ Real.log H
  uH : Real.log H ≤ 2*z.L
  gap : 1 ≤ (1/2-z.κ/4-z.θ) * z.U

variable {z : Params} {H : ℕ}

lemma Fit.hl (h : Fit z H) : 1 ≤ z.L := by linarith [h.l]

lemma Fit.bottom (h : Fit z H) : (Real.log H)^(z.κ/8) ≤ z.L^z.κ := by
  have h0 := zero_lt_one.trans_le h.hl
  have hp : Real.log H ≤ z.L^(2:ℝ) := by
    rw [Real.rpow_two]
    exact h.uH.trans (by nlinarith [h.l])
  have hk := h.e
  apply (Real.rpow_le_rpow (h0.le.trans h.lH) hp (by positivity : 0 ≤ z.κ/8)).trans
  rw [← Real.rpow_mul h0.le]
  exact Real.rpow_le_rpow_of_exponent_le h.hl (by linarith)

lemma Fit.top (h : Fit z H) : z.L^z.θ ≤ poolBound z.κ H (poolB z.κ H) := by
  have h0 := zero_lt_one.trans_le h.hl
  have hl := h.hl.trans h.lH
  have hb := (ASingle.Atypical.pool_count h.e h.e1 hl).2
  have hu := Real.log_le_log h0 h.lH
  have hj := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/2-z.κ/4 by linarith [h.e1])
  have hw : z.L^z.θ ≤ (2:ℝ)^(poolB z.κ H) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow h0,Real.log_pow]
    have hx := h.gap
    unfold Params.U at hx
    linarith only [hx,hb,hj]
  exact hw.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hl (by linarith [h.e] : 0 ≤ z.κ/8)))

lemma pool_exists {e : ℝ} {p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ H)
    (lo : Real.exp ((Real.log H)^(e/8)) < p) (m : ℕ)
    (hi : (p:ℝ) ≤ Real.exp (poolBound e H m)) :
    ∃ j < m, p ∈ poolH e H j := by
  induction m with
  | zero =>
    simp only [poolBound,pow_zero,one_mul] at hi
    exact False.elim (lo.not_ge hi)
  | succ m ih =>
    rcases le_or_gt (p:ℝ) (Real.exp (poolBound e H m)) with h|h
    · obtain ⟨j,hj,hp⟩ := ih h
      exact ⟨j,by omega,hp⟩
    have he : poolBound e H (m+1) = 2 * poolBound e H m := by
      unfold poolBound
      rw [pow_succ]
      ring
    rw [he] at hi
    exact ⟨m,by omega,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.exp_nonneg _)).mpr h,Nat.le_floor hi⟩,hp,hd⟩⟩

lemma Fit.pool (h : Fit z H) {p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ H) (hb : z.band p) :
    ∃ j < poolB z.κ H, p ∈ poolH z.κ H j := by
  obtain ⟨i,hi⟩ := hb
  let w := (8*z.c)^i * z.L^z.κ
  change z.c*w ≤ z.L^z.θ ∧ Real.exp w < p ∧ (p:ℝ) ≤ Real.exp (z.c*w) at hi
  have hlow : z.L^z.κ ≤ w :=
    le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans h.hl) _)
      (one_le_pow₀ (by linarith [h.c]))
  exact pool_exists hp hd ((Real.exp_le_exp.mpr (h.bottom.trans hlow)).trans_lt hi.2.1)
    _ (hi.2.2.trans (Real.exp_le_exp.mpr (hi.1.trans h.top)))

def skip (z : Params) (g : ℕ → ℂ) (H k n : ℕ) : Prop := z.forced g ∧ Typical z.κ H k n

lemma Fit.cover (h : Fit z H) {k : ℕ} (hk : 1 ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ H) {g : ℕ → ℂ} {n : ℕ} (hn : ¬ skip z g H k n) :
    ∃ S ∈ sets z.κ H k, Avoid z g P S n := by
  by_cases hg : z.forced g
  · let J := (range (poolB z.κ H)).filter (fun j => hitH z.κ H j n)
    have hJ : J ∈ Atypical.options z.κ H k :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge (fun ht => hn ⟨hg,ht⟩)⟩
    refine ⟨J.biUnion (poolH z.κ H),mem_image_of_mem _ hJ,?_⟩
    intro p hpp hd _ hb
    obtain ⟨j,hj,hj'⟩ := h.pool (hp p hpp).1 (hp p hpp).2 hb
    have ht := (hitH_iff_exists_poolH z.κ H j n).mpr ⟨p,hj',hd⟩
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,ht⟩,hj'⟩
  have hJ : ∅ ∈ Atypical.options z.κ H k :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp; omega⟩
  exact ⟨_,mem_image_of_mem _ hJ,fun _ _ _ he => False.elim (hg he)⟩
end Ogp.Amp
