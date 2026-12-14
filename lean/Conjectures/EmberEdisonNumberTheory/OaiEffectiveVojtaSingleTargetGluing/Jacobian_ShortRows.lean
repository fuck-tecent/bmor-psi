import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_AugmentedDiscrepancy
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_GluingSeed
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaShortCongruenceRows.Jacobian_RowTransference
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing.Shared_PolyAction_Bounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

 

private lemma one_add_quarter_pow_four_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 4) ^ 4 ≤ exp x := by
  have hbase : 1 + x / 4 ≤ exp (x / 4) := by
    simpa only [add_comm] using Real.add_one_le_exp (x / 4)
  calc (1 + x / 4) ^ 4 ≤ exp (x / 4) ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
    _ = exp (x / 4) * exp (x / 4) * exp (x / 4) * exp (x / 4) := by ring
    _ = exp (x / 4 + x / 4 + x / 4 + x / 4) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ = exp x := by congr 1; ring

private lemma cube_le_exp_of_ten_pow_ten_le {x : ℝ} (hx : 10 ^ 10 ≤ x) : x ^ 3 ≤ exp x := by
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 10 ^ 10).trans hx
  have hx256 : (256 : ℝ) ≤ x := (by norm_num : (256 : ℝ) ≤ 10 ^ 10).trans hx
  have hfactor : 1 ≤ x / 256 := by
    rw [le_div_iff₀ (by norm_num)]
    simpa only [one_mul] using hx256
  calc x ^ 3 = x ^ 3 * 1 := (mul_one _).symm
    _ ≤ x ^ 3 * (x / 256) := mul_le_mul_of_nonneg_left hfactor (pow_nonneg hx0 3)
    _ = (x / 4) ^ 4 := by ring
    _ ≤ (1 + x / 4) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ ≤ exp x := one_add_quarter_pow_four_le_exp hx0

private lemma nat_ceil_le_add_one_real {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 := by
  exact (Nat.ceil_lt_add_one hx).le

private lemma one_le_abs_cast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

 

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

section
def cut (A : ℝ) : ℝ := exp^[3] A

 
structure Setup (A D κ H c B K : ℝ) : Prop extends Scale B K H where
  hA : 10 ^ 10 ≤ A
  hD : cut A ≤ D
  hκ : κ ≤ 1 / exp^[30] K
  sep : exp (exp (cut A)) ≤ B
  hc : 1 ≤ c
  hc' : c ≤ B / 100

abbrev M := Mon S.τ ⌊cut A⌋₊

 
abbrev Vars := S.σ ⊕ M S ⊕ (M S × M S) ⊕ (M S × M S)

abbrev Vars' := Option (Vars S)

def seed (i : S.σ) : Vars' S := some (.inl i)
def u (i : M S) : Vars' S := some (.inr (.inl i))
def v (i j : M S) : Vars' S := some (.inr (.inr (.inl (i, j))))
def w (i j : M S) : Vars' S := some (.inr (.inr (.inr (i, j))))

 
def atom (x : S.σ → ℤ) : M S → ℤ :=
  x S.b • evalVec _ (x ∘ S.project)

 
def label (L : ℕ) (z : Vars' S → ℤ) : Prop :=
  S.label (z ∘ seed S) ∧
    ∀ i j, z (v S i j) = z (u S i) * atom S (z ∘ seed S) j +
      z none ^ L * z (seed S S.d) * z (w S i j)

def mat (z : Vars' S → ℤ) : Matrix (M S) (M S) ℤ :=
  Matrix.of (fun i j => z (v S i j))

open scoped Classical in
 
structure Target (B K : ℝ) where
  L : ℕ
  hL : L ≤ K * B
  z : Vars' S → ℤ
  good : label S L z
  old : z ∘ seed S = S.z₀
  small : ∀ i, |(z i : ℝ)| ≤ exp (B * H)
  base : (z none : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K))
  T : ℝ
  hT : 1 ≤ T
  hT' : T ≤ B
  value : |(↑(z none ^ L * z (seed S S.d)) : ℝ)| = exp (T * H)
  short : ∀ i j, sizes H z (v S i j) ≤ T - 1 / B
  det : (mat S z).det ≠ 0

end

private def pack (θ : ℤ) (x : S.σ → ℤ) (U : M S → ℤ) (V W : M S → M S → ℤ) :
    Vars' S → ℤ :=
  fun k =>
    k.elim θ (Sum.elim x (Sum.elim U (Sum.elim (Function.uncurry V) (Function.uncurry W))))

variable (g : Setup A D κ H c B K)

 

private lemma cut_ge : A ≤ cut A := tower (Nat.zero_le 3) _

namespace Setup

include g

lemma Apos : 0 < A := lt_of_lt_of_le (by norm_num) g.hA

lemma cut_nonneg : 0 ≤ cut A := g.Apos.le.trans cut_ge

lemma cutB : cut A + 1 ≤ B :=
  (Real.add_one_le_exp _).trans ((le_exp _).trans g.sep)

private lemma gap : (1 + cut A) * A ≤ B / 100 := by
  
  have hX10 : 10 ^ 10 ≤ cut A := g.hA.trans (cut_ge (A := A))
  have h100 : (100 : ℝ) ≤ exp (cut A) :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 10).trans hX10).trans (le_exp _)
  have hsq : exp (cut A) ^ 2 ≤ exp (cut A) ^ 3 / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    calc exp (cut A) ^ 2 * 100 ≤ exp (cut A) ^ 2 * exp (cut A) :=
          mul_le_mul_of_nonneg_left h100 (sq_nonneg _)
      _ = exp (cut A) ^ 3 := by ring
  calc (1 + cut A) * A ≤ (1 + cut A) * cut A :=
        mul_le_mul_of_nonneg_left (cut_ge (A := A)) (by linarith)
    _ ≤ exp (cut A) * exp (cut A) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (cut A)]) (le_exp _)
          g.cut_nonneg (Real.exp_pos _).le
    _ = exp (cut A) ^ 2 := by ring
    _ ≤ exp (cut A) ^ 3 / 100 := hsq
    _ ≤ exp (exp (cut A)) / 100 :=
        div_le_div_of_nonneg_right
          (cube_le_exp_of_ten_pow_ten_le (hX10.trans (le_exp _))) (by norm_num)
    _ ≤ B / 100 := div_le_div_of_nonneg_right g.sep (by norm_num)

private lemma gap' : A ≤ B / 100 :=
  (le_mul_of_one_le_left g.Apos.le (le_add_of_nonneg_right g.cut_nonneg)).trans g.gap

lemma AB : A ≤ B :=
  cut_ge.trans ((le_add_of_nonneg_right zero_le_one).trans g.cutB)

private lemma card_bound : (card (M S) : ℝ) ≤ (cut A + 1) ^ card S.τ := by
  calc
    _ ≤ ((⌊cut A⌋₊ : ℝ) + 1) ^ card S.τ := by exact_mod_cast Mon.card_le S.τ ⌊cut A⌋₊
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.floor_le g.cut_nonneg) _) _

lemma card_vars : card (Vars S) ≤ B := by
  unfold Vars
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  push_cast
  
  
  have hX10 : 10 ^ 10 ≤ cut A := g.hA.trans (cut_ge (A := A))
  have hX1 : 1 ≤ cut A := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans hX10
  have hX2 : cut A ≤ cut A ^ 2 := le_self_pow₀ hX1 (by decide : 2 ≠ 0)
  have hX3 : cut A ^ 3 ≤ exp (cut A) := cube_le_exp_of_ten_pow_ten_le hX10
  have hτ : card S.τ ≤ ⌊cut A⌋₊ := Nat.le_floor (S.cardτ.trans (cut_ge (A := A)))
  have hM : (card (M S) : ℝ) ≤ exp (cut A ^ 2) := by
    calc (card (M S) : ℝ) ≤ (cut A + 1) ^ card S.τ := g.card_bound S
      _ ≤ (cut A + 1) ^ ⌊cut A⌋₊ := pow_le_pow_right₀ (by linarith) hτ
      _ ≤ exp (cut A) ^ ⌊cut A⌋₊ :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (cut A)]) _
      _ = exp (↑⌊cut A⌋₊ * cut A) := (Real.exp_nat_mul (cut A) ⌊cut A⌋₊).symm
      _ ≤ exp (cut A ^ 2) := by
          refine Real.exp_monotone ?_
          calc ↑⌊cut A⌋₊ * cut A ≤ cut A * cut A :=
                mul_le_mul_of_nonneg_right (Nat.floor_le g.cut_nonneg) g.cut_nonneg
            _ = cut A ^ 2 := by ring
  have hσ : (card S.σ : ℝ) ≤ exp (cut A ^ 2) :=
    (S.cardσ.trans (cut_ge (A := A))).trans (hX2.trans (le_exp _))
  have hMM : (card (M S) : ℝ) * (card (M S) : ℝ) ≤
      exp (cut A ^ 2) * exp (cut A ^ 2) :=
    mul_le_mul hM hM (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hE4 : 4 * (exp (cut A ^ 2) * exp (cut A ^ 2)) ≤ B := by
    have h4 : (4 : ℝ) ≤ exp (cut A ^ 2) := by
      have h42 : (4 : ℝ) ≤ cut A ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ cut A ^ 2 :=
              pow_le_pow_left₀ (by norm_num) ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans hX10) 2
      exact h42.trans (le_exp _)
    have h3 : cut A ^ 2 + (cut A ^ 2 + cut A ^ 2) ≤ cut A ^ 3 := by
      calc cut A ^ 2 + (cut A ^ 2 + cut A ^ 2) = 3 * cut A ^ 2 := by ring
        _ ≤ cut A * cut A ^ 2 :=
            mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans hX10)
              (sq_nonneg _)
        _ = cut A ^ 3 := by ring
    calc 4 * (exp (cut A ^ 2) * exp (cut A ^ 2))
        = 4 * exp (cut A ^ 2 + cut A ^ 2) := by rw [← Real.exp_add]
      _ ≤ exp (cut A ^ 2) * exp (cut A ^ 2 + cut A ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = exp (cut A ^ 2 + (cut A ^ 2 + cut A ^ 2)) := (Real.exp_add _ _).symm
      _ ≤ exp (exp (cut A)) := Real.exp_monotone (h3.trans hX3)
      _ ≤ B := g.sep
  have hsum : 2 * exp (cut A ^ 2) + 2 * (exp (cut A ^ 2) * exp (cut A ^ 2)) ≤ B := by
    have hE1 : 1 ≤ exp (cut A ^ 2) := Real.one_le_exp (sq_nonneg _)
    have hXX : exp (cut A ^ 2) ≤ exp (cut A ^ 2) * exp (cut A ^ 2) := by
      calc exp (cut A ^ 2) = 1 * exp (cut A ^ 2) := (one_mul _).symm
        _ ≤ exp (cut A ^ 2) * exp (cut A ^ 2) :=
          mul_le_mul_of_nonneg_right hE1 (Real.exp_pos _).le
    have h2X : 2 * exp (cut A ^ 2) ≤ 2 * (exp (cut A ^ 2) * exp (cut A ^ 2)) :=
      mul_le_mul_of_nonneg_left hXX (by norm_num)
    calc 2 * exp (cut A ^ 2) + 2 * (exp (cut A ^ 2) * exp (cut A ^ 2))
        ≤ 2 * (exp (cut A ^ 2) * exp (cut A ^ 2)) + 2 * (exp (cut A ^ 2) * exp (cut A ^ 2)) := by
          exact add_le_add h2X le_rfl
      _ = 4 * (exp (cut A ^ 2) * exp (cut A ^ 2)) := by ring
      _ ≤ B := hE4
  linarith [hσ, hM, hMM, hsum]

private lemma card_M : card (M S) ≤ B := by
  have h := g.card_vars S
  unfold Vars at h
  rw [Fintype.card_sum, Fintype.card_sum] at h
  exact (Nat.cast_le.mpr ((Nat.le_add_right ..).trans (Nat.le_add_left ..))).trans h

end Setup

private lemma atom_congr {x y : S.σ → ℤ} {q : ℤ}
    (h : ∀ j, x j ≡ y j [ZMOD q]) (i : M S) :
    atom S x i ≡ atom S y i [ZMOD q] := by
  simp only [atom, Pi.smul_apply, smul_eq_mul, evalVec_prod]
  exact (h _).mul (Finset.prod_hom_rel (by rfl) fun _ _ _ => ((h _).pow _).mul)

include g

private lemma atom_small {x : S.σ → ℤ} {J : ℝ} (hJ : 0 ≤ J)
    (hx : ∀ j, |(x j : ℝ)| ≤ exp (A * J)) (i : M S) :
    |(atom S x i : ℝ)| ≤ exp (B / 100 * J) := by
  have hann := mul_nonneg g.Apos.le hJ
  rw [atom, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  calc
    _ ≤ exp (A * J) * exp (A * J) ^ ⌊cut A⌋₊ := by
      refine mul_le_mul (hx _) ?_ (abs_nonneg _) (Real.exp_pos _).le
      rw [← Int.norm_eq_abs]
      apply norm_evalVec_le (Real.one_le_exp hann)
      intro
      rw [Int.norm_eq_abs]
      exact hx _
    _ ≤ exp ((1 + cut A) * A * J) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
        mul_assoc, add_mul, one_mul]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.floor_le g.cut_nonneg) hann)
    _ ≤ _ := Real.exp_monotone (mul_le_mul_of_nonneg_right g.gap hJ)

private lemma atom_avoid (b : M S → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ exp (H / c)) (h : b ⬝ᵥ atom S S.z₀ = 0) :
    b = 0 := by
  rw [atom, dotProduct_smul, smul_eq_mul, ← eval_fromCoeffs] at h
  have hz := (mul_eq_zero.mp h).resolve_left S.hb
  have deg := totalDegree_fromCoeffs b
  suffices fromCoeffs b = 0 by
    rw [← coeffVec_fromCoeffs b, this, map_zero]
  by_contra hn
  refine S.avoid _ hn ?_ ?_ hz
  · exact (Nat.cast_le.mpr deg).trans ((Nat.floor_le g.cut_nonneg).trans g.hD)
  intro i
  by_cases hi : i ∈ (fromCoeffs b).support
  · let m : M S := ⟨i, (MvPolynomial.le_totalDegree hi).trans deg⟩
    change |(↑(coeffVec _ (fromCoeffs b) m) : ℝ)| ≤ _
    rw [coeffVec_fromCoeffs]
    exact hb m
  · rw [MvPolynomial.notMem_support_iff.mp hi, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

 

 

private lemma modulus :
    ∃ (θ : ℤ) (L : ℕ) (T : ℝ), (θ : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K)) ∧
      L ≤ K * B ∧ B / 10 ≤ T ∧ T ≤ B ∧
      |(↑(θ ^ L * S.z₀ S.d) : ℝ)| = exp (T * H) := by
  let θ := ⌈exp (H / K)⌉
  let L := ⌈K * B / 10⌉₊
  have lo : exp (H / K) ≤ θ := Int.le_ceil _
  have hi : (θ : ℝ) ≤ 2 * exp (H / K) := by
    rw [two_mul]
    exact (Int.ceil_lt_add_one _).le.trans (add_le_add le_rfl
      (Real.one_le_exp (div_nonneg g.Hpos.le g.Kpos.le)))
  have pos : (0 : ℝ) < θ := (Real.exp_pos _).trans_le lo
  let t : ℝ := ↑(θ ^ L * S.z₀ S.d)
  have ne : t ≠ 0 := by
    unfold t
    exact_mod_cast mul_ne_zero (pow_ne_zero L (show θ ≠ 0 by exact_mod_cast pos.ne')) S.hd
  
  
  refine ⟨θ, L, log t / H, ⟨lo, hi⟩, ?_, ?_, ?_, ?_⟩
  · 
    have hL : (L : ℝ) ≤ K * B / 10 + 1 :=
      nat_ceil_le_add_one_real (div_nonneg (mul_nonneg g.Kpos.le g.Bpos.le) (by norm_num))
    have hKB : (10 : ℝ) ≤ K * B := by
      calc (10 : ℝ) ≤ B := (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans g.hB
        _ = 1 * B := (one_mul B).symm
        _ ≤ K * B := mul_le_mul_of_nonneg_right g.oneK g.Bpos.le
    linarith [hL, hKB]
  · 
    
    have hL : K * B / 10 ≤ L := Nat.le_ceil (K * B / 10)
    have hLK : B / 10 ≤ L / K := by
      rw [le_div_iff₀ g.Kpos]
      calc B / 10 * K = K * B / 10 := by ring
        _ ≤ L := hL
    have hpow : exp (B / 10 * H) ≤ (θ : ℝ) ^ L := by
      have hθ : exp (H / K) ≤ (θ : ℝ) := by exact lo
      have h1 : exp (H / K) ^ L ≤ (θ : ℝ) ^ L :=
        pow_le_pow_left₀ (Real.exp_pos _).le hθ L
      have h2 : B / 10 * H ≤ ↑L * (H / K) := by
        calc B / 10 * H ≤ (L / K) * H := mul_le_mul_of_nonneg_right hLK g.Hpos.le
          _ = ↑L * (H / K) := by ring
      rw [← Real.exp_nat_mul] at h1
      exact (Real.exp_monotone h2).trans h1
    have ht : |t| = (θ : ℝ) ^ L * |(S.z₀ S.d : ℝ)| := by
      unfold t
      push_cast
      rw [abs_mul, abs_pow, abs_of_pos pos]
    have habs : exp (B / 10 * H) ≤ |t| := by
      rw [ht]
      calc exp (B / 10 * H) ≤ (θ : ℝ) ^ L := hpow
        _ = (θ : ℝ) ^ L * 1 := (mul_one _).symm
        _ ≤ (θ : ℝ) ^ L * |(S.z₀ S.d : ℝ)| :=
            mul_le_mul_of_nonneg_left (one_le_abs_cast S.hd) (pow_nonneg pos.le L)
    have hlog : B / 10 * H ≤ log t := by
      rw [← Real.log_exp (B / 10 * H), ← Real.log_abs t]
      exact (Real.log_le_log_iff (Real.exp_pos _) (abs_pos.mpr ne)).mpr habs
    rw [le_div_iff₀ g.Hpos]
    exact hlog
  · 
    
    have hL : (L : ℝ) ≤ K * B / 10 + 1 :=
      nat_ceil_le_add_one_real (div_nonneg (mul_nonneg g.Kpos.le g.Bpos.le) (by norm_num))
    have hLq : L * (H / K) ≤ B * H / 10 + H := by
      have hKHK : K * (H / K) = H := by
        rw [mul_comm, div_mul_cancel₀ _ g.Kpos.ne']
      calc L * (H / K) ≤ (K * B / 10 + 1) * (H / K) :=
            mul_le_mul_of_nonneg_right hL (div_nonneg g.Hpos.le g.Kpos.le)
        _ ≤ B * H / 10 + H := by
            calc (K * B / 10 + 1) * (H / K) = B / 10 * (K * (H / K)) + H / K := by ring
              _ = B * H / 10 + H / K := by rw [hKHK]; ring
              _ ≤ B * H / 10 + H :=
                  (add_le_add le_rfl (div_le_self g.Hpos.le g.oneK))
    have h2L : (2 : ℝ) ^ L ≤ exp L := by
      have h21 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
      calc (2 : ℝ) ^ L ≤ exp 1 ^ L := pow_le_pow_left₀ (by norm_num) h21 L
        _ = exp (↑L * 1) := (Real.exp_nat_mul 1 L).symm
        _ = exp L := by rw [mul_one]
    have hθL : (θ : ℝ) ^ L ≤ exp (L * (H / K) + L) := by
      calc (θ : ℝ) ^ L ≤ (2 * exp (H / K)) ^ L := pow_le_pow_left₀ pos.le hi L
        _ = 2 ^ L * exp (H / K) ^ L := mul_pow _ _ L
        _ ≤ exp L * exp (L * (H / K)) := by
            rw [← Real.exp_nat_mul (H / K) L]
            exact mul_le_mul h2L le_rfl (Real.exp_pos _).le (Real.exp_pos _).le
        _ = exp (L * (H / K) + L) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have hL3 : L ≤ B * H / 10 + 1 := by
      calc L ≤ K * B / 10 + 1 := hL
        _ ≤ H * B / 10 + 1 := add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g.KH g.Bpos.le) (by norm_num))
            le_rfl
        _ = B * H / 10 + 1 := by ring
    have hB100 : (1 : ℝ) ≤ B / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      exact (by norm_num : (1 : ℝ) * 100 ≤ 10 ^ 10).trans g.hB
    have hAH : A * H ≤ B * H / 100 := by
      calc A * H ≤ B / 100 * H := mul_le_mul_of_nonneg_right g.gap' g.Hpos.le
        _ = B * H / 100 := by ring
    have hH : H ≤ B * H / 100 := by
      calc H = 1 * H := (one_mul H).symm
        _ ≤ B / 100 * H := mul_le_mul_of_nonneg_right hB100 g.Hpos.le
        _ = B * H / 100 := by ring
    have h1 : 1 ≤ B * H / 100 := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ B / 100 * H :=
          mul_le_mul hB100 (g.oneK.trans g.KH) (by norm_num) (by linarith [hB100])
        _ = B * H / 100 := by ring
    have hexp : L * (H / K) + L + A * H ≤ B * H := by linarith [hLq, hL3, hAH, hH, h1]
    have ht : |t| = (θ : ℝ) ^ L * |(S.z₀ S.d : ℝ)| := by
      unfold t
      push_cast
      rw [abs_mul, abs_pow, abs_of_pos pos]
    have habs : |t| ≤ exp (B * H) := by
      rw [ht]
      calc (θ : ℝ) ^ L * |(S.z₀ S.d : ℝ)|
          ≤ exp (L * (H / K) + L) * exp (A * H) :=
            mul_le_mul hθL (S.small S.d) (abs_nonneg _) (Real.exp_pos _).le
        _ = exp (L * (H / K) + L + A * H) := (Real.exp_add _ _).symm
        _ ≤ exp (B * H) := Real.exp_monotone hexp
    have hlog : log t ≤ B * H := by
      rw [← Real.log_abs t]
      calc log |t| ≤ log (exp (B * H)) :=
            (Real.log_le_log_iff (abs_pos.mpr ne) (Real.exp_pos _)).mpr habs
        _ = B * H := Real.log_exp _
    rw [div_le_iff₀ g.Hpos]
    exact hlog
  · rw [div_mul_cancel₀ _ g.Hpos.ne', Real.exp_log_eq_abs ne]

 
theorem target : Nonempty (Target S B K) := by
  classical
  obtain ⟨θ, L, T, hθ, hL, lo, hi, val⟩ := modulus S g
  let t := θ ^ L * S.z₀ S.d
  change |(t : ℝ)| = _ at val
  have ht : t ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, abs_zero] at val
    exact (Real.exp_pos _).ne' val.symm
  
  have n := g.card_M S
  have size : card (M S) * exp (H / c) * exp (B / 100 * H) < |(t : ℝ)| := by
    rw [val]
    
    have hB100 : (1 : ℝ) ≤ B / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      exact (by norm_num : (1 : ℝ) * 100 ≤ 10 ^ 10).trans g.hB
    have hH : H ≤ B / 100 * H := by
      calc H = 1 * H := (one_mul H).symm
        _ ≤ B / 100 * H := mul_le_mul_of_nonneg_right hB100 g.Hpos.le
    have hBexp : B ≤ exp (B / 100 * H) := ((g.BK.trans g.KH).trans hH).trans (le_exp _)
    have hHc : H / c ≤ H := div_le_self g.Hpos.le g.hc
    have hT : B / 50 + 1 < T := by
      have h50 : (50 : ℝ) ≤ B := (by norm_num : (50 : ℝ) ≤ 10 ^ 10).trans g.hB
      have h1 : B / 50 + 1 < B / 10 := by linarith
      exact lt_of_lt_of_le h1 lo
    calc (card (M S) : ℝ) * exp (H / c) * exp (B / 100 * H)
        ≤ exp (B / 100 * H) * exp (H / c) * exp (B / 100 * H) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (n.trans hBexp) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ ≤ exp (B / 100 * H) * exp H * exp (B / 100 * H) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_monotone hHc) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = exp (B / 100 * H + H + B / 100 * H) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < exp (T * H) := by
          have hEq : B / 100 * H + H + B / 100 * H = (B / 50 + 1) * H := by ring
          rw [hEq]
          exact Real.exp_strictMono (mul_lt_mul_of_pos_right hT g.Hpos)
  have margin : (card (M S) : ℝ) ^ 3 * |(t : ℝ)| / exp (H / c) <
      exp ((T - 1 / B) * H) / 2 := by
    
    rw [val, sub_mul, Real.exp_sub, div_div,
      div_lt_div_iff₀ (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)),
      mul_comm _ (exp (T * H)), mul_assoc, mul_lt_mul_iff_right₀ (Real.exp_pos _)]
    
    have hB2 : B ^ 2 ≤ 1 / B * H := by
      have hB3 : B ^ 3 ≤ H := (cube_le_exp_of_ten_pow_ten_le g.hB).trans (g.expB.trans g.KH)
      have hEq : 1 / B * H = H / B := by ring
      rw [hEq, le_div_iff₀ g.Bpos]
      calc B ^ 2 * B = B ^ 3 := by ring
        _ ≤ H := hB3
    have hy : 99 * B ^ 2 ≤ 99 * (1 / B * H) := mul_le_mul_of_nonneg_left hB2 (by norm_num)
    have hy10 : 10 ^ 10 ≤ 99 * (1 / B * H) := by
      have hBB2 : B ≤ B ^ 2 := le_self_pow₀ g.oneB (by decide : 2 ≠ 0)
      exact (g.hB.trans hBB2).trans
        ((le_mul_of_one_le_left (sq_nonneg B) (by norm_num : (1 : ℝ) ≤ 99)).trans hy)
    have hy3 : 2 * B ^ 3 < (99 * (1 / B * H)) ^ 3 := by
      have hlt : 2 < 99 ^ 3 * B ^ 3 := by
        have hB3 : 1 ≤ B ^ 3 := g.oneB.trans (le_self_pow₀ g.oneB (by decide : 3 ≠ 0))
        have hmul : 99 ^ 3 * 1 ≤ 99 ^ 3 * B ^ 3 := mul_le_mul_of_nonneg_left hB3 (by norm_num)
        exact (by norm_num : (2 : ℝ) < 99 ^ 3 * 1).trans_le hmul
      have hstep : (99 * B ^ 2) ^ 3 ≤ (99 * (1 / B * H)) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (sq_nonneg B)) hy 3
      calc 2 * B ^ 3 < (99 ^ 3 * B ^ 3) * B ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos g.Bpos 3)
        _ = (99 * B ^ 2) ^ 3 := by ring
        _ ≤ (99 * (1 / B * H)) ^ 3 := hstep
    have hexp : 2 * B ^ 3 < exp (99 * (1 / B * H)) :=
      hy3.trans_le (cube_le_exp_of_ten_pow_ten_le hy10)
    have h100 : 100 / B ≤ 1 / c := by
      rw [div_le_div_iff₀ g.Bpos (by linarith [g.hc, g.hB])]
      linarith [g.hc']
    have hHdiv : 100 * (1 / B * H) ≤ H / c := by
      calc 100 * (1 / B * H) = 100 / B * H := by ring
        _ ≤ 1 / c * H := mul_le_mul_of_nonneg_right h100 g.Hpos.le
        _ = H / c := by ring
    calc (card (M S) : ℝ) ^ 3 * (exp (1 / B * H) * 2)
        ≤ B ^ 3 * (exp (1 / B * H) * 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) n 3)
            (mul_pos (Real.exp_pos _) (by norm_num)).le
      _ = 2 * B ^ 3 * exp (1 / B * H) := by ring
      _ < exp (99 * (1 / B * H)) * exp (1 / B * H) :=
          mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
      _ = exp (99 * (1 / B * H) + 1 / B * H) := (Real.exp_add _ _).symm
      _ ≤ exp (H / c) := Real.exp_monotone (by linarith [hHdiv])
  have gap : T - 1 / B ≤ T := sub_le_self _ (one_div_nonneg.mpr g.Bpos.le)
  obtain ⟨V, U, W, det, eqn, hV, hU, hW⟩ := exists_short_rows ht
    (atom_small S g g.Hpos.le S.small) (Real.exp_pos _) size (atom_avoid S g)
    ((Real.exp_monotone (mul_le_mul_of_nonneg_right gap g.Hpos.le)).trans val.ge)
    margin
  have one : 1 ≤ T := by linarith only [g.hB, lo]
  refine ⟨{
    L := L
    hL := hL
    z := pack S θ S.z₀ U V W
    good := ⟨S.good, eqn⟩
    old := rfl
    base := hθ
    T := T
    hT := one
    hT' := hi
    value := val
    short := fun i j => sizes_le g.Hpos
      (sub_nonneg.mpr ((div_le_one_of_le₀ g.oneB g.Bpos.le).trans one)) (hV i j)
    det := det
    small := ?_
  }⟩
  have advance {r} (hr : r ≤ B) : exp (r * H) ≤ exp (B * H) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_right hr g.Hpos.le)
  rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
  · change |(θ : ℝ)| ≤ _
    
    rw [abs_of_pos ((Real.exp_pos _).trans_le hθ.1)]
    have hHK : H / K ≤ H := div_le_self g.Hpos.le g.oneK
    have h2H : 2 * H ≤ B * H := by
      have h2 : (2 : ℝ) ≤ B := (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans g.hB
      calc 2 * H = H * 2 := by ring
        _ ≤ H * B := mul_le_mul_of_nonneg_left h2 g.Hpos.le
        _ = B * H := by ring
    have h2exp : (2 : ℝ) ≤ exp (H / K) := by
      have h1 : 1 ≤ H / K := (one_le_div g.Kpos).mpr g.KH
      have h2 : (2 : ℝ) ≤ H / K + 1 := by linarith
      linarith [Real.add_one_le_exp (H / K)]
    calc (θ : ℝ) ≤ 2 * exp (H / K) := hθ.2
      _ = exp (H / K) * 2 := mul_comm _ _
      _ ≤ exp (H / K) * exp (H / K) := mul_le_mul_of_nonneg_left h2exp (Real.exp_pos _).le
      _ = exp (H / K + H / K) := (Real.exp_add _ _).symm
      _ ≤ exp (B * H) := Real.exp_monotone (by linarith [hHK, h2H])
  · exact (S.small i).trans (advance g.AB)
  · exact ((hU i).trans val.le).trans (advance hi)
  · exact (hV i j).trans (advance (gap.trans hi))
  · exact (hW i j).trans (by
      
      have hE : 1 ≤ exp (B / 100 * H) :=
        Real.one_le_exp (mul_nonneg (div_nonneg g.Bpos.le (by norm_num)) g.Hpos.le)
      have hB100 : (1 : ℝ) ≤ B / 100 := by
        rw [le_div_iff₀ (by norm_num)]
        exact (by norm_num : (1 : ℝ) * 100 ≤ 10 ^ 10).trans g.hB
      have hH1 : (1 : ℝ) ≤ H := g.oneK.trans g.KH
      have hBH : (1 : ℝ) ≤ B / 100 * H := by
        calc 1 ≤ B / 100 := hB100
          _ = B / 100 * 1 := (mul_one _).symm
          _ ≤ B / 100 * H :=
            mul_le_mul_of_nonneg_left hH1 (div_nonneg g.Bpos.le (by norm_num))
      have hB : B / 100 * H + B / 100 * H ≤ B * H := by
        have h2 : 2 * (B / 100) ≤ B := by
          calc 2 * (B / 100) = B / 50 := by ring
            _ ≤ B := div_le_self g.Bpos.le (by norm_num)
        calc B / 100 * H + B / 100 * H = (2 * (B / 100)) * H := by ring
          _ ≤ B * H := mul_le_mul_of_nonneg_right h2 g.Hpos.le
      have h2E : 2 * exp (B / 100 * H) ≤ exp (B / 100 * H) * exp (B / 100 * H) := by
        have h2 : (2 : ℝ) ≤ exp (B / 100 * H) := by
          have h2' : (2 : ℝ) ≤ B / 100 * H + 1 := by linarith
          linarith [Real.add_one_le_exp (B / 100 * H)]
        calc 2 * exp (B / 100 * H) = exp (B / 100 * H) * 2 := mul_comm _ _
          _ ≤ exp (B / 100 * H) * exp (B / 100 * H) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      calc 1 + exp (B / 100 * H) ≤ 2 * exp (B / 100 * H) := by linarith [hE]
        _ ≤ exp (B / 100 * H) * exp (B / 100 * H) := h2E
        _ = exp (B / 100 * H + B / 100 * H) := (Real.exp_add _ _).symm
        _ ≤ exp (B * H) := Real.exp_monotone hB)

 

omit g in
private lemma lift_bound (h : Scale B K H) {J : ℝ} (hJ : 1 ≤ J)
    {L : ℕ} (hL : L ≤ K * B)
    {θ d u a w : ℤ} (hθ : |(θ : ℝ)| ≤ exp (B * J)) (hd : |(d : ℝ)| ≤ exp (B * J))
    (hu : |(u : ℝ)| ≤ exp (B * J)) (ha : |(a : ℝ)| ≤ exp (B * J))
    (hw : |(w : ℝ)| ≤ exp (B * J)) :
    |(↑(u * a + θ ^ L * d * w) : ℝ)| ≤ exp (K ^ 2 * J) := by
  push_cast
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  let R := exp (B * J)
  calc
    _ ≤ R * R + R ^ L * R * R := by
      dsimp [R]
      gcongr
    _ ≤ _ := by
      
      dsimp [R]
      have hBJ0 : 0 ≤ B * J := mul_nonneg h.Bpos.le (zero_le_one.trans hJ)
      have hK3 : B ^ 3 ≤ K := (cube_le_exp_of_ten_pow_ten_le h.hB).trans h.expB
      have h4 : 4 * B ≤ K * B ^ 2 := by
        have h4B : (4 : ℝ) ≤ B := (by norm_num : (4 : ℝ) ≤ 10 ^ 10).trans h.hB
        calc 4 * B ≤ B * B := mul_le_mul_of_nonneg_right h4B h.Bpos.le
          _ = B ^ 2 := by ring
          _ = 1 * B ^ 2 := (one_mul _).symm
          _ ≤ K * B ^ 2 := mul_le_mul_of_nonneg_right h.oneK (sq_nonneg B)
      have h4K : 2 * K * B ^ 2 + 4 * B ≤ K ^ 2 := by
        have h3B : (3 : ℝ) ≤ B := (by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans h.hB
        calc 2 * K * B ^ 2 + 4 * B ≤ 2 * K * B ^ 2 + K * B ^ 2 := add_le_add le_rfl h4
          _ = 3 * (K * B ^ 2) := by ring
          _ ≤ B * (K * B ^ 2) :=
              mul_le_mul_of_nonneg_right h3B (mul_nonneg h.Kpos.le (sq_nonneg B))
          _ = K * B ^ 3 := by ring
          _ ≤ K * K := mul_le_mul_of_nonneg_left hK3 h.Kpos.le
          _ = K ^ 2 := by ring
      have hL1 : ↑L * (B * J) ≤ K * B ^ 2 * J := by
        calc ↑L * (B * J) ≤ (K * B) * (B * J) := mul_le_mul_of_nonneg_right hL hBJ0
          _ = K * B ^ 2 * J := by ring
      have hexp : 2 * (K * B ^ 2 * J) + 4 * (B * J) ≤ K ^ 2 * J := by
        calc 2 * (K * B ^ 2 * J) + 4 * (B * J) = (2 * K * B ^ 2 + 4 * B) * J := by ring
          _ ≤ K ^ 2 * J := mul_le_mul_of_nonneg_right h4K (zero_le_one.trans hJ)
      have hBJ : 1 ≤ B * J := by
        have h1 : (1 : ℝ) ≤ B := h.oneB
        have h2 : (1 : ℝ) ≤ J := hJ
        calc 1 = 1 * 1 := by ring
          _ ≤ B * J := mul_le_mul h1 h2 (by norm_num) h.Bpos.le
      have hL0 : 0 ≤ ↑L * (B * J) := mul_nonneg (Nat.cast_nonneg L) hBJ0
      have hp : 2 ≤ ↑L * (B * J) + B * J + B * J := by linarith [hL0, hBJ]
      calc exp (B * J) * exp (B * J) + exp (B * J) ^ L * exp (B * J) * exp (B * J)
          = exp (B * J + B * J) + exp (↑L * (B * J) + B * J + B * J) := by
              rw [← Real.exp_nat_mul (B * J) L, ← Real.exp_add, ← Real.exp_add,
                ← Real.exp_add]
        _ ≤ exp (↑L * (B * J) + B * J + B * J) + exp (↑L * (B * J) + B * J + B * J) :=
              (add_le_add) (Real.exp_monotone (by linarith [hL0])) le_rfl
        _ = 2 * exp (↑L * (B * J) + B * J + B * J) := by ring
        _ ≤ exp (↑L * (B * J) + B * J + B * J) * exp (↑L * (B * J) + B * J + B * J) := by
              calc 2 * exp (↑L * (B * J) + B * J + B * J)
                  = exp (↑L * (B * J) + B * J + B * J) * 2 := mul_comm _ _
                _ ≤ exp (↑L * (B * J) + B * J + B * J) *
                      exp (↑L * (B * J) + B * J + B * J) :=
                    mul_le_mul_of_nonneg_left (hp.trans (le_exp _)) (Real.exp_pos _).le
        _ = exp ((↑L * (B * J) + B * J + B * J) + (↑L * (B * J) + B * J + B * J)) :=
              (Real.exp_add _ _).symm
        _ ≤ exp (K ^ 2 * J) := Real.exp_monotone (by linarith [hL1, hexp])

 

theorem lift (t : Target S B K) (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ S.e) :
    ∃ z, label S t.L z ∧ (∀ i, z i ≡ t.z i [ZMOD (ℓ : ℤ) ^ S.s]) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (K ^ 2 * liftBound K H ℓ) := by
  obtain ⟨x, hx, dvd, small⟩ := S.lift ℓ hℓ he
  let q := (ℓ : ℤ) ^ S.s
  let r (i) := t.z i % q
  let θ := r none
  let U (i) := r (u S i)
  let W (i j) := r (w S i j)
  let V (i j) := U i * atom S x j + θ ^ t.L * x S.d * W i j
  refine ⟨pack S θ x U V W, ⟨hx, fun _ _ => rfl⟩, ?_, ?_⟩
  · have red (i) : r i ≡ t.z i [ZMOD q] := Int.mod_modEq ..
    have old (i) : x i ≡ (t.z ∘ seed S) i [ZMOD q] := by
      rw [t.old]
      exact (Int.modEq_iff_dvd.mpr (dvd i)).symm
    rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
    · exact red none
    · exact old i
    · exact red (u S i)
    · change V i j ≡ t.z (v S i j) [ZMOD q]
      rw [t.good.2 i j]
      exact ((red _).mul (atom_congr S old j)).add
        ((((red none).pow _).mul (old S.d)).mul (red _))
    · exact red (w S i j)
  · have hJ := g.one_le_liftBound ℓ
    have inc {a b} (h : a ≤ b) : exp (a * liftBound K H ℓ) ≤ exp (b * liftBound K H ℓ) :=
      Real.exp_monotone (mul_le_mul_of_nonneg_right h (zero_le_one.trans hJ))
    have old (i) : |(x i : ℝ)| ≤ exp (A * liftBound K H ℓ) := by
      refine (small i).trans (Real.exp_monotone (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) g.Apos.le))
      rw [mul_comm κ, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left g.hκ g.Hpos.le
    have seed_small (i) := (old i).trans (inc g.AB)
    have red (i) : |(r i : ℝ)| ≤ exp (B * liftBound K H ℓ) :=
      g.abs_residue hℓ.pos (S.hs'.trans g.AB) _
    have step := inc (g.BK.trans (le_self_pow₀ g.oneK (by decide : 2 ≠ 0)))
    rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
    · exact (red none).trans step
    · exact (seed_small i).trans step
    · exact (red (u S i)).trans step
    · exact lift_bound g.toScale hJ t.hL (red none) (seed_small S.d) (red (u S i))
        ((atom_small S g (zero_le_one.trans hJ) old j).trans
          (inc (by linarith only [g.hB]))) (red (w S i j))
    · exact (red (w S i j)).trans step

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
