import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Conductor

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.High.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real

namespace Residues
variable {X Y : Type*} {U : Finset (Finset Idl)}
    {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y z : Y → R} {a b L C : ℝ}

def width (L : ℝ) := exp (100 * log L)

def threshold (L : ℝ) := 1000000 * log L

def loss (L : ℝ) (r : ℕ) := exp (-(r:ℝ) * log L)

structure High (U : Finset (Finset Idl)) (L : ℝ) : Prop where
  primes : ∀ s ∈ U, Primes s
  low : ∀ s ∈ U, threshold L ≤ ell (md s)
  high : ∀ s ∈ U, ell (md s) ≤ 393/100*L
  big : ∀ s ∈ U, ∀ p ∈ s, 100000 ≤ ell p

theorem Short.grow {u t : ℝ} (hs : Short A w x a u) (ha : 0 ≤ a) (h : u ≤ t) :
    Short A w x a t := by
  obtain ⟨c,d,hd,hb⟩ := hs.bound
  refine ⟨⟨c,d,hd.trans (mul_le_mul_of_nonneg_right h ha),fun f => (hb f).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem width_large (hL : 1000 ≤ L) : 40000 ≤ width L := by
  have pL : 0 < L := by linarith
  have hw : 2*log L ≤ 100 * log L := by linarith [log_nonneg (by linarith : 1 ≤ L)]
  refine le_trans ?_ (exp_le_exp.mpr hw)
  rw [two_mul,exp_add,exp_log pL]
  nlinarith

theorem loss_pos (L : ℝ) (r : ℕ) : 0 < loss L r := exp_pos _

theorem loss_rule (L : ℝ) (r : ℕ) (hL : 0 < L) :
    loss L (r+1) * L = loss L r := by
  unfold loss
  nth_rw 2 [← exp_log hL]
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem high_corr (h : High U L) (hL : 1000 ≤ L) (hC : C ≤ width L)
    (hball : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ C*t)
    (ha : L/3 ≤ a) (hb : L/3 ≤ b) (hp : 395/100*L ≤ a+b)
    (hx : Fits U A x) (hy : Fits U B y) (hz : Fits U B z)
    (heq : ∀ s ∈ U, ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j))
    (h₁ : Short A w x (exp a) (width L)) (h₂ : Short B v y (exp b) (width L)) :
    (∑ s ∈ U, toll s * |corr A B w v x z s|) ≤
      (exp a)^2 * (exp b)^2 * loss L 1800 := by
  let ind (s : Finset Idl) := ⌈ell (md s)⌉₊
  let N := ⌈393/100*L⌉₊
  have hN : (N:ℝ) ≤ 393/100*L+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 393/100*L)).le
  let V := Icc ⌈threshold L⌉₊ N
  have hm : ∀ s ∈ U, ind s ∈ V := fun s hs =>
    mem_Icc.mpr ⟨Nat.ceil_mono (h.low s hs),Nat.ceil_mono (h.high s hs)⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hv (j : ℕ) (hj : j ∈ V) :
      (∑ s ∈ U with ind s = j, toll s * |corr A B w v x z s|) ≤
        (exp a)^2 * (exp b)^2 * loss L 1900 := by
    have hd := mem_Icc.mp hj
    have hj₀ : threshold L ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd.1)
    have hj₁ : (j:ℝ) ≤ 3932/1000*L := by
      have := (Nat.cast_le (α:=ℝ)).mpr hd.2
      linarith
    let u := exp ((j:ℝ)/10000)
    have hw : width L ≤ u := exp_le_exp.mpr (by unfold threshold at hj₀;linarith)
    have hhu := (width_large hL).trans hw
    have hu : 1 ≤ u := by linarith
    have hw' := log_wide ha hb hp hj₁ hhu
    have ht := (one_le_pow₀ (n:=40) hu).trans hw'.scale
    let S := U.filter (fun s => ind s = j)
    have hsub := filter_subset (fun s => ind s = j) U
    have htop (s) (hs : s ∈ S) : ell (md s) ≤ j :=
      (Nat.le_ceil _).trans_eq (congrArg Nat.cast (mem_filter.mp hs).2)
    have hbot (s) (hs : s ∈ S) : (j:ℝ) ≤ ell (md s)+1 := by
      rw [← (mem_filter.mp hs).2]
      exact (Nat.ceil_lt_add_one (ell_nonneg (h.primes s (hsub hs)).nz)).le
    have ht₁ := hC.trans (hw.trans ((le_self_pow₀ hu (by decide : (40:ℕ) ≠ 0)).trans hw'.scale))
    have hu' : exp 1 ≤ u := by linarith [Real.exp_one_lt_d9]
    have hblk : Block S (exp j) := ⟨fun s hs => h.primes s (hsub hs),
      fun s hs => (ell_le (h.primes s (hsub hs)).nz).mp (htop s hs)⟩
    have hlo (s) (hs : s ∈ S) : exp j/u ≤ mass (md s) := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hu)).mpr
      have hh := exp_le_exp.mpr (hbot s hs)
      rw [exp_add,exp_ell (hblk.primes s hs).nz] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hu' (mass_pos (hblk.primes s hs).nz).le)
    have hs := corr_scaled hw' hblk hlo (hblk.card ht ht₁ hball)
      (fun s hs => hx s (hsub hs)) (fun s hs => hy s (hsub hs)) (fun s hs => hz s (hsub hs))
      (fun s hs => heq s (hsub hs)) (h₁.grow (exp_pos _).le hw) (h₂.grow (exp_pos _).le hw)
    have ht' (s) (hss : s ∈ S) : toll s ≤ u :=
      (toll_le (hblk.primes s hss) (h.big s (hsub hss))).trans
        (exp_le_exp.mpr (div_le_div_of_nonneg_right (htop s hss) (by norm_num)))
    refine (sum_le_sum (s:=S) (fun s hss => mul_le_mul_of_nonneg_right (ht' s hss)
      (abs_nonneg (corr A B w v x z s)))).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hu)).trans ?_
    have huu : 0 < u := zero_lt_one.trans_le hu
    rw [show u * (exp a^2*exp b^2 / u^20) = exp a^2*exp b^2 / u^19 by field_simp,
      show loss L 1900 = (width L ^ 19)⁻¹ by
        rw [loss,width,← exp_nat_mul,← exp_neg];congr 1;push_cast;ring,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by unfold width; positivity)
      (pow_le_pow_left₀ (exp_pos _).le hw _)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hvs : (V.card:ℝ) ≤ width L := by
    have hh : V.card ≤ N+1 := by rw [show V = Icc ⌈threshold L⌉₊ N from rfl,Nat.card_Icc];omega
    have he : (V.card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hh
    have hll := log_nonneg (by linarith : 1 ≤ L)
    refine le_trans ?_ (exp_le_exp.mpr (show 2*log L ≤ 100*log L by linarith))
    rw [two_mul,exp_add,exp_log (by linarith : 0 < L)]
    nlinarith
  refine (mul_le_mul_of_nonneg_right hvs (by have := loss_pos L 1900;positivity)).trans_eq ?_
  have hwl : width L * loss L 1900 = loss L 1800 := by
    rw [width,loss,loss,← exp_add];congr 1;push_cast;ring
  rw [mul_left_comm,hwl]

end Residues
end Disc47
