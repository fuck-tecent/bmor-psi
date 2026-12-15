import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C019Sample
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C026Rows

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Prefix.Basic
/-! # Finite initial segment data

The outer label is the initial segment of bins. Its conditional label includes the
initial divisor and all the chosen primes. Different conditional labels may
have the same divisor. They will share their entire dictionary record.

The ordinary law is normalized by the original cutoff. For an initial segment with
time parameter `T`, errors up to `16 * T` are divided by `T`.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- The arithmetic data prior to sampling the final prime. -/
structure Family (B : Type*) (ι : B → Type*) [Fintype B] [∀ b, Fintype (ι b)] (P : ℕ) where
  q : B → ℝ
  w : ∀ b, ι b → ℝ
  H : B → ℕ
  T : B → ℕ
  d : ∀ b, ι b → ℕ
  U : ∀ b, ι b → ℕ → ℝ
  W : B → ℕ → ℝ
  M : ℕ
  hM : 0 < M
  q_nonneg : ∀ b, 0 ≤ q b
  w_nonneg : ∀ b i, 0 ≤ w b i
  q_sum : ∑ b, q b = 1
  w_sum : ∀ b, ∑ i, w b i = 1
  T_pos : ∀ b, 0 < T b
  T_le : ∀ b, T b ≤ H b
  d_lo : ∀ b i, T b ≤ d b i
  d_hi : ∀ b i, d b i ≤ 3 * T b
  U_nonneg : ∀ b i n, 0 ≤ U b i n
  U_mod : ∀ b i x y, x ≡ y [MOD M] → U b i x = U b i y
  U_d : ∀ b i n, U b i (d b i * n) = U b i n
  U_p : ∀ p ∈ primes P, ∀ b i n, U b i (p * n) = U b i n
  W_nonneg : ∀ b n, 0 ≤ W b n
  W_le : ∀ b n, W b n ≤ ∑ i, w b i * (Erase.mark (d b i) n * U b i n)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- The full initial segment weight before truncating the initial divisor law. -/
def full (b : B) (n : ℕ) : ℝ :=
  ∑ i, A.w b i * (Erase.mark (A.d b i) n * A.U b i n)

/-- Mean weight after dividing out the chosen divisors. -/
def R (n : ℕ) : ℝ :=
  ∑ b, A.q b * ∑ i, A.w b i * A.U b i n

/-- Clamp the common prediction to the unit interval. The clipping error
is paid by the distance of `R` from one. -/
def prediction (C : B → Obs) : Obs := fun X n =>
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (L (A.d b i) * C b X (A.d b i * n))))

/-- Ordinary error averaged over the initial segment and over the final prime. -/
def cost (u : Cut) (f : Obs) (C : B → Obs) : ℝ :=
  ∑ b, A.q b * ((𝔼 p ∈ primes P, I u (16*A.T b)
    (fun X n => A.W b n * |f X n - C b X (p*n)|)) / (A.T b : ℝ))

theorem prediction_unit (C : B → Obs) : UnitBound (A.prediction C) :=
  fun _ _ => abs_clip _

theorem d_pos (b : B) (i : ι b) : 0 < A.d b i :=
  (A.T_pos b).trans_le (A.d_lo b i)

theorem H_pos (b : B) : 0 < A.H b := (A.T_pos b).trans_le (A.T_le b)

theorem U_bdd (b : B) (i : ι b) : Bdd (fun _ n => A.U b i n) := by
  have h : Reads ∅ (fun _ n => A.U b i n) := by
    convert Reads.residue (J := ∅) A.M A.hM (A.U b i) using 1
    exact funext fun _ => funext fun n => A.U_mod b i _ _ (Nat.mod_modEq n A.M).symm
  exact h.bdd

theorem full_bdd (b : B) : Bdd (fun _ n => A.full b n) :=
  bdd_sum univ
    (fun i _ n => A.w b i * (Erase.mark (A.d b i) n * A.U b i n))
    fun i _ => (bdd_const _).mul ((bdd_mark _ 0).mul (A.U_bdd b i))

theorem W_bdd (b : B) : Bdd (fun _ n => A.W b n) := by
  obtain ⟨c, hc⟩ := A.full_bdd b
  refine ⟨c, fun X n => ?_⟩
  rw [abs_of_nonneg (A.W_nonneg b n)]
  exact (A.W_le b n).trans ((le_abs_self _).trans (hc X n))

theorem R_bdd : Bdd (fun _ n => A.R n) :=
  bdd_sum univ (fun b _ n => A.q b * ∑ i, A.w b i * A.U b i n)
    fun b _ => (bdd_const _).mul <|
      bdd_sum univ (fun i _ n => A.w b i * A.U b i n)
        fun i _ => (bdd_const _).mul (A.U_bdd b i)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Weights
/-! # Mass of the initial segment weights

Multiplication invariance of the extra factor suffices for the marked mass
calculation. This avoids an additional coprimality requirement when using a
common period containing the initial divisor data.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Entropy.Haar

variable {α : Type*} [Fintype α]

theorem bdd_weighted (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    Bdd (fun X n => ∑ i, w i * G i X n) :=
  bdd_sum univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))

theorem I_weighted (u : Cut) (k : ℕ) (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    I u k (fun X n => ∑ i, w i * G i X n) = ∑ i, w i * I u k (G i) := by
  rw [I_sum u k univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))]
  exact sum_congr rfl fun i _ => I_const_mul u k (w i) (hG i)

/-- The mark and the extra factor have the same total mass as the extra
factor alone, even when the modulus of that factor is not minimal. -/
theorem I_mark_inv (u : Cut) (k : ℕ) {d M : ℕ} [NeZero M] {U : ℕ → ℝ}
    (hd : 0 < d) (hU : Depends M U) (h : ∀ n, U (d*n) = U n) :
    I u k (fun _ n => Erase.mark d n * U n) = k * Haar.mean M U := by
  let : NeZero d := ⟨hd.ne'⟩
  have hmod : Depends (d*M) (fun n => Erase.mark d n * U n) :=
    ((Depends.mark d).of_dvd (dvd_mul_right d M)).mul (hU.of_dvd (dvd_mul_left M d))
  rw [I_eq_mean u k (d*M) hmod]
  have hs := I_eq_mean u (d*1) (d*M) hmod
  have he :
      I u (d*1) (fun _ n => Erase.mark d n * U n) = (d:ℝ) * Haar.mean M U := by
    simp only [Erase.mark, ite_mul, zero_mul]
    rw [I_dilate u 1 (fun _ n => (d:ℝ) * U n) hd]
    simp only [h, I_const_mul u 1 _ hU.bdd, I_eq_mean u 1 M hU, Nat.cast_one, one_mul]
  rw [he, mul_one] at hs
  exact congrArg ((k:ℝ) * ·) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hs.symm)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

instance : NeZero A.M := ⟨A.hM.ne'⟩

theorem R_mod : Depends A.M A.R := by
  intro x y hxy
  unfold R
  simp only [fun b i => A.U_mod b i x y hxy]

theorem full_mass (u : Cut) (k : ℕ) (b : B)
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) : I u k (fun _ n => A.full b n) = k := by
  have hb (i : ι b) : Bdd (fun _ n => Erase.mark (A.d b i) n * A.U b i n) :=
    (bdd_mark _ 0).mul (A.U_bdd b i)
  unfold full
  rw [I_weighted u k (A.w b) _ hb]
  have hm (i : ι b) := I_mark_inv u k (A.d_pos b i) (U := A.U b i) (M := A.M)
    (A.U_mod b i) (A.U_d b i)
  simp only [hm, hU, mul_one, ← sum_mul, A.w_sum b, one_mul]

/-- A coarse uniform bound depending only on the period suffices because
the fitting tolerance can be chosen after the period. -/
theorem U_cap (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) (b : B) (i : ι b) (n : ℕ) :
    A.U b i n ≤ (A.M : ℝ) := by
  have he := hU b i
  rw [Haar.mean, Fintype.expect_eq_sum_div_card, ZMod.card,
    div_eq_iff (Nat.cast_ne_zero.mpr A.hM.ne'), one_mul] at he
  have hn : A.U b i n = A.U b i (n : ZMod A.M).val :=
    A.U_mod b i _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  rw [hn]
  exact (single_le_sum (f := fun z : ZMod A.M => A.U b i z.val)
    (fun _ _ => A.U_nonneg b i _) (mem_univ (n : ZMod A.M))).trans_eq he

theorem R_distance (u : Cut) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : Haar.mean A.M (fun n => (A.R n - 1)^2) ≤ ε^2) :
    I u 2 (fun _ n => |A.R n - 1|) ≤ 2*ε := by
  have h := I_dist_sq_le u 2 A.R_bdd (bdd_const 1)
  unfold sqerr at h
  rw [I_eq_mean u 2 A.M (A.R_mod.map fun x => (x-1)^2), Nat.cast_ofNat] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, hm]

/-- The total cost of restoring the truncated weight is controlled by its
mass deficit. This statement allows every bounded error, including errors
depending on the entire initial segment observation. -/
theorem restore (u : Cut) (b : B) {ε : ℝ}
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1)
    (hmod : Depends A.M (A.W b)) (hW : 1 - ε ≤ Haar.mean A.M (A.W b))
    {e : Obs} (he : Bdd e) (he' : ∀ X n, e X n ≤ 2) :
    I u (16*A.T b) (fun X n => A.full b n * e X n) / (A.T b : ℝ) ≤
      I u (16*A.T b) (fun X n => A.W b n * e X n) / (A.T b : ℝ) + 32*ε := by
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hT,
    ← I_sub u _ ((A.full_bdd b).mul he) ((A.W_bdd b).mul he)]
  have hg := (A.full_bdd b).sub (A.W_bdd b)
  refine (I_mono u _ (((A.full_bdd b).mul he).sub ((A.W_bdd b).mul he))
    (hg.mul (bdd_const 2)) ?_).trans ?_
  · intro X n
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (he' X n) (sub_nonneg.mpr (A.W_le b n))
  · rw [I_mul_const u _ hg, I_sub u _ (A.full_bdd b) (A.W_bdd b), A.full_mass u _ b hU,
      I_eq_mean u _ A.M hmod]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hW hT.le]

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Slice
/-! # Pulling back one initial segment divisor

The marked cost on an initial segment of length `16 * T` dominates the cost on the
multiples of `d` through `2 * d`. After division the extra weight is unchanged.
Covariance of a finite-accuracy fit accounts for the remaining sign.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t c : ℝ} {f : Obs} {C : B → Obs}

/-- Error under a single upper prediction, before introducing the initial segment divisor. -/
def rowError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) : Obs :=
  fun X n => |f X n - C b X (p*n)|

/-- Error after pulling back by one initial segment divisor and correcting the sign. -/
def localError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) (i : ι b) : Obs := fun X n =>
  A.U b i n * |f X n - L (A.d b i) * C b X (A.d b i * (p*n))|

omit [Fintype B] in
theorem rowError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    Bdd (rowError f C p b) :=
  (hf.bdd.sub ((hC b).bdd.comp (p * ·))).abs

theorem localError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ)
    (b : B) (i : ι b) : Bdd (A.localError f C p b i) :=
  (A.U_bdd b i).mul
    (hf.bdd.sub ((bdd_const _).mul ((hC b).bdd.comp (fun n => A.d b i * (p*n))))).abs

private theorem cov_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F) (b : B) (i : ι b) :
    I u 2 (fun X n => A.U b i n * |f X (A.d b i * n) - L (A.d b i) * f X n|) ≤
      c * (3*t) := by
  have hcov := hf.covariance (b := 2) (A.d_pos b i) (by
    have := A.d_hi b i
    have := hF b
    omega)
  have h₁ := hf.bound.bdd.comp (A.d b i * ·)
  have h₂ := (bdd_const (L (A.d b i))).mul hf.bound.bdd
  have hd := (h₁.sub h₂).abs
  refine (I_mono u 2 ((A.U_bdd b i).mul hd) ((bdd_const c).mul hd)
    (fun X n => mul_le_mul_of_nonneg_right (hcap b i n) (abs_nonneg _))).trans ?_
  rw [I_const_mul u 2 _ hd]
  apply mul_le_mul_of_nonneg_left _ hc
  have hs := I_dist_sq_le u 2 h₁ h₂
  rw [Nat.cast_ofNat] at hs
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs, hcov, sq_nonneg t]

/-- Mark restriction and dilation, with the precise normalization cost. -/
theorem slice (u : Cut) (b : B) (i : ι b) {e : Obs} (he : Bdd e)
    (he₀ : ∀ X n, 0 ≤ e X n) :
    I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) ≤
      I u (16*A.T b) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) /
        (A.T b : ℝ) := by
  have hd := A.d_pos b i
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  have h := I_prefix u (show A.d b i * 2 ≤ 16*A.T b from by have := A.d_hi b i; omega)
    (((bdd_mark (A.d b i) 0).mul (A.U_bdd b i)).mul he)
    (fun X n => mul_nonneg (mul_nonneg (Erase.mark_nonneg _ _) (A.U_nonneg b i n)) (he₀ X n))
  simp only [Nat.add_zero] at h
  have eq :
      I u (A.d b i * 2) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) =
        (A.d b i : ℝ) * I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) := by
    simp only [Erase.mark, ite_mul, zero_mul, mul_assoc]
    rw [I_dilate u 2 (fun X n => (A.d b i : ℝ) * (A.U b i n * e X n)) hd]
    simp only [A.U_d]
    exact I_const_mul _ _ _ ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
  rw [le_div_iff₀ hT, mul_comm]
  refine le_trans ?_ h
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.d_lo b i))
    (I_nonneg u 2 ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
      (fun _ n => mul_nonneg (A.U_nonneg b i n) (he₀ _ _)))

private theorem sign_change {d : ℕ} (hd : 0 < d) (x y : ℝ) :
    |x - L d * y| = |L d * x - y| := by
  calc
    _ = |L d * (x - L d * y)| := by rw [abs_mul, abs_L_eq hd, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]

/-- The cost for one hidden label is paid by the corresponding marked
upper error and by a single covariance term. -/
theorem local_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F)
    (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) (i : ι b) :
    I u 2 (A.localError f C p b i) ≤ c * (3*t) +
      I u (16*A.T b) (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * rowError f C p b X n) / (A.T b : ℝ) := by
  have he := rowError_bdd hf.bound hC p b
  have h₁ := (A.U_bdd b i).mul ((hf.bound.bdd.comp (A.d b i * ·)).sub
    ((bdd_const (L (A.d b i))).mul hf.bound.bdd)).abs
  have h₂ := (A.U_bdd b i).mul (he.comp (A.d b i * ·))
  refine le_trans ?_ (add_le_add (A.cov_bound hf ht hc hcap hF b i)
    (A.slice u b i he (fun _ _ => abs_nonneg _)))
  rw [← I_add u 2 h₁ h₂]
  apply I_mono u 2 (A.localError_bdd hf.bound hC p b i) (h₁.add h₂)
  intro X n
  rw [localError, rowError, ← mul_add, sign_change (A.d_pos b i),
    abs_sub_comm (f X (A.d b i * n)), mul_left_comm p (A.d b i)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (A.U_nonneg b i n)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Dictionary
/-! # Reading all initial segment dilations from a short dictionary

A record stores one common residue and three consecutive sliding words for
every bin initial segment and possible divisor. The cardinality of the conditional
label type does not enter the estimate.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

private abbrev Record (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) :=
  Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))

private def record (K : ℕ) (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (X n : ℕ) : A.Record K D :=
  (⟨n % A.M, Nat.mod_lt _ A.hM⟩, fun b d k =>
    ⟨word (P*A.H b) (C b) X ((d.val+1)*n + k.val*(P*A.H b)), hD b X _⟩)

private def divisorIndex (hK : ∀ b, A.H b ≤ K) (b : B) (i : ι b) : Fin (3*K) :=
  ⟨A.d b i - 1, by
    have := A.d_pos b i
    have := A.d_hi b i
    have := (A.T_le b).trans (hK b)
    omega⟩

private def blockIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin 3 :=
  ⟨(A.d b i * v.val) / (P * A.H b), by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP (A.H_pos b))]
    calc
      A.d b i * v.val < A.d b i * P := Nat.mul_lt_mul_of_pos_left v.isLt (A.d_pos b i)
      _ ≤ (3 * A.H b) * P := Nat.mul_le_mul_right P <|
        (A.d_hi b i).trans (Nat.mul_le_mul_left _ (A.T_le b))
      _ = 3 * (P * A.H b) := by ring⟩

private def slotIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin (P*A.H b) :=
  ⟨(A.d b i * v.val) % (P * A.H b), Nat.mod_lt _ (Nat.mul_pos hP (A.H_pos b))⟩

private def decode (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (z : A.Record K D) (v : Fin P) : ℝ :=
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i (z.1.val + v.val) *
    (L (A.d b i) * (z.2 b (A.divisorIndex hK b i) (A.blockIndex hP b i v)).val
      (A.slotIndex hP b i v))))

private theorem decode_record (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) (X n : ℕ) :
    A.decode hP hK (A.record K hD X n) = word P (A.prediction C) X n := by
  funext v
  unfold decode word prediction
  apply congrArg clip
  refine sum_congr rfl fun b _ => congrArg (A.q b * ·) (sum_congr rfl fun i _ => ?_)
  dsimp only [record, divisorIndex, blockIndex, slotIndex, word]
  rw [A.U_mod b i _ _ ((Nat.mod_modEq n A.M).add_right v.val), Nat.sub_add_cancel (A.d_pos b i),
    Nat.add_assoc, Nat.div_add_mod', ← Nat.mul_add]

/-- Three sliding words per possible dilation suffice. No factor involving
the number of choices of the hidden labels occurs. -/
theorem slides_count (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      S.card ≤ A.M * ∏ b, (D b).card ^ (9*K) := by
  classical
  let S := univ.image (A.decode (D := D) hP hK)
  refine ⟨S, fun X n => mem_image.mpr ⟨A.record K hD X n, mem_univ _,
    A.decode_record hP hK hD X n⟩, ?_⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  change Fintype.card (Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  exact le_of_eq (congrArg (A.M * ·) (prod_congr rfl fun b _ => by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, show 3 * (3*K) = 9*K by omega]))

theorem slides_log (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      Real.log S.card ≤ Real.log A.M + ∑ b, 9 * (K : ℝ) * Real.log (D b).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_count hP hK hD
  have hs₀ : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_, hS 0 0⟩)
  have hM : 0 < (A.M : ℝ) := Nat.cast_pos.mpr A.hM
  have hd (b : B) : 0 < ((D b).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (D b).Nonempty from ⟨_, hD b 0 0⟩)
  have hn (b : B) (_ : b ∈ univ) : ((D b).card : ℝ) ^ (9*K) ≠ 0 :=
    (pow_pos (hd b) _).ne'
  refine ⟨S, hS, (Real.log_le_log hs₀ (Nat.cast_le (α := ℝ) |>.mpr hs)).trans_eq ?_⟩
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_mul hM.ne' (prod_ne_zero_iff.mpr hn), Real.log_prod hn]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- A numerical version of the initial segment budget. One power of the largest
initial segment length remains in reserve after the words are assembled. -/
theorem slides_budget (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hK₀ : 0 < K) (hB : Fintype.card B ≤ K)
    (hM : Real.log A.M ≤ (K : ℝ)^3) (hN : (K : ℝ)^4 ≤ (primes P).card)
    (hL : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      (K : ℝ) * Real.log S.card ≤ 10 * (primes P).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_log hP hK hD
  refine ⟨S, hS, (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_⟩
  let N : ℝ := (primes P).card
  have hpos : (0:ℝ) < K := Nat.cast_pos.mpr hK₀
  have hm : (K:ℝ) * Real.log A.M ≤ N :=
    (mul_le_mul_of_nonneg_left hM hpos.le).trans ((by ring : (K:ℝ) * K^3 = K^4).le.trans hN)
  have hc : (K:ℝ) * (∑ b, 9 * (K:ℝ) * Real.log (D b).card) ≤ 9 * N := by
    apply le_of_mul_le_mul_left _ hpos
    simp only [mul_sum]
    calc
      _ ≤ ∑ _b : B, 9 * N := sum_le_sum fun b _ => by
        convert mul_le_mul_of_nonneg_left (hL b) (by norm_num : (0:ℝ) ≤ 9) using 1
        ring
      _ = Fintype.card B * (9 * N) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (K:ℝ) * (9 * N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by unfold N; positivity)
  rw [mul_add]
  exact (add_le_add hm hc).trans_eq (by unfold N; ring)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Average
/-! # Averaging the signed initial segment predictions

The common output is chosen independently of the final prime. At a multiple
of a top prime all the extra factors agree with their values on the low
grid, so a single signed average controls every prime in the band.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t ε : ℝ} {f : Obs} {C : B → Obs}

private theorem convex (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (y : ∀ b, ι b → ℝ) :
    |x - clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * y b i))| ≤
      |A.R n - 1| + ∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * |x - y b i|) := by
  have e : x - (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * y b i)) =
      (1 - A.R n) * x + ∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (x - y b i)) := by
    simp only [R, mul_sub, sum_sub_distrib, sub_mul, sum_mul, mul_assoc, one_mul]
    ring
  refine (clip_dist hx _).trans ?_
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (A.q_nonneg b)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (A.q_nonneg b)
    exact sum_le_sum fun i _ => le_of_eq (by
      rw [abs_mul, abs_of_nonneg (A.w_nonneg b i), abs_mul, abs_of_nonneg (A.U_nonneg b i n)])

/-- The pointwise comparison uses one observation for the whole prime band. -/
theorem prediction_le (hf : UnitBound f) (C : B → Obs) {p : ℕ} (hp : p ∈ primes P)
    (X n : ℕ) :
    |f X n - A.prediction C X (p*n)| ≤
      |A.R n - 1| + ∑ b, A.q b * ∑ i, A.w b i * A.localError f C p b i X n := by
  unfold prediction localError
  simp only [A.U_p p hp]
  exact A.convex _ (hf X n) n (fun b i => L (A.d b i) * C b X (A.d b i * (p*n)))

theorem prediction_bound (u : Cut) (hf : UnitBound f) (hC : ∀ b, UnitBound (C b))
    {p : ℕ} (hp : p ∈ primes P) :
    I u 2 (fun X n => |f X n - A.prediction C X (p*n)|) ≤
      I u 2 (fun _ n => |A.R n - 1|) +
      ∑ b, A.q b * ∑ i, A.w b i * I u 2 (A.localError f C p b i) := by
  let E (b : B) : Obs := fun X n => ∑ i, A.w b i * A.localError f C p b i X n
  have he (b : B) : Bdd (E b) :=
    bdd_weighted (A.w b) _ (A.localError_bdd hf hC p b)
  have hR := (A.R_bdd.sub (bdd_const 1)).abs
  have hq := bdd_weighted A.q E he
  refine (I_mono u 2 (hf.bdd.sub ((A.prediction_unit C).bdd.comp (p * ·))).abs (hR.add hq)
    (A.prediction_le hf C hp)).trans_eq ?_
  rw [I_add u 2 hR hq, I_weighted u 2 A.q E he]
  refine congrArg (_ + ·) (sum_congr rfl fun b _ => congrArg (A.q b * ·) ?_)
  exact I_weighted u 2 (A.w b) _ (A.localError_bdd hf hC p b)

/-- Complete-period inputs supplied by the initial segment arithmetic. -/
structure Mass (ε : ℝ) : Prop where
  unit : ∀ b i, Haar.mean A.M (A.U b i) = 1
  periodic : ∀ b, Haar.Depends A.M (A.W b)
  lower : ∀ b, 1 - ε ≤ Haar.mean A.M (A.W b)
  mix : Haar.mean A.M (fun n => (A.R n - 1)^2) ≤ ε^2

theorem full_mul (u : Cut) (k : ℕ) (b : B) {e : Obs} (he : Bdd e) :
    I u k (fun X n => A.full b n * e X n) =
      ∑ i, A.w b i * I u k (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * e X n) := by
  have hb (i : ι b) : Bdd (fun X n =>
      (Erase.mark (A.d b i) n * A.U b i n) * e X n) :=
    ((bdd_mark _ 0).mul (A.U_bdd b i)).mul he
  rw [← I_weighted u k (A.w b) _ hb]
  exact I_congr u k fun X n _ _ => by simp only [full, sum_mul, mul_assoc]

/-- At a fixed bin initial segment, restoring all available divisors costs at most
twice the weighted mass lost on the interval of length `16 * T`. -/
theorem inner_bound (hm : A.Mass ε) (hf : Fit u F f (t^2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6*A.T b ≤ F) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    (∑ i, A.w b i * I u 2 (A.localError f C p b i)) ≤
      (A.M : ℝ) * (3*t) + (I u (16*A.T b) (fun X n =>
        A.W b n * rowError f C p b X n) / (A.T b : ℝ) + 32*ε) := by
  have he := rowError_bdd hf.bound hC p b
  have he' : ∀ X n, rowError f C p b X n ≤ 2 := by
    intro X n
    exact (abs_sub _ _).trans ((add_le_add (hf.bound X n) (hC b X _)).trans_eq (by norm_num))
  refine le_trans ?_ (add_le_add le_rfl (A.restore u b hm.unit (hm.periodic b) (hm.lower b) he he'))
  rw [A.full_mul u _ b he, sum_div]
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (A.local_bound hf ht (Nat.cast_nonneg A.M) (A.U_cap hm.unit) hF hC p b i) (A.w_nonneg b i))
  simpa only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_mul, A.w_sum b, one_mul]
    using h

theorem prime_bound (hm : A.Mass ε) (hε : 0 ≤ ε)
    (hf : Fit u F f (t^2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6*A.T b ≤ F) (hC : ∀ b, UnitBound (C b))
    {p : ℕ} (hp : p ∈ primes P) :
    I u 2 (fun X n => |f X n - A.prediction C X (p*n)|) ≤
      2*ε + ((A.M : ℝ) * (3*t) + ((∑ b, A.q b *
        (I u (16*A.T b) (fun X n => A.W b n * rowError f C p b X n) / (A.T b : ℝ))) +
        32*ε)) := by
  refine (A.prediction_bound u hf.bound hC hp).trans
    (add_le_add (A.R_distance u hε hm.mix) ?_)
  have h := sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
    (A.inner_bound hm hf ht hF hC p b) (A.q_nonneg b))
  simpa only [mul_add, sum_add_distrib, ← sum_mul, A.q_sum, one_mul] using h

/-- A single common prime band and prediction now work without initial segment
weights. All bounds use the ordinary law, with a finite fitting tolerance. -/
theorem recovery_bound (hm : A.Mass ε) (hε : 0 ≤ ε) (hne : (primes P).Nonempty)
    (hf : Fit u F f (t^2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6*A.T b ≤ F) (hC : ∀ b, UnitBound (C b)) :
    recoveryCost u P f (A.prediction C) ≤
      A.cost u f C + 34*ε + 3*((A.M : ℝ)*t) := by
  have h := expect_le_expect (s := primes P)
    (fun _ hp => A.prime_bound hm hε hf ht hF hC hp)
  simp only [expect_add_distrib, expect_const hne, expect_sum_comm,
    ← mul_expect, ← expect_div] at h
  refine h.trans_eq ?_
  unfold cost rowError
  ring

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Recovery
/-! # Recovery after removing the initial segment

The tolerances and length thresholds are chosen explicitly. The global
fit is needed only at the precision prescribed by the initial segment modulus.
The proof takes the ordinary cutoff limit before increasing any parameters.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- Quantitative length and record budget for the fixed common suffix. -/
structure Budget (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card B ≤ K
  period : Real.log A.M ≤ (K : ℝ)^3
  band : (K : ℝ)^4 ≤ (primes P).card
  words : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card

/-- Prefix and suffix estimates at a single choice of parameters. -/
structure Estimates (u : Cut) (ε : ℝ) (K F : ℕ) (t : ℝ) (f : Obs)
    (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  mass : A.Mass ε
  budget : A.Budget K D
  fit : Fit u F f (t^2)
  time : ∀ b, 6*A.T b ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  bound : ∀ b, UnitBound (C b)
  slides : ∀ b, Slides (P * A.H b) (C b) (D b)
  cost : A.cost u f C ≤ ε

include A in
theorem has_bin : Nonempty B := by
  by_contra! h
  have hh := A.q_sum
  simp at hh

variable {u : Cut} {K F : ℕ} {t ε η : ℝ} {f : Obs} {C : B → Obs}
  {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The ordinary conclusion at one scale. The error constant is `38` and
the logarithmic cost constant is `10`. -/
theorem remove (h : A.Estimates u ε K F t f C D) (hP : 0 < P)
    (hK : 0 < K) (hε : 0 ≤ ε) (he : 38*ε ≤ η) (hn : 10 ≤ η*K) :
    ∃ S : Finset (Fin P → ℝ), UnitBound (A.prediction C) ∧ Slides P (A.prediction C) S ∧
      Real.log S.card ≤ η * (primes P).card ∧
      Fit u 2 f (η^2) ∧ recoveryCost u P f (A.prediction C) ≤ η := by
  obtain ⟨S, hS, hs⟩ := A.slides_budget hP h.budget.length h.slides hK h.budget.bins
    h.budget.period h.budget.band h.budget.words
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hprime : (primes P).Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((pow_pos hK' 4).trans_le h.budget.band))
  refine ⟨S, A.prediction_unit C, hS, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hK'
    exact hs.trans ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans_eq (by ring))
  · obtain ⟨b⟩ := A.has_bin
    have hF := h.time b
    have hT := A.T_pos b
    have hm : (1:ℝ) ≤ A.M := by exact_mod_cast A.hM
    have ht := (le_mul_of_one_le_left h.tol hm).trans h.precise
    exact (h.fit.restrict (show 2 ≤ F by omega)).weaken
      (pow_le_pow_left₀ h.tol (by linarith only [ht, he, hε] : t ≤ η) 2)
  · exact (A.recovery_bound h.mass hε hprime h.fit h.tol h.time h.bound).trans
      (by linarith only [h.cost, h.precise, he])

end Family

/-- Arbitrarily precise initial segment estimates with arbitrarily large initial segment
and final scales. The finite alphabets can change with each choice. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
    ∃ (B : Type) (ι : B → Type) (_ : Fintype B) (_ : ∀ b, Fintype (ι b))
      (A : Family B ι P) (F : ℕ) (t : ℝ) (f : Obs)
      (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)),
      A.Estimates u ε K F t f C D

/-- Removing the initial segment produces ordinary recovery at every requested
tolerance and above every requested threshold. -/
theorem recovery {u : Cut} (h : Supply u) : Recovery u := by
  intro η hη N
  obtain ⟨k, hk⟩ := exists_nat_gt (10 / η)
  let n := max (N+1) k
  obtain ⟨P, K, hP, hK, B, ι, finB, finι, A, F, t, f, C, D, est⟩ :=
    h (η / 38) (by positivity) n
  have hkK : k ≤ K := (le_max_right _ _).trans hK
  have hn : 10 ≤ η * K := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact hk.le.trans (Nat.cast_le.mpr hkK)
  have hn₀ : N+1 ≤ n := le_max_left _ _
  obtain ⟨S, hC, hD, hsize, hf, herr⟩ :=
    A.remove est (by omega) (by omega) (by positivity) (by linarith) hn
  exact ⟨P, by omega, A.prediction C, S, f, hC, hD, hsize, hf, herr⟩

end Chowla.Prefix
end
end

-- Chowla.Prefix.Seed
/-! # The prior of the initial divisor

The full initial count is exactly the mixture of divisibility marks with
probabilities proportional to the reciprocal divisor. The mass deficit in
the ordinary initial estimate transfers to any common multiple of its period.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Divisors

/-- The initial divisor data from the first dictionary construction. -/
structure Seed (Q : ℕ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  pos : 0 < Q
  window : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  positive : 0 < mass A

namespace Seed

variable {Q : ℕ} (S : Seed Q)

abbrev Letter := ↥S.A
def prior (d : S.Letter) : ℝ := (d.val : ℝ)⁻¹ / mass S.A
def weight (n : ℕ) : ℝ := W S.A S.U S.V n
def uncut (n : ℕ) : ℝ := w S.A n / mass S.A

theorem d_pos (d : S.Letter) : 0 < d.val := S.pos.trans_le (S.window _ d.property).1

theorem d_dvd (d : S.Letter) : d.val ∣ (2*Q).factorial :=
  Nat.dvd_factorial (S.d_pos d) (S.window _ d.property).2.le

theorem prior_nonneg (d : S.Letter) : 0 ≤ S.prior d :=
  div_nonneg (by positivity) S.positive.le

theorem prior_sum : ∑ d, S.prior d = 1 := by
  unfold prior
  rw [← sum_div, sum_coe_sort S.A (fun d => (d:ℝ)⁻¹)]
  exact div_self S.positive.ne'

theorem weight_period : Haar.Depends (2*Q).factorial S.weight :=
  fun _ _ h => W_modEq S.pos S.window S.U S.V h

theorem uncut_period : Haar.Depends (2*Q).factorial S.uncut :=
  fun _ _ h => congrArg (· / mass S.A) (w_modEq S.pos S.window h)

theorem weight_nonneg (n : ℕ) : 0 ≤ S.weight n := W_nonneg _ _ _ _

theorem weight_le (n : ℕ) : S.weight n ≤ S.uncut n := W_le _ _ _ _

theorem weight_mul {d : ℕ} (hd : d.Coprime (2*Q).factorial) (n : ℕ) :
    S.weight (d*n) = S.weight n := W_coprime S.pos S.window S.U S.V hd n

theorem uncut_eq (n : ℕ) :
    S.uncut n = ∑ d : S.Letter, S.prior d * Erase.mark d.val n := by
  rw [uncut, w_nat, ← sum_coe_sort S.A (fun d => if d ∣ n then (1:ℝ) else 0), sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hd := S.d_pos d
  have hm := S.positive
  by_cases h : d.val ∣ n
  · simp only [prior, Erase.mark, ite_eq_left h]
    field_simp
  · simp [prior, Erase.mark, h]

variable {M : ℕ} [NeZero M]

theorem uncut_mean (hd : (2*Q).factorial ∣ M) : Haar.mean M S.uncut = 1 := by
  have he (d : S.Letter) := Haar.mean_mark M ((S.d_dvd d).trans hd)
  rw [show S.uncut = (fun n => ∑ d : S.Letter, S.prior d * Erase.mark d.val n)
    from funext S.uncut_eq, Haar.mean_sum M _ (fun d n => S.prior d * Erase.mark d.val n)]
  simp only [Haar.mean_const_mul, he, mul_one, S.prior_sum]

/-- Only the initial loss estimate on the unit grid is needed. -/
theorem weight_mass {u : Cut} {ε : ℝ} (hd : (2*Q).factorial ∣ M)
    (hloss : I u 1 (fun _ n => S.uncut n - S.weight n) ≤ ε) :
    1 - ε ≤ Haar.mean M S.weight := by
  have hp : Haar.Depends M (fun n => S.uncut n - S.weight n) := fun x y h =>
    congrArg₂ (· - ·) (S.uncut_period.of_dvd hd x y h) (S.weight_period.of_dvd hd x y h)
  rw [Haar.I_eq_mean u 1 M hp, Nat.cast_one, one_mul, Haar.mean_sub, S.uncut_mean hd] at hloss
  linarith only [hloss]

end Seed

end Chowla.Prefix
end
end

-- Chowla.Prefix.Records
/-! # From the record alphabet to an initial segment budget -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- Storing one residue modulo the factorial suffices for every prime
and every initial divisor below `3 * K`. -/
theorem log_factorial_bound {K : ℕ} (hk : 9 ≤ K) :
    Real.log ((3*K).factorial : ℝ) ≤ (K : ℝ)^3 := by
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos (3*K)))
    (Nat.cast_le.mpr (Nat.factorial_le_pow (3*K)))
  rw [Nat.cast_pow, Real.log_pow] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (3*K)))
    (Nat.cast_nonneg _)).trans ?_)
  have hk' : (9 : ℝ) ≤ K := by exact_mod_cast hk
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk' (sq_nonneg (K : ℝ))]

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The input is an aligned record alphabet of size `L b`. One offset and
two such records give the sliding dictionary for that bin initial segment. -/
theorem budget_of_records (hP : 0 < P) (hK : 9 ≤ K) (hH : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hB : Fintype.card B ≤ K) (hM : A.M ≤ (3*K).factorial)
    (hlog : Real.log P ≤ K) (hN : 4 * (K : ℝ)^4 ≤ (primes P).card)
    (L : B → ℕ) (hcard : ∀ b, (D b).card ≤ P * A.H b * (L b)^2)
    (hL : ∀ b, 4 * (K : ℝ)^3 * Real.log (L b) ≤ (primes P).card) :
    A.Budget K D := by
  refine ⟨hH, hB,
    (Real.log_le_log (Nat.cast_pos.mpr A.hM) (Nat.cast_le.mpr hM)).trans (log_factorial_bound hK),
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hN, ?_⟩
  intro b
  have hd : 0 < (D b).card := card_pos.mpr ⟨_, hD b 0 0⟩
  have hR := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hd) (Nat.cast_le.mpr (hcard b))
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hh : 0 < (A.H b : ℝ) := Nat.cast_pos.mpr (A.H_pos b)
  have hl : 0 < L b := by
    by_contra! hl
    have h := hd.trans_le (hcard b)
    simp [Nat.eq_zero_of_le_zero hl] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hh.ne', Real.log_pow,
    Nat.cast_ofNat] at hR
  have h₀ := (Real.log_le_self hh.le).trans (Nat.cast_le.mpr (hH b))
  have h₁ := hR.trans (add_le_add (add_le_add hlog h₀) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (K:ℝ)^3), hL b, hN]

theorem W_mass_le {ε : ℝ} (hm : A.Mass ε) (u : Cut) (k : ℕ) (b : B) :
    I u k (fun _ n => A.W b n) ≤ k :=
  (I_mono u k (A.W_bdd b) (A.full_bdd b) (fun _ n => A.W_le b n)).trans_eq
    (A.full_mass u k b hm.unit)

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Scale
/-! # Bounding the number and period of the initial segment labels

Every label determines a nonempty set of possible prime products. Different
labels have disjoint sets of products. Their common length bound therefore
controls both the number of labels and every prime that can be chosen.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

/-- The length comparisons needed before selecting the suffix prime.
They allow nonintegral bin endpoints and rounding in earlier stages. -/
structure Scale {ι : Type*} [Fintype ι] (s : ι → Slot) (Q P K : ℕ) where
  H : Label s → ℕ
  T : Label s → ℕ
  separate : StageBins.Separate s
  start : 2 ≤ Q
  lower : ∀ p ∈ StageBins.S s, 2*Q < p
  top : 3*K < P
  time_pos : ∀ a, 0 < T a
  time_le : ∀ a, T a ≤ H a
  length : ∀ a, H a ≤ K
  lo : ∀ a c, T a ≤ Q * Fixed.d (chosen s a) c
  hi : ∀ a c, 2*Q * Fixed.d (chosen s a) c ≤ 3*T a

namespace Scale

variable {ι : Type*} [Fintype ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)

include G

theorem prod_le (a : Label s) (c : Fixed.Choice (chosen s a)) :
    Fixed.d (chosen s a) c ≤ K := by
  have hQ := G.start
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 2*Q by omega)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem start_le : 2*Q ≤ 3*K := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Label s))
  obtain ⟨c⟩ := (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  exact (Nat.le_mul_of_pos_right _ (Fixed.d_pos _ c)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem upper {p : ℕ} (hp : p ∈ StageBins.S s) : p ≤ K := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  have hx (k : ι) : ∃ (a : (s k).Label) (r : ((s k).bin a).Letter), k = i → r.val = p := by
    by_cases h : k = i
    · subst k
      exact ⟨j, ⟨p, hj⟩, fun _ => rfl⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty (s k).Label)
      obtain ⟨r⟩ := (inferInstance : Nonempty ((s k).bin a).Letter)
      exact ⟨a, r, fun h' => (h h').elim⟩
  choose a c hc using hx
  have hd : p ∣ Fixed.d (chosen s a) c := by
    rw [← hc i rfl]
    exact dvd_prod_of_mem (fun k => (c k).val) (mem_univ i)
  exact (Nat.le_of_dvd (Fixed.d_pos _ c) hd).trans (G.prod_le a c)

/-- Recovering the bin label from any prime product uses only disjointness. -/
theorem label_eq {a a' : Label s} (c : Fixed.Choice (chosen s a))
    (c' : Fixed.Choice (chosen s a'))
    (he : Fixed.d (chosen s a) c = Fixed.d (chosen s a') c') : a = a' := by
  funext i
  by_contra h
  have hp := (chosen s a i).prime (c i)
  have hd : (c i).val ∣ Fixed.d (chosen s a') c' :=
    he ▸ (show (c i).val ∣ Fixed.d (chosen s a) c from
      dvd_prod_of_mem (fun j => (c j).val) (mem_univ i))
  refine (hp.coprime_iff_not_dvd.mp ?_) hd
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes hp ((chosen s a' j).prime (c' j))).mpr ?_
  intro heq
  by_cases hij : i = j
  · subst j
    exact disjoint_left.mp ((s i).disj (a i) (a' i) h) (c i).property
      (heq.symm ▸ (c' i).property)
  exact disjoint_left.mp (G.separate hij) ((s i).bin_subset (a i) (c i).property)
    (heq.symm ▸ (s j).bin_subset (a' j) (c' j).property)

theorem card_labels [DecidableEq ι] : Fintype.card (Label s) ≤ K := by
  let c (a : Label s) := Classical.choice (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  let index (a : Label s) : Fin K := ⟨Fixed.d (chosen s a) (c a) - 1, by
    have := G.prod_le a (c a)
    have := Fixed.d_pos _ (c a)
    omega⟩
  have hinj : Function.Injective index := by
    intro a a' h
    have hv := congrArg Fin.val h
    dsimp only [index] at hv
    apply G.label_eq (c a) (c a')
    have := Fixed.d_pos _ (c a)
    have := Fixed.d_pos _ (c a')
    omega
  exact (Fintype.card_le_of_injective index hinj).trans_eq (Fintype.card_fin _)

theorem q_dvd : StageBins.q s ∣ (3*K).factorial :=
  G.separate.q_dvd <| fun p hp => Nat.dvd_factorial (StageBins.prime s hp).pos
    ((G.upper hp).trans (by omega))

theorem seed_dvd : (2*Q).factorial ∣ (3*K).factorial :=
  Nat.factorial_dvd_factorial G.start_le

theorem seed_coprime : (2*Q).factorial.Coprime (StageBins.q s) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun j _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  have hs : p ∈ StageBins.S s :=
    mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j hp⟩
  exact ((StageBins.prime s hs).coprime_factorial_of_lt (G.lower p hs)).symm

theorem top_coprime {p : ℕ} (hp : p ∈ primes P) (r : ℕ) (hr : r ∈ StageBins.S s) :
    r.Coprime p := by
  obtain ⟨⟨hp', _⟩, hprime⟩ := mem_primes.mp hp
  exact (Nat.coprime_primes (StageBins.prime s hr) hprime).mpr
    (show r < p from by have := G.top; have := G.upper hr; omega).ne

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Bridge
/-! # Combining the initial divisor prior with the initial segment slots

The conditional labels are pairs of an initial divisor and a uniformly
sampled prime tuple. The product of the initial mark and the new prime
marks is the mark of their product. In the averaged extra weight the
initial divisor prior sums out completely.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}

/-- The hidden initial divisor and one prime from each selected bin. -/
abbrev Hidden (Z : Seed Q) (s : ι → Slot) (a : Label s) :=
  Z.Letter × Fixed.Choice (chosen s a)

/-- The product of the initial prior and the conditional uniform law. -/
def joint (Z : Seed Q) (s : ι → Slot) (a : Label s) (z : Hidden Z s a) : ℝ :=
  Z.prior z.1 / (Fintype.card (Fixed.Choice (chosen s a)) : ℝ)

theorem joint_mul (Z : Seed Q) (s : ι → Slot) (a : Label s) (f : Z.Letter → ℝ)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * (f z.1 * g z.2) =
      (∑ d, Z.prior d * f d) * (𝔼 c, g c) := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  dsimp only [joint]
  ring

theorem joint_extra (Z : Seed Q) (s : ι → Slot) (a : Label s)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * g z.2 = 𝔼 c, g c := by
  simpa only [one_mul, mul_one, Z.prior_sum] using joint_mul Z s a (fun _ => 1) g

theorem joint_sum (Z : Seed Q) (s : ι → Slot) (a : Label s) :
    ∑ z, joint Z s a z = 1 := by
  simpa only [mul_one, Fintype.expect_const] using joint_extra Z s a (fun _ => 1)

namespace Scale

variable (G : Scale s Q P K)
include G

omit [DecidableEq ι] in
theorem letter_coprime (Z : Seed Q) (d : Z.Letter) {r : ℕ} (hr : r ∈ StageBins.S s) :
    r.Coprime d.val :=
  ((G.seed_coprime.of_dvd_left (Z.d_dvd d)).of_dvd_right
    (StageBins.prime_dvd_q s hr)).symm

omit [DecidableEq ι] in
theorem product_coprime (Z : Seed Q) (a : Label s) (z : Hidden Z s a) :
    z.1.val.Coprime (Fixed.d (chosen s a) z.2) :=
  Nat.Coprime.prod_right fun i _ =>
    (G.letter_coprime Z z.1 (StageBins.subset s a
      (mem_biUnion.mpr ⟨i, mem_univ _, (z.2 i).property⟩))).symm

theorem full_eq (Z : Seed Q) (a : Label s) (n : ℕ) :
    (∑ z, joint Z s a z *
      (Erase.mark (z.1.val * Fixed.d (chosen s a) z.2) n * Fixed.U (chosen s a) z.2 n)) =
      Z.uncut n * Fixed.L (chosen s a) n := by
  rw [Z.uncut_eq, (G.separate.fixed a).L_eq, ← joint_mul Z s a
    (fun d => Erase.mark d.val n)
    (fun c => Erase.mark (Fixed.d (chosen s a) c) n * Fixed.U (chosen s a) c n)]
  exact sum_congr rfl fun z _ => by rw [mark_mul_of_coprime (G.product_coprime Z a z), mul_assoc]

omit [DecidableEq ι] in
theorem chosen_dvd (a : Label s) : Fixed.q (chosen s a) ∣ (3*K).factorial :=
  (StageBins.chosen_q_dvd s a).trans G.q_dvd

omit [DecidableEq ι] in
theorem extra_mul (Z : Seed Q) (a : Label s) (z : Hidden Z s a) (n : ℕ) :
    Fixed.U (chosen s a) z.2 (z.1.val * Fixed.d (chosen s a) z.2 * n) =
      Fixed.U (chosen s a) z.2 n := by
  have h (r : ℕ) (hr : r ∈ Fixed.off (chosen s a) z.2) : r.Coprime z.1.val :=
    G.letter_coprime Z z.1 (StageBins.subset s a (Fixed.off_subset _ _ hr))
  rw [Nat.mul_assoc, (Fixed.U_flags _ _).mul h, (G.separate.fixed a).U_mul]

omit [DecidableEq ι] in
theorem extra_prime {p : ℕ} (hp : p ∈ primes P) (a : Label s)
    (c : Fixed.Choice (chosen s a)) (n : ℕ) :
    Fixed.U (chosen s a) c (p*n) = Fixed.U (chosen s a) c n :=
  (Fixed.U_flags _ _).mul
    (fun r hr => G.top_coprime hp r (StageBins.subset s a (Fixed.off_subset _ _ hr))) n

/-- Concrete initial segment data formed from the output of the initial construction
and the slots through the end of the initial segment. -/
def family (Z : Seed Q) : Family (Label s) (Hidden Z s) P where
  q := StageBins.prior s
  w := joint Z s
  H := G.H
  T := G.T
  d a z := z.1.val * Fixed.d (chosen s a) z.2
  U a z := Fixed.U (chosen s a) z.2
  W a n := Z.weight n * Fixed.L (chosen s a) n
  M := (3*K).factorial
  hM := Nat.factorial_pos _
  q_nonneg := StageBins.prior_nonneg s
  w_nonneg _ _ := div_nonneg (Z.prior_nonneg _) (Nat.cast_nonneg _)
  q_sum := StageBins.prior_sum s
  w_sum := joint_sum Z s
  T_pos := G.time_pos
  T_le := G.time_le
  d_lo a z := (G.lo a z.2).trans
    (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).1)
  d_hi a z := (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).2.le).trans (G.hi a z.2)
  U_nonneg _ _ _ := Fixed.U_nonneg _ _ _
  U_mod a z := (Fixed.U_dep _ z.2).of_dvd (G.chosen_dvd a)
  U_d := G.extra_mul Z
  U_p _ hp a z := G.extra_prime hp a z.2
  W_nonneg _ _ := mul_nonneg (Z.weight_nonneg _) (Fixed.L_nonneg _ _)
  W_le a n := (mul_le_mul_of_nonneg_right (Z.weight_le n) (Fixed.L_nonneg _ _)).trans_eq
    (G.full_eq Z a n).symm

theorem W_prime (Z : Seed Q) {p : ℕ} (hp : p ∈ primes P) (a : Label s) (n : ℕ) :
    (G.family Z).W a (p*n) = (G.family Z).W a n := by
  have h := (mem_primes.mp hp).2.coprime_factorial_of_lt
    ((G.start_le.trans_lt G.top).trans_le (mem_primes.mp hp).1.1)
  exact congrArg₂ (· * ·) (Z.weight_mul h n)
    ((Fixed.L_flags (chosen s a)).mul
      (fun r hr => G.top_coprime hp r (StageBins.subset s a hr)) n)

theorem R_eq (Z : Seed Q) (n : ℕ) :
    (G.family Z).R n = ∑ a, StageBins.prior s a * Fixed.A (chosen s a) n := by
  unfold Family.R
  refine sum_congr rfl fun a _ => congrArg (StageBins.prior s a * ·) ?_
  exact joint_extra Z s a (fun c => Fixed.U (chosen s a) c n)

/-- All mass hypotheses are consequences of the seed loss and the
reciprocal prime budget of the initial segment slots. -/
theorem mass (Z : Seed Q) {u : Cut} {ε : ℝ}
    (hloss : I u 1 (fun _ n => Z.uncut n - Z.weight n) ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) : (G.family Z).Mass ε := by
  let : NeZero (3*K).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z
    exact ((G.separate.fixed a).U_density (G.chosen_dvd a) z.2).integral
  · intro a
    exact (Z.weight_period.of_dvd G.seed_dvd).mul
      ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))
  · intro a
    have h := Haar.mean_mul (3*K).factorial G.seed_dvd (G.chosen_dvd a)
      (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
      (Fixed.L_dep (chosen s a))
    rw [((G.separate.fixed a).L_density (G.chosen_dvd a)).integral, mul_one] at h
    exact (Z.weight_mass G.seed_dvd hloss).trans_eq h.symm
  · simp only [G.R_eq Z]
    exact (G.separate.variance_A G.q_dvd).trans hbudget

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Block
/-! # Multiplying the rounded stage lengths

The time parameter is built out of the integer parts of the individual
stages. Rounding is taken before multiplying across stages. The same
calculation applies to an initial segment or a suffix of any number of stages.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

namespace Block

variable {r k Q P K : ℕ}

/-- The product of the rounded stage multipliers. -/
def step (b : Fin r × Fin k → Bin) : ℕ :=
  ∏ j : Fin r, ⌊Fixed.X (fun i => b (j,i))⌋₊

theorem step_pos (b : Fin r × Fin k → Bin) : 0 < step b := by
  refine prod_pos fun j _ => Nat.floor_pos.mpr ?_
  exact one_le_prod₀ fun i _ => (b (j,i)).hx

theorem step_le_X (b : Fin r × Fin k → Bin) : (step b : ℝ) ≤ Fixed.X b := by
  rw [step, Nat.cast_prod, Fixed.X, Fintype.prod_prod_type]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
    Nat.floor_le (Fixed.X_pos (fun i => b (j,i))).le

theorem d_eq (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) :
    Fixed.d b c = ∏ j, Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) :=
  Fintype.prod_prod_type (fun a => (c a).val)

theorem step_le_d (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) : step b ≤ Fixed.d b c :=
  Nat.cast_le (α := ℝ) |>.mp ((step_le_X b).trans (Fixed.X_le b c))

theorem d_le_step {L : ℝ} (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    (Fixed.d b c : ℝ) ≤ L^r * (step b : ℝ) := by
  rw [d_eq, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, step, Nat.cast_prod]

theorem budget_le {v : ℝ} (s : Fin r × Fin k → Slot)
    (hv : 0 < v) (h : ∀ i, v ≤ (s i).V) :
    StageBins.budget s ≤ 8 * r * k / v := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hv (h i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

theorem step_upper {L : ℝ} (hL : L^r ≤ 3/2) (Q : ℕ)
    (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    2*Q * Fixed.d b c ≤ 3 * (Q * step b) := by
  have hd := (d_le_step b c h).trans
    (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (step b)))
  have he : 2*(Q : ℝ) * Fixed.d b c ≤ 3 * (Q * (step b : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  exact_mod_cast he

theorem length_le {y z : ℝ} (b : Fin r × Fin k → Bin)
    (hQ : (Q:ℝ)^2 ≤ y) (hX : y * Fixed.X b ≤ z) :
    Q^2 * step b ≤ ⌊z⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (mul_le_mul hQ (step_le_X b) (Nat.cast_nonneg _) ((sq_nonneg _).trans hQ)).trans hX

/-- The initial segment scale with sharp integer stage lengths. -/
def scale (s : Fin r × Fin k → Slot) {L : ℝ} (hL : L^r ≤ 3/2)
    (hs : StageBins.Separate s) (hQ : 2 ≤ Q)
    (hl : ∀ p ∈ StageBins.S s, 2*Q < p) (ht : 3*K < P)
    (hH : ∀ a, Q^2 * step (chosen s a) ≤ K)
    (h : ∀ (a : Label s) (c : Fixed.Choice (chosen s a)) (j : Fin r),
      (Fixed.d (fun i => chosen s a (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => chosen s a (j,i))⌋₊) : Scale s Q P K where
  H a := Q^2 * step (chosen s a)
  T a := Q * step (chosen s a)
  separate := hs
  start := hQ
  lower := hl
  top := ht
  time_pos a := Nat.mul_pos (by omega) (step_pos _)
  time_le a := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self _)
  length := hH
  lo a c := Nat.mul_le_mul_left Q (step_le_d _ c)
  hi a c := step_upper hL Q _ c (h a c)

end Block

end Chowla.Prefix
end
end

-- Chowla.Combine.Family
/-! # Combining all prefixes in a common prime band

Here Q is a clipping threshold and K an upper bound for the word lengths
before the final suffix. The available record budget pays for the exposure
at parameter Q⁻². The comparison with the lower word uses tolerance ε/32.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law

variable {P K F : ℕ} {B Q t ε : ℝ} {Y : Obs} {u : Cut}

/-- Uniform bound on the two costs of choosing the common row. -/
def charge (P : ℕ) (B Q : ℝ) : ℝ :=
  (10 + 256*B^2 * (1 + (P : ℝ) / (primes P).card)) / Q

theorem penalty_le {D : ℕ} (hs : (primes P).Nonempty)
    (hQ : 2 ≤ Q) (hQK : Q^2 ≤ K) (hD : 0 < D)
    (hL : 4 * (K:ℝ)^3 * Real.log D ≤ (primes P).card) (B : ℝ) :
    penalty P D B Q (1 / Q^2) ≤ charge P B Q := by
  have hQ₀ : 0 < Q := by linarith
  have hK : 1 ≤ (K : ℝ) := by nlinarith
  have hM : (0:ℝ) < (primes P).card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hlog : 0 ≤ Real.log D :=
    Real.log_nonneg (by exact_mod_cast hD)
  have hpow : Q^4 ≤ 4 * (K:ℝ)^3 := by
    have h := pow_le_pow_left₀ (sq_nonneg Q) hQK 2
    linarith only [h, mul_le_mul_of_nonneg_right hK (sq_nonneg (K:ℝ)), sq_nonneg (K:ℝ)]
  have hbound := (mul_le_mul_of_nonneg_right hpow hlog).trans hL
  have hp : price (primes P).card D (1 / Q^2) ≤ 10 / Q^2 := by
    unfold price
    field_simp
    linarith only [hbound]
  unfold penalty charge tailCost
  exact (add_le_add (mul_le_mul_of_nonneg_left hp hQ₀.le) le_rfl).trans_eq (by field_simp; ring)

variable {β : Type*} {ι : β → Type*} [Fintype β] [∀ b, Fintype (ι b)]
  {A : Prefix.Family β ι P} {σ : β → Type*}

/-- A record selector and its readout for each initial segment. The prime band,
the fit, and the law are common to every initial segment. -/
structure Records (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type*) where
  pick : ∀ b, ℕ → ℕ → σ b
  row : ∀ b, σ b → ℕ → Fin (P*A.H b) → ℝ
  decodes : ∀ b, Decodes P (A.H b) B (A.W b) (pick b) (row b)

namespace Records

def meanBefore (R : Records A B σ) (u : Cut) (Y : Obs) : ℝ :=
  ∑ b, A.q b * before u (A.T b) P (A.H b) (A.W b) (R.pick b) (R.row b) Y

variable [∀ b, Fintype (σ b)] {R : Records A B σ}

/-- Uniform estimates for each candidate suffix, before making the choice. -/
structure Inputs (R : Records A B σ) (u : Cut) (ε : ℝ) (K F : ℕ) (Q t : ℝ) (Y : Obs) : Prop where
  mass : A.Mass ε
  band_pos : 0 < P
  length_pos : 9 ≤ K
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card β ≤ K
  period : A.M ≤ (3*K).factorial
  band_log : Real.log P ≤ K
  band_card : 4 * (K : ℝ)^4 ≤ (primes P).card
  records : ∀ b, 4 * (K:ℝ)^3 * Real.log (Fintype.card (σ b)) ≤ (primes P).card
  invariant : ∀ b, ∀ p ∈ primes P, ∀ n, A.W b (p*n) = A.W b n
  fit : Fit u F Y (t^2)
  time : ∀ b, A.T b * P * 32 ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  threshold : 2 ≤ Q
  scale : Q^2 ≤ K
  cap : 4*B ≤ Q
  fit_error : B*t^2 ≤ ε^2/8192
  exposure_error : charge P B Q ≤ ε^2/8192

/-- At the chosen suffix the row fitting error is small on average over all prefixes. -/
structure Ready (R : Records A B σ) (u : Cut) (ε : ℝ) (K F : ℕ) (Q t : ℝ) (Y : Obs) : Prop
    extends R.Inputs u ε K F Q t Y where
  row_error : R.meanBefore u Y ≤ ε^2/8192

/-- Combining each initial segment separately loses no factor equal to the number
of prefixes. All tolerances are fixed before averaging. -/
theorem Ready.estimates (h : R.Ready u ε K F Q t Y) (hε : 0 < ε) :
    ∃ (C : β → Obs) (D : ∀ b, Finset (Fin (P*A.H b) → ℝ)),
      A.Estimates u ε K F t Y C D := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (by have := h.length_pos; omega)
  have hs : (primes P).Nonempty :=
    card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) h.band_card))
  have hQ := h.threshold
  have hQ' : 0 < Q := by linarith
  have hθ : 1 / Q^2 ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  let τ := ε/32
  have hall (b : β) := (R.decodes b).lower h.band_pos (A.H_pos b) (A.T_pos b) hs h.fit
    (h.time b) (h.invariant b) (by simpa using A.W_mass_le h.mass u (16*A.T b) b)
    hQ' h.cap (by positivity) hθ τ
  choose C D hC hD hcard hcost using hall
  have hbudget := A.budget_of_records h.band_pos h.length_pos h.length hD
    h.bins h.period h.band_log h.band_card (fun b => Fintype.card (σ b)) hcard h.records
  have htime (b : β) : 6 * A.T b ≤ F := by
    refine le_trans ?_ (h.time b)
    have := Nat.le_mul_of_pos_right (A.T b) h.band_pos
    omega
  refine ⟨C,D,h.mass,hbudget,h.fit,htime,h.tol,h.precise,hC,hD,?_⟩
  have hc (b : β) : A.q b * (τ * lowCost u (A.T b) P (A.W b) Y (C b)) ≤
      A.q b * (16*τ^2 + 8 * before u (A.T b) P (A.H b) (A.W b) (R.pick b) (R.row b) Y +
        64 * charge P B Q + 4*B*t^2) := by
    have hd : 0 < Fintype.card (σ b) := Fintype.card_pos_iff.mpr ⟨R.pick b 0 0⟩
    refine mul_le_mul_of_nonneg_left ((hcost b).trans ?_) (A.q_nonneg b)
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (penalty_le hs hQ h.scale hd (h.records b) B) (by norm_num))) le_rfl
  have hsum : τ * A.cost u Y C ≤ 16*τ^2 + 8*R.meanBefore u Y + 64*charge P B Q + 4*B*t^2 := by
    have hq := sum_le_sum (s := univ) (fun b _ => hc b)
    simp only [mul_add, sum_add_distrib, ← sum_mul, A.q_sum, one_mul] at hq
    simp only [mul_left_comm (A.q _) τ, mul_left_comm (A.q _) (8:ℝ), ← mul_sum] at hq
    exact hq
  have hτ : 0 < τ := by unfold τ; positivity
  apply le_of_mul_le_mul_left _ hτ
  unfold τ at hsum ⊢
  linarith only [hsum, h.fit_error, h.row_error, h.exposure_error, sq_nonneg ε]

end Records

end Chowla.Combine
end
end

-- Chowla.Combine.Supply
/-! # Choosing one suffix and reducing to the initial segment estimates

The choice can change the prime scale, the lengths, and the record
alphabets. The initial segment average is taken before making this choice.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Combine
open Law

/-- Data at a candidate suffix, with a declared bound on the weighted
row fitting error. The initial segment family includes all initial segment choices. -/
def Candidate (u : Cut) (ε : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
  ∃ (β : Type) (ι : β → Type) (_ : Fintype β) (_ : ∀ b, Fintype (ι b))
    (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type) (_ : ∀ b, Fintype (σ b))
    (R : Records A B σ) (F : ℕ) (Q t : ℝ) (Y : Obs),
    R.Inputs u ε K F Q t Y ∧ R.meanBefore u Y ≤ e

/-- One common suffix giving enough accuracy for all prefixes together. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, Candidate u ε N (ε^2/8192)

variable {u : Cut} {ε : ℝ} {N : ℕ}

theorem Candidate.select {δ : Type*} [Fintype δ] (w e : δ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (h1 : ∑ d, w d = 1)
    (h : ∀ d, Candidate u ε N (e d)) (havg : ∑ d, w d * e d ≤ ε^2/8192) :
    Candidate u ε N (ε^2/8192) := by
  have hne : (univ : Finset δ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨d, _, hd⟩ := exists_min_image univ e hne
  have hmin : e d ≤ ε^2/8192 := by
    calc
      _ = ∑ i, w i * e d := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (hw i)).trans havg
  obtain ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he⟩ := h d
  exact ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he.trans hmin⟩

/-- The input with one weighted mean over suffixes suffices. -/
theorem supply_of_mean (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (δ : Type) (_ : Fintype δ) (w e : δ → ℝ),
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d = 1) ∧
      (∀ d, Candidate u ε N (e d)) ∧ ∑ d, w d * e d ≤ ε^2/8192) : Supply u := by
  intro ε hε N
  obtain ⟨δ,hδ,w,e,hw,h1,hd,havg⟩ := h ε hε N
  exact Candidate.select w e hw h1 hd havg

theorem prefix_supply (h : Supply u) : Prefix.Supply u := by
  intro ε hε N
  obtain ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he⟩ := h ε hε N
  have ready : R.Ready u ε K F Q t Y := ⟨hi,he⟩
  obtain ⟨C,D,est⟩ := ready.estimates hε
  exact ⟨P,K,hP,hK,β,ι,hβ,hι,A,F,t,Y,C,D,est⟩

/-- The prime-row estimates yield a common small sliding dictionary. -/
theorem recovery (h : Supply u) : Law.Recovery u :=
  Prefix.recovery (prefix_supply h)

end Chowla.Combine
end
end

-- Chowla.Combine.Scale
/-! # Explicit scale comparisons for combining rows

The elementary lower bound for primes in a dyadic interval suffices. The
factorial modulus already used for the initial segment prediction also controls
the squared covariance error. No further fitting precision is needed.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Combine
open Law

structure Costs (P K : ℕ) (B Q ε : ℝ) : Prop where
  length : 200 ≤ K
  large : K^6 ≤ P
  log : Real.log P ≤ K
  threshold : 2 ≤ Q
  scale : Q^2 ≤ K
  lower : 1 ≤ B
  cap : 4*B ≤ Q
  saving : 20000000 * B^2 * Real.log P ≤ ε^2 * Q

namespace Costs

variable {P K : ℕ} {B Q ε t : ℝ} (h : Costs P K B Q ε)
include h

theorem large_band : 200^4 ≤ P :=
  calc
    200^4 ≤ K^4 := Nat.pow_le_pow_left h.length _
    _ ≤ K^6 := Nat.pow_le_pow_right (by have := h.length; omega) (by decide)
    _ ≤ _ := h.large

theorem band_pos : 0 < P := lt_of_lt_of_le (by decide) h.large_band

theorem one_le_log : 1 ≤ Real.log P := by
  have h₄ : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h₄.trans (Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 4 ≤ P from le_trans (by decide) h.large_band)))

theorem count : (P : ℝ) ≤ 8 * K * (primes P).card :=
  (Sieve.prime_count h.large_band).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.log (by norm_num))
      (Nat.cast_nonneg _))

theorem band_card : 4 * (K : ℝ)^4 ≤ (primes P).card := by
  have hk : (200:ℝ) ≤ K := by exact_mod_cast h.length
  have hk' : 0 < (K : ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) by positivity)
  refine le_trans ?_ h.count
  refine le_trans ?_ (show (K : ℝ)^6 ≤ P by exact_mod_cast h.large)
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (K:ℝ) by linarith)
    (show 0 ≤ (K:ℝ)^5 by positivity)]

theorem records {L : ℕ} (hL : (K:ℝ)^5 * Real.log L ≤ P) :
    4 * (K:ℝ)^3 * Real.log L ≤ (primes P).card := by
  have hk : (200:ℝ) ≤ K := by exact_mod_cast h.length
  have hk' : 0 < (K : ℝ) := by linarith
  have hlog : 0 ≤ Real.log L := by
    by_cases hl : L = 0
    · simp [hl]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hl)
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) by positivity)
  refine le_trans ?_ (hL.trans h.count)
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (K:ℝ) by linarith)
    (show 0 ≤ (K:ℝ)^4 * Real.log L by positivity)]

theorem exposure_error : charge P B Q ≤ ε^2 / 8192 := by
  have hQ : 0 < Q := by linarith only [h.threshold]
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by have := h.length; omega)
  have hm : (0:ℝ) < (primes P).card := lt_of_lt_of_le (by positivity) h.band_card
  have hcnt := (div_le_iff₀ hm).mpr (Sieve.prime_count h.large_band)
  have hlog := h.one_le_log
  have hB : 1 ≤ B^2 := one_le_pow₀ h.lower
  have hprod := one_le_mul_of_one_le_of_one_le hB hlog
  unfold charge
  rw [div_le_iff₀ hQ]
  linarith only [h.saving, hprod, mul_le_mul_of_nonneg_left hlog (sq_nonneg B),
    mul_le_mul_of_nonneg_left hcnt (sq_nonneg B)]

theorem fit_error (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε) :
    B*t^2 ≤ ε^2/8192 := by
  have hk : (200:ℝ) ≤ K := by exact_mod_cast h.length
  have hB : B ≤ (K:ℝ) := by nlinarith only [h.cap, h.threshold, h.scale]
  have hfac : (K:ℝ)^2 ≤ (3*K).factorial := by
    have hn : K^2 ≤ (3*K).factorial := by
      refine le_trans ?_ (Nat.factorial_le (show K+1 ≤ 3*K by have := h.length; omega))
      rw [Nat.factorial_succ, sq]
      exact Nat.mul_le_mul (Nat.le_succ K) (Nat.self_le_factorial K)
    exact_mod_cast hn
  have hcube : 8192 ≤ (K:ℝ)^3 :=
    (show (8192 : ℝ) ≤ 200^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk 3)
  have hd : 8192 * B ≤ ((3*K).factorial : ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hfac 2)
    linarith only [hB, mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hx := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hprec 2
  rw [mul_pow] at hx
  linarith only [hx, mul_le_mul_of_nonneg_right hd (sq_nonneg t)]

end Costs

end Chowla.Combine
end
end

-- Chowla.Combine.RecordSize
/-! # Counting the public data in a prime-row record

All selected suffix primes are small enough that one residue modulo a
factorial contains their entire table. The estimate uses the separation
of the bins and an elementary factorial bound.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Combine
open Entropy

private theorem factorial_log_le {P m : ℕ} (hm : m ≤ P) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log P := by
  by_cases hzero : m = 0
  · simp [hzero]
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos m))
    (Nat.cast_le.mpr (Nat.factorial_le_pow m))
  rw [Nat.cast_pow, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) (Nat.cast_le.mpr hm))
    (Nat.cast_nonneg _))

theorem record_size {P K L M : ℕ} {ι : Type*} [Fintype ι] {b : ι → Bin}
    (hK : 200 ≤ K) (hP : K^9 ≤ P) (hlog : Real.log P ≤ K)
    (hL : 0 < L) (hD : (K:ℝ)^6 * Real.log L ≤ P) (hm : 0 < M)
    (hM : M ≤ (3*K).factorial) (hs : Fixed.Separate b)
    (hb : ∀ p ∈ Fixed.S b, p*K^7 ≤ P) :
    (K:ℝ)^5 * Real.log ((L*(M*Fixed.q b):ℕ):ℝ) ≤ P := by
  have hK' : 0 < K := by omega
  have hk : (200:ℝ) ≤ K := by exact_mod_cast hK
  let m := P / K^7
  have hm₀ : m ≤ P := Nat.div_le_self _ _
  have hd : Fixed.q b ∣ m.factorial := by
    refine hs.q_dvd fun p hp => Nat.dvd_factorial (Fixed.prime b hp).pos ?_
    exact (Nat.le_div_iff_mul_le (pow_pos hK' 7)).mpr (hb p hp)
  have hq := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Fixed.q_pos b))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _) hd))
  have hq' := hq.trans ((factorial_log_le hm₀).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))
  have hq'' : (K:ℝ)^6 * Real.log (Fixed.q b) ≤ P := by
    refine (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (K:ℝ)^6)).trans ?_
    have hm' : (m : ℝ) * (K:ℝ)^7 ≤ P := by exact_mod_cast Nat.div_mul_le_self P (K^7)
    linarith only [hm']
  have hm' := (Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hm)
    (Nat.cast_le.mpr hM)).trans (Prefix.log_factorial_bound (show 9 ≤ K by omega))
  have hm'' : (K:ℝ)^6 * Real.log M ≤ P := by
    refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (K:ℝ)^6)).trans ?_
    rw [← pow_add]
    exact_mod_cast hP
  have hq₀ := Fixed.q_pos b
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hK' : (0:ℝ) < K)
  linarith only [hq'', hm'', hD, mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P : (0:ℝ) ≤ P),
    Nat.cast_nonneg P (α := ℝ)]

end Chowla.Combine
end
end
