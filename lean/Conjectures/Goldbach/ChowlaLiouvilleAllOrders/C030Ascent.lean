import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C019Sample
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C026Rows

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Ascent.Divide
/-! # The first multiple and the positions along a divisor row

On the positive integers the first multiple at or after n has quotient
one plus the integer quotient of n−1. Under an ordinary cutoff each
lower sample is therefore repeated d times exactly.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

/-- Quotient at the first multiple in the upper block. -/
def base (d n : ℕ) := (n-1)/d + 1

variable {d n v H N : ℕ}

theorem hit_position (hd : 0 < d) (hn : 0 < n) (hh : d ∣ n+v) :
    n+v = d * (base d n + v/d) := by
  let r := (n-1) % d + 1 + v % d
  have hr : n+v = r + d*((n-1)/d + v/d) := by
    rw [mul_add]
    unfold r
    have h₁ := Nat.mod_add_div (n-1) d
    have h₂ := Nat.mod_add_div v d
    omega
  have hrd : d ∣ r := (Nat.dvd_add_left (dvd_mul_right d _)).mp (hr ▸ hh)
  have hrlo : d ≤ r := Nat.le_of_dvd (by unfold r; omega) hrd
  have hrhi : r < d+d := by
    unfold r
    have := Nat.mod_lt (n-1) hd
    have := Nat.mod_lt v hd
    omega
  have hr' : r = d := by
    by_contra h
    have hx := Nat.le_of_dvd (show 0 < r-d by omega) (Nat.dvd_sub hrd (dvd_refl _))
    omega
  rw [hr, hr', base]
  ring

/-- Position in the preceding word read at a hit. -/
def index (hd : 0 < d) (hsize : N ≤ d*H) (v : Fin N) : Fin H :=
  ⟨v.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.mul_comm]
    exact v.isLt.trans_le hsize)⟩

theorem sum_hits_le (hd : 0 < d) (hn : 0 < n) (hsize : N ≤ d*H)
    (w : Fin N → ℝ) (g : Fin H → ℝ)
    (hmiss : ∀ v : Fin N, ¬ d ∣ n + v.val → w v = 0)
    (hhit : ∀ v : Fin N, d ∣ n + v.val → w v = g (index hd hsize v))
    (hg : ∀ i, 0 ≤ g i) :
    ∑ v, w v ≤ ∑ i, g i := by
  let S := univ.filter fun v : Fin N => d ∣ n + v.val
  have hinj : Set.InjOn (index hd hsize) S := by
    intro v hv u hu he
    have h₁ := hit_position hd hn (mem_filter.mp hv).2
    have h₂ := hit_position hd hn (mem_filter.mp hu).2
    have he' : v.val / d = u.val / d := congrArg Fin.val he
    rw [he'] at h₁
    exact Fin.ext (Nat.add_left_cancel (h₁.trans h₂.symm))
  rw [← sum_subset (subset_univ S) (fun v hv h => hmiss v
    (fun hd' => h (mem_filter.mpr ⟨hv,hd'⟩)))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (index hd hsize))) (fun i _ _ => hg i))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun v hv => hhit v (mem_filter.mp hv).2)

theorem sum_base (hd : 0 < d) (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (d*N), g (base d (i+1))) = d * ∑ j ∈ range N, g (j+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have he (i : ℕ) (hi : i ∈ range d) : g (base d (d*N+i+1)) = g (N+1) := by
      simp only [base, Nat.add_sub_cancel, Nat.mul_add_div hd,
        Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

theorem I_base (u : Cut) (t : ℕ) (hd : 0 < d) {g : Obs} (hg : Bdd g) :
    I u (d*t) (fun X n => g X (base d n)) = d * I u t g := by
  rw [← I_const_mul u t _ hg]
  have he : raw (d*t) (fun X n => g X (base d n)) =
      raw t (fun X n => (d : ℝ) * g X n) := by
    funext X
    rw [raw, raw, Nat.mul_assoc, sum_base hd (g X), ← mul_sum]
  unfold I
  rw [he]

end Chowla.Ascent
end
end

-- Chowla.Ascent.Word
/-! # Block codes and normalized ordinary risk -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
namespace Chowla.Ascent

/-- A bounded code with a deterministic finite dictionary. -/
structure Code (H : ℕ) where
  book : Finset (Fin H → ℝ)
  read : ℕ → ℕ → Fin H → ℝ
  mem : ∀ X n, read X n ∈ book
  bound : ∀ word ∈ book, ∀ i, |word i| ≤ 1

namespace Code

variable {H : ℕ} (a : Code H)

def cost : ℝ := Real.log (2 * (a.book.card : ℝ))

theorem card_pos : 0 < a.book.card := Finset.card_pos.mpr ⟨_, a.mem 0 0⟩
theorem card_le_exp : (a.book.card : ℝ) ≤ Real.exp a.cost := by
  have h : 0 < (a.book.card : ℝ) := by exact_mod_cast a.card_pos
  rw [cost, Real.exp_log (by positivity)]
  linarith

theorem abs_le (X n : ℕ) (i : Fin H) : |a.read X n i| ≤ 1 :=
  a.bound _ (a.mem X n) i

theorem bdd (i : Fin H) : Bdd (fun X n => a.read X n i) :=
  ⟨1, fun X n => a.abs_le X n i⟩

end Code

/-- A residue weight that is stable on multiplication by units. -/
structure Weight where
  M : ℕ
  pos : 0 < M
  W : ℕ → ℝ
  nonneg : ∀ z, 0 ≤ W z
  periodic : Haar.Depends M W
  invariant : ∀ d, Nat.Coprime d M → ∀ z, W (d*z) = W z
  mass : ∀ (u : Cut) (k : ℕ), I u k (fun _ n => W n) ≤ k

namespace Weight

variable (w : Weight)

instance : NeZero w.M := ⟨w.pos.ne'⟩

theorem bdd : Bdd (fun _ n => w.W n) := w.periodic.bdd

theorem mean_le (u : Cut) {m : ℕ} [NeZero m] (hd : w.M ∣ m) :
    Haar.mean m w.W ≤ 1 := by
  have h := w.mass u 1
  rw [Haar.I_eq_mean u 1 m (w.periodic.of_dvd hd), Nat.cast_one, one_mul] at h
  exact h

theorem mean_block (u : Cut) (k H : ℕ) :
    I u k (fun _ n => ∑ v : Fin H, w.W (n+v)) ≤ (k : ℝ)*H := by
  rw [I_sum u k univ (fun v : Fin H => fun _ n => w.W (n+v))
    (fun v _ => (w.periodic.shift v).bdd)]
  simp only [I_shift u k w.bdd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (w.mass u k) (Nat.cast_nonneg _)

end Weight

variable {H t : ℕ} (u : Cut)

def blockLoss (f : Obs) (W : ℕ → ℝ) (a : Code H) : Obs :=
  fun X n => ∑ i : Fin H, W (n+i) * (f X (n+i) - a.read X n i)^2

/-- Mean square loss normalized by both the cutoff and the block length. -/
def err (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  I u t (blockLoss f W a) / (t * (H : ℝ))

theorem err_eq_risk (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) :
    err u t f W a = Sample.risk u t H f W a.read / (t * (H : ℝ)) := rfl

variable {f : Obs} {W : ℕ → ℝ}

theorem blockLoss_bdd (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n)) :
    Bdd (blockLoss f W a) :=
  bdd_sum univ (fun i : Fin H => fun X n => W (n+i) * (f X (n+i) - a.read X n i)^2)
    (fun i _ => (hW.comp (· + i.val)).mul (((hf.comp (· + i.val)).sub (a.bdd i)).sq))

theorem blockLoss_nonneg (a : Code H) (f : Obs) (hW : ∀ z, 0 ≤ W z) (X n : ℕ) :
    0 ≤ blockLoss f W a X n :=
  sum_nonneg fun _ _ => mul_nonneg (hW _) (sq_nonneg _)

theorem err_nonneg (t : ℕ) (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n))
    (hW₀ : ∀ z, 0 ≤ W z) : 0 ≤ err u t f W a :=
  div_nonneg (I_nonneg u t (blockLoss_bdd a hf hW) (blockLoss_nonneg a f hW₀)) (by positivity)

theorem err_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ) (W : ι → ℕ → ℝ)
    (a : Code H) (hf : Bdd f) (hW : ∀ j, Bdd (fun _ n => W j n)) :
    (∑ j, w j * err u t f (W j) a) = err u t f (Haar.mixture w W) a := by
  have h (X n : ℕ) : blockLoss f (Haar.mixture w W) a X n =
      ∑ j, w j * blockLoss f (W j) a X n := by
    simp only [blockLoss, Haar.mixture, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  unfold err
  rw [show blockLoss f (Haar.mixture w W) a = _ from funext (fun X => funext (h X))]
  rw [I_sum u t univ (fun j X n => w j * blockLoss f (W j) a X n)
    (fun j _ => (bdd_const _).mul (blockLoss_bdd a hf (hW j))), sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [I_const_mul u t _ (blockLoss_bdd a hf (hW j)), mul_div_assoc]

end Chowla.Ascent
end
end

-- Chowla.Ascent.FitLimit
/-! # Simultaneous refinement of the ordinary fit

Use one ultrafilter on bounded predictions which eventually satisfies
every fixed finite precision requirement. All codes are independent of
this choice. After taking the finite stage estimates, an ordinary fit
can satisfy all of the finitely many resulting bounds simultaneously.
-/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

variable (u : Cut)

def prediction (j : ℕ) : Obs :=
  Classical.choose (exists_fit u j (show 0 < 1 / ((j:ℝ)+1) by positivity))

def fits : Ultrafilter Obs := u.U.map (prediction u)

theorem eventually_fit (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ f in (fits u : Filter Obs), Fit u b f δ := by
  change ∀ᶠ j in (u.U : Filter ℕ), Fit u b (prediction u j) δ
  filter_upwards [(eventually_ge_atTop b).filter_mono u.large,
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).filter_mono
      u.large] with j hj h
  have hfit : Fit u j (prediction u j) (1 / ((j:ℝ)+1)) :=
    Classical.choose_spec (exists_fit u j (show 0 < 1 / ((j:ℝ)+1) by positivity))
  exact (hfit.restrict hj).weaken (le_of_lt h)

theorem eventually_unit : ∀ᶠ f in (fits u : Filter Obs), UnitBound f :=
  (eventually_fit u 0 zero_lt_one).mono (fun _ h => h.bound)

/-- A finite family of ordinary statistics can be evaluated after
arbitrarily accurate fits. -/
def value (F : Obs → ℝ) : ℝ := limUnder (fits u : Filter Obs) F

theorem tendsto_value {F : Obs → ℝ} {C : ℝ} (hC : ∀ f, UnitBound f → |F f| ≤ C) :
    Tendsto F (fits u : Filter Obs) (𝓝 (value u F)) := by
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-C) C ∈ (fits u).map F := by
    change ∀ᶠ f in (fits u : Filter Obs), F f ∈ Set.Icc _ _
    exact (eventually_unit u).mono (fun f hf => abs_le.mp (hC f hf))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

variable {H : ℕ} {W : ℕ → ℝ} {f g : Obs}

def risk (t : ℕ) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  value u (fun f => err u t f W a)

theorem letter_sq_le (a : Code H) (hf : UnitBound f) (X n : ℕ) (i : Fin H) :
    (f X (n+i)-a.read X n i)^2 ≤ 4 := by
  rw [← sq_abs]
  have h := (abs_sub _ _).trans (add_le_add (hf X (n+i)) (a.abs_le X n i))
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)

theorem tendsto_err (t : ℕ) (hW : Bdd (fun _ n => W n)) (a : Code H) :
    Tendsto (fun f => err u t f W a) (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  obtain ⟨c, hc⟩ := hW
  have hc' : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  refine tendsto_value u (C := t * ((H:ℝ) * (c*4)) / (t * (H:ℝ))) fun f hf => ?_
  rw [err, abs_div, abs_of_nonneg (show 0 ≤ t * (H:ℝ) by positivity)]
  refine div_le_div_of_nonneg_right (I_abs_bound u t (fun X n => ?_)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (H:ℝ)*(c*4) = ∑ _i : Fin H, c*4 := by simp
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul (hc X (n+i)) (letter_sq_le a hf X n i) (sq_nonneg _) hc'

theorem risk_nonneg (t : ℕ) (hW : Bdd (fun _ n => W n)) (hW₀ : ∀ z, 0 ≤ W z)
    (a : Code H) : 0 ≤ risk u t W a := by
  refine ge_of_tendsto (tendsto_err u t hW a) ?_
  exact (eventually_unit u).mono (fun _ hf => err_nonneg u t a hf.bdd hW hW₀)

theorem risk_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ)
    (W : ι → ℕ → ℝ) (a : Code H) (hW : ∀ i, Bdd (fun _ n => W i n)) :
    (∑ i, w i * risk u t (W i) a) = risk u t (Entropy.Haar.mixture w W) a := by
  apply tendsto_nhds_unique (f := fun f => ∑ i, w i * err u t f (W i) a)
    (tendsto_finsetSum _ (fun i _ => (tendsto_err u t (hW i) a).const_mul (w i)))
  have hb : Bdd (fun _ n => Entropy.Haar.mixture w W n) :=
    bdd_sum univ (fun i _ n => w i * W i n) fun i _ => (bdd_const _).mul (hW i)
  apply (tendsto_err u t hb a).congr'
  exact (eventually_unit u).mono (fun _ hf => (err_mixture u t w W a hf.bdd hW).symm)

end Chowla.Ascent
end
end

-- Chowla.Ascent.Dilate
/-! # Refinement of predictions after a fixed dilation -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

variable {H t d : ℕ} {W : ℕ → ℝ} {f g : Obs} (u : Cut)

private theorem abs_sq_diff {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(x-z)^2 - (y-z)^2| ≤ 4*|x-y| := by
  rw [sq_sub_sq, sub_sub_sub_cancel_right, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  linarith [(abs_sub _ _).trans (add_le_add hx hz),
    (abs_sub _ _).trans (add_le_add hy hz)]

theorem I_shiftSum (t H : ℕ) (hf : Bdd f) :
    I u t (fun X n => ∑ i : Fin H, f X (n+i)) = (H:ℝ) * I u t f := by
  rw [I_sum u t univ (fun i : Fin H => fun X n => f X (n+i))
    (fun i _ => hf.comp (· + i.val))]
  simp only [I_shift u t hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abs_err_sub (t : ℕ) (a : Code H) {C : ℝ} (hW : ∀ z, |W z| ≤ C)
    (hf : UnitBound f) (hg : UnitBound g) :
    |err u t f W a - err u t g W a| ≤
      (4*C*H / (t*(H:ℝ))) * I u t (fun X n => |f X n - g X n|) := by
  have hw : Bdd (fun _ n => W n) := ⟨C, fun _ n => hW n⟩
  have hC := (abs_nonneg _).trans (hW 0)
  have hfb := blockLoss_bdd a hf.bdd hw
  have hgb := blockLoss_bdd a hg.bdd hw
  let e : Obs := fun X n => |f X n - g X n|
  have he : Bdd e := (hf.bdd.sub hg.bdd).abs
  have hsum : Bdd (fun X n => ∑ i : Fin H, e X (n+i)) :=
    bdd_sum univ (fun i : Fin H => fun X n => e X (n+i))
      (fun i _ => he.comp (· + i.val))
  unfold err
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ t*(H:ℝ) by positivity),
    div_mul_eq_mul_div, ← I_sub u t hfb hgb, mul_assoc (4*C), ← I_shiftSum u t H he,
    ← I_const_mul u t _ hsum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_I_le u t (hfb.sub hgb)).trans ?_
  apply I_mono u t (hfb.sub hgb).abs ((bdd_const _).mul hsum)
  intro X n
  rw [blockLoss, blockLoss, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  refine le_trans (mul_le_mul (hW _) (abs_sq_diff (hf _ _) (hg _ _)
    (a.abs_le X n i)) (abs_nonneg _) hC) ?_
  unfold e
  exact le_of_eq (by ring)

def pull (d : ℕ) (f : Obs) : Obs := fun X n => L d * f X (d*n)

theorem pull_unit (d : ℕ) (hf : UnitBound f) : UnitBound (pull d f) := by
  intro X n
  rw [pull, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _)).trans (abs_L d)

theorem tendsto_pull_dist (t : ℕ) (hd : 0 < d) :
    Tendsto (fun f => I u t (fun X n => |pull d f X n - f X n|))
      (fits u : Filter Obs) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2)^2 / (4*((t:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 4*t*δ ≤ (ε/2)^2 := by
    rw [mul_comm _ δ, show δ = (ε/2)^2 / (4*((t:ℝ)+1)) from rfl, div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (sq_nonneg _)
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  filter_upwards [eventually_fit u (d*t) hδ, eventually_fit u t hδ] with f hf hg
  have h := hf.dilate hd
  have hn := I_nonneg u t (h.bound.bdd.sub hg.bound.bdd).abs (fun _ _ => abs_nonneg _)
  unfold pull
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (h.dist_le hg (half_pos hε).le he).trans_lt (half_lt_self hε)

/-- The same limiting error is obtained after pulling the target down
by any fixed positive divisor. No uniformity in the divisor is required. -/
theorem tendsto_err_pull (t : ℕ) (hd : 0 < d) (hW : Bdd (fun _ n => W n))
    (a : Code H) : Tendsto (fun f => err u t (pull d f) W a)
      (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  have h := tendsto_err u t hW a
  obtain ⟨C, hC⟩ := hW
  have he : Tendsto (fun f => err u t (pull d f) W a - err u t f W a)
      (fits u : Filter Obs) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (tendsto_pull_dist u t hd).const_mul (4*C*H / (t*(H:ℝ)))
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_unit u] with f hf
    rw [Real.norm_eq_abs]
    exact abs_err_sub u t a (fun n => hC 0 n) (pull_unit d hf) hf
  simpa only [sub_add_cancel, zero_add] using he.add h

end Chowla.Ascent
end
end

-- Chowla.Ascent.Extend
/-! # Raising the residue weight by a tuple of independent bins -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Weight

variable {ι : Type*} [Fintype ι] (w : Weight) {b : ι → Bin}

/-- The new weight uses the product of the old period and all bin primes. -/
def extend (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M) : Weight where
  M := w.M * Fixed.q b
  pos := Nat.mul_pos w.pos (Fixed.q_pos _)
  W := fun z => w.W z * Fixed.L b z
  nonneg := fun z => mul_nonneg (w.nonneg _) (Fixed.L_nonneg _ _)
  periodic := (w.periodic.of_dvd (dvd_mul_right _ _)).mul
    ((Fixed.L_dep b).of_dvd (dvd_mul_left _ _))
  invariant := by
    intro d hd z
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hd
    rw [w.invariant d h₁ z, (Fixed.L_flags b).mul
      (fun _ hp => h₂.symm.coprime_dvd_left (Fixed.prime_dvd_q b hp)) z]
  mass := by
    intro u k
    let : NeZero (w.M * Fixed.q b) := ⟨(Nat.mul_pos w.pos (Fixed.q_pos _)).ne'⟩
    have hL := hs.L_density (M := w.M * Fixed.q b) (dvd_mul_left _ _)
    have hm : w.M ∣ w.M * Fixed.q b := dvd_mul_right _ _
    have hw := w.periodic.of_dvd hm
    rw [Haar.I_eq_mean u k _ (hw.mul (hL.depends.of_dvd hL.divides)),
      Haar.mean_mul _ hm hL.divides hc.symm w.periodic hL.depends, hL.integral, mul_one]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (w.mean_le u hm)

theorem extend_bound {B R : ℝ} (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hw : ∀ z, w.W z ≤ B) (hR : Fixed.cap b ≤ R) (z : ℕ) :
    (w.extend hs hc).W z ≤ B * R^2 :=
  mul_le_mul (hw z) ((Fixed.L_le _ _).trans
    (pow_le_pow_left₀ (Fixed.cap_pos b).le hR 2))
    (Fixed.L_nonneg _ _) ((w.nonneg z).trans (hw z))

theorem d_dvd_q (b : ι → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q)
    (fun i _ => (b i).dvd_q _)

theorem row_invariant (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (c : Fixed.Choice b) (z : ℕ) :
    w.W (Fixed.d b c * z) * Fixed.U b c (Fixed.d b c * z) = w.W z * Fixed.U b c z := by
  rw [w.invariant _ (hc.coprime_dvd_left (d_dvd_q b c)), hs.U_mul c]

theorem row_bdd (b : ι → Bin) (c : Fixed.Choice b) :
    Bdd (fun _ n => w.W n * Fixed.U b c n) := by
  let : NeZero (Fixed.q b) := ⟨(Fixed.q_pos b).ne'⟩
  exact w.bdd.mul (Fixed.U_dep b c).bdd

/-- Total normalized incidence weight on the block. -/
theorem block_mass (u : Cut) {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    I u t (fun _ n => (t:ℝ)⁻¹ * ∑ v : Fin N, w.W (n+v) / N) ≤ 1 := by
  have hsum : Bdd (fun _ n => ∑ v : Fin N, w.W (n+v)) :=
    bdd_sum univ (fun v : Fin N => fun _ n => w.W (n+v))
      fun v _ => (w.periodic.shift v).bdd
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [I_const_mul u t _ (hsum.mul (bdd_const _)), I_mul_const u t hsum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (w.mean_block u t N) (by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

end Chowla.Ascent.Weight
end
end

-- Chowla.Ascent.Pull
/-! # Pulling an upper row to the shorter block -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

variable {H N d D : ℕ} {W : ℕ → ℝ} {f : Obs}

/-- Loss on a single row with the divisibility mark included. -/
def rowLoss (hd : 0 < d) (hsize : N ≤ d*H)
    (W : ℕ → ℝ) (a : Code H) (f : Obs) : Obs :=
  fun X n => ∑ v : Fin N, W (n+v) * mark d (n+v) *
    (f X (n+v) - L d * a.read X (base d n) (index hd hsize v))^2

theorem rowLoss_bdd (hd : 0 < d) (hsize : N ≤ d*H)
    (hw : Bdd (fun _ n => W n)) (a : Code H) (hf : Bdd f) :
    Bdd (rowLoss hd hsize W a f) :=
  bdd_sum univ (fun v : Fin N => fun X n => W (n+v) * mark d (n+v) *
    (f X (n+v) - L d * a.read X (base d n) (index hd hsize v))^2)
    (fun v _ => ((hw.comp (·+v.val)).mul (bdd_mark d v.val)).mul
      (((hf.comp (·+v.val)).sub ((bdd_const _).mul
        ((a.bdd (index hd hsize v)).comp (base d)))).sq))

theorem rowLoss_le (hd : 0 < d) (hsize : N ≤ d*H)
    (hw : ∀ z, 0 ≤ W z) (hinv : ∀ z, W (d*z) = W z)
    (a : Code H) (f : Obs) (X n : ℕ) (hn : 0 < n) :
    rowLoss hd hsize W a f X n ≤ d * blockLoss (pull d f) W a X (base d n) := by
  rw [rowLoss, blockLoss, mul_sum]
  refine sum_hits_le hd hn hsize _ _ (fun v h => ?_) (fun v h => ?_) (fun i => ?_)
  · simp [mark, h]
  · have he : n+v.val = d*(base d n + (index hd hsize v).val) := hit_position hd hn h
    have hs (x y : ℝ) : (x - L d * y)^2 = (L d * x - y)^2 := by
      rw [← show L d * (L d * x - y) = x - L d*y by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul], mul_pow, L_sq hd, one_mul]
    have hm : mark d (n+v.val) = d := ite_eq_left h
    simp only [hm]
    simp only [he, hinv, pull, hs]
    ring
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw _) (sq_nonneg _))

theorem I_rowLoss (u : Cut) (t : ℕ) (hd : 0 < d) (hD : D ≤ d)
    (hsize : N ≤ d*H) (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n))
    (hinv : ∀ z, W (d*z) = W z) (a : Code H) (hf : UnitBound f) :
    I u (D*t) (rowLoss hd hsize W a f) ≤
      (d:ℝ)^2 * I u t (blockLoss (pull d f) W a) := by
  have hF := blockLoss_bdd a (pull_unit d hf).bdd hb
  have hG := hF.comp (base d)
  have hbd := (bdd_const (d:ℝ)).mul hG
  refine le_trans (I_le u (D*t) (rowLoss_bdd hd hsize hb a hf.bdd)
    hbd (fun X n hn _ => rowLoss_le hd hsize hw hinv a f X n hn)) ?_
  refine le_trans (I_prefix u (Nat.mul_le_mul_right t hD) hbd fun X n =>
    mul_nonneg (Nat.cast_nonneg _) (blockLoss_nonneg a _ hw X (base d n))) ?_
  rw [I_const_mul u _ _ hG, I_base u t hd hF, sq, mul_assoc]

theorem norm_rowLoss (u : Cut) {t : ℕ}
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hd : 0 < d) (hDd : D ≤ d)
    (hsize : D*H ≤ d*H) {K : ℝ} (hk : (d:ℝ) ≤ K*D)
    (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n)) (hinv : ∀ z, W (d*z) = W z)
    (a : Code H) (hf : UnitBound f) :
    I u (D*t) (rowLoss hd hsize W a f) / ((↑(D*t) : ℝ)*↑(D*H)) ≤
      K^2 * err u t (pull d f) W a := by
  refine le_trans (div_le_div_of_nonneg_right
    (I_rowLoss u t hd hDd hsize hw hb hinv a hf) (by positivity)) ?_
  have hn := I_nonneg u t (blockLoss_bdd a (pull_unit d hf).bdd hb)
    (blockLoss_nonneg a _ hw)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hn)
      (by positivity)) ?_
  exact le_of_eq (by unfold err; push_cast; field_simp)

end Chowla.Ascent
end
end

-- Chowla.Ascent.Packet
/-! # Public residues and the tuple of row messages -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] {H N : ℕ}
  (w : Weight) (b : ι → Bin) (a : Code H)

abbrev Public := Fin (w.M * Fixed.q b)
abbrev Private := Fixed.Choice b → ↥a.book

def label (X n : ℕ) : Public w b × Private b a :=
  (⟨n % (w.M * Fixed.q b), Nat.mod_lt _ (Nat.mul_pos w.pos (Fixed.q_pos _))⟩,
    fun c => ⟨a.read X (base (Fixed.d b c) n), a.mem _ _⟩)

def messages (_ : Public w b) (c : Fixed.Choice b) (i : Private b a) : ↥a.book := i c

def read (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (_ : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) : ℝ :=
  L (Fixed.d b c) * x.val (index (Fixed.d_pos b c) (hsize c) v)

def lower (z : Public w b) (v : Fin N) : ℝ := w.W (z.val + v)

theorem read_bound (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (z : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) :
    |read w b a hsize z v c x| ≤ 1 := by
  rw [read, abs_mul, abs_L_eq (Fixed.d_pos b c), one_mul]
  exact a.bound x.val x.property _

theorem residue (X n v : ℕ) :
    (label w b a X n).1.val + v ≡ n + v [MOD w.M * Fixed.q b] :=
  (Nat.mod_modEq n (w.M * Fixed.q b)).add_right v

theorem upper_at (X n : ℕ) (v : Fin N) :
    lower w b (label w b a X n).1 v *
      Fixed.L b ((label w b a X n).1.val + v) = w.W (n+v) * Fixed.L b (n+v) :=
  congrArg₂ (· * ·) (w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _)))
    (Fixed.L_dep b _ _ ((residue w b a X n v).of_dvd (dvd_mul_left _ _)))

variable [DecidableEq ι]

def weights (N : ℕ) : Public w b → Fin N → Fixed.Choice b → ℝ :=
  incidence (Fixed.r b) Fin.val (lower w b)

theorem mass (hs : Fixed.Separate b) (X n : ℕ) (v : Fin N) :
    rowMass (weights w b N (label w b a X n).1 v) =
      (w.W (n+v) * Fixed.L b (n+v)) / N := by
  apply Eq.trans (incidence_mass (Fixed.r b) Fin.val (lower w b)
    (fun i => (b i).prime) hs.sep (label w b a X n).1 v)
  exact congrArg (· / (N:ℝ)) (upper_at w b a X n v)

theorem at_position (X n : ℕ) (v : Fin N) (c : Fixed.Choice b) :
    weights w b N (label w b a X n).1 v c =
      (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N *
        (w.W (n+v) * Fixed.U b c (n+v) * Erase.mark (Fixed.d b c) (n+v)) := by
  let y := (label w b a X n).1.val + v
  have hw : w.W y = w.W (n+v) :=
    w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _))
  have hq : y ≡ n+v.val [MOD Fixed.q b] :=
    (residue w b a X n v).of_dvd (dvd_mul_left _ _)
  have hu := Fixed.U_dep b c _ _ hq
  have hd := Haar.Depends.mark (Fixed.d b c) _ _ (hq.of_dvd (Weight.d_dvd_q b c))
  change (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N * w.W y *
    Erase.mark (Fixed.d b c) y * Fixed.U b c y = _
  rw [hw, hu, hd]
  ring

def input (u : Cut) (t : ℕ)
    (hsize : ∀ c, N ≤ Fixed.d b c * H) (f : Obs) : ℝ :=
  Ordinary.risk u t (fun _ _ => (t:ℝ)⁻¹) (label w b a) (weights w b N)
    (fun v X n => f X (n+v)) (readRows (messages w b a) (read w b a hsize))

theorem input_eq (u : Cut) (t : ℕ) (hsize : ∀ c, N ≤ Fixed.d b c * H) {f : Obs}
    (hf : UnitBound f) :
    input w b a u t hsize f = 𝔼 c : Fixed.Choice b,
      I u t (rowLoss (Fixed.d_pos b c) (hsize c)
        (fun z => w.W z * Fixed.U b c z) a f) / (t * (N:ℝ)) := by
  let F (c : Fixed.Choice b) := rowLoss (Fixed.d_pos b c) (hsize c)
    (fun z => w.W z * Fixed.U b c z) a f
  have hb (c) : Bdd (F c) :=
    rowLoss_bdd _ _ (w.row_bdd b c) _ hf.bdd
  rw [expect_eq_sum_div_card, ← sum_div, ← I_sum u t univ F (fun c _ => hb c)]
  have hs := bdd_sum univ F (fun c _ => hb c)
  rw [div_eq_mul_inv, div_eq_mul_inv, ← I_mul_const u t hs,
    ← I_mul_const u t (hs.mul (bdd_const _))]
  apply I_congr
  intro X n _ _
  simp only [at_position]
  simp only [readRows, Function.comp_apply, read, messages, F, rowLoss, label]
  rw [sum_comm]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
  rw [card_univ]
  ring

end Chowla.Ascent.Packet
end
end

-- Chowla.Ascent.Output
/-! # Extracting the next ordinary code from the finite decoder -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H N : ℕ} (u : Cut) (t : ℕ)
  (w : Weight) (b : ι → Bin) (a : Code H)

theorem choice_card : Fintype.card (Fixed.Choice b) ≤ ⌊Fixed.X b⌋₊ := by
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  rw [(b i).card]
  exact (div_le_one (b i).x_pos).mp (b i).mass_le_one

/-- Normalized loss of a word determined by the packet labels. -/
theorem output_eq (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (Z : Public w b → Fin N → Private b a → ℝ) (a' : Code N)
    (ha : ∀ X n v, a'.read X n v = Z (label w b a X n).1 v (label w b a X n).2)
    {f : Obs} (hf : UnitBound f) :
    Ordinary.singleRisk u t (fun _ _ => (t:ℝ)⁻¹) (label w b a) (weights w b N)
      (fun v X n => f X (n+v)) Z = err u t f (w.extend hs hc).W a' := by
  have h := blockLoss_bdd a' hf.bdd (w.extend hs hc).bdd
  rw [err, div_eq_mul_inv, ← I_mul_const u t h]
  apply I_congr
  intro X n _ _
  simp only [mass w b a hs, ha, blockLoss, mul_sum, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [Weight.extend]
  rw [mul_inv]
  ring

omit [DecidableEq ι] in
theorem cost_le {M d : ℕ} (a' : Code N) (hM : 0 < M) {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hd : d ≤ ⌊Fixed.X b⌋₊)
    (h : (a'.book.card : ℝ) ≤ M * Real.exp (θ * (d * C))) :
    a'.cost ≤ Real.log (2 * (M:ℝ)) + θ * ⌊Fixed.X b⌋₊ * C := by
  have ha : (0:ℝ) < a'.book.card := by exact_mod_cast a'.card_pos
  rw [Code.cost, Real.log_le_iff_le_exp (by positivity), Real.exp_add,
    Real.exp_log (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← mul_assoc, mul_assoc θ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hC) hθ)) (by positivity)

open scoped Classical

theorem extract (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {C θ β J : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h : Ordinary.StageOutput u t (fun _ _ => (t:ℝ)⁻¹) (label w b a)
      (weights w b N) (messages w b a) (read w b a hsize) C θ β J) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) + θ * ⌊Fixed.X b⌋₊ * C ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √β + √(√(8 * J)) := by
  obtain ⟨S, _, hbound, hcost, he⟩ := h
  let p := Ordinary.labelMass u t (fun _ _ => (t:ℝ)⁻¹) (label w b a)
  let Z := decoded p (weights w b N) (messages w b a) (read w b a hsize) S
  let a' : Code N := {
    book := dictionary p (weights w b N) (messages w b a) (read w b a hsize) S
    read := fun X n v => Z (label w b a X n).1 v (label w b a X n).2
    mem := fun X n => decoded_mem_dictionary p _ _ _ _ _ _
    bound := hbound }
  refine ⟨a', cost_le b a' (Nat.mul_pos w.pos (Fixed.q_pos _)) hC hθ (choice_card b) ?_, ?_⟩
  · rw [show Fintype.card (Public w b) = _ from Fintype.card_fin _] at hcost
    exact hcost
  intro f hf
  rw [← output_eq u t w b a hs hc Z a' (fun _ _ _ => rfl) hf]
  exact he (fun v X n => f X (n+v)) (fun v => hf.bdd.comp (· + v.val))

end Chowla.Ascent.Packet
end
end

-- Chowla.Ascent.Compression
/-! # Row compression for one fixed choice of bins -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H N D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem compression (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p) (ht : 0 < t) (hN : 0 < N)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {K B ρ θ : ℝ} (hk : ∀ c, (Fixed.d b c:ℝ) * H / N ≤ K)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) +
        θ * ⌊Fixed.X b⌋₊ * (H * ρ / B) ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √(((2:ℝ)^Fintype.card ι)⁻¹) +
            √(√(8 * (K * ((2:ℝ)^Fintype.card ι)⁻¹ * ρ * Fixed.cap b / θ))) := by
  classical
  refine extract u t w b a hs hc hsize (by positivity) hθ.le ?_
  have hn : I u t (fun _ _ => (t:ℝ)⁻¹) ≤ 1 := by
    rw [I_const, mul_inv_cancel₀ (by positivity)]
  have hm : I u t (fun _ n => (t:ℝ)⁻¹ * ∑ v : Fin N,
      (w.W (n+v) * Fixed.L b (n+v)) / N) ≤ 1 :=
    (w.extend hs hc).block_mass u ht hN
  refine Ordinary.prime_stage (M := fun _ _ => ↥a.book) u t (fun _ _ => (t:ℝ)⁻¹)
    (label w b a) (Fixed.r b) Fin.val (lower w b)
    (messages w b a) (read w b a hsize) B K ρ θ (fun i => (b i).cap)
    (fun i => (b i).prime) (fun i t => hwide _ (mem_biUnion.mpr
      ⟨i, mem_univ _, t.property⟩)) (fun _ => Subtype.val_injective)
    hs.sep hN hsize hk (bdd_const _) (fun _ _ => by positivity) hn hB
    (fun _ _ => w.nonneg _) (fun _ _ => hw _) (fun i => (b i).U_le)
    ?_ hρ hθ ?_ (read_bound w b a hsize)
  · refine le_trans (le_of_eq (I_congr u t (fun X n _ _ => ?_))) hm
    exact congrArg (_ * ·) (sum_congr rfl (fun v _ => congrArg (· / (N:ℝ))
      (upper_at w b a X n v)))
  · intro z c
    rw [Fintype.card_coe]
    exact a.card_le_exp.trans (Real.exp_le_exp.mpr ha)

theorem input_le (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D)
    (hsize : ∀ c, D*H ≤ Fixed.d b c * H)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K : ℝ} (hk : ∀ c, (Fixed.d b c:ℝ) ≤ K * D)
    {f : Obs} (hf : UnitBound f) :
    input w b a u (D*t) hsize f ≤
      K^2 * (𝔼 c, err u t (pull (Fixed.d b c) f)
        (fun n => w.W n * Fixed.U b c n) a) := by
  rw [input_eq w b a u (D*t) hsize hf, mul_expect]
  refine expect_le_expect fun c _ => norm_rowLoss u ht hH hD (Fixed.d_pos b c)
    (hDd c) (hsize c) (hk c) (fun z => mul_nonneg (w.nonneg _) (Fixed.U_nonneg b c z))
    (w.row_bdd b c) (w.row_invariant hs hc c) a hf

end Chowla.Ascent.Packet
end
end

-- Chowla.Ascent.FixedStep
/-! # One simultaneous fit estimate at fixed bins -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem risk_extra (t : ℕ) :
    (𝔼 c, risk u t (fun z => w.W z * Fixed.U b c z) a) =
      risk u t (fun z => w.W z * Fixed.A b z) a := by
  let p := fun _ : Fixed.Choice b => (Fintype.card (Fixed.Choice b):ℝ)⁻¹
  let F := fun c z => w.W z * Fixed.U b c z
  have he : (fun z => w.W z * Fixed.A b z) = Haar.mixture p F := by
    funext z
    simp only [Fixed.A, expect_eq_sum_div_card, card_univ, div_eq_inv_mul, p, F,
      Haar.mixture, ← mul_sum]
    ring
  rw [he, ← risk_mixture u t p F a (w.row_bdd b)]
  simp only [expect_eq_sum_div_card, card_univ, p, F, div_eq_inv_mul, ← mul_sum]

theorem tendsto_rows (t : ℕ) :
    Tendsto (fun f => 𝔼 c, err u t (pull (Fixed.d b c) f)
      (fun z => w.W z * Fixed.U b c z) a) (fits u : Filter Obs)
      (𝓝 (risk u t (fun z => w.W z * Fixed.A b z) a)) := by
  rw [← risk_extra u w b a t]
  simp only [expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun c _ => tendsto_err_pull u t (Fixed.d_pos b c)
    (w.row_bdd b c) a)).div_const _

/-- One dictionary at the new length. The bound includes the whole
public period. The right-hand risk tests the old code against the
average extra mark from this fixed tuple of bins. -/
theorem fixed_step (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hD' : D = ⌊Fixed.X b⌋₊)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K B ρ θ R : ℝ} (hK : 0 ≤ K) (hk : ∀ c, (Fixed.d b c:ℝ) ≤ K * D)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B)
    (hR : Fixed.cap b ≤ R) :
    ∃ a' : Code (D*H),
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) + θ * D * (H * ρ / B) ∧
      √(risk u (D*t) (w.extend hs hc).W a') ≤
        K * √(risk u t (fun z => w.W z * Fixed.A b z) a) +
          2 * √(((2:ℝ)^Fintype.card ι)⁻¹) +
          √(√(8 * (K * ((2:ℝ)^Fintype.card ι)⁻¹ * ρ * R / θ))) := by
  have hsize (c) : D*H ≤ Fixed.d b c * H := Nat.mul_le_mul_right _ (hDd c)
  have hwin (c) : (Fixed.d b c:ℝ)*H / (↑(D*H):ℝ) ≤ K := by
    rw [Nat.cast_mul, div_le_iff₀ (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk c) (Nat.cast_nonneg _)
  obtain ⟨a', hcost, herr⟩ := Packet.compression u w b a hs hc hwide
    (Nat.mul_pos hD ht) (Nat.mul_pos hD hH) hsize hwin hB hw hρ hθ ha
  refine ⟨a', by rwa [← hD'] at hcost, ?_⟩
  let β := ((2:ℝ)^Fintype.card ι)⁻¹
  let E (r : ℝ) := √(√(8 * (K * β * ρ * r / θ)))
  have hE : E (Fixed.cap b) ≤ E R := by
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR ?_) hθ.le) (by norm_num)))
    unfold β
    positivity
  have hright := ((((tendsto_rows u w b a t).const_mul (K^2)).sqrt).add_const
    (2*√β)).add_const (E R)
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hright
  refine le_of_tendsto_of_tendsto (tendsto_err u (D*t) (w.extend hs hc).bdd a').sqrt hright ?_
  filter_upwards [eventually_unit u] with f hf
  exact (herr f hf).trans (add_le_add (add_le_add
    (Real.sqrt_le_sqrt (Packet.input_le u w b a hs hc ht hH hD hsize hDd hk hf)) le_rfl) hE)

end Chowla.Ascent
end
end

-- Chowla.Ascent.Remove
/-! # Removing the extra mark after averaging the fresh bins -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {H t m M : ℕ} (u : Cut) (w : Weight) (a : Code H)

theorem err_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1)^2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) {f : Obs} (hf : UnitBound f) :
    err u t f (fun z => w.W z * G z) a ≤ err u t f w.W a + 4 * √R := by
  let g (z : ℕ) := w.W z * |G z - 1|
  have h₁ : Haar.Depends m (fun z => G z - 1) := hG.map (· - 1)
  have hg : Haar.Depends M g := (w.periodic.of_dvd hw).mul ((h₁.of_dvd hm).map abs)
  have hL := Haar.mean_mul_abs_le M hw hm hc.symm w.periodic h₁ (w.mean_le u hw) hr
  have hsum : Bdd (fun _ n => ∑ i : Fin H, g (n+i)) :=
    bdd_sum univ (fun i : Fin H => fun _ n => g (n+i)) fun i _ => (hg.shift i).bdd
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  have hpt : I u t (blockLoss f (fun z => w.W z * G z) a) ≤
      I u t (blockLoss f w.W a) +
      4 * ((H:ℝ) * (t * Haar.mean M g)) := by
    rw [← Haar.I_eq_mean u t M hg, ← I_shiftSum u t H hg.bdd,
      ← I_const_mul u t _ hsum,
      ← I_add u t (blockLoss_bdd a hf.bdd w.bdd) ((bdd_const _).mul hsum)]
    refine I_mono u t (blockLoss_bdd (W := fun n => w.W n * G n) a hf.bdd hwg)
      ((blockLoss_bdd a hf.bdd w.bdd).add ((bdd_const 4).mul hsum)) ?_
    intro X n
    rw [blockLoss, blockLoss, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hx := mul_nonneg (w.nonneg (n+i)) (abs_nonneg (G (n+i)-1))
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (G (n+i)-1))
      (w.nonneg (n+i))) (letter_sq_le a hf X n i) (sq_nonneg _) hx
    unfold g
    linarith only [h]
  unfold err
  refine le_trans (div_le_div_of_nonneg_right hpt (by positivity)) ?_
  rw [add_div]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4)))
  exact le_of_eq (by unfold g; field_simp)

theorem risk_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1)^2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) :
    risk u t (fun z => w.W z * G z) a ≤ risk u t w.W a + 4 * √R := by
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  refine le_of_tendsto_of_tendsto
    (tendsto_err (W := fun n => w.W n * G n) u t hwg a)
    ((tendsto_err u t w.bdd a).add_const _) ?_
  exact (eventually_unit u).mono (fun _ hf => err_remove u w a hw hm hc hG hr ht hH hf)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
open StageBins

/-- The lower code is fixed before the fresh bins are sampled. -/
theorem risk_over_bins (hs : Separate s) (hc : (q s).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) {α : ℝ} (hα : budget s ≤ α) :
    (∑ x, prior s x * risk u t
      (fun z => w.W z * Fixed.A (chosen s x) z) a) ≤
        risk u t w.W a + 4 * √(Real.exp α - 1) := by
  let M := w.M * q s
  let : NeZero M := ⟨(Nat.mul_pos w.pos (q_pos s)).ne'⟩
  have hw : w.M ∣ M := dvd_mul_right _ _
  have hm : q s ∣ M := dvd_mul_left _ _
  let G := fun z => ∑ x, prior s x * Fixed.A (chosen s x) z
  let F := fun x z => w.W z * Fixed.A (chosen s x) z
  have he : Haar.mixture (prior s) F = fun z => w.W z * G z := by
    funext z
    simp only [Haar.mixture, G, F, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hF (x) : Bdd (fun _ z => F x z) := by
    let b := chosen s x
    have hu := bdd_expect univ
      (fun c : Fixed.Choice b => fun _ n => w.W n * Fixed.U b c n)
      (fun c _ => w.row_bdd b c)
    simpa only [F, b, Fixed.A, mul_expect] using hu
  rw [risk_mixture u t (prior s) F a hF, he]
  exact risk_remove u w a hw hm hc (hs.A_density hm).depends
    ((hs.variance_A hm).trans (sub_le_sub (Real.exp_le_exp.mpr hα) le_rfl)) ht hH

end Chowla.Ascent
end
end

-- Chowla.Ascent.RMS
/-! # Averaging conditional root mean square bounds -/

noncomputable section
noncomputable section
open Finset Chowla.Entropy
namespace Chowla.Ascent

theorem weighted_rms {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E) :
    √(∑ i, p i * x i) ≤ K * √(∑ i, p i * y i) + E := by
  have htri := sqrt_weighted_triangle hp (fun i => K * √(y i)) (fun _ => 0) (fun _ => -E)
  simp only [sub_neg_eq_add, sub_zero, zero_add, mul_pow, Real.sq_sqrt (hy _)] at htri
  have h₁ : (∑ i, p i * (K^2 * y i)) = K^2 * ∑ i, p i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h₁, ← sum_mul, hn, one_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK,
    Real.sqrt_sq hE] at htri
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hp i))) htri
  exact (Real.sq_sqrt (hx i)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2)

theorem sqrt_add_four {x R : ℝ} (hx : 0 ≤ x) :
    √(x + 4 * √R) ≤ √x + 2 * √(√R) := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx,
    mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith [show 0 ≤ 2 * √x * (2 * √(√R)) by positivity]

theorem weighted_rms_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E c R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E)
    (hc : 0 ≤ c) (havg : (∑ i, p i * y i) ≤ c + 4 * √R) :
    √(∑ i, p i * x i) ≤ K * (√c + 2 * √(√R)) + E :=
  (weighted_rms hp hn hx hy hK hE h).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt havg).trans
      (sqrt_add_four hc)) hK) le_rfl)

end Chowla.Ascent
end
end

-- Chowla.Rows.Normalized
/-! # The normalized fixed-bin estimate -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

theorem charge_twice {T P : ℕ} {δ x y c : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hd : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ δ) :
    (1/(T*P:ℝ)) * charge P (T*P*32) δ (x + 4*c)
      (charge P (T*P*32) δ (x + 4*c) y) ≤
      250000 * (x/T + y/(T*P) + δ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0:ℝ) < P := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_left hd ht)) hp.le
  unfold charge
  push_cast
  field_simp
  linarith only [h₁, mul_nonneg hx hp.le, hy,
    mul_nonneg (mul_nonneg hp.le (zero_le_one.trans ht)) hd]

/-- Rates admitting a fixed dictionary. The cost includes the square of the
number of words because the two selected labels can depend on the same data. -/
def FitsCost (B R δ : ℝ) (H L : ℕ) : Prop :=
  160 * B * R * (log ((L*L:ℕ):ℝ) + 18) ≤ δ^3 * H

theorem rate_of_cost {B R δ : ℝ} {H L : ℕ} (hB : 0 < B) (hR : 1 ≤ R)
    (hd : 0 < δ) (h1 : δ ≤ 1) (h : FitsCost B R δ H L) :
    ∃ D t, Rate B R δ D t ∧ log ((L*L:ℕ):ℝ) + 18 ≤ t*H*δ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R / δ, δ^2 / (160 * B * R), ⟨hd, h1, ?_, ?_, by positivity, ?_⟩, ?_⟩
  · exact (one_le_div hd).mpr (h1.trans hR)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl
  unfold FitsCost at h
  field_simp
  linarith only [h]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
include ha hu

theorem before_rate {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hcost : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have h := s.before_raw ha hu a z hy hr hcost hl
  rw [mul_left_comm (maxWeight P B R) 4 τ] at h
  exact h.trans <| charge_twice hT s.P_pos hr.small.le
    (err_nonneg _ _ s.lower_bdd s.lower_nonneg (one_select ha a) (one_view hy.bound H))
    (err_nonneg _ _ s.upper_bdd s.upper_nonneg (one_select hu z) (one_view hy.bound _)) hc

theorem before_bound {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ) (hd : 0 < δ)
    (h1 : δ ≤ 1) (hB : 0 < B) (hcost : FitsCost B R δ H (Fintype.card α))
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have hR : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans s.band_bound
  obtain ⟨D, t, hr, ht⟩ := rate_of_cost hB hR hd h1 hcost
  rw [← Fintype.card_prod] at ht
  exact s.before_rate ha hu a z hT hy hr ht hl hc

end Setting

theorem ascent_err (u : Cut) (k : ℕ) (a : Ascent.Code H) (hy : UnitBound Y)
    (hw : Bdd fun _ n => W n) :
    err u k W a.read (view H Y) = k * Ascent.err u k Y W a := by
  have hb := Ascent.blockLoss_bdd a hy.bdd hw
  rw [err_comm]
  unfold err distance Ascent.err
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  change I u k (fun X n => Ascent.blockLoss Y W a X n / (H:ℝ)) = _
  simp only [div_eq_mul_inv]
  rw [I_mul_const u k hb]
  by_cases hk : k = 0
  · subst k
    obtain ⟨C,hc⟩ := hb
    have hz := I_abs_bound u 0 hc
    rw [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hz
    simp [hz]
  rw [mul_inv_rev]
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

end Chowla.Rows
end
end

-- Chowla.Rows.Pooling
/-! # Averaging the suffix before evaluating the lower error

The lower code can depend on all residues. We use bounded loss, complete
periods and a coprime old weight to discard the three averaged marks.
-/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {M m H q k : ℕ} [NeZero M] {W G : ℕ → ℝ} {r : ℝ}
variable {J : Type*} [Fintype J] [DecidableEq J]
open StageBins (Label chosen prior)

private theorem err_perturb (u : Cut) (k : ℕ) (hH : 0 < H)
    (hm : m ∣ M) (hq : q ∣ M) (hc : m.Coprime q)
    (hw : Depends m W) (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hg : Depends q G) (hvar : Haar.mean M (fun n => (G n - 1)^2) ≤ r)
    {a b : Block H} (ha : One a) (hb : One b) :
    err u k (fun n => W n * G n) a b ≤ err u k W a b + 4*k*√r := by
  let F (n) := W n * |G n - 1|
  have hw' := hw.of_dvd hm
  have hg' : Depends q (fun n => G n - 1) := hg.map (· - 1)
  have hf : Depends M F := hw'.mul ((hg'.of_dvd hq).map abs)
  have hL : Haar.mean M F ≤ √r := mean_mul_abs_le M hm hq hc hw hg' hmass hvar
  let U (n) := 𝔼 i : Fin H, F (n+i.val)
  have hu : Depends M U := fun _ _ h => expect_congr rfl fun i _ => hf _ _ (h.add_right i.val)
  have hmean : Haar.mean M U ≤ √r := (mean_slide H hH hf).le.trans hL
  have hx := bdd_distance (hw'.mul (hg.of_dvd hq)).bdd ha hb
  have hy := bdd_distance hw'.bdd ha hb
  have hz := (bdd_const 4).mul hu.bdd
  refine (I_mono u k hx (hy.add hz) ?_).trans ?_
  · intro X n
    unfold distance U
    rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    let x := n+i.val
    have ht := (le_abs_self _).trans (sq_test (ha X n i) (hb X n i))
    have hs : W x * (G x - 1) * (a X n i - b X n i)^2 ≤ F x * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)) ht (sq_nonneg _)
        (mul_nonneg (h0 x) (abs_nonneg _))
    unfold x at hs
    linarith only [hs]
  rw [I_add _ _ hy hz, I_const_mul _ _ _ hu.bdd, I_eq_mean u k M hu]
  unfold err
  linarith only [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

omit [NeZero M] in
theorem top_period {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : ι → ℕ)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M) (hc : ∀ i, ∀ p ∈ primes (P i), m.Coprime p) :
    ∃ q, q ∣ M ∧ m.Coprime q ∧ Depends q (fun n => ∑ i, w i * top (P i) n) := by
  let S := univ.biUnion (fun i => primes (P i))
  have hsub (i) : primes (P i) ⊆ S := fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩
  refine ⟨Erase.modulus S, modulus_dvd ?_ ?_, Nat.Coprime.prod_right ?_, ?_⟩
  · intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact (mem_primes.mp h).2
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hd i p h
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hc i p h
  intro x y he
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  exact top_flags _ x y fun _ hp => he.dvd_iff (Erase.dvd_modulus (hsub i hp))

private theorem mix_lower (s : J → Slot) (P : Label s → ℕ) (W : ℕ → ℝ) (x : ℕ) :
    (∑ i, prior s i * lowerW (chosen s i) W (P i) x) =
      W x + W x * (∑ i, prior s i * Fixed.A (chosen s i) x) +
        W x * (∑ i, prior s i * Fixed.V (chosen s i) x) +
        W x * (∑ i, prior s i * top (P i) x) := by
  simp only [lowerW, mul_left_comm (prior s _) (W x), ← mul_sum, mul_add,
    mul_one, sum_add_distrib, ← sum_mul, StageBins.prior_sum, one_mul]

/-- Pooled lower error. All active slot primes and top primes must be units
for the old weight. No independent sampling of the selected lower code is used. -/
theorem pooled_lower (u : Cut) {s : J → Slot} (P : Label s → ℕ)
    (hs : StageBins.Separate s) (hm : m ∣ M) (hq : StageBins.q s ∣ M)
    (hc : m.Coprime (StageBins.q s)) (hw : Depends m W)
    (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hp : ∀ i, ∀ p ∈ primes (P i), m.Coprime p)
    (hbudget : exp (StageBins.budget s) - 1 ≤ r)
    (htop : Haar.mean M (fun n => ((∑ i, prior s i * top (P i) n)-1)^2) ≤ r)
    {Y : Obs} (hy : UnitBound Y) (hk : 0 < k) (hH : 0 < H)
    (a : Ascent.Code H) :
    (∑ i, prior s i * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a) ≤
      4 * Ascent.err u k Y W a + 12 * √r := by
  obtain ⟨q', hq', hc', ht⟩ := top_period (prior s) P hd hp
  have hA := (hs.A_density hq).depends
  have hV := (hs.V_density hq).depends
  have hw' := hw.of_dvd hm
  have hb (i) (_ : i ∈ univ) : Bdd fun _ n => lowerW (chosen s i) W (P i) n := by
    have hq₁ := (StageBins.chosen_q_dvd s i).trans hq
    have hA₁ := bdd_expect univ (fun c _ n => Fixed.U (chosen s i) c n)
      (fun c _ => ((hs.fixed i).U_density hq₁ c).depends.of_dvd hq₁ |>.bdd)
    have hV₁ := (((hs.fixed i).V_density hq₁).depends.of_dvd hq₁).bdd
    exact hw'.bdd.mul ((((bdd_const _).add hA₁).add hV₁).add ((top_flags _).depends (hd i)).bdd)
  have ha : One a.read := a.abs_le
  have hv := one_view hy H
  have h₁ := err_perturb u k hH hm hq hc hw h0 hmass hA ((hs.variance_A hq).trans hbudget) ha hv
  have h₂ := err_perturb u k hH hm hq hc hw h0 hmass hV ((hs.variance_V hq).trans hbudget) ha hv
  have h₃ := err_perturb u k hH hm hq' hc' hw h0 hmass ht htop ha hv
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  rw [mul_sum]
  simp only [mul_left_comm (k:ℝ) (prior s _)]
  have he (i) : k * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a =
      err u k (lowerW (chosen s i) W (P i)) a.read (view H Y) :=
    (ascent_err u k a hy (hb i (mem_univ i))).symm
  simp_rw [he]
  rw [← err_weighted u k univ (prior s)
    (Ω := fun i => lowerW (chosen s i) W (P i)) hb ha hv, funext (mix_lower s P W)]
  have hW := hw'.bdd
  have hWA := (hw'.mul (hA.of_dvd hq)).bdd
  have hWV := (hw'.mul (hV.of_dvd hq)).bdd
  have hWt := (hw'.mul (ht.of_dvd hq')).bdd
  let A := fun n => W n * ∑ i, prior s i * Fixed.A (chosen s i) n
  let V := fun n => W n * ∑ i, prior s i * Fixed.V (chosen s i) n
  let Z := fun n => W n * ∑ i, prior s i * top (P i) n
  rw [err_add u k (W := fun n => W n + A n + V n) (Z := Z)
      ((hW.add hWA).add hWV) hWt ha hv,
    err_add u k (W := fun n => W n + A n) (Z := V) (hW.add hWA) hWV ha hv,
    err_add u k (W := W) (Z := A) hW hWA ha hv]
  unfold A V Z
  linarith only [h₁,h₂,h₃,ascent_err u k a hy hW]

end Chowla.Rows
end
end
