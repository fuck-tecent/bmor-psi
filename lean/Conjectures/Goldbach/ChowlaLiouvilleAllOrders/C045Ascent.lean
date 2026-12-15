import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C034MarkedGraph
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C036Bins
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C039CentralLift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Ascent.Segment
/-! # Labels and growth factors for a consecutive set of stages -/

noncomputable section
noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

/-- The jth through (j+l−1)th stages. A segment starting at zero
is definitionally the block of length l. -/
abbrev segment (j l : ℕ) (i : Fin l × Fin (k Q)) : Slot :=
  s.stage (i.1.val+j) i.2

/-- The integral length multiplier at one stage. -/
def D (j : ℕ) (x : Label (s.stage j)) : ℕ :=
  ⌊Fixed.X (chosen (s.stage j) x)⌋₊

/-- The composite length multiplier for an entire segment. -/
def factor (j l : ℕ) (x : Label (s.segment j l)) : ℕ :=
  ∏ i : Fin l, s.D (i.val+j) (fun t => x (i,t))

theorem factor_pos (j l : ℕ) (x : Label (s.segment j l)) :
    0 < s.factor j l x :=
  prod_pos fun i _ => s.stage_D_pos (i.val+j) _

theorem factor_zero (j : ℕ) (x : Label (s.segment j 0)) :
    s.factor j 0 x = 1 := by simp [factor]

/-- Split off the fresh tuple of bin labels. -/
def split (j l : ℕ) : Label (s.segment j (l+1)) ≃
    Label (s.segment j l) × Label (s.stage (l+j)) where
  toFun x := (fun i => x (i.1.castSucc,i.2), fun t => x (Fin.last l,t))
  invFun y := fun i => Fin.lastCases (motive := fun r => (s.segment j (l+1) (r,i.2)).Label)
    (y.2 i.2) (fun r => y.1 (r,i.2)) i.1
  left_inv x := by
    ext ⟨i,t⟩
    induction i using Fin.lastCases <;> simp
  right_inv y := by
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · funext i
      simp

theorem factor_succ (j l : ℕ) (x : Label (s.segment j (l+1))) :
    s.factor j (l+1) x = s.D (l+j) ((s.split j l x).2) *
      s.factor j l ((s.split j l x).1) := by
  unfold factor
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

theorem prior_succ (j l : ℕ) (x : Label (s.segment j (l+1))) :
    prior (s.segment j (l+1)) x =
      prior (s.segment j l) (s.split j l x).1 *
      prior (s.stage (l+j)) (s.split j l x).2 := by
  unfold prior
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem weight_succ (j l : ℕ) (x : Label (s.segment j (l+1))) (z : ℕ) :
    Fixed.L (chosen (s.segment j (l+1)) x) z =
      Fixed.L (chosen (s.segment j l) (s.split j l x).1) z *
      Fixed.L (chosen (s.stage (l+j)) (s.split j l x).2) z := by
  unfold Fixed.L
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem sum_succ (j l : ℕ) (F : Label (s.segment j l) → Label (s.stage (l+j)) → ℝ) :
    (∑ x, prior (s.segment j (l+1)) x * F (s.split j l x).1 (s.split j l x).2) =
      ∑ y, prior (s.segment j l) y * ∑ t, prior (s.stage (l+j)) t * F y t := by
  simp only [s.prior_succ, mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun y t =>
    (prior (s.segment j l) y * prior (s.stage (l+j)) t) * F y t)]
  exact Fintype.sum_equiv (s.split j l) _ _ fun _ => rfl

end Chowla.Bins.Supply
end
end

-- Chowla.Ascent.State
/-! # A valid code at an intermediate stage -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

/-- Deterministic fields for a fixed choice of bins up to a stage. -/
structure State where
  H : ℕ
  T : ℕ
  w : Weight
  a : Code H

namespace State

def error (z : State) (u : Cut) := risk u (128*z.T) z.w.W z.a

theorem error_nonneg (z : State) (u : Cut) : 0 ≤ z.error u :=
  risk_nonneg u _ z.w.bdd z.w.nonneg z.a

/-- The bounds needed to apply another stage of the numerical schedule. -/
structure Valid (z : State) (Q : ℕ) (B₀ : ℝ) (j : ℕ) : Prop where
  pos : 0 < z.T
  time : z.T ≤ z.H
  low : Q^(2^j) ≤ z.H
  high : (z.H : ℝ) ≤ X Q (j*k Q)
  period : Real.log z.w.M ≤ X Q (j*k Q)
  primes : ∀ p : ℕ, p.Prime → p ∣ z.w.M → (p:ℝ) ≤ X Q (j*k Q)
  cap : ∀ n, z.w.W n ≤ B Q B₀ j
  cost : z.a.cost ≤ z.H * rho Q j / B Q B₀ j

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q)

/-- Deterministic transformation of lengths and weights at one stage. -/
structure Advances (z z' : State) (j : ℕ) (x : Label (s.stage j)) : Prop where
  height : z'.H = s.D j x * z.H
  time : z'.T = s.D j x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.stage j) x) n

theorem small_primes (hz : z.Valid Q B₀ j) (x : Label (s.stage j))
    (p : ℕ) (hp : p.Prime) (h : p ∣ z.w.M * Fixed.q (chosen (s.stage j) x)) :
    (p:ℝ) ≤ X Q ((j+1)*k Q) := by
  rcases hp.dvd_mul.mp h with h | h
  · exact (hz.primes p hp h).trans
      (X_mono Q (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  by_contra hn
  refine (hp.coprime_iff_not_dvd.mp ?_) h
  refine Nat.Coprime.prod_right (fun i _ => Nat.Coprime.prod_right (fun r hr =>
    (Nat.coprime_primes hp (((s.stage j i).bin (x i)).hp r hr)).mpr ?_))
  intro he
  subst r
  exact hn (s.stage_upper j p (mem_biUnion.mpr
    ⟨i, mem_univ i, (s.stage j i).bin_subset (x i) hr⟩)).le

theorem low_next (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    Q^(2^(j+1)) ≤ s.D j x * z.H := by
  rw [pow_succ, pow_mul, sq]
  exact Nat.mul_le_mul (hz.low.trans (s.stage_H_le_D j x hz.high)) hz.low

def toll (Q j : ℕ) : ℝ :=
  2 * √(beta Q) + √(√(8 * (Sample.Schedule.L Q * beta Q * rho Q j * R Q j / theta Q j)))

def extraToll (Q j : ℕ) : ℝ :=
  2 * √(√(Real.exp (8 * k Q / v Q (j * k Q)) - 1))

theorem toll_nonneg (Q j : ℕ) : 0 ≤ toll Q j := by unfold toll; positivity
theorem extraToll_nonneg (Q j : ℕ) : 0 ≤ extraToll Q j := by unfold extraToll; positivity

theorem next_one (u : Cut) (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    ∃ z' : State, z'.Valid Q B₀ (j+1) ∧ Advances s z z' j x ∧
      √(z'.error u) ≤ Sample.Schedule.L Q *
        √(risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a)
        + toll Q j := by
  let b := chosen (s.stage j) x
  let D := s.D j x
  have hs : Fixed.Separate b := (s.stage_separate j).fixed x
  have hc : (Fixed.q b).Coprime z.w.M := (s.stage_coprime j hz.primes).coprime_dvd_left
    (StageBins.chosen_q_dvd (s.stage j) x)
  have hp (p : ℕ) (h : p ∈ Fixed.S b) : z.H ≤ p := by
    exact_mod_cast hz.high.trans (s.stage_lower j p
      (StageBins.subset (s.stage j) x h)).le
  have ht : 0 < 128*z.T := Nat.mul_pos (by decide) hz.pos
  have hB := B_pos Q (zero_lt_one.trans_le hb) j
  obtain ⟨a, ha, he⟩ := fixed_step u z.w b z.a hs hc hp ht (hz.pos.trans_le hz.time)
    (s.stage_D_pos j x) rfl (s.stage_D_le j x)
    (zero_le_one.trans (L_ge_one Q)) (s.stage_d_le j x) hB hz.cap
    (rho_pos Q j).le (theta_pos Q j) hz.cost (s.stage_cap j hj x)
  let z' : State := ⟨D*z.H, D*z.T, z.w.extend hs hc, a⟩
  refine ⟨z', ?_, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  · refine ⟨Nat.mul_pos (s.stage_D_pos j x) hz.pos,
      Nat.mul_le_mul_left _ hz.time, low_next s hz x, s.stage_H j x hz.high,
      s.stage_log j x z.w.pos hz.period, small_primes s hz x,
      z.w.extend_bound hs hc hz.cap (s.stage_cap j hj x),
      ha.trans ?_⟩
    exact hQ.closure hb hb' hj rfl hz.low (s.stage_period j x z.w.pos hz.period)
  · rw [show ⌊Fixed.X (chosen (s.stage j) x)⌋₊ * (128*z.T) = 128*(D*z.T)
      from Nat.mul_left_comm _ _ _, Fintype.card_fin, add_assoc] at he
    exact he

end State
end Chowla.Ascent
end
end

-- Chowla.Ascent.Interface
/-! # The two code families supplied by the paired-prime iteration -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} (s : Bins.Supply Q)

abbrev Pre := Label (s.block (h Q))
abbrev Post := Label (s.segment (h Q) (m Q-h Q))
abbrev H (b : Pre s) : ℕ := Q^2 * s.factor 0 (h Q) b
abbrev T (b : Pre s) : ℕ := Q * s.factor 0 (h Q) b
abbrev P (j : Post s) : ℕ := s.factor (h Q) (m Q-h Q) j

abbrev old (A : Finset ℕ) (U V : ℝ) (b : Pre s) (z : ℕ) : ℝ :=
  Divisors.W A U V z * Fixed.L (chosen (s.block (h Q)) b) z

abbrev total (A : Finset ℕ) (U V : ℝ) (j : Post s) (b : Pre s) (z : ℕ) : ℝ :=
  old s A U V b z * Fixed.L (chosen (s.segment (h Q) (m Q-h Q)) j) z

/-- A common pair of dictionaries at the end of the initial segment and the
end of the suffix, with error bounds valid for arbitrarily good fits. -/
structure Books (u : Cut) (ε : ℝ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  seed : Sample.SeedWeights A U V ε Q
  lower : ∀ b : Pre s, Code (H s b)
  upper : ∀ j : Post s, ∀ b : Pre s, Code (P s j * H s b)
  length : ∀ b, Q^(2^(h Q)) ≤ H s b
  lower_cost : ∀ b, (lower b).cost ≤
    H s b * rho Q (h Q) / B Q (V / Divisors.mass A) (h Q)
  upper_cost : ∀ j b, (upper j b).cost ≤
    ((P s j * H s b : ℕ):ℝ) * rho Q (m Q) / B Q (V / Divisors.mass A) (m Q)
  lower_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ b, prior (s.block (h Q)) b *
      err u (128*T s b) f (old s A U V b) (lower b)) ≤ (e Q ε (h Q))^2 + ξ
  upper_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * err u (128*(P s j*T s b)) f
        (total s A U V j b) (upper j b)) ≤ (e Q ε (m Q))^2 + ξ

end Chowla.Ascent
end
end

-- Chowla.Ascent.AverageStep
/-! # Averaging a fresh stage, conditionally and jointly -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent.State

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q) (u : Cut)

theorem risk_A_nonneg (x : Label (s.stage j)) (z : State) :
    0 ≤ risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a := by
  rw [← risk_extra]
  exact expect_nonneg (fun c _ => risk_nonneg u _ (z.w.row_bdd _ c)
    (fun n => mul_nonneg (z.w.nonneg _) (Fixed.U_nonneg _ c n)) z.a)

theorem one_stage (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) :
    ∃ z' : Label (s.stage j) → State,
      (∀ x, (z' x).Valid Q B₀ (j+1)) ∧
      (∀ x, Advances s z (z' x) j x) ∧
      √(∑ x, prior (s.stage j) x * (z' x).error u) ≤
        Sample.Schedule.L Q * √(z.error u) +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  choose z' hv ha he using next_one s u hQ hb hb' hj hz
  refine ⟨z', hv, ha, ?_⟩
  have hm := risk_over_bins u z.w z.a (s.stage_separate j) (s.stage_coprime j hz.primes)
    (Nat.mul_pos (by decide : 0 < 128) hz.pos) (hz.pos.trans_le hz.time) (s.stage_budget j)
  have h := weighted_rms_le (StageBins.prior_nonneg (s.stage j)) (StageBins.prior_sum _)
    (fun x => (z' x).error_nonneg u) (fun x => risk_A_nonneg s u x z)
    (zero_le_one.trans (L_ge_one Q)) (toll_nonneg Q j) he (z.error_nonneg u) hm
  rwa [mul_add, add_assoc] at h

theorem recurrence (Q j : ℕ) (ε : ℝ) :
    e Q ε (j+1) =
      Sample.Schedule.L Q * e Q ε j +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  rw [e, toll, extraToll]
  ring

variable {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State) {ε : ℝ}

theorem next_many (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Y → Label (s.stage j) → State,
      (∀ y x, (Z' y x).Valid Q B₀ (j+1)) ∧
      (∀ y x, Advances s (Z y) (Z' y x) j x) ∧
      √(∑ y, p y * ∑ x, prior (s.stage j) x * (Z' y x).error u) ≤
        e Q ε (j+1) := by
  choose Z' hv ha herr using fun y => one_stage s u hQ hb hb' hj (hz y)
  refine ⟨Z', hv, ha, ?_⟩
  have hK := zero_le_one.trans (L_ge_one Q)
  have hE := add_nonneg (mul_nonneg hK (extraToll_nonneg Q j)) (toll_nonneg Q j)
  rw [recurrence]
  exact (weighted_rms hp hn (fun y => sum_nonneg fun x _ =>
    mul_nonneg (StageBins.prior_nonneg _ _) ((Z' y x).error_nonneg u))
    (fun y => (Z y).error_nonneg u) hK hE herr).trans
      (add_le_add (mul_le_mul_of_nonneg_left he hK) le_rfl)

end Chowla.Ascent.State
end
end

-- Chowla.Ascent.Iterate
/-! # Iteration over a consecutive set of prime stages -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent.State

variable {Q j l : ℕ} {B₀ ε : ℝ} (s : Bins.Supply Q)

/-- The arithmetic parameters of a whole segment are deterministic. -/
structure Across (z z' : State) (j l : ℕ) (x : Label (s.segment j l)) : Prop where
  height : z'.H = s.factor j l x * z.H
  time : z'.T = s.factor j l x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.segment j l) x) n

theorem across_zero (z : State) (j : ℕ) (x : Label (s.segment j 0)) :
    Across s z z j 0 x := by
  refine ⟨by rw [s.factor_zero, one_mul], by rw [s.factor_zero, one_mul], fun n => ?_⟩
  simp [Fixed.L]

theorem across_succ {z y z' : State} {x : Label (s.segment j (l+1))}
    (h : Across s z y j l (s.split j l x).1)
    (h' : Advances s y z' (l+j) (s.split j l x).2) :
    Across s z z' j (l+1) x := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [h'.height, h.height, s.factor_succ, mul_assoc]
  · rw [h'.time, h.time, s.factor_succ, mul_assoc]
  rw [h'.weight, h.weight, s.weight_succ, mul_assoc]

variable (u : Cut) {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State)

/-- An arbitrary initial segment can remain fixed as the second label of the
new words. This retains one common earlier code across all suffixes. -/
theorem run (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hl : l+j ≤ m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Label (s.segment j l) → Y → State,
      (∀ x y, (Z' x y).Valid Q B₀ (l+j)) ∧
      (∀ x y, Across s (Z y) (Z' x y) j l x) ∧
      √(∑ x, prior (s.segment j l) x * ∑ y, p y * (Z' x y).error u) ≤ e Q ε (l+j) := by
  induction l with
  | zero =>
    refine ⟨fun _ y => Z y, fun x y => by simpa only [zero_add] using hz y,
      fun x y => across_zero s (Z y) j x, ?_⟩
    rwa [← sum_mul, StageBins.prior_sum, one_mul, zero_add]
  | succ l ih =>
    obtain ⟨z, hv, ha, herr⟩ := ih (by omega)
    let A := Label (s.segment j l)
    let p' (i : A × Y) := prior (s.segment j l) i.1 * p i.2
    let Z₁ (i : A × Y) := z i.1 i.2
    have hp' (i) : 0 ≤ p' i := mul_nonneg (StageBins.prior_nonneg _ _) (hp _)
    have hn' : ∑ i, p' i = 1 := by
      simp only [p', Fintype.sum_prod_type, ← mul_sum, hn, mul_one]
      exact StageBins.prior_sum (s.segment j l)
    have he' : √(∑ i, p' i * (Z₁ i).error u) ≤ e Q ε (l+j) := by
      simpa only [p', Z₁, Fintype.sum_prod_type, mul_assoc, ← mul_sum] using herr
    obtain ⟨Z₂, hv₂, ha₂, he₂⟩ := next_many s u p' Z₁ hQ hb hb' (j := l+j)
      (by omega) hp' hn' (fun i => hv i.1 i.2) he'
    let Z₃ := fun (x : Label (s.segment j (l+1))) y =>
      Z₂ ((s.split j l x).1, y) (s.split j l x).2
    refine ⟨Z₃, ?_, ?_, ?_⟩
    · intro x y
      rw [Nat.succ_add]
      exact hv₂ _ _
    · exact fun x y => across_succ s (ha _ _) (ha₂ ((s.split j l x).1, y) _)
    · rw [Nat.succ_add, s.sum_succ j l (fun i t => ∑ y, p y * (Z₂ (i,y) t).error u)]
      refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) he₂
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [p', mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun t _ => by ring

end Chowla.Ascent.State
end
end

-- Chowla.Ascent.Initial
/-! # Starting the recursion at the supplied divisor dictionary -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε U V : ℝ} {A : Finset ℕ}

def initialWeight (h : Sample.SeedWeights A U V ε Q) : Weight where
  M := (2*Q).factorial
  pos := Nat.factorial_pos _
  W := fun z => Divisors.W A U V z
  nonneg := h.nonneg
  periodic := h.period
  invariant := h.invariant
  mass := fun u k => (h.average u k).2

def start (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)) : State :=
  ⟨Q^2, Q, initialWeight h, a⟩

theorem log_factorial (N : ℕ) (h : 0 < N) :
    Real.log (N.factorial:ℝ) ≤ (N:ℝ)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h
  have hm := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos N))
    (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hm
  rw [sq]
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)) hn.le)

theorem valid_start (hQ : Large Q) (h : Sample.SeedWeights A U V ε Q)
    (a : Code (Q^2)) (ha : a.cost ≤ (Q:ℝ)^2 * Sample.rho₀ Q / (V / Divisors.mass A)) :
    (start h a).Valid Q (V / Divisors.mass A) 0 := by
  have hbase := hQ.ranges.base
  have ht : Q ≤ Q^2 := by rw [sq]; exact Nat.le_mul_self _
  refine ⟨h.hQ, ht, by rw [pow_zero, pow_one]; exact ht, ?_, ?_, ?_, h.bound, ?_⟩
  · change ((Q^2:ℕ):ℝ) ≤ _
    rw [zero_mul, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) ≤ 2)) 2).trans hbase
  · rw [zero_mul]
    exact (log_factorial (2*Q) (Nat.mul_pos (by decide) h.hQ)).trans (by
      push_cast; exact hbase)
  · intro p hp hd
    rw [zero_mul]
    have hl : p ≤ 2*Q := hp.dvd_factorial.mp hd
    have hq : 1 ≤ 2*(Q:ℝ) := by
      have hq' := hQ.q1
      linarith
    exact le_trans (by exact_mod_cast hl : (p:ℝ) ≤ 2*(Q:ℝ))
      ((le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0)).trans hbase)
  · change a.cost ≤ (↑(Q^2):ℝ) * rho Q 0 / B Q _ 0
    rwa [rho_zero, B_zero, Nat.cast_pow]

theorem start_of_seed (u : Cut) (hQ : Large Q) (hs : Sample.Seed u 128 ε Q) :
    ∃ (A : Finset ℕ) (U V : ℝ) (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)),
      (start h a).Valid Q (V / Divisors.mass A) 0 ∧
      √((start h a).error u) ≤ e Q ε 0 := by
  obtain ⟨A,U,V,book,read,h,hm,hb,hc,hr⟩ := hs
  let a : Code (Q^2) := ⟨book,read,hm,hb⟩
  refine ⟨A,U,V,h,a,valid_start hQ h a hc, ?_⟩
  rw [e]
  apply Real.sqrt_le_sqrt
  change risk u (128*Q) (initialWeight h).W a ≤ ε / 128
  rw [Nat.mul_comm 128]
  by_contra! hbad
  let δ := risk u (Q*128) (initialWeight h).W a - ε / 128
  have hd : 0 < δ := sub_pos.mpr hbad
  have he : risk u (Q*128) (initialWeight h).W a ≤ (16*δ+ε) / 128 := by
    refine le_of_tendsto (tendsto_err u (Q*128) (initialWeight h).bdd a) ?_
    filter_upwards [eventually_fit u (2*Q*128) hd] with f hf
    rw [err_eq_risk]
    refine le_trans (div_le_div_of_nonneg_right (hr hf le_rfl) (by positivity)) ?_
    have hq := h.hQ
    exact le_of_eq (by push_cast; field_simp)
  unfold δ at hd he
  linarith only [hd, he]

end Chowla.Ascent
end
end

-- Chowla.Ascent.TwoCuts
/-! # Two compatible terminal collections from the same recursion -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

theorem two_cuts {B₀ : ℝ} (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (z : State) (hv : z.Valid Q B₀ 0) (he : √(z.error u) ≤ e Q ε 0) :
    ∃ (y : Pre s → State) (x : Post s → Pre s → State),
      (∀ b, (y b).Valid Q B₀ (h Q)) ∧
      (∀ b, State.Across s z (y b) 0 (h Q) b) ∧
      √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) ∧
      (∀ j b, (x j b).Valid Q B₀ (m Q)) ∧
      (∀ j b, State.Across s (y b) (x j b) (h Q) (m Q-h Q) j) ∧
      √(∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
        ∑ b, prior (s.block (h Q)) b * (x j b).error u) ≤ e Q ε (m Q) := by
  obtain ⟨Y,hy,ha,hE⟩ := State.run s u (fun _ : Unit => 1) (fun _ => z)
    hQ hb hb' (j := 0) (l := h Q) (ε := ε) hQ.hm
    (fun _ => zero_le_one) (by simp) (fun _ => hv) (by simpa)
  let y : Pre s → State := fun b => Y b ()
  have hY (b) : (y b).Valid Q B₀ (h Q) := hy b ()
  have hE' : √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) := by
    simp only [Fintype.sum_unique, one_mul] at hE
    exact hE
  obtain ⟨x,hx,ht,hE₂⟩ := State.run s u (prior (s.block (h Q))) y
    hQ hb hb' (l := m Q-h Q) (Nat.sub_add_cancel hQ.hm).le
    (StageBins.prior_nonneg _) (StageBins.prior_sum _) hY hE'
  rw [Nat.sub_add_cancel hQ.hm] at hx hE₂
  exact ⟨y,x,hY,(fun b => ha b ()),hE',hx,ht,hE₂⟩

end Chowla.Ascent
end
end

-- Chowla.Ascent.Finish
/-! # Extracting actual dictionary words for a common fit -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

namespace State

variable (z : State) {h₁ : ℕ}

/-- Reindex a code after identifying its length arithmetically. -/
def code (h : z.H = h₁) : Code h₁ := h ▸ z.a

theorem code_cost (h : z.H = h₁) : (z.code h).cost = z.a.cost := by
  subst h₁
  rfl

theorem tendsto_code (u : Cut) (h : z.H = h₁)
    {t : ℕ} {W : ℕ → ℝ} (ht : z.T = t) (hw : ∀ n, z.w.W n = W n) :
    Tendsto (fun f => err u (128*t) f W (z.code h)) (fits u : Filter Obs)
      (𝓝 (z.error u)) := by
  subst h₁ t
  rw [← funext hw]
  exact tendsto_err u _ z.w.bdd z.a

end State

theorem eventually_sq {u : Cut} {F : Obs → ℝ} {r e : ℝ}
    (ht : Tendsto F (fits u : Filter Obs) (𝓝 r)) (h : √r ≤ e) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ f in (fits u : Filter Obs), F f ≤ e^2 + ξ := by
  have hr := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).mp h
  exact (ht.eventually (gt_mem_nhds (hr.trans_lt (lt_add_of_pos_right _ hξ)))).mono
    (fun _ he => le_of_lt he)

end Chowla.Ascent
end
end

-- Chowla.Ascent.Books
/-! # Two compatible small dictionaries for composite and prime recovery -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

/-- Run the paired-prime construction to the two specified cuts. -/
theorem books (hQ : Large Q) (hseed : Sample.Seed u 128 ε Q) :
    Nonempty (Books s u ε) := by
  obtain ⟨A,U,V,hs,a,hv,he⟩ := start_of_seed u hQ hseed
  obtain ⟨y,x,hy,ha,hE,hx,ht,hE₂⟩ := two_cuts s u hQ hs.capLo hs.capHi (start hs a) hv he
  have hyH (b) : (y b).H = H s b :=
    (ha b).height.trans (Nat.mul_comm _ _)
  have hyT (b) : (y b).T = T s b :=
    (ha b).time.trans (Nat.mul_comm _ _)
  have hyW (b n) : (y b).w.W n = old s A U V b n := (ha b).weight n
  have hxH (j b) : (x j b).H = P s j * H s b :=
    (ht j b).height.trans (congrArg (_ * ·) (hyH b))
  have hxT (j b) : (x j b).T = P s j * T s b :=
    (ht j b).time.trans (congrArg (_ * ·) (hyT b))
  have hxW (j b n) : (x j b).w.W n = total s A U V j b n :=
    (ht j b).weight n |>.trans (congrArg (· * _) (hyW b n))
  refine ⟨⟨A,U,V,hs,(fun b => (y b).code (hyH b)),
    (fun j b => (x j b).code (hxH j b)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    exact (hy b).low.trans_eq (hyH b)
  · intro b
    rw [State.code_cost]
    simpa only [hyH b] using (hy b).cost
  · intro j b
    rw [State.code_cost]
    simpa only [hxH j b] using (hx j b).cost
  · intro ξ hξ
    refine eventually_sq ?_ hE hξ
    exact tendsto_finsetSum _ fun b _ =>
      ((y b).tendsto_code u (hyH b) (hyT b) (hyW b)).const_mul _
  · intro ξ hξ
    refine eventually_sq ?_ hE₂ hξ
    exact tendsto_finsetSum _ fun j _ =>
      (tendsto_finsetSum _ fun b _ =>
        ((x j b).tendsto_code u (hxH j b) (hxT j b) (hxW j b)).const_mul _).const_mul _

/-- Independent choices of slots are permitted at every sufficiently large scale. -/
theorem books_eventually (u : Cut) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, ∀ s : Bins.Supply Q, Nonempty (Books s u (ε Q)) := by
  obtain ⟨ε,hε,ht,he⟩ := Sample.seeds u 128
  refine ⟨ε,hε,ht,?_⟩
  filter_upwards [he, large] with Q hseed hQ
  exact fun s => books s u hQ hseed

end Chowla.Ascent
end
end

-- Chowla.Sample.Suffix
/-! # The rounded suffix and its common prime band -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)
open Chowla.Prefix.Scheduled (cutoff cutoff_large)

abbrev Tail (Q : ℕ) := Fin (m Q - h Q) × Fin (k Q)
def offset (Q : ℕ) (i : Tail Q) : ℕ := (i.1.val+h Q)*k Q+i.2.val

theorem offset_injective (Q : ℕ) : Function.Injective (offset Q) := by
  intro x y hxy
  have hcmp (x y : Tail Q) (hlt : x.1.val < y.1.val) : offset Q x < offset Q y := by
    have hu := Nat.mul_le_mul_right (k Q) (show x.1.val+h Q+1 ≤ y.1.val+h Q by omega)
    rw [Nat.succ_mul] at hu
    unfold offset
    exact (Nat.add_lt_add_left x.2.isLt _).trans_le (hu.trans (Nat.le_add_right _ _))
  have hf : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with lt | eq | gt
    · exact ((hcmp _ _ lt).ne hxy).elim
    · exact eq
    · exact ((hcmp _ _ gt).ne hxy.symm).elim
  unfold offset at hxy
  rw [hf] at hxy
  exact Prod.ext (Fin.ext hf) (Fin.ext (Nat.add_left_cancel hxy))

theorem offset_lo (Q : ℕ) (i : Tail Q) : h Q*k Q ≤ offset Q i :=
  (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

theorem offset_hi (Q : ℕ) (i : Tail Q) : offset Q i < n Q := by
  have hu := Nat.mul_le_mul_right (k Q) (show i.1.val+h Q+1 ≤ m Q by
    have := i.1.isLt
    omega)
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left i.2.isLt _).trans_le hu

theorem card_tail_le (Q : ℕ) : Fintype.card (Tail Q) ≤ n Q := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem hm_lt : h Q < m Q := by
  have hh : (h Q:ℝ) < m Q := by linarith only [a.hhi,a.small₁,a.hw,mlo Q]
  exact_mod_cast hh

theorem card_tail : 3 ≤ Fintype.card (Tail Q) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hk : (3:ℝ) ≤ k Q := by linarith only [klo Q,a.hw]
  exact (show 3 ≤ k Q by exact_mod_cast hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt a.hm_lt))

variable (s : Bins.Supply Q) (b : Label (s.segment (h Q) (m Q - h Q)))

theorem suffix_separate :
    StageBins.Separate (s.segment (h Q) (m Q - h Q)) :=
  by
    have := a.hm
    exact s.selection_separate _ (offset_injective Q)

theorem suffix_band : Bins.SeparatedBand (cutoff Q) (s.factor (h Q) (m Q-h Q) b)
    (chosen (s.segment (h Q) (m Q-h Q)) b) := by
  let d := s.factor (h Q) (m Q-h Q) b
  let v : Fin (m Q-h Q) → ℝ :=
    fun i => Fixed.X (chosen (s.stage (i.val+h Q)) (fun t => b (i,t)))
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (s.factor_pos ..)
  have hd' : (d:ℝ) = ∏ i, (⌊v i⌋₊:ℝ) := by
    unfold d Bins.Supply.factor
    rw [Nat.cast_prod]
    rfl
  have hv : Fixed.X (chosen (s.segment (h Q) (m Q-h Q)) b) = ∏ i, v i := by
    rw [Fixed.X,Fintype.prod_prod_type]
    rfl
  have hx : (cutoff Q:ℝ) ≤ X Q (h Q * k Q) := Nat.floor_le (X_pos ..).le
  refine ⟨(show 4 ≤ 200 by decide).trans (cutoff_large a.ranges),a.card_tail,
    s.selection_lower (offset Q) (offset_lo Q) hx b,?_,?_⟩
  · rw [hv,hd']
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ => Nat.floor_le (Fixed.X_pos _).le)
  · have ht : 1+1/(n Q:ℝ)^2 ≤ L Q :=
      le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (Nat.succ_ne_zero _)
    have hc := (pow_le_pow_right₀ (L_ge_one Q) (Nat.sub_le (m Q) (h Q))).trans a.L_m
    rw [hv]
    calc
      _ ≤ ∏ i, L Q * (⌊v i⌋₊:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => (Fixed.X_pos _).le) (fun i _ => ?_)
        exact (s.stage_rounding (i.val+h Q) (fun t => b (i,t))).trans
          (mul_le_mul_of_nonneg_right ht (by positivity))
      _ = L Q ^ (m Q-h Q) * (d:ℝ) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hd']
      _ < _ := mul_lt_mul_of_pos_right (hc.trans_lt (by norm_num)) hd

theorem suffix_max :
    (s.factor (h Q) (m Q-h Q) b:ℝ) ≤ X Q (n Q) :=
  (a.suffix_band s b).lo.trans (s.selection_X _ (offset_injective Q) (offset_hi Q) b)

theorem suffix_d (c : Fixed.Choice (chosen (s.segment (h Q) (m Q-h Q)) b)) :
    Fixed.d (chosen (s.segment (h Q) (m Q-h Q)) b) c ≤ 3*s.factor (h Q) (m Q-h Q) b := by
  apply (a.suffix_band s b).d_upper c
  apply (s.selection_d_le (offset Q) b c).trans
  apply mul_le_mul_of_nonneg_right _ (Fixed.X_pos _).le
  apply le_trans _ a.L_m
  rw [L, ← pow_mul]
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  apply le_trans (card_tail_le Q)
  rw [n, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem suffix_cap : Fixed.cap (chosen (s.segment (h Q) (m Q-h Q)) b) ≤ radius Q := by
  rw [Fixed.cap, Fintype.prod_prod_type]
  apply le_trans _ (a.suffix (fun i : Fin (m Q-h Q) => i.val+h Q)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _))
  refine prod_le_prod₀ (fun _ _ => (Fixed.cap_pos _).le) (fun i _ => ?_)
  exact s.stage_cap (i.val+h Q) (by have := i.isLt; omega) (fun t => b (i,t))

omit a in theorem suffix_volume (i : Tail Q) :
    (n Q:ℝ)^6 ≤ (s.segment (h Q) (m Q-h Q) i).V := by
  have hv := s.volume (offset Q i)
  rw [v,ite_eq_right (not_lt.mpr (offset_lo Q i))] at hv
  exact hv

theorem suffix_budget :
    StageBins.budget (s.segment (h Q) (m Q-h Q)) ≤ 8 / (n Q:ℝ)^5 := by
  have hn := a.nq
  calc
    _ ≤ ∑ _i : Tail Q, 8 / (n Q:ℝ)^6 := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (suffix_volume s i)
    _ ≤ n Q * (8 / (n Q:ℝ)^6) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_tail_le Q)) (by positivity)
    _ = _ := by field_simp

theorem suffix_error :
    exp (StageBins.budget (s.segment (h Q) (m Q-h Q))) - 1 ≤ 1 / u Q := by
  have hu := a.uq
  have hn := a.nq
  have h₁ : 16 * u Q ≤ (n Q:ℝ)^5 := by
    have h₂ : 16 ≤ u Q ^ 4 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 5)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  have h₂ : 2 * (8 / (n Q:ℝ)^5) ≤ 1 / u Q := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hu]
    linarith only [h₁]
  apply le_trans (sub_le_sub (exp_le_exp.mpr (a.suffix_budget s)) (le_refl (1:ℝ)))
  exact exp_error (by positivity) h₂ (div_le_self (by norm_num) a.u1)

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Selection
/-! # Choosing the seed and the terminal error budgets -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Prefix.Scheduled (Ready ready_eventually cutoff cutoff_lower)
open scoped Topology

private theorem inverse_peak {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1/(cutoff Q:ℝ) ≤ ξ := by
  filter_upwards [large,(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const hξ]
    with Q a he
  have hp := zero_lt_one.trans a.q1
  apply le_trans _ he
  apply one_div_le_one_div_of_le hp
  exact_mod_cast (show Q ≤ Q^2 by rw [sq]; exact Nat.le_mul_self Q).trans (cutoff_lower a.ranges)

private theorem inverse_log {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1/u Q ≤ ξ^2 := by
  have hl : Tendsto (fun Q => 1/u Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u_atTop
  exact hl.eventually_le_const (pow_pos hξ 2)

theorem select (cut : Law.Cut) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : ℕ) (ξ δ τ : ℝ),
      Ready N Q ε ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 / (cutoff Q:ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ^2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ^3 ∧ 0 < δ ∧ δ ≤ ε ∧ Seed cut 128 δ Q ∧
      0 < τ ∧ 250000*(128*(4*((e Q δ (h Q))^2+τ)+12*ξ)+
        128*((e Q δ (m Q))^2+τ)+ξ) ≤ ε^2/8192 := by
  obtain ⟨δ,hδp,hδ,hs⟩ := seeds cut 128
  let ξ := min 1 (ε^2 / 10000000000000000)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hp : ∀ᶠ Q in atTop, (e Q (δ Q) (h Q))^2 ≤ ξ := by
    apply ((e_prefix hδ).pow 2).eventually_le_const
    simpa using hξ
  have hm : ∀ᶠ Q in atTop, (e Q (δ Q) (m Q))^2 ≤ ξ := by
    apply ((e_end hδ).pow 2).eventually_le_const
    simpa using hξ
  have hgood : ∀ᶠ Q in atTop,
      Ready N Q ε ∧ 1 / (cutoff Q:ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ^2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ^3 ∧ δ Q ≤ ε ∧ Seed cut 128 (δ Q) Q ∧
      (e Q (δ Q) (h Q))^2 ≤ ξ ∧ (e Q (δ Q) (m Q))^2 ≤ ξ :=
    (ready_eventually N hε).and ((inverse_peak hξ).and ((inverse_log hξ).and
      ((prefix_eventually hξ).and ((hδ.eventually_le_const hε).and (hs.and (hp.and hm))))))
  obtain ⟨Q,hr,hK,hu,hρ,hd,hseed,hp',hm'⟩ := hgood.exists
  refine ⟨Q,ξ,δ Q,ξ,hr,hξ,min_le_left _ _,hK,hu,hρ,hδp _,hd,hseed,hξ,?_⟩
  have h₁ : ξ ≤ ε^2 / 10000000000000000 := min_le_right _ _
  linarith only [h₁,hξ,hp',hm']

end Chowla.Sample.Schedule
end
end

-- Chowla.Rows.Prices
/-! # Pool the error of the actual record prices over the two sets of labels -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open StageBins (Label chosen prior)
open Chowla.Sample.Schedule

variable {r E₀ E₁ ξ : ℝ}

private theorem linear_avg {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ i, w i = 1)
    (X Y : α → ℝ) (ξ : ℝ) :
    (∑ i, w i * (250000 * (128 * X i + 128 * Y i + ξ))) =
      250000 * (128 * (∑ i, w i * X i) + 128 * (∑ i, w i * Y i) + ξ) := by
  simp only [mul_left_comm (w _) (250000:ℝ), ← mul_sum, mul_add,
    sum_add_distrib, mul_left_comm (w _) (128:ℝ), ← sum_mul, hw, one_mul]

theorem pool_numbers {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1)
    (hw₀ : ∀ i, 0 ≤ w i)
    (X Y : α → β → ℝ) (A : α → ℝ) (ξ : ℝ)
    (hx : ∀ i, (∑ j, v j * X i j) ≤ 4 * A i + 12 * r)
    (h₀ : (∑ i, w i * A i) ≤ E₀)
    (h₁ : (∑ j, v j * ∑ i, w i * Y i j) ≤ E₁) :
    (∑ j, v j * ∑ i, w i * (250000 * (128 * X i j + 128 * Y i j + ξ))) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) := by
  have hX : (∑ i, w i * ∑ j, v j * X i j) ≤ 4 * E₀ + 12 * r := by
    refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw₀ i))) ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul, mul_left_comm (w _) (4:ℝ),
      ← mul_sum]
    linarith only [h₀]
  have he : (∑ j, v j * ∑ i, w i * X i j) = ∑ i, w i * ∑ j, v j * X i j := by
    simp only [mul_sum, mul_left_comm (v _) (w _)]
    exact sum_comm
  have ha (j) := linear_avg w hw (fun i => X i j) (fun i => Y i j) ξ
  simp_rw [ha]
  rw [linear_avg _ hv, he]
  linarith only [hX, h₁]

/-- The two errors that the ascent actually supplies can be pooled
before the common suffix is selected. -/
theorem pooled_prices {Q : ℕ} {u : Cut} {ε : ℝ}
    {s : Bins.Supply Q} (books : Ascent.Books s u ε) (Y : Obs) (ξ : ℝ)
    (hx : ∀ b, (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      Ascent.err u (128*Ascent.T s b) Y
        (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
          (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b)) ≤
        4 * Ascent.err u (128*Ascent.T s b) Y
          (Ascent.old s books.A books.U books.V b) (books.lower b) + 12*r)
    (h₀ : (∑ b, prior (s.block (h Q)) b *
      Ascent.err u (128*Ascent.T s b) Y
        (Ascent.old s books.A books.U books.V b) (books.lower b)) ≤ E₀)
    (h₁ : (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
        (Ascent.total s books.A books.U books.V j b) (books.upper j b)) ≤ E₁) :
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Prefix.Row.price u (Ascent.T s b) (Ascent.P s j)
        (chosen (s.segment (h Q) (m Q-h Q)) j) (Ascent.old s books.A books.U books.V b)
        (books.lower b) (books.upper j b) ξ Y) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) :=
  pool_numbers (prior (s.block (h Q))) (prior (s.segment (h Q) (m Q-h Q)))
    (StageBins.prior_sum _) (StageBins.prior_sum _) (StageBins.prior_nonneg _)
    (fun b j => Ascent.err u (128*Ascent.T s b) Y
      (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
        (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b))
    (fun b j => Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
      (Ascent.total s books.A books.U books.V j b) (books.upper j b))
    (fun b => Ascent.err u (128*Ascent.T s b) Y
      (Ascent.old s books.A books.U books.V b) (books.lower b)) ξ hx h₀ h₁

end Chowla.Rows
end
end

-- Chowla.Prefix.FinalRows
/-! # The fitted messages obtained from the two ascent dictionaries

All count and decoder bounds are discharged using the deterministic
schedule. The only remaining estimate is the mean of the two risks
with the appropriate weights.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

/-- Slots of the suffix. -/
abbrev later (s : Bins.Supply Q) := s.segment (h Q) (m Q - h Q)

/-- The candidate cost at one suffix label after averaging all prefixes. -/
def postCost (ξ : ℝ) (Y : Obs) (j : Ascent.Post s) : ℝ :=
  ∑ b, prior (slots s) b * Row.price cut (Ascent.T s b) (Ascent.P s j) (chosen (later s) j)
    (Ascent.old s x.A x.U x.V b) (x.lower b) (x.upper j b) ξ Y

theorem cutoff_band (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    cutoff Q ^ 6 ≤ Ascent.P s j :=
  (Nat.pow_le_pow_right (show 0 < cutoff Q from
    (show 0 < 200 by decide).trans_le (cutoff_large hQ.ranges)) (show 6 ≤ 9 by decide)).trans
    (hQ.suffix_band s j).large

theorem suffix_large (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    ∀ p ∈ Fixed.S (chosen (later s) j), 3 * cutoff Q < p := by
  intro p hp
  have hk := cutoff_large hQ.ranges
  refine lt_trans ?_ ((hQ.suffix_band s j).lower p hp)
  have h : 3*cutoff Q < cutoff Q^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

/-- The fit limit is taken after both code families have been produced. -/
theorem Ready.messages (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (j : Ascent.Post s) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s (cutoff_band a.large s j)).Messages x.seed cut
        (B Q (x.V / Divisors.mass x.A) (h Q)) (postCost x ξ Y j) Y := by
  let P := Ascent.P s j
  let G := scale a.large s (cutoff_band a.large s j)
  let M := (2*P).factorial
  have : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hX := a.large.suffix_max s j
  have hg := a.large.suffix_band s j
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j) hX
  have l := fun b => a.setting s (cutoff_band a.large s j) hX x.seed b
    (M := M) (dvd_refl _) (chosen (later s) j) ((a.large.suffix_separate s).fixed j)
    hg.d_lower (a.large.suffix_d s j) (suffix_large a.large s j) hg.upper
    (a.large.suffix_cap s j) (a.large.radius_log (Nat.cast_pos.mpr hc.band_pos) hX) hK
  exact G.messages_eventually x.seed x.lower (x.upper j) hg hc.length hc.log l
    (a.large.rate x.seed.capLo hξ hξ')
    (fun b => a.large.pair_cost x.seed.capLo x.seed.capHi hs (x.length b)
      (x.lower b).card_pos (x.lower_cost b))
    (fun b => a.large.upper_cost x.seed.capLo (G.length b) (Nat.floor_le (X_pos ..).le)
      (x.upper j b).card_pos (x.upper_cost j b))

include a in
theorem Ready.select_books (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∑ j, prior (later s) j * postCost x ξ Y j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  refine a.select hε s x.seed hδ (prior (later s)) (StageBins.prior_nonneg _)
    (StageBins.prior_sum _) (Ascent.P s) (cutoff_band a.large s) (a.large.suffix_max s) ?_
  have hall := Filter.eventually_all.mpr (a.messages x hξ hξ' hK hs)
  exact (hall.and he).mono fun Y h => ⟨postCost x ξ Y, h.1, h.2⟩

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Forbidden.Selection
/-! # Hitting non-coprime products of at most two primes -/

noncomputable section
open Finset
namespace Chowla.Forbidden

variable {P : Finset ℕ}

private lemma coprime_of_avoid (hp : ∀ p ∈ P, Nat.Prime p)
    {B : Finset ℕ} {p q : ℕ} (ha : p ∈ insert 1 P) (hb : q ∈ insert 1 P)
    (hx : p ∈ B) (hy : q ∉ B.erase 1) : Nat.Coprime p q := by
  rcases mem_insert.mp ha with rfl | h
  · exact Nat.coprime_one_left _
  rcases mem_insert.mp hb with rfl | g
  · exact Nat.coprime_one_right _
  apply (Nat.coprime_primes (hp _ h) (hp _ g)).2
  rintro rfl
  exact hy (mem_erase.mpr ⟨(hp _ h).ne_one,hx⟩)

/-- If no two offending products are coprime, the prime factors of any
one offending product hit all of them. The dummy label 1 is never deleted. -/
theorem hit (hp : ∀ p ∈ P, Nat.Prime p) (bad : ℕ → Prop)
    (hex : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p*q) → bad (r*s) → Nat.Coprime (p*q) (r*s) → False) :
    ∃ B : Finset ℕ, B.card ≤ 2 ∧ 1 ∉ B ∧
      ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P, r ∉ B → s ∉ B → ¬bad (r*s) := by
  by_cases ha : ∃ p ∈ insert 1 P, ∃ q ∈ insert 1 P, bad (p*q)
  · obtain ⟨p,hp',q,hq,hb⟩ := ha
    let B : Finset ℕ := {p,q}
    refine ⟨B.erase 1,card_erase_le.trans ?_,notMem_erase _ _,?_⟩
    · exact (card_insert_le p {q}).trans (by simp)
    intro r hr s hs hx hy ht
    apply hex p hp' q hq r hr s hs hb ht
    have aux (v : ℕ) (hv : v ∈ insert 1 P) (hu : v ∉ B.erase 1) :
        Nat.Coprime (p*q) v :=
      (coprime_of_avoid hp hp' hv (by simp [B]) hu).mul_left
        (coprime_of_avoid hp hq hv (by simp [B]) hu)
    exact (aux r hr hx).mul_right (aux s hs hy)
  refine ⟨∅,by simp,by simp,?_⟩
  exact fun r hr s hs _ _ ht => ha ⟨r,hr,s,hs,ht⟩

/-- Combine finite lists of forbidden labels for any family of tests on
a pair. A test is allowed to have the label 1 in either place. -/
theorem combine {ι : Type*} (A : Finset ι) {k : ℕ} (f : ι → ℕ → ℕ → Prop)
    (h : ∀ i ∈ A, ∃ B : Finset ℕ, B.card ≤ k ∧ 1 ∉ B ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q) :
    ∃ B : Finset ℕ, B.card ≤ k*A.card ∧ 1 ∉ B ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q := by
  classical
  choose! b hb using h
  refine ⟨A.biUnion b,card_biUnion_le.trans ?_,?_,?_⟩
  · exact (sum_le_card_nsmul A _ k (fun i hi => (hb i hi).1)).trans (by
      change A.card*k ≤ k*A.card
      rw [Nat.mul_comm])
  · intro hu
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hu
    exact (hb i hi).2.1 hx
  intro i hi p hp q hq hx hy
  exact (hb i hi).2.2 p hp q hq (fun h' => hx (mem_biUnion.mpr ⟨i,hi,h'⟩))
    (fun h' => hy (mem_biUnion.mpr ⟨i,hi,h'⟩))

end Chowla.Forbidden
end

-- Chowla.Forbidden.Single
/-! # Forbidden prime labels on one physical window -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {U R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

private lemma positive_bound (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, (p:ℝ) ≤ U) (hU : 1 ≤ U)
    {p : ℕ} (h : p ∈ insert 1 P) : 0 < p ∧ (p:ℝ) ≤ U := by
  rcases mem_insert.mp h with rfl | h'
  · exact ⟨Nat.zero_lt_one,by simpa using hU⟩
  exact ⟨(hp _ h').pos, hu _ h'⟩

/-- Two approximations at coprime dilations yield an integral approximation
on the original interval, with no further loss in the approximation error. -/
lemma descend {A B : ℕ → ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (hr : ((a:ℝ)*b) * max 1 (Poly.interpolation d * (2*K)) < R)
    (hA : ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d A (t/a)| ≤ K)
    (hB : ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d B (t/b)| ≤ K) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K := by
  have he := CentralLift.compare_scaled (A := A) (B := B) (C := c) (k := 0) (l := 0)
    ha hb (by
      intro t ht
      simp only [Int.cast_zero,add_zero]
      rw [two_mul]
      exact (abs_sub_le _ (F t) _).trans (add_le_add
        (by rw [abs_sub_comm]; exact hA t ht) (hB t ht))) hr
  obtain ⟨D,hD⟩ := CentralLift.descend_pair_all ha hcop he
  exact ⟨D,fun t ht => by rw [← hD]; exact hA t ht⟩

/-- A common set of at most two forbidden labels suffices for all single
or double dilations, including repeated labels. -/
theorem single_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ 1 ∉ bad ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  let bad (a : ℕ) : Prop := ∃ A : ℕ → ℤ,
    ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d A (t/a)| ≤ K
  have hd : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p*q) → bad (r*s) → Nat.Coprime (p*q) (r*s) → False := by
    rintro p h₁ q h₂ r h₃ s h₄ ⟨A,hA⟩ ⟨B,hB⟩ hcop
    obtain ⟨h₁',hp'⟩ := positive_bound hp hu hU h₁
    obtain ⟨h₂',hq'⟩ := positive_bound hp hu hU h₂
    obtain ⟨h₃',hr'⟩ := positive_bound hp hu hU h₃
    obtain ⟨h₄',hs'⟩ := positive_bound hp hu hU h₄
    have hUU : ((p*q:ℕ):ℝ) * (r*s:ℕ) ≤ U^4 := by
      rw [Nat.cast_mul,Nat.cast_mul,show U^4 = U*U*(U*U) by ring]
      exact mul_le_mul (mul_le_mul hp' hq' (by positivity) (zero_le_one.trans hU))
        (mul_le_mul hr' hs' (by positivity) (zero_le_one.trans hU)) (by positivity) (by positivity)
    obtain ⟨D,hD⟩ := descend (Nat.mul_pos h₁' h₂') (Nat.mul_pos h₃' h₄') hcop
      ((mul_le_mul_of_nonneg_right hUU (zero_le_one.trans (le_max_left _ _))).trans_lt hr) hA hB
    exact hx D hD
  obtain ⟨B,hB,ho,he⟩ := hit hp bad hd
  exact ⟨B,hB,ho,fun p hp' q hq ha hb D hD => he p hp' q hq ha hb ⟨D,hD⟩⟩

theorem single (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ ∀ p ∈ P, ∀ q ∈ P, p ∉ bad → q ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  obtain ⟨B,hB,_,he⟩ := single_unit hp hu hU hr hx
  exact ⟨B,hB,fun p hp' q hq => he p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

variable {ι : Type*} {f : ι → ℝ → ℝ}

theorem finite_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ 1 ∉ bad ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K :=
  combine A (fun i p q => ∀ D : ℕ → ℤ,
    ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K)
    (fun i hi => single_unit hp hu hU hr (hx i hi))

theorem finite (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ ∀ i ∈ A, ∀ p ∈ P, ∀ q ∈ P,
      p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  obtain ⟨B,hB,_,he⟩ := finite_unit hp hu hU hr A hx
  exact ⟨B,hB,fun i hi p hp' q hq =>
    he i hi p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

theorem finite_one (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ ∀ i ∈ A, ∀ p ∈ P, p ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨B,hB,ho,he⟩ := finite_unit hp hu hU hr A hx
  refine ⟨B,hB,fun i hi p hp' ha => ?_⟩
  simpa only [Nat.mul_one] using he i hi p (mem_insert_of_mem hp') 1 (mem_insert_self _ _) ha ho

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Window
/-! # Cofactor windows and denominator clearing -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {Q R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

/-- The denominator is common to all coefficients on this window. Error
is measured after clearing it. -/
def Approx (d : ℕ) (F : ℝ → ℝ) (c R K : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
    ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D t| ≤ K

/-- The cofactor radius R/Q contains the full pullback of the original
interval under t ↦ p t, since each label p is at least Q. -/
def Cofactor (d : ℕ) (F : ℝ → ℝ) (c R K Q : ℝ) (p : ℕ) : Prop :=
  Approx d (fun t => F (p*t)) (c/p) (R/Q) K

lemma Approx.mono {K' : ℝ} (h : Approx d F c R K) (hle : K ≤ K') :
    Approx d F c R K' := by
  obtain ⟨D,m,hm,hk,h⟩ := h
  exact ⟨D,m,hm,hk.trans hle,fun t ht => (h t ht).trans hle⟩

lemma Approx.on_block {z h : ℕ} (a : Approx d F z h K) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ n ∈ Ico z (z+h), |(m:ℝ)*F n - rightEval d D n| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,fun n hn => hD _ ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)),sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr h₂.le

lemma Cofactor.pullback {p : ℕ} (hQ : 0 < Q) (hp : Q ≤ (p:ℝ))
    (a : Cofactor d F c R K Q p) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,?_⟩
  intro t ht
  have hp' := hQ.trans_le hp
  have hb : |t / p - c / p| ≤ R / Q := by
    rw [← sub_div,abs_div,abs_of_pos hp']
    exact (div_le_div_of_nonneg_right ht hp'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans ht) hQ hp)
  simpa only [mul_div_cancel₀ _ hp'.ne'] using hD (t/p) hb

/-- Run the forbidden-label test for every form and every admissible
denominator. The denominator can depend on the prime being tested. -/
theorem cofactor_exclusion {ι : Type*} {f : ι → ℝ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, Q ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Q)
    (hQ : 1 ≤ Q) (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι) (hx : ∀ i ∈ A, ¬Approx d (f i) c R K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*(A.card * ⌊K⌋₊) ∧
      ∀ i ∈ A, ∀ p ∈ P, p ∉ bad → ¬Cofactor d (f i) c R K Q p := by
  let S := A ×ˢ Icc 1 ⌊K⌋₊
  let g (a : ι × ℕ) (t : ℝ) := (a.2:ℝ)*f a.1 t
  have he : ∀ a ∈ S, ∀ D : ℕ → ℤ,
      ¬∀ t : ℝ, |t-c| ≤ R → |g a t - rightEval d D t| ≤ K := by
    intro a ha D hD
    obtain ⟨hi,hm⟩ := mem_product.mp ha
    obtain ⟨hm',hk⟩ := mem_Icc.mp hm
    exact hx a.1 hi ⟨D,a.2,hm',(Nat.le_floor_iff hK).mp hk,hD⟩
  obtain ⟨B,hB,hb⟩ := finite_one hp (fun p hp' => (hu p hp').2) (by linarith) hr S he
  refine ⟨B,by simpa only [S,card_product,Nat.card_Icc, Nat.add_sub_cancel] using hB,?_⟩
  intro i hi p hp' hpb hc
  obtain ⟨D,m,hm,hk,hD⟩ := hc.pullback (zero_lt_one.trans_le hQ) (hu p hp').1
  have hs : (i,m) ∈ S :=
    mem_product.mpr ⟨hi,mem_Icc.mpr ⟨hm,(Nat.le_floor_iff hK).mpr hk⟩⟩
  exact hb (i,m) hs p hp' hpb D hD

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Graph
/-! # Removing forbidden labels from the actual graph of tests -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.MarkedGraph
open scoped Classical
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ : ℝ}

private def banned (E : Edges ι) (B : ι → Finset ℕ) : Finset (Arc ι) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ B x ∨ a.2.2 ∈ B x).image (Prod.mk x)

private lemma mem_banned {x y : ι} {p q : ℕ} {B : ι → Finset ℕ} :
    (x,y,p,q) ∈ banned E B ↔ (p,q) ∈ E x y ∧ (p ∈ B x ∨ q ∈ B x) := by
  simp [banned]

private lemma banned_bound (a : Labelling E U) (B : ι → Finset ℕ) :
    ((banned E B).card : ℝ) ≤ 2 * (∑ i, ((B i).card : ℝ)) * U.card := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  let S := (row E univ x).filter fun a => a.2.1 ∈ B x ∨ a.2.2 ∈ B x
  have hle := a.delete_cost univ x (B x) (B x) false S
    (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
  apply (Nat.cast_le.mpr hle).trans
  simp only [Bool.toNat_false,add_zero,Nat.cast_mul,← two_mul]
  exact le_rfl

/-- A weighted cost bound suffices. This allows a few vertices to lose
every label, while all other vertices lose only the exceptional ones. -/
theorem prune (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (B : ι → Finset ℕ)
    (hb : 8 * (∑ i, ((B i).card : ℝ)) ≤ δ * height X h * U.card) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let D := banned E B
  have hsub := remove_le E D
  refine ⟨remove E D,hsub,⟨a.positions.sub hsub,a.balanced.remove D,?_,?_,?_⟩,?_⟩
  · have hc := banned_bound a.positions.labelling B
    have hd := remove_cost E D
    have he := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) U.card)
    change (D.card : ℝ) ≤ _ at hc
    linarith only [a.dense,hc,hd,he]
  · exact fun _ _ _ _ he => a.off (hsub _ _ he)
  · intro i l p q he
    have hq := a.positions.qpos
    exact (mul_le_mul_of_nonneg_right (half_le_self hδ)
      (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (a.large (hsub _ _ he))
  intro i l p q he
  obtain ⟨he',h₁,h₂⟩ := mem_remove.mp he
  have hx : ¬(p ∈ B i ∨ q ∈ B i) := fun hx => h₁ (mem_banned.mpr ⟨he',hx⟩)
  have hy : ¬(q ∈ B l ∨ p ∈ B l) := fun hy => h₂ (mem_banned.mpr ⟨a.balanced he',hy⟩)
  exact ⟨(not_or.mp hx).1,(not_or.mp hx).2,not_or.mp hy⟩

/-- Delete both directions at an exceptional set V and both labels at
both endpoints everywhere else. Cost is polynomial in the label bound. -/
theorem prune_outside (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (V : Finset ι) (B : ι → Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hv : 16 * (V.card : ℝ) ≤ δ * height X h)
    (hk : 32 * K ≤ δ * U.card)
    (hb : ∀ i ∉ V, ((B i).card : ℝ) ≤ K) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → i ∉ V ∧ l ∉ V ∧
        p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let C (i : ι) := if i ∈ V then U else B i
  have hc : (∑ i, ((C i).card : ℝ)) ≤ V.card * (U.card : ℝ) +
      (univ : Finset ι).card * K := by
    calc
      _ ≤ ∑ i, ((if i ∈ V then (U.card : ℝ) else 0) + K) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ V
        · simpa only [C,ite_eq_left hi] using le_add_of_nonneg_right (a := (U.card : ℝ)) hK
        simpa only [C,ite_eq_right hi,zero_add] using hb i hi
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp
  have hmass : 8 * (∑ i, ((C i).card : ℝ)) ≤ δ * height X h * U.card := by
    have h₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) U.card)
    have h₂ := mul_le_mul_of_nonneg_right hk a.positions.ypos.le
    have h₃ := mul_le_mul_of_nonneg_right (a.positions.card_bound univ) hK
    linarith only [hc,h₁,h₂,h₃]
  obtain ⟨E',hs,ha,he⟩ := prune a hδ C hmass
  refine ⟨E',hs,ha,?_⟩
  intro i l p q hm
  have ht := he hm
  obtain ⟨hp,hq⟩ := ha.positions.labels hm
  have hi : i ∉ V := fun hi => ht.1 (by simpa only [C,ite_eq_left hi] using hp)
  have hl : l ∉ V := fun hl => ht.2.2.1 (by simpa only [C,ite_eq_left hl] using hq)
  exact ⟨hi,hl,by simpa only [C,ite_eq_right hi,ite_eq_right hl] using ht⟩

end Chowla.Forbidden
end
end
