import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C023Raising
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C037LocalSieve
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C042Ladder

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Raising.Single
/-! # A single raising step in harmonic measure (Appendix A.5)

`Stage.Valid.raised` has the exact conclusion used by the walk and the
two-band ladder. Its remaining numerical conditions, collected in
`Stage.Budget`, are independent of the word and the support radius.
-/

noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band

namespace Stage

variable {S : Stage} {W : Waves} {K K' δ δ' D e η L t z : ℝ} {n : ℕ}

/-- Scalar conditions for net size, entropy, and the final error at the
largest cost permitted in the raising step. -/
structure Budget (S : Stage) (z : ℝ) (n : ℕ) (η L t : ℝ) : Prop where
  samples : 0 < n
  mesh : 0 ≤ η
  parameter : 0 < t
  small : t ≤ 1/3
  entropy : 1 ≤ S.messageCap (n * L)
  information : S.infoError (S.messageCap (n * L)) ≤ 1
  price : 5 * S.price (exp (Real.sqrt z)) (netError S.h n (2*exp (Real.sqrt z)) η t)
      (S.messageCap (n * L)) (exp (-z)) ≤ exp (-z/2)

lemma Valid.price_mono (h : S.Valid) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (he : 0 ≤ e) :
    S.price K δ D e ≤ S.price K' δ' D e := by
  have := h.drift_pos
  have hk := hK.trans hKK
  unfold price gridError localError
  gcongr

lemma Valid.net_mono (h : S.Valid) (hη : 0 ≤ η) (ht : 0 ≤ t) (hK : 0 ≤ K) (hKK : K ≤ K') :
    0 ≤ netError S.h n (2*K) η t ∧
    netError S.h n (2*K) η t ≤ netError S.h n (2*K') η t := by
  have hh : (1:ℝ) ≤ S.h := by exact_mod_cast h.length
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 4*S.h by linarith)
  unfold netError
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩

/-- The finite form of the raising lemma. The mesh and the approximation
input refer only to the fixed wave class. -/
theorem Valid.raised (h : S.Valid) (hW : Relative W) (hb : S.Budget z n η L t)
    (hnet : AtomNet W S.h η L) (happ : Approximation W S.P S.N (exp (-z))) :
    Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z := by
  intro r K a hr hr' hk hk' ha hcost
  have f : S.Frame r := ⟨h, hr, hr'⟩
  have hK : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨hδ,hδδ⟩ := h.net_mono (n := n) hb.mesh hb.parameter.le hK.le hk'
  have ht := hnet.hull h.length hb.samples (by positivity : 0 ≤ 2*K) hb.parameter hb.small
  obtain ⟨c,hw,hc,hcomp⟩ := f.raise_from_dictionary hW hK hδ (Real.exp_pos _).le hb.entropy
    hb.information ht happ ha hcost
  refine ⟨c,hw,hc,hcomp.combined.trans (le_trans ?_ hb.price)⟩
  exact mul_le_mul_of_nonneg_left (h.price_mono hK.le hk' hδ hδδ (Real.exp_pos _).le)
    (by norm_num)

end Stage

/-- The norm consequence of raising follows from positivity of the squared
distance from the lowered upper test. -/
theorem size_lower_bound {S : Stage} {W : Waves} {a : Word} {K r z : ℝ}
    (h : S.Valid) (hraise : Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hk : 1 ≤ K) (hk' : K ≤ exp (Real.sqrt z))
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    size (U S.P a) ≤ size a + 2 * exp (-z / 4) := by
  obtain ⟨c,hc,_,he⟩ := hraise hr hr' hk hk' ha hcost
  have hfin := finite_U h.prime hc.finite
  have h₁ := cross_diff_le a hfin (size (U S.P a)^2)
  have h₂ := size_sub ha.finite hfin 1
  rw [one_smul, one_pow, one_mul, mul_one] at h₂
  have h₃ := sq_nonneg (size (a - U S.P c))
  have h₄ := le_max_right (0:ℝ) (size (U S.P c)^2 - size (U S.P a)^2)
  have h₅ : size (U S.P a)^2 ≤ size a ^ 2 + 2 * exp (-z / 2) := by
    have h₆ := (abs_le.mp h₁).1
    linarith only [he,h₂,h₃,h₄,h₆, abs_nonneg (size c^2 - size (U S.P a)^2),
      le_max_left (0:ℝ) (size (U S.P c)^2 - size (U S.P a)^2)]
  have h₆ : exp (-z/2) = exp (-z/4)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h₆] at h₅
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _) (by positivity))
  nlinarith only [h₅, mul_nonneg (size_nonneg a) (Real.exp_pos (-z/4)).le,
    sq_nonneg (exp (-z / 4))]

end Chowla.Raise
end
end

-- Chowla.Raising.Budget
/-! # Explicit numerical conditions sufficient for raising -/

noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Entropy Entropy.Row

lemma absorb_constant {z : ℝ} (hz : 100 ≤ z) :
    40000000 * (exp (Real.sqrt z))^2 * exp (-z) ≤ exp (-z/2) := by
  have hc : 40000000 ≤ exp 30 := by
    calc
      _ ≤ (2:ℝ)^30 := by norm_num
      _ ≤ (exp 1)^30 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hs : 2 * Real.sqrt z ≤ z / 2 - 30 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z), sq_nonneg (Real.sqrt z - 10)]
  calc
    _ ≤ exp 30 * (exp (Real.sqrt z))^2 * exp (-z) := by gcongr
    _ ≤ _ := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

namespace Stage

variable {S : Stage} {z η L t K D : ℝ} {n : ℕ}

lemma netError_le (hK : 0 ≤ K) (ht : 0 < t) (hn : 0 < n)
    (hη : η ≤ t) (hln : log (4 * S.h) ≤ n * t^2) :
    netError S.h n (2*K) η t ≤ 44 * K * t := by
  have hs : log (4 * S.h) / (n*t) ≤ t := (div_le_iff₀ (by positivity)).mpr
    (hln.trans_eq (by ring))
  unfold netError
  linarith only [mul_le_mul_of_nonneg_left hη hK, mul_le_mul_of_nonneg_left hs hK]

lemma price_le (hK : 0 ≤ K) (ht : 0 ≤ t) {δ : ℝ} (hδ : δ ≤ 44*K*t)
    (hi : S.infoError D ≤ t^2) (hg : S.drift * (S.B:ℝ)^2 ≤ t)
    (hm : (S.P.card:ℝ)⁻¹ ≤ t) :
    5 * S.price K δ D t ≤ 40000000 * K^2 * t := by
  have h₁ : Real.sqrt (S.infoError D) ≤ t := (Real.sqrt_le_left ht).mpr hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg K)
  have h₃ := mul_le_mul_of_nonneg_right hg (sq_nonneg K)
  have h₄ := mul_le_mul_of_nonneg_right hm (sq_nonneg K)
  have h₅ := mul_le_mul_of_nonneg_left hδ hK
  unfold price gridError localError
  rw [div_eq_mul_inv]
  linarith only [h₂, h₃, h₄, h₅, mul_nonneg (sq_nonneg K) ht]

/-- All the approximation, sampling and grid errors may be compared
directly to `exp (-z)` before accounting for the cost allowance. -/
theorem Budget.of_bounds (hz : 100 ≤ z) (hn : 0 < n) (hη : 0 ≤ η) (hmesh : η ≤ exp (-z))
    (hln : log (4 * S.h) ≤ n * exp (-z)^2)
    (hD : 1 ≤ S.messageCap (n * L))
    (hi : S.infoError (S.messageCap (n * L)) ≤ exp (-z)^2)
    (hg : S.drift * (S.B:ℝ)^2 ≤ exp (-z))
    (hm : (S.P.card:ℝ)⁻¹ ≤ exp (-z)) :
    S.Budget z n η L (exp (-z)) := by
  have ht := Real.exp_pos (-z)
  have hs : exp (-z) ≤ 1/3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp z])
  refine ⟨hn, hη, ht, hs, hD, hi.trans (by nlinarith), ?_⟩
  exact (price_le (Real.exp_pos _).le ht.le
    (netError_le (Real.exp_pos _).le ht hn hmesh hln) hi hg hm).trans (absorb_constant hz)

end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Powers
/-! # Entropy budget for the large-prime regime

The auxiliary scale `u = H^(1/100)` lets us check the inequalities at
fixed integral powers. The number of samples can be taken to be `⌈u^14⌉`
at every bounded level.
-/

noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Entropy Entropy.Row

/-- A common choice of sample count at all levels. -/
def samples (u : ℝ) : ℕ := ⌈u^14⌉₊

namespace Stage

/-- Quantitative conditions needed only for the entropy budget. -/
structure Room (S : Stage) (u z : ℝ) : Prop where
  large : 100 ≤ u
  height : 100 ≤ z
  cost : exp z ≤ u
  base : u^100 ≤ S.B
  length : u^100 ≤ S.h
  logB : 1 ≤ log (S.B:ℝ)
  logBase : log S.B ≤ u^10
  logLength : log (4*S.h) ≤ u^11
  count : (S.B:ℝ) ≤ 32 * exp z * log S.B * S.P.card

namespace Room
variable {S : Stage} {u z C : ℝ} (h : S.Room u z)
include h

lemma pos : 0 < u := by linarith [h.large]
lemma one : 1 ≤ u := by linarith [h.large]

lemma base_large : u ≤ S.B := (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.base
lemma length_large : u ≤ S.h := (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.length

lemma base_pos : 0 < S.B := Nat.cast_pos.mp (h.pos.trans_le h.base_large)
lemma length_pos : 0 < S.h := Nat.cast_pos.mp (h.pos.trans_le h.length_large)

lemma inv_le : u⁻¹ ≤ exp (-z) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) h.cost

lemma card_growth : (S.B:ℝ) ≤ u^12 * S.P.card := by
  refine h.count.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have huo := h.pos
  calc
    _ ≤ u * u * u^10 := by
      refine mul_le_mul ?_ h.logBase (zero_le_one.trans h.logB) (by positivity)
      exact mul_le_mul (by linarith [h.large]) h.cost (Real.exp_pos _).le h.pos.le
    _ = _ := by ring

lemma card_large : u ≤ S.P.card := by
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 12)
  calc
    _ = u^13 := by ring
    _ ≤ u^100 := pow_le_pow_right₀ h.one (by decide : 13 ≤ 100)
    _ ≤ _ := h.base.trans h.card_growth

lemma card_inv : (S.P.card:ℝ)⁻¹ ≤ exp (-z) :=
  (inv_anti₀ h.pos h.card_large).trans h.inv_le

lemma sample_pos : 0 < samples u := Nat.ceil_pos.mpr (pow_pos h.pos _)

lemma sample_fit : log (4 * S.h) ≤ samples u * exp (-z)^2 := by
  have hu := h.pos
  have hn : u^14 ≤ (samples u:ℝ) := Nat.le_ceil _
  calc
    _ ≤ u^11 := h.logLength
    _ ≤ u^12 := pow_le_pow_right₀ h.one (by decide : 11 ≤ 12)
    _ = u^14 * (u⁻¹)^2 := by field_simp
    _ ≤ _ := by
      exact mul_le_mul hn (pow_le_pow_left₀ (by positivity) h.inv_le _)
        (sq_nonneg _) (Nat.cast_nonneg _)

lemma sample_bound : (samples u:ℝ) ≤ 2 * u^14 := by
  have hs := Nat.ceil_lt_add_one (show 0 ≤ u^14 from (pow_pos h.pos _).le)
  unfold samples
  linarith [one_le_pow₀ h.one (n := 14)]

lemma mesh_le : (S.h:ℝ)⁻¹ ≤ exp (-z) :=
  (inv_anti₀ h.pos h.length_large).trans h.inv_le

lemma log_twice : log (2 * (S.B:ℝ)) ≤ u^11 := by
  have h₀ : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  rw [Real.log_mul (by norm_num) h₀.ne']
  have h₁ : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ u by linarith [h.large])
    (pow_pos h.pos 10).le
  rw [pow_succ' u 10]
  linarith [one_le_pow₀ h.one (n := 10), h.logBase]

lemma entropy_limits (hC : 0 ≤ C) (hCu : C ≤ u) :
    1 ≤ S.messageCap (samples u * (C * log (4 * S.h))) ∧
    S.messageCap (samples u * (C * log (4 * S.h))) ≤ u^27 := by
  have h₀ : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hl : 0 ≤ log (4*(S.h:ℝ)) := Real.log_nonneg
    (by linarith [h.length_large, h.large])
  unfold messageCap
  constructor
  · refine le_add_of_le_of_nonneg (h.logB.trans ?_) (by positivity)
    exact Real.log_le_log h₀ (by linarith)
  have hu := h.pos
  calc
    _ ≤ u^11 + 2 * u^14 * (u * u^11) :=
      (add_le_add) h.log_twice (mul_le_mul h.sample_bound
        (mul_le_mul hCu h.logLength hl hu.le) (by positivity) (by positivity))
    _ ≤ u^27 := by
      have h₁ := pow_le_pow_right₀ h.one (by decide : 11 ≤ 26)
      have h₂ := mul_le_mul_of_nonneg_right (show 3 ≤ u by linarith [h.large]) (pow_pos hu 26).le
      linarith only [h₁, h₂]

lemma overlap_scaled :
    overlapCap S.N S.B * u^100 ≤ 5 * (S.B:ℝ) := by
  have hb : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hh : (0:ℝ) < S.h := Nat.cast_pos.mpr h.length_pos
  rw [overlapCap, N, Nat.cast_mul, add_mul, one_mul]
  have hv : 4 * (S.B:ℝ)^2 / (S.B * (S.h:ℝ)) * u^100 ≤ 4 * S.B := by
    calc
      _ ≤ 4 * (S.B:ℝ)^2 / (S.B * (S.h:ℝ)) * S.h :=
        mul_le_mul_of_nonneg_left h.length (by positivity)
      _ = _ := by field_simp
  linarith [h.base]

lemma overlap_small :
    overlapCap S.N S.B / S.P.card ≤ ((u^29)⁻¹)^2 := by
  have hu := h.pos
  have hm : 0 < (S.P.card:ℝ) := hu.trans_le h.card_large
  rw [inv_pow, ← one_div, div_le_div_iff₀ hm (by positivity), one_mul, ← pow_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hu 42)
  calc
    _ = overlapCap S.N S.B * u^100 := by ring
    _ ≤ 5 * (S.B:ℝ) := h.overlap_scaled
    _ ≤ 5 * (u^12 * S.P.card) := mul_le_mul_of_nonneg_left h.card_growth (by norm_num)
    _ ≤ u^42 * S.P.card := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hm.le
      calc
        _ ≤ u * u^12 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
        _ = u^13 := by ring
        _ ≤ u^42 := pow_le_pow_right₀ h.one (by decide : 13 ≤ 42)

lemma information (hC : 0 ≤ C) (hCu : C ≤ u) :
    S.infoError (S.messageCap (samples u * (C * log (4 * S.h)))) ≤ exp (-z)^2 := by
  have hu := h.pos
  obtain ⟨h₁,h₂⟩ := h.entropy_limits hC hCu
  rw [infoError, rowError, add_zero]
  calc
    _ ≤ u^27 * (u^29)⁻¹ := mul_le_mul h₂
      ((Real.sqrt_le_left (by positivity)).mpr h.overlap_small)
      (Real.sqrt_nonneg _) (by positivity)
    _ = (u⁻¹)^2 := by field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.inv_le _

lemma budget (hC : 0 ≤ C) (hCu : C ≤ u) (hg : S.drift * (S.B:ℝ)^2 ≤ exp (-z)) :
    S.Budget z (samples u) (S.h:ℝ)⁻¹ (C * log (4 * S.h)) (exp (-z)) :=
  Budget.of_bounds h.height h.sample_pos (by positivity) h.mesh_le h.sample_fit
    (h.entropy_limits hC hCu).1 (h.information hC hCu) hg h.card_inv

end Room
end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Drift
/-! # Fitting complete periods and freezing the harmonic weight -/

noncomputable section
noncomputable section
open Finset
open Real (log exp)

namespace Chowla.Raise.Stage
open Levels

variable {S : Stage} {u z C : ℝ} {W : Waves}

/-- The integer product period has logarithm at most `2B log(2B)`. -/
lemma modulus_log (hp : ∀ p ∈ S.P, Nat.Prime p)
    (hb : ∀ p ∈ S.P, p ≤ 2*S.B) (hB : 0 < S.B) :
    log (S.Q:ℝ) ≤ 2*S.B * log (2*(S.B:ℝ)) := by
  have hcard : S.P.card ≤ 2*S.B := by
    have hsub : S.P ⊆ Icc 1 (2*S.B) :=
      fun p h => mem_Icc.mpr ⟨(hp p h).pos, hb p h⟩
    simpa using card_le_card hsub
  have hB' : (1:ℝ) ≤ S.B := by exact_mod_cast hB
  have h₀ : ∀ p ∈ S.P, (p:ℝ) ≠ 0 := fun p hm => by exact_mod_cast (hp _ hm).ne_zero
  rw [Q, Erase.modulus, Nat.cast_prod, Real.log_prod h₀]
  calc
    _ ≤ ∑ _p ∈ S.P, log (2 * (S.B:ℝ)) :=
      sum_le_sum fun p hm => Real.log_le_log (Nat.cast_pos.mpr (hp _ hm).pos)
        (by exact_mod_cast hb _ hm)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))

lemma drift_identity (hB : 0 < S.B) :
    S.drift * (S.B:ℝ)^2 = (32 * S.Q * S.h * (S.B:ℝ)^2) / S.X := by
  have hb : (S.B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [drift, span, N, Y, Nat.cast_mul, Nat.cast_mul]
  field_simp

namespace Room

variable (h : S.Room u z)
include h

lemma log_size : u^11 ≤ (S.B:ℝ) / 100 := by
  have hv := mul_le_mul_of_nonneg_right h.large (pow_pos h.pos 11).le
  have hp := pow_le_pow_right₀ h.one (by decide : 12 ≤ 100)
  linarith only [hv, hp, h.base]

lemma drift_fit (hp : ∀ p ∈ S.P, Nat.Prime p) (hb : ∀ p ∈ S.P, p ≤ 2*S.B)
    (hX : 0 < S.X) (hx : (S.B:ℝ)^2 ≤ log S.X) :
    S.drift * (S.B:ℝ)^2 ≤ exp (-z) := by
  have hv := h.log_size
  have hB : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hH : (0:ℝ) < S.h := Nat.cast_pos.mpr h.length_pos
  have hQ : (0:ℝ) < S.Q := Nat.cast_pos.mpr (Erase.modulus_pos hp)
  have hl : log S.Q ≤ (S.B:ℝ)^2 / 50 := by
    refine (modulus_log hp hb h.base_pos).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (h.log_twice.trans hv) hB.le]
  have h₁ := (Real.log_le_log hH (by linarith : (S.h:ℝ) ≤ 4*S.h)).trans h.logLength
  have h₂ := h.logBase.trans (pow_le_pow_right₀ h.one (by decide : 10 ≤ 11))
  have h₃ : z ≤ u := by linarith [Real.add_one_le_exp z,h.cost]
  have h₄ : log 32 ≤ 32 := Real.log_le_self (by norm_num)
  have h₅ : 100 * (S.B:ℝ) ≤ (S.B:ℝ)^2 :=
    by nlinarith only [mul_le_mul_of_nonneg_right (h.large.trans h.base_large) hB.le]
  rw [drift_identity h.base_pos, div_le_iff₀ hX]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by norm_num) hQ.ne', Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hX.ne',
    Real.log_exp, Nat.cast_ofNat]
  linarith only [hl,h₁,h₂,h₃,h₄,h₅,hv,hx,h.base_large,h.large]

lemma drift_width (hξ : exp (-z) ≤ S.ξ) (hfit : S.drift * (S.B:ℝ)^2 ≤ exp (-z)) :
    S.drift ≤ (2:ℝ)^S.ξ - 1 := by
  have hb : 2 ≤ (S.B:ℝ)^2 := by nlinarith [h.large.trans h.base_large]
  have h₁ : S.drift ≤ S.ξ/2 := by
    rcases le_or_gt S.drift 0 with hd | hd
    · exact hd.trans (by linarith [Real.exp_pos (-z)])
    linarith [mul_le_mul_of_nonneg_left hb hd.le]
  have h₂ : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ ((Real.exp_pos _).le.trans hξ)
  linarith [Real.add_one_le_exp (log 2 * S.ξ)]

/-- The remaining geometric hypotheses provide a valid stage and the
complete numerical budget. -/
theorem valid_and_budget
    (hp : ∀ p ∈ S.P, Nat.Prime p) (hne : S.P.Nonempty)
    (hb : ∀ p ∈ S.P, S.B ≤ p) (hb' : ∀ p ∈ S.P, (p:ℝ) ≤ S.B * (2:ℝ)^S.ξ)
    (hcop : ∀ p ∈ S.P, Nat.Coprime p S.N) (hξ : exp (-z) ≤ S.ξ) (hξ' : S.ξ ≤ 1)
    (hX : 0 < S.X) (hx : (S.B:ℝ)^2 ≤ log S.X) (hC : 0 ≤ C) (hCu : C ≤ u) :
    S.Valid ∧ S.Budget z (samples u) (S.h:ℝ)⁻¹ (C * log (4 * S.h)) (exp (-z)) := by
  have hb₂ : ∀ p ∈ S.P, p ≤ 2*S.B := by
    intro p hm
    have h₂ : (2:ℝ)^S.ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ'
    have h₃ := (hb' p hm).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
    rw [mul_comm] at h₃
    exact_mod_cast h₃
  have hg := h.drift_fit hp hb₂ hX hx
  exact ⟨⟨hp,hne,h.base_pos,h.length_pos,hX,(Real.exp_pos _).le.trans hξ,hξ',
    hb,hb',hcop,h.drift_width hξ hg⟩,h.budget hC hCu hg⟩

end Room
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Appendix
/-! # Raising for the full range of levels in Appendix A.5

We use the one-hundredth power of the base length as a scale parameter.
The estimates are uniform for current lengths `H * B^j` as long as the
level and the logarithmic net constant are below this scale.
-/

noncomputable section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic

def scale (H : ℕ) := (H:ℝ)^(1/100:ℝ)

/-- Common data for all levels above a base length `H`. The prime count
condition follows either from the upper weight cap and the dyadic count,
or from a direct lower bound in a narrow multiplicative interval. -/
structure Large (H B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ) : Prop where
  pos : 0 < H
  base : 0 < B
  large : 100 ≤ scale H
  height : 100 ≤ z
  cost : exp z ≤ scale H
  lower : (H:ℝ)^(1/20:ℝ) ≤ log B
  upper : log B ≤ (H:ℝ)^(1/10:ℝ)
  width : exp (-z) ≤ ξ
  narrow : ξ ≤ 1
  center : 0 < Z
  fit : (B:ℝ) ≤ Real.sqrt (log Z)
  prime : ∀ p ∈ P, Nat.Prime p
  left : ∀ p ∈ P, B < p
  right : ∀ p ∈ P, (p:ℝ) ≤ B * (2:ℝ)^ξ
  count : (B:ℝ) ≤ 32 * exp z * log B * P.card

variable {H B j J : ℕ} {P : Finset ℕ} {Z ξ z δ C : ℝ} {W : Waves}

lemma scale_pow (H : ℕ) : scale H ^ 100 = H := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_fifth (H : ℕ) : scale H ^ 5 = (H:ℝ)^(1/20:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_tenth (H : ℕ) : scale H ^ 10 = (H:ℝ)^(1/10:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

/-- The stage at level `j` in the walk. -/
def atLevel (H B : ℕ) (P : Finset ℕ) (Z ξ : ℝ) (j : ℕ) : Stage :=
  ⟨P, B, H * B^j, Z * (B:ℝ)^j, ξ⟩

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma nonempty : P.Nonempty := by
  by_contra hn
  have hb := h.count
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hb
  exact (Nat.cast_pos.mpr h.base : (0:ℝ) < B).not_ge hb

lemma scale_one : 1 ≤ scale H := by linarith [h.large]

lemma scale_lower : scale H ^ 5 ≤ log B := (scale_fifth H).trans_le h.lower

lemma log_one : 1 ≤ log B := (one_le_pow₀ h.scale_one).trans h.scale_lower

lemma base_large : H ≤ B := by
  have hu := zero_lt_one.trans_le h.scale_one
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hr : (H:ℝ) ≤ B := by
    rw [← scale_pow H]
    apply (Real.log_le_log_iff (pow_pos hu _) hB).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    calc
      _ ≤ 100 * scale H := mul_le_mul_of_nonneg_left (Real.log_le_self hu.le) (by norm_num)
      _ ≤ scale H ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h.large hu.le
      _ ≤ scale H ^ 5 := pow_le_pow_right₀ h.scale_one (by decide : 2 ≤ 5)
      _ ≤ _ := h.scale_lower
  exact_mod_cast hr

lemma length_large (j : ℕ) : H ≤ H * B^j := Nat.le_mul_of_pos_right _ (pow_pos h.base _)

lemma log_length (hj : (j:ℝ)+4 ≤ scale H) :
    log (4 * ((H*B^j:ℕ):ℝ)) ≤ scale H ^ 11 := by
  have hH : (0:ℝ) < H := by exact_mod_cast h.pos
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hg := Real.log_le_log hH (show (H:ℝ) ≤ B by exact_mod_cast h.base_large)
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂ := h.upper.trans_eq (scale_tenth H).symm
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hH.ne' (by positivity), Real.log_pow]
  calc
    _ ≤ (j + 4 : ℝ) * log B := by linarith [h.log_one]
    _ ≤ scale H * scale H ^ 10 := mul_le_mul hj h₂ (zero_le_one.trans h.log_one)
      (zero_le_one.trans h.scale_one)
    _ = _ := by ring

lemma room (hj : (j:ℝ)+4 ≤ scale H) :
    (atLevel H B P Z ξ j).Room (scale H) z where
  large := h.large
  height := h.height
  cost := h.cost
  base := by rw [scale_pow]; exact_mod_cast h.base_large
  length := by rw [scale_pow]; exact_mod_cast h.length_large j
  logB := h.log_one
  logBase := h.upper.trans_eq (scale_tenth H).symm
  logLength := h.log_length hj
  count := h.count

lemma coprime (j : ℕ) (p : ℕ) (hp : p ∈ P) :
    Nat.Coprime p (B*(H*B^j)) := by
  have hn (m : ℕ) (hm : 0 < m) (hb : m ≤ B) : Nat.Coprime p m :=
    (h.prime _ hp).coprime_iff_not_dvd.mpr fun hd =>
      ((h.left p hp).not_ge ((Nat.le_of_dvd hm hd).trans hb))
  have hB := hn B h.base le_rfl
  exact hB.mul_right ((hn H h.pos h.base_large).mul_right (hB.pow_right j))

lemma center_fit (j : ℕ) : (B:ℝ)^2 ≤ log (Z * (B:ℝ)^j) := by
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr h.base
  have hf := (Real.le_sqrt' hb).mp h.fit
  rw [Real.log_mul h.center.ne' (by positivity), Real.log_pow]
  exact le_add_of_le_of_nonneg hf (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.log_one))

/-- Uniform in the center, prime set, and current level. -/
lemma parameters (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H) :
    (atLevel H B P Z ξ j).Valid ∧
    (atLevel H B P Z ξ j).Budget z (samples (scale H)) (((H*B^j:ℕ):ℝ)⁻¹)
      (C * log (4 * ((H*B^j:ℕ):ℝ))) (exp (-z)) :=
  (h.room hj).valid_and_budget h.prime h.nonempty (fun _ hp => (h.left _ hp).le)
    h.right (h.coprime j) h.width h.narrow
    (mul_pos h.center (pow_pos (Nat.cast_pos.mpr h.base) _)) (h.center_fit j) hC hCu

/-- One level of the large-prime raising lemma. -/
theorem raised (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H)
    (hW : Relative W)
    (hnet : AtomNet W (H*B^j) (((H*B^j:ℕ):ℝ)⁻¹) (C * log (4 * ((H*B^j:ℕ):ℝ))))
    (happ : Approximation W P (H*B^(j+1)) (exp (-z))) :
    Ladder.Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1))
      (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨hv,hb⟩ := h.parameters hj hC hCu
  have hN : (atLevel H B P Z ξ j).N = H*B^(j+1) := by
    change B*(H*B^j) = _
    ring
  have hY : (atLevel H B P Z ξ j).Y = Z * (B:ℝ)^(j+1) := by
    change (B:ℝ)*(Z*(B:ℝ)^j) = _
    ring
  rw [← hN] at happ
  rw [← hY, ← hN]
  intros r k a hr hr₁ hk hk₁ ha hc
  exact hv.raised hW hb hnet happ hr hr₁ hk hk₁ ha hc

end Large

/-- Polynomials in the block length have logarithms linear in its log. -/
structure WaveNets (W : Waves) : Prop where
  relative : Relative W
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℕ in Filter.atTop,
    AtomNet W h (h:ℝ)⁻¹ (C * log (4 * (h:ℝ)))

end Chowla.Raise
end
end

-- Chowla.Waves.Budget
/-! # A uniform entropy budget at fixed accuracy -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Entropy.Row Real

/-- A fixed-width subband, bounded away from both the smallest primes
and the detection scale. -/
structure Strip (D H : ℕ) (P : Finset ℕ) (δ κ : ℝ) : Prop where
  pos : 0 < D
  prime : ∀ p ∈ P, p.Prime
  nonempty : P.Nonempty
  range : ∀ p ∈ P, D < p ∧ (p:ℝ) < D*(2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime (D*H)
  small : (↑(2*D):ℝ) ≤ root H
  count : (D:ℝ) ≤ 8*log D*(primes D).card
  dense : ((primes D).card:ℝ) ≤ κ*P.card
  cap : ∀ p ∈ P, weight P p * (primes D).card ≤ κ

variable {D H A : ℕ} {P : Finset ℕ} {δ κ X : ℝ}

def stage (D H : ℕ) (P : Finset ℕ) (X δ : ℝ) : Stage := ⟨P,D,H,X,width δ⟩
def trials (H : ℕ) := ⌈(log H)^2⌉₊
def degree (A : ℕ) := 2*(A+4)+2

theorem Strip.twice (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    2*D ≤ H := by
  have hr := le_self_pow₀ (n:=100) h (by decide)
  rw [root_pow] at hr
  exact_mod_cast s.small.trans hr

theorem Strip.card (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hA : log H ^ degree A ≤ (D:ℝ)) (hl : 1 ≤ log H) (hk : 8*κ ≤ log H) :
    (log H ^ (A+4))^2 ≤ (P.card:ℝ) := by
  have hd := s.pos
  have hp : 0 < log H := by linarith
  have hu := Real.log_le_log (show (0:ℝ) < D by positivity)
    (show (D:ℝ) ≤ H by exact_mod_cast (show D ≤ H by have := s.twice h; omega))
  have ht : (0:ℝ) ≤ log D := Real.log_nonneg (by exact_mod_cast hd)
  have hdens := mul_le_mul_of_nonneg_left s.dense (show 0 ≤ 8*log H by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < log H ^ 2 by positivity)
  calc
    _ = log H ^ degree A := by rw [degree, ← pow_mul, ← pow_add, mul_comm (A+4) 2, add_comm 2]
    _ ≤ _ := hA
    _ ≤ _ := s.count
    _ ≤ 8*log H*(primes D).card := by gcongr
    _ ≤ _ := hdens
    _ = (8*κ)*log H*P.card := by ring
    _ ≤ _ := by rw [sq]; gcongr

theorem trials_range (hl : 1 ≤ log H) :
    (log H)^2 ≤ (trials H:ℝ) ∧ (trials H:ℝ) ≤ 2*log H^2 := by
  refine ⟨Nat.le_ceil _,?_⟩
  unfold trials
  linarith [Nat.ceil_lt_add_one (sq_nonneg (log H)),one_le_pow₀ (n := 2) hl]

theorem Strip.cap_bound (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hl : 1 ≤ log H) (A : ℕ) :
    let M := (stage D H P X δ).messageCap (trials H * log H ^ A)
    1 ≤ M ∧ M ≤ 3*log H^(A+2) := by
  have hp := s.pos
  have hu : 2*(D:ℝ) ≤ H := by exact_mod_cast s.twice h
  have hl' := Real.log_le_log (by positivity) hu
  have h₁ : 1 ≤ (trials H:ℝ) := (one_le_pow₀ hl).trans (trials_range hl).1
  have h₂ : 1 ≤ (D:ℝ) := by exact_mod_cast hp
  have h₃ := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*D)
  dsimp only [stage, Stage.messageCap]
  refine ⟨le_add_of_nonneg_of_le h₃ (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hl)),?_⟩

  have h₄ := mul_le_mul_of_nonneg_right (trials_range hl).2
    (pow_nonneg (show 0 ≤ log H by linarith) A)
  have h₅ := le_self_pow₀ hl (show A+2 ≠ 0 by omega)
  rw [pow_add] at h₅ ⊢
  linarith

theorem Strip.overlap (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    overlapCap (D*H) D ≤ 5 := by
  have hd := s.pos
  have hu := s.twice h
  have hH : 0 < H := by omega
  have h₁ : (D:ℝ) ≤ H := by exact_mod_cast (show D ≤ H by omega)
  unfold overlapCap
  push_cast
  refine add_le_of_le_sub_left ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Strip.info (s : Strip D H P δ κ) (h : 1 ≤ root H) (hl : 1 ≤ log H)
    (hc : (log H ^ (A+4))^2 ≤ (P.card:ℝ)) :
    (stage D H P X δ).infoError ((stage D H P X δ).messageCap
      (trials H * log H ^ A)) ≤ 9 / log H ^ 2 := by
  have hp : 0 < log H := by linarith
  have hpos := lt_of_lt_of_le (by positivity : 0 < (log H ^ (A+4))^2) hc
  have ho := s.overlap h
  have hb : Real.sqrt (overlapCap (D*H) D / P.card) ≤ 3/(log H^(A+4)) := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [div_pow]
    exact (div_le_div_of_nonneg_right ho hpos.le).trans (by gcongr; norm_num)
  let T := stage D H P X δ
  have h₁ := (s.cap_bound (X:=X) h hl A).2
  change T.messageCap _ * Real.sqrt (overlapCap (D*H) D / P.card) + 0 ≤ _
  rw [add_zero]
  refine (mul_le_mul h₁ hb (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show A+4 = A+2+2 by omega,pow_add _ (A+2) 2]
  field_simp
  exact le_of_eq (by ring)

/-- Approximation at a fixed accuracy is needed only for sufficiently
dense subbands at the admissible auxiliary sizes. -/
def SmallApprox (W : Waves) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ κ : ℝ, 0 < κ → ∃ L : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ D : ℕ, log H ^ L ≤ (D:ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
      Approximation W P (D*H) (exp (-z δ))

variable {W : Waves} {t : ℝ}

theorem strip_drift (s : Strip D H P δ κ) (hd : Small δ) (hH : 0 < H) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, (stage D H P X δ).Valid ∧
      (stage D H P X δ).drift * D^2 ≤ t := by
  have hξ : 0 < (2:ℝ) ^ (width δ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (pow_pos hd.pos _))
  have hD := s.pos
  let C := 32 * (↑((stage D H P 0 δ).span):ℝ)
  have hlim := (tendsto_const_nhds (x:=C) (f:=atTop (α:=ℝ))).div_atTop
    (tendsto_id.const_mul_atTop (by positivity : 0 < (D:ℝ)))
  have hh : Tendsto (fun X : ℝ => (stage D H P X δ).drift) atTop (𝓝 0) := hlim
  have hh' := hh.mul_const ((D:ℝ)^2)
  rw [zero_mul] at hh'
  filter_upwards [hh.eventually (gt_mem_nhds hξ), hh'.eventually (gt_mem_nhds ht),
    eventually_gt_atTop 0] with X hx hx' hx₀

  exact ⟨⟨s.prime,s.nonempty,s.pos,hH,hx₀,width_nonneg δ,hd.width_one,
    fun p hp => (s.range p hp).1.le,fun p hp => (s.range p hp).2.le,s.coprime,hx.le⟩,hx'.le⟩

theorem least_trials (hH : 4 ≤ H) (hl : 1 ≤ log H) (hb : 9 ≤ log H * t^2) :
    log (4 * H) ≤ trials H * t^2 ∧ 9 / log H^2 ≤ t^2 := by
  have hl' : 0 < log H := by linarith
  have hx := Real.log_le_log (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ H by exact_mod_cast hH)
  constructor
  · rw [Real.log_mul (by norm_num) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (trials_range hl).1 (sq_nonneg t))
    linarith only [hx,hl',mul_le_mul_of_nonneg_left hb hl'.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hb,hl,mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ log H * t^2)]

theorem strip_budget (s : Strip D H P δ κ) (hd : Small δ)
    (h : 1 ≤ root H) (hH : 4 ≤ H) (hl : 1 ≤ log H)
    (hk : 8*κ ≤ log H) (hA : log H ^ degree A ≤ (D:ℝ))
    (hb : 9 ≤ log H * exp (-z δ)^2)
    (hg : (stage D H P X δ).drift * D^2 ≤ exp (-z δ)) :
    (stage D H P X δ).Budget (z δ) (trials H) (exp (-z δ)) (log H^A) (exp (-z δ)) := by
  have hz : 100 ≤ z δ := by
    unfold z
    linarith [hd.inv_sq_large (by decide : 2 ≤ 100)]
  have hn : 0 < trials H := by
    have ht := lt_of_lt_of_le (zero_lt_one.trans_le hl) (le_self_pow₀ hl (by decide : 2 ≠ 0))
    exact_mod_cast (ht.trans_le (trials_range hl).1)
  have hc := s.card h hA hl hk
  have hh := least_trials hH hl hb
  refine Stage.Budget.of_bounds hz hn (exp_pos _).le le_rfl hh.1
    (s.cap_bound h hl A).1 ((s.info h hl hc).trans hh.2) hg ?_

  have hp := lt_of_lt_of_le (by linarith : 0 < log H) (le_self_pow₀ hl
    (show A+4 ≠ 0 by omega))
  have hc' := lt_of_lt_of_le (by positivity) hc
  have hu := Real.exp_le_one_iff.mpr (show -z δ ≤ 0 by linarith)
  have he := exp_pos (-z δ)
  have h₁ : exp (-z δ)^2 ≤ exp (-z δ) := by
    rw [sq]
    exact mul_le_of_le_one_right he.le hu
  have h₂ : log H ≤ (P.card:ℝ) := by
    exact (le_self_pow₀ hl (show A+4 ≠ 0 by omega)).trans
      ((le_self_pow₀ (one_le_pow₀ hl) (by decide : 2 ≠ 0)).trans hc)
  change (P.card:ℝ)⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hc']
  linarith [mul_le_mul h₂ h₁ (sq_nonneg _) hc'.le]

end Chowla.Wave
end
end

-- Chowla.Waves.Plain
/-! # Unmarked local uniformity at one length -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Ladder

theorem Source.phased (A : Source) : Phased A.system := by
  rintro a ⟨w,hw,rfl⟩ t ht
  exact A.mem_system (Source.Piece.phase hw ht)

variable {W : Waves} {u h H x : ℕ} {b X : ℝ}

theorem peak_envelope (W : Waves) (u h : ℕ) :
    Sliding.Envelope W plain u h (peak W u h) := by
  intro a ha l r hl hr
  let f := cut l r a
  have hf : On u h f := by
    intro n hn
    have hv : l < n ∧ n ≤ r := by
      by_contra! hv
      simp [f,cut] at hn
      omega
    omega
  have he : corr plain a (Ioc l r) = corr plain f (Ico u (u+h)) := by
    unfold corr
    rw [← sum_subset (s₁:=Ioc l r) (s₂:=Ico u (u+h)) (by
      intro n hn
      rw [mem_Ioc] at hn
      rw [mem_Ico]
      omega) (fun n _ hn => by simp [f,cut,show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
    exact sum_congr rfl fun n hn => by simp [f,cut,mem_Ioc.mp hn]
  rw [he]
  refine le_csSup ?_ ⟨f,W.restrict l r ha,hf,rfl⟩
  refine ⟨(h:ℝ),?_⟩
  rintro v ⟨g,hg,-,rfl⟩
  refine (norm_sum_le _ _).trans ?_

  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (by
    simpa [plain] using Law.abs_L n)

theorem sum_peak_nat (hx : 0 < x) (hh : 0 < h) (hm : Ladder.mean W x h ≤ b) :
    ∑ u ∈ Ico x (2*x), peak W u h ≤ (x:ℝ)*h*b := by
  unfold Ladder.mean at hm
  rw [div_le_iff₀ (by positivity),mul_comm b] at hm
  exact hm

theorem sum_peak_real (hx : (h:ℝ) ≤ X) (hh : 0 < h) (hb : 0 ≤ b)
    (hm : ∀ x : ℕ, h ≤ x → Ladder.mean W x h ≤ b) :
    ∑ u ∈ points X (2*X), peak W u h ≤ X*h*(2*b) := by
  let x := ⌈X⌉₊
  have hX : (1:ℝ) ≤ X := by
    exact (show (1:ℝ) ≤ h by exact_mod_cast hh).trans hx
  have hx' : h ≤ x := by exact_mod_cast hx.trans (Nat.le_ceil X)
  have hi : ⌈2*X⌉₊ ≤ 2*x :=
    Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl x) hi)
    (fun i _ _ => peak_nonneg W i h)).trans ?_
  refine (sum_peak_nat (hh.trans_le hx') hh (hm x hx')).trans ?_

  have hu : (x:ℝ) ≤ 2*X := by
    unfold x
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  rw [show X * h * (2*b) = 2*X * h * b by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h)) hb

theorem plain_best (hh : 0 < H) (hb : 0 ≤ b)
    (hm : ∀ x : ℕ, 3*H ≤ x → Ladder.mean W x (3*H) ≤ b) :
    ∀ᶠ Y : ℝ in atTop, best W plain Y H 3 ≤ 768*b := by
  filter_upwards [eventually_ge_atTop (48*(H:ℝ))] with Y hy
  have he : Sliding.Estimate W plain Y (3*H) (2*b) := by
    refine ⟨fun u => peak W u (3*H),fun u => peak_nonneg ..,
      fun u _ => peak_envelope W u (3*H), fun X hx _ => ?_⟩
    exact sum_peak_real (by push_cast; linarith) (by positivity) hb hm
  refine best_le fun a ha hw => (Complex.re_le_norm _).trans ?_
  have h := he.aligned hh (by linarith) (by positivity) hw le_rfl ha
  linarith

def Local (W : Waves) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ D : ℕ, ∀ x h : ℕ, D ≤ h → h ≤ x → Ladder.mean W x h ≤ b

theorem plain_of_local {A : Source} (h : Local A.system) : PlainDecay A := by
  intro ε hε
  obtain ⟨D,hd⟩ := h (ε/768) (by positivity)
  refine ⟨D+1,by omega, ?_⟩
  filter_upwards [plain_best (H := D+1) (by omega) (by positivity : 0 ≤ ε/768)
    (fun x hx => hd x _ (by omega) hx)] with Y hy
  linarith

theorem local_of_ladder {A : Source} {c : ℝ} {N : ℕ} (hc : 0 < c) (hc' : c < 1)
    (he : Early A.system c N) (ht : TerminalSupply A.system c) : Local A.system := by
  intro b hb
  obtain ⟨a,η,C,J,ha,hη,hC,hJ,hl⟩ := ht b hb
  exact Ladder.uniform hc hc' A.phased he hb ha hη hC hJ hl

end Chowla.Wave
end
end

-- Chowla.Minimax.Room
/-! # Fitting the inverse theorem inside the permitted triple-logarithmic scale -/

noncomputable section
noncomputable section
open Filter Real

namespace Chowla.Minimax
open Ladder (triple triple_tendsto)

variable {C H B : ℕ} {a c : ℝ}

/-- Exponential size of the required base interval is automatic in this range. -/
theorem triple_room : ∀ᶠ H : ℕ in atTop, 1 ≤ triple H ∧ exp (triple H) ≤ H := by
  have hlog : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [triple_tendsto.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually_gt_atTop 0] with H ht hh h
  refine ⟨ht,?_⟩
  rw [triple, exp_log (show 0 < log (log H) from h)]
  exact (log_le_self (zero_le_one.trans hh)).trans (log_le_self (Nat.cast_nonneg H))

theorem base_square : ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
    (H:ℝ)^(1/20:ℝ) ≤ log B → H^2 ≤ B := by
  filter_upwards [eventually_gt_atTop 0,
    Ladder.log_smaller 2 (by norm_num) (by norm_num : (0:ℝ) < 1/20)] with H hh h
  intro B hb hlo
  have he : (H:ℝ)^2 ≤ (B:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Nat.cast_ofNat]
    exact h.trans hlo
  exact_mod_cast he

/-- An arbitrary fixed power of the original accuracy parameter fits with
an explicit reduction of the triple-logarithm exponent. -/
theorem power_room (hc : 0 < c) (hca : c * (2*C) ≤ a) :
    ∀ᶠ H : ℕ in atTop, (triple H ^ c + C)^C ≤ triple H ^ a := by
  have ht : Tendsto (fun H : ℕ => triple H ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp triple_tendsto
  filter_upwards [triple_tendsto.eventually_ge_atTop 1,ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop 2] with H hH h₁ h₂
  have h₃ : 0 ≤ triple H := zero_le_one.trans hH
  have hu : triple H ^ c + C ≤ (triple H ^ c)^2 := by
    have hn : 0 ≤ triple H ^ c := by positivity
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hn]
  refine (pow_le_pow_left₀ (by positivity) hu C).trans ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast h₃]
  push_cast
  exact rpow_le_rpow_of_exponent_le hH hca

theorem inverse_room (hC : 2 ≤ C) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t →
      ∀ᶠ H : ℕ in atTop, let q := (triple H ^ c + C)^C; q ≤ triple H ^ a₀ ∧ q ≤ triple H ^ a₁ ∧ exp q ≤ H := by
  let a := min 1 (min a₀ a₁)
  have ha : 0 < a := lt_min zero_lt_one (lt_min ha₀ ha₁)
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨a / (2*C),by positivity,?_⟩
  intro c hpos hu
  have hac : c * (2*C) ≤ a := (le_div_iff₀ (by positivity)).mp hu
  filter_upwards [power_room hpos hac,triple_room] with H hq hh
  have hm {x : ℝ} (hx : a ≤ x) := hq.trans (rpow_le_rpow_of_exponent_le hh.1 hx)
  have ht := hm (show a ≤ 1 from min_le_left _ _)
  rw [rpow_one] at ht
  exact ⟨hm ((min_le_right _ _).trans (min_le_left _ _)),
    hm ((min_le_right _ _).trans (min_le_right _ _)),(exp_le_exp.mpr ht).trans hh.2⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Scales
/-! # Choosing the reference length for the comparison theorem

At fixed accuracy the smaller prime regime uses an auxiliary length
formed from the prime scale alone. At variable accuracy the actual
base length supports the whole enlargement of the product geometry.
-/

noncomputable section
noncomputable section
open Filter Real
namespace Chowla.Minimax
open Ladder (triple triple_tendsto)

variable {H P B C d : ℕ} {q K : ℝ}

def auxLength (P : ℕ) := ⌈(log P)^5⌉₊

lemma rpow_from_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) :
    (x^n)^(1/(n:ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div, mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity),Real.rpow_one]

theorem aux_room (K : ℝ) :
    ∀ᶠ P : ℕ in atTop, K ≤ auxLength P ∧ (auxLength P)^2 ≤ P ∧
      log P ≤ (auxLength P:ℝ)^(1/5:ℝ) ∧ (auxLength P:ℝ)^(1/20:ℝ) ≤ log P := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (isLittleO_log_rpow_rpow_atTop (40:ℝ)
    (by norm_num : (0:ℝ) < 1)).def zero_lt_one
  filter_upwards [ht.eventually_ge_atTop 2, ht.eventually_ge_atTop K,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb] with P hl hK hP
  change 2 ≤ log P at hl
  change K ≤ log P at hK
  have h : 1 ≤ log P := by linarith only [hl]
  have hp : 0 ≤ log P := zero_le_one.trans h
  have hh : log P ^ 5 ≤ auxLength P := Nat.le_ceil _
  have hu : (auxLength P:ℝ) ≤ log P ^ 20 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ log P ^ 5)).le.trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ h (by decide : 6 ≤ 20))
    rw [pow_succ (log P) 5]
    linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg hp 5),one_le_pow₀ (n:=5) h]
  refine ⟨hK.trans ((le_self_pow₀ h (by decide : 5 ≠ 0)).trans hh), ?_, ?_, ?_⟩
  · have h₀ : log P ^ 40 ≤ (P:ℝ) := by
      change ‖log P ^ (40:ℝ)‖ ≤ (1:ℝ) * ‖(P:ℝ) ^ (1:ℝ)‖ at hP
      have hpw : log P ^ (40:ℝ) = log P ^ (40:ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (log P) 40
      rw [Real.rpow_one, hpw, one_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at hP
      exact hP
    have hh' := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
    rw [← pow_mul] at hh'
    exact_mod_cast hh'.trans h₀
  · have hh' := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/5)
    have he : (log P ^ 5) ^ (1/5:ℝ) = log P := by
      simpa only [Nat.cast_ofNat] using rpow_from_pow hp (by decide : 5 ≠ 0)
    exact he.ge.trans hh'
  · refine (Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 1/20)).trans_eq ?_
    simpa only [Nat.cast_ofNat] using rpow_from_pow hp (by decide : 20 ≠ 0)

/-- The small-prime scale condition is implied by the first logarithm. -/
theorem small_room (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P : ℕ, log H ^ 1 ≤ (P:ℝ) → (↑(2*P):ℝ) ≤ (H:ℝ)^(1/100:ℝ) →
      ∃ H₀ : ℕ, H₀^2 ≤ P ∧ H₀ ≤ H ∧
        log P ≤ (H₀:ℝ)^(1/5:ℝ) ∧ (H₀:ℝ)^(1/20:ℝ) ≤ log P ∧ K ≤ H₀ := by
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.1 (aux_room K)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop P₀] with H hH h
  intro P hp hsize
  rw [pow_one] at hp
  obtain ⟨hK,h₂,h₃,h₄⟩ := hP₀ P (Nat.cast_le.mp (h.trans hp))
  have h₁ : (P:ℝ) ≤ H :=
    ((Nat.cast_le.mpr (show P ≤ 2*P by omega)).trans hsize).trans
      (by
        simpa using rpow_le_rpow_of_exponent_le
          (show 1 ≤ (H:ℝ) by exact_mod_cast hH) (by norm_num : (1/100:ℝ) ≤ 1))
  have ph : P ≤ H := by exact_mod_cast h₁
  exact ⟨_,h₂,(show auxLength P ≤ auxLength P ^ 2 by nlinarith).trans (h₂.trans ph),h₃,h₄,hK⟩

/-- The two exponential losses at an admissible polynomial input. -/
theorem exp_room (C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ r : ℝ, r ≤ triple H → exp ((exp r+C)^C) ≤ H := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_exp_div_pow_atTop 2).comp triple_tendsto
  filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 1,
    triple_tendsto.eventually_ge_atTop C,triple_room,hu.eventually_ge_atTop 2]
    with H hH hh hC hw h
  intro r hr
  have hlog : 0 < log H := zero_lt_one.trans (show 1 < log H from hh)
  have hlog' : 0 < log (log H) := log_pos hh
  let t := triple H
  have h₀ : 1 ≤ t := hw.1
  have ht₀ : 0 < t := zero_lt_one.trans_le h₀
  have hct : C * (t+C) ≤ exp t := by
    have h₂ : 2 * t ^ 2 ≤ exp t := (le_div_iff₀ (sq_pos_of_pos ht₀)).mp h
    refine le_trans ?_ h₂
    change (C:ℝ) ≤ t at hC
    have h₁ := mul_le_mul hC (show t+C ≤ t+t by linarith only [hC]) (by positivity) ht₀.le
    linarith only [h₁]
  have he : exp r + C ≤ exp (t+C) := by
    have hd := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr ht₀.le) (Nat.cast_nonneg C)
    rw [exp_add]
    have hrt : exp r ≤ exp t := exp_le_exp.mpr hr
    linarith only [hrt,hd,mul_le_mul_of_nonneg_left (add_one_le_exp C) (exp_pos t).le]
  apply (exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) he C)).trans
  rw [← exp_nat_mul]
  have hl : exp (exp t) = log H := by
    unfold t triple
    rw [exp_log hlog', exp_log hlog]
  exact (exp_le_exp.mpr ((exp_le_exp.mpr hct).trans_eq hl)).trans_eq
    (exp_log (by positivity))

/-- A single decreased exponent works for all current levels and all
permitted test precisions. -/
theorem tower_room (hd : 2 ≤ d) (C : ℕ) (hK : 0 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ H : ℕ in atTop, ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a →
      exp ((exp ((K + 3*q + d)^d) + C)^C) ≤ H := by
  let a := (1:ℝ)/(↑(2*d):ℝ)
  have ha : 0 < a := by
    unfold a
    have : 0 < d := by omega
    positivity
  have ht : Tendsto (fun H : ℕ => triple H ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp triple_tendsto
  refine ⟨a,ha,?_⟩
  filter_upwards [triple_room,exp_room C,ht.eventually_ge_atTop (K+d),
    ht.eventually_ge_atTop 4] with H h₀ h₁ h₂ h₃
  intro q hq hu
  apply h₁
  have hp : 0 ≤ q := by linarith
  have hq' : K + 3*q + d ≤ (triple H ^ a)^2 := by
    have hn : 0 ≤ triple H ^ a := hp.trans hu
    linarith only [h₂,h₃,hu,mul_le_mul_of_nonneg_right h₃ hn]
  refine (pow_le_pow_left₀ (by positivity) hq' d).trans_eq ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast (zero_le_one.trans h₀.1)]
  unfold a
  rw [div_mul_cancel₀ _ (by exact_mod_cast (by omega : 2*d ≠ 0)), rpow_one]

end Chowla.Minimax
end
end

-- Chowla.Minimax.Allowed
/-! # Admissibility of the joint test with one cut

A single order-connected set uses at most three pieces. The two
observables are multiplied after conjugating the test on the base.
-/

noncomputable section
noncomputable section
open scoped Classical ComplexConjugate

namespace Chowla.Minimax

variable {Q N : ℕ} {I : Set ℤ} {X : Type*} {d : X → X → ℝ}

def cell (I : Set ℤ) (n : ℕ) : ℕ :=
  if (n:ℤ) ∈ I then 1 else if ∃ a ∈ I, a ≤ (n:ℤ) then 2 else 0

lemma cell_lt (I : Set ℤ) (n : ℕ) : cell I n < 3 := by
  unfold cell
  split_ifs <;> decide

lemma cell_mem (I : Set ℤ) (n : ℕ) : cell I n = 1 ↔ (n:ℤ) ∈ I := by
  unfold cell
  split_ifs <;> simp_all

lemma cell_mono (hI : I.OrdConnected) : Monotone (cell I) := by
  intro n m hnm
  have h : (n:ℤ) ≤ m := by exact_mod_cast hnm
  unfold cell
  by_cases hn : (n:ℤ) ∈ I
  · rw [ite_eq_left hn,ite_eq_left (show ∃ a ∈ I, a ≤ (m:ℤ) from ⟨_,hn,h⟩)]
    split <;> decide
  rw [ite_eq_right hn]
  by_cases h' : ∃ a ∈ I, a ≤ (n:ℤ)
  · rw [ite_eq_left h']
    obtain ⟨a,ha,han⟩ := h'
    have hm : (m:ℤ) ∉ I := fun hm => hn (hI.out ha hm (Set.mem_Icc.mpr ⟨han,h⟩))
    rw [ite_eq_right hm,ite_eq_left (show ∃ a ∈ I, a ≤ (m:ℤ) from ⟨_,ha,han.trans h⟩)]
  · rw [ite_eq_right h']
    exact Nat.zero_le _

def cellLabel (hQ : 3 ≤ Q) (I : Set ℤ) (n : ℕ) : Fin Q :=
  ⟨cell I n,(cell_lt I n).trans_le hQ⟩

lemma cell_connected (hQ : 3 ≤ Q) (hI : I.OrdConnected) (i : Fin Q) :
    ((cellLabel hQ I) ⁻¹' {i}).OrdConnected := by
  have hm : Monotone (cellLabel hQ I) := fun _ _ h => cell_mono hI h
  exact Set.ordConnected_singleton.preimage_mono hm

/-- A bound for a single factor in a joint observation. -/
structure Regular (d : X → X → ℝ) (K : ℝ) (φ : X → ℂ) : Prop where
  bound : ∀ x, ‖φ x‖ ≤ 1
  lip : ∀ x y, ‖φ x - φ y‖ ≤ K * d x y

variable {K L : ℝ} {φ ψ : X → ℂ} {z : ℂ}

theorem joint_lip (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hz : ‖z‖ = 1) (x y : X) :
    ‖z * ψ x * conj (φ x) - z * ψ y * conj (φ y)‖ ≤ (K+L) * d x y := by
  have hx : ‖z * ψ x‖ ≤ 1 := by rw [norm_mul,hz,one_mul]; exact hψ.bound x
  have hy : ‖conj (φ y)‖ ≤ 1 := by rw [Complex.norm_conj]; exact hφ.bound y
  rw [show z * ψ x * conj (φ x) - z * ψ y * conj (φ y) =
    z * ψ x * conj (φ x - φ y) + (z * (ψ x - ψ y)) * conj (φ y) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (z * ψ x), Complex.norm_conj, norm_mul (z * _), norm_mul z (ψ x - ψ y), hz, one_mul,
    (add_mul)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (hφ.lip x y))
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (hψ.lip x y))

theorem joint_allowed (hd : ∀ x y, 0 ≤ d x y)
    (hφ : Regular d K φ) (hψ : Regular d L ψ)
    (hQ : 3 ≤ Q) (hKL : K+L ≤ Q) (hz : ‖z‖ = 1) (hI : I.OrdConnected) :
    LocalSieve.Allowed N Q d (jointTest φ ψ z I) := by
  refine ⟨?_,1,by decide,by omega,cellLabel hQ I,cell_connected hQ hI,?_⟩
  · intro n hn x
    unfold jointTest
    split
    · rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.bound _)).trans (hψ.bound _)
    · simp
  intro n hn m hm hc _ x y
  have he : cell I n = cell I m := congrArg Fin.val hc
  have hi : (n:ℤ) ∈ I ↔ (m:ℤ) ∈ I := by rw [← cell_mem, ← cell_mem, he]
  unfold jointTest
  rw [hi]
  split
  · exact (joint_lip hφ hψ hz x y).trans
      ((mul_le_mul_of_nonneg_right hKL (hd x y)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _)))
  · rw [sub_self,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) (hd x y))

end Chowla.Minimax
end
end
