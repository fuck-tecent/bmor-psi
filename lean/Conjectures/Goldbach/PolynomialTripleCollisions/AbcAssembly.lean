import Conjectures.Goldbach.PolynomialTripleCollisions.AbcCost
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcDecoder
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcDual
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcExpansion
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcObstruction
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcPolar
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcPrice
import Conjectures.Goldbach.PolynomialTripleCollisions.AbcTransport
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationMatrix

/- Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
SPDX-License-Identifier: Apache-2.0
Original paths and changes follow. See LICENSE for the full license. -/

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Plan.lean
Modified for version 4.36, ordinary sections and explicit proofs. The record parameters specialize to the original expressions. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

variable {σ : Scale}

structure PlanData (seed : Seed σ) {L : Type} (H : L → ℝ) (beginValue hubFloor : ℝ) where
  A : Fin σ.n → seed.Axis → ℤ
  signs : ∀ j x, |A j x| = 1
  moments : Polar.Moments A

  start : ℝ

  hub : ℝ

  far : L → ℝ
  start_eq : start = beginValue
  hub_grid : ∃ t : ℕ, hub = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * start
  hub_lo : hubFloor ≤ hub
  hub_hi : hub ≤ 2 * hubFloor
  far_grid (i) : ∃ t : ℕ, far i = (1 + 1 / (8 * (seed.s : ℝ))) ^ t * hub
  far_lo (i) : 10 * (H i / seed.k) ≤ far i
  far_hi (i) : far i ≤ 20 * (H i / seed.k)

set_option maxRecDepth 8192 in
abbrev Plan (seed : Seed σ) := PlanData seed seed.H (100 * σ.S ^ 196) (σ.S ^ 214)

set_option maxRecDepth 8192 in
def Plan.y {seed : Seed σ} (r : Plan seed) (i : Fin σ.N) (j : Fin σ.n) : ℤ :=
  ∑ x, r.A j x * seed.z i x

structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ 2 * σ.gamma * σ.n * q

end OAI.NumberTheory.ABC.Assembly
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Setup.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC

open Real Filter

variable {σ : Scale}

namespace Seed

variable (seed : Seed σ)

set_option maxRecDepth 8192 in
theorem two_le_s : 2 ≤ seed.s := le_trans (by norm_num) seed.s_lo

set_option maxRecDepth 8192 in
theorem s_pos : 0 < seed.s := lt_of_lt_of_le (by decide) seed.two_le_s

instance : NeZero seed.s := ⟨seed.s_pos.ne'⟩

set_option maxRecDepth 8192 in
theorem pow_le_k : σ.S ^ 225 ≤ seed.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans seed.k_lo)

set_option maxRecDepth 8192 in
theorem one_le_k : 1 ≤ seed.k := (one_le_pow₀ σ.S_gt_one.le).trans seed.pow_le_k

set_option maxRecDepth 8192 in
theorem k_pos : 0 < seed.k := zero_lt_one.trans_le seed.one_le_k

set_option maxRecDepth 8192 in
theorem k_le_div (i) : seed.k ≤ seed.H i / seed.k := by
  rw [le_div_iff₀ seed.k_pos, ← pow_two]
  exact seed.H_ge_sq i

set_option maxRecDepth 8192 in
theorem one_le_H (i) : 1 ≤ seed.H i := (one_le_pow₀ seed.one_le_k).trans (seed.H_ge_sq i)

set_option maxRecDepth 8192 in
theorem H_pos (i) : 0 < seed.H i := zero_lt_one.trans_le (seed.one_le_H i)

end Seed

namespace Assembly

set_option maxRecDepth 8192 in
theorem exists_grid_scale {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

set_option maxRecDepth 8192 in
theorem plan_exists (signs : Polar.SignsStatement) (seed : Seed σ) : Nonempty (Plan seed) := by
  obtain ⟨A, hs, hm⟩ :=
    signs seed.Q seed.two_le_Q seed.power_two seed.Axis σ.n seed.card_le_Q seed.n_mult
  have hs' : (1:ℝ) ≤ seed.s := by exact_mod_cast seed.s_pos
  have S := σ.S_pos
  obtain ⟨hub, grid_hub, lo, hi⟩ := exists_grid_scale (u := 100 * σ.S ^ 196) (x := σ.S ^ 214)
    hs' (by positivity) (σ.mul_power_le (by norm_num) (by decide))
  have lower (i) : hub ≤ 10 * (seed.H i / seed.k) := by
    calc
      _ ≤ 2 * σ.S ^ 214 := hi
      _ ≤ 10 * (seed.H i / seed.k) := by
        gcongr
        · norm_num
        · exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 214 ≤ 225)).trans
            (seed.pow_le_k.trans (seed.k_le_div i))
  choose far grid_far lo' hi' using
    fun i => exists_grid_scale hs' (lt_of_lt_of_le (by positivity) lo) (lower i)
  refine ⟨⟨A,hs,hm,_,hub,far,rfl,grid_hub,lo,hi,grid_far,lo',fun i => ?_⟩⟩
  calc
    _ ≤ _ := hi' i
    _ = _ := by ring

set_option maxRecDepth 8192 in
private theorem rounded (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      ∃ q : ℕ, L ≤ q ∧ q ≤ T ^ 2 ∧ c * q ≤ T ∧ (T : ℝ) ≤ 2 * c * q := by
  have hu : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun T : ℕ => (T : ℝ) / (2*c)) atTop atTop :=
    hu.atTop_div_const (by positivity)
  filter_upwards [hv.eventually (eventually_ge_atTop (L : ℝ)),
    hv.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (1 / c))] with T hL h1 hc'
  set x := (T : ℝ) / (2*c)
  have h : (⌈x⌉₊ : ℝ) ≤ (T : ℝ) / c := by
    calc
      _ ≤ x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ x + x := by gcongr
      _ = _ := by dsimp [x]; field_simp; ring
  refine ⟨⌈x⌉₊, ?_, ?_, by rwa [mul_comm, ← le_div_iff₀ hc], ?_⟩
  · exact_mod_cast hL.trans (Nat.le_ceil x)
  · have hh : (T : ℝ) / c ≤ T ^ 2 := by
      rw [div_eq_mul_one_div, pow_two]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    exact_mod_cast h.trans hh
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil x)

set_option maxRecDepth 8192 in
theorem eventually_fit (σ : Scale) {p : ℕ → Prop} (h : ∀ᶠ q in atTop, p q) :
    ∀ᶠ T in atTop, ∃ q, Fits σ T q ∧ p q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  filter_upwards [rounded (σ.gamma * σ.n) (mul_pos σ.gamma_pos (Nat.cast_pos.mpr σ.n_pos))
    L] with T hT
  obtain ⟨q,hq,hle,hlo,hhi⟩ := hT
  rw [← mul_assoc 2 σ.gamma] at hhi
  exact ⟨q, ⟨(hL q hq).1, hle, hlo, hhi⟩, (hL q hq).2⟩

end Assembly
end OAI.NumberTheory.ABC
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Estimates.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC

open Real

variable {σ : Scale}

namespace Scale

set_option maxRecDepth 8192 in
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))

set_option maxRecDepth 8192 in
theorem inv_a (σ : Scale) : 1 / σ.a = σ.S ^ 7 := by
  simp [a]

end Scale

namespace Assembly.Plan

variable {seed : Seed σ} (r : Plan seed)

set_option maxRecDepth 8192 in
theorem start_le_hub : r.start ≤ r.hub := by
  rw [r.start_eq]
  exact (σ.mul_power_le (by norm_num) (by decide)).trans r.hub_lo

set_option maxRecDepth 8192 in
theorem start_pos : 0 < r.start := by
  rw [r.start_eq]
  exact mul_pos (by norm_num) (pow_pos σ.S_pos _)

set_option maxRecDepth 8192 in
theorem hub_pos : 0 < r.hub := r.start_pos.trans_le r.start_le_hub

set_option maxRecDepth 8192 in
theorem hub_le_far (i) : r.hub ≤ r.far i := by
  obtain ⟨t,h⟩ := r.far_grid i
  rw [h]
  apply le_mul_of_one_le_left r.hub_pos.le
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

set_option maxRecDepth 8192 in
theorem far_pos (i) : 0 < r.far i := r.hub_pos.trans_le (r.hub_le_far i)

set_option maxRecDepth 8192 in
theorem threshold : (σ.S ^ 7)^8 ≤ r.start := by
  rw [r.start_eq, ← pow_mul]
  exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 7*8 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg σ.S_pos.le _) (by norm_num))

set_option maxRecDepth 8192 in
theorem threshold' : (seed.s : ℝ) ^ 4 ≤ r.start := by
  apply le_trans _ r.threshold
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) seed.s_hi 4).trans
    (pow_le_pow_right₀ σ.S_gt_one.le (by decide))

set_option maxRecDepth 8192 in
theorem budget_start : 4 * (seed.s : ℝ)^3 * r.start ≤ σ.B := by
  have h := σ.S_pos
  rw [r.start_eq]
  calc
    _ ≤ 4 * σ.S^3 * (100 * σ.S^196) := by gcongr; exact seed.s_hi
    _ = 400 * σ.S^199 := by ring
    _ ≤ σ.S^200 := σ.mul_power_le (by norm_num) (by decide)

set_option maxRecDepth 8192 in
theorem budget_hub : 4 * (seed.s : ℝ)^3 * r.hub ≤ σ.cmask * σ.B := by
  have h := σ.S_pos
  have h' := r.hub_pos
  calc
    _ ≤ 4 * σ.S^3 * (2 * σ.S^214) := by
      gcongr
      · exact seed.s_hi
      · exact r.hub_hi
    _ = 8 * σ.S^217 := by ring
    _ ≤ σ.S^220 := σ.mul_power_le (by norm_num) (by decide)
    _ = σ.S^20 * σ.S^200 := by ring

set_option maxRecDepth 8192 in
theorem y_small (i j) : |(r.y i j : ℝ)| ≤ exp (r.far i / 2) := by
  have cardinal : (Fintype.card seed.Axis : ℝ) ≤ exp (seed.H i / seed.k) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos), le_div_iff₀ seed.k_pos, mul_comm]
    exact seed.H_ge_log i
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(r.A j x : ℝ) * seed.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : seed.Axis, exp (2 * seed.H i / seed.k) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, r.signs, Int.cast_one, one_mul]
      exact seed.small i x
    _ = (Fintype.card seed.Axis : ℝ) * exp (2 * seed.H i / seed.k) := by simp
    _ ≤ exp (seed.H i / seed.k) * exp (2 * seed.H i / seed.k) :=
      mul_le_mul_of_nonneg_right cardinal (exp_pos _).le
    _ ≤ exp (r.far i / 2) := by
      rw [← exp_add, exp_le_exp, mul_div_assoc]
      linarith [r.far_lo i, r.far_pos i]

set_option maxRecDepth 8192 in
theorem leak_start :
    exp (-r.start / (64 * seed.s)) ≤ exp (-σ.lam * σ.B) := by
  have hs : 0 < (seed.s : ℝ) := Nat.cast_pos.mpr seed.s_pos
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), r.start_eq]
  have h := σ.S_pos
  calc
    _ ≤ σ.lam * σ.B * (64 * σ.S) := by
      have := σ.lam_pos
      have := σ.B_pos
      gcongr
      exact seed.s_hi
    _ = 64 * σ.S ^ 196 := by unfold Scale.lam Scale.B; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 8192 in
theorem leak_after (i) :
    exp (-r.hub / (64 * seed.s)) + exp (-r.far i / (16 * seed.s)) +
      exp (-r.hub / (64 * seed.s)) ≤ exp (-σ.kappa * σ.B) := by
  have hs : 0 < (seed.s : ℝ) := Nat.cast_pos.mpr seed.s_pos
  have hhub := r.hub_pos
  have hfar := r.far_pos i
  calc
    _ ≤ 3 * exp (-r.hub / (64 * seed.s)) := by
      have h : exp (-r.far i / (16 * seed.s)) ≤ exp (-r.hub / (64 * seed.s)) := by
        rw [neg_div, neg_div, exp_le_exp, neg_le_neg_iff]
        gcongr
        · exact r.hub_le_far i
        · norm_num
      linarith
    _ ≤ exp 2 * exp (-r.hub / (64 * seed.s)) := by
      gcongr
      exact le_trans (by norm_num) (add_one_le_exp 2)
    _ ≤ exp (-σ.kappa * σ.B) := by
      rw [← exp_add, exp_le_exp, neg_div, neg_mul]
      have h : 2 + σ.kappa * σ.B ≤ r.hub / (64 * seed.s) := by
        have S := σ.S_pos
        rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B, ← pow_add]
        calc
          _ ≤ 3 * σ.S ^ 211 * (64 * σ.S) := by
            gcongr
            · change 2 + σ.S ^ 211 ≤ _
              linarith only [one_le_pow₀ (n := 211) σ.S_gt_one.le]
            · exact seed.s_hi
          _ = 192 * σ.S ^ 212 := by ring
          _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
          _ ≤ _ := r.hub_lo
      linarith

set_option maxRecDepth 8192 in
private theorem travel_price :
    60 * exp r.hub / seed.k ≤ σ.zeta * σ.gamma / 4 := by
  have hS := σ.S_pos
  have h : (240 * σ.S ^ 4) * exp r.hub ≤ seed.k := by
    calc
      _ ≤ exp (σ.S ^ 214) * exp (2 * σ.S ^ 214) := by
        gcongr
        · calc
            _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
            _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
        · exact r.hub_hi
      _ = exp (3 * σ.S ^ 214) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (σ.S ^ 225) := exp_le_exp.mpr (σ.mul_power_le (by norm_num) (by decide))
      _ ≤ _ := seed.k_lo
  rw [div_le_iff₀ seed.k_pos]
  calc
    _ = σ.zeta * σ.gamma / 4 * ((240 * σ.S ^ 4) * exp r.hub) := by
      unfold Scale.zeta Scale.gamma
      field_simp; ring
    _ ≤ _ := by
      have := σ.zeta_pos
      have := σ.gamma_pos
      gcongr

set_option maxRecDepth 8192 in
theorem height {T q : ℕ} (f : Fits σ T q) (i) :
    let a := (q : ℝ) * r.hub * exp r.start
    let b := (q : ℝ) * r.far i * exp r.hub
    (b + 0 + b) + a ≤ σ.zeta * (T * seed.H i) / (4 * σ.n) := by
  intro a b
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hH := seed.H_pos i
  have hn : 0 < (σ.n : ℝ) := Nat.cast_pos.mpr σ.n_pos
  calc
    _ ≤ 3 * b := by
      have h : a ≤ b := by
        have := r.far_pos i
        unfold a b
        gcongr
        · exact r.hub_le_far i
        · exact r.start_le_hub
      linarith
    _ ≤ 3 * (q * (20 * (seed.H i / seed.k)) * exp r.hub) := by
      unfold b
      gcongr
      exact r.far_hi i
    _ = 60 * exp r.hub / seed.k * (q * seed.H i) := by ring
    _ ≤ σ.zeta * σ.gamma / 4 * (q * seed.H i) :=
      mul_le_mul_of_nonneg_right r.travel_price (by positivity)
    _ = σ.zeta * ((σ.gamma * σ.n * q) * seed.H i) / (4 * σ.n) := by field_simp
    _ ≤ _ := by
      have := σ.zeta_pos
      gcongr
      exact f.lo

end Assembly.Plan
end OAI.NumberTheory.ABC
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Spec.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Assembly

set_option maxRecDepth 8192 in
def Spec : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    seed.GivesProbes K → ∀ h₀ : ℝ, ∃ d : Cost.Data K σ, (∀ i, d.Wins i) ∧ d.Tall h₀ ∧ d.Decodable

end OAI.NumberTheory.ABC.Assembly
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Decode.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Assembly
open Decoder Real Filter

variable {σ : Scale} {s T q : ℕ}

set_option maxRecDepth 8192 in
private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8192 in
private theorem radius (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (s : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (s : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le

set_option maxRecDepth 8192 in
theorem masked_decode (polar : Polar.PolarStatement) [NeZero s]
    (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q)
    {X : Type} [Fintype X] {A : Fin σ.n → X → ℤ}
    (mom : Polar.Moments A)
    (P : PacketSys (G s ℤ))
    (robust : ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
    {M : Type} (mask : M → G s ℤ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
      {L Alt Row Col : Type} [Fintype Row] [DecidableEq Col]
      (z : L → X → ℤ)
      {probe : L → Alt → Matrix Row Col (ZMod p)} {first : Alt},
      (∀ target, HasCert (fun i x => (z i x : Witt.W p s (ZMod p))) probe first target
          (σ.Cstar * T * (p : ℝ) ^ (s - 1)) (σ.rho * T * (p : ℝ) ^ (s - 1))) →
      HasDecode σ.beta probe first (P p).π
        (fun i j m => (P p).F (mask m * central s (∑ x, A j x * z i x))) := by
  filter_upwards [polar mom (NeZero.pos s) f.two_le_q] with p hp
  intro inst _ _ _ _ _ _ _ _ _ cert target m
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  exact robust p pol cert (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
    σ.beta_pos.le
    (mul_le_mul_of_nonneg_right (radius hs f) (by positivity))
    target (mask ∘ m)

set_option maxRecDepth 8192 in
theorem packet_aspect [NeZero s] (hs : (s : ℝ) ≤ σ.S)
    {p : ℕ} [Fact p.Prime] {P : Packet (G s ℤ) p}
    (strong : P.Strong σ.a q) :
    log (Fintype.card P.V) ≤ σ.S^5 + log (Fintype.card P.B) := by
  have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS := σ.S_pos
  have ha := σ.a_pos
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have bound : log (8 * (s : ℝ)^2 / σ.a) ≤ σ.S^2 := by
    calc
      _ ≤ log (σ.S^10) := by
        apply log_le_log (by positivity)
        rw [div_eq_mul_one_div, σ.inv_a]
        calc
          _ ≤ 8 * σ.S^2 * σ.S^7 := by gcongr
          _ = 8 * σ.S^9 := by ring
          _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
      _ = 10 * log σ.S := by rw [log_pow]; norm_num
      _ ≤ 10 * σ.S^1 := by rw [pow_one]; linarith [log_le_sub_one_of_pos hS]
      _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
  apply le_trans (log_le_log hV strong.dim)
  rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
  gcongr
  calc
    _ ≤ (s : ℝ)^3 * σ.S^2 := by
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ σ.S^3 * σ.S^2 := by gcongr
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem packet_size {P : PacketSys (G s ℤ)} (strong : P.Strong σ.a q) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e := by
  use (s + 1) * s^3
  filter_upwards [eventually_ge_atTop (4 * s^2 * q + 1)] with p hp
  intro inst
  apply (strong p).pop.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p s]
  calc
    _ ≤ (4 * s^2 * q + 1) * p^s := by
      rw [add_mul, one_mul]
      gcongr
      exact one_le_pow₀ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hp

end OAI.NumberTheory.ABC.Assembly
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Network.lean
Modified for version 4.36, ordinary sections and explicit proofs. The record parameters specialize to the original expressions. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

open Decoder Transport Real

variable {σ : Scale} {seed : Seed σ}

structure NetworkData (r : Plan seed) (q : ℕ) (P : PacketSys (G seed.s ℤ))
    {L : Type} (far : L → ℝ) (y : L → Fin σ.n → ℤ) (priceA priceB : ℝ) where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  minus : D → Box seed.s r.start
  plus : D → Box seed.s r.hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : L → Fin σ.n → Matrix D D ℤ
  via_good : Good P (fun x => (minus x).val) (fun x => (plus x).val) via
    (q * r.hub * exp r.start) priceA
  leg_good : ∀ i j,
    let c := q * far i * exp r.hub
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central seed.s (y i j))
      (leg i j) (c + 0 + c) priceB

set_option maxRecDepth 8192 in
abbrev Network (r : Plan seed) (q : ℕ) (P : PacketSys (G seed.s ℤ)) :=
  NetworkData r q P r.far r.y (exp (-σ.lam * σ.B)) (exp (-σ.kappa * σ.B))

instance Network.finInst {r : Plan seed} {q : ℕ} {P : PacketSys (G seed.s ℤ)}
    (d : Network r q P) : Fintype d.D := d.fin
instance Network.decInst {r : Plan seed} {q : ℕ} {P : PacketSys (G seed.s ℤ)}
    (d : Network r q P) : DecidableEq d.D := d.dec
instance Network.nonemptyInst {r : Plan seed} {q : ℕ} {P : PacketSys (G seed.s ℤ)}
    (d : Network r q P) : Nonempty d.D := d.nonempty

open Filter

set_option maxRecDepth 8192 in
def NetworksExist : Prop :=
  ∀ {σ : Scale} {seed : Seed σ} (r : Plan seed),
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ n : Network r q P, Fintype.card n.D ≤ q ^ e

end OAI.NumberTheory.ABC.Assembly
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/NetworkProof.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Assembly

open Decoder Transport Real Filter

variable {σ : Scale} {seed : Seed σ}

set_option maxRecDepth 8192 in
private abbrev Between (P : PacketSys (G seed.s ℤ)) (q : ℕ) (L L' : ℝ) (D : ℕ) : Prop :=
  Shuttle P (fun g : Box seed.s L => g.val) (fun g : Box seed.s L' => g.val)
    (q * L' * exp L) (exp (-L / (64 * seed.s))) D

set_option maxRecDepth 8192 in
private theorem simultaneous (expansion : Expansion.Spec)
    {ι : Type} [Fintype ι] (L L' : ι → ℝ) (lo : ∀ i, (σ.S ^ 7) ^ 8 ≤ L i)
    (grid : ∀ i, ∃ t : ℕ, L' i = (1 + 1 / (8 * seed.s)) ^ t * L i) :
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ D ≤ q ^ e, ∀ i, Between P q (L i) (L' i) D := by
  have hs : (seed.s : ℝ) ≤ σ.S ^ 7 :=
    seed.s_hi.trans (le_self_pow₀ σ.S_gt_one.le (by decide))
  choose t ht using grid
  choose e he using fun i => expansion seed.s_lo σ.a_pos σ.a_le
    hs σ.inv_a.le (lo i) (t i) (ht i)
  refine ⟨∑ i, e i, ?_⟩
  filter_upwards [eventually_all.mpr he] with q hq P hp
  choose d le sh using fun i => hq i P hp
  refine ⟨∏ i, d i, ?_, ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => le i
  · intro i
    exact (sh i).enlarge (Finset.prod_pos fun j _ => (sh j).pos)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

section

variable (box : BoxTheorems) (r : Plan seed) {P : PacketSys (G seed.s ℤ)} {q D : ℕ}

include box

set_option maxRecDepth 8192 in
private theorem legShuttle (i : Fin σ.N) (j : Fin σ.n)
    (outward : Between P q r.hub (r.far i) D) :
    let c := q * r.far i * exp r.hub
    Shuttle P (fun g : Box seed.s r.hub => g.val)
      (fun g : Box seed.s r.hub => g.val * central seed.s (r.y i j))
      (c + 0 + c) (exp (-σ.kappa * σ.B)) D := by
  have hs : 1000 ≤ seed.s := le_trans (by decide) seed.s_lo
  have hf := (r.threshold'.trans r.start_le_hub).trans (r.hub_le_far i)
  have hm := box.match_central hs hf (r.y i j) (r.y_small i j)
  have there := (Shuttle.of_match P hm).enlarge outward.pos outward.right
  have back := outward.symm.leftTranslate (central seed.s (r.y i j))
  intro c
  simp_rw [← central_comm]
  exact ((outward.trans_same there).trans_same back).mono le_rfl (r.leak_after i)

set_option maxRecDepth 8192 in
private theorem realize (first : Between P q r.start r.hub D)
    (far : ∀ i, Between P q r.hub (r.far i) D) :
    ∃ n : Network r q P, Fintype.card n.D = D := by
  have : NeZero D := ⟨first.pos.ne'⟩
  have hd : D ∣ Fintype.card (Fin D) := by simp
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd)
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd)
  obtain ⟨via, hv⟩ := ((first.mono le_rfl r.leak_start).ride hd hm hp).forward
  choose leg hl using fun i j =>
    ((legShuttle box r i j (far i)).ride hd hp hp).forward
  exact ⟨{
      D := Fin D
      minus := minus
      plus := plus
      minus_even := hm
      plus_even := hp
      via := via
      leg := leg
      via_good := hv
      leg_good := hl }, Fintype.card_fin D⟩

end

set_option maxRecDepth 8192 in
theorem networksExist (box : BoxTheorems) (expansion : Expansion.Spec) :
    NetworksExist := by
  intro σ seed r

  let L (i : Option (Fin σ.N)) := i.elim r.start fun _ => r.hub
  let L' (i : Option (Fin σ.N)) := i.elim r.hub r.far
  obtain ⟨e, he⟩ := simultaneous (seed := seed) expansion L L'
    (by
      rintro (_ | i)
      · exact r.threshold
      · exact r.threshold.trans r.start_le_hub)
    (by
      rintro (_ | i)
      · exact r.hub_grid
      · exact r.far_grid i)
  refine ⟨e, ?_⟩
  filter_upwards [he] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P hp
  obtain ⟨n, hn⟩ := realize box r (sh none) (fun i => sh (some i))
  exact ⟨n, hn.le.trans le⟩

end OAI.NumberTheory.ABC.Assembly
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Split.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

open Decoder Transport Cost Filter Real
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

namespace Network

variable {σ : Scale} {seed : Seed σ} {r : Plan seed} {q : ℕ}
    {P : PacketSys (G seed.s ℤ)} (net : Network r q P)

set_option maxRecDepth 8192 in
def R (i : Fin σ.N) (j : Fin σ.n) : Matrix net.D net.D ℤ :=
  net.leg i j * net.via

set_option maxRecDepth 8192 in
theorem det_ne (i j) : (net.R i j).det ≠ 0 := by
  rw [R, Matrix.det_mul]
  exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne

set_option maxRecDepth 8192 in
theorem small {T : ℕ} (f : Fits σ T q) (i j y x) :
    |(net.R i j y x : ℝ)| ≤ exp (σ.zeta * (T * seed.H i) / (4 * σ.n)) :=
  (((net.leg_good i j).row.mul net.via_good.row).mono (r.height f i)).entry_le y x

end Network

set_option maxRecDepth 8192 in
theorem split_of_composition {σ : Scale} {M D I : Type}
    [Monoid M] [Fintype D] [Finite I]
    {P : PacketSys M}
    {x y : D → M} {z : I → Fin σ.n → D → M}
    {via : Matrix D D ℤ} {leg : I → Fin σ.n → Matrix D D ℤ}
    {h : ℝ} {h' : I → Fin σ.n → ℝ}
    (via_good : Good P x y via h (exp (-σ.lam * σ.B)))
    (leg_good : ∀ i j, Good P y (z i j) (leg i j) (h' i j) (exp (-σ.kappa * σ.B))) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ x)
          ((P p).F ∘ z i j)
          (red p (leg i j * via))) := by
  filter_upwards [via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (leg_good i j).eventually_leaks] with p hv hl
  intro inst j
  let mid := (P p).F ∘ y
  let δ := discrepancy ((P p).F ∘ x) mid (red p via)
  let δ' (i : I) := discrepancy mid
    ((P p).F ∘ z i j)
    (red p (leg i j))
  let L (i : I) := red p (leg i j) ⊗ₖ (1 : Matrix (P p).V (P p).V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (red p via ⊗ₖ (1 : Matrix (P p).B (P p).B (ZMod p)))),
    ?_, ?_, ?_⟩
  · intro i
    simp only [red_mul]
    exact discrepancy_mul _ mid _ _ _
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left (@hv inst) _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (hl i j) _

set_option maxRecDepth 8192 in
theorem Network.split {σ : Scale} {seed : Seed σ} {r : Plan seed} {q : ℕ}
    {P : PacketSys (G seed.s ℤ)} (net : Network r q P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => (net.minus x).val))
          ((P p).F ∘ (fun x => (net.plus x).val * central seed.s (r.y i j)))
          (red p (net.R i j))) :=
  split_of_composition net.via_good net.leg_good

end OAI.NumberTheory.ABC.Assembly
end
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Assemble.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

open Filter NumberField Decoder Transport
open Real (log log_pow log_nonneg log_le_log isLittleO_log_id_atTop)

variable {σ : Scale} {K : Type} [Field K] [NumberField K]

section Height

open Asymptotics

set_option maxRecDepth 8192 in
private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1:ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)

set_option maxRecDepth 8192 in
private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

set_option maxRecDepth 8192 in
private theorem tall (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : Cost.Data K σ,
      Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
      Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD

end Height

variable {seed : Seed σ} {r : Plan seed} {T q : ℕ} {P : PacketSys (G seed.s ℤ)}

section

open Classical in

set_option maxRecDepth 8192 in
private def data (box : BoxTheorems) (net : Network r q P)
    (f : Fits σ T q) (d : ProbeData K σ) (hd : ∀ i, d.h i = T * seed.H i) :
    Cost.Data K σ where
  toLooseProbeData := d.toLooseProbeData
  D := net.D
  Minus := Box seed.s r.start
  Plus := Box seed.s r.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := (box.log_card (by have := seed.s_lo; omega) r.threshold').trans r.budget_start
  size_plus := (box.log_card (by have := seed.s_lo; omega)
    (r.threshold'.trans r.start_le_hub)).trans r.budget_hub
  R := net.R
  det_ne := net.det_ne
  small i j y x := by
    rw [hd]
    exact net.small f i j y x

variable (box : BoxTheorems) (net : Network r q P)
    (f : Fits σ T q) (d : ProbeData K σ) (hd : ∀ i, d.h i = T * seed.H i)

set_option maxRecDepth 8192 in
private theorem decodable (polar : Polar.PolarStatement)
    (strong : P.Strong σ.a q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
      seed.Certified T d red) :
    (data box net f d hd).Decodable := by
  obtain ⟨e, size⟩ := packet_size strong
  have decode := masked_decode polar seed.s_hi f r.moments P robust (Box.val (L := r.hub))
  refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
  rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : (data box net f d hd).Residue p := {
    red
    V := (P p).V
    B := (P p).B
    aspect := packet_aspect seed.s_hi (strong p)
    π := (P p).π
    Fminus := fun m => (P p).F (Box.val m)
    Fplus := fun i j m => (P p).F (Box.val m * central seed.s (r.y i j))
    proj_minus := fun _ => (P p).left_inv _
    proj_plus := fun _ _ _ => (P p).left_inv _
    split := split
    decode := dec seed.z cert }
  exact ⟨inst, witness, sz⟩

end

set_option maxRecDepth 8192 in
theorem assemble
    (signs : Polar.SignsStatement) (polar : Polar.PolarStatement)
    (decoder : Decoder.Spec) (box : BoxTheorems) (networks : NetworksExist) :
    Spec := by
  intro σ seed K _ _ probes h₀
  obtain ⟨r⟩ := plan_exists signs seed
  obtain ⟨v, nets⟩ := networks r
  have packets := (eventually_ge_atTop (seed.s ^ 3)).mono
    (decoder seed.s seed.two_le_s σ.a σ.a_pos σ.a_le)
  have joint := eventually_fit σ (packets.and nets)
  obtain ⟨u, probes⟩ := probes
  obtain ⟨T, ⟨d, hd, hr, hc, certs⟩, ⟨q, f, ⟨P, strong, robust⟩, make⟩, high⟩ :=
    (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2*v)))).exists
  obtain ⟨net, sz⟩ := make P strong
  let built := data box net f d hd
  refine ⟨built, d.wins, high built hr hc ?_ ?_, decodable box net f d hd polar strong robust certs⟩
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left f.q_le v)
  · intro i
    change (T : ℝ) ≤ d.h i
    rw [hd]
    exact le_mul_of_one_le_right (by positivity) (seed.one_le_H i)

set_option maxRecDepth 8192 in
theorem obstruct (assembly : Spec) (no_transport : Cost.NoTransport) :
    FiniteObstruction := by
  intro σ seed K _ _ probes
  obtain ⟨h₀,h⟩ := no_transport σ
  obtain ⟨d, wins, height, dec⟩ := assembly σ seed K probes h₀
  exact h K d wins height dec

end OAI.NumberTheory.ABC.Assembly
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/Assembly/Reduction.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
section

namespace OAI.NumberTheory.ABC.Assembly

open Transport

set_option maxRecDepth 8192 in
theorem assembly : Spec :=
  assemble Polar.signs Polar.polar Decoder.decoder boxTheorems
    (networksExist boxTheorems Expansion.proved)

set_option maxRecDepth 8192 in
theorem reduction : Cost.NoTransport → FiniteObstruction :=
  obstruct assembly

end OAI.NumberTheory.ABC.Assembly
end
end

/- OpenAI, lean/OAI/NumberTheory/ABC/FiniteObstruction.lean
Modified for version 4.36, ordinary sections and explicit proofs. -/
section
namespace OAI.NumberTheory.ABC

theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport

end OAI.NumberTheory.ABC
end
