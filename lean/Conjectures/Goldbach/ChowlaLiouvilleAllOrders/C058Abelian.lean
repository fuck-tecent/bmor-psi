import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C049Abelian
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C050Lift
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C055Witness
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C057MarkedArithmetic

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Minimax.High
/-! # Quantitative input from the high-order extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract

/-- An arbitrary cost-one pairing of squared signal η²/4 forces Gowers uniformity
norm at least ρ on its first input. -/
def High (W : IntegerWaves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (k : ℕ) (η ρ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W.toWaves P N 1 v →
    ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
      η^2 / 4 ≤ ‖pair B (mixture w v)‖ →
        ρ ≤ finiteSupportGowersNorm k (window N) (padWord B)

variable {N k : ℕ} {W : IntegerWaves} {P : Finset ℕ} {w : P → ℝ} {η ρ τ : ℝ}

/-- Restrict the global tests to the finite block under consideration. -/
def tests (N : ℕ) (Good : (ℤ → ℂ) → Prop) : Set (Block N) :=
  {g | ∃ U, Good U ∧ g = fun i : Fin N => U i.val}

theorem tests_bound {Good : (ℤ → ℂ) → Prop}
    (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1) :
    ∀ x ∈ tests N Good, ∀ i, ‖x i‖ ≤ 1 := by
  rintro x ⟨U,hU,rfl⟩ i
  exact hG _ hU _

theorem High.witness {Good : (ℤ → ℂ) → Prop} (h : High W P N w k η ρ)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window N, ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window N) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window N) f U‖) :
    Witness W.toWaves P N w (tests N Good) η τ := by
  intro v hv B hB hcorr
  obtain ⟨U,hU,hu⟩ := hinv _ (fun x _ => padWord_bound hB x) (h _ hv B hB hcorr)
  exact ⟨_,⟨U,hU,rfl⟩, by rwa [padWord_pair] at hu⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Band
/-! # Finite high-order and inverse-theorem interfaces for Part D

The shorter prime band S is a subset of the full dyadic band. The only
size condition here is H ≥ 2. In particular no special factorization
of H is needed in the small-prime application.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract Law

variable {P H k : ℕ} {S : Finset ℕ} {D η ρ τ : ℝ}
  {W : IntegerWaves} {Good : (ℤ → ℂ) → Prop}

theorem band (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hwit : Witness W.toWaves S (P*H) (reciprocal S) (tests (P*H) Good) η τ)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η := by
  refine calibrated hS hsub (fun p hp => (mem_primes.mp (hsub hp)).2) ?_ W.relative
    (band_weight_cap hsub hD hcount) hD hτ (tests_bound hG) hwit hlift
  intro p hp
  exact (mem_primes.mp (hsub hp)).1.2.le.trans
    ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))

theorem High.approximation (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window (P*H), ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window (P*H)) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window (P*H)) f U‖)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  band hS hsub hH hD hcount hτ hG (h.witness hinv) hlift

theorem High.approximation_of_inverseOn (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : Sieve.InverseOn k (P*H) (ρ/2) τ Good)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  h.approximation hS hsub hH hD hcount hτ hG
    (fun f hf hg => hinv f hf ((half_lt_self hρ).trans_le hg)) hlift

end Chowla.Minimax
end
end

-- Chowla.Witness.High
/-! # High-order detection for the minimax argument -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {P H s : ℕ}

theorem joinOrder_ge_two (hs : 2 ≤ s) : 2 ≤ joinOrder s := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold joinOrder
  omega

/-- Long progression branch with the pairing threshold of minimax. -/
theorem long_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s H δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder s) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_long hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hp hh hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hp hh hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

/-- First-scale branch with the pairing threshold of minimax. -/
theorem short_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s (shortLength (orderOffset s) u) δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder (2^s)) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_short hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hh hp hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hh hp hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

end Chowla.Witness
end
end

-- Chowla.Witness.Stages
/-! # The two branches at every stage H = H₀ Pʲ -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {s : ℕ}

/-- The full-interval order on stage j, for local order s. -/
def stageOrder (s j : ℕ) : ℕ :=
  if j = 0 then joinOrder (2^s) else joinOrder s

theorem stageOrder_ge_two (hs : 2 ≤ s) (j : ℕ) : 2 ≤ stageOrder s j := by
  unfold stageOrder
  split
  · exact joinOrder_ge_two (by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      omega)
  · exact joinOrder_ge_two hs

theorem weaker {W : IntegerWaves} {S : Finset ℕ} {N k : ℕ} {w : S → ℝ} {η ρ ρ' : ℝ}
    (h : High W S N w k η ρ) (hr : ρ' ≤ ρ) : High W S N w k η ρ' :=
  fun v hv B hB hc => hr.trans (h v hv B hB hc)

/-- One bound works at every stage. The row length H is written explicitly
    to allow the use of either factorization in a dependent type. -/
theorem high_stages (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H H₀ j : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      H = H₀ * P^j → 2^(C*(u+1)^2) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      (∀ M, 0 < M → Extract.Direct W s M δ τ) → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨A,hA,hshort⟩ := short_high hs
  obtain ⟨B,_,hlong⟩ := long_high hs
  let C := max A B
  refine ⟨C,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro u P H H₀ j W D δ τ η S w hh hh₀ hp hS hD hw hcap hδ hτ hcost hd he
  have hH₀ : 0 < H₀ := lt_of_lt_of_le (by positivity) hh₀
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hc : 2^(C*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (show u+1 ≤ (u+1)^2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh₀
  rw [sq] at hp
  by_cases hj : j = 0
  · rw [stageOrder, ite_eq_left hj]
    rw [hj,pow_zero,mul_one] at hh
    subst H
    have ha : A*(u+1) ≤ C*(u+1) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hh' : 2^(A*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) ha).trans hc
    have hp' : 2^(A*(u+1)^2)*H₀ ≤ P :=
      (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (le_max_left _ _))).trans hh₀)).trans hp
    exact weaker (hshort hh' hp' hS hD hw hcap hδ hτ hcost
      (hd _ (by unfold shortLength; positivity)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
  · rw [stageOrder, ite_eq_right hj]
    have hb : B*(u+1) ≤ C*(u+1) := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hh' : 2^(B*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) hb).trans hc
    have hp' := hh'.trans ((Nat.le_mul_of_pos_right H₀ hH₀).trans hp)
    have hu : P ≤ P^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right hP (show 1 ≤ j by omega)
    have hH : 2^(B*(u+1))*P ≤ H := (Nat.mul_le_mul hh' hu).trans_eq hh.symm
    exact weaker (hlong hp' hH hS hD hw hcap hδ hτ hcost
      (hd _ (lt_of_lt_of_le (by positivity) hH)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

end Chowla.Witness
end
end

-- Chowla.Witness.Scale
/-! # Exponential calibration of the dyadic witness -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

theorem exp_neg_le_dyadic {u : ℕ} {x : ℝ} (h : (u : ℝ) ≤ x) :
    exp (-x) ≤ (2⁻¹:ℝ)^u := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_inv, mul_neg,
    neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg u)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] :
      Real.log 2 ≤ 1)).trans h

theorem dyadic_le_exp_neg {u : ℕ} {x : ℝ} (h : 2*x ≤ (u : ℝ)) :
    (2⁻¹:ℝ)^u ≤ exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hl : Real.log (2⁻¹:ℝ) ≤ -(1/2:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg u)]

theorem dyadic_le_length {u H : ℕ} {x : ℝ} (hu : (u : ℝ) ≤ x)
    (hh : exp x ≤ H) : 2^u ≤ H := by
  have h : (2:ℝ)^u ≤ H := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (2:ℝ)^u ≤ (exp 1)^u := pow_le_pow_left₀ (by norm_num) he _
      _ = exp u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ exp x := Real.exp_le_exp.mpr hu
      _ ≤ H := hh
  exact_mod_cast h

/-- Express the local precision as an integer number of binary digits. -/
theorem binary_precision (s : ℕ) {c : ℕ} (hc : 2 ≤ c) {p : ℝ} (hp : 0 ≤ p) :
    ∃ u : ℕ, (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      (u:ℝ) + 1 ≤ (2 * (2:ℝ)^s + 4) * (p + c)^c := by
  let x := (p + c)^c
  let n := (2:ℝ)^s
  let u := ⌈2 * (n*x + p)⌉₊
  have h₀ : (1:ℝ) ≤ p + c := by
    have : (2:ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have h₁ : p + c ≤ x := by
    simpa only [pow_one] using pow_le_pow_right₀ h₀ (show 1 ≤ c by omega)
  have hx : 1 ≤ x := h₀.trans h₁
  have hn : 0 < n := by unfold n; positivity
  refine ⟨u, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_pow, Nat.cast_ofNat, mul_neg,
      ← neg_add]
    exact dyadic_le_exp_neg (Nat.le_ceil _)
  · have hu : (u:ℝ) < 2 * (n*x+p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpc : p ≤ x := (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans h₁
    change (u:ℝ) + 1 ≤ (2*n+4)*x
    linarith

/-- One polynomial in the input precision controls the column lengths,
    the sieve cutoff and the final inverse correlation. -/
theorem precision_bound (s A : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ u : ℕ,
      (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      ((A * (u+1)^2 : ℕ) : ℝ) ≤ (p + C)^C := by
  let K : ℕ := A*(2*2^s+4)^2
  let C : ℕ := K+c*2+1
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro p hp
  obtain ⟨u,hu,hub⟩ := binary_precision s hc hp
  refine ⟨u,hu,?_⟩
  have hk : (K : ℝ) ≤ p + C := by
    have h : (K:ℝ) ≤ C := by exact_mod_cast (show K ≤ C by unfold C; omega)
    exact h.trans (le_add_of_nonneg_left hp)
  have hcc : (c:ℝ) ≤ C := by exact_mod_cast (show c ≤ C by unfold C; omega)
  have h₁ : (1:ℝ) ≤ p + C := by
    have : (2:ℝ) ≤ C := by exact_mod_cast hC
    linarith
  calc
    _ = (A:ℝ)*((u:ℝ)+1)^2 := by push_cast; rfl
    _ ≤ (A:ℝ) * ((2*(2:ℝ)^s+4)*(p+c)^c)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hub _) (Nat.cast_nonneg _)
    _ = (K:ℝ)*(p+c)^(c*2) := by unfold K; push_cast; rw [pow_mul]; ring
    _ ≤ (p+C)*(p+C)^(c*2) :=
      mul_le_mul hk (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hcc) _)
        (by positivity) (by positivity)
    _ = (p+C)^(c*2+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold C; omega)

end Chowla.Witness
end
end

-- Chowla.Witness.Eventual
/-! # Detection at fixed precision for sufficiently large scales -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {s : ℕ} {D η κ : ℝ}

theorem exists_precision (s : ℕ) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ u : ℕ, (2⁻¹ : ℝ)^u ≤ κ^(2^s) * (η^2/(16*D)) := by
  obtain ⟨u,h⟩ := exists_pow_lt_of_lt_one (show 0 < κ^(2^s) * (η^2/(16*D)) by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  exact ⟨u,h.le⟩

theorem pairing_budget (η : ℝ) (hD : 0 < D) : 4*D*(η^2/(16*D)) ≤ η^2/4 := by
  exact le_of_eq (by field_simp; ring)

/-- Fixed precision with primes small relative to the long row length. -/
theorem eventual_long (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ P → P^2 ≤ H →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η^2/(16*D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      High W S (P*H) w (joinOrder s) η ρ := by
  obtain ⟨A,_,h⟩ := long_high hs
  obtain ⟨u,hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ)^(A*(u+1)),2^(A*(u+1)),by positivity,by positivity,?_⟩
  intro P H hp hh W hd S hS w hw hcap
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  rw [sq] at hh
  exact h hp ((Nat.mul_le_mul_right P hp).trans hh) hS hD hw hcap (by positivity)
    hκ hu (hd H hH) (pairing_budget η hD)

/-- Fixed precision with primes large relative to the short row length. -/
theorem eventual_short (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ H → H^2 ≤ P →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η^2/(16*D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      High W S (P*H) w (joinOrder (2^s)) η ρ := by
  obtain ⟨A,_,h⟩ := short_high hs
  obtain ⟨u,hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ)^(A*(u+1)),2^(A*(u+1)^2),by positivity,by positivity,?_⟩
  intro P H hh hp W hd S hS w hw hcap
  have hH : 2^(A*(u+1)) ≤ H := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left A (show u+1 ≤ (u+1)^2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh
  rw [sq] at hp
  exact h hH ((Nat.mul_le_mul_right H hh).trans hp) hS hD hw hcap (by positivity)
    hκ hu (hd _ (by unfold shortLength; positivity)) (pairing_budget η hD)

end Chowla.Witness
end
end

-- Chowla.Witness.Family
/-! # Quantitative Gowers detection at all prime-row stages

Only the local direct implication at the chosen precision is required.
The global Gowers order is 2^s − 1 at positive stages, and 2^(2^s) − 1
at stage zero. Both the scale requirement and the inverse detection
threshold are bounded by one exponential of a fixed polynomial.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s c : ℕ}

/-- Quantitative full-interval detection in exponential parameters. -/
theorem high_family (hs : 0 < s) (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {P H H₀ j : ℕ} {W : IntegerWaves} {D η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      0 ≤ p → H = H₀ * P^j → exp ((p+C)^C) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      (∀ M, 0 < M → Extract.Direct W s M (exp (-p)) (exp (-((p+c)^c)))) →
      4*D*exp (-p) ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η (exp (-((p+C)^C))) := by
  obtain ⟨A,_,hstage⟩ := high_stages hs
  obtain ⟨C,hC,hb⟩ := precision_bound s A hc
  refine ⟨C,hC,?_⟩
  intro p P H H₀ j W D η S w hp hh hh₀ hP hS hD hw hcap hd he
  obtain ⟨u,hu,hb'⟩ := hb p hp
  have h₀ := dyadic_le_length hb' hh₀
  have hb₁ : A*(u+1) ≤ A*(u+1)^2 := Nat.mul_le_mul_left _ (by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact weaker (hstage hh h₀ hP hS hD hw hcap (exp_pos _).le (exp_pos _) hu hd he)
    (exp_neg_le_dyadic ((Nat.cast_le.mpr hb₁).trans hb'))

end Chowla.Witness
end
end

-- Chowla.Witness.Parameters
/-! # Scale bookkeeping for the direct and inverse estimates -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {a b c : ℕ}

/-- The precision 5z + c compensates for density exp(2z) and the
    squared signal required by minimax. -/
theorem exp_pairing_budget (c : ℕ) {z : ℝ} (hz : 100 ≤ z) :
    4 * exp (2*z) * exp (-(5*z+c)) ≤ exp (-z)^2 / 4 := by
  have h₁ : (16:ℝ) ≤ exp z := by linarith [add_one_le_exp z]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ = 16 * exp (2*z) * exp (-(5*z+c)) := by ring
    _ ≤ exp z * exp (2*z) * exp (-(5*z+c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) c]

/-- A common exponent absorbs every inverse estimate up to order-bound b. -/
theorem source_scale (c b : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {z : ℝ} {d : ℕ}, 100 ≤ z → 2 ≤ d → d ≤ b →
      let t := (5*z+c+a)^a
      let q := (t+1+d)^d
      2 ≤ t ∧ t ≤ (z+C)^C ∧ 2 ≤ q ∧ q ≤ (z+C)^C := by
  let C := c + a + b + (2*a+1)*b + 10
  refine ⟨C,by unfold C; omega,?_⟩
  intro z d hz hd hdb t q
  have hca : (c:ℝ) + a ≤ C := by exact_mod_cast (show c+a ≤ C by unfold C; omega)
  have hdc : (d:ℝ) ≤ C := by exact_mod_cast (show d ≤ C by unfold C; omega)
  have hx : (6:ℝ) ≤ z+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx' : (1:ℝ) ≤ z+C := by linarith
  have ht : 2 ≤ t := by
    have h : (2:ℝ) ≤ 5*z+c+a := by
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) a]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have ht' : t ≤ (z+C)^(2*a) := by
    rw [pow_mul]
    have h : 5*z+c+a ≤ (z+C)^2 := calc
      _ ≤ 6*(z+C) := by linarith [Nat.cast_nonneg (α := ℝ) C]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)
    have h₀ : 0 ≤ z := by linarith
    exact pow_le_pow_left₀ (by positivity) h _
  have hq : 2 ≤ q := by
    have h : (2:ℝ) ≤ t+1+d := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have hcb : 2*a+1 ≤ (2*a+1)*b := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨ht, ht'.trans (pow_le_pow_right₀ hx' (by unfold C; omega)), hq, ?_⟩
  have h₁ : (1:ℝ) + d ≤ (z+C)^(2*a) :=
    (show (1:ℝ) + d ≤ z+C by linarith).trans (le_self_pow₀ hx' (by omega))
  have h₂ : t + 1 + d ≤ (z+C)^(2*a+1) := calc
    _ ≤ 2 * (z+C)^(2*a) := by linarith
    _ ≤ (z+C) * (z+C)^(2*a) := mul_le_mul_of_nonneg_right
      (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ' _ _).symm
  have h₃ : (2*a+1)*d ≤ C :=
    (Nat.mul_le_mul_left _ hdb).trans (by unfold C; omega)
  refine le_trans (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) h₂ d) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hx' h₃

end Chowla.Witness
end
end

-- Chowla.Abelian.Test
/-! # Scalar polynomial tests on a block

The cutoff, period, and polynomial are attached to a single vertex.
The restriction to two dilates at any pair of offsets is again one
interval test with a product period.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Chowla.Abelian
open Sieve (ePhase ePhase_sub norm_ePhase)

/-- Every integer in a finite interval satisfying an order-convex
predicate belongs to one contiguous portion of the interval. -/
theorem clip (M : ℕ) (F : ℕ → Prop)
    (hc : ∀ x y z : ℕ, x ≤ y → y ≤ z → F x → F z → F y) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ M ∧ ∀ n : ℕ, n ∈ Ico l r ↔ n < M ∧ F n := by
  classical
  let S := (range M).filter F
  have he (n) : n ∈ S ↔ n < M ∧ F n := by simp [S]
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let u := S.max' hn
    have hl := S.min'_mem hn
    have hu := S.max'_mem hn
    have hle : l ≤ u := min'_le _ _ hu
    have hum : u < M := ((he _).mp hu).1
    refine ⟨l,u+1,by omega,by omega,?_⟩
    intro n
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
      exact ⟨by omega,hc l n u h₁ (by omega) ((he _).mp hl).2 ((he _).mp hu).2⟩
    · intro h
      have hh := (he _).mpr h
      exact mem_Ico.mpr ⟨min'_le _ _ hh,Nat.lt_succ_of_le (le_max' _ _ hh)⟩
  · refine ⟨0,0,le_rfl,Nat.zero_le _,fun n => ?_⟩
    rw [← he,not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The affine restriction of a periodic word has the same period. -/
theorem periodic_affine {ψ : ℕ → ℂ} {d : ℕ} (hp : Function.Periodic ψ d) (a q : ℕ) :
    Function.Periodic (fun n => ψ (a+q*n)) d := by
  intro n
  change ψ (a+q*(n+d)) = _
  rw [Nat.mul_add,← Nat.add_assoc]
  exact hp.nsmul q (a+q*n)

theorem periodic_multiple {ψ : ℕ → ℂ} {d m : ℕ} (hp : Function.Periodic ψ d)
    (hd : d ∣ m) : Function.Periodic ψ m := by
  obtain ⟨n,rfl⟩ := hd
  rw [Nat.mul_comm]
  exact hp.nsmul n

theorem degree_affine {k : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ k) (q a : ℝ) :
    (P.comp (C q * X + C a)).natDegree ≤ k := by
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_comp,natDegree_linear hq,mul_one]
  exact hp

/-- A scalar polynomial phase times a bounded periodic weight on an
arbitrary subinterval of the selected block. -/
structure Test (k h z : ℕ) (B : ℝ) (P : ℝ[X]) (f : ℕ → ℂ) : Prop where
  degree : P.natDegree ≤ k
  data : ∃ l r d : ℕ, z ≤ l ∧ l ≤ r ∧ r ≤ z+h ∧ 0 < d ∧ (d:ℝ) ≤ B ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * ePhase (P.eval n) else 0

namespace Test

variable {k h z w : ℕ} {B : ℝ} {P R : ℝ[X]} {f g : ℕ → ℂ}

theorem mono (hf : Test k h z B P f) {B' : ℝ} (hB : B ≤ B') :
    Test k h z B' P f := by
  obtain ⟨l,r,d,hl,hr,ht,hd,hb,he⟩ := hf.data
  exact ⟨hf.degree,l,r,d,hl,hr,ht,hd,hb.trans hB,he⟩

theorem product (hf : Test k h z B P f) (hg : Test k h w B R g) (M a b p q : ℕ) :
    Test k M 0 (B^2) (P.comp (C (q:ℝ) * X + C (a:ℝ)) -
      R.comp (C (p:ℝ)*X + C (b:ℝ)))
      (fun n => if n < M then f (a+q*n) * conj (g (b+p*n)) else 0) := by
  obtain ⟨l,r,d,_,_,_,hd,hB,ψ,hper,hunit,he⟩ := hf.data
  obtain ⟨l',r',d',_,_,_,hd',hB',φ,hper',hunit',he'⟩ := hg.data
  let F (n : ℕ) := a+q*n ∈ Ico l r ∧ b+p*n ∈ Ico l' r'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F,mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨u,v,hu,hv,huv⟩ := clip M F hc
  refine ⟨(natDegree_sub_le _ _).trans (max_le (degree_affine hf.degree _ _)
    (degree_affine hg.degree _ _)),u,v,d*d',Nat.zero_le _,hu,by omega,
    Nat.mul_pos hd hd',?_,fun n => ψ (a+q*n) * conj (φ (b+p*n)),?_,?_,?_⟩
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul hB hB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hB)
  · have h₁ := periodic_multiple (periodic_affine hper a q) (dvd_mul_right d d')
    have h₂ := periodic_multiple (periodic_affine hper' b p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · intro n
    rw [he,he']
    simp only [huv]
    by_cases hn : n < M
    · by_cases h₁ : a+q*n ∈ Ico l r
      · by_cases h₂ : b+p*n ∈ Ico l' r'
        · simp only [F,hn,h₁,h₂,and_self,ite_true,eval_sub,eval_comp,eval_add,
            eval_mul,eval_C,eval_X,ePhase_sub,map_mul,Nat.cast_add,Nat.cast_mul,
            starRingEnd_apply]
          rw [add_comm (a:ℝ),add_comm (b:ℝ)]
          ring
        · simp only [F,hn,h₂,and_false,ite_false,ite_true,map_zero,mul_zero]
      · simp only [F,hn,h₁,false_and,and_false,ite_false,ite_true,zero_mul]
    · simp [hn]

end Test
end Chowla.Abelian
end
end

-- Chowla.Abelian.Phase
/-! # Periodic and smooth factors of real polynomial phases -/

noncomputable section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)

theorem phase_add (x y : ℝ) : ePhase (x+y) = ePhase x * ePhase y := by
  rw [ePhase,AddCircle.coe_add,CircleFourier.character_add]
  rfl

theorem phase_int (n : ℤ) : ePhase (n:ℝ) = 1 := by
  have he : ((n:ℝ):UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr
    ⟨n,by simp [zsmul_eq_mul]⟩
  rw [ePhase,he]
  simp

theorem phase_lip (x y : ℝ) : ‖ePhase x - ePhase y‖ ≤ 8 * |x-y| := by
  have h := CircleFourier.character_lipschitz.dist_le_mul (x:UnitAddCircle) (y:UnitAddCircle)
  rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq,
    CircleFourier.coe_characterLipConstant] at h
  refine h.trans (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num))
  · linarith [Real.pi_lt_four]
  · simpa using round_le (x-y) 0

/-- An integer polynomial divided by b gives a phase of period b. -/
theorem periodic_rational (R : ℤ[X]) {b : ℕ} (hb : 0 < b) :
    Function.Periodic
      (fun n : ℕ => ePhase ((R.map (Int.castRingHom ℝ)).eval (n:ℝ) / b)) b := by
  intro n
  have hd : (b:ℤ) ∣ R.eval ((n:ℤ)+b) - R.eval (n:ℤ) := by
    simpa only [add_sub_cancel_left] using sub_dvd_eval_sub ((n:ℤ)+b) (n:ℤ) R
  obtain ⟨a,ha⟩ := hd
  have he (m : ℕ) : (R.map (Int.castRingHom ℝ)).eval (m:ℝ) = ((R.eval (m:ℤ):ℤ):ℝ) := by
    simp
  have he' : ((R.eval ((n+b:ℕ):ℤ):ℤ):ℝ) / b = ((R.eval (n:ℤ):ℤ):ℝ) / b + a := by
    have h' := congrArg (fun i : ℤ => (i:ℝ)) ha
    push_cast at h' ⊢
    have hp : (b:ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  simp only [he,he',phase_add,phase_int,mul_one]

theorem periodic_monomial (a : ℤ) (k : ℕ) {b : ℕ} (hb : 0 < b) :
    Function.Periodic (fun n : ℕ => ePhase (a / (b:ℝ) * (n:ℝ)^k)) b := by
  have h := periodic_rational (C a*X^k) hb
  simpa only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_mul,eval_C,
    eval_pow,eval_X,Int.coe_castRingHom,div_mul_eq_mul_div] using h

theorem variation_monomial (γ : ℝ) (k N : ℕ) :
    ∑ i ∈ range N, ‖ePhase (γ*((i+1:ℕ):ℝ)^k) - ePhase (γ*(i:ℝ)^k)‖ ≤
      8 * |γ| * (N:ℝ)^k := by
  calc
    _ ≤ ∑ i ∈ range N, 8 * |γ| * (((i+1:ℕ):ℝ)^k - (i:ℝ)^k) := by
      refine sum_le_sum fun i _ => (phase_lip _ _).trans ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.le_succ i)) k)),
        mul_assoc]
    _ = 8 * |γ| * ((N:ℝ)^k - ((0:ℕ):ℝ)^k) := by
      rw [← mul_sum,sum_range_sub (fun i => (i:ℝ)^k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem log_phase (T : ℝ) {n : ℕ} (hn : 0 < n) :
    ePhase (T * Real.log n) = (n:ℂ)^(((2*Real.pi*T:ℝ):ℂ)*Complex.I) := by
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ePhase,CircleFourier.character_coe_exp,Complex.cpow_def_of_ne_zero h₀]
  have hlog : Complex.log (n:ℂ) = ((Real.log n:ℝ):ℂ) := by
    simp
  rw [hlog]
  congr 1
  push_cast
  ring

end Chowla.Abelian
end
end

-- Chowla.Abelian.Local
/-! # From a synchronized polynomial to a logarithmic twist

The rational phase is periodic on all integers. After absorbing the
constant phase, the smooth part is removed by summation by parts with
a freely chosen right endpoint for each vertex.
-/

noncomputable section
noncomputable section
open Finset Polynomial

namespace Chowla.Abelian

open Sieve (ePhase norm_ePhase)
open Lift.Poly (integerPart Local)
open MarkedGraph (score)
open Levels.Band (F mark)

variable {k h z l r b : ℕ} {B M T : ℝ} {P : ℝ[X]} {f : ℕ → ℂ}

def frequency (T : ℝ) := 2 * Real.pi * T

lemma frequency_bound (T : ℝ) : |frequency T| ≤ 8 * |T| := by
  rw [frequency,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma center_mem (h₁ : z ≤ l) (h₂ : l ≤ z+h) :
    |(l:ℝ) - z| ≤ 100*h := by
  have hl : (z:ℝ) ≤ l := by exact_mod_cast h₁
  have hu : (l:ℝ) ≤ (z:ℝ) + h := by exact_mod_cast h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [Nat.cast_nonneg (α := ℝ) h]

lemma variation_local (hh : 0 < h) (hl : z ≤ l) (hr : r ≤ z+h)
    (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg : ∀ u v : ℝ, |u-z| ≤ 100*h → |v-z| ≤ 100*h →
      |g v-g u| ≤ M * |v-u| / (100*h)) :
    ∑ i ∈ range (r-l), ‖ePhase (g (↑(l+(i+1):ℕ))) - ePhase (g (↑(l+i:ℕ)))‖ ≤ 8*M := by
  have hp : 0 < (h:ℝ) := by positivity
  calc
    _ ≤ ∑ _i ∈ range (r-l), 8 * (M/(100*h)) := by
      refine sum_le_sum fun i hi => (phase_lip _ _).trans ?_
      have hi' := mem_range.mp hi
      have hc := hg (l+i:ℕ) (l+(i+1):ℕ) (center_mem (by omega) (by omega))
        (center_mem (by omega) (by omega))
      rw [show (↑(l+(i+1):ℕ):ℝ)-↑(l+i:ℕ) = 1 by push_cast;ring, abs_one,mul_one] at hc
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (↑(r-l:ℕ):ℝ) * (8 * (M/(100*h))) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (100*h:ℝ) * (8 * (M/(100*h))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show r-l ≤ 100*h by omega)
    _ = _ := by field_simp

lemma local_identity (hz : 0 < z) (hn : z ≤ l) (c t : ℝ) (R : ℤ[X]) (g : ℝ → ℝ)
    (he : P.eval (l:ℝ) = c + (integerPart R).eval (l:ℝ) / b +
      t * Real.log ((l:ℝ)/z) + g l) :
    ePhase (P.eval (l:ℝ)) = ePhase (g l) *
      (ePhase (c - t * Real.log z) * ePhase ((integerPart R).eval (l:ℝ) / b)) *
      (l:ℂ)^(((frequency t):ℂ)*Complex.I) := by
  have hl := hz.trans_le hn
  have h : P.eval (l:ℝ) = g l + (c - t * Real.log z) +
      (integerPart R).eval (l:ℝ) / b + t * Real.log l := by
    rw [he,Real.log_div (by positivity) (by positivity)]
    ring
  rw [h,phase_add,phase_add,phase_add,log_phase t hl,frequency]
  ring

/-- The initial interval and its period are both free to depend on the
vertex. Only the frequency of the resulting logarithmic twist is fixed. -/
theorem Test.local_score (hf : Test k h z B P f) (hz : 0 < z) (hh : 0 < h)
    (hb : 0 < b) (hM : 0 ≤ M)
    (hloc : Local P k b z (100*h) T M) (S U : Finset ℕ) (j : ℕ) :
    ∃ (l r d : ℕ) (ψ : ℕ → ℂ), z ≤ l ∧ r ≤ z+h ∧ 0 < d ∧ (d:ℝ) ≤ B*b ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ‖score S U j h z f‖ ≤ (1+8*M) * ‖∑ n ∈ Ico l r,
        (F S (mark U) j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
  obtain ⟨l,r,d,hl,hlr,hr,hd,hdB,φ,hper,hu,he⟩ := hf.data
  obtain ⟨c,R,g,_,hdec,hg⟩ := hloc
  let ψ (n : ℕ) := φ n * (ePhase (c-T * Real.log z) *
    ePhase ((integerPart R).eval (n:ℝ) / b))
  let v (n : ℕ) := ePhase (g n)
  let a (n : ℕ) := (F S (mark U) j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)
  have hs : score S U j h z f = ∑ n ∈ Ico l r, v n * a n := by
    have hcut : score S U j h z f = ∑ n ∈ Ico l r, (F S (mark U) j n : ℂ)*f n := by
      symm
      refine sum_subset (Ico_subset_Ico hl hr) fun n _ hn => ?_
      rw [he,ite_eq_right hn,mul_zero]
    rw [hcut]
    refine sum_congr rfl fun n hn => ?_
    have h₁ := hl.trans (mem_Ico.mp hn).1
    have h₂ := (mem_Ico.mp hn).2.le.trans hr
    have hid := local_identity (P := P) (b := b) hz h₁ c T R g
      (hdec n (center_mem h₁ h₂)).1
    rw [he,ite_eq_left hn,hid]
    unfold v a ψ
    ring
  obtain ⟨r',_,hr',hp⟩ := prefix_interval a v hlr (fun n => (norm_ePhase _).le)
    (variation_local hh hl hr hM g hg)
  rw [← hs] at hp
  refine ⟨l,r',d*b,ψ,hl,hr'.trans hr,Nat.mul_pos hd hb,?_,?_,?_,hp⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hdB (Nat.cast_nonneg _)
  · have h₁ := periodic_multiple hper (dvd_mul_right d b)
    have h₂ := periodic_multiple (periodic_rational R hb) (dvd_mul_left b d)
    intro n
    unfold ψ integerPart
    rw [h₁ n]
    exact congrArg (fun u => φ n * (ePhase (c-T*Real.log z) * u)) (h₂ n)
  · intro n
    simp only [ψ,norm_mul,norm_ePhase,mul_one]
    exact hu n

end Chowla.Abelian

end

/-! # Summing the synchronized local estimates on separated blocks -/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Chowla.Abelian
open MarkedGraph
open Lift (Edges Positions countEdges)
open Lift.Poly (LipschitzConclusion Local)
open Terminal (Scene rate)
open Levels (Word)
open Levels.Band (F mark)

variable {D : Scene} {V : Finset ℕ} {k s b : ℕ} {B M R T : ℝ}
  {P : V → ℝ[X]} {f : V → Word} {E : Edges V}

lemma count_vertices (hp : 0 < D.U.card)
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    {S : Finset V} (he : D.Y*(D.U.card:ℝ)^2/M ≤ countEdges E S S) :
    D.Y/M ≤ S.card := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (D.U.card:ℝ)^2)
  rw [div_mul_eq_mul_div]
  refine he.trans ?_
  rw [Lift.count_rows]
  calc
    _ ≤ ∑ _i ∈ S, (D.U.card:ℝ)^2 :=
      sum_le_sum fun i _ => by exact_mod_cast hpos.labelling.row_le S i
    _ = _ := by simp

lemma blocks_subset {W : Finset ℕ} (hv : Blocks D.X D.h (fun x : V => x.val))
    (hw : W ⊆ V) : Blocks D.X D.h (fun x : W => x.val) := by
  let g : W → V := fun u => ⟨u.val,hw u.property⟩
  refine ⟨fun u => hv.extent (g u),fun u v huv => hv.sep (g u) (g v) ?_⟩
  exact fun he => huv (Subtype.ext (congrArg (fun i : V => i.val) he))

/-- A large common subgraph contradicts the Archimedean estimate once
the single scalar inequality on the loss is satisfied. -/
theorem synchronized_impossible
    (ha : Scale D.X D.h D.Q) (har : D.Archimedean s) (hp : 0 < D.U.card)
    (hv : Blocks D.X D.h (fun x : V => x.val))
    (hf : ∀ i, Test k D.h i.val B (P i) (f i))
    (hlarge : ∀ i, D.Large B i.val (f i))
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hfreq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s)
    (hloss : 100*B*M*(1+8*(M*R)) < rate D.x s)
    (h : LipschitzConclusion E (fun x => position D.h x.val) P D.U k D.Y
      (100*D.h) R M) : False := by
  obtain ⟨S,b,T,he,hb,hbM,hT,hloc⟩ := h
  let W := S.image fun i => i.val
  have hsub : W ⊆ V := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact i.property
  have hc : D.Y/M ≤ W.card := by
    rw [show W.card = S.card from card_image_of_injective S Subtype.val_injective]
    exact count_vertices hp hpos he
  have hperiod : B*M ≤ rate D.x s := by
    have h₁ := one_le_mul_of_one_le_of_one_le hM hR
    nlinarith only [hloss, h₁, one_le_mul_of_one_le_of_one_le hB hM,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B*M by positivity)]
  have hdata : ∀ u ∈ W, ∃ (l r d : ℕ) (ψ : ℕ → ℂ),
      u ≤ l ∧ r ≤ u+D.h ∧ 0 < d ∧ (d:ℝ) ≤ rate D.x s ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      (D.h:ℝ) ≤ B*(1+8*(M*R)) * ‖∑ n ∈ Ico l r,
        (F D.S (mark D.U) D.j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hz := ha.xpos.trans_le (hv.extent i).1
    have hl : Local (P i) k b i.val (100*D.h) T (M*R) := by
      have h' := hloc i hi
      have h₁ : 0 < (D.h:ℝ) := ha.hpos
      change Local (P i) k b ((100*D.h:ℝ)*position D.h i.val) (100*D.h) T (M*R) at h'
      rw [position,mul_div_cancel₀ _ (by positivity : (100:ℝ)*D.h ≠ 0)] at h'
      exact h'
    obtain ⟨l,r,d,ψ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
      (hf i).local_score hz ha.pos hb (by positivity) hl D.S D.U D.j
    refine ⟨l,r,d,ψ,h₁,h₂,h₃,(h₄.trans
      (mul_le_mul_of_nonneg_left hbM (by positivity))).trans hperiod,h₅,h₆,?_⟩
    rw [mul_assoc]
    exact (hlarge i).corr.trans (mul_le_mul_of_nonneg_left h₇ (by positivity))
  choose! l r q ψ h₁ h₂ h₃ h₄ h₅ h₆ h₇ using hdata
  have ht := (frequency_bound T).trans ((mul_le_mul_of_nonneg_left hT
    (by norm_num : (0:ℝ) ≤ 8)).trans hfreq)
  have hu := har W (blocks_subset (D := D) hv hsub) (frequency T) ht l r q ψ
    (fun u hu => ⟨h₁ u hu,h₂ u hu⟩) (fun u hu => ⟨h₃ u hu,h₄ u hu⟩) h₅ h₆
  have hl := sum_le_sum h₇
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hn : 0 < (D.h:ℝ) := ha.hpos
  have hX : 0 < (D.X:ℝ) := by exact_mod_cast ha.xpos
  have hend : (D.X:ℝ)/(100*M) ≤ B*(1+8*(M*R))*(D.X/rate D.x s) := by
    calc
      _ = D.Y/M*(D.h:ℝ) := by rw [Scene.Y,height,position];field_simp
      _ ≤ W.card*(D.h:ℝ) := mul_le_mul_of_nonneg_right hc hn.le
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (Terminal.rate_pos ..)] at hend
  linarith only [mul_lt_mul_of_pos_left hloss hX,hend]

end Chowla.Abelian
end
end

-- Chowla.MarkedGraph.Piece
/-! # Arithmetic replacement for two periodically weighted interval words -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open OAI.Erdos3 Real Chowla.MarkedArithmetic

/-- A periodic factor and a cut are stored independently of the orbit. -/
def Piece (R : ℝ) (u : ℤ → ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ l r m : ℕ, 0 < m ∧ (m:ℝ) ≤ R ∧ ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧
    (∀ n, ‖ψ n‖ ≤ 1) ∧ ∀ n, f n = if n ∈ Ico l r then ψ n * u n else 0

private lemma periodic_val {ψ : ℕ → ℂ} {m : ℕ} [NeZero m] (h : Function.Periodic ψ m)
    (n : ℕ) : ψ (n:ZMod m).val = ψ n := by
  rw [ZMod.val_natCast]
  have hs := h.nat_mul (n/m) (n % m)
  change ψ (n % m + (n/m)*m) = ψ (n % m) at hs
  rw [Nat.mul_comm (n/m),Nat.mod_add_div] at hs
  exact hs.symm

variable {R p B : ℝ} {d c M a b x : ℕ} {u v : ℤ → ℂ} {f g : ℕ → ℂ}

/-- The full word paired against a label (a,b), viewed from the
start of a sliding interval x. The conjugation here accounts for the
convention used by the cyclic correlation. -/
def productWord (u v : ℤ → ℂ) (a b x : ℕ) (n : ℤ) : ℂ :=
  star (u (b*n + (b*x:ℕ))) * v (a*n + (a*x:ℕ))

theorem Piece.allowed (hf : Piece R u f) (hg : Piece R v g)
    (hw : Direct.CyclicWitness d c p (productWord u v a b x))
    (hunit : ∀ n, ‖productWord u v a b x n‖ ≤ 1) (hr : R^2 ≤ exp B) (M : ℕ) :
    AllowedOn d c M p B x (pair f g a b) := by
  obtain ⟨l,r,m,hm,hR,ψ,hper,hbound,he⟩ := hf
  obtain ⟨l',r',m',hm',hR',φ,hper',hbound',he'⟩ := hg
  let S (i : ℕ) := b*x + b*i ∈ Ico l r ∧ a*x+a*i ∈ Ico l' r'
  have hc (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hi : S i) (hk : S k) : S j := by
    have h₁ := Nat.mul_le_mul_left a hij
    have h₂ := Nat.mul_le_mul_left a hjk
    have h₃ := Nat.mul_le_mul_left b hij
    have h₄ := Nat.mul_le_mul_left b hjk
    simp only [S,mem_Ico] at hi hk ⊢
    omega
  obtain ⟨l₀,r₀,hl,hr₀,hcut⟩ := Abelian.clip M S hc
  let ψ₀ (n : ℕ) := star (ψ (b*x+b*n)) * φ (a*x+a*n)
  have hp : Function.Periodic ψ₀ (m*m') := by
    have h₁ := Abelian.periodic_multiple (Abelian.periodic_affine hper (b*x) b)
      (dvd_mul_right m m')
    have h₂ := Abelian.periodic_multiple (Abelian.periodic_affine hper' (a*x) a)
      (dvd_mul_left m' m)
    exact fun n => congrArg₂ (· * ·) (congrArg star (h₁ n)) (h₂ n)
  have hψ (i : ℕ) : ‖ψ₀ i‖ ≤ 1 := by
    unfold ψ₀
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound _)).trans (hbound' _)
  let _ : NeZero (m*m') := ⟨(Nat.mul_pos hm hm').ne'⟩
  let w (z : ZMod (m*m')) := ψ₀ z.val
  have hsum : (∑ z, ‖w z‖) ≤ exp B := by
    refine (sum_le_sum (fun z _ => hψ z.val)).trans ?_
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_mul]
    exact (mul_le_mul hR hR' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hR)).trans
      (by rwa [← sq])
  let u₀ (n : ℤ) := productWord u v a b x n * finiteIndicator (Ico (l₀:ℤ) r₀) n *
    w (n:ZMod (m*m'))
  refine ⟨u₀,⟨productWord u v a b x,hw,hunit,m*m',inferInstance,w,fun z => hψ z.val,
    hsum,l₀,r₀,hl,hr₀,rfl⟩,?_⟩
  intro i hi
  have hi' : (i:ℤ) ∈ Ico (l₀:ℤ) r₀ ↔ S i := by
    rw [show ((i:ℤ) ∈ Ico (l₀:ℤ) r₀) ↔ i ∈ Ico l₀ r₀ by simp,
      hcut,and_iff_right (mem_range.mp hi)]
  have hw' : w (↑(i:ℤ)) = ψ₀ i := by
    rw [Int.cast_natCast]
    exact periodic_val hp i
  unfold u₀
  rw [hw',pair,he,he',Nat.mul_add b,Nat.mul_add a]
  simp only [finiteIndicator,hi',S,productWord,ψ₀,Int.natCast_add,Int.natCast_mul,
    (add_comm) ((b:ℤ)*(i:ℤ)),add_comm ((a:ℤ)*(i:ℤ)),starRingEnd_apply]
  split_ifs <;> simp_all only [star_zero,star_mul,star_star,mul_zero,zero_mul,mul_one,
    and_self,not_true_eq_false,not_false_eq_true,false_and,and_false]
  ring

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Abelian
/-! # Abelian terminal graphs -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Sieve
open Polynomial (natDegree_sub_le eval_sub eval_comp eval_add eval_mul eval_C eval_X)
open scoped Polynomial

private def phase (P : ℝ[X]) (n : ℤ) : ℂ := ePhase (P.eval n)

private theorem polynomial_piece {P : ℝ[X]} {f : Word} {d h z : ℕ} {T : ℝ}
    (hf : Abelian.Test d h z T P f) :
    Piece T (phase P) f := by
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := hf.data
  exact ⟨l,r,m,hm,hb,ψ,hper,hunit,fun i => by simpa [phase] using he i⟩

private theorem product_poly {P G : ℝ[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hg : G.natDegree ≤ d) (q p x : ℕ) :
    ∃ F : ℝ[X], F.natDegree ≤ d ∧ productWord (phase P) (phase G) p q x = phase F := by
  let L (a : ℕ) : ℝ[X] := Polynomial.C (a:ℝ)*Polynomial.X + Polynomial.C ((a*x:ℕ):ℝ)
  refine ⟨G.comp (L p) - P.comp (L q), (natDegree_sub_le _ _).trans
    (max_le (Abelian.degree_affine hg _ _) (Abelian.degree_affine hp _ _)),?_⟩
  funext n
  simp only [phase,productWord,L,eval_sub,eval_comp,eval_add,eval_mul,eval_C,eval_X,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,ePhase_sub]
  rw [mul_comm]

theorem abelian_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k t : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, ∃ F, Abelian.Test d D.h i.val (rate D.x t) F (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) := by
  obtain ⟨c,_,hpoly⟩ := exists_cyclic_poly d hd
  let l := max (k+3) (t+1)
  filter_upwards [graph ha hb hB hC j d c k l hd hk (le_max_left _ _),
    log_rad_tendsto.eventually_ge_atTop 2] with D hgraph hr
  intro V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  obtain ⟨P,hP⟩ := hmodel i
  obtain ⟨G,hG⟩ := hmodel n
  obtain ⟨F,hF,hprod⟩ := product_poly hP.degree hG.degree b a x
  have hr' : 1 ≤ log (R D.x) := by linarith only [hr]
  apply (polynomial_piece hP).allowed (polynomial_piece hG)
  · rw [hprod]
    exact hpoly _ (pow_nonneg (zero_le_one.trans hr') _) _ hF
  · rw [hprod]
    exact fun n => (norm_ePhase _).le
  · exact (rate_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (rate_mono hr' (le_max_right _ _))

end Chowla.Terminal
end
end

-- Chowla.Freeze.Progression
/-! # Retention of complex correlation along a short progression

The residue classes modulo the fixed step are split into comparable
subprogressions. The last fragment is merged in each residue class.
-/

noncomputable section

noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Freeze

variable {N m L : ℕ} {f g : ℕ → ℂ} {δ ε : ℝ}

private theorem sum_partition {α : Type} [AddCommMonoid α]
    (P : FiniteProgressionPartition N) (u : ℕ → α) :
    ∑ j ∈ range N, u j =
      ∑ i : P.Label, ∑ j ∈ range (P.length i), u (P.start i + P.step i * j) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp P.equiv, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => u (P.start i + P.step i * j))]
  simp only [P.equiv_val]

private theorem norm_card (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ = (n:ℝ) * ‖𝔼 i ∈ range n, f i‖ := by
  rw [← card_mul_expect, norm_mul, card_range, Complex.norm_natCast]

theorem progression (hm : 0 < m) (hL : 0 < L) (hfit : m*L ≤ N)
    (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, L ≤ n ∧ n < 2*L ∧ a + m*(n-1) < N ∧
      δ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖ := by
  obtain ⟨P,hstep,hlen⟩ :=
    FiniteProgressionPartition.exists_comparable_residue_partition N m L hm hL hfit
  have hN := (Nat.mul_pos hm hL).trans_le hfit
  have he : ∑ i : P.Label, (P.length i:ℝ) = N := by
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_partition P (fun _ => (1:ℝ))).symm
  have : Nonempty P.Label := ⟨(P.equiv.symm ⟨0,hN⟩).1⟩
  by_contra! hno
  have hlt : ‖∑ j ∈ range N, f j‖ < (N:ℝ)*δ := by
    rw [sum_partition P f, ← he,sum_mul]
    refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ?_))
    have hpos := hL.trans_le (hlen i).1
    have hpt := P.point_lt i (show P.length i-1 < P.length i by omega)
    rw [hstep i] at hpt ⊢
    rw [norm_card (fun j => f (P.start i + m*j))]
    exact mul_lt_mul_of_pos_left (hno (P.start i) (P.length i) (hlen i).1 (hlen i).2 hpt)
      (Nat.cast_pos.mpr hpos)
  rw [norm_card] at hlt
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N))) hlt

theorem retain (hN : 0 < N) (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖)
    (hg : ∀ j < N, ‖f j - g j‖ ≤ ε) :
    δ - ε ≤ ‖𝔼 j ∈ range N, g j‖ := by
  have he : ‖𝔼 j ∈ range N, f j‖ - ‖𝔼 j ∈ range N, g j‖ ≤ ε := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le ⟨0,mem_range.mpr hN⟩ (fun i hi => hg _ (mem_range.mp hi)))
  linarith only [hf, he]

end Chowla.Freeze
end
end

-- Chowla.Freeze.Cell
/-! # Freezing a slowly varying approximation on one residue class -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Freeze
variable {N m a n : ℕ} {H R V : ℝ} {f g : ℕ → ℂ}

structure Cell (N m : ℕ) (H R V : ℝ) (f : ℕ → ℂ) (a n : ℕ) : Prop where
  pos : 0 < n
  long : H / V ≤ n
  last : a + m*(n-1) < N
  width : ∀ j < n, (m:ℝ)*j ≤ N * (1/(2*R^2))
  signal : R⁻¹ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖

lemma Cell.lt (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    a + m*j < N :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left m (show j ≤ n-1 by omega)) a).trans_lt h.last

lemma Cell.start (h : Cell N m H R V f a n) : a < N :=
  (Nat.le_add_right _ _).trans_lt h.last

lemma Cell.distance (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    |((a+m*j:ℕ):ℝ)-a| ≤ N * (1/(2*R^2)) := by
  rw [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact h.width j hj

lemma Cell.retain (h : Cell N m H R V f a n) (hR : 1 ≤ R) (hV : 2*R ≤ V)
    (hfg : ∀ j < n, ‖f (a + m*j) - g j‖ ≤ R * (1/(2*R^2))) :
    V⁻¹ ≤ ‖𝔼 j ∈ range n, g j‖ := by
  have hr := zero_lt_one.trans_le hR
  refine le_trans ?_ (Freeze.retain h.pos h.signal hfg)
  rw [← one_div V]
  refine (one_div_le_one_div_of_le (by positivity) hV).trans_eq ?_
  field_simp
  ring

lemma big (hR : 1 ≤ R) (hV : 8*R^4 ≤ V) : 2*R ≤ V := by
  have hr : R ≤ R^4 := le_self_pow₀ hR (by decide)
  linarith

theorem exists_cell (hm : 0 < m) (hmb : (m:ℝ) ≤ R) (hR : 1 ≤ R)
    (hV : 8*R^4 ≤ V) (hH : V ≤ H) (hN : H ≤ N*R)
    (hf : R⁻¹ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, Cell N m H R V f a n := by
  have hr := zero_lt_one.trans_le hR
  have hv := lt_of_lt_of_le (by positivity : 0 < 8*R^4) hV
  have hh := hv.trans_le hH
  let L := ⌈H / V⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL' : (L:ℝ) ≤ 2*(H / V) := by
    have h1 := (one_le_div hv).mpr hH
    have h2 : (L:ℝ) < H / V + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1,h2]
  have hw : (m:ℝ) * (2*L) ≤ N * (1/(2*R^2)) := by
    calc
      _ ≤ R * (2*(2*(H/V))) :=
        mul_le_mul hmb (mul_le_mul_of_nonneg_left hL' (by norm_num)) (by positivity) hr.le
      _ ≤ R * (2*(2*((N*R)/(8*R^4)))) := by
        gcongr
      _ = _ := by field_simp; ring
  have hfit : m*L ≤ N := by
    have h1 : 1/(2*R^2) ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [one_le_pow₀ hR (n := 2)])
    have h2 := hw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) h1)
    exact_mod_cast (show (m:ℝ)*L ≤ N from (mul_le_mul_of_nonneg_left
      (show (L:ℝ) ≤ 2*L by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)).trans h2)
  obtain ⟨a,n,hn,hn',hl,hs⟩ := progression hm hL hfit hf
  refine ⟨a,n,hL.trans_le hn,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn),hl,?_,hs⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2*L by exact_mod_cast (hj.trans hn').le)
    (Nat.cast_nonneg m)).trans hw

end Chowla.Freeze
end
end

-- Chowla.Freeze.Comap
/-! # Quantitatively bounded bases for inverse images

In the source and layer bases the preimage is the kernel of the
concatenated matrix, projected to its first coordinates. The projection
is an isomorphism, so its height estimate costs no further determinant.
-/

noncomputable section

noncomputable section
open Module OAI.Erdos3
open scoped Matrix Classical

namespace Chowla.Freeze
variable {ι κ τ L M : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

private def firstEquiv (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) :
    LinearMap.ker (F.coprod V.subtype) ≃ₗ[ℚ] V.comap F where
  toFun x := ⟨x.val.1, by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    change F x.val.1 ∈ V
    rw [eq_neg_of_add_eq_zero_left hx]
    exact V.neg_mem x.val.2.property⟩
  invFun x := ⟨(x.val,⟨-F x.val,V.neg_mem x.property⟩), by
    apply LinearMap.mem_ker.mpr
    exact add_neg_cancel _⟩
  left_inv x := by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right hx).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_kernel (b : Basis ι ℚ M) (e : Basis κ ℚ L) (T : M →ₗ[ℚ] L)
    {H : ℕ} (hH : 1 ≤ H) (hT : ∀ i j, RationalHeightLE (e.repr (T (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H:ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (LinearMap.ker T))) ℚ (LinearMap.ker T), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs):ℝ) ≤ Real.exp ((p+2)^7) ∧
      (((b.repr (c j : M) i).den):ℝ) ≤ Real.exp ((p+2)^7) := by
  let A := LinearMap.toMatrix b e T
  have he : LinearMap.ker A.mulVecLin = (LinearMap.ker T).comap b.equivFun.symm.toLinearMap := by
    ext x
    have hx : A *ᵥ x = e.equivFun (T (b.equivFun.symm x)) := by
      simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
        LinearMap.toMatrix_mulVec_repr b e T (b.equivFun.symm x)
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hx]
    exact e.equivFun.map_eq_zero_iff
  let E := (LinearEquiv.ofEq _ _ he).trans (b.equivFun.symm.ofSubmodule' (LinearMap.ker T))
  obtain ⟨c,hc⟩ := exists_rational_kernel_basis_exp_height A hH
    (by simpa only [A,LinearMap.toMatrix_apply] using hT) hp hd hHp
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv : b.repr (E (c (σ.symm j)) : M) i = (c (σ.symm j) : ι → ℚ) i := by
    change b.repr (b.equivFun.symm (c (σ.symm j) : ι → ℚ)) i = _
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [Basis.reindex_apply,Basis.map_apply,hv]
  exact hc _ _

theorem exists_comap_basis (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) (b : Basis ι ℚ M)
    (e : Basis κ ℚ L) (a : Basis τ ℚ V)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (F (b j)) i) H)
    (ha : ∀ i j, RationalHeightLE (e.repr (a j : L) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H:ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (V.comap F))) ℚ (V.comap F), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs):ℝ) ≤ Real.exp ((p+2)^7) ∧
      (((b.repr (c j : M) i).den):ℝ) ≤ Real.exp ((p+2)^7) := by
  have hT : ∀ i j, RationalHeightLE
      (e.repr (F.coprod V.subtype ((b.prod a) j)) i) H := by
    intro i j
    change RationalHeightLE (e.repr (F ((b.prod a) j).1 + (((b.prod a) j).2 : L)) i) H
    cases j with
    | inl j =>
      rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero]
      exact hb _ _
    | inr j =>
      rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,map_zero,zero_add]
      exact ha _ _
  obtain ⟨c,hc⟩ := exists_kernel (b.prod a) e (F.coprod V.subtype) hH hT hp hd hHp
  let E := firstEquiv F V
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv := hc (σ.symm j) (.inl i)
  rw [Basis.prod_repr_inl] at hv
  simp only [Basis.reindex_apply,Basis.map_apply]
  exact hv

end Chowla.Freeze
end
end
