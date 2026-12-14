import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldAssembly.Fold.Network
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcTransportGrid.Fold.BoxScales
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition.Fold.Encoding
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition.Fold.PaddedPath
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldSmallMasks.Fold.SmallMasks
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part078BoxMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds
import Conjectures.JoshiAbc.OpenaiAbcTransportNetworkBounds.Fold.NetworkBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

set_option maxRecDepth 8192 in
private def cost (p : Params) (A B : ℝ) : p.Label → ℝ :=
  labelCost (p.q * B * exp A) (p.q * p.X ^ 610)

set_option maxRecDepth 8192 in
private def leak (p : Params) (A : ℝ) : ℝ :=
  2 * exp (-A / (64 * p.s))

private theorem mul_le_pow_succ (x c : ℝ) (hx : 0 ≤ x) (hc : c ≤ x) (n : ℕ) :
    c * x ^ n ≤ x ^ (n + 1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hx n)

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

set_option maxRecDepth 8192 in
private abbrev Path (A B : ℝ) (d : ℕ) : Prop :=
  Routing.Shuttle b.routing (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
    (cost p A B) (leak p A) d

set_option maxRecDepth 8192 in
private theorem leg {d : ℕ}
    (far : r.Path b r.hub r.far d)
    (pad : r.Path b r.hub r.pad d)
    {J : Type} [Fintype J] (hd : d ∣ Fintype.card J)
    (plus : J × b.I → Box p.s r.hub) (he : EvenFibers plus)
    (y : p.Label → ℤ)
    (hy : |(y none : ℝ)| ≤ exp (3 * p.H / p.k))
    (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ)) :
    FamilyTrip P Subtype.val (fun _ j => (plus j).val)
      (fun i j => (plus j).val * central p.s (y i))
      (fun i => p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B)) := by
  
  have hy' : |(y none : ℝ)| ≤ exp (r.far / 2) :=
    hy.trans (exp_le_exp.mpr r.far_half)
  have hf : (p.s : ℝ) ^ 4 ≤ r.far :=
    (pow_le_pow_right₀ p.one_le_s (by decide : 4 ≤ 214)).trans r.far_large
  have hs : 1000 ≤ p.s := by
    exact_mod_cast ((by norm_num : (1000 : ℝ) ≤ 10 ^ 10).trans p.s_lo)
  have hm := boxTheorems.match_central hs hf _ hy'
  have shift := (Routing.Shuttle.of_match b.routing hm).enlarge far.pos far.right
  have path := (far.trans_same shift).trans_same
    (far.symm.leftTranslate (central p.s (y none)))
  
  obtain ⟨x, hx⟩ := EvenFibers.exists_of_dvd (path.left.trans hd)
  have ht (j : J) : Tiny p.X (x j).val :=
    p.tiny_box r.hub_range.2 (x j)
  have middle := b.wrap y small cong ht (path.ride hd hx hx)
  
  have hd' : d ∣ Fintype.card (J × b.I) := by
    rw [Fintype.card_prod]
    exact hd.trans (dvd_mul_right _ _)
  have plain := FoldRide.plain (pad.ride hd' he (b.even.comp EvenFibers.snd))
  simp_rw [← central_comm]
  refine (((FamilyTrip.of_trip plain.forward).trans middle).trans
    ((FamilyTrip.of_trip plain.backward).leftTranslate (fun i => central p.s (y i)))).mono ?_ ?_
  · 
    intro i
    let h := p.σ.zeta * p.height i / (8 * p.σ.n)
    have budget :
        cost p r.hub r.far i ≤ h / 6 ∧
        cost p r.hub r.pad none ≤ h / 6 ∧ connectorCost p i ≤ h / 6 := by
      simpa only [h, cost, connectorCost, labelCost_none, mul_assoc] using r.leg_costs i
    change _ ≤ h
    simp only [Pi.add_apply, Pi.zero_apply]
    linarith only [budget.1, budget.2.1, budget.2.2]
  · 
    let e := exp (-p.σ.kappa * p.σ.B)
    have h : leak p r.hub ≤ e / 7 ∧ exp (-r.far / (16 * p.s)) ≤ e / 7 ∧
        connectorLeak p ≤ e / 7 := by
      simpa only [e, leak, connectorLeak] using r.leg_leaks
    change _ ≤ e
    linarith only [h.1, h.2.1, h.2.2]

set_option maxRecDepth 8192 in
private theorem paths (expand : CanExpand p b.routing) :
    ∃ d : ℕ, log d ≤ p.X ^ 1200 ∧
      r.Path b r.start r.hub d ∧ r.Path b r.hub r.far d ∧ r.Path b r.hub r.pad d := by
  have grow {A B : ℝ} (grid : ∃ j, B = Expansion.level p.s A j)
      (bound : (p.s : ℝ) ^ 56 ≤ A ∧ A ≤ (p.s : ℝ) ^ 220 ∧ B ≤ p.X ^ 1000) :
      ∃ d : ℕ, log d ≤ p.X ^ 1100 ∧ r.Path b A B d := by
    obtain ⟨j, hj⟩ := grid
    exact expand _ _ _ bound.1 bound.2.1 hj bound.2.2
  obtain ⟨d₁, k₁, p₁⟩ := grow r.grid_hub ⟨r.source_range.1, r.source_range.2, r.hub_limit⟩
  obtain ⟨d₂, k₂, p₂⟩ := grow r.grid_far ⟨r.hub_range.1, r.hub_range.2, r.far_limit⟩
  obtain ⟨d₃, k₃, p₃⟩ := grow r.grid_pad ⟨r.hub_range.1, r.hub_range.2,
    r.pad_limit.trans (pow_le_pow_right₀ p.one_le_X (by decide : 101 ≤ 1000))⟩
  have hd := mul_pos (mul_pos p₁.pos p₂.pos) p₃.pos
  refine ⟨d₁ * d₂ * d₃, ?_,
    p₁.enlarge hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    p₂.enlarge hd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    p₃.enlarge hd (dvd_mul_left _ _)⟩
  have h₁ : 0 < (d₁ : ℝ) := Nat.cast_pos.mpr p₁.pos
  have h₂ : 0 < (d₂ : ℝ) := Nat.cast_pos.mpr p₂.pos
  have h₃ : 0 < (d₃ : ℝ) := Nat.cast_pos.mpr p₃.pos
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_pos h₁ h₂).ne' h₃.ne', Real.log_mul h₁.ne' h₂.ne']
  have hX : (3 : ℝ) ≤ p.X :=
    ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans (p.s_le_k.trans p.k_le_X)
  calc
    _ ≤ 3 * p.X ^ 1100 := by linarith only [k₁, k₂, k₃]
    _ ≤ p.X ^ 1101 := mul_le_pow_succ p.X 3 p.X_pos.le hX 1100
    _ ≤ _ := pow_le_pow_right₀ p.one_le_X (by decide)

 
set_option maxRecDepth 8192 in
theorem realize (expand : CanExpand p b.routing)
    (y : p.Label → Fin p.σ.n → ℤ)
    (hy : ∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k))
    (small : ∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) :
    Nonempty (Network p P y) := by
  classical
  obtain ⟨d, k, first, far, pad⟩ := r.paths b expand
  have : NeZero d := ⟨first.pos.ne'⟩
  
  
  have hd : d ∣ Fintype.card (Fin d) := by simp
  have hd' : d ∣ Fintype.card (Fin d × b.I) := by simp
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd')
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd')
  obtain ⟨via, hv⟩ := (FoldRide.plain (first.ride hd' hm hp)).forward
  choose leg good red using fun j =>
    r.leg b far pad hd plus hp (fun i => y i j) (hy j) (fun ℓ => small ℓ j) (fun ℓ => cong ℓ j)
  refine ⟨{
    start := r.start
    hub := r.hub
    D := Fin d × b.I
    size := ?_
    size_minus := ?_
    size_plus := ?_
    minus := minus
    plus := plus
    minus_even := hm
    plus_even := hp
    via := via
    leg i j := leg j i
    via_good := ?_
    leg_good i j := good j i
    leg_cong ℓ j := red j ℓ }⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    have hI : 0 < Fintype.card b.I := Fintype.card_pos
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr first.pos).ne' (Nat.cast_pos.mpr hI).ne']
    have hX : (2 : ℝ) ≤ p.X :=
      ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans p.s_lo).trans (p.s_le_k.trans p.k_le_X)
    have hB := b.log_card.trans (pow_le_pow_right₀ p.one_le_X (by decide : 200 ≤ 1200))
    calc
      _ ≤ 2 * p.X ^ 1200 := by linarith only [k, hB]
      _ ≤ p.X ^ 1201 := mul_le_pow_succ p.X 2 p.X_pos.le hX 1200
      _ ≤ p.H ^ 3 := by
        rw [p.H_eq, ← pow_mul]
        exact pow_le_pow_right₀ p.one_le_X (by decide : 1201 ≤ 1000 * 3)
  · exact r.start_box
  · exact r.hub_box
  · intro i
    refine hv.mono ?_ ?_
    · have bound : cost p r.start r.hub i ≤ p.σ.zeta * p.height i / (8 * p.σ.n) := by
        simpa only [cost] using r.first_cost i
      refine le_trans ?_ bound
      cases i with
      | none => exact le_rfl
      | some ℓ =>
        simp only [cost, labelCost_none, labelCost_some]
        rw [mul_assoc]
        have hHub : r.hub ≤ p.X ^ 220 :=
          r.hub_range.2.trans (pow_le_pow_left₀ p.s_pos.le (p.s_le_k.trans p.k_le_X) 220)
        have hExp : exp r.start ≤ p.X :=
          ((exp_le_exp.mpr (r.source_range.2.trans
            (pow_le_pow_right₀ p.one_le_s (by decide : 220 ≤ 300)))).trans p.k_lo).trans p.k_le_X
        have hProduct : r.hub * exp r.start ≤ p.X ^ 221 := calc
          _ ≤ p.X ^ 220 * p.X :=
            mul_le_mul hHub hExp (exp_pos _).le (pow_nonneg p.X_pos.le 220)
          _ = p.X ^ 221 := (pow_succ p.X 220).symm
        exact mul_le_mul_of_nonneg_left
          (hProduct.trans (pow_le_pow_right₀ p.one_le_X (by decide : 221 ≤ 610)))
          (Nat.cast_nonneg p.q)
    · simpa only [leak] using r.first_leak

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
