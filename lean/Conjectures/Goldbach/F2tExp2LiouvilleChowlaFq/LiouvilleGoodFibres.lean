import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleStrongSplits
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleLargeParams

open Polynomial Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS Char2Chowla.Part27b2D
open Char2Chowla.Part29a Char2Chowla.Part29b Char2Chowla.Part29c1 Char2Chowla.Part29d

namespace LiouvilleStrongSplits
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The same exceptional rows and columns work for all short tuples. The cutoff may
vary with `n`. The cross-gcd threshold is the second prime cutoff. -/
structure GoodSplits {L N m : ℕ} (h : Fin L → K[X])
    {g : Fin N → K[X]} (p : Exp2LargeMParams K g m) (D : K[X]) : Prop where
  oddRow : ∀ (F : MonicDegK K m), ¬ isBadRowOddK h m p.j₁ p.j₁ p.hstar p.D₀1 F.1 →
    ∃ S S₀ : AdmissibleSplitK h F.1 (m+1) p.j₁, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧
      splitVdCRhsK S ≤ vdcPowConst (2*L) L L / (m:ℝ)^(2*L+2)
  evenRow : ∀ (F : Polynomial.degreeLT K m), ¬ isBadRowEvenK h m p.κ₀ p.j₁ p.j₁ p.hstar p.D₀1 F.1 →
    ∃ (c : Kˣ) (k : ℕ) (M : MonicDegK K (m-k)), F.1 = C (c:K)*M.1 ∧ 1 ≤ k ∧ k ≤ p.κ₀ ∧
      ∃ S S₀ : AdmissibleSplitK (fun i => C ((c:K)⁻¹^2)*h i) M.1 (m-(2*k-1)) p.j₁, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧
        splitVdCRhsK S ≤ vdcPowConst (2*L) L L / (m:ℝ)^(2*L+2)
  evenPair : ∀ (F G : MonicDegK K m), ¬ isBadColEvenK h m p.j₂ p.j₂ p.hstar p.D₀2 F.1 →
    ¬ isBadColEvenK h m p.j₂ p.j₂ p.hstar p.D₀2 G.1 →
    ¬ HasBadCrossGcdK (fun j => split0K (h j)) p.j₂ F.1 G.1 →
    ∃ S S₀ : TDualAdmissibleSplitK h 1 F.1 G.1 (m-1) p.j₂, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧
      tdualSplitVdCRhsK S ≤ vdcPowConst (4*L) L (2*L) / (m:ℝ)^(4*L+4)
  oddPair : ∀ (c : Kˣ) (F G : Polynomial.degreeLT K (m+1)),
    F.1.leadingCoeff = (c:K) → G.1.leadingCoeff = (c:K) →
    ¬ isBadColOddK h m p.κ₀ p.j₂ p.j₂ p.hstar p.D₀2 F.1 →
    ¬ isBadColOddK h m p.κ₀ p.j₂ p.j₂ p.hstar p.D₀2 G.1 →
    ¬ HasBadCrossGcdK (fun j => split0K (h j)) p.j₂ F.1 G.1 →
    ∃ S S₀ : TDualAdmissibleSplitK h (c:K) F.1 G.1 (m-2*p.κ₀) p.j₂, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧
      tdualSplitVdCRhsK S ≤ vdcPowConst (4*L) L (2*L) / (m:ℝ)^(4*L+4)

private theorem weakW {L N : ℕ} (hn : L ≤ N) (a : ℕ) :
    ((2:ℝ)^(a*L+2)*(L:ℝ))^16 ≤ ((2:ℝ)^(a*N+2)*(N:ℝ))^16 := by
  have he := Nat.mul_le_mul_left a hn
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by positivity)

private theorem invGap {q : ℕ} (hq : 1 ≤ q) {u v : ℕ} (h : u ≤ v) :
    (q:ℝ)^(-(v:ℤ)) ≤ (q:ℝ)^(-(u:ℤ)) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hq' h)

set_option maxHeartbeats 750000 in
theorem eventually_good_splits {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (g : (N : ℕ) → L ≤ N → Fin N → K[X]) :
    ∃ N : ℕ, ∃ hN : L ≤ N, ∀ᶠ m : ℕ in atTop,
      ∃ p : Exp2LargeMParams K (g N hN) m,
        ∀ n : ℕ, 2 ≤ n → n ≤ 2*m+1 → ∀ D : K[X], D.Monic →
          D.natDegree ≤ 2*L*Nat.clog (qK K) n + L + 1 → GoodSplits h p D := by
  let H := badShiftDegMaxK h + (tdualBadShiftPolyK h).natDegree + shiftMaxDegK h + 4
  obtain ⟨N,hN,hp⟩ := LiouvilleLargeParams.transfer_for K L (2*L+2) (4*L+4) H g
  refine ⟨N,hN,?_⟩
  filter_upwards [hp,eventually_ge_atTop (4*H)] with m hm hh
  obtain ⟨p,he1,he2,hcut,hR1,hR2⟩ := hm
  refine ⟨p,?_⟩
  intro n hn hnm D hD hd
  have hshort := hd.trans (hcut n hn hnm)
  have hj1 := hshort.trans (min_le_left ..)
  have hj2 := hshort.trans (min_le_right ..)
  have hk := p.hκ1
  have hmb := p.hm_box48
  have hκ := p.h2κ_le
  have hK1 := p.hK1_le
  have hK2 := p.hK2_le
  have hH : 2*p.κ₀ + 2 + shiftMaxDegK h ≤ m := by dsimp [H] at hh; omega
  have e1 : 2*(2*L+2)*2^(6*L+1)+1 ≤ vdcExpThreshold (2*N) 3 := by
    unfold vdcExpThreshold at he1 ⊢
    rw [show 3*(2*L)+1=6*L+1 by omega] at he1
    omega
  have e2 : 2*(4*L+4)*2^(12*L+1)+1 ≤ vdcExpThreshold (4*N) 4 := by
    unfold vdcExpThreshold at he2 ⊢
    rw [show 3*(4*L)+1=12*L+1 by omega] at he2
    omega
  have w1 := (weakW hN 6).trans p.hW16_1
  have w2 := (weakW hN 12).trans p.hW16_2
  have pack1 : (2*L+1)*(2*p.κ₀+p.j₁) ≤ m :=
    (Nat.mul_le_mul_right _ (by omega : 2*L+1 ≤ 2*N+1)).trans p.hpack1
  have pack2 : (4*L+1)*(2*p.κ₀+p.j₂) ≤ m :=
    (Nat.mul_le_mul_right _ (by omega : 4*L+1 ≤ 4*N+1)).trans p.hpack2
  have p1 : (2*L+1)*p.j₁ ≤ m := (Nat.mul_le_mul_left _ (by omega : p.j₁ ≤ 2*p.κ₀+p.j₁)).trans pack1
  have p2 : (4*L+1)*(1+p.j₂) ≤ m :=
    (Nat.mul_le_mul_left _ (by omega : 1+p.j₂ ≤ 2*p.κ₀+p.j₂)).trans pack2
  have hqm : 1 ≤ qK K := (two_le_qK (K := K)).trans' (by decide)
  have g1 := (invGap hqm (Nat.div_le_div_right (by omega : m-2*p.κ₀ ≤ m+1) : (m-2*p.κ₀)/16 ≤ _)).trans p.hqmb16_1
  have g2 := (invGap hqm (Nat.div_le_div_right (by omega : m-2*p.κ₀ ≤ m-1) : (m-2*p.κ₀)/16 ≤ _)).trans p.hqmb16_2
  have r1 : badShiftDegMaxK h + L*p.hstar + L*p.D₀1 + 2*D.natDegree ≤ (m-2*p.κ₀)/6 := by
    dsimp only [H] at hR1
    rw [Nat.add_mul] at hR1
    omega
  have r2 : 1+(tdualBadShiftPolyK h).natDegree + L^2*p.j₂ + 2*L*p.hstar + 2*L*p.D₀2 +
      2*D.natDegree ≤ (m-2*p.κ₀)/6 := by
    dsimp only [H] at hR2
    rw [Nat.add_mul, Nat.mul_add (L^2)] at hR2
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hf
    apply good_odd_row D hD hj1 hL (by omega) (by omega) p.hj1_1 le_rfl (by omega)
      e1 _ p1 p.hqj1 p.hqj1 w1 g1 hf
    exact (by have := badShiftPolyK_natDegree_le_max h; omega)
  · intro F hf
    exact good_even_row D hD hj1 hL hk hmb hH p.hj1_1 le_rfl (by omega)
      e1 r1 pack1 p.hqj1 p.hqj1 w1 p.hqmb16_1 hf
  · intro F G hf hg hx
    exact good_even_pair D hD hj2 hL p.hm49 (by omega) p.hj2_1 le_rfl (by omega)
      e2 (r2.trans (Nat.div_le_div_right (by omega))) p2 p.hqj2 p.hqj2 w2 g2 hf hg hx
  · intro c F G hl hl' hf hg hx
    exact good_odd_pair D hD hj2 hL hk hmb (by omega) p.hj2_1 le_rfl (by omega)
      e2 r2 pack2 p.hqj2 p.hqj2 w2 p.hqmb16_2 c hl hl' hf hg hx

end LiouvilleStrongSplits
