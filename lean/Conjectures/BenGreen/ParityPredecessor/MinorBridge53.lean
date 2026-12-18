import Conjectures.BenGreen.ParityPredecessor.Weight53
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuMinor

open Filter Finset
namespace BG53

def MinorInput (H k : ℕ) (A0 : ℝ) : Prop :=
  let L := Real.log (H:ℝ)
  ∀ (M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ) (b : ℕ → ℝ),
    1 ≤ M → 1 ≤ N → (H:ℝ)^(1/50:ℝ) ≤ M → (H:ℝ)^(1/50:ℝ) ≤ N → M*N ≤ H →
    (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (∀ i, (1/8:ℝ) ≤ P.V i ∧ P.V i ≤ 3) →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime 1 ∧ Real.exp (L^((1/2:ℝ)/8)) < (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (L^(1/2-(1/2:ℝ)/8))) →
    (∀ i, L^((1/2:ℝ)/8) ≤ lam i) →
    (∀ i i', i < i' → 8*lam i ≤ lam i') →
    (∀ i, ((P.pool i).card:ℝ) ≤ Real.exp (2*lam i)) →
    (∀ i, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p:ℝ)) →
    (∀ n ∈ Ioc N (2*N), |b n| ≤ L) →
    (H:ℝ)/L^((100:ℝ)+5) ≤ ((M*N:ℕ):ℝ) →
    ∀ j : ℤ, ‖ChowlaMinor.minorSum P 1 M N (aWeight H) (fun n => (b n:ℂ)) j A0 L‖ ≤
      ((M*N:ℕ):ℝ)*(2:ℝ)^j*L^(-(100:ℝ))

theorem minorReady :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ᶠ H : ℕ in atTop, MinorInput H k A0 := by
  obtain ⟨k,hk,A0,hA,H₀,hH₀,h⟩ :=
    CU.minor_arc_chowla_bound (ε := (1/2:ℝ)) (A_pos := 100) (C_alpha := 1) (C_beta := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨k,hk,A0,hA,?_⟩
  filter_upwards [eventually_ge_atTop H₀] with H hH
  intro M N P lam b hM hN hMs hNs hMN hv hvb hpool hlam hs hc hp hb hl j
  refine h H H 1 M N P lam (aWeight H) (fun n => (b n:ℂ)) j hH le_rfl
    (by omega) le_rfl (full_range H) hM hN hl (by omega) hMs hNs hv hvb hpool
    hlam hs hc hp (fun m _ => aWeight_bound H m) (fun m _ hn => aWeight_support H m hn)
    ?_ (fun n _ _ => Nat.coprime_one_right n)
  intro n hn
  simpa only [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one] using hb n hn

end BG53
