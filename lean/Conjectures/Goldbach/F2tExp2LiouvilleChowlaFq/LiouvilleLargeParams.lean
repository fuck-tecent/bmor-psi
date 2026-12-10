import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29dQuadrantExp2AssemblyFqSlice1
import Mathlib.Data.Nat.Log

namespace LiouvilleLargeParams

open Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part29c1 Char2Chowla.Part29d
open scoped Topology

private theorem threshold_large (t : ℕ) : t ≤ vdcExpThreshold t 3 := by
  have hp : t < 2^t := Nat.lt_two_pow_self
  have hpow : 2^t ≤ 2^(3*t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold vdcExpThreshold
  omega

private theorem threshold_large_four (t : ℕ) : t ≤ vdcExpThreshold t 4 := by
  have hp : t < 2^t := Nat.lt_two_pow_self
  have hpow : 2^t ≤ 2^(3*t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold vdcExpThreshold
  omega

/-- Each short tuple has enough separation from the first retained prime band,
including the extra factor X that can occur in the dual coordinate. -/
theorem cutoff_fits {q m n j E L : ℕ} (hq : 1 < q) (hm : 3 ≤ m) (hqm : q ≤ m)
    (hn : 2 ≤ n) (hnm : n ≤ 2*m+1) (hE : 7*L + 1 ≤ E)
    (hgap : (q:ℝ) ^ (-(j:ℤ)) ≤ (m:ℝ) ^ (-(E:ℤ))) :
    2*L*Nat.clog q n + L + 1 ≤ j := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0<q)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0<m)
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      inv_le_inv₀ (pow_pos hq0 _) (pow_pos hm0 _)] at hgap
  have hnat : m^E ≤ q^j := by exact_mod_cast hgap
  let k := Nat.clog q n
  have hk : 0 < k := Nat.clog_pos hq hn
  have hqn : q^k ≤ q*n := by
    calc q^k = q^(k.pred+1) := congrArg (fun x : ℕ => q^x) (Nat.succ_pred_eq_of_pos hk).symm
         _ = q*q^k.pred := by rw [pow_succ, Nat.mul_comm]
         _ ≤ q*n := Nat.mul_le_mul_left q (Nat.pow_pred_clog_lt_self q hn).le
  have hnm2 : n ≤ m^2 := by nlinarith [Nat.mul_le_mul_left m hm]
  have hqm3 : q^k ≤ m^3 := hqn.trans ((Nat.mul_le_mul hqm hnm2).trans_eq (by ring))
  apply (Nat.pow_le_pow_iff_right hq).1
  calc q^(2*L*k + L + 1) = (q^k)^(2*L) * q^(L+1) := by
         rw [← pow_mul, ← pow_add]; congr 1; ring
       _ ≤ (m^3)^(2*L) * m^(L+1) := Nat.mul_le_mul (Nat.pow_le_pow_left hqm3 _) (Nat.pow_le_pow_left hqm _)
       _ = m^(7*L+1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
       _ ≤ m^E := Nat.pow_le_pow_right (by omega) hE
       _ ≤ q^j := hnat

/-- Room for the short divisors and the cross-gcd threshold, in both parities,
while retaining the exceptional-set Rankin estimates of the original parameters. -/
theorem transfer_for (K : Type*) [Field K] [Fintype K] [CharP K 2] (L A G H : ℕ)
    (g : ∀ N : ℕ, L ≤ N → Fin N → K[X]) :
    ∃ N : ℕ, ∃ hLN : L ≤ N, ∀ᶠ m : ℕ in atTop,
       ∃ p : Exp2LargeMParams K (g N hLN) m,
        vdcExpThreshold (2*L) A ≤ vdcExpThreshold (2*N) 3 ∧
        vdcExpThreshold (4*L) G ≤ vdcExpThreshold (4*N) 4 ∧
        (∀ n : ℕ, 2 ≤ n → n ≤ 2*m+1 →
          2*L*Nat.clog (qK K) n + L + 1 ≤ min p.j₁ p.j₂) ∧
        H + (L^2+8)*(p.j₁+p.j₂) + L*p.hstar + L*p.D₀1 ≤ (m-2*p.κ₀)/6 ∧
        H + (L^2+8)*(p.j₁+p.j₂) + 2*L*p.hstar + 2*L*p.D₀2 ≤ (m-2*p.κ₀)/6 := by
  let T := L^2+8
  let N := 100*T + 7*L + 1 + vdcExpThreshold (2*L) A + vdcExpThreshold (4*L) G
  have hNL : 2*L ≤ N := by dsimp [N]; omega
  have he₁ := threshold_large (2*N)
  have he₂ := threshold_large_four (4*N)
  have hex1 : vdcExpThreshold (2*L) A ≤ N := by dsimp only [N]; omega
  have hex2 : vdcExpThreshold (4*L) G ≤ N := by dsimp only [N]; omega
  have hcut : 7*L+1 ≤ N := by dsimp only [N]; omega
  have hLN : L ≤ N := by omega
  obtain ⟨M,_,hp⟩ := exists_exp2_large_m_params (K := K) (L := N)
    (by dsimp [N]; omega) (g N hLN)
  refine ⟨N,hLN,?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (qK K),
    eventually_ge_atTop (100*H)] with m hm hqm hH
  obtain ⟨p⟩ := hp m hm
  have hm3 : 3 ≤ m := by have := p.hm49; omega
  refine ⟨p, by omega, by omega, ?_, ?_⟩
  · intro n hn hnm
    apply le_min
    · exact cutoff_fits (two_le_qK (K := K)) hm3 hqm hn hnm (by omega) p.hqj1
    · exact cutoff_fits (two_le_qK (K := K)) hm3 hqm hn hnm (by omega) p.hqj2
  · have hT : 100*T ≤ N := by dsimp [N]; omega
    have h₁ : 100*(T*p.j₁) ≤ m := (by
      calc 100*(T*p.j₁) = (100*T)*p.j₁ := by ring
           _ ≤ (2*N+1)*(2*p.κ₀+p.j₁) := Nat.mul_le_mul (by omega) (by omega)
           _ ≤ m := p.hpack1)
    have h₂ : 100*(T*p.j₂) ≤ m := (by
      calc 100*(T*p.j₂) = (100*T)*p.j₂ := by ring
           _ ≤ (4*N+1)*(2*p.κ₀+p.j₂) := Nat.mul_le_mul (by omega) (by omega)
           _ ≤ m := p.hpack2)
    have hsp := p.h2κ_le
    have hsmall : 12*(H+T*(p.j₁+p.j₂)) ≤ m-2*p.κ₀ := by
      rw [Nat.mul_add T]; omega
    have hr₁ := p.hR1
    have hr₂ := p.hR2
    have grow (v : ℕ) : 2*(L*v) ≤ N*v := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hNL
    have grow₂ (v : ℕ) : 2*(2*L*v) ≤ 2*N*v := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (grow v)
    constructor
    · change H + T*(p.j₁+p.j₂) + _ + _ ≤ _
      have hh := grow p.hstar
      have hd := grow p.D₀1
      omega
    · change H + T*(p.j₁+p.j₂) + _ + _ ≤ _
      have hh := grow₂ p.hstar
      have hd := grow₂ p.D₀2
      omega

theorem transfer (K : Type*) [Field K] [Fintype K] [CharP K 2] (L A G H : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ ∀ᶠ m : ℕ in atTop,
       ∃ p : Exp2LargeMParams K (fun _ : Fin N => (0 : K[X])) m,
        vdcExpThreshold (2*L) A ≤ vdcExpThreshold (2*N) 3 ∧
        vdcExpThreshold (4*L) G ≤ vdcExpThreshold (4*N) 4 ∧
        (∀ n : ℕ, 2 ≤ n → n ≤ 2*m+1 →
          2*L*Nat.clog (qK K) n + L + 1 ≤ min p.j₁ p.j₂) ∧
        H + (L^2+8)*(p.j₁+p.j₂) + L*p.hstar + L*p.D₀1 ≤ (m-2*p.κ₀)/6 ∧
        H + (L^2+8)*(p.j₁+p.j₂) + 2*L*p.hstar + 2*L*p.D₀2 ≤ (m-2*p.κ₀)/6 := by
  obtain ⟨N,hLN,h⟩ := transfer_for K L A G H (fun _ _ _ => 0)
  exact ⟨N,hLN,h⟩

end LiouvilleLargeParams
