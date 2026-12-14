import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Scale
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Rows
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RowCharge
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.UpperParseval
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.FourierLower
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.FewSmall

open Finset Filter TFI
open scoped BigOperators

/- For q congruent to 3 modulo 8 the asserted translation counts
   constrain the noncentral residue classes. The resulting bound on
   their total variance contradicts the discrete Fourier lower bound. -/

theorem Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc : ¬ (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    ∀ q : ℕ, Nat.Prime q → N ≤ q^4 → q^2 ≤ N →
    let U := fun x : ℕ => x*(N-x) % q
    let A := (Finset.range q).filter fun a => a ≠ 0 ∧ a ≠ N % q
    let B := A.image U
    let C := fun b : ℕ => (((S.filter fun x => U x=b).card):ℝ)
    ∀ h : ℕ, 0 < h → h < q →
    let T := (S ×ˢ S).filter fun v => U v.1=(U v.2+h) % q
    let D := (A ×ˢ A).filter fun v => U v.1=(U v.2+h) % q
    |(T.card:ℝ)-M^2*D.card/(A.card:ℝ)^2| ≤ (N:ℝ)*L^2) := by
  classical
  rintro ⟨N₀, H₀⟩
  have htop : ∀ᶠ K : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime],
      K^20 ≤ q → q ≤ 2*K^20 → q % 8 = 3 → False := by
    filter_upwards [scale_log, scale_tail, fourier_lower, few_small,
      eventually_ge_atTop (max N₀ (10^12))] with K hlog htail hlower hsmall hK
    intro q hp hq hup h8
    have hkq : K ≤ q := (Nat.le_self_pow (by decide : 20 ≠ 0) K).trans hq
    have hK' : 10^12 ≤ K := (le_max_right ..).trans hK
    have hK1 : 100 ≤ K := by omega
    have hr : RowBounds K q := by
      apply rows (by omega) (hK'.trans hkq) hup h8 hlog
      intro N hn hx hev
      have hlo : N₀ ≤ N := ((le_max_left ..).trans hK).trans
        (hkq.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) q).trans hn))
      have hhi : N ≤ q^4 := hx.trans (by
        rw [show (80:ℕ) = 20 * 4 by decide, pow_mul]
        exact Nat.pow_le_pow_left hq 4)
      exact H₀ N hlo hev q hp.out hhi hn
    obtain ⟨J, hJ0, hJ, hl⟩ := hlower q hq hup
    let : NeZero J := hJ0
    obtain ⟨h, heq⟩ := upper_parseval (q:=q) hJ (center K q)
    have hle : (K:ℝ)^150 ≤ (K:ℝ)^149 := calc
      _ ≤ 𝔼 α : ZMod J, V (Fa K α) (h α) := hl h
      _ = ∑ N ∈ Icc 0 (2*K^80), rowCost K q N := heq
      _ ≤ ∑ N ∈ Icc 0 (2*K^80), charge K q N := by
        apply sum_le_sum
        intro N hN
        exact cost_le_charge hK1 hup (mem_Icc.mp hN).2 (htail N) hr
      _ ≤ _ := total_charge hK1 hup hsmall
    have hk1 : (1:ℝ) < K := by exact_mod_cast (show (1:ℕ) < K by omega)
    have noDesc (n : ℕ) : ¬ (K:ℝ)^(n+1) ≤ (K:ℝ)^n :=
      not_le.mpr (pow_lt_pow_right₀ hk1 (Nat.lt_succ_self n))
    exact noDesc 149 hle
  obtain ⟨L, hL⟩ := eventually_atTop.mp htop
  obtain ⟨K,q,hK,hq,h8,hl,hu⟩ := prime_scale L
  let : Fact q.Prime := ⟨hq⟩
  exact hL K hK q hl hu h8
