import Conjectures.Goldbach.SelbergSharpLargeSieve
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp.Spacing
open Finset FareySharp
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann
namespace FareySharp
noncomputable def E (q r n:ℕ) :=
  Complex.exp (2 * Real.pi * Complex.I * (((r * n : ℕ) : ℝ) / (q : ℝ)))
lemma phase_eq (q r n:ℕ) : E q r n = sieveHalfPhase (2*(n:ℝ)*((r:ℝ)/q)) := by
  unfold E sieveHalfPhase
  congr 1
  push_cast
  ring
lemma fin_interval {G:Type*} [AddCommMonoid G] (N:ℕ) (f:ℕ → G) :
    (∑ j:Fin N, f (1+j.val)) = ∑ n ∈ Icc 1 N,f n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (1+j)) N]
  have hi : Icc 1 N = Ico 1 (1+N) := by ext n; simp; omega
  rw [hi,sum_Ico_eq_sum_range]
  simp [add_comm]
end FareySharp

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp : (letI := Classical.propDecidable;
∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q →
  ∀ a : ℕ → ℂ,
    Finset.sum (Finset.Icc 1 Q) (fun q : ℕ =>
      Finset.sum ((Finset.Icc 1 q).filter (fun r : ℕ => Nat.Coprime r q)) (fun r : ℕ =>
        ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ =>
          a n * Complex.exp (2 * Real.pi * Complex.I * (((r * n : ℕ) : ℝ) / (q : ℝ))))‖ ^ 2)) ≤
      ((N - 1 + Q ^ 2 : ℕ) : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2)) := by
  classical
  intro N Q hN hQ a
  let f (q r:ℕ) := ‖∑ n ∈ Icc 1 N,a n*E q r n‖^2
  suffices main : (∑ q ∈ Icc 1 Q,∑ r ∈ (Icc 1 q).filter (fun r => r.Coprime q),f q r) ≤ ((N-1+Q^2:ℕ):ℝ)*∑ n ∈ Icc 1 N,‖a n‖^2 by
    apply le_trans (le_of_eq ?_) main
    apply sum_congr rfl
    intro q _
    apply sum_congr (by ext r; simp)
    intro r _
    rfl
  by_cases hQ1 : Q=1
  · subst Q
    simp only [Icc_self,sum_singleton]
    rw [show ({1}:Finset ℕ).filter (fun r => r.Coprime 1) = {1} by decide, sum_singleton] 
    have hn : (N-1+1^2:ℕ) = N := by omega
    rw [hn]
    dsimp only [f]
    have hnorm (n:ℕ) : ‖a n*E 1 1 n‖=‖a n‖ := by
      rw [norm_mul,phase_eq,sieveHalfPhase,Complex.norm_exp_ofReal_mul_I,mul_one]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Icc 1 N) (fun n => a n*E 1 1 n)) 2
    simp only [hnorm] at h
    apply h.trans
    simpa [Nat.card_Icc] using sq_sum_le_card_mul_sum_sq (s:=Icc 1 N) (f:=fun n=>‖a n‖)
  have hQQ : 2 ≤ Q := by omega
  have hq' : (2:ℝ) ≤ Q := by exact_mod_cast hQQ
  let δ := 1/((Q:ℝ)^2-1)
  have hp : 0 < (Q:ℝ)^2-1 := by nlinarith [sq_nonneg ((Q:ℝ)-1)]
  have hδ : 0 < δ := one_div_pos.mpr hp
  have hs := separated_additive_sieve (@x Q) δ hδ (spacing hQQ) N 1 (fun j => a (1+j.val))
  have hrow (s:↥(pairs Q)) : (∑ j:Fin N,a (1+j.val)*sieveHalfPhase (2*(1+(j.val:ℝ))*x s)) =
      ∑ n ∈ Icc 1 N,a n*E s.val.1 s.val.2 n := by
    rw [←fin_interval]
    apply sum_congr rfl
    intro j _
    rw [phase_eq]
    push_cast
    rfl
  simp only [hrow,fin_interval N (fun n=>‖a n‖^2)] at hs
  change (∑ s:↥(pairs Q),f s.val.1 s.val.2) ≤ _ at hs
  rw [sum_coe_sort (pairs Q) (fun s => f s.1 s.2),pairs,sum_sigma] at hs
  apply hs.trans_eq
  congr 1
  dsimp only [δ]
  rw [one_div_one_div]
  push_cast [Nat.cast_sub hN]
  ring