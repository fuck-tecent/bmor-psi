import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Level
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Sieve
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Pool
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Integral
open Finset Filter
open ChenP3Count ChenP3Remainder
namespace ChenP3Final
noncomputable def eta (ε:ℝ) := min 1 (ε/(ChenP3.I3+6))
theorem eta_pos {ε:ℝ} (he : 0<ε) : 0<eta ε := lt_min zero_lt_one (div_pos he (by linarith [ChenP3.I3_pos]))
private theorem coefficient {ε:ℝ} (he:0<ε) : (ChenP3.I3+eta ε)*(4+eta ε)+eta ε ≤ 4*ChenP3.I3+ε := by
  have hi := ChenP3.I3_pos
  have hp := eta_pos he
  have h1 : eta ε ≤ 1 := min_le_left ..
  have hm : eta ε*(ChenP3.I3+6) ≤ ε := (le_div_iff₀ (by linarith)).mp (show eta ε ≤ ε/(ChenP3.I3+6) from min_le_right ..)
  nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr h1),hm]

theorem finite_bound (ε K:ℝ) (he:0<ε) (N R:ℕ) (hN:1≤N) (hR:1≤R)
    (hL : 0<Real.log ((2*N:ℕ):ℝ))
    (massBound : ((poolProd (2*N)).card:ℝ) ≤ (ChenP3.I3+eta ε)*((2*N:ℕ):ℝ)/Real.log ((2*N:ℕ):ℝ))
    (inverseBound : (ChenG3SwitchedUpper.selbergG (2*N) R)⁻¹ ≤
      (4+eta ε)*ChenP3Sieve.series N / Real.log ((2*N:ℕ):ℝ))
    (weighted : ∑ d ∈ ChenG3SwitchedUpper.DsetSquare (2*N) R, (3:ℝ)^d.primeFactors.card*
      |ChenG3SwitchedUpper.pairRem (poolProd (2*N)) (2*N) d| ≤ K*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^8)
    (absorb : (R:ℝ)+(Nat.log 2 (2*N):ℝ)+K*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^8 ≤
      eta ε*ChenP3Sieve.series N*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^2) :
    ((sifted (2*N) (Z (2*N)) (Y (2*N))).card:ℝ) ≤
      (4*ChenP3.I3+ε)*ChenP3Sieve.series N*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^2 := by
  let X : ℕ := 2*N
  have x0 : 0<X := by dsimp [X];omega
  have s0 := ChenP3Sieve.series_pos (N:=N)
  have cn := ChenP3Weight.primes_card_le_log x0
  have tot := sifted_le_pool X R x0
  have sieve := ChenP3Sieve.sift_pairs (show Even X from even_two_mul N) hR (poolProd X)
  have hmain : ((poolProd X).card:ℝ)/ChenG3SwitchedUpper.selbergG X R ≤
      ((ChenP3.I3+eta ε)*(4+eta ε))*(ChenP3Sieve.series N*(X:ℝ)/(Real.log X)^2) := by
    rw [div_eq_mul_inv]
    calc _ ≤ ((ChenP3.I3+eta ε)*(X:ℝ)/Real.log X)*((4+eta ε)*ChenP3Sieve.series N/Real.log X) :=
              (mul_le_mul_of_nonneg_left inverseBound (Nat.cast_nonneg _)).trans
                (mul_le_mul_of_nonneg_right massBound (div_nonneg (mul_nonneg (by linarith [eta_pos he]) s0.le) hL.le))
         _ = _ := by ring
  have t : ((sifted X (Z X) (Y X)).card:ℝ) ≤ R+(X.primeFactors.card:ℝ)+
      (((poolProd X).filter (fun t=>R<X-t.1*t.2 ∧ (X-t.1*t.2).Prime)).card:ℝ) := by exact_mod_cast tot
  have co := mul_le_mul_of_nonneg_right (coefficient he) (show 0≤ChenP3Sieve.series N*(X:ℝ)/(Real.log X)^2 by positivity)
  have cc : (X.primeFactors.card:ℝ) ≤ (Nat.log 2 X:ℝ) := by exact_mod_cast cn
  change (∑ d ∈ ChenG3SwitchedUpper.DsetSquare X R, (3:ℝ)^d.primeFactors.card * |ChenG3SwitchedUpper.pairRem (poolProd X) X d|) ≤ K*(X:ℝ)/(Real.log X)^8 at weighted
  change (R:ℝ)+(Nat.log 2 X:ℝ)+K*(X:ℝ)/(Real.log X)^8 ≤ eta ε*ChenP3Sieve.series N*(X:ℝ)/(Real.log X)^2 at absorb
  change ((sifted X (Z X) (Y X)).card:ℝ) ≤ (4*ChenP3.I3+ε)*ChenP3Sieve.series N*(X:ℝ)/(Real.log X)^2
  let V : ℝ := ChenP3Sieve.series N*(X:ℝ)/(Real.log X)^2
  let C : ℝ := (ChenP3.I3+eta ε)*(4+eta ε)
  change _ ≤ C*V at hmain
  have hsum := sieve.trans (add_le_add hmain weighted)
  have hh := t.trans (add_le_add (add_le_add_right cc _) hsum)
  change (C+eta ε)*V ≤ (4*ChenP3.I3+ε)*V at co
  rw [add_mul] at co
  have ha : (R:ℝ)+(Nat.log 2 X:ℝ)+K*(X:ℝ)/(Real.log X)^8 ≤ eta ε*V :=
    absorb.trans_eq (by dsimp [V];ring)
  calc _ ≤ C*V+eta ε*V := by linarith only [hh,ha]
       _ ≤ _ := co
       _ = _ := by dsimp [V];ring

end ChenP3Final
