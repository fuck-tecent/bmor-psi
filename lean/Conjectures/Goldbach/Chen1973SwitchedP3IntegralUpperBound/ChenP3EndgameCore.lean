import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Assembly
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Absorb
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPoolIntegralMass
open Filter Finset ChenP3Count ChenP3Remainder
namespace ChenP3Final

theorem bound_from_weights (ε : ℝ) (he : 0 < ε) (B K : ℝ)
    (hw : ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → R^2 ≤ 2*N →
      R^2 ≤ ChenMoving.finalLevel (2*N) B →
      ∑ d ∈ ChenG3SwitchedUpper.DsetSquare (2*N) R, (3:ℝ)^d.primeFactors.card *
        |ChenG3SwitchedUpper.pairRem (poolProd (2*N)) (2*N) d| ≤
        K*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^8) :
    ∀ᶠ N : ℕ in atTop, ((sifted (2*N) (Z (2*N)) (Y (2*N))).card:ℝ) ≤
      (4*ChenP3.I3+ε)*ChenP3Sieve.series N*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^2 := by
  have hp := eta_pos he
  obtain ⟨σ, hs, ht, hG⟩ := ChenP3Sieve.inverse_bound (eta ε) hp
  have dbl : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_atTop.mpr
    fun b => ⟨b, fun n hn => by omega⟩
  filter_upwards [hG, hw, dbl.eventually (ChenP3Level.radius hs ht B),
    dbl.eventually (ChenP3Mass.poolProd_mass hp), ChenP3Sieve.absorb_errors (eta ε) K hp,
    eventually_ge_atTop (16:ℕ)] with N hG hW hRad hMass hAbs hN
  let X := 2*N
  let R := ChenP3Level.cut X σ
  obtain ⟨r1,rs,rx,rd,ru⟩ := hRad
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by dsimp [X]; omega))
  have inv := hG R rs
  have absb := hAbs R (by simpa only [Real.sqrt_eq_rpow] using ru)
  refine finite_bound ε K he N R (by omega) r1 hL hMass ?_ (hW R r1 rx rd) ?_
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using inv
  · linarith only [absb]
end ChenP3Final
