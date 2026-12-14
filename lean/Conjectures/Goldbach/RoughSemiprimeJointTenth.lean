import Mathlib
import Conjectures.Goldbach.RoughSemiprimeJointTenth.CentralCount
import Main

/-!
For a target L, work with L ≤ H ≤ 2 L and H a power of two. The same
weights sieve the central prime source from below and the prime products
from above. The two upper-weight terms in the lower sieve have different
signs, so their errors are estimated individually.

The central main term is at least 1.4425 times the common normalization,
after errors. Ten times the upper estimate costs at most
10 (7.0474 · 0.020467 + 0.000005) = 1.442441358 in the same units.
All thresholds are uniform in L. The only zero-location input is discharged
below by the pinned project theorem LFunction_eq_zero_re.
-/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace JointTenth.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks
open Layers (Certificate z total upperRate lowerRate)

lemma all_blocks (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    ∀ᶠ L : ℕ in atTop, Even L → 10*(target L).card ≤ (central L).card := by
  obtain ⟨J,_,hc⟩ := Layers.certificates
  apply eventually_of_block
  filter_upwards [hc,boxes_eventually hgrh J,theta_saving hgrh J 3,
    dyadic.eventually r6_large,eventually_on_block volume_eventually,
    eventually_on_block big_eventually,eventually_on_block prime_mass_proved,
    eventually_on_block (log_grows.eventually_ge_atTop (400000*binCost)),
    eventually_on_block (eventually_ge_atTop 8)]
    with k hb hu hd hh hv hf hm ht he L h₁ h₂ hL
  have : R6Large (2^k) := hh
  have H : Site k L := ⟨hL,h₁,h₂,he _ h₁⟩
  have h := hf _ h₁
  obtain ⟨x,y,w,hw⟩ := hb L (by have := H.big;omega) h₁ h₂
  exact ratio_tenth h (hm _ h₁) (ht _ h₁) (hu L H h x y w hw)
    (central_lower H h hw (hv _ h₁) (hd L H))

theorem joint_tenth :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      10 * (target N).card ≤ (central N).card := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (all_blocks LFunction_eq_zero_re)
  exact ⟨max n 4,le_max_right _ _,fun N hN => hn N ((le_max_left _ _).trans hN)⟩

end JointTenth.Count

end
end

theorem Conjectures.Goldbach.RoughSemiprimeJointTenth : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      10 * ((C N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
        N-p = q*r ∧ q^100 ≤ N^21)).card ≤ (C N).card) := by
  exact JointTenth.Count.joint_tenth
