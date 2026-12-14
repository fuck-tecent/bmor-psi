import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxAverage
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxPrime

/-! A large odd auxiliary modulus, with a period coprime to an arbitrary
earlier period, and a fixed residue that works for most reflected triples. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace Five.Aux

theorem wheel (K ε : ℝ) (hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ dOld : ℕ, 0 < dOld → ∃ B d : ℕ, GoodWheel K ε P dOld B d := by
  filter_upwards [loss_small hK he] with P hP
  intro dOld hdOld
  obtain ⟨S, d, hd, hcop, hlo, hhi, hS⟩ := aux_prime_set P dOld hdOld K hK
  let p : S → ℕ := fun i => i.val
  let B := ∏ i, p i
  have hB : B = ∏ q ∈ S, q := S.prod_attach (fun q => q)
  have hf := aux_product hlo hhi hS
  dsimp only at hf
  rw [← hB] at hf
  obtain ⟨hb, hbodd, hsf, hperiod, hbig, hlower, hupper, hprod⟩ := hf
  refine ⟨B, d, hb, hd, hbodd, hsf, hcop, hperiod, hbig, hlower, hupper, ?_⟩
  intro t
  have : NeZero d := ⟨hd.ne'⟩
  have : ∀ i, Fact (p i).Prime := fun i => ⟨(hS _ i.property).1⟩
  have h7 : ∀ i, p i % 8 = 7 := fun i => (hS _ i.property).2.2.1
  have hprime : ∀ i, (p i).Prime := fun i => (hS _ i.property).1
  have hpair : Pairwise (Function.onFun Nat.Coprime p) :=
    fun i j hij => (Nat.coprime_primes (hprime i) (hprime j)).mpr fun heq =>
      hij (Subtype.ext heq)
  have hsum : (∑ i, 1 / (p i : ℝ)) ≤ K + 1 :=
    (S.sum_attach (fun q => 1/(q:ℝ))).le.trans hhi
  have hC : (B : ℝ) / B.totient = ∏ i, (1 - 1 / (p i : ℝ))⁻¹ :=
    hprod.trans (S.prod_attach (fun q => (1 - 1/(q:ℝ))⁻¹)).symm
  obtain ⟨x, hx, ha⟩ := auxiliary_choice (d := d) (ZMod.prodEquivPi p hpair)
    h7 (fun i => (hS _ i.property).2.2.2.1)
    (fun i => (hS _ i.property).2.2.2.2.1) hC t
  exact ⟨x, hx, ha.trans (hP p _ h7 (fun i => (hS _ i.property).2.1)
    hsum (by positivity) hupper)⟩

end Five.Aux
