import Conjectures.Goldbach.Ogp14SecondUnion14.Moments
import Conjectures.Goldbach.Ogp14SecondUnion14.Positive
import Conjectures.Goldbach.Ogp14SecondUnion14.Kummer

open OAI.NumberTheory.Transcendence Arith.Prime.PIT Finset FiniteLevel Filter
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def badSet (ell : ℕ) : Finset ℕ := insert ell model.Δ.natAbs.primeFactors

lemma badSet_short {ell : ℕ} (high : model.Δ.natAbs ≤ ell) :
    ShortList (badSet ell) ell (model.Δ.natAbs.primeFactors.card+1) := by
  refine ⟨card_insert_le _ _,?_⟩
  intro prime mem
  rcases mem_insert.mp mem with rfl | inside
  · exact le_rfl
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp inside).2.2)
      (Nat.dvd_of_mem_primeFactors inside)).trans high

def FailsAt (pt : curve.Point) (ell : ℕ) (prime : Nat.Primes) :=
  ¬ onto (fun _ : Fin 1 => reduceAt prime.val pt) ell

structure GoodReduction : Prop where
  unramified : ∀ ell : ℕ, ∀ [Fact ell.Prime], ∀ prime : Nat.Primes,
    prime.val ∉ badSet ell → ∀ pt, CleanAt (affineRep ell pt) prime
  linear : ∀ ell : ℕ, ∀ [Fact ell.Prime], ∀ prime : Nat.Primes, prime.val ∉ badSet ell →
    (ell ∣ Nat.card (Pt model prime.val) ↔ fixedRows (linearRep ell (Cyclic.F prime)) ≠ 0)
  affine : ∀ ell : ℕ, ∀ [Fact ell.Prime], ∀ prime : Nat.Primes, prime.val ∉ badSet ell →
    ∀ pt, FailsAt pt ell prime ↔ obstructed (affineRep ell pt (Cyclic.F prime))

structure LargeImage : Prop where
  full : ∀ ell : ℕ, ∀ [Fact ell.Prime], Function.Surjective (linearRep ell)
  pairs : ∀ ell other : ℕ, ∀ [Fact ell.Prime] [Fact other.Prime],
    model.Δ.natAbs < ell → model.Δ.natAbs < other → ell ≠ other →
    Function.Surjective ((linearRep ell).prod (linearRep other))

lemma linear_clean (red : GoodReduction) (ell : ℕ) [Fact ell.Prime] (prime : Nat.Primes)
    (out : prime.val ∉ badSet ell) : CleanAt (linearRep ell) prime := by
  intro emb elem mem
  exact (congrArg (linearPart ell) (red.unramified ell prime out 0 emb elem mem)).trans (map_one _)

theorem linear_layers (red : GoodReduction) (images : LargeImage) : LinearLayers := by
  refine ⟨model.Δ.natAbs+1,model.Δ.natAbs.primeFactors.card+1,badSet,linearRep,by omega,?_⟩
  intro ell fact high
  refine ⟨badSet_short (by omega),⟨images.full ell,linear_lc ell,linear_clean red ell⟩,?_,?_⟩
  · intro prime out notDvd
    exact not_not.mp (mt (red.linear ell prime out).mpr notDvd)
  · intro other otherFact high' ne
    exact images.pairs ell other high high' ne

lemma failed_next {pts : Points} {param : ℤ} {idx : ℕ} {prime : Nat.Primes}
    (prev : pass (W := model) (packet pts param) idx prime.val)
    (fail : ¬ pass (W := model) (packet pts param) (idx+1) prime.val) :
    FailsAt (parameter pts param) (idx+1) prime := by
  intro success
  obtain ⟨disc,valid,all⟩ := (pass_iff (W := model) _ _ _).mp prev
  apply fail
  refine (pass_iff (W := model) _ _ _).mpr ⟨disc,valid,?_⟩
  intro ell he le
  rcases le.eq_or_lt with rfl | lt
  · exact success
  · exact all ell he (by omega)

theorem affine_layers (red : GoodReduction) (images : LargeImage) {pts : Points}
    (hp : GivenPoints pts) (param : ℤ) : AffineLayers pts param := by
  obtain ⟨bound,large⟩ := eventually_atTop.mp (parameter_full hp)
  refine ⟨model.Δ.natAbs.primeFactors.card+1,?_⟩
  filter_upwards [eventually_ge_atTop model.Δ.natAbs,eventually_ge_atTop bound] with idx high hb
  intro fact
  let pt := parameter pts param
  refine ⟨badSet (idx+1),affineRep (idx+1) pt,badSet_short (by omega),
    ⟨large (idx+1) (by omega) (images.full _) param,affine_lc _ _,
      fun prime out => red.unramified _ prime out pt⟩,?_⟩
  intro prime out prev fail
  exact (red.affine _ prime out pt).mp (failed_next prev fail)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
