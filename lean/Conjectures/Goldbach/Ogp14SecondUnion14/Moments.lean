import Conjectures.Goldbach.Ogp14SecondUnion14.Linear
import Conjectures.Goldbach.Ogp14SecondUnion14.Variance

open OAI.NumberTheory.Transcendence Arith.Prime.PIT Finset ArtinTwo FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def LinearLayers : Prop :=
  ∃ (start cnt : ℕ) (bad : ℕ → Finset ℕ) (rep : ∀ ell : ℕ, [Fact ell.Prime] → GQ →* GLQ ell),
    0 < cnt ∧ ∀ ell : ℕ, ∀ [Fact ell.Prime], start ≤ ell →
      ShortList (bad ell) ell cnt ∧ CleanQuotient (rep ell) (bad ell) ∧
      (∀ prime : Nat.Primes, prime.val ∉ bad ell → ¬ ell ∣ Nat.card (Pt model prime.val) →
        fixedRows (rep ell (Cyclic.F prime)) = 0) ∧
      ∀ other : ℕ, ∀ [Fact other.Prime], start ≤ other → ell ≠ other →
        Function.Surjective ((rep ell).prod (rep other))

lemma union_list {ell other cnt : ℕ} {bad more : Finset ℕ}
    (hl : 1 ≤ ell) (hr : 1 ≤ other) (first : ShortList bad ell cnt) (second : ShortList more other cnt) :
    ShortList (bad ∪ more) (ell*other) (cnt+cnt) := by
  refine ⟨(card_union_le bad more).trans (Nat.add_le_add first.1 second.1),?_⟩
  intro prime mem
  rcases mem_union.mp mem with mem | mem
  · exact (first.2 prime mem).trans (Nat.le_mul_of_pos_right _ hr)
  · exact (second.2 prime mem).trans (Nat.le_mul_of_pos_left _ hl)

def rowScore (bad : ℕ → Finset ℕ) (rep : ∀ ell : ℕ, [Fact ell.Prime] → GQ →* GLQ ell)
    (ell prime : ℕ) : ℝ :=
  if he : ell.Prime then
    let _ : Fact ell.Prime := ⟨he⟩
    if hp : prime.Prime then
      if prime ∈ bad ell then 0 else fixedRows (rep ell (Cyclic.F ⟨prime,hp⟩))
    else 0
  else 0

lemma score_value (bad : ℕ → Finset ℕ) (rep : ∀ ell : ℕ, [Fact ell.Prime] → GQ →* GLQ ell)
    (ell : ℕ) [he : Fact ell.Prime] (prime : Nat.Primes) :
    rowScore bad rep ell prime.val =
      if prime.val ∈ bad ell then 0 else fixedRows (rep ell (Cyclic.F prime)) := by
  simp only [rowScore,dite_eq_left he.out,dite_eq_left prime.property]
  rfl

theorem orbits_of_linear (images : LinearLayers) : OrbitFields := by
  obtain ⟨start,cnt,bad,rep,pos,layers⟩ := images
  let score := rowScore bad rep
  have vanish (ell : ℕ) [Fact ell.Prime] (prime : Nat.Primes) (mem : prime.val ∈ bad ell) :
      score ell prime.val = 0 := by
    unfold score
    rw [score_value,ite_eq_left mem]
  have agree (ell : ℕ) [Fact ell.Prime] (prime : Nat.Primes) (out : prime.val ∉ bad ell) :
      score ell prime.val = fixedRows (rep ell (Cyclic.F prime)) := by
    unfold score
    rw [score_value,ite_eq_right out]
  refine ⟨5 * (↑(cnt+cnt : ℕ) : ℝ),score,start,by positivity,?_⟩
  intro ell he large
  let _ : Fact ell.Prime := ⟨he⟩
  obtain ⟨few,clean,support,pairs⟩ := layers ell large
  have list : ShortList (bad ell) ell (cnt+cnt) := ⟨few.1.trans (Nat.le_add_right _ _),few.2⟩
  have indexLe (num : ℕ) [hu : Fact num.Prime] : (rowStab num).index ≤ num^4 := by
    rw [rowStab_index]
    exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right hu.out.pos (by decide))
  refine ⟨?_,?_,?_,?_⟩
  · intro prime hp notDvd
    let place : Nat.Primes := ⟨prime,hp.out⟩
    by_cases mem : prime ∈ bad ell
    · exact vanish ell place mem
    · exact (agree ell place mem).trans (support place mem notDvd)
  · refine orbit_of_quotient he.pos list clean (rowStab ell) (indexLe ell) _ (vanish ell) ?_
    intro prime out
    rw [agree ell prime out,rowStab_mass]
  · refine orbit_of_quotient he.pos list clean ⊥ (by rw [Subgroup.index_bot]; exact linear_dim) _ ?_ ?_
    · intro prime mem
      rw [vanish ell prime mem,zero_mul]
    · intro prime out
      rw [agree ell prime out,row_pair_mass]
  · intro other ho high ne
    let _ : Fact other.Prime := ⟨ho⟩
    obtain ⟨few',clean',_⟩ := layers other high
    have prod := clean_prod clean clean' (pairs other high ne)
    refine orbit_of_quotient (Nat.mul_pos he.pos ho.pos) (union_list he.pos ho.pos few few') prod
      ((rowStab ell).prod (rowStab other)) ?_ _ ?_ ?_
    · rw [Subgroup.index_prod,mul_pow]
      exact Nat.mul_le_mul (indexLe ell) (indexLe other)
    · intro prime mem
      rcases mem_union.mp mem with mem | mem
      · rw [vanish ell prime mem,zero_mul]
      · rw [vanish other prime mem,mul_zero]
    · intro prime out
      rw [agree ell prime (fun mem => out (mem_union_left _ mem)),
        agree other prime (fun mem => out (mem_union_right _ mem))]
      exact pair_mass _ _ _ (rowStab_mass _) (rowStab_mass _)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
