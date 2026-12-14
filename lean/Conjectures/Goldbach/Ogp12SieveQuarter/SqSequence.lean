import Conjectures.Goldbach.Ogp12SieveShift.SsBasis

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def sqA (X : ℕ) := (ssA 1 X).filter fun p => p % 8 = 5

def sqN (p : ℕ) := (p-1)/4

def sqE (X d : ℕ) :=
  |(((sqA X).filter (fun p => d ∣ sqN p)).card : ℝ) -
    ssBase X / 2 * (∏ p ∈ d.primeFactors, ssG 1 p)|

def sqTail (X : ℕ) (D : ℝ) :=
  ∑ d ∈ (Icc 1 ⌊D⌋₊).filter Squarefree, tau d * sqE X d

lemma sqA_mem {X p : ℕ} : p ∈ sqA X ↔
    p ≤ X ∧ p.Prime ∧ (∃ u v : ℕ, Nat.Prime u ∧ p = u^2 + v^2) ∧ p % 8 = 5 := by
  rw [sqA, mem_filter, ssA_mem]
  change (_ ∧ _ ∧ _ ∧ 1 < p) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨hx,hp,hu,_⟩,he⟩
    exact ⟨hx,hp,hu,he⟩
  · rintro ⟨hx,hp,hu,he⟩
    exact ⟨⟨hx,hp,hu,hp.one_lt⟩,he⟩

lemma sqN_pos {X p : ℕ} (hp : p ∈ sqA X) : 0 < sqN p := by
  have := (sqA_mem.mp hp).2.2.2
  unfold sqN
  omega

lemma sqN_odd {X p : ℕ} (hp : p ∈ sqA X) : ¬2 ∣ sqN p := by
  have := (sqA_mem.mp hp).2.2.2
  unfold sqN
  omega

lemma sqN_cast {X p : ℕ} (hp : p ∈ sqA X) : 4 * (sqN p : ℤ) = (p : ℤ)-1 := by
  have := (sqA_mem.mp hp).2.2.2
  unfold sqN
  omega

lemma sqN_le {X p : ℕ} (hp : p ∈ sqA X) : sqN p ≤ X := by
  have := (sqA_mem.mp hp).1
  unfold sqN
  omega

lemma sqN_inj (X : ℕ) : Set.InjOn sqN ↑(sqA X) := by
  intro a ha b hb he
  have h1 := sqN_cast ha
  have h2 := sqN_cast hb
  omega

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
