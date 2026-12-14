import Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Filter

noncomputable section

def represented (p : ℕ) :=
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2

def select (points : Finset ℕ) (test : ℕ → Prop) : Finset ℕ :=
  @Finset.filter ℕ test (fun _ => Classical.propDecidable _) points

lemma mem_select {points : Finset ℕ} {test : ℕ → Prop} {p : ℕ} :
    p ∈ select points test ↔ p ∈ points ∧ test p := by
  classical
  exact mem_filter

def block (X : ℕ) := select (select (range (X+1)) represented) (fun p => X < 2*p)

def count (points : Finset ℕ) (test : ℕ → Prop) : ℝ := (select points test).card

def scale (X : ℕ) : ℝ := X / (Real.log X)^2

def index (b : ℤ) (p : ℕ) := (p-1) / orderOf (b : ZMod p)

def tail (b : ℤ) (bound : ℝ) (p : ℕ) :=
  ¬ (p : ℤ) ∣ b ∧ ∃ q : ℕ, q.Prime ∧ bound < q ∧ q ∣ index b p

def admissible (M a : ℕ) := 4 ≤ M ∧ 4 ∣ M ∧ a.Coprime M ∧ Nat.ModEq 4 a 1

def avoid (A B p : ℕ) := ∀ q : ℕ, q.Prime → A < q → q ≤ B → ¬ Nat.ModEq q p 1

def primes (A B : ℕ) := select (Ioc A B) Nat.Prime

lemma mem_primes {A B q : ℕ} : q ∈ primes A B ↔ (A < q ∧ q ≤ B) ∧ q.Prime := by
  rw [primes, mem_select, mem_Ioc]

lemma mem_block {X p : ℕ} : p ∈ block X ↔ p ≤ X ∧ X < 2*p ∧ represented p := by
  rw [block, mem_select, mem_select, mem_range, Nat.lt_succ_iff]
  tauto

lemma natRepresentation (p : ℕ) : represented p ↔
    p.Prime ∧ ∃ l m : ℕ, l.Prime ∧ p = l^2+m^2 := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨l, m, hl, he⟩
    refine ⟨l, m.natAbs, hl, ?_⟩
    have he' : (p : ℤ) = (l : ℤ)^2 + (m.natAbs : ℤ)^2 := by
      rw [Int.natCast_natAbs, sq_abs, he]
    exact_mod_cast he'
  · rintro ⟨l, m, hl, he⟩
    exact ⟨l, m, hl, by exact_mod_cast he⟩

lemma nonsquare {b : ℤ} (hb : ¬ IsSquare b.natAbs) : 1 < |b| ∧ ¬ IsSquare |b| := by
  have hlarge : 1 < b.natAbs := by
    by_contra! hsmall
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with hzero | hone
    · exact hb (by rw [hzero]; exact IsSquare.zero)
    · exact hb (by rw [hone]; exact IsSquare.one)
  rw [← Int.natCast_natAbs]
  refine ⟨by exact_mod_cast hlarge, ?_⟩
  rintro ⟨root, hroot⟩
  apply hb
  have heq := congrArg Int.natAbs hroot
  rw [Int.natAbs_natCast, Int.natAbs_mul] at heq
  exact ⟨root.natAbs, heq⟩

lemma primitiveCount (b : ℤ) (X : ℕ) : (by
    classical
    exact count (block X) (fun p => ¬ (p : ℤ) ∣ b ∧ orderOf (b : ZMod p) = p-1) =
      (((Ioc (X/2) X).filter (fun p =>
        (p.Prime ∧ ∃ l m : ℕ, l.Prime ∧ p = l^2+m^2) ∧
        IsUnit (b : ZMod p) ∧ orderOf (b : ZMod p) = p-1)).card : ℝ)) := by
  classical
  unfold count
  congr 2
  ext p
  rw [mem_select, mem_block, mem_filter, mem_Ioc, ← natRepresentation]
  by_cases hp : represented p
  · have : Fact p.Prime := ⟨hp.1⟩
    rw [isUnit_iff_ne_zero, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hhalf : X / 2 < p ↔ X < 2*p := by omega
    rw [hhalf]
    tauto
  · simp [hp]

end

end Conjectures.Goldbach.Anon12Artin_aux
