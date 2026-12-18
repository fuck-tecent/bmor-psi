import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/JacobiCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def jacobiResidue (N : ℕ) (a : ZMod N) : ℤ := jacobiSym (a.val : ℤ) N

theorem jacobiResidue_intCast (N : ℕ) [NeZero N] (a : ℤ) :
    jacobiResidue N (a : ZMod N) = jacobiSym a N := by
  unfold jacobiResidue
  rw [ZMod.val_intCast]
  exact (jacobiSym.mod_left a N).symm


noncomputable def jacobiCharacterInt (N : ℕ) [NeZero N] : DirichletCharacter ℤ N where
  toFun := jacobiResidue N
  map_one' := by simpa using jacobiResidue_intCast N 1
  map_mul' := by
    intro a b
    have hm : (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod N) = a * b := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    calc
      jacobiResidue N (a * b) = jacobiResidue N (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod N) :=
        congrArg (jacobiResidue N) hm.symm
      _ = jacobiSym ((a.val : ℤ) * (b.val : ℤ)) N := jacobiResidue_intCast N _
      _ = jacobiResidue N a * jacobiResidue N b := jacobiSym.mul_left _ _ _
  map_nonunit' := by
    intro a ha
    unfold jacobiResidue
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    intro hc
    have hcop : a.val.Coprime N := by simpa only [Int.gcd_natCast_natCast] using hc
    have hu := (ZMod.isUnit_iff_coprime a.val N).mpr hcop
    rw [ZMod.natCast_zmod_val] at hu
    exact ha hu

@[simp] theorem jacobiCharacterInt_intCast (N : ℕ) [NeZero N] (a : ℤ) :
    jacobiCharacterInt N (a : ZMod N) = jacobiSym a N := jacobiResidue_intCast N a

noncomputable def jacobiCharacter (N : ℕ) [NeZero N] : DirichletCharacter ℝ N :=
  (jacobiCharacterInt N).ringHomComp (Int.castRingHom ℝ)

@[simp] theorem jacobiCharacter_intCast (N : ℕ) [NeZero N] (a : ℤ) :
    jacobiCharacter N (a : ZMod N) = (jacobiSym a N : ℝ) := by
  simp [jacobiCharacter, MulChar.ringHomComp_apply]

@[simp] theorem jacobiCharacter_natCast (N : ℕ) [NeZero N] (a : ℕ) :
    jacobiCharacter N (a : ZMod N) = (jacobiSym (a : ℤ) N : ℝ) := by
  simpa only [Int.cast_natCast] using jacobiCharacter_intCast N (a : ℤ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/PrimeJacobiCharacter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem jacobiCharacterInt_prime (p : ℕ) [Fact p.Prime] :
    jacobiCharacterInt p = quadraticChar (ZMod p) := by
  apply MulChar.ext
  intro a
  have hcast : ((((a : ZMod p).val : ℤ) : ZMod p)) = (a : ZMod p) := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc
    jacobiCharacterInt p a = jacobiCharacterInt p ((((a : ZMod p).val : ℤ) : ZMod p)) :=
      congrArg (jacobiCharacterInt p) hcast.symm
    _ = jacobiSym ((a : ZMod p).val : ℤ) p := jacobiCharacterInt_intCast p _
    _ = legendreSym p ((a : ZMod p).val : ℤ) := (jacobiSym.legendreSym.to_jacobiSym p _).symm
    _ = quadraticChar (ZMod p) a := by rw [legendreSym, hcast]

theorem jacobiCharacter_prime_ne_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    jacobiCharacter p ≠ 1 := by
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hc
  intro he
  have hev := congrArg (fun χ : DirichletCharacter ℝ p => χ a) he
  have hneg : jacobiCharacter p a = -1 := by
    simp only [jacobiCharacter, MulChar.ringHomComp_apply, jacobiCharacterInt_prime]
    rw [ha]
    norm_num
  rw [hneg, MulChar.one_apply a.isUnit] at hev
  norm_num at hev

theorem jacobiCharacter_prime_primitive (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (jacobiCharacter p).IsPrimitive := by
  have hc := (jacobiCharacter p).conductor_dvd_level
  have hn : (jacobiCharacter p).conductor ≠ 1 := fun he =>
    jacobiCharacter_prime_ne_one p hp2 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he)
  exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hc).resolve_left hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/PublishedQuadraticSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def oddSquarefreeRange (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => Odd n ∧ Squarefree n

noncomputable def quadraticSieveSum (N : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ oddSquarefreeRange N, b n * (jacobiSym (n : ℤ) m : ℂ)

noncomputable def quadraticSieveEnergy (N : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ n ∈ oddSquarefreeRange N, ‖b n‖ ^ 2


def PublishedQuadraticLargeSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ b : ℕ → ℂ,
      (∑ m ∈ oddSquarefreeRange M, ‖quadraticSieveSum N b m‖ ^ 2) ≤
        C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) * quadraticSieveEnergy N b

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/SignedSquarefreeRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def signedSquarefreeRange (M : ℕ) : Finset ℤ :=
  (Finset.Icc (-(M : ℤ)) M).filter fun u => u ≠ 0 ∧ Squarefree u.natAbs

def quadraticSigns : Finset ℤ := {1, -1, 2, -2}

theorem signedSquarefreeRange_cover {M : ℕ} {u : ℤ}
    (hu : u ∈ signedSquarefreeRange M) :
    ∃ d ∈ quadraticSigns, ∃ v ∈ oddSquarefreeRange M, d * (v : ℤ) = u := by
  obtain ⟨huI, hu0, hsf⟩ := Finset.mem_filter.mp hu
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp huI
  have hn0 : 0 < u.natAbs := Int.natAbs_pos.mpr hu0
  have hnM : u.natAbs ≤ M := by
    have : (u.natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hlo, hhi⟩
    exact_mod_cast this
  have hsign : (u.natAbs : ℤ) = u ∨ -(u.natAbs : ℤ) = u := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 u with hp | hn
    · exact Or.inl (abs_of_nonneg hp)
    · exact Or.inr (by rw [abs_of_nonpos hn, neg_neg])
  by_cases ho : Odd u.natAbs
  · have hv : u.natAbs ∈ oddSquarefreeRange M :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn0, hnM⟩, ho, hsf⟩
    rcases hsign with hp | hn
    · exact ⟨1, by simp [quadraticSigns], u.natAbs, hv, by simpa using hp⟩
    · exact ⟨-1, by simp [quadraticSigns], u.natAbs, hv, by simpa using hn⟩
  · have he : 2 ∣ u.natAbs := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    obtain ⟨v, hv⟩ := he
    have hsfv : Squarefree (2 * v) := hv ▸ hsf
    have hov : Odd v := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hsfv)
    have hvM : v ∈ oddSquarefreeRange M := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hov, hsfv.of_mul_right⟩ <;>
        omega
    have hcast : (u.natAbs : ℤ) = 2 * v := by exact_mod_cast hv
    rcases hsign with hp | hn
    · exact ⟨2, by simp [quadraticSigns], v, hvM, by rw [← hcast, hp]⟩
    · exact ⟨-2, by simp [quadraticSigns], v, hvM, by rw [show (-2 : ℤ) * v = -(2 * v) by ring, ← hcast, hn]⟩

theorem sum_signedSquarefreeRange_le (M : ℕ) (f : ℤ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ u ∈ signedSquarefreeRange M, f u) ≤
      ∑ d ∈ quadraticSigns, ∑ v ∈ oddSquarefreeRange M, f (d * v) := by
  let S := quadraticSigns.product (oddSquarefreeRange M)
  let g : ℤ × ℕ → ℤ := fun z => z.1 * z.2
  have hsub : signedSquarefreeRange M ⊆ S.image g := by
    intro u hu
    obtain ⟨d, hd, v, hv, h⟩ := signedSquarefreeRange_cover hu
    exact Finset.mem_image.mpr ⟨(d, v), Finset.mem_product.mpr ⟨hd, hv⟩, h⟩
  calc
    _ ≤ ∑ u ∈ S.image g, f u := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hf u)
    _ ≤ ∑ z ∈ S, f (g z) := Finset.sum_image_le_of_nonneg (fun z _ => hf z)
    _ = _ := by simp [S, g, Finset.sum_product]

end Ostmann

end OAI

end
