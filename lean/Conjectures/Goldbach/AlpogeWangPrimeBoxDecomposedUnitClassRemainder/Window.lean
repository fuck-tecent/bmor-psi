import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Mellin

open Finset
open scoped Classical
noncomputable section
namespace BoxClasses
variable {k : ℕ}

def ZeroLine : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def logs (X : ℕ) := 1+Real.log (2*(X:ℝ))

lemma logs_ge {X : ℕ} (hX : 1 ≤ X) : 1 ≤ logs X := by
  have h : (1:ℝ) ≤ 2*X := by exact_mod_cast (show 1 ≤ 2*X by omega)
  exact le_add_of_nonneg_right (Real.log_nonneg h)

def shortBound (C : ℝ) : Prop :=
  ∀ (X q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → 2 ≤ X → q ≤ X →
    ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ X →
      ‖∑ n ∈ (Ioc a b).filter Nat.Prime, χ (n : ZMod q)‖ ≤ C*Real.sqrt a*(logs X)^3

lemma short_of_zero (h : ZeroLine) : ∃ C : ℝ, 0 < C ∧ shortBound C := by
  obtain ⟨C, hC, hs⟩ := BoxClassInputs.inputGrhSingleMellinMainTerm h
  refine ⟨C, hC, ?_⟩
  intro X q _ χ hχ hX hq a b ha hab hb hbX
  have z := hs X a a b 0 q χ (by exact_mod_cast hX) (by exact_mod_cast ha)
    (by exact_mod_cast (show a ≤ 2*X by omega)) le_rfl (by exact_mod_cast hab)
    (by exact_mod_cast hb) (by exact_mod_cast hq) (by rw [abs_zero]; positivity)
  simpa [hχ, logs] using z

-- Any prime interval cut out by the product condition has ratio at most four.
-- Split at twice the first prime and retain that endpoint just once.
lemma prime_span {C D : ℝ} (hC : 0 < C) (hs : shortBound C)
    {X q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 2 ≤ X) (hq : q ≤ X) {a b : ℕ} (ha : a.Prime) (hab : a ≤ b)
    (hb : b ≤ 4*a) (hbX : b ≤ X) (hd : (b:ℝ) ≤ D) :
    ‖∑ n ∈ (Icc a b).filter Nat.Prime, χ (n : ZMod q)‖ ≤
      (1+2*C)*Real.sqrt D*(logs X)^3 := by
  have h1 : (1:ℝ) ≤ D := le_trans (by exact_mod_cast (show 1 ≤ b by have := ha.two_le; omega)) hd
  have h2 := logs_ge (show 1 ≤ X by omega)
  let c := min (2*a) b
  have hac : a ≤ c := by unfold c; omega
  have hcb : c ≤ b := min_le_right _ _
  have hdis : Disjoint ((Ioc a c).filter Nat.Prime) ((Ioc c b).filter Nat.Prime) := by
    refine disjoint_left.mpr ?_
    intro n hn hn'
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hn).1).2) (mem_Ioc.mp (mem_filter.mp hn').1).1
  have aux (s t : ℕ) (hs' : a ≤ s) (hst : s ≤ t) (ht : t ≤ 2*s) (htb : t ≤ b) :
      ‖∑ n ∈ (Ioc s t).filter Nat.Prime, χ (n : ZMod q)‖ ≤ C*Real.sqrt D*(logs X)^3 := by
    refine (hs X q χ hχ hX hq s t (ha.two_le.trans hs') hst ht (htb.trans hbX)).trans ?_
    have hsd : (s:ℝ) ≤ D := le_trans (by exact_mod_cast hst.trans htb) hd
    gcongr
  rw [Icc_eq_cons_Ioc hab, cons_eq_insert, filter_insert, ite_eq_left ha, sum_insert (by simp),
      ← Ioc_union_Ioc_eq_Ioc hac hcb, filter_union, sum_union hdis]
  have hleft := aux a c le_rfl hac (min_le_left _ _) hcb
  have hright := aux c b hac hcb (by unfold c; omega) le_rfl
  have hfirst : ‖χ (a : ZMod q)‖ ≤ Real.sqrt D*(logs X)^3 :=
    (χ.norm_le_one _).trans (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr h1) (one_le_pow₀ h2))
  refine (norm_add_le _ _).trans (le_trans (add_le_add hfirst
    ((norm_add_le _ _).trans (add_le_add hleft hright))) ?_)
  exact le_of_eq (by ring)

end BoxClasses
end
