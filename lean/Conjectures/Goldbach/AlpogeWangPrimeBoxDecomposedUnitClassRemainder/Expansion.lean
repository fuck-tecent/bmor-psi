import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Fibers
import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Projection

open Finset
open scoped Classical
noncomputable section
namespace BoxClasses
variable {k : ℕ}

variable {X Z l u q : ℕ} [NeZero q]

def stock (k X Z : ℕ) := (box k (primes X Z)).filter (fun p => Z * mult p ≤ X)

lemma expand (χ : DirichletCharacter ℂ q)
    (score : (Fin (k+1) → ℝ) → ℝ) (hu : u ≤ X) :
    (∑ n ∈ Ioc l u, χ (n:ZMod q) * (value (k+1) X Z score n:ℂ)) =
    (Real.log (X:ℝ):ℂ) * ∑ p ∈ stock k X Z, ∑ a ∈ slice p X Z l u,
      χ ((mult p*a:ℕ):ZMod q) * (score (coord p a):ℂ) := by
  let f (v : Fin (k+1) → ℕ) (n : ℕ) :=
    χ (n:ZMod q) * (score (fun i => Real.log (v i:ℝ)/Real.log (n:ℝ)):ℂ)
  have he (n : ℕ) : χ (n:ZMod q) * (value (k+1) X Z score n:ℂ) =
      (Real.log (X:ℝ):ℂ) * ∑ p ∈ box (k+1) (primes X Z),
        if StrictMono p ∧ (∏ i, p i)=n then f p n else 0 := by
    unfold value f
    rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_left_comm, Finset.mul_sum (s := filter _ _),
       Finset.sum_filter]
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_comm, sum_box]
  congr 1
  have all (p : Fin k → ℕ) :
      (∑ a ∈ primes X Z, ∑ n ∈ Ioc l u,
        if StrictMono (append p a) ∧ (∏ i, append p a i)=n then f (append p a) n else 0) =
      ∑ a ∈ slice p X Z l u, χ ((mult p*a:ℕ):ZMod q) * (score (coord p a):ℂ) := by
    unfold slice
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases hs : StrictMono (append p a)
    · simp only [prod_append, hs, true_and, sum_ite_eq, f]
      rfl
    · simp [hs]
  simp_rw [all]
  symm
  refine Finset.sum_subset (filter_subset _ _) ?_
  intro p hp hn
  have hl : ¬ Z * mult p ≤ X := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
  apply sum_eq_zero
  intro a ha
  obtain ⟨hpr,_,hw⟩ := mem_filter.mp ha
  have hza := (mem_Icc.mp (mem_filter.mp hpr).1).1
  exfalso
  apply hl
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ hza).trans ((mem_Ioc.mp hw).2.trans hu)

lemma vanish (hq : q < Z) {n : ℕ} (hn : ¬ n.Coprime q) (score : (Fin k → ℝ) → ℝ) :
    value k X Z score n = 0 := by
  unfold value
  suffices he : ((box k (primes X Z)).filter (fun p => StrictMono p ∧ (∏ i, p i)=n)) = ∅ by
    rw [he, sum_empty, mul_zero]
  apply eq_empty_of_forall_notMem
  intro p h
  obtain ⟨hp,_,hm⟩ := mem_filter.mp h
  apply hn
  rw [← hm, Nat.coprime_prod_left_iff]
  intro i _
  have hpr := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  apply hpr.2.coprime_iff_not_dvd.mpr
  exact fun hd => (hq.trans_le (mem_Icc.mp hpr.1).1).not_ge (Nat.le_of_dvd (NeZero.pos _) hd)

lemma project {U : ℝ} (hU : 0 ≤ U) (r : (ZMod q)ˣ) (S : Finset ℕ) (V : ℕ → ℝ)
    (hzero : ∀ n, ¬ n.Coprime q → V n = 0)
    (htwist : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ S, χ (n:ZMod q)*(V n:ℂ)‖ ≤ U) :
    |(∑ n ∈ S.filter (fun (n : ℕ) => (n : ZMod q)=(r : ZMod q)), V n) -
      (∑ n ∈ S, V n)/(q.totient:ℝ)| ≤ U := by
  let T := S.filter (fun n => n.Coprime q)
  let chars := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  have drop (g : ℕ → ℂ) (hg : ∀ n, V n = 0 → g n = 0) : ∑ n ∈ T, g n = ∑ n ∈ S, g n := by
    apply sum_subset (filter_subset _ _)
    intro n hn h
    exact hg n (hzero n (fun hc => h (mem_filter.mpr ⟨hn,hc⟩)))
  have hid := BoxClassInputs.inputUnitResidueCenteredCharacterIdentity q r T
      (fun n => (V n:ℂ)) (fun n hn => (mem_filter.mp hn).2)
  rw [Finset.sum_filter, drop _ (by intro n hn; simp [hn]), drop _ (by intro n hn; simp [hn])] at hid
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum, sum_filter, hid, norm_div,
    Complex.norm_natCast]
  have hc : chars.card ≤ q.totient := by
    refine Finset.card_erase_le.trans ?_
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hq : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ ∑ _χ ∈ chars, U := by
      apply norm_sum_le_of_le
      intro χ hχ
      rw [norm_mul, norm_star, drop _ (by intro n hn; simp [hn])]
      exact (mul_le_mul (χ.norm_le_one _) (htwist χ (mem_erase.mp hχ).1) (norm_nonneg _)
        zero_le_one).trans (one_mul U).le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm U]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hU

end BoxClasses
end
