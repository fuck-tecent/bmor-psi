import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/- Adapted for arbitrary finite fields from WeilLFunction by CGandGameEngineLearner
in goldbach-proofs, revision a072e191a07007f91e275db3e3d1749b639c61e7,
Apache-2.0, via BlomerPascadi2026BilinearKloostermanExceptional. -/
namespace GHThree
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical
lemma natDegree_pos_of_monic_irred {F : Type*} [Field F] {P : F[X]} (hm : P.Monic)
    (hi : Irreducible P) : 0 < P.natDegree := by
  by_contra h0
  have hd0 : P.natDegree = 0 := by omega
  have hlead : P.leadingCoeff = 1 := hm.leadingCoeff
  rw [← coeff_natDegree, hd0] at hlead
  have hP1 : P = 1 := by rw [eq_C_of_natDegree_eq_zero hd0, hlead, C_1]
  exact hi.not_isUnit (hP1 ▸ isUnit_one)


lemma coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

lemma eval_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]


def monicOfVec {F : Type*} [CommRing F] (n : ℕ) (v : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

lemma monicOfVec_natDegree_low {F : Type*} [CommRing F] (n : ℕ) (v : Fin n → F) :
    (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, degree_zero]
    exact WithBot.bot_lt_coe 0
  · refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
    intro i _
    exact (degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

lemma monicOfVec_monic {F : Type*} [CommRing F] [Nontrivial F] (n : ℕ) (v : Fin n → F) :
    (monicOfVec n v).Monic := by
  unfold monicOfVec
  have hlt : (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).degree < (X ^ n : F[X]).degree := by
    rw [degree_X_pow n]
    exact monicOfVec_natDegree_low n v
  exact (monic_X_pow n).add_of_left hlt

lemma monicOfVec_natDegree {F : Type*} [CommRing F] [Nontrivial F] (n : ℕ) (v : Fin n → F) :
    (monicOfVec n v).natDegree = n := by
  have hlt := monicOfVec_natDegree_low n v
  have hdegX : (X ^ n : F[X]).degree = (n : WithBot ℕ) := degree_X_pow n
  have hdeg : (monicOfVec n v).degree = (n : WithBot ℕ) := by
    unfold monicOfVec
    rw [degree_add_eq_left_of_degree_lt (hlt.trans_eq hdegX.symm), hdegX]
  exact natDegree_eq_of_degree_eq_some hdeg

lemma monicOfVec_coeff {F : Type*} [CommRing F] (n : ℕ) (v : Fin n → F) (i : Fin n) :
    (monicOfVec n v).coeff (i : ℕ) = v i := by
  unfold monicOfVec
  rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h i.isLt.ne), zero_add,
    coeff_finset_sum']
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.val_ne_of_ne hji.symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma monicOfVec_injective {F : Type*} [CommRing F] (n : ℕ) :
    Function.Injective (monicOfVec n : (Fin n → F) → F[X]) := by
  intro v w h
  ext i
  have := congrArg (fun p : F[X] => p.coeff (i : ℕ)) h
  simpa [monicOfVec_coeff] using this

lemma eq_monicOfVec {F : Type*} [CommRing F] [Nontrivial F] {g : F[X]} (hg : g.Monic) :
    g = monicOfVec g.natDegree (fun i => g.coeff (i : ℕ)) := by
  ext k
  by_cases hk : k < g.natDegree
  · let i : Fin g.natDegree := ⟨k, hk⟩
    exact (monicOfVec_coeff g.natDegree (fun j => g.coeff (j : ℕ)) i).symm
  · have hge : g.natDegree ≤ k := Nat.le_of_not_lt hk
    have hgm : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).Monic :=
      monicOfVec_monic _ _
    have hgd : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).natDegree = g.natDegree :=
      monicOfVec_natDegree _ _
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have h1 : g.coeff g.natDegree = 1 := hg.leadingCoeff
      have h2 : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).coeff g.natDegree = 1 := by
        have h2' : (monicOfVec g.natDegree (fun j => g.coeff (j : ℕ))).leadingCoeff = 1 :=
          hgm.leadingCoeff
        rwa [leadingCoeff, hgd] at h2'
      rw [h1, h2]
    · rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_eq_zero_of_natDegree_lt (hgd.symm ▸ hgt)]

variable {F : Type} [Field F] [Fintype F]

def Lcoeff (w : F[X] →* ℂ) (n : ℕ) : ℂ :=
  ∑ v : Fin n → F, w (monicOfVec n v)
variable (F) in
def irredMonicsUpTo (K : ℕ) : Finset F[X] :=
  ((Finset.Icc 1 K).biUnion fun d =>
    (Finset.univ : Finset (Fin d → F)).image (monicOfVec d)).filter Irreducible

lemma mem_irredMonicsUpTo {K : ℕ} {P : F[X]} :
    P ∈ irredMonicsUpTo F K ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ K := by
  simp only [irredMonicsUpTo, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, hd, v, rfl⟩, hPi⟩
    exact ⟨monicOfVec_monic d v, hPi, (monicOfVec_natDegree d v).symm ▸ hd.2⟩
  · rintro ⟨hPm, hPi, hle⟩
    have hpos : 0 < P.natDegree := natDegree_pos_of_monic_irred hPm hPi
    exact ⟨⟨P.natDegree, ⟨hpos, hle⟩, fun i => P.coeff (i : ℕ), (eq_monicOfVec hPm).symm⟩, hPi⟩

variable (F) in
def irredMonicsDividing (k : ℕ) : Finset F[X] :=
  ((Finset.Icc 1 k).biUnion fun d =>
    (Finset.univ : Finset (Fin d → F)).image (monicOfVec d)).filter
    fun P => Irreducible P ∧ P.natDegree ∣ k

lemma mem_irredMonicsDividing {k : ℕ} (hk : 1 ≤ k)
    {P : F[X]} :
    P ∈ irredMonicsDividing F k ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ k := by
  simp only [irredMonicsDividing, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, _, v, rfl⟩, hP, hd⟩
    exact ⟨monicOfVec_monic d v, hP, hd⟩
  · rintro ⟨hPm, hPi, hd⟩
    have hpos : 0 < P.natDegree := natDegree_pos_of_monic_irred hPm hPi
    have hle : P.natDegree ≤ k := Nat.le_of_dvd hk hd
    refine ⟨⟨P.natDegree, ⟨hpos, hle⟩, fun i => P.coeff (i : ℕ), (eq_monicOfVec hPm).symm⟩,
      hPi, hd⟩


end
end GHThree
