import Mathlib
import Conjectures.PlanarJacobian.LineBezout
import Conjectures.PlanarJacobian.RedLineCollisionBudget.SingleLine
import Conjectures.PlanarJacobian.RedLineCollisionBudget.Luroth
import Conjectures.PlanarJacobian.RedLineCollisionBudget.AffineBezout

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetMain

open MvPolynomial
open Conjectures.PlanarJacobian.RedLineCollisionBudgetBezout

private lemma fin2_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | n
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma eval_restrictLine (a v : Fin 2 → ℂ) (P : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    (LineBezoutProof.restrictLine a v P).eval t =
      MvPolynomial.eval (fun j => a j + t * v j) P := by
  unfold LineBezoutProof.restrictLine
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, hp]
    ring

private lemma natDegree_derivative_charZero {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  refine le_antisymm (Polynomial.natDegree_derivative_le p) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp]
  have hp0 : p ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hp; omega
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show p.natDegree - 1 + 1 ≠ 0 by omega)
  exact mul_ne_zero hlc hcast

private lemma exists_collision_on_line (F : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (hJ : IsUnit (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
      MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)))
    (hnotInv : ¬ ∃ G : Fin 2 → MvPolynomial (Fin 2) ℂ,
      (fun i => MvPolynomial.bind₁ F (G i)) = MvPolynomial.X ∧
      (fun i => MvPolynomial.bind₁ G (F i)) = MvPolynomial.X)
    (a v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ s t : ℂ, s ≠ t ∧
      (LineBezoutProof.restrictLine a v (F 0)).eval s =
        (LineBezoutProof.restrictLine a v (F 0)).eval t ∧
      (LineBezoutProof.restrictLine a v (F 1)).eval s =
        (LineBezoutProof.restrictLine a v (F 1)).eval t := by
  by_contra hno
  push Not at hno
  apply hnotInv
  have hsl := Conjectures.PlanarJacobian.RedLineCollisionBudget.single_line_theorem ℂ
  have hinj : Function.Injective (fun (t : ℂ) (i : Fin 2) =>
      MvPolynomial.eval (fun j => a j + t * v j) (F i)) := by
    intro s t hst
    by_contra hne
    have h0 : (LineBezoutProof.restrictLine a v (F 0)).eval s =
        (LineBezoutProof.restrictLine a v (F 0)).eval t := by
      rw [eval_restrictLine, eval_restrictLine]
      exact congrFun hst 0
    have h1 : (LineBezoutProof.restrictLine a v (F 1)).eval s =
        (LineBezoutProof.restrictLine a v (F 1)).eval t := by
      rw [eval_restrictLine, eval_restrictLine]
      exact congrFun hst 1
    exact hno s t hne h0 h1
  exact hsl F a v hv hJ hinj

private lemma natDegree_ne_one_of_collision {p : Polynomial ℂ} {s t : ℂ}
    (hst : s ≠ t) (heval : p.eval s = p.eval t) : p.natDegree ≠ 1 := by
  intro h1
  have hp : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hc1 : p.coeff 1 ≠ 0 := by
    rw [← h1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at h1; omega)
  rw [hp] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at heval
  have hmul : p.coeff 1 * (s - t) = 0 := by linear_combination heval
  exact hst (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1))

private lemma two_le_natDegree_of_tangent_collision {f g : Polynomial ℂ}
    (htan : ∀ t : ℂ, ¬ (f.derivative.eval t = 0 ∧ g.derivative.eval t = 0))
    {s t : ℂ} (hst : s ≠ t) (hf : f.eval s = f.eval t) (hg : g.eval s = g.eval t) :
    2 ≤ f.natDegree ∧ 2 ≤ g.natDegree := by
  have hf1 : f.natDegree ≠ 1 := natDegree_ne_one_of_collision hst hf
  have hg1 : g.natDegree ≠ 1 := natDegree_ne_one_of_collision hst hg
  have hnot0 : ∀ p q : Polynomial ℂ,
      (∀ u : ℂ, ¬ (p.derivative.eval u = 0 ∧ q.derivative.eval u = 0)) →
      q.natDegree ≠ 1 → p.natDegree ≠ 0 := by
    intro p q htu hq1 hp0
    have hpd : p.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
    have hq_no_root : ∀ u : ℂ, q.derivative.eval u ≠ 0 := fun u hu =>
      htu u ⟨by simp [hpd], hu⟩
    have hqd_deg0 : q.derivative.natDegree = 0 := by
      by_contra hne0
      have hpos : 0 < q.derivative.natDegree := Nat.pos_of_ne_zero hne0
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_root q.derivative
        (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hne0; exact hne0 rfl)]; exact_mod_cast hne0)
      exact hq_no_root u hu
    have hqd_ne : q.derivative ≠ 0 := fun h0 => hq_no_root 0 (by simp [h0])
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra hlt
      have hq0 : q.natDegree = 0 := by omega
      apply hqd_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C]
    have hq_eq1 : q.natDegree = 1 := by
      have hchar : q.derivative.natDegree = q.natDegree - 1 :=
        natDegree_derivative_charZero hq_pos
      omega
    exact hq1 hq_eq1
  have hf0 : f.natDegree ≠ 0 := hnot0 f g htan hg1
  have hg0 : g.natDegree ≠ 0 := hnot0 g f (fun u ⟨h1, h2⟩ => htan u ⟨h2, h1⟩) hf1
  omega

private lemma coeff_finset_sum_mv {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (e : Fin 2 →₀ ℕ) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  exact map_sum (MvPolynomial.lcoeff ℂ e) f s

private lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma diff_totalDegree (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) :
    (LineBezoutProof.diff p).totalDegree = p.natDegree - 1 := by
  have hle : (LineBezoutProof.diff p).totalDegree ≤ p.natDegree - 1 := by
    unfold LineBezoutProof.diff
    apply totalDegree_finset_sum_le
    intro n hn
    have hn_le : n ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
    apply totalDegree_finset_sum_le
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow,
      MvPolynomial.totalDegree_X_pow]
    omega
  have hge : p.natDegree - 1 ≤ (LineBezoutProof.diff p).totalDegree := by
    let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 (p.natDegree - 1)
    have hcoeff : (LineBezoutProof.diff p).coeff e0 = p.coeff p.natDegree := by
      unfold LineBezoutProof.diff
      rw [coeff_finset_sum_mv]
      rw [Finset.sum_eq_single p.natDegree]
      · rw [coeff_finset_sum_mv]
        rw [Finset.sum_eq_single (p.natDegree - 1)]
        · have hmon : MvPolynomial.C (p.coeff p.natDegree) *
              MvPolynomial.X (0 : Fin 2) ^ (p.natDegree - 1) *
              MvPolynomial.X (1 : Fin 2) ^ (p.natDegree - 1 - (p.natDegree - 1)) =
              MvPolynomial.monomial e0 (p.coeff p.natDegree) := by
            rw [Nat.sub_self, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]
        · intro i hi hne
          have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
          have hmon : MvPolynomial.C (p.coeff p.natDegree) *
              MvPolynomial.X (0 : Fin 2) ^ i *
              MvPolynomial.X (1 : Fin 2) ^ (p.natDegree - 1 - i) =
              MvPolynomial.monomial (Finsupp.single 0 i +
                Finsupp.single 1 (p.natDegree - 1 - i)) (p.coeff p.natDegree) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial]
          have hne_e : Finsupp.single (0 : Fin 2) i +
              Finsupp.single (1 : Fin 2) (p.natDegree - 1 - i) ≠ e0 := by
            intro heq
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            simp [e0] at h0
            exact hne h0
          simp only [hne_e, ↓reduceIte]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro n hn hne
        have hn_le : n ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
        rw [coeff_finset_sum_mv]
        apply Finset.sum_eq_zero
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hmon : MvPolynomial.C (p.coeff n) *
            MvPolynomial.X (0 : Fin 2) ^ i *
            MvPolynomial.X (1 : Fin 2) ^ (n - 1 - i) =
            MvPolynomial.monomial (Finsupp.single 0 i +
              Finsupp.single 1 (n - 1 - i)) (p.coeff n) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial]
        have hne_e : Finsupp.single (0 : Fin 2) i +
            Finsupp.single (1 : Fin 2) (n - 1 - i) ≠ e0 := by
          intro heq
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp [e0] at h0 h1
          omega
        simp only [hne_e, ↓reduceIte]
      · intro hnot
        have hp0 : p ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hp; omega
        exact absurd (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)) hnot
    have hp0 : p ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hp; omega
    have he0_mem : e0 ∈ (LineBezoutProof.diff p).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hsum : e0.sum (fun _ k => k) = p.natDegree - 1 := by
      rw [Finsupp.sum_single_index rfl]
    rw [← hsum]
    exact MvPolynomial.le_totalDegree he0_mem
  exact le_antisymm hle hge

private def evalX0 : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private def evalX1 : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

private lemma X_sub_Y_mul_diff (p : Polynomial ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.X 1) * LineBezoutProof.diff p =
      evalX0 p - evalX1 p := by
  classical
  have h0 : evalX0 p =
      ∑ n ∈ p.support, MvPolynomial.C (p.coeff n) * MvPolynomial.X 0 ^ n := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) p = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  have h1 : evalX1 p =
      ∑ n ∈ p.support, MvPolynomial.C (p.coeff n) * MvPolynomial.X 1 ^ n := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) p = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  unfold LineBezoutProof.diff
  rw [h0, h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp_rw [mul_assoc (MvPolynomial.C (p.coeff n))]
  rw [← Finset.mul_sum, ← mul_sub, ← geom_sum₂_mul (MvPolynomial.X 0) (MvPolynomial.X 1) n]
  ring

private lemma ratFunc_X_ratio_of_adjoin_top (f g : Polynomial ℂ)
    (htop : IntermediateField.adjoin ℂ
      ({algebraMap (Polynomial ℂ) (RatFunc ℂ) f,
        algebraMap (Polynomial ℂ) (RatFunc ℂ) g} : Set (RatFunc ℂ)) = ⊤) :
    ∃ A B : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval ![f, g] B ≠ 0 ∧
      MvPolynomial.aeval ![f, g] A = Polynomial.X * MvPolynomial.aeval ![f, g] B := by
  let ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  let S : Subalgebra ℂ (RatFunc ℂ) := Algebra.adjoin ℂ ({ι f, ι g} : Set (RatFunc ℂ))
  let Fr : IntermediateField ℂ (RatFunc ℂ) := {
    carrier := {z : RatFunc ℂ | ∃ u ∈ S, ∃ v ∈ S, v ≠ 0 ∧ z = u / v}
    mul_mem' := by
      rintro _ _ ⟨u₁, hu₁, v₁, hv₁, hv₁0, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, hv₂0, rfl⟩
      exact ⟨u₁ * u₂, S.mul_mem hu₁ hu₂, v₁ * v₂, S.mul_mem hv₁ hv₂, mul_ne_zero hv₁0 hv₂0,
        by ring⟩
    one_mem' := ⟨1, S.one_mem, 1, S.one_mem, one_ne_zero, by simp⟩, add_mem' := by
      rintro _ _ ⟨u₁, hu₁, v₁, hv₁, hv₁0, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, hv₂0, rfl⟩
      exact ⟨u₁ * v₂ + u₂ * v₁, S.add_mem (S.mul_mem hu₁ hv₂) (S.mul_mem hu₂ hv₁),
        v₁ * v₂, S.mul_mem hv₁ hv₂, mul_ne_zero hv₁0 hv₂0, by field_simp [hv₁0, hv₂0]⟩
    zero_mem' := ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp⟩
    algebraMap_mem' := fun c =>
      ⟨algebraMap ℂ (RatFunc ℂ) c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by simp⟩
    inv_mem' := by
      rintro _ ⟨u, hu, v, hv, hv0, rfl⟩
      by_cases hu0 : u = 0
      · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [hu0]⟩
      · exact ⟨v, hv, u, hu, hu0, by simp [inv_div]⟩
  }
  have hle : IntermediateField.adjoin ℂ ({ι f, ι g} : Set (RatFunc ℂ)) ≤ Fr := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (rfl | rfl)
    · exact ⟨ι f, Algebra.subset_adjoin (by simp), 1, S.one_mem, one_ne_zero, by simp⟩
    · exact ⟨ι g, Algebra.subset_adjoin (by simp), 1, S.one_mem, one_ne_zero, by simp⟩
  have hX_mem : (RatFunc.X : RatFunc ℂ) ∈ Fr := hle (by rw [htop]; trivial)
  rcases hX_mem with ⟨u, hu, v, hv, hv0, hX_eq⟩
  have hrange : S ≤ (MvPolynomial.aeval ![ι f, ι g]).range := by
    apply Algebra.adjoin_le
    rintro z (rfl | rfl)
    · exact ⟨MvPolynomial.X 0, by simp⟩
    · exact ⟨MvPolynomial.X 1, by simp⟩
  obtain ⟨A, hA⟩ := hrange hu
  obtain ⟨B, hB⟩ := hrange hv
  change MvPolynomial.aeval ![ι f, ι g] A = u at hA
  change MvPolynomial.aeval ![ι f, ι g] B = v at hB
  have hcomm : ∀ U : MvPolynomial (Fin 2) ℂ,
      ι (MvPolynomial.aeval ![f, g] U) = MvPolynomial.aeval ![ι f, ι g] U := by
    intro U
    induction U using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C]
      change algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = algebraMap ℂ (RatFunc ℂ) c
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      apply congrArg (MvPolynomial.aeval ![ι f, ι g] p * ·)
      rcases fin2_or i with rfl | rfl
      · rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
      · rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  refine ⟨A, B, ?_, ?_⟩
  · intro hB0
    apply hv0
    rw [← hB, ← hcomm B, hB0, map_zero]
  · apply hι_inj
    rw [hcomm A, hA, map_mul, hcomm B, hB]
    have hX_alg : ι Polynomial.X = RatFunc.X := rfl
    rw [hX_alg, hX_eq, div_mul_cancel₀ _ hv0]

private lemma evalX0_sub_evalX1_dvd (H : MvPolynomial (Fin 2) ℂ) (f g : Polynomial ℂ)
    (hf : H ∣ evalX0 f - evalX1 f) (hg : H ∣ evalX0 g - evalX1 g)
    (U : MvPolynomial (Fin 2) ℂ) :
    H ∣ evalX0 (MvPolynomial.aeval ![f, g] U) - evalX1 (MvPolynomial.aeval ![f, g] U) := by
  induction U using MvPolynomial.induction_on with
  | C c =>
    have h0 : evalX0 (Polynomial.C c) = MvPolynomial.C c := by simp [evalX0]
    have h1 : evalX1 (Polynomial.C c) = MvPolynomial.C c := by simp [evalX1]
    simp [h0, h1]
  | add p q hp hq =>
    simp only [map_add]
    have heq : evalX0 (aeval ![f, g] p) + evalX0 (aeval ![f, g] q) -
        (evalX1 (aeval ![f, g] p) + evalX1 (aeval ![f, g] q)) =
        (evalX0 (aeval ![f, g] p) - evalX1 (aeval ![f, g] p)) +
        (evalX0 (aeval ![f, g] q) - evalX1 (aeval ![f, g] q)) := by ring
    rw [heq]
    exact dvd_add hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have hXi : H ∣ evalX0 (![f, g] i) - evalX1 (![f, g] i) := by
      fin_cases i
      · exact hf
      · exact hg
    have heq : evalX0 (aeval ![f, g] p) * evalX0 (![f, g] i) -
        evalX1 (aeval ![f, g] p) * evalX1 (![f, g] i) =
        (evalX0 (aeval ![f, g] p) - evalX1 (aeval ![f, g] p)) * evalX0 (![f, g] i) +
        evalX1 (aeval ![f, g] p) * (evalX0 (![f, g] i) - evalX1 (![f, g] i)) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hXi _)

private lemma irreducible_X0_sub_X1 :
    Irreducible (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
  rw [← irreducible_map_ringEquiv toPoly2]
  have hmap : toPoly2 (MvPolynomial.X 0 - MvPolynomial.X 1) =
      -(Polynomial.X - Polynomial.C Polynomial.X) := by
    change toPoly2Hom (MvPolynomial.X 0 - MvPolynomial.X 1) = _
    simp only [map_sub, toPoly2Hom, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hmap]
  have hirr : Irreducible (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) := by
    have hmon : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)).Monic :=
      Polynomial.monic_X_sub_C _
    have hdeg1 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    refine ⟨fun hu => by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun hz => by rw [hz, zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun hz => by rw [hz, mul_zero] at hab; exact hmon.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg1]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
      have ha_lc : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha_deg]
      rw [ha_lc]
      have hu : IsUnit a.leadingCoeff :=
        ⟨⟨a.leadingCoeff, b.leadingCoeff, hlc, by rw [mul_comm, hlc]⟩, rfl⟩
      exact hu.map Polynomial.C.toMonoidHom
    · right
      have hb_deg : b.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
      have hb_lc : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb_deg]
      rw [hb_lc]
      have hu : IsUnit b.leadingCoeff :=
        ⟨⟨b.leadingCoeff, a.leadingCoeff, by rw [mul_comm, hlc], hlc⟩, rfl⟩
      exact hu.map Polynomial.C.toMonoidHom
  exact ⟨fun hu => hirr.not_isUnit (by simpa using hu.neg), fun a b hab => by
    have hmul : Polynomial.X - Polynomial.C Polynomial.X = (-a) * b := by linear_combination -hab
    rcases hirr.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl (by simpa using ha.neg)
    · exact Or.inr hb⟩

private lemma diff_coprime (f g : Polynomial ℂ) (hf2 : 2 ≤ f.natDegree) (_hg2 : 2 ≤ g.natDegree)
    (htan : ∀ t : ℂ, ¬ (f.derivative.eval t = 0 ∧ g.derivative.eval t = 0)) :
    ∀ H : MvPolynomial (Fin 2) ℂ, Irreducible H →
      H ∣ LineBezoutProof.diff f → H ∣ LineBezoutProof.diff g → False := by
  intro H hHirr hHf hHg
  have htop : IntermediateField.adjoin ℂ
      ({algebraMap (Polynomial ℂ) (RatFunc ℂ) f,
        algebraMap (Polynomial ℂ) (RatFunc ℂ) g} : Set (RatFunc ℂ)) = ⊤ := by
    by_contra hnot_top
    obtain ⟨v, A, B, hv2, hf_eq, hg_eq⟩ :=
      Conjectures.PlanarJacobian.RedLineCollisionBudgetLuroth.poly_luroth_gen f g hnot_top
    have hvd_deg : v.derivative.natDegree = v.natDegree - 1 :=
      natDegree_derivative_charZero (by omega)
    have hvd_ne : v.derivative ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hvd_deg; omega
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root v.derivative
      (by rw [Polynomial.degree_eq_natDegree hvd_ne]; exact_mod_cast (by omega : v.derivative.natDegree ≠ 0))
    have hfd : f.derivative.eval t₀ = 0 := by
      rw [hf_eq, Polynomial.derivative_comp, Polynomial.eval_mul, ht₀, zero_mul]
    have hgd : g.derivative.eval t₀ = 0 := by
      rw [hg_eq, Polynomial.derivative_comp, Polynomial.eval_mul, ht₀, zero_mul]
    exact htan t₀ ⟨hfd, hgd⟩
  obtain ⟨A, B, hB_ne, hAB⟩ := ratFunc_X_ratio_of_adjoin_top f g htop
  have hHf' : H ∣ evalX0 f - evalX1 f := by
    rw [← X_sub_Y_mul_diff]; exact dvd_mul_of_dvd_right hHf _
  have hHg' : H ∣ evalX0 g - evalX1 g := by
    rw [← X_sub_Y_mul_diff]; exact dvd_mul_of_dvd_right hHg _
  have hHA := evalX0_sub_evalX1_dvd H f g hHf' hHg' A
  have hHB := evalX0_sub_evalX1_dvd H f g hHf' hHg' B
  have hA0 : evalX0 (aeval ![f, g] A) = MvPolynomial.X 0 * evalX0 (aeval ![f, g] B) := by
    rw [hAB, map_mul]; simp [evalX0]
  have hA1 : evalX1 (aeval ![f, g] A) = MvPolynomial.X 1 * evalX1 (aeval ![f, g] B) := by
    rw [hAB, map_mul]; simp [evalX1]
  rw [hA0, hA1] at hHA
  have hH_prod : H ∣ (MvPolynomial.X 0 - MvPolynomial.X 1) * evalX0 (aeval ![f, g] B) := by
    have heq : (MvPolynomial.X 0 - MvPolynomial.X 1) * evalX0 (aeval ![f, g] B) =
        (MvPolynomial.X 0 * evalX0 (aeval ![f, g] B) - MvPolynomial.X 1 * evalX1 (aeval ![f, g] B)) -
        MvPolynomial.X 1 * (evalX0 (aeval ![f, g] B) - evalX1 (aeval ![f, g] B)) := by ring
    rw [heq]
    exact dvd_sub hHA (dvd_mul_of_dvd_right hHB _)
  have hHprime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHirr
  rcases hHprime.dvd_or_dvd hH_prod with hH_diag | hH_B
  · rcases hH_diag with ⟨u, hu⟩
    have hu_unit : IsUnit u :=
      (irreducible_X0_sub_X1.isUnit_or_isUnit hu).resolve_left hHirr.not_isUnit
    rcases hu_unit with ⟨u', rfl⟩
    have hdiag_dvd_H : MvPolynomial.X 0 - MvPolynomial.X 1 ∣ H :=
      ⟨↑u'⁻¹, by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
    have hdiag_f : MvPolynomial.X 0 - MvPolynomial.X 1 ∣ LineBezoutProof.diff f :=
      hdiag_dvd_H.trans hHf
    have hdiag_g : MvPolynomial.X 0 - MvPolynomial.X 1 ∣ LineBezoutProof.diff g :=
      hdiag_dvd_H.trans hHg
    rcases hdiag_f with ⟨Qf, hQf⟩
    rcases hdiag_g with ⟨Qg, hQg⟩
    have hfd0 : f.derivative.eval 0 = 0 := by
      rw [← LineBezoutProof.diff_diag, hQf, map_mul, map_sub, eval_X, eval_X]
      simp
    have hgd0 : g.derivative.eval 0 = 0 := by
      rw [← LineBezoutProof.diff_diag, hQg, map_mul, map_sub, eval_X, eval_X]
      simp
    exact htan 0 ⟨hfd0, hgd0⟩
  · -- `H ∣ evalX0 (aeval ![f, g] B)` forces `toPoly2 H = C h` for a nonconstant `h : Polynomial ℂ`
    have htoB : toPoly2 (evalX0 (aeval ![f, g] B)) = Polynomial.C (aeval ![f, g] B) :=
      toPoly2Hom_eval₂_X0 (aeval ![f, g] B)
    have hdiv2 : toPoly2 H ∣ Polynomial.C (aeval ![f, g] B) := by
      rw [← htoB]; exact map_dvd toPoly2.toRingHom hH_B
    have hCB_ne : Polynomial.C (aeval ![f, g] B) ≠ 0 := Polynomial.C_ne_zero.mpr hB_ne
    have hdeg0 : (toPoly2 H).natDegree = 0 := by
      have hle := Polynomial.natDegree_le_of_dvd hdiv2 hCB_ne
      rw [Polynomial.natDegree_C] at hle
      omega
    let h : Polynomial ℂ := (toPoly2 H).coeff 0
    have hH_eq : toPoly2 H = Polynomial.C h := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hh_deg_ne0 : h.natDegree ≠ 0 := by
      intro hh0
      have hhC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh0
      have hh_ne : h.coeff 0 ≠ 0 := by
        intro hz
        apply hHirr.ne_zero
        apply toPoly2.injective
        rw [hH_eq, hhC, hz, map_zero, map_zero, map_zero]
      have hu2 : IsUnit (toPoly2 H) := by
        rw [hH_eq, hhC]
        exact ((Units.mk0 (h.coeff 0) hh_ne).map
          (Polynomial.C.comp Polynomial.C).toMonoidHom).isUnit
      exact hHirr.not_isUnit (by simpa using hu2.map toPoly2.symm.toRingHom)
    have hh_ne : h ≠ 0 := fun hz => hh_deg_ne0 (by simp [hz])
    obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_root h
      (by rw [Polynomial.degree_eq_natDegree hh_ne]; exact_mod_cast hh_deg_ne0)
    have hH_evalX0 : H = evalX0 h := by
      apply toPoly2.injective
      rw [hH_eq]
      exact (toPoly2Hom_eval₂_X0 h).symm
    have hfeq : ∀ t : ℂ, (f - Polynomial.C (f.eval s₀)).eval t = 0 := by
      intro t
      have hHt : MvPolynomial.eval ![s₀, t] H = 0 := by
        rw [hH_evalX0]
        have hevX0 : ∀ p : Polynomial ℂ, MvPolynomial.eval ![s₀, t] (evalX0 p) = p.eval s₀ := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
          | monomial k a =>
            rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            simp [evalX0]
        rw [hevX0 h, hs₀]
      rcases hHf with ⟨Q, hQ⟩
      have hdiff0 : MvPolynomial.eval ![s₀, t] (LineBezoutProof.diff f) = 0 := by
        rw [hQ, map_mul, hHt, zero_mul]
      have hoff := LineBezoutProof.diff_off f s₀ t
      rw [hdiff0, mul_zero] at hoff
      simp only [Polynomial.eval_sub, Polynomial.eval_C]
      linear_combination hoff
    have hf_sub_zero : f - Polynomial.C (f.eval s₀) = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (f - Polynomial.C (f.eval s₀)).roots.toFinset
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hfeq t)))
    have hf_eq_C : f = Polynomial.C (f.eval s₀) := sub_eq_zero.mp hf_sub_zero
    rw [hf_eq_C, Polynomial.natDegree_C] at hf2
    omega

private lemma even_card_of_swap_inv {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ S : Finset (α × α), S.card = n →
      (∀ z ∈ S, z.1 ≠ z.2 ∧ (z.2, z.1) ∈ S) → Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hinv
    by_cases hempty : S = ∅
    · rw [hempty, Finset.card_empty]; exact ⟨0, rfl⟩
    · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have ⟨hne, hswap⟩ := hinv z hz
      let z' : α × α := (z.2, z.1)
      have hz'_ne : z' ≠ z := fun heq => hne (congrArg Prod.fst heq).symm
      let S' := (S.erase z).erase z'
      have hz'_mem : z' ∈ S.erase z := Finset.mem_erase.mpr ⟨hz'_ne, hswap⟩
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase z).card := Finset.card_erase_add_one hz'_mem
        have h2 : (S.erase z).card + 1 = S.card := Finset.card_erase_add_one hz
        omega
      have hS'_inv : ∀ w ∈ S', w.1 ≠ w.2 ∧ (w.2, w.1) ∈ S' := by
        intro w hw
        have hw1 : w ≠ z' ∧ w ∈ S.erase z := Finset.mem_erase.mp hw
        have hw2 : w ≠ z ∧ w ∈ S := Finset.mem_erase.mp hw1.2
        refine ⟨(hinv w hw2.2).1, ?_⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hinv w hw2.2).2⟩⟩
        · intro heq
          apply hw2.1
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro heq
          apply hw1.1
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      have hev' : Even S'.card := ih S'.card (by omega) S' rfl hS'_inv
      rw [← hS'_card]
      exact hev'.add ⟨1, rfl⟩

end Conjectures.PlanarJacobian.RedLineCollisionBudgetMain

theorem Conjectures.PlanarJacobian.RedLineCollisionBudget : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let restrict := fun (a v : Fin 2 → k) (P : A) =>
      MvPolynomial.eval₂ Polynomial.C
        (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    ∀ (a v : Fin 2 → k), v ≠ 0 →
    let f := restrict a v (F 0)
    let g := restrict a v (F 1)
    let S : Set (k × k) := {z | z.1 ≠ z.2 ∧
      f.eval z.1 = f.eval z.2 ∧ g.eval z.1 = g.eval z.2}
    S.Finite ∧ 2 ≤ S.ncard ∧ Even S.ncard ∧
      S.ncard ≤ (f.natDegree - 1) * (g.natDegree - 1)) := by
  classical
  dsimp only
  intro F hJ hnotInv a v hv
  let f := LineBezoutProof.restrictLine a v (F 0)
  let g := LineBezoutProof.restrictLine a v (F 1)
  let S : Set (ℂ × ℂ) := {z | z.1 ≠ z.2 ∧ f.eval z.1 = f.eval z.2 ∧ g.eval z.1 = g.eval z.2}
  change S.Finite ∧ 2 ≤ S.ncard ∧ Even S.ncard ∧
    S.ncard ≤ (f.natDegree - 1) * (g.natDegree - 1)
  obtain ⟨s₀, t₀, hst₀, hf₀, hg₀⟩ :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetMain.exists_collision_on_line
      F hJ hnotInv a v hv
  have htan : ∀ t : ℂ, ¬ (f.derivative.eval t = 0 ∧ g.derivative.eval t = 0) :=
    LineBezoutProof.tangent_nonzero (F 0) (F 1) a v hv hJ
  obtain ⟨hf2, hg2⟩ :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetMain.two_le_natDegree_of_tangent_collision
      htan hst₀ hf₀ hg₀
  have hcop :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetMain.diff_coprime f g hf2 hg2 htan
  have hPdeg :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetMain.diff_totalDegree f hf2
  have hQdeg :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetMain.diff_totalDegree g hg2
  obtain ⟨hZfin, hZcard⟩ :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetBezout.affine_bezout_card
      (LineBezoutProof.diff f) (LineBezoutProof.diff g)
      (f.natDegree - 1) (g.natDegree - 1) (by omega) (by omega) hPdeg hQdeg hcop
  let Z : Set (ℂ × ℂ) := {z | MvPolynomial.eval ![z.1, z.2] (LineBezoutProof.diff f) = 0 ∧
    MvPolynomial.eval ![z.1, z.2] (LineBezoutProof.diff g) = 0}
  have hS_sub_Z : S ⊆ Z := by
    intro ⟨s, t⟩ ⟨hne, hfeq, hgeq⟩
    have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hne
    have h1 := LineBezoutProof.diff_off f s t
    have h2 := LineBezoutProof.diff_off g s t
    rw [hfeq, sub_self] at h1
    rw [hgeq, sub_self] at h2
    exact ⟨(mul_eq_zero.mp h1).resolve_left hst_ne, (mul_eq_zero.mp h2).resolve_left hst_ne⟩
  have hSfin : S.Finite := hZfin.subset hS_sub_Z
  have hS_le_Z : S.ncard ≤ Z.ncard := Set.ncard_le_ncard hS_sub_Z hZfin
  have h2_le_S : 2 ≤ S.ncard := by
    have hp1 : (s₀, t₀) ∈ S := ⟨hst₀, hf₀, hg₀⟩
    have hp2 : (t₀, s₀) ∈ S := ⟨hst₀.symm, hf₀.symm, hg₀.symm⟩
    have hpair_sub : ({(s₀, t₀), (t₀, s₀)} : Set (ℂ × ℂ)) ⊆ S := by
      rintro z (rfl | rfl)
      · exact hp1
      · exact hp2
    have hpair_ne : (s₀, t₀) ≠ (t₀, s₀) := fun heq => hst₀ (congrArg Prod.fst heq)
    have hpair_card : ({(s₀, t₀), (t₀, s₀)} : Set (ℂ × ℂ)).ncard = 2 :=
      Set.ncard_pair hpair_ne
    rw [← hpair_card]
    exact Set.ncard_le_ncard hpair_sub hSfin
  have hS_even : Even S.ncard := by
    rw [Set.ncard_eq_toFinset_card S hSfin]
    exact Conjectures.PlanarJacobian.RedLineCollisionBudgetMain.even_card_of_swap_inv
      hSfin.toFinset.card hSfin.toFinset rfl (fun z hz => by
        have hzS := hSfin.mem_toFinset.mp hz
        exact ⟨hzS.1, hSfin.mem_toFinset.mpr ⟨hzS.1.symm, hzS.2.1.symm, hzS.2.2.symm⟩⟩)
  exact ⟨hSfin, h2_le_S, hS_even, hS_le_Z.trans hZcard⟩
