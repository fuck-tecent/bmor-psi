import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms

/-
Uses the verified B14 port by roadtoagi and the local estimate of
OpenAI/math, 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0.
Adapted the logarithmic comparison from PadicLogarithms/Consequences/Measure.
For independent logarithms we clear each variable denominator at the
fixed degree, retaining a power bound before passing to base two.
-/

open MvPolynomial OAI.NumberTheory.Transcendence.PadicLogarithms

namespace LogMeasureProof

open Filter in
lemma e03weaken (C : ℝ) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → 2 ≤ H ∧
      ∀ r : ℝ, H ^ (-C) ≤ r → -Real.logb 2 r ≤ (2 : ℝ) ^ (Real.logb 2 H ^ (1 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, (Real.isLittleO_log_id_atTop.const_mul_left
    (C / Real.log 2)).bound zero_lt_one] with H hH hlog
  refine ⟨hH, fun r hr => ?_⟩
  have hH0 : 0 < H := by linarith
  rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hH0]
  apply le_trans (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr))
  rw [Real.logb, Real.log_rpow hH0, neg_mul, neg_div, neg_neg, ← div_mul_eq_mul_div]
  rw [id_eq, Real.norm_of_nonneg hH0.le, one_mul] at hlog
  exact (le_abs_self _).trans hlog

open MvPolynomial

lemma e03rename {p : ℕ} [Fact p.Prime] {ι : Type} {n : ℕ}
    (e : ι ≃ Fin n) (z : ι → ℂ_[p]) (A : MvPolynomial ι ℤ) (hA : A ≠ 0)
    {k : ℕ} (hd : A.totalDegree ≤ k) {H : ℝ} (hH : ∀ i, ‖AddMonoidAlgebra.coeff A i‖ ≤ H) :
    ∃ B : MvPolynomial (Fin n) ℤ, B ≠ 0 ∧ B.totalDegree ≤ k ∧
      (∀ i, ‖AddMonoidAlgebra.coeff B i‖ ≤ H) ∧ aeval (z ∘ e.symm) B = aeval z A := by
  refine ⟨rename e A, mt (rename_eq_zero_iff_of_injective A e.injective).mp hA,
    (totalDegree_rename_le e A).trans hd, ?_, ?_⟩
  · intro i
    by_cases hi : AddMonoidAlgebra.coeff (rename e A) i = 0
    · rw [hi, norm_zero]
      exact (norm_nonneg _).trans (hH 0)
    obtain ⟨j, rfl, _⟩ := coeff_rename_ne_zero e A i hi
    rw [coeff_rename_mapDomain e e.injective]
    exact hH j
  · rw [aeval_rename, show (z ∘ e.symm) ∘ e = z from funext fun i => by simp]

open MvPolynomial

lemma e03empty {p : ℕ} [Fact p.Prime] {ι : Type} [IsEmpty ι]
    (z : ι → ℂ_[p]) (A : MvPolynomial ι ℤ) (hA : A ≠ 0) {H : ℝ}
    (hH : ∀ i, ‖AddMonoidAlgebra.coeff A i‖ ≤ H) : H ^ (-(1 : ℝ)) ≤ ‖aeval z A‖ := by
  obtain ⟨n, rfl⟩ := C_surjective ι A
  have hn : n ≠ 0 := by
    intro h
    exact hA (by rw [h, map_zero])
  have hn' := Int.natAbs_pos.mpr hn
  have hd : p ^ multiplicity p n.natAbs ∣ n.natAbs :=
    (multiplicity_dvd_iff_le hn'.ne').mpr le_rfl
  have hb : (p:ℝ) ^ multiplicity p n.natAbs ≤ H := by
    refine le_trans (b := (n.natAbs : ℝ)) (by exact_mod_cast Nat.le_of_dvd hn' hd) ?_
    have hh := hH 0
    rw [coeff_zero_C] at hh
    simpa [Int.norm_eq_abs] using hh
  have he : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) n, norm_algebraMap,norm_one,mul_one]
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : algebraMap ℤ ℂ_[p] n = (n : ℂ_[p]) := by
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ ℂ_[p]) n
  rw [Real.rpow_neg_one, aeval_C, hc, he,
    show (n : ℚ_[p]) = ((n : ℚ) : ℚ_[p]) by norm_cast, Padic.eq_padicNorm,
    padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn : (n:ℚ) ≠ 0),
    padicValRat.of_int, padicValInt, zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow,
    Rat.cast_natCast]
  exact inv_anti₀ (by positivity) hb

open MvPolynomial

lemma e03scale {p : ℕ} [Fact p.Prime] {n k : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (z : Fin n → ℂ_[p]) (A : MvPolynomial (Fin n) ℤ) (hA : A ≠ 0)
    (hd : A.totalDegree ≤ k) {H : ℝ} (h0 : 0 ≤ H) (hH : ∀ i, ‖AddMonoidAlgebra.coeff A i‖ ≤ H) :
    let D : ℕ := ∏ i, (m i)^k
    ∃ B : MvPolynomial (Fin n) ℤ, B ≠ 0 ∧ B.totalDegree ≤ k ∧
      (∀ i, ‖AddMonoidAlgebra.coeff B i‖ ≤ (D:ℝ)*H) ∧
      aeval (fun i => (m i : ℂ_[p]) * z i) B = (D:ℂ_[p]) * aeval z A := by
  classical
  intro D
  let u (x : Fin n →₀ ℕ) := ∏ i, m i ^ (k - x i)
  let B := ∑ x ∈ A.support, monomial x (AddMonoidAlgebra.coeff A x * (u x : ℤ))
  have hu (x : Fin n →₀ ℕ) : 0 < u x :=
    Finset.prod_pos fun i _ => pow_pos (hm i) _
  have hcoeff (x : Fin n →₀ ℕ) : AddMonoidAlgebra.coeff B x = AddMonoidAlgebra.coeff A x * (u x : ℤ) := by
    unfold B
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split
    · rfl
    · rename_i hx
      have hz : AddMonoidAlgebra.coeff A x = 0 := Classical.byContradiction fun h => hx (mem_support_iff.mpr h)
      rw [hz, zero_mul]
  have hs : B.support = A.support := by
    ext x
    rw [mem_support_iff, mem_support_iff, hcoeff]
    rw [mul_ne_zero_iff, and_iff_left (Nat.cast_ne_zero.mpr (hu x).ne')]
  refine ⟨B, ?_, (totalDegree_le_of_support_subset hs.subset).trans hd, ?_, ?_⟩
  · intro he
    exact hA (support_eq_empty.mp (hs.symm.trans (support_eq_empty.mpr he)))
  · intro x
    have hle : u x ≤ D := Finset.prod_le_prod fun i _ =>
      pow_le_pow_right₀ (hm i) (Nat.sub_le _ _)
    change ‖AddMonoidAlgebra.coeff B x‖ ≤ _
    rw [hcoeff, norm_mul, Int.norm_natCast, mul_comm (D:ℝ)]
    exact mul_le_mul (hH x) (Nat.cast_le.mpr hle) (by positivity) h0
  · conv_rhs => rw [A.as_sum, map_sum, Finset.mul_sum]
    unfold B
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxk (i : Fin n) : x i ≤ k :=
      (le_degreeOf_of_mem_support i hx).trans ((degreeOf_le_totalDegree A i).trans hd)
    rw [aeval_monomial, aeval_monomial, map_mul, map_natCast,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have he : (u x : ℂ_[p]) * (∏ i, ((m i : ℂ_[p]) * z i) ^ x i) =
        (D : ℂ_[p]) * ∏ i, z i ^ x i := by
      unfold u D
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, Nat.cast_pow, mul_pow, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (hxk i)]
    rw [mul_assoc, he, mul_left_comm]

private theorem e03power {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] (a : ι → ℂ_[p])
    (ha : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (PadicComplex.log ∘ a)) (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ H₁ : ℝ, ∀ H ≥ H₁, ∀ A : MvPolynomial ι ℤ,
      A ≠ 0 → A.totalDegree ≤ k → (∀ i, ‖AddMonoidAlgebra.coeff A i‖ ≤ H) →
      H ^ (-C) ≤ ‖aeval (PadicComplex.log ∘ a) A‖ := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, 2, fun _ _ A hn _ hc => e03empty _ A hn hc⟩
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨m, hm, hbound⟩ := rescale_bound LocalLaw.assembled Fintype.card_pos
    (a ∘ e.symm) (fun i => ha _) (fun i => halg _) (hli.comp _ e.symm.injective)
  obtain ⟨C, hC, hpow⟩ := hbound k
  let D : ℕ := ∏ i, m i ^ k
  refine ⟨2*C, by positivity, max 2 D, ?_⟩
  intro H hH A hA hd hc
  have h2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hD : (D:ℝ) ≤ H := (le_max_right _ _).trans hH
  have h0 : 0 < H := by linarith
  obtain ⟨P,hP,hdeg,hcoeff,hev⟩ := e03rename e (PadicComplex.log ∘ a) A hA hd hc
  obtain ⟨B,hB,hdeg',hcoeff',he⟩ := e03scale m hm ((PadicComplex.log ∘ a) ∘ e.symm)
    P hP hdeg h0.le hcoeff
  have hr := hpow (H^2) (by nlinarith) B hB hdeg' (fun i =>
    (hcoeff' i).trans ((mul_le_mul_of_nonneg_right hD h0.le).trans_eq (sq H).symm))
  erw [he, hev, norm_mul] at hr
  calc
    H ^ (-(2*C)) = (H^2)^(-C) := by
      rw [← Real.rpow_natCast_mul h0.le]
      push_cast
      ring_nf
    _ ≤ (‖(D : ℂ_[p])‖ * ‖aeval (PadicComplex.log ∘ a) A‖) := hr
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

end LogMeasureProof

open LogMeasureProof

theorem Conjectures.Goldbach.OaiDec12E03Logarithmmeasure : (by
  classical
  exact
    let log := fun {p : ℕ} [Fact p.Prime] => Classical.epsilon (fun f : ℂ_[p] → ℂ_[p] =>
      f 0 = 0 ∧ (∀ {x y : ℂ_[p]}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) ∧ f p = 0 ∧
      ∀ {x : ℂ_[p]}, ‖x‖ < 1 → HasSum (fun n : ℕ => (-1)^n * x^(n+1) / ((n : ℂ_[p])+1)) (f (1+x)))
    ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
        (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
        ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
          ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
            MvPolynomial.aeval (log ∘ a) A ≠ 0 ∧
            -Real.logb 2 ‖MvPolynomial.aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)) := by
  classical
  intro log p hp ι hi a ha halg
  have hlog : @log p hp = @PadicComplex.log p hp := by
    unfold log PadicComplex.log
    apply congrArg Classical.epsilon
    funext f
    apply propext
    constructor
    · rintro ⟨h0, hm, hπ, hs⟩
      exact ⟨h0, hm, hπ, hs⟩
    · intro h
      exact ⟨h.at_zero, h.mul, h.at_p, h.series⟩
  rw [hlog]
  intro hli k _
  obtain ⟨C, _, H₁, hbound⟩ := e03power a ha halg hli k
  obtain ⟨H₂, hw⟩ := e03weaken C
  refine ⟨1, one_pos, max H₁ H₂, ?_⟩
  intro H hH A hA hd hc
  have hr := hbound H ((le_max_left ..).trans hH) A hA hd hc
  obtain ⟨h2,hl⟩ := hw H ((le_max_right ..).trans hH)
  refine ⟨?_, hl _ hr⟩
  exact norm_pos_iff.mp ((Real.rpow_pos_of_pos (by linarith : 0 < H) (-C)).trans_le hr)
