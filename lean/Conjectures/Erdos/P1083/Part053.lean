import Mathlib
import Conjectures.Erdos.P1083.Part049

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.PointIntegralSupport
noncomputable section
namespace DistinctDistances.TrackB.PointIntegral
noncomputable section
open Polynomial Filter
theorem natDegree_le_of_nat_bound (q : ℚ[X]) (m M : ℕ) (C : ℚ)
    (h : ∀ u : ℕ, M ≤ u → |q.eval (u : ℚ)| ≤ C * (u : ℚ) ^ m) : q.natDegree ≤ m := by
  by_contra hlt
  push_neg at hlt
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hlt
  let B : ℚ[X] := Polynomial.C (C ^ 2) * X ^ (2 * m)
  let P : ℚ[X] := q ^ 2 - B
  have hBdeg : B.degree < (q ^ 2).degree := by
    have h1 : B.degree ≤ ((2 * m : ℕ) : WithBot ℕ) := by
      dsimp [B]
      exact (degree_C_mul_X_pow_le _ _)
    have h2 : (q ^ 2).degree = ((2 * q.natDegree : ℕ) : WithBot ℕ) := by
      rw [degree_pow, degree_eq_natDegree hq]
      push_cast
      ring_nf
    rw [h2]
    exact lt_of_le_of_lt h1 (by exact_mod_cast (by omega : 2 * m < 2 * q.natDegree))
  have hPlc : P.leadingCoeff = q.leadingCoeff ^ 2 := by
    dsimp [P]
    rw [leadingCoeff_sub_of_degree_lt hBdeg, leadingCoeff_pow]
  have hPdeg : 0 < P.degree := by
    dsimp [P]
    rw [degree_sub_eq_left_of_degree_lt hBdeg, degree_pow, degree_eq_natDegree hq]
    have : 0 < 2 * q.natDegree := by omega
    exact_mod_cast (by simpa [nsmul_eq_mul] using this)
  have hlc : 0 ≤ P.leadingCoeff := by rw [hPlc]; positivity
  have htend := (P.tendsto_atTop_of_leadingCoeff_nonneg hPdeg hlc).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨u, hu⟩ := ((htend.eventually (eventually_gt_atTop (0 : ℚ))).and
    (eventually_ge_atTop M)).exists
  have hbound := h u hu.2
  have hpos : 0 < P.eval (u : ℚ) := hu.1
  have hle : (q.eval (u : ℚ)) ^ 2 ≤ C ^ 2 * (u : ℚ) ^ (2 * m) := by
    have habs : |q.eval (u : ℚ)| ^ 2 ≤ (C * (u : ℚ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs] at habs
    calc (q.eval (u : ℚ)) ^ 2 ≤ (C * (u : ℚ) ^ m) ^ 2 := habs
      _ = C ^ 2 * (u : ℚ) ^ (2 * m) := by ring
  have heval : P.eval (u : ℚ) = (q.eval (u : ℚ)) ^ 2 - C ^ 2 * (u : ℚ) ^ (2 * m) := by
    simp [P, B]
  linarith
@[simp] theorem cons3_two {α : Type*} (a b c : α) :
    (Fin.cons a (Fin.cons b (fun _ : Fin 1 => c)) : Fin 3 → α) 2 = c := rfl
def lastSlice : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.aeval (Fin.cons (Polynomial.C (MvPolynomial.X 0))
    (Fin.cons (Polynomial.C (MvPolynomial.X 1)) (fun _ : Fin 1 => Polynomial.X)))
def zeroFirst : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval (Fin.cons (0 : Polynomial ℚ) (fun _ : Fin 1 => Polynomial.X))
theorem eval_lastSlice (P : MvPolynomial (Fin 3) ℚ) (s t u : ℚ) :
    ((lastSlice P).map (MvPolynomial.eval (Fin.cons s (fun _ : Fin 1 => t)))).eval u =
      MvPolynomial.eval (Fin.cons s (Fin.cons t (fun _ : Fin 1 => u))) P := by
  have hhom : ((Polynomial.evalRingHom u).comp ((Polynomial.mapRingHom
      (MvPolynomial.eval (Fin.cons s (fun _ : Fin 1 => t)))).comp
        (lastSlice.toRingHom : MvPolynomial (Fin 3) ℚ →+* _))) =
      MvPolynomial.eval (Fin.cons s (Fin.cons t (fun _ : Fin 1 => u))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lastSlice]
    · intro i
      fin_cases i
      · simp [lastSlice]
      · simp [lastSlice]
      · simp [lastSlice, cons3_two]
  exact congrArg (fun F : MvPolynomial (Fin 3) ℚ →+* ℚ => F P) hhom
theorem coeff_coeff_zeroFirst_lastSlice (P : MvPolynomial (Fin 3) ℚ) (j k : ℕ) :
    ((Polynomial.map zeroFirst.toRingHom (lastSlice P)).coeff k).coeff j =
      P.coeff (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) k) := by
  classical
  let sig : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
    MvPolynomial.aeval (Fin.cons (0 : Polynomial (Polynomial ℚ))
      (Fin.cons (Polynomial.C Polynomial.X) (fun _ : Fin 1 => Polynomial.X)))
  have hcomp : ∀ F : MvPolynomial (Fin 3) ℚ,
      Polynomial.map zeroFirst.toRingHom (lastSlice F) = sig F := by
    intro F
    have hhom : (Polynomial.mapRingHom zeroFirst.toRingHom).comp
        (lastSlice.toRingHom : MvPolynomial (Fin 3) ℚ →+* _) = sig.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [lastSlice, sig, zeroFirst]
      · intro i
        fin_cases i
        · simp [lastSlice, sig, zeroFirst]
        · simp [lastSlice, sig, zeroFirst]
        · simp [lastSlice, sig, zeroFirst, cons3_two]
    exact congrArg (fun G : MvPolynomial (Fin 3) ℚ →+* Polynomial (Polynomial ℚ) => G F) hhom
  rw [hcomp]
  have hm : ∀ m : Fin 3 →₀ ℕ,
      m = Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) k ↔
        m 0 = 0 ∧ m 1 = j ∧ m 2 = k := by
    intro m
    constructor
    · rintro rfl
      simp [Finsupp.single_apply]
    · rintro ⟨h0, h1, h2⟩
      ext i
      fin_cases i <;> simp [Finsupp.single_apply, h0, h1, h2]
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    have hval : sig (MvPolynomial.monomial m c) =
        Polynomial.C (Polynomial.C c) * (0 : Polynomial (Polynomial ℚ)) ^ (m 0) *
          (Polynomial.C Polynomial.X) ^ (m 1) * Polynomial.X ^ (m 2) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
      simp only [Fin.cons_zero, Fin.cons_one, cons3_two]
      simp [mul_assoc]
    rw [hval, MvPolynomial.coeff_monomial]
    by_cases h0 : m 0 = 0
    · have e1 : Polynomial.C (Polynomial.C c) * (0 : Polynomial (Polynomial ℚ)) ^ (m 0) *
          (Polynomial.C Polynomial.X) ^ (m 1) * Polynomial.X ^ (m 2) =
          Polynomial.C (Polynomial.C c * Polynomial.X ^ (m 1)) * Polynomial.X ^ (m 2) := by
        rw [h0, pow_zero, mul_one, Polynomial.C_mul, Polynomial.C_pow]
      rw [e1, Polynomial.coeff_C_mul_X_pow]
      by_cases h2 : k = m 2
      · rw [if_pos h2, Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : j = m 1
        · rw [if_pos h1, if_pos ((hm m).mpr ⟨h0, h1.symm, h2.symm⟩)]
        · rw [if_neg h1, if_neg (fun h => h1 ((hm m).mp h).2.1.symm)]
      · rw [if_neg h2, if_neg (fun h => h2 ((hm m).mp h).2.2.symm)]
        simp
    · rw [if_neg (fun h => h0 ((hm m).mp h).1), zero_pow h0]
      simp
  | add p q hp hq =>
    simp [hp, hq]
theorem natGrid_infinite (N : ℕ) : {q : ℚ | ∃ n : ℕ, N ≤ n ∧ q = n}.Infinite := by
  have hinj : Function.Injective (fun n : ℕ => ((N + n : ℕ) : ℚ)) := by
    intro a b hab
    have h' : ((N + a : ℕ) : ℚ) = ((N + b : ℕ) : ℚ) := hab
    have : N + a = N + b := by exact_mod_cast h'
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨N + n, by omega, rfl⟩
theorem coefficient_extraction (P : MvPolynomial (Fin 3) ℚ) (F : ℕ → ℕ → ℕ → ℚ)
    (G Q : ℚ[X]) (r : ℕ → ℕ → ℚ) (k j N : ℕ) (hk : 1 ≤ k)
    (hP : ∀ s t u : ℕ, N ≤ s → N ≤ t → N ≤ u →
      MvPolynomial.eval (Fin.cons (s : ℚ) (Fin.cons (t : ℚ) (fun _ : Fin 1 => (u : ℚ)))) P =
        F s t u)
    (hr : ∀ s t : ℕ, N ≤ s → N ≤ t → ∃ C : ℚ, ∃ M : ℕ, ∀ u : ℕ, M ≤ u →
      |F s t u - r s t * G.eval (u : ℚ)| ≤ C * (u : ℚ) ^ (k - 1))
    (hQ : ∀ s t : ℕ, N ≤ s → N ≤ t → r s t = Q.eval ((s : ℚ) + t)) :
    (k.factorial : ℚ) * (j.factorial : ℚ) *
        P.coeff (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) k) =
      ((j.factorial : ℚ) * Q.coeff j) * ((k.factorial : ℚ) * G.coeff k) := by
  set Pk := (lastSlice P).coeff k with hPk
  have hslice : ∀ s t : ℕ, N ≤ s → N ≤ t →
      MvPolynomial.eval (Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ))) Pk =
        G.coeff k * Q.eval ((s : ℚ) + t) := by
    intro s t hs ht
    obtain ⟨C, M, hM⟩ := hr s t hs ht
    set p := (lastSlice P).map (MvPolynomial.eval (Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ))))
      with hp
    have hdeg : (p - Polynomial.C (r s t) * G).natDegree ≤ k - 1 := by
      apply natDegree_le_of_nat_bound _ (k - 1) (max M N) C
      intro u hu
      rw [eval_sub, eval_mul, eval_C, hp, eval_lastSlice,
        hP s t u hs ht (le_of_max_le_right hu)]
      exact hM u (le_of_max_le_left hu)
    have hc : (p - Polynomial.C (r s t) * G).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_sub, coeff_C_mul, sub_eq_zero, hp, coeff_map] at hc
    rw [hc, hQ s t hs ht]
    ring
  let W : MvPolynomial (Fin 2) ℚ := MvPolynomial.C (G.coeff k) *
    Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) Q
  have hW : Pk = W := by
    apply MvPolynomial.funext_set (fun _ => {q : ℚ | ∃ n : ℕ, N ≤ n ∧ q = n})
      (fun _ => natGrid_infinite N)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hx 0 trivial
    obtain ⟨t, ht, hxt⟩ := hx 1 trivial
    have hx' : x = Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ)) := by
      funext i
      fin_cases i
      · exact hxs
      · exact hxt
    rw [hx', hslice s t hs ht]
    simp only [W, map_mul, MvPolynomial.eval_C]
    congr 1
    have key := (Polynomial.aeval_algHom_apply
      (MvPolynomial.aeval (Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ)) : Fin 2 → ℚ))
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) Q).symm
    rw [← MvPolynomial.coe_aeval_eq_eval]
    refine Eq.trans ?_ key.symm
    simp
  have h1 := coeff_coeff_zeroFirst_lastSlice P j k
  rw [Polynomial.coeff_map, ← hPk, hW] at h1
  have hz : zeroFirst W = Polynomial.C (G.coeff k) * Q := by
    simp only [W, map_mul, MvPolynomial.aeval_C, ← Polynomial.aeval_algHom_apply, map_add]
    simp [zeroFirst]
  change (zeroFirst W).coeff j = _ at h1
  rw [hz, Polynomial.coeff_C_mul] at h1
  rw [← h1]
  ring
def idealPairSection {n m : ℕ} (J : Ideal (Poly (n + m))) (s t : ℕ) :
    Submodule ℂ (Poly (n + m) ⧸ J) :=
  (MvPolynomial.restrictSupport ℂ {d : Fin (n + m) →₀ ℕ |
    (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t}).map
    (Ideal.Quotient.mkₐ ℂ J).toLinearMap
theorem idealPairSection_finite {n m : ℕ} (J : Ideal (Poly (n + m))) (s t : ℕ) :
    Module.Finite ℂ (idealPairSection J s t) := by
  classical
  let S := {d : Fin (n + m) →₀ ℕ |
    (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t}
  have hS : MvPolynomial.restrictSupport ℂ S ≤
      MvPolynomial.restrictDegree (Fin (n + m)) ℂ (s + t) := by
    apply MvPolynomial.restrictSupport_mono
    intro d hd i
    have htotal : (∑ j : Fin (n + m), d j) = s + t := by
      rw [Fin.sum_univ_add, hd.1, hd.2]
    calc
      d i ≤ ∑ j : Fin (n + m), d j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = s + t := htotal
  haveI : Module.Finite ℂ (MvPolynomial.restrictSupport ℂ S) :=
    Module.Finite.of_injective (Submodule.inclusion hS) (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : MvPolynomial.restrictDegree (Fin (n + m)) ℂ (s + t) =>
        (z : MvPolynomial (Fin (n + m)) ℂ)) hxy)
  change Module.Finite ℂ ((MvPolynomial.restrictSupport ℂ S).map
    (Ideal.Quotient.mkₐ ℂ J).toLinearMap)
  infer_instance
noncomputable instance idealPairSectionFinite {n m : ℕ} (J : Ideal (Poly (n + m)))
    (s t : ℕ) : Module.Finite ℂ (idealPairSection J s t) := idealPairSection_finite J s t
def idealPairHilbert {n m : ℕ} (J : Ideal (Poly (n + m))) (s t : ℕ) : ℕ :=
  Module.finrank ℂ (idealPairSection J s t)
def fibreSpecialize {q o : ℕ} (z : Point o) : Poly (q + (o + 1)) →ₐ[ℂ] Poly q :=
  MvPolynomial.aeval (Fin.append (fun i : Fin q => (MvPolynomial.X i : Poly q))
    (Fin.cons (1 : Poly q) (fun l : Fin o => MvPolynomial.C (z l))))
def tripleFibreIdeal {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint (o + 1)))
    (z : Point o) : Ideal (Poly (n + m)) :=
  (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T)).map (fibreSpecialize z)
theorem whc_mem_of_mem_weightedCone {N : ℕ} (w : Fin N → ℕ) (S : Set (Point N))
    (hcone : ∀ v ∈ S, ∀ c : ℂ, c ≠ 0 → (fun i => c ^ (w i) • v i) ∈ S)
    {F : Poly N} (hF : F ∈ MvPolynomial.vanishingIdeal ℂ S) (D : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w D F ∈ MvPolynomial.vanishingIdeal ℂ S := by
  classical
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hF ⊢
  intro v hv
  let cD : ℕ → ℂ := fun D => MvPolynomial.aeval v
    (MvPolynomial.weightedHomogeneousComponent w D F)
  have hWmem : ∀ i, w i ≤ Finset.univ.sup w := fun i => Finset.le_sup (Finset.mem_univ i)
  have hdeg : ∀ m : Fin N →₀ ℕ, m.degree = ∑ i, m i := by
    intro m
    classical
    change ∑ i ∈ m.support, m i = _
    exact Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  have key : ∀ D, MvPolynomial.weightedHomogeneousComponent w D F ≠ 0 →
      D ≤ Finset.univ.sup w * F.totalDegree := by
    intro D hne
    obtain ⟨m, hm⟩ : ∃ m, (MvPolynomial.weightedHomogeneousComponent w D F).coeff m ≠ 0 := by
      by_contra h
      apply hne
      apply MvPolynomial.ext
      intro m
      rw [MvPolynomial.coeff_zero]
      by_contra hm'
      exact h ⟨m, hm'⟩
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm
    have hDm : Finsupp.weight w m = D := by
      by_contra hcon
      rw [if_neg hcon] at hm
      exact hm rfl
    have hmsupp : m ∈ F.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hcon
      rw [if_pos hDm] at hm
      exact hm hcon
    have hle : m.degree ≤ F.totalDegree := MvPolynomial.le_totalDegree hmsupp
    calc D = Finsupp.weight w m := hDm.symm
      _ = ∑ i, w i * m i := by
            have hwm : m.sum (fun i c => c • w i) = ∑ i, w i * m i := by
              rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
              exact Finset.sum_congr rfl (fun i _ => by simp [smul_eq_mul, mul_comm])
            rw [Finsupp.weight_apply]
            exact hwm
      _ ≤ Finset.univ.sup w * m.degree := by
            rw [hdeg, Finset.mul_sum]
            exact Finset.sum_le_sum
              (fun i _ => Nat.mul_le_mul (hWmem i) (le_refl _))
      _ ≤ Finset.univ.sup w * F.totalDegree :=
            Nat.mul_le_mul (le_refl _) hle
  have hbound : ∀ D, cD D ≠ 0 → D ≤ Finset.univ.sup w * F.totalDegree := by
    intro D hD
    apply key
    intro h
    exact hD (by simp [cD, h])
  set B := Finset.univ.sup w * F.totalDegree with hB
  have hsum : F = ∑ D ∈ Finset.range (B + 1),
      MvPolynomial.weightedHomogeneousComponent w D F := by
    have h := MvPolynomial.sum_weightedHomogeneousComponent w F
    have hsub : Function.support
        (fun D => MvPolynomial.weightedHomogeneousComponent w D F) ⊆
        ↑(Finset.range (B + 1)) := by
      intro D hD
      have hne : MvPolynomial.weightedHomogeneousComponent w D F ≠ 0 :=
        Function.mem_support.mp hD
      have hle := key D hne
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    rw [finsum_eq_sum_of_support_subset _ hsub] at h
    exact h.symm
  set P : Polynomial ℂ :=
    ∑ D ∈ Finset.range (B + 1), Polynomial.C (cD D) * Polynomial.X ^ D with hPdef
  have hPeval : ∀ c : ℂ, c ≠ 0 → P.eval c = 0 := by
    intro c hc
    have e1 : MvPolynomial.aeval (fun i => c ^ (w i) • v i) F =
        ∑ D ∈ Finset.range (B + 1), c ^ D * cD D := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro D _
      have hwh := GenericFiber.aeval_scale_of_isWeightedHomogeneous
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) D F)
        (R := ℂ) (b := v) (c := c)
      simpa [cD, smul_eq_mul] using hwh
    have e2 : P.eval c = ∑ D ∈ Finset.range (B + 1), c ^ D * cD D := by
      rw [hPdef, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl (fun D _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm])
    rw [e2, ← e1]
    exact hF _ (hcone v hv c hc)
  have hPzero : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({(0 : ℂ)} : Set ℂ)ᶜ) ?_
      (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro c hc
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hc
    exact hPeval c hc
  have hcoeff : ∀ D, D ≤ B → cD D = 0 := by
    intro D hD
    have h0 : P.coeff D = 0 := by rw [hPzero]; simp
    have hDmem : D ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
    rw [hPdef, Polynomial.finsetSum_coeff] at h0
    simp only [Polynomial.coeff_C_mul_X_pow] at h0
    rw [Finset.sum_eq_single D] at h0
    · simpa using h0
    · intro D_ _ hne
      rw [if_neg (Ne.symm hne)]
    · intro hcon
      exact absurd hDmem hcon
  by_cases hDB : D ≤ B
  · exact hcoeff D hDB
  · show cD D = 0
    by_contra hcon
    exact absurd (hbound D hcon) (by omega)
def xWeight (n m o : ℕ) : Fin (n + m + o) → ℕ :=
  Fin.addCases (Fin.addCases (fun _ => 1) (fun _ => 0)) (fun _ => 0)
def yWeight (n m o : ℕ) : Fin (n + m + o) → ℕ :=
  Fin.addCases (Fin.addCases (fun _ => 0) (fun _ => 1)) (fun _ => 0)
def zWeight (n m o : ℕ) : Fin (n + m + o) → ℕ :=
  Fin.addCases (fun _ => 0) (fun _ => 1)
theorem triple_index_trichotomy {n m o : ℕ} (i : Fin (n + m + o)) :
    (∃ k : Fin n, Fin.castAdd o (Fin.castAdd m k) = i) ∨
    (∃ k : Fin m, Fin.castAdd o (Fin.natAdd n k) = i) ∨
    (∃ l : Fin o, Fin.natAdd (n + m) l = i) := by
  by_cases hxy : i.val < n + m
  · by_cases hx : i.val < n
    · left
      refine ⟨⟨i.val, hx⟩, ?_⟩
      ext
      simp [Fin.coe_castAdd]
    · right
      left
      refine ⟨⟨i.val - n, by omega⟩, ?_⟩
      ext
      simp [Fin.coe_castAdd, Fin.coe_natAdd]
      omega
  · right
    right
    refine ⟨⟨i.val - (n + m), by omega⟩, ?_⟩
    ext
    simp [Fin.coe_natAdd]
    omega
theorem tripleRepresentatives_xscale {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {w : Point (n + m + o)} (hw : w ∈ tripleRepresentatives T)
    {c : ℂ} (hc : c ≠ 0) :
    (fun i => c ^ (xWeight n m o i) • w i) ∈ tripleRepresentatives T := by
  obtain ⟨x, y, z, hx, hy, hz, hmem, rfl⟩ := hw
  have heq : (fun i => c ^ (xWeight n m o i) • (joinPoints (joinPoints x y) z) i)
      = joinPoints (joinPoints (c • x) y) z := by
    funext i
    rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
    · simp [xWeight, joinPoints, Fin.addCases_left, pow_one]
    · simp [xWeight, joinPoints, Fin.addCases_left, Fin.addCases_right, pow_zero]
    · simp [xWeight, joinPoints, Fin.addCases_right, pow_zero]
  rw [heq]
  refine ⟨c • x, y, z, smul_ne_zero hc hx, hy, hz, ?_, rfl⟩
  have hxproj : Projectivization.mk ℂ (c • x) (smul_ne_zero hc hx) =
      Projectivization.mk ℂ x hx :=
    (Projectivization.mk_eq_mk_iff' ℂ (c • x) x _ _).2 ⟨c, rfl⟩
  rw [hxproj]
  exact hmem
theorem tripleRepresentatives_yscale {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {w : Point (n + m + o)} (hw : w ∈ tripleRepresentatives T)
    {c : ℂ} (hc : c ≠ 0) :
    (fun i => c ^ (yWeight n m o i) • w i) ∈ tripleRepresentatives T := by
  obtain ⟨x, y, z, hx, hy, hz, hmem, rfl⟩ := hw
  have heq : (fun i => c ^ (yWeight n m o i) • (joinPoints (joinPoints x y) z) i)
      = joinPoints (joinPoints x (c • y)) z := by
    funext i
    rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
    · simp [yWeight, joinPoints, Fin.addCases_left, pow_zero]
    · simp [yWeight, joinPoints, Fin.addCases_left, Fin.addCases_right, pow_one]
    · simp [yWeight, joinPoints, Fin.addCases_right, pow_zero]
  rw [heq]
  refine ⟨x, c • y, z, hx, smul_ne_zero hc hy, hz, ?_, rfl⟩
  have hyproj : Projectivization.mk ℂ (c • y) (smul_ne_zero hc hy) =
      Projectivization.mk ℂ y hy :=
    (Projectivization.mk_eq_mk_iff' ℂ (c • y) y _ _).2 ⟨c, rfl⟩
  rw [hyproj]
  exact hmem
theorem tripleRepresentatives_zscale {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {w : Point (n + m + o)} (hw : w ∈ tripleRepresentatives T)
    {c : ℂ} (hc : c ≠ 0) :
    (fun i => c ^ (zWeight n m o i) • w i) ∈ tripleRepresentatives T := by
  obtain ⟨x, y, z, hx, hy, hz, hmem, rfl⟩ := hw
  have heq : (fun i => c ^ (zWeight n m o i) • (joinPoints (joinPoints x y) z) i)
      = joinPoints (joinPoints x y) (c • z) := by
    funext i
    rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
    · simp [zWeight, joinPoints, Fin.addCases_left, pow_zero]
    · simp [zWeight, joinPoints, Fin.addCases_left, Fin.addCases_right, pow_zero]
    · simp [zWeight, joinPoints, Fin.addCases_right, pow_one]
  rw [heq]
  refine ⟨x, y, c • z, hx, hy, smul_ne_zero hc hz, ?_, rfl⟩
  have hzproj : Projectivization.mk ℂ (c • z) (smul_ne_zero hc hz) =
      Projectivization.mk ℂ z hz :=
    (Projectivization.mk_eq_mk_iff' ℂ (c • z) z _ _).2 ⟨c, rfl⟩
  rw [hzproj]
  exact hmem
theorem tripleIx_mem_whc_x {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {F : Poly (n + m + o)} (hF : F ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (D : ℕ) :
    MvPolynomial.weightedHomogeneousComponent (xWeight n m o) D F ∈
      MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) :=
  whc_mem_of_mem_weightedCone _ _ (fun v hv c hc => tripleRepresentatives_xscale T hv hc) hF D
theorem tripleIx_mem_whc_y {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {F : Poly (n + m + o)} (hF : F ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (D : ℕ) :
    MvPolynomial.weightedHomogeneousComponent (yWeight n m o) D F ∈
      MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) :=
  whc_mem_of_mem_weightedCone _ _ (fun v hv c hc => tripleRepresentatives_yscale T hv hc) hF D
theorem tripleIx_mem_whc_z {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {F : Poly (n + m + o)} (hF : F ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (D : ℕ) :
    MvPolynomial.weightedHomogeneousComponent (zWeight n m o) D F ∈
      MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) :=
  whc_mem_of_mem_weightedCone _ _ (fun v hv c hc => tripleRepresentatives_zscale T hv hc) hF D
abbrev bidegIndex (n m s t : ℕ) :=
  {d : Fin (n + m) →₀ ℕ // (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
    (∑ i : Fin m, d (Fin.natAdd n i)) = t}
instance bidegIndexFintype (n m s t : ℕ) : Fintype (bidegIndex n m s t) := by
  classical
  have hfin := DistinctDistances.TrackB.finite_pairExponents (n := n) (m := m) (s := s) (t := t)
  haveI hfin' : Finite (bidegIndex n m s t) := hfin
  exact Fintype.ofFinite _
def embXY (n m o : ℕ) : Fin (n + m) ↪ Fin (n + m + o) := Fin.castAddEmb o
def embZ (n m o : ℕ) : Fin o ↪ Fin (n + m + o) := Fin.natAddEmb (n + m)
theorem embXY_val (n m o : ℕ) (j : Fin (n + m)) : (embXY n m o j).val = j.val := rfl
theorem embZ_val (n m o : ℕ) (l : Fin o) : (embZ n m o l).val = (n + m) + l.val := rfl
def zInclusion (n m o : ℕ) : Poly o →ₐ[ℂ] Poly (n + m + o) :=
  MvPolynomial.rename (embZ n m o)
def xyPart (n m o : ℕ) (D : Fin (n + m + o) →₀ ℕ) : Fin (n + m) →₀ ℕ :=
  Finsupp.comapDomain (embXY n m o) D (embXY n m o).injective.injOn
def zPart (n m o : ℕ) (D : Fin (n + m + o) →₀ ℕ) : Fin o →₀ ℕ :=
  Finsupp.comapDomain (embZ n m o) D (embZ n m o).injective.injOn
theorem embDomain_at {α β : Type*} (f : α ↪ β) (v : α →₀ ℕ) (a : α) :
    Finsupp.embDomain f v (f a) = v a := by
  have h := congrArg (fun w => w a) (Finsupp.comapDomain_embDomain f v)
  rwa [Finsupp.comapDomain_apply] at h
theorem embDomain_notin {α β : Type*} (f : α ↪ β) (v : α →₀ ℕ) {b : β}
    (hb : ∀ a, f a ≠ b) : Finsupp.embDomain f v b = 0 := by
  rw [Finsupp.embDomain_apply, dif_neg (not_exists.mpr hb)]
theorem xyPart_apply (n m o : ℕ) (D : Fin (n + m + o) →₀ ℕ) (j : Fin (n + m)) :
    xyPart n m o D j = D (embXY n m o j) :=
  Finsupp.comapDomain_apply _ _ _ _
theorem zPart_apply (n m o : ℕ) (D : Fin (n + m + o) →₀ ℕ) (l : Fin o) :
    zPart n m o D l = D (embZ n m o l) :=
  Finsupp.comapDomain_apply _ _ _ _
theorem mapDomain_eq_embDomain {α β : Type*} (e : α ↪ β) (d : α →₀ ℕ) :
    Finsupp.mapDomain (⇑e) d = Finsupp.embDomain e d := by
  apply Finsupp.ext
  intro b
  rw [Finsupp.mapDomain_apply]
  show d.sum (fun a m => (Finsupp.single (e a) m) b) = Finsupp.embDomain e d b
  by_cases hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [embDomain_at]
    show ∑ a' ∈ d.support, (Finsupp.single (e a') (d a')) (e a) = d a
    rw [Finset.sum_eq_single a]
    · rw [Finsupp.single_eq_same]
    · intro a' _ hne
      have hne' : e a' ≠ e a := fun hcon => hne (e.injective hcon)
      exact Finsupp.single_eq_of_ne hne'.symm
    · intro hcon
      rw [Finsupp.single_eq_same]
      exact Finsupp.notMem_support_iff.mp hcon
  · have h0 : Finsupp.embDomain e d b = 0 :=
      embDomain_notin _ _ (fun a ha => hb ⟨a, ha⟩)
    rw [h0]
    show ∑ a' ∈ d.support, (Finsupp.single (e a') (d a')) b = 0
    apply Finset.sum_eq_zero
    intro a' _
    have hne' : e a' ≠ b := fun hcon => hb ⟨a', hcon⟩
    exact Finsupp.single_eq_of_ne hne'.symm
theorem zInclusion_monomial (n m o : ℕ) (γ : Fin o →₀ ℕ) (c : ℂ) :
    zInclusion n m o (MvPolynomial.monomial γ c) =
      MvPolynomial.monomial (Finsupp.embDomain (embZ n m o) γ) c := by
  simp only [zInclusion, MvPolynomial.rename_monomial]
  rw [mapDomain_eq_embDomain]
theorem parts_recombine (n m o : ℕ) (D : Fin (n + m + o) →₀ ℕ) :
    Finsupp.embDomain (embXY n m o) (xyPart n m o D) +
      Finsupp.embDomain (embZ n m o) (zPart n m o D) = D := by
  apply Finsupp.ext
  intro i
  by_cases h : ∃ j : Fin (n + m), embXY n m o j = i
  · obtain ⟨j, rfl⟩ := h
    rw [Finsupp.add_apply, embDomain_at, xyPart_apply]
    have hz : Finsupp.embDomain (embZ n m o) (zPart n m o D) (embXY n m o j) = 0 := by
      apply embDomain_notin
      intro l hl
      have h2 := congrArg Fin.val hl
      rw [embZ_val, embXY_val] at h2
      have := j.isLt
      omega
    rw [hz, add_zero]
  · rw [not_exists] at h
    have hi := i.isLt
    have h' : ∃ l : Fin o, embZ n m o l = i := by
      by_contra hc
      rw [not_exists] at hc
      by_cases hlt : i.val < n + m
      · exact h ⟨i.val, hlt⟩ (Fin.ext (by show i.val = i.val; rfl))
      · have hcon' : n + m ≤ i.val := not_lt.mp hlt
        have hmem : i.val - (n + m) < o := by omega
        have heq : (embZ n m o ⟨i.val - (n + m), hmem⟩).val = i.val := by
          show (n + m) + (i.val - (n + m)) = i.val
          omega
        exact hc ⟨i.val - (n + m), hmem⟩ (Fin.ext heq)
    obtain ⟨l, rfl⟩ := h'
    rw [Finsupp.add_apply, embDomain_at, zPart_apply]
    have hx : Finsupp.embDomain (embXY n m o) (xyPart n m o D) (embZ n m o l) = 0 := by
      apply embDomain_notin
      intro j hj
      have h2 := congrArg Fin.val hj
      rw [embZ_val, embXY_val] at h2
      have := j.isLt
      omega
    rw [hx, zero_add]
def bidegPiece (n m o s t : ℕ) : Submodule ℂ (Poly (n + m + o)) :=
  MvPolynomial.restrictSupport ℂ {D : Fin (n + m + o) →₀ ℕ |
    (∑ i : Fin n, D (Fin.castAdd o (Fin.castAdd m i))) = s ∧
    (∑ i : Fin m, D (Fin.castAdd o (Fin.natAdd n i))) = t}
def bidegMonomial (n m o s t : ℕ) (α : bidegIndex n m s t) : Poly (n + m + o) :=
  MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) α.1) 1
def bidegCoeff (n m o s t : ℕ) (F : Poly (n + m + o)) (α : bidegIndex n m s t) : Poly o :=
  ∑ D ∈ F.support with xyPart n m o D = α.1, MvPolynomial.monomial (zPart n m o D) (F.coeff D)
theorem xyPart_mem_bideg (n m o s t : ℕ) (F : Poly (n + m + o))
    (hF : F ∈ bidegPiece n m o s t) (D : Fin (n + m + o) →₀ ℕ) (hD : D ∈ F.support) :
    xyPart n m o D ∈ {d : Fin (n + m) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t} := by
  have hsupp : ↑F.support ⊆ {D : Fin (n + m + o) →₀ ℕ |
      (∑ i : Fin n, D (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, D (Fin.castAdd o (Fin.natAdd n i))) = t} := by
    have := (MvPolynomial.mem_restrictSupport_iff ℂ).mp hF
    simpa [bidegPiece] using this
  have hDm := hsupp (Finset.mem_coe.mpr hD)
  constructor
  ·
    have e1 : ∀ i : Fin n, (xyPart n m o D) (Fin.castAdd m i) =
        D (Fin.castAdd o (Fin.castAdd m i)) := by
      intro i
      rw [xyPart_apply]
      congr 1
    simp only [e1]
    exact hDm.1
  · have e2 : ∀ i : Fin m, (xyPart n m o D) (Fin.natAdd n i) =
        D (Fin.castAdd o (Fin.natAdd n i)) := by
      intro i
      rw [xyPart_apply]
      congr 1
    simp only [e2]
    exact hDm.2
def fiberIdx (n m o s t : ℕ) (junk : bidegIndex n m s t) (D : Fin (n + m + o) →₀ ℕ) :
    bidegIndex n m s t :=
  if h : xyPart n m o D ∈ {d : Fin (n + m) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t} then ⟨_, h⟩ else junk
theorem fiberIdx_val (n m o s t : ℕ) (junk : bidegIndex n m s t) (D : Fin (n + m + o) →₀ ℕ)
    (hD : xyPart n m o D ∈ {d : Fin (n + m) →₀ ℕ |
      (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
      (∑ i : Fin m, d (Fin.natAdd n i)) = t}) :
    (fiberIdx n m o s t junk D).1 = xyPart n m o D := by
  unfold fiberIdx
  rw [dif_pos hD]
theorem coord_decomp (n m o s t : ℕ) (F : Poly (n + m + o)) (hF : F ∈ bidegPiece n m o s t) :
    F = ∑ α : bidegIndex n m s t,
      bidegMonomial n m o s t α * zInclusion n m o (bidegCoeff n m o s t F α) := by
  classical
  by_cases hsupp : F.support.Nonempty
  · obtain ⟨D₀, hD₀⟩ := hsupp
    have hmem : ∀ D ∈ F.support, xyPart n m o D ∈ {d : Fin (n + m) →₀ ℕ |
        (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
        (∑ i : Fin m, d (Fin.natAdd n i)) = t} :=
      fun D hD => xyPart_mem_bideg n m o s t F hF D hD
    set g := fiberIdx n m o s t ⟨xyPart n m o D₀, hmem D₀ hD₀⟩ with hgdef
    have hg : ∀ D ∈ F.support, (g D).1 = xyPart n m o D := by
      intro D hD
      rw [hgdef]
      exact fiberIdx_val n m o s t _ D (hmem D hD)
    have hexpand : ∀ α : bidegIndex n m s t,
        bidegMonomial n m o s t α * zInclusion n m o (bidegCoeff n m o s t F α) =
        ∑ D ∈ F.support with xyPart n m o D = α.1,
          MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) α.1 +
            Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D) := by
      intro α
      unfold bidegMonomial bidegCoeff
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      rw [zInclusion_monomial, MvPolynomial.monomial_mul_monomial]
      simp only [one_mul]
    have hfilter : ∀ α : bidegIndex n m s t,
        F.support.filter (fun D => g D = α) =
        F.support.filter (fun D => xyPart n m o D = α.1) := by
      intro α
      apply Finset.ext
      intro D
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hD, h1⟩
        exact ⟨hD, (hg D hD).symm.trans (Subtype.ext_iff.mp h1)⟩
      · rintro ⟨hD, h1⟩
        exact ⟨hD, Subtype.ext ((hg D hD).trans h1)⟩
    have hswap : (∑ α : bidegIndex n m s t, ∑ D ∈ F.support with xyPart n m o D = α.1,
          MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) α.1 +
            Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D)) =
        ∑ D ∈ F.support, MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) (xyPart n m o D) +
            Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D) := by
      have hstep : ∀ α : bidegIndex n m s t,
          (∑ D ∈ F.support with xyPart n m o D = α.1,
            MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) α.1 +
              Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D)) =
          (∑ D ∈ F.support with g D = α,
            MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) (g D).1 +
              Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D)) := by
        intro α
        rw [← hfilter α]
        apply Finset.sum_congr rfl
        intro D hD
        have hDα : g D = α := (Finset.mem_filter.mp hD).2
        rw [hDα]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := F.support) (t := Finset.univ)
        (fun D _ => Finset.mem_univ (g D))
        (fun D => MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) (g D).1 +
          Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D))
      calc (∑ α : bidegIndex n m s t, ∑ D ∈ F.support with xyPart n m o D = α.1,
            MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) α.1 +
              Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D))
          = ∑ α : bidegIndex n m s t, ∑ D ∈ F.support with g D = α,
            MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) (g D).1 +
              Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D) :=
            Finset.sum_congr rfl (fun α _ => hstep α)
        _ = ∑ D ∈ F.support, MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) (g D).1 +
            Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D) := hfib
        _ = ∑ D ∈ F.support, MvPolynomial.monomial (Finsupp.embDomain (embXY n m o) (xyPart n m o D) +
            Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D) := by
            apply Finset.sum_congr rfl
            intro D hD
            rw [hg D hD]
    rw [Finset.sum_congr rfl (fun α _ => hexpand α), hswap]
    have hrecombine : ∀ D ∈ F.support, MvPolynomial.monomial
        (Finsupp.embDomain (embXY n m o) (xyPart n m o D) +
          Finsupp.embDomain (embZ n m o) (zPart n m o D)) (F.coeff D) =
        MvPolynomial.monomial D (F.coeff D) := by
      intro D _
      rw [parts_recombine]
    rw [Finset.sum_congr rfl hrecombine]
    exact MvPolynomial.as_sum F
  ·
    have hempty : F.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsupp
    have hF0 : F = 0 := MvPolynomial.support_eq_empty.mp hempty
    have hzero : ∀ α : bidegIndex n m s t, bidegCoeff n m o s t 0 α = 0 := by
      intro α
      unfold bidegCoeff
      simp
    rw [hF0]
    symm
    apply Finset.sum_eq_zero
    intro α _
    rw [hzero α, map_zero, mul_zero]
theorem bideg_sums_xyPart {n m o : ℕ} (D : Fin (n + m + o) →₀ ℕ) :
    (∑ i : Fin n, D (Fin.castAdd o (Fin.castAdd m i))
      = ∑ i : Fin n, (xyPart n m o D) (Fin.castAdd m i)) ∧
    (∑ i : Fin m, D (Fin.castAdd o (Fin.natAdd n i)))
      = ∑ i : Fin m, (xyPart n m o D) (Fin.natAdd n i) := by
  refine ⟨?_, ?_⟩ <;> (apply Finset.sum_congr rfl; intro i _; simp only [xyPart_apply, embXY, embZ, Fin.coe_castAddEmb, Fin.natAddEmb_apply])
theorem fibreSpecialize_monomial {n m o : ℕ} (z : Point o)
    (D : Fin (n + m + (o + 1)) →₀ ℕ) (c : ℂ) :
    fibreSpecialize (q := n + m) (o := o) z (MvPolynomial.monomial D c)
      = MvPolynomial.monomial (xyPart n m (o + 1) D)
        (c * MvPolynomial.eval ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ))
          (MvPolynomial.monomial (zPart n m (o + 1) D) 1)) := by
  classical
  have eX : ∀ j : Fin (n + m),
      Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embXY n m (o + 1)) j) = MvPolynomial.X j := by
    intro j
    show Fin.append _ _ (Fin.castAdd _ j) = _
    rw [Fin.append_left]
  have eZ : ∀ l : Fin (o + 1),
      Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embZ n m (o + 1)) l)
        = MvPolynomial.C (((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) l) := by
    intro l
    show Fin.append _ _ (Fin.natAdd _ l) = _
    rw [Fin.append_right]
    cases l using Fin.cases with
    | zero => simp
    | succ k => simp
  have hsplit : D.prod (fun i k => Fin.append
        (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l))) i ^ k)
      = (xyPart n m (o + 1) D).prod (fun j k => Fin.append
        (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embXY n m (o + 1)) j) ^ k)
        * (zPart n m (o + 1) D).prod (fun l k => Fin.append
        (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embZ n m (o + 1)) l) ^ k) := by
    conv_lhs => rw [← parts_recombine n m (o + 1) D,
      Finsupp.prod_add_index' (fun a => pow_zero _) (fun a b₁ b₂ => pow_add _ _ _)]
    simp only [Finsupp.prod_embDomain]
  have exy : (xyPart n m (o + 1) D).prod
        (fun j k => Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
          (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
          ((embXY n m (o + 1)) j) ^ k)
        = MvPolynomial.monomial (xyPart n m (o + 1) D) 1 := by
    show (∏ j ∈ (xyPart n m (o + 1) D).support, Fin.append
          (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
          (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
          ((embXY n m (o + 1)) j) ^ (xyPart n m (o + 1) D) j)
      = MvPolynomial.monomial (xyPart n m (o + 1) D) 1
    rw [← MvPolynomial.prod_X_pow_eq_monomial]
    apply Finset.prod_congr rfl
    intro j _
    rw [eX j]
  have ez : (zPart n m (o + 1) D).prod
        (fun l k => Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
          (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
          ((embZ n m (o + 1)) l) ^ k)
        = MvPolynomial.C (MvPolynomial.eval ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ))
          (MvPolynomial.monomial (zPart n m (o + 1) D) 1)) := by
    show (∏ l ∈ (zPart n m (o + 1) D).support, Fin.append
          (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
          (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
          ((embZ n m (o + 1)) l) ^ (zPart n m (o + 1) D) l)
      = MvPolynomial.C (MvPolynomial.eval ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ))
        (MvPolynomial.monomial (zPart n m (o + 1) D) 1))
    rw [MvPolynomial.eval_monomial, one_mul]
    trans ∏ l ∈ (zPart n m (o + 1) D).support,
      MvPolynomial.C ((((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) l) ^ (zPart n m (o + 1) D) l)
    · apply Finset.prod_congr rfl
      intro l _
      rw [eZ l, ← map_pow]
    · rw [← map_prod]
      congr 1
  simp only [fibreSpecialize, MvPolynomial.aeval_monomial]
  rw [hsplit, exy, ez, MvPolynomial.algebraMap_eq,
    mul_comm (MvPolynomial.monomial _ 1) _, ← mul_assoc, ← map_mul,
    MvPolynomial.C_mul_monomial, mul_one]
theorem fibreSpecialize_bidegMonomial {n m o s t : ℕ} (z : Point o)
    (α : bidegIndex n m s t) :
    fibreSpecialize (q := n + m) (o := o) z
      (bidegMonomial n m (o + 1) s t α) = MvPolynomial.monomial α.1 1 := by
  classical
  have eσ : ∀ j : Fin (n + m),
      Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embXY n m (o + 1)) j) = MvPolynomial.X j := by
    intro j
    show Fin.append _ _ (Fin.castAdd _ j) = _
    rw [Fin.append_left]
  simp only [bidegMonomial, fibreSpecialize, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_embDomain]
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  show (∏ a ∈ α.1.support,
      Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embXY n m (o + 1)) a) ^ α.1 a)
      = ∏ x ∈ α.1.support, MvPolynomial.X x ^ α.1 x
  apply Finset.prod_congr rfl
  intro j _
  simp only [eσ j]
theorem fibreSpecialize_zInclusion {n m o : ℕ} (z : Point o) (q : Poly (o + 1)) :
    fibreSpecialize (q := n + m) (o := o) z (zInclusion n m (o + 1) q)
      = MvPolynomial.C (MvPolynomial.eval (Fin.cons (1 : ℂ) z) q) := by
  classical
  have eσ : ∀ l : Fin (o + 1),
      Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l)))
        ((embZ n m (o + 1)) l)
        = MvPolynomial.C (((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) l) := by
    intro l
    show Fin.append _ _ (Fin.natAdd _ l) = _
    rw [Fin.append_right]
    cases l using Fin.cases with
    | zero => simp
    | succ k => simp
  have hcomp : (Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : Poly (n + m)))
        (Fin.cons (1 : Poly (n + m)) (fun l : Fin o => MvPolynomial.C (z l))))
        ∘ (embZ n m (o + 1))
      = MvPolynomial.C ∘ ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) := funext eσ
  simp only [zInclusion, fibreSpecialize, MvPolynomial.aeval_rename, hcomp]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [MvPolynomial.aeval_eq_bind₁] at hp hq
    simp [hp, hq]
  | mul_X p k hp =>
    simp only [MvPolynomial.aeval_eq_bind₁] at hp
    simp [hp]
theorem exists_coeff_ne_zero_of_ne_zero {N : ℕ} (G : Poly N) (h : G ≠ 0) :
    ∃ m, G.coeff m ≠ 0 := by
  by_contra hc
  apply h
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_zero]
  by_contra hm'
  exact hc ⟨m, hm'⟩
theorem weight_eq_sum {N : ℕ} (w : Fin N → ℕ) (m : Fin N →₀ ℕ) :
    Finsupp.weight w m = ∑ i, w i * m i := by
  have hwm : m.sum (fun i c => c • w i) = ∑ i, w i * m i := by
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    exact Finset.sum_congr rfl (fun i _ => by simp [smul_eq_mul, mul_comm])
  rw [Finsupp.weight_apply]
  exact hwm
theorem weight_le_totalDegree {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, w i ≤ 1) (F : Poly N)
    (m : Fin N →₀ ℕ) (hm : m ∈ F.support) : Finsupp.weight w m ≤ F.totalDegree := by
  calc Finsupp.weight w m = ∑ i, w i * m i := weight_eq_sum w m
    _ ≤ ∑ i, 1 * m i := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.mul_le_mul (hw i) (le_refl _)
    _ = m.degree := by
          simp only [one_mul]
          exact (RulingMaps.degree_eq_sum_univ m).symm
    _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hm
theorem xWeight_le_one (n m o : ℕ) (i : Fin (n + m + o)) : xWeight n m o i ≤ 1 := by
  rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · simp [xWeight, Fin.addCases_left]
  · simp [xWeight, Fin.addCases_left, Fin.addCases_right]
  · simp [xWeight, Fin.addCases_right]
theorem yWeight_le_one (n m o : ℕ) (i : Fin (n + m + o)) : yWeight n m o i ≤ 1 := by
  rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · simp [yWeight, Fin.addCases_left]
  · simp [yWeight, Fin.addCases_left, Fin.addCases_right]
  · simp [yWeight, Fin.addCases_right]
theorem zWeight_le_one (n m o : ℕ) (i : Fin (n + m + o)) : zWeight n m o i ≤ 1 := by
  rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · simp [zWeight, Fin.addCases_left]
  · simp [zWeight, Fin.addCases_left, Fin.addCases_right]
  · simp [zWeight, Fin.addCases_right]
theorem whc_oneNE_zero_bound {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, w i ≤ 1) (F : Poly N)
    (D : ℕ) (hne : MvPolynomial.weightedHomogeneousComponent w D F ≠ 0) :
    D ≤ F.totalDegree := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero_of_ne_zero _ hne
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm
  have hDm : Finsupp.weight w m = D := by
    by_contra hcon
    rw [if_neg hcon] at hm
    exact hm rfl
  rw [if_pos hDm] at hm
  have hmsupp : m ∈ F.support := MvPolynomial.mem_support_iff.mpr hm
  calc D = Finsupp.weight w m := hDm.symm
    _ ≤ F.totalDegree := weight_le_totalDegree w hw F m hmsupp
theorem whc_support_subset {N : ℕ} (w : Fin N → ℕ) (F : Poly N) (D : ℕ) :
    (MvPolynomial.weightedHomogeneousComponent w D F).support ⊆ F.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm
  by_cases hwd : Finsupp.weight w m = D
  · rw [if_pos hwd] at hm
    exact hm
  · rw [if_neg hwd] at hm
    exact absurd rfl hm
theorem whc_preserves_homog {N : ℕ} (w v : Fin N → ℕ) (H : Poly N) (a d : ℕ)
    (hH : MvPolynomial.IsWeightedHomogeneous w H a) :
    MvPolynomial.IsWeightedHomogeneous w
      (MvPolynomial.weightedHomogeneousComponent v d H) a := by
  intro m hm
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hm
  by_cases hwd : Finsupp.weight v m = d
  · rw [if_pos hwd] at hm
    exact hH hm
  · rw [if_neg hwd] at hm
    exact absurd rfl hm
def BComp (n m o : ℕ) (a b : ℕ) (F : Poly (n + m + o)) : Poly (n + m + o) :=
  MvPolynomial.weightedHomogeneousComponent (yWeight n m o) b
    (MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F)
theorem BComp_mem_Ix {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    {F : Poly (n + m + o)} (hF : F ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (a b : ℕ) : BComp n m o a b F ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) :=
  tripleIx_mem_whc_y T (tripleIx_mem_whc_x T hF a) b
theorem bidegComp_sum (n m o : ℕ) (F : Poly (n + m + o)) :
    F = ∑ a ∈ Finset.range (F.totalDegree + 1), ∑ b ∈ Finset.range (F.totalDegree + 1),
      BComp n m o a b F := by
  have hx : F = ∑ a ∈ Finset.range (F.totalDegree + 1),
      MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F := by
    have h := MvPolynomial.sum_weightedHomogeneousComponent (xWeight n m o) F
    have hsub : Function.support
        (fun D => MvPolynomial.weightedHomogeneousComponent (xWeight n m o) D F) ⊆
        ↑(Finset.range (F.totalDegree + 1)) := by
      intro D hD
      have hne := Function.mem_support.mp hD
      have hle := whc_oneNE_zero_bound _ (xWeight_le_one n m o) F D hne
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    rw [finsum_eq_sum_of_support_subset _ hsub] at h
    exact h.symm
  calc F = ∑ a ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F := hx
    _ = ∑ a ∈ Finset.range (F.totalDegree + 1), ∑ b ∈ Finset.range (F.totalDegree + 1),
        BComp n m o a b F := by
        apply Finset.sum_congr rfl
        intro a _
        have hy : MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F =
            ∑ b ∈ Finset.range (F.totalDegree + 1),
              MvPolynomial.weightedHomogeneousComponent (yWeight n m o) b
                (MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F) := by
          have h := MvPolynomial.sum_weightedHomogeneousComponent (yWeight n m o)
            (MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F)
          have hsub : Function.support (fun D =>
              MvPolynomial.weightedHomogeneousComponent (yWeight n m o) D
                (MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F)) ⊆
              ↑(Finset.range (F.totalDegree + 1)) := by
            intro D hD
            have hne := Function.mem_support.mp hD
            obtain ⟨e, he⟩ := exists_coeff_ne_zero_of_ne_zero _ hne
            rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he
            have hDe : Finsupp.weight (yWeight n m o) e = D := by
              by_contra hc2
              rw [if_neg hc2] at he
              exact he rfl
            rw [if_pos hDe] at he
            have heF : e ∈ F.support :=
              whc_support_subset _ _ _ (MvPolynomial.mem_support_iff.mpr he)
            have hle := weight_le_totalDegree (yWeight n m o) (yWeight_le_one n m o) F e heF
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          rw [finsum_eq_sum_of_support_subset _ hsub] at h
          exact h.symm
        rw [hy]
        rfl
theorem zComp_sum (n m o : ℕ) (G : Poly (n + m + o)) :
    G = ∑ d ∈ Finset.range (G.totalDegree + 1),
      MvPolynomial.weightedHomogeneousComponent (zWeight n m o) d G := by
  have h := MvPolynomial.sum_weightedHomogeneousComponent (zWeight n m o) G
  have hsub : Function.support
      (fun D => MvPolynomial.weightedHomogeneousComponent (zWeight n m o) D G) ⊆
      ↑(Finset.range (G.totalDegree + 1)) := by
    intro D hD
    have hne := Function.mem_support.mp hD
    have hle := whc_oneNE_zero_bound _ (zWeight_le_one n m o) G D hne
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsub] at h
  exact h.symm
theorem whc_eq_zero_of_gt {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, w i ≤ 1) (F : Poly N)
    (D : ℕ) (hD : F.totalDegree < D) :
    MvPolynomial.weightedHomogeneousComponent w D F = 0 := by
  by_contra hne
  exact absurd (whc_oneNE_zero_bound w hw F D hne) (by omega)
theorem BComp_eq_zero_of_gt_x (n m o : ℕ) (F : Poly (n + m + o)) (a b : ℕ)
    (ha : F.totalDegree < a) : BComp n m o a b F = 0 := by
  have h0 : MvPolynomial.weightedHomogeneousComponent (xWeight n m o) a F = 0 :=
    whc_eq_zero_of_gt _ (xWeight_le_one n m o) F a ha
  simp only [BComp, h0, map_zero]
theorem BComp_eq_zero_of_gt_y (n m o : ℕ) (F : Poly (n + m + o)) (a b : ℕ)
    (hb : F.totalDegree < b) : BComp n m o a b F = 0 := by
  by_contra hne
  obtain ⟨e, he⟩ := exists_coeff_ne_zero_of_ne_zero _ hne
  simp only [BComp] at he
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he
  have hDm : Finsupp.weight (yWeight n m o) e = b := by
    by_contra hc2
    rw [if_neg hc2] at he
    exact he rfl
  rw [if_pos hDm] at he
  have heF : e ∈ F.support :=
    whc_support_subset _ _ _ (MvPolynomial.mem_support_iff.mpr he)
  exact absurd (weight_le_totalDegree _ (yWeight_le_one n m o) F e heF) (by omega)
theorem whc_of_homog {N : ℕ} (w : Fin N → ℕ) (H : Poly N) (D E : ℕ)
    (hH : MvPolynomial.IsWeightedHomogeneous w H E) :
    MvPolynomial.weightedHomogeneousComponent w D H = if D = E then H else 0 := by
  by_cases hDE : D = E
  · rw [if_pos hDE]
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hwm : Finsupp.weight w m = D
    · rw [if_pos hwm]
    · rw [if_neg hwm]
      have h0 : H.coeff m = 0 := by
        by_contra hcon
        have hcon' : H.coeff m ≠ 0 := fun h => hcon h
        have hE := hH hcon'
        omega
      exact h0.symm
  · rw [if_neg hDE]
    apply MvPolynomial.ext
    intro m
    by_cases hwm : Finsupp.weight w m = D
    · rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwm]
      by_contra hcon
      have hE := hH hcon
      omega
    · simp [MvPolynomial.coeff_weightedHomogeneousComponent, hwm]
theorem BComp_map_sum {n m o : ℕ} (a b : ℕ) {ι : Type*} (F : Finset ι)
    (g : ι → Poly (n + m + o)) :
    BComp n m o a b (∑ i ∈ F, g i) = ∑ i ∈ F, BComp n m o a b (g i) := by
  simp only [BComp, map_sum]
theorem BComp_eq_self_of_bideg {n m o A B : ℕ} (H : Poly (n + m + o))
    (hA : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) H A)
    (hB : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) H B) :
    BComp n m o A B H = H := by
  simp only [BComp]
  rw [whc_of_homog _ _ _ _ hA, if_pos rfl, whc_of_homog _ _ _ _ hB, if_pos rfl]
theorem BComp_eq_zero_of_bideg_ne {n m o s t A B : ℕ} (H : Poly (n + m + o))
    (hA : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) H A)
    (hB : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) H B)
    (h : s ≠ A ∨ t ≠ B) : BComp n m o s t H = 0 := by
  simp only [BComp]
  rcases h with hs | ht
  · rw [whc_of_homog _ _ _ _ hA, if_neg hs, map_zero]
  · have hpres : MvPolynomial.IsWeightedHomogeneous (yWeight n m o)
        (MvPolynomial.weightedHomogeneousComponent (xWeight n m o) s H) B :=
      whc_preserves_homog _ _ _ _ _ hB
    rw [whc_of_homog _ _ _ _ hpres, if_neg ht]
theorem BComp_product_piece {n m o s t a b sk tk : ℕ} (H Gk : Poly (n + m + o))
    (hHx : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) H a)
    (hHy : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) H b)
    (hGx : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) Gk sk)
    (hGy : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) Gk tk) :
    BComp n m o s t (H * Gk) =
      if (a + sk = s ∧ b + tk = t) then H * Gk else 0 := by
  have hA : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) (H * Gk) (a + sk) :=
    hHx.mul hGx
  have hB : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) (H * Gk) (b + tk) :=
    hHy.mul hGy
  by_cases h : (a + sk = s ∧ b + tk = t)
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := h
    rw [← h1, ← h2]
    exact BComp_eq_self_of_bideg _ hA hB
  · rw [if_neg h]
    by_cases ha : a + sk = s
    · have htb : b + tk ≠ t := fun ht => h ⟨ha, ht⟩
      exact BComp_eq_zero_of_bideg_ne _ hA hB (Or.inr (Ne.symm htb))
    · exact BComp_eq_zero_of_bideg_ne _ hA hB (Or.inl (Ne.symm ha))
theorem BComp_product_eq {n m o s t : ℕ} (c Gk : Poly (n + m + o)) (sk tk : ℕ)
    (hGx : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) Gk sk)
    (hGy : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) Gk tk)
    (hsk : sk ≤ s) (htk : tk ≤ t) :
    BComp n m o s t (c * Gk) = (BComp n m o (s - sk) (t - tk) c) * Gk := by
  classical
  have hcsum := bidegComp_sum n m o c
  have hmul : c * Gk
      = ∑ a ∈ Finset.range (c.totalDegree + 1), ∑ b ∈ Finset.range (c.totalDegree + 1),
        (BComp n m o a b c) * Gk := by
    conv_lhs => rw [hcsum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
  have hlin : BComp n m o s t (c * Gk)
      = ∑ a ∈ Finset.range (c.totalDegree + 1), ∑ b ∈ Finset.range (c.totalDegree + 1),
        BComp n m o s t ((BComp n m o a b c) * Gk) := by
    rw [hmul]
    simp only [BComp_map_sum]
  have hpiece : ∀ a b : ℕ, BComp n m o s t ((BComp n m o a b c) * Gk)
      = if (a + sk = s ∧ b + tk = t) then (BComp n m o a b c) * Gk else 0 := by
    intro a b
    apply BComp_product_piece
    · exact whc_preserves_homog _ _ _ _ _
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    · exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact hGx
    · exact hGy
  have hA : ∀ a : ℕ, (a + sk = s) = (a = s - sk) := fun a => propext (by omega)
  have hB : ∀ b : ℕ, (b + tk = t) = (b = t - tk) := fun b => propext (by omega)
  have hinner : ∀ a : ℕ, (∑ b ∈ Finset.range (c.totalDegree + 1),
        (if (a + sk = s ∧ b + tk = t) then (BComp n m o a b c) * Gk else 0))
      = if a + sk = s then
        (if (t - tk) ∈ Finset.range (c.totalDegree + 1)
          then (BComp n m o a (t - tk) c) * Gk else 0) else 0 := by
    intro a
    by_cases ha : a + sk = s
    · have hpred : ∀ b : ℕ, ((a + sk = s ∧ b + tk = t) = (b = t - tk)) :=
        fun b => propext (by omega)
      simp only [if_pos ha, hpred]
      rw [Finset.sum_ite_eq']
    · simp only [if_neg ha]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      exact fun hcon => ha hcon.1
  rw [hlin]
  simp only [hpiece]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  simp only [hA]
  rw [Finset.sum_ite_eq']
  by_cases hAmem : (s - sk) ∈ Finset.range (c.totalDegree + 1)
  · rw [if_pos hAmem]
    by_cases hBmem : (t - tk) ∈ Finset.range (c.totalDegree + 1)
    · rw [if_pos hBmem]
    · rw [if_neg hBmem]
      have hB2 : c.totalDegree < t - tk := by
        simp only [Finset.mem_range, not_lt] at hBmem
        omega
      have h0 : BComp n m o (s - sk) (t - tk) c = 0 :=
        BComp_eq_zero_of_gt_y n m o c (s - sk) (t - tk) hB2
      rw [h0, zero_mul]
  · rw [if_neg hAmem]
    have hA2 : c.totalDegree < s - sk := by
      simp only [Finset.mem_range, not_lt] at hAmem
      omega
    have h0 : BComp n m o (s - sk) (t - tk) c = 0 :=
      BComp_eq_zero_of_gt_x n m o c (s - sk) (t - tk) hA2
    rw [h0, zero_mul]
theorem tripleIx_trihomog_gens {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) :
    ∃ (ι : Type) (_ : Fintype ι) (G : ι → Poly (n + m + o)) (sk tk uk : ι → ℕ),
      (∀ i, G i ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T)) ∧
      (∀ i, MvPolynomial.IsWeightedHomogeneous (xWeight n m o) (G i) (sk i)) ∧
      (∀ i, MvPolynomial.IsWeightedHomogeneous (yWeight n m o) (G i) (tk i)) ∧
      (∀ i, MvPolynomial.IsWeightedHomogeneous (zWeight n m o) (G i) (uk i)) ∧
      MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) ≤ Ideal.span (Set.range G) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (Poly (n + m + o)),
      Submodule.span (Poly (n + m + o)) ↑s =
        MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) :=
    IsNoetherian.noetherian _
  set B : ℕ := s.sup (fun g => g.totalDegree) with hBdef
  have hBle : ∀ g ∈ s, g.totalDegree ≤ B := fun g hg => Finset.le_sup hg
  refine ⟨(Σ g : ↥s, Σ a : Fin (g.1.totalDegree + 1), Σ b : Fin (g.1.totalDegree + 1),
      Fin ((BComp n m o a b g.1).totalDegree + 1)), inferInstance,
    fun i => MvPolynomial.weightedHomogeneousComponent (zWeight n m o) i.2.2.2
      (BComp n m o i.2.1 i.2.2.1 i.1.1),
    fun i => i.2.1, fun i => i.2.2.1, fun i => i.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmem : (i.1.1 : Poly (n + m + o)) ∈
        MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) := by
      have h1 : (i.1.1 : Poly (n + m + o)) ∈
          Submodule.span (Poly (n + m + o)) (↑s : Set (Poly (n + m + o))) :=
        Submodule.subset_span (Finset.mem_coe.mpr i.1.2)
      rw [hs] at h1
      exact h1
    exact tripleIx_mem_whc_z T (BComp_mem_Ix T hmem _ _) _
  · intro i
    exact whc_preserves_homog _ _ _ _ _
      (whc_preserves_homog _ _ _ _ _
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  · intro i
    exact whc_preserves_homog _ _ _ _ _
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  · intro i
    exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
  ·
    have hgen : ∀ g : ↥s, (g.1 : Poly (n + m + o)) ∈
        Ideal.span (Set.range (fun i : (Σ g : ↥s, Σ a : Fin (g.1.totalDegree + 1),
            Σ b : Fin (g.1.totalDegree + 1),
            Fin ((BComp n m o a b g.1).totalDegree + 1)) =>
          MvPolynomial.weightedHomogeneousComponent (zWeight n m o) i.2.2.2
            (BComp n m o i.2.1 i.2.2.1 i.1.1))) := by
      intro g
      have e2 : ∀ a b : ℕ, BComp n m o a b g.1 =
          ∑ d : Fin ((BComp n m o a b g.1).totalDegree + 1),
            MvPolynomial.weightedHomogeneousComponent (zWeight n m o) d
              (BComp n m o a b g.1) := by
        intro a b
        have hz := zComp_sum n m o (BComp n m o a b g.1)
        nth_rewrite 1 [hz]
        simp only [← Fin.sum_univ_eq_sum_range]
      have hdecomp : (g.1 : Poly (n + m + o)) =
          ∑ a : Fin (g.1.totalDegree + 1), ∑ b : Fin (g.1.totalDegree + 1),
          ∑ d : Fin ((BComp n m o a b g.1).totalDegree + 1),
            MvPolynomial.weightedHomogeneousComponent (zWeight n m o) d
              (BComp n m o a b g.1) := by
        have hbd := bidegComp_sum n m o g.1
        nth_rewrite 1 [hbd]
        simp only [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact e2 a b
      nth_rewrite 1 [hdecomp]
      apply Ideal.sum_mem
      intro a _
      apply Ideal.sum_mem
      intro b _
      apply Ideal.sum_mem
      intro d _
      apply Ideal.subset_span
      exact ⟨⟨g, a, b, d⟩, rfl⟩
    rw [← hs]
    apply Submodule.span_le.mpr
    intro g hg
    obtain ⟨g', rfl⟩ : ∃ g' : ↥s, ((g'.1 : Poly (n + m + o)) = g) :=
      ⟨⟨g, Finset.mem_coe.mp hg⟩, rfl⟩
    exact hgen g'
theorem xWeight_castAdd (n m o : ℕ) (j : Fin n) :
    xWeight n m o (Fin.castAdd o (Fin.castAdd m j)) = 1 := by
  simp [xWeight, Fin.addCases_left]
theorem xWeight_eq_sum (n m o : ℕ) (d : Fin (n + m + o) →₀ ℕ) :
    Finsupp.weight (xWeight n m o) d
      = ∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i)) := by
  rw [weight_eq_sum]
  have him : ∀ j : Fin n, xWeight n m o (Fin.castAdd o (Fin.castAdd m j)) *
      d (Fin.castAdd o (Fin.castAdd m j)) = d (Fin.castAdd o (Fin.castAdd m j)) := by
    intro j
    rw [xWeight_castAdd]
    exact one_mul _
  have hinj : Function.Injective
      (fun j : Fin n => Fin.castAdd o (Fin.castAdd m j)) := by
    intro a b hab
    have h2 : a.val = b.val := by
      have h3 := congrArg Fin.val hab
      simpa [Fin.coe_castAdd] using h3
    exact Fin.ext h2
  calc ∑ i, xWeight n m o i * d i
      = ∑ i ∈ Finset.univ.image (fun j : Fin n => Fin.castAdd o (Fin.castAdd m j)),
        xWeight n m o i * d i := by
        apply Eq.symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hw0 : xWeight n m o i = 0 := by
          rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
          · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩) hi
          · simp [xWeight, Fin.addCases_left, Fin.addCases_right]
          · simp [xWeight, Fin.addCases_right]
        rw [hw0, zero_mul]
    _ = ∑ j : Fin n, d (Fin.castAdd o (Fin.castAdd m j)) := by
        rw [Finset.sum_image hinj.injOn]
        exact Finset.sum_congr rfl (fun j _ => him j)
theorem yWeight_castAdd (n m o : ℕ) (j : Fin m) :
    yWeight n m o (Fin.castAdd o (Fin.natAdd n j)) = 1 := by
  simp [yWeight, Fin.addCases_left, Fin.addCases_right]
theorem yWeight_eq_sum (n m o : ℕ) (d : Fin (n + m + o) →₀ ℕ) :
    Finsupp.weight (yWeight n m o) d
      = ∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i)) := by
  rw [weight_eq_sum]
  have him : ∀ j : Fin m, yWeight n m o (Fin.castAdd o (Fin.natAdd n j)) *
      d (Fin.castAdd o (Fin.natAdd n j)) = d (Fin.castAdd o (Fin.natAdd n j)) := by
    intro j
    rw [yWeight_castAdd]
    exact one_mul _
  have hinj : Function.Injective
      (fun j : Fin m => Fin.castAdd o (Fin.natAdd n j)) := by
    intro a b hab
    have h2 : a.val = b.val := by
      have h3 := congrArg Fin.val hab
      simpa [Fin.coe_castAdd, Fin.coe_natAdd] using h3
    exact Fin.ext h2
  calc ∑ i, yWeight n m o i * d i
      = ∑ i ∈ Finset.univ.image (fun j : Fin m => Fin.castAdd o (Fin.natAdd n j)),
        yWeight n m o i * d i := by
        apply Eq.symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hw0 : yWeight n m o i = 0 := by
          rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
          · simp [yWeight, Fin.addCases_left]
          · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩) hi
          · simp [yWeight, Fin.addCases_right]
        rw [hw0, zero_mul]
    _ = ∑ j : Fin m, d (Fin.castAdd o (Fin.natAdd n j)) := by
        rw [Finset.sum_image hinj.injOn]
        exact Finset.sum_congr rfl (fun j _ => him j)
theorem fibreSpecialize_BComp_monomial {n m o s t : ℕ} (z : Point o)
    (D : Fin (n + m + (o + 1)) →₀ ℕ) (e : ℂ) :
    fibreSpecialize (q := n + m) (o := o) z
      (BComp n m (o + 1) s t (MvPolynomial.monomial D e))
      = ∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1
        ((fibreSpecialize (q := n + m) (o := o) z (MvPolynomial.monomial D e)).coeff β.1) := by
  classical
  have hHx : MvPolynomial.IsWeightedHomogeneous (xWeight n m (o + 1))
      (MvPolynomial.monomial D e) (Finsupp.weight (xWeight n m (o + 1)) D) :=
    MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl
  have hHy : MvPolynomial.IsWeightedHomogeneous (yWeight n m (o + 1))
      (MvPolynomial.monomial D e) (Finsupp.weight (yWeight n m (o + 1)) D) :=
    MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl
  have hfib1 : fibreSpecialize z (MvPolynomial.monomial D e)
      = MvPolynomial.monomial (xyPart n m (o + 1) D)
        (e * (zPart n m (o + 1) D).prod
          (fun a e' => ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) a ^ e')) := by
    rw [fibreSpecialize_monomial z D e, MvPolynomial.eval_monomial, one_mul]
  by_cases hs : s = Finsupp.weight (xWeight n m (o + 1)) D
  · by_cases ht : t = Finsupp.weight (yWeight n m (o + 1)) D
    ·
      have hB : BComp n m (o + 1) s t (MvPolynomial.monomial D e)
          = MvPolynomial.monomial D e := by
        rw [hs, ht]
        exact BComp_eq_self_of_bideg _ hHx hHy
      have hmem : xyPart n m (o + 1) D ∈ {d : Fin (n + m) →₀ ℕ |
          (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
          (∑ i : Fin m, d (Fin.natAdd n i)) = t} := by
        have t1 := (bideg_sums_xyPart (n := n) (m := m) (o := o + 1) D).1
        have t2 := (bideg_sums_xyPart (n := n) (m := m) (o := o + 1) D).2
        refine ⟨?_, ?_⟩
        · rw [← t1, ← xWeight_eq_sum]; exact hs.symm
        · rw [← t2, ← yWeight_eq_sum]; exact ht.symm
      rw [hB, hfib1]
      have hcoeff : ∀ β : bidegIndex n m s t,
          (MvPolynomial.monomial (xyPart n m (o + 1) D)
            (e * (zPart n m (o + 1) D).prod
              (fun a e' => ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) a ^ e'))).coeff β.1
          = if xyPart n m (o + 1) D = β.1 then
            e * (zPart n m (o + 1) D).prod
              (fun a e' => ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) a ^ e') else 0 := by
        intro β
        rw [MvPolynomial.coeff_monomial]
      simp only [hcoeff]
      rw [Finset.sum_eq_single (⟨xyPart n m (o + 1) D, hmem⟩ : bidegIndex n m s t)]
      · have hif : xyPart n m (o + 1) D
            = (⟨xyPart n m (o + 1) D, hmem⟩ : bidegIndex n m s t).1 := rfl
        rw [if_pos hif]
      · intro β _ hne
        have hcon : ¬ (xyPart n m (o + 1) D = β.1) := by
          intro h
          exact hne (Subtype.ext h).symm
        rw [if_neg hcon, MvPolynomial.monomial_zero]
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
    ·
      have hB : BComp n m (o + 1) s t (MvPolynomial.monomial D e) = 0 := by
        apply BComp_eq_zero_of_bideg_ne _ hHx hHy
        right
        exact ht
      rw [hB, map_zero, hfib1]
      symm
      apply Finset.sum_eq_zero
      intro β _
      have hcon : ¬ (xyPart n m (o + 1) D = β.1) := by
        intro h
        have e1 : s = Finsupp.weight (xWeight n m (o + 1)) D := hs
        have e2 : t = Finsupp.weight (yWeight n m (o + 1)) D := by
          have t2 := (bideg_sums_xyPart (n := n) (m := m) (o := o + 1) D).2
          have hβ : (∑ i : Fin m, β.1 (Fin.natAdd n i)) = t := β.2.2
          rw [← h] at hβ
          rw [← t2, ← yWeight_eq_sum] at hβ
          exact hβ.symm
        exact ht e2
      rw [MvPolynomial.coeff_monomial, if_neg hcon, MvPolynomial.monomial_zero]
  ·
    have hB : BComp n m (o + 1) s t (MvPolynomial.monomial D e) = 0 := by
      apply BComp_eq_zero_of_bideg_ne _ hHx hHy
      left
      exact hs
    rw [hB, map_zero, hfib1]
    symm
    apply Finset.sum_eq_zero
    intro β _
    have hcon : ¬ (xyPart n m (o + 1) D = β.1) := by
      intro h
      have e1 : s = Finsupp.weight (xWeight n m (o + 1)) D := by
        have t1 := (bideg_sums_xyPart (n := n) (m := m) (o := o + 1) D).1
        have hβ : (∑ i : Fin n, β.1 (Fin.castAdd m i)) = s := β.2.1
        rw [← h] at hβ
        rw [← t1, ← xWeight_eq_sum] at hβ
        exact hβ.symm
      exact hs e1
    rw [MvPolynomial.coeff_monomial, if_neg hcon, MvPolynomial.monomial_zero]
theorem BComp_eq_self_of_mem_piece (n m o s t : ℕ) (F : Poly (n + m + o))
    (hF : F ∈ bidegPiece n m o s t) : BComp n m o s t F = F := by
  have hsupp : ↑F.support ⊆ {D : Fin (n + m + o) →₀ ℕ |
      (∑ i : Fin n, D (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, D (Fin.castAdd o (Fin.natAdd n i))) = t} := by
    have := (MvPolynomial.mem_restrictSupport_iff ℂ).mp hF
    simpa [bidegPiece] using this
  have hx : MvPolynomial.weightedHomogeneousComponent (xWeight n m o) s F = F := by
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hwm : Finsupp.weight (xWeight n m o) d = s
    · rw [if_pos hwm]
    · rw [if_neg hwm]
      have h0 : F.coeff d = 0 := by
        by_contra hcon
        have hsupp'd : d ∈ F.support := MvPolynomial.mem_support_iff.mpr hcon
        have hMs := hsupp (Finset.mem_coe.mpr hsupp'd)
        have e : Finsupp.weight (xWeight n m o) d = s := by
          rw [xWeight_eq_sum]
          exact hMs.1
        exact hwm e
      exact h0.symm
  have hy : MvPolynomial.weightedHomogeneousComponent (yWeight n m o) t F = F := by
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hwm : Finsupp.weight (yWeight n m o) d = t
    · rw [if_pos hwm]
    · rw [if_neg hwm]
      have h0 : F.coeff d = 0 := by
        by_contra hcon
        have hsupp'd : d ∈ F.support := MvPolynomial.mem_support_iff.mpr hcon
        have hMs := hsupp (Finset.mem_coe.mpr hsupp'd)
        have e : Finsupp.weight (yWeight n m o) d = t := by
          rw [yWeight_eq_sum]
          exact hMs.2
        exact hwm e
      exact h0.symm
  show MvPolynomial.weightedHomogeneousComponent (yWeight n m o) t
    (MvPolynomial.weightedHomogeneousComponent (xWeight n m o) s F) = F
  rw [hx]
  exact hy
theorem mem_bidegPiece_of_homog (n m o s t : ℕ) (H : Poly (n + m + o))
    (hA : MvPolynomial.IsWeightedHomogeneous (xWeight n m o) H s)
    (hB : MvPolynomial.IsWeightedHomogeneous (yWeight n m o) H t) :
    H ∈ bidegPiece n m o s t := by
  have hset : bidegPiece n m o s t = MvPolynomial.restrictSupport ℂ {D : Fin (n + m + o) →₀ ℕ |
      (∑ i : Fin n, D (Fin.castAdd o (Fin.castAdd m i))) = s ∧
      (∑ i : Fin m, D (Fin.castAdd o (Fin.natAdd n i))) = t} := rfl
  rw [hset, MvPolynomial.mem_restrictSupport_iff]
  intro D hD
  rw [Finset.mem_coe] at hD
  constructor
  · rw [← xWeight_eq_sum]
    exact hA (MvPolynomial.mem_support_iff.mp hD)
  · rw [← yWeight_eq_sum]
    exact hB (MvPolynomial.mem_support_iff.mp hD)
abbrev NGenIdx (n m s t : ℕ) (ι : Type) (sk tk : ι → ℕ) : Type :=
  Σ k : ι, bidegIndex n m (s - sk k) (t - tk k)
instance NGenIdxFintype (n m s t : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (sk tk : ι → ℕ) : Fintype (NGenIdx n m s t ι sk tk) := inferInstance
def NGenElem (n m o s t : ℕ) {ι : Type} (G : ι → Poly (n + m + o)) (sk tk : ι → ℕ)
    (k : ι) (α : bidegIndex n m (s - sk k) (t - tk k)) : Poly (n + m + o) :=
  if _ : sk k ≤ s ∧ tk k ≤ t then
    bidegMonomial n m o (s - sk k) (t - tk k) α * G k
  else 0
theorem embDomain_bideg_sums (n m o s t : ℕ) (α : bidegIndex n m s t) :
    (∑ i : Fin n, (Finsupp.embDomain (embXY n m o) α.1) (Fin.castAdd o (Fin.castAdd m i))) = s ∧
    (∑ i : Fin m, (Finsupp.embDomain (embXY n m o) α.1) (Fin.castAdd o (Fin.natAdd n i))) = t := by
  constructor
  · have e : ∀ i : Fin n, (Finsupp.embDomain (embXY n m o) α.1)
        (Fin.castAdd o (Fin.castAdd m i)) = α.1 (Fin.castAdd m i) := by
      intro i
      have h := embDomain_at (embXY n m o) α.1 (Fin.castAdd m i)
      exact h
    simp only [e]
    exact α.2.1
  · have e : ∀ i : Fin m, (Finsupp.embDomain (embXY n m o) α.1)
        (Fin.castAdd o (Fin.natAdd n i)) = α.1 (Fin.natAdd n i) := by
      intro i
      have h := embDomain_at (embXY n m o) α.1 (Fin.natAdd n i)
      exact h
    simp only [e]
    exact α.2.2
theorem NGenElem_mem (n m o s t : ℕ) {ι : Type}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    (G : ι → Poly (n + m + o)) (sk tk : ι → ℕ)
    (hG : ∀ k, G k ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (hx : ∀ k, MvPolynomial.IsWeightedHomogeneous (xWeight n m o) (G k) (sk k))
    (hy : ∀ k, MvPolynomial.IsWeightedHomogeneous (yWeight n m o) (G k) (tk k))
    (k : ι) (α : bidegIndex n m (s - sk k) (t - tk k)) :
    NGenElem n m o s t G sk tk k α ∈ bidegPiece n m o s t ∧
    NGenElem n m o s t G sk tk k α ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) := by
  unfold NGenElem
  by_cases h : sk k ≤ s ∧ tk k ≤ t
  · simp only [dif_pos h]
    obtain ⟨hsk, htk⟩ := h
    have hA : MvPolynomial.IsWeightedHomogeneous (xWeight n m o)
        (bidegMonomial n m o (s - sk k) (t - tk k) α * G k) s := by
      have he : MvPolynomial.IsWeightedHomogeneous (xWeight n m o)
          (bidegMonomial n m o (s - sk k) (t - tk k) α) (s - sk k) := by
        have hw : Finsupp.weight (xWeight n m o)
            (Finsupp.embDomain (embXY n m o) α.1) = s - sk k := by
          have hsums := embDomain_bideg_sums n m o (s - sk k) (t - tk k) α
          rw [xWeight_eq_sum]
          exact hsums.1
        have := MvPolynomial.isWeightedHomogeneous_monomial (xWeight n m o)
          (Finsupp.embDomain (embXY n m o) α.1) (1 : ℂ) hw
        simpa [bidegMonomial] using this
      have hmul := he.mul (hx k)
      rwa [Nat.sub_add_cancel hsk] at hmul
    have hB : MvPolynomial.IsWeightedHomogeneous (yWeight n m o)
        (bidegMonomial n m o (s - sk k) (t - tk k) α * G k) t := by
      have he : MvPolynomial.IsWeightedHomogeneous (yWeight n m o)
          (bidegMonomial n m o (s - sk k) (t - tk k) α) (t - tk k) := by
        have hw : Finsupp.weight (yWeight n m o)
            (Finsupp.embDomain (embXY n m o) α.1) = t - tk k := by
          have hsums := embDomain_bideg_sums n m o (s - sk k) (t - tk k) α
          rw [yWeight_eq_sum]
          exact hsums.2
        have := MvPolynomial.isWeightedHomogeneous_monomial (yWeight n m o)
          (Finsupp.embDomain (embXY n m o) α.1) (1 : ℂ) hw
        simpa [bidegMonomial] using this
      have hmul := he.mul (hy k)
      rwa [Nat.sub_add_cancel htk] at hmul
    exact ⟨mem_bidegPiece_of_homog _ _ _ _ _ _ hA hB,
      Ideal.mul_mem_left _ _ (hG k)⟩
  · simp only [dif_neg h]
    exact ⟨Submodule.zero_mem _, Ideal.zero_mem _⟩
theorem fibreSpecialize_NGenElem {n m o s t : ℕ} {ι : Type} (z : Point o)
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint (o + 1)))
    (G : ι → Poly (n + m + (o + 1))) (sk tk : ι → ℕ)
    (hG : ∀ k, G k ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (hx : ∀ k, MvPolynomial.IsWeightedHomogeneous (xWeight n m (o + 1)) (G k) (sk k))
    (hy : ∀ k, MvPolynomial.IsWeightedHomogeneous (yWeight n m (o + 1)) (G k) (tk k))
    (l : NGenIdx n m s t ι sk tk) :
    fibreSpecialize (q := n + m) (o := o) z
      (NGenElem n m (o + 1) s t G sk tk l.1 l.2)
      = ∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1
        (MvPolynomial.eval (Fin.cons (1 : ℂ) z)
          (bidegCoeff n m (o + 1) s t (NGenElem n m (o + 1) s t G sk tk l.1 l.2) β)) := by
  classical
  have hpiece : NGenElem n m (o + 1) s t G sk tk l.1 l.2 ∈ bidegPiece n m (o + 1) s t :=
    (NGenElem_mem n m (o + 1) s t T G sk tk hG hx hy l.1 l.2).1
  conv_lhs => rw [coord_decomp n m (o + 1) s t _ hpiece, map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [map_mul, fibreSpecialize_bidegMonomial z β, fibreSpecialize_zInclusion z,
    mul_comm, MvPolynomial.C_mul_monomial, mul_one]
theorem linearIndependent_insert_of_not_mem_span {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V) (S : Finset ι) (a : ι)
    (hS : LinearIndependent K (fun i : ↥S => v i)) (ha : a ∉ S)
    (hspan : v a ∉ Submodule.span K (Set.range (fun i : ↥S => v i))) :
    LinearIndependent K (fun i : ↥(insert a S) => v i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set i₀ : ↥(insert a S) := ⟨a, Finset.mem_insert_self a S⟩ with hi0def
  have hsplit : (∑ i, g i • v (i.1 : ι))
      = g i₀ • v a + ∑ i ∈ Finset.univ.erase i₀, g i • v (i.1 : ι) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  rw [hsplit] at hg
  have hreidx : (∑ i ∈ Finset.univ.erase i₀, g i • v (i.1 : ι))
      = ∑ j : ↥S, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • v j.1 := by
    apply Finset.sum_bij (fun i hi => (⟨i.1, by
      have h1 : (i.1 : ι) ∈ insert a S := i.2
      have h2 : (i.1 : ι) ≠ a := by
        intro hcon
        have h3 : i = i₀ := Subtype.ext hcon
        exact (Finset.mem_erase.mp hi).1 h3
      exact Finset.mem_of_mem_insert_of_ne h1 h2⟩ : ↥S))
    · intro i hi
      exact Finset.mem_univ _
    · intro i hi j hj hij
      have h12 : (i.1 : ι) = (j.1 : ι) := congrArg (Subtype.val : ↥S → ι) hij
      exact Subtype.ext h12
    · intro j _
      refine ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hcon
        have hcon' : (j.1 : ι) = a := congrArg Subtype.val hcon
        exact ha (hcon' ▸ j.2)
      · apply Subtype.ext
        rfl
    · intro i hi
      rfl
  have hterm : ∀ i ∈ Finset.univ.erase i₀, g i • v (i.1 : ι) ∈
      Submodule.span K (Set.range (fun i : ↥S => v i)) := by
    intro i hi
    have hiS : (i.1 : ι) ∈ S := by
      have h1 : (i.1 : ι) ∈ insert a S := i.2
      have h2 : (i.1 : ι) ≠ a := by
        intro hcon
        have h3 : i = i₀ := Subtype.ext hcon
        exact (Finset.mem_erase.mp hi).1 h3
      exact Finset.mem_of_mem_insert_of_ne h1 h2
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨i.1, hiS⟩, rfl⟩
  have hrest : (∑ i ∈ Finset.univ.erase i₀, g i • v (i.1 : ι)) ∈
      Submodule.span K (Set.range (fun i : ↥S => v i)) :=
    Submodule.sum_mem _ hterm
  have hg0 : g i₀ = 0 := by
    by_contra hne
    apply hspan
    have h1 : g i₀ • v a
        = -(∑ i ∈ Finset.univ.erase i₀, g i • v (i.1 : ι)) :=
      eq_neg_of_add_eq_zero_left hg
    have h2 : v a = (g i₀)⁻¹ • (g i₀ • v a) := by
      rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h2, h1, smul_neg]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hrest)
  have hrest0 : (∑ i ∈ Finset.univ.erase i₀, g i • v (i.1 : ι)) = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact hg
  rw [hreidx] at hrest0
  have hgJ := (Fintype.linearIndependent_iff.mp hS) _ hrest0
  by_cases hi : i = i₀
  · rw [hi]; exact hg0
  · have hiS : (i.1 : ι) ∈ S := by
      have h1 : (i.1 : ι) ∈ insert a S := i.2
      have h2 : (i.1 : ι) ≠ a := by
        intro hcon
        apply hi
        apply Subtype.ext
        exact hcon
      exact Finset.mem_of_mem_insert_of_ne h1 h2
    exact hgJ ⟨i.1, hiS⟩
theorem zWeight_eq_sum (n m o : ℕ) (D : Fin (n + m + o) →₀ ℕ) :
    Finsupp.weight (zWeight n m o) D = (zPart n m o D).degree := by
  rw [weight_eq_sum, RulingMaps.degree_eq_sum_univ]
  have eimg : (∑ i ∈ Finset.univ.image (embZ n m o), D i)
      = ∑ l : Fin o, zPart n m o D l := by
    rw [Finset.sum_image (embZ n m o).injective.injOn]
    exact Finset.sum_congr rfl (fun l _ => (zPart_apply n m o D l).symm)
  calc ∑ i, zWeight n m o i * D i
      = ∑ i ∈ Finset.univ.image (embZ n m o), D i := by
        have h1 : ∀ i ∈ Finset.univ.image (embZ n m o),
            zWeight n m o i * D i = D i := by
          intro i hi
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi
          have hw1 : zWeight n m o (embZ n m o l) = 1 := by
            simp [zWeight, embZ]
          rw [hw1, one_mul]
        have h0 : ∀ i ∈ (Finset.univ : Finset (Fin (n + m + o))),
            i ∉ Finset.univ.image (embZ n m o) → zWeight n m o i * D i = 0 := by
          intro i _ hi
          have hw0 : zWeight n m o i = 0 := by
            rcases triple_index_trichotomy i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
            · simp [zWeight, Fin.addCases_left]
            · simp [zWeight, Fin.addCases_left]
            · exact absurd (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩) hi
          rw [hw0, zero_mul]
        have hsub := Finset.sum_subset (Finset.subset_univ _) h0
        rw [← hsub]
        exact Finset.sum_congr rfl (fun i hi => h1 i hi)
    _ = ∑ l : Fin o, zPart n m o D l := eimg
theorem bidegCoeff_homog (n m o s t : ℕ) (F : Poly (n + m + o)) (δ : ℕ)
    (hF : MvPolynomial.IsWeightedHomogeneous (zWeight n m o) F δ)
    (α : bidegIndex n m s t) :
    (bidegCoeff n m o s t F α).IsHomogeneous δ := by
  unfold bidegCoeff
  apply MvPolynomial.IsHomogeneous.sum
  intro D hD
  have hDs : D ∈ F.support := (Finset.mem_filter.mp hD).1
  apply MvPolynomial.isHomogeneous_monomial
  have e1 : Finsupp.weight (zWeight n m o) D = δ := hF (MvPolynomial.mem_support_iff.mp hDs)
  rw [zWeight_eq_sum] at e1
  exact e1
theorem bidegMonomial_zhomog_zero (n m o s t : ℕ) (α : bidegIndex n m s t) :
    MvPolynomial.IsWeightedHomogeneous (zWeight n m o)
      (bidegMonomial n m o s t α) 0 := by
  intro d hd
  have hsupp : d = Finsupp.embDomain (embXY n m o) α.1 := by
    by_contra hcon
    have h0 : (bidegMonomial n m o s t α).coeff d = 0 := by
      simp only [bidegMonomial]
      rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hcon)]
    exact hd h0
  subst hsupp
  have hz : ∀ i : Fin (n + m + o), zWeight n m o i *
      (Finsupp.embDomain (embXY n m o) α.1) i = 0 := by
    intro i
    by_cases hi : ∃ j : Fin (n + m), embXY n m o j = i
    · obtain ⟨j, rfl⟩ := hi
      have hzw : zWeight n m o (Fin.castAdd o j) = 0 := by
        simp [zWeight, Fin.addCases_left]
      have heq : (embXY n m o j) = Fin.castAdd o j := rfl
      rw [heq, hzw, zero_mul]
    · have : (Finsupp.embDomain (embXY n m o) α.1) i = 0 := by
        apply embDomain_notin
        intro a ha
        exact hi ⟨a, ha⟩
      rw [this, mul_zero]
  calc Finsupp.weight (zWeight n m o) (Finsupp.embDomain (embXY n m o) α.1)
      = ∑ i, zWeight n m o i * (Finsupp.embDomain (embXY n m o) α.1) i := weight_eq_sum _ _
    _ = 0 := Finset.sum_eq_zero (fun i _ => hz i)
end
end PointIntegral
end TrackB
end DistinctDistances
end
