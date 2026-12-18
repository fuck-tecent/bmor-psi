import Mathlib

namespace FqFourClearing

open Polynomial Submodule.IsPrincipal
variable {F : Type} [Field F]

noncomputable def vec (d : ℕ) (k : Fin d → F) : F[X] :=
  ∑ i, C (k i) * X ^ (i : ℕ)

lemma coefLow {d : ℕ} (k : Fin d → F) (i : Fin d) :
    (vec d k).coeff i.val = k i := by
  simp [vec, Fin.val_inj]

lemma coefHigh {d : ℕ} (k : Fin d → F) (n : ℕ) (hn : d ≤ n) :
    (vec d k).coeff n = 0 := by
  rw [vec, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by
    rw [coeff_C_mul_X_pow, ite_eq_right (ne_of_gt (i.isLt.trans_le hn))]

lemma vecMod {m : F[X]} (hm : m.Monic) (p : F[X]) :
    vec m.natDegree (fun i => (p %ₘ m).coeff i.val) = p %ₘ m := by
  ext n
  by_cases hn : n < m.natDegree
  · exact coefLow _ ⟨n, hn⟩
  · have h := degree_modByMonic_lt p hm
    rw [degree_eq_natDegree hm.ne_zero] at h
    rw [coefHigh _ n (le_of_not_gt hn), (degree_lt_iff_coeff_zero _ _).mp h n (le_of_not_gt hn)]

lemma vecAdd {d : ℕ} (k l : Fin d → F) : vec d (k + l) = vec d k + vec d l := by
  simp [vec, add_mul, Finset.sum_add_distrib]

lemma vecScal {d : ℕ} (c : F) (k : Fin d → F) : vec d (c • k) = c • vec d k := by
  simp [vec, smul_eq_C_mul, Finset.mul_sum, mul_assoc]

lemma spanAll (m : Fin 4 → F[X]) (M : F[X])
    (hm : ∀ i, (m i).Monic) (hM : M.Monic) (hdiv : ∀ i, m i ∣ M)
    (hmin : ∀ D : F[X], (∀ i, m i ∣ D) → M ∣ D) (P : F[X]) :
    ∃ c : Fin 4 → F[X], ∑ i, c i * (M / m i) = P := by
  let v := fun i => M / m i
  let I := Ideal.span (Set.range v)
  let g := generator I
  have hd (i : Fin 4) : g ∣ v i :=
    (mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self i))
  have he (i : Fin 4) : m i * v i = M :=
    EuclideanDomain.mul_div_cancel' (hm i).ne_zero (hdiv i)
  obtain ⟨u, hu⟩ : g ∣ M := by
    rw [← he 0]
    exact dvd_mul_of_dvd_right (hd 0) _
  have hn : g ≠ 0 := by
    intro hz
    exact hM.ne_zero (by rw [hu, hz, zero_mul])
  have hMu : M ∣ u := by
    apply hmin
    intro i
    obtain ⟨r, hr⟩ := hd i
    apply (mul_dvd_mul_iff_left hn).mp
    rw [← hu, ← he i, hr]
    exact ⟨r, by ring⟩
  have hg : g ∣ 1 := by
    have hune : u ≠ 0 := by
      intro hz
      exact hM.ne_zero (by rw [hu, hz, mul_zero])
    apply (mul_dvd_mul_iff_left hune).mp
    rwa [mul_one, mul_comm u, ← hu]
  apply (Ideal.mem_span_range_iff_exists_fun (v := v)).mp
  exact (mem_iff_generator_dvd I).mpr (hg.trans (one_dvd _))

lemma liftAll (m : Fin 4 → F[X]) (M : F[X]) (ε : Fin 4 → F)
    (hm : ∀ i, (m i).Monic) (hM : M.Monic) (hdiv : ∀ i, m i ∣ M)
    (hmin : ∀ D : F[X], (∀ i, m i ∣ D) → M ∣ D)
    (he : ∀ i, ε i = 1 ∨ ε i = -1) (y : Fin M.natDegree → F) :
    ∃ k : ∀ i, Fin (m i).natDegree → F,
      (∑ i, C (ε i) * vec (m i).natDegree (k i) * (M / m i)) %ₘ M =
        vec M.natDegree y := by
  obtain ⟨c, hc⟩ := spanAll m M hm hM hdiv hmin (vec M.natDegree y)
  refine ⟨fun i j => ε i * (c i %ₘ m i).coeff j.val, ?_⟩
  have hy : (vec M.natDegree y) %ₘ M = vec M.natDegree y := by
    apply (modByMonic_eq_self_iff hM).mpr
    rw [degree_eq_natDegree hM.ne_zero]
    exact (degree_lt_iff_coeff_zero _ _).mpr (coefHigh y)
  refine Eq.trans ?_ hy
  apply modByMonic_eq_of_dvd_sub hM
  rw [← hc, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have hs :
      C (ε i) * vec (m i).natDegree (fun j => ε i * (c i %ₘ m i).coeff j.val)
       = c i %ₘ m i := by
    change C (ε i) * vec (m i).natDegree (ε i • fun j => (c i %ₘ m i).coeff j.val) = _
    rw [vecScal, vecMod (hm i), smul_eq_C_mul, ← mul_assoc, ← map_mul]
    rcases he i with h | h <;> simp [h]
  rw [hs, ← sub_mul]
  have hd : m i ∣ (c i %ₘ m i) - c i := by
    refine ⟨-(c i /ₘ m i), ?_⟩
    rw [mul_neg]
    linear_combination modByMonic_add_div (c i) (m i)
  have hd' := mul_dvd_mul_right hd (M / m i)
  rwa [EuclideanDomain.mul_div_cancel' (hm i).ne_zero (hdiv i)] at hd'

lemma rkCard [Fintype F] (d : Fin 4 → ℕ) (D : ℕ)
    (φ : (∀ i, Fin (d i) → F) → (Fin D → F))
    (ha : ∀ k l, φ (k + l) = φ k + φ l)
    (hs : ∀ (c : F) k, φ (c • k) = c • φ k)
    (hu : Function.Surjective φ) [Fintype (∀ i, Fin (d i) → F)] [DecidablePred fun k => φ k = 0] :
    D ≤ ∑ i, d i ∧
    (Finset.univ.filter fun k => φ k = 0).card =
      Fintype.card F ^ ((∑ i, d i) - D) := by
  classical
  let L : (∀ i, Fin (d i) → F) →ₗ[F] (Fin D → F) :=
    { toFun := φ
      map_add' := ha
      map_smul' := hs }
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hu, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi_fintype] at h
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  refine ⟨by omega, ?_⟩
  rw [← Fintype.card_subtype, ← h, Nat.add_sub_cancel_left]
  refine Eq.trans (Fintype.card_congr (show {x // φ x = 0} ≃ ↥L.ker from Equiv.refl _)) ?_
  exact Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)

end FqFourClearing

open FqFourClearing Polynomial in
theorem part4 : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let q : ℕ := Fintype.card F
  let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
  let laurentPrefix : ∀ N : ℕ, Polynomial F → Polynomial F → (Fin N → F) := fun _ a Q i =>
    (Polynomial.X * ((Polynomial.X ^ (i : ℕ) * a).modByMonic Q)).coeff Q.natDegree
  (∀ (m : Fin 4 → Polynomial F) (M : Polynomial F) (ε : Fin 4 → F),
    (∀ i : Fin 4, (m i).Monic) →
    M.Monic →
    (∀ i : Fin 4, m i ∣ M) →
    (∀ D : Polynomial F, (∀ i : Fin 4, m i ∣ D) → M ∣ D) →
    (∀ i : Fin 4, ε i = 1 ∨ ε i = -1) →
    let d : Fin 4 → ℕ := fun i => (m i).natDegree
    let dM : ℕ := M.natDegree
    let cleared : (∀ i : Fin 4, Fin (d i) → F) → Polynomial F := fun k =>
      (Finset.univ : Finset (Fin 4)).sum (fun i =>
        Polynomial.C (ε i) * ofVec (d i) (k i) * (M / m i))
    let Φ : (∀ i : Fin 4, Fin (d i) → F) → (Fin dM → F) := fun k j =>
      ((cleared k).modByMonic M).coeff (j : ℕ)
    dM ≤ (Finset.univ : Finset (Fin 4)).sum d ∧
    (∀ k₁ k₂, Φ (k₁ + k₂) = Φ k₁ + Φ k₂) ∧
    (∀ (c : F) k, Φ (c • k) = c • Φ k) ∧
    (∀ k, Φ k = 0 ↔ M ∣ cleared k) ∧
    Function.Surjective Φ ∧
    ((Finset.univ : Finset (∀ i : Fin 4, Fin (d i) → F)).filter (fun k => Φ k = 0)).card =
      q ^ ((Finset.univ : Finset (Fin 4)).sum d - dM))) := by
  letI := Classical.propDecidable
  intro F _ _ q ofVec _ m M ε hm hM hd hmin he d dM cleared Φ
  have ha : ∀ k l, Φ (k + l) = Φ k + Φ l := by
    intro k l
    have a : cleared (k + l) = cleared k + cleared l := by
      unfold cleared
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change C (ε i) * vec (d i) (k i + l i) * (M / m i) = _
      rw [vecAdd, mul_add, add_mul]
      rfl
    funext j
    simp only [Φ, a, add_modByMonic, coeff_add, Pi.add_apply]
  have hs : ∀ (c : F) k, Φ (c • k) = c • Φ k := by
    intro c k
    have a : cleared (c • k) = c • cleared k := by
      unfold cleared
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change C (ε i) * vec (d i) (c • k i) * (M / m i) = c • (C (ε i) * vec (d i) (k i) * (M / m i))
      rw [vecScal, mul_smul_comm, smul_mul_assoc]
    funext j
    simp only [Φ, a, smul_modByMonic, Pi.smul_apply]
    rw [smul_eq_C_mul, coeff_C_mul, smul_eq_mul]
  have hu : Function.Surjective Φ := by
    intro y
    obtain ⟨k, hk⟩ := liftAll m M ε hm hM hd hmin he y
    change (cleared k) %ₘ M = vec dM y at hk
    refine ⟨k, ?_⟩
    funext j
    unfold Φ
    rw [hk, coefLow]
  obtain ⟨hdeg, hcard⟩ := rkCard d dM Φ ha hs hu
  refine ⟨hdeg, ha, hs, ?_, hu, hcard⟩
  intro k
  rw [← modByMonic_eq_zero_iff_dvd hM]
  constructor
  · intro h
    ext n
    by_cases hn : n < dM
    · rw [coeff_zero]
      exact congrFun h ⟨n, hn⟩
    · have hl := degree_modByMonic_lt (cleared k) hM
      rw [degree_eq_natDegree hM.ne_zero] at hl
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero _ _).mp hl n (le_of_not_gt hn)
  · intro h
    funext j
    simp [Φ, h]
