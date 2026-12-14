import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilLFunction

-- Adapted from Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilLFunction at af2b374ea3939cb0481e82509b46377a45d2a37a.
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset BigOperators
open scoped Classical
local instance instGFEuler (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) := Fintype.ofFinite _

def qpolyChar {q : ℕ} (χ' : DirichletCharacter ℂ q) (A g : (ZMod q)[X]) : ℂ :=
  χ' (g.resultant A)
lemma qpolyChar_one {q : ℕ} (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X]) :
    qpolyChar χ' A 1 = 1 := by
  simp [qpolyChar]
lemma qpolyChar_mul {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X])  {g h : (ZMod q)[X]}
    (hg : g.Monic) (hh : h.Monic) :
    qpolyChar χ' A (g * h) = qpolyChar χ' A g * qpolyChar χ' A h := by

  have : Fact q.Prime := ⟨hq⟩
  unfold qpolyChar
  rw [hg.natDegree_mul hh, resultant_mul_left _ _ _ _ le_rfl, map_mul]
lemma qpolyChar_pow {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X])  {g : (ZMod q)[X]} (hg : g.Monic) (r : ℕ) :
    qpolyChar χ' A (g ^ r) = (qpolyChar χ' A g) ^ r := by
  induction r with
  | zero => simp [qpolyChar_one]
  | succ r ih =>
    rw [pow_succ, qpolyChar_mul hq χ' A (hg.pow r) hg, ih, pow_succ]

lemma qpolyChar_multisetProd {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X])  (s : Multiset (ZMod q)[X])
    (hs : ∀ g ∈ s, g.Monic) :
    qpolyChar χ' A s.prod = (s.map (qpolyChar χ' A)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [qpolyChar_one]
  | @cons a s ih =>
    have ha : a.Monic := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ g ∈ s, g.Monic := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
    have hsm : s.prod.Monic := by
      have hm := monic_multiset_prod_of_monic s id hs'
      simpa using hm
    rw [Multiset.prod_cons, qpolyChar_mul hq χ' A ha hsm, Multiset.map_cons,
      Multiset.prod_cons, ih hs']

/-- `n`-th L-function coefficient summing `qpolyChar` over all monic polynomials of degree `n`. -/
def qLcoeff {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X])
     (n : ℕ) : ℂ :=
  ∑ v : Fin n → ZMod q, qpolyChar χ' A (monicOfVec n v)

lemma qLcoeff_zero {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X])  :
    qLcoeff χ' A 0 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  unfold qLcoeff
  have h0 : monicOfVec 0 (finZeroElim : Fin 0 → ZMod q) = 1 := by
    simp [monicOfVec]
  have huniq : (Finset.univ : Finset (Fin 0 → ZMod q)) = {finZeroElim} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim v finZeroElim
  rw [huniq, Finset.sum_singleton, h0, qpolyChar_one]


def traceSum {q : ℕ} [NeZero q] (k : ℕ) (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X]) : ℂ :=
  ∑ P ∈ irredMonicsDividing q k,
    (P.natDegree : ℂ) * (qpolyChar χ' A P) ^ (k / P.natDegree)
lemma qpolyChar_finsetProd {ι : Type*} {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X]) 
    (s : Finset ι) (f : ι → (ZMod q)[X]) (hf : ∀ i ∈ s, (f i).Monic) :
    qpolyChar χ' A (∏ i ∈ s, f i) = ∏ i ∈ s, qpolyChar χ' A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qpolyChar_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_m : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hs_m : (∏ i ∈ s, f i).Monic :=
      monic_prod_of_monic _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [qpolyChar_mul hq χ' A ha_m hs_m, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma prod_irred_coeff_eq_qLcoeff {q K : ℕ} [NeZero q] (hq : Nat.Prime q)
    (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X])  :
    ∀ n ≤ K,
      PowerSeries.coeff n
          (∏ P ∈ irredMonicsUpTo q K,
            (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹) =
        qLcoeff χ' A n := by
  have : Fact q.Prime := ⟨hq⟩
  let I := irredMonicsUpTo q K
  let f : (ZMod q)[X] → PowerSeries ℂ := fun P =>
    (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹
  let g : (ZMod q)[X] → PowerSeries ℂ := fun P =>
    ∑ r ∈ Finset.range (K + 1),
      PowerSeries.C ((qpolyChar χ' A P) ^ r) * PowerSeries.X ^ (r * P.natDegree)
  have hdvd : PowerSeries.X ^ (K + 1) ∣ (∏ P ∈ I, f P - ∏ P ∈ I, g P) := by
    refine dvd_X_pow_prod_congr I f g K fun P hP => ?_
    rw [mem_irredMonicsUpTo hq] at hP
    have hPpos : 1 ≤ P.natDegree := natDegree_pos_of_monic_irred hP.1 hP.2.1
    exact one_sub_inv_sub_trunc (qpolyChar χ' A P) hPpos
  intro n hn
  have hcoeff_eq : PowerSeries.coeff n (∏ P ∈ I, f P) = PowerSeries.coeff n (∏ P ∈ I, g P) := by
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_of_le hn)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hcoeff_eq]
  have hprod_g : (∏ P ∈ I, g P) =
      (∏ P : I, ∑ r : Fin (K + 1),
        PowerSeries.C ((qpolyChar χ' A P.1) ^ (r : ℕ)) *
          PowerSeries.X ^ ((r : ℕ) * P.1.natDegree)) := by
    rw [← Finset.prod_coe_sort I]
    refine Finset.prod_congr rfl fun P _ => ?_
    dsimp [g]
    exact (Fin.sum_univ_eq_sum_range _ (K + 1)).symm
  rw [hprod_g, Fintype.prod_sum]
  have hterm : ∀ r : I → Fin (K + 1),
      (∏ P : I, PowerSeries.C ((qpolyChar χ' A P.1) ^ (r P : ℕ)) *
          PowerSeries.X ^ ((r P : ℕ) * P.1.natDegree)) =
        PowerSeries.monomial (∑ P : I, (r P : ℕ) * P.1.natDegree)
          (qpolyChar χ' A (∏ P : I, P.1 ^ (r P : ℕ))) := by
    intro r
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hP_prod : (∏ P : I, (qpolyChar χ' A P.1) ^ (r P : ℕ)) =
        qpolyChar χ' A (∏ P : I, P.1 ^ (r P : ℕ)) := by
      have hm1 : ∀ P ∈ (Finset.univ : Finset I), (P.1 ^ (r P : ℕ)).Monic := fun P _ =>
        ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
      rw [qpolyChar_finsetProd hq χ' A _ _ hm1]
      refine Finset.prod_congr rfl fun P _ => ?_
      exact (qpolyChar_pow hq χ' A ((mem_irredMonicsUpTo hq).mp P.2).1 (r P : ℕ)).symm
    rw [hP_prod, ← PowerSeries.monomial_eq_C_mul_X_pow]
  simp_rw [hterm, map_sum, PowerSeries.coeff_monomial, eq_comm (a := n)]
  let S_r := (Finset.univ : Finset (I → Fin (K + 1))).filter
    fun r => ∑ P : I, (r P : ℕ) * P.1.natDegree = n
  have hsum_flt : (∑ r : I → Fin (K + 1),
      if ∑ P : I, (r P : ℕ) * P.1.natDegree = n then
        qpolyChar χ' A (∏ P : I, P.1 ^ (r P : ℕ))
      else 0) = ∑ r ∈ S_r, qpolyChar χ' A (∏ P : I, P.1 ^ (r P : ℕ)) := by
    rw [← Finset.sum_filter]
  rw [hsum_flt]
  unfold qLcoeff
  refine Finset.sum_bij (fun r hr => fun i : Fin n => (∏ P : I, P.1 ^ (r P : ℕ)).coeff (i : ℕ))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ hcoeff
    have hd1 : (∏ P : I, P.1 ^ (r₁ P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r₁ P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr₁).2
    have hd2 : (∏ P : I, P.1 ^ (r₂ P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r₂ P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr₂).2
    have hm1 : (∏ P : I, P.1 ^ (r₁ P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
    have hm2 : (∏ P : I, P.1 ^ (r₂ P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
    have hpol_eq : (∏ P : I, P.1 ^ (r₁ P : ℕ)) = (∏ P : I, P.1 ^ (r₂ P : ℕ)) := by
      have he1 := eq_monicOfVec hm1
      have he2 := eq_monicOfVec hm2
      rw [hd1] at he1
      rw [hd2] at he2
      rw [he1, he2, hcoeff]
    have hnf : ∀ (r : I → Fin (K + 1)) (P : I),
        (UniqueFactorizationMonoid.normalizedFactors (∏ Q : I, Q.1 ^ (r Q : ℕ))).count P.1 =
          (r P : ℕ) := by
      intro r P
      let M : Multiset (ZMod q)[X] :=
        ∑ Q ∈ (Finset.univ : Finset I), Multiset.replicate (r Q : ℕ) Q.1
      have hM_prod : M.prod = ∏ Q : I, Q.1 ^ (r Q : ℕ) := by
        dsimp [M]
        rw [Multiset.prod_sum]
        simp [Multiset.prod_replicate]
      have hM_irred : ∀ R ∈ M, Irreducible R := by
        intro R hR
        rw [Multiset.mem_sum] at hR
        obtain ⟨Q, _, hRQ⟩ := hR
        rw [Multiset.mem_replicate] at hRQ
        rw [hRQ.2]
        exact ((mem_irredMonicsUpTo hq).mp Q.2).2.1
      have hM_nf : UniqueFactorizationMonoid.normalizedFactors M.prod = M := by
        rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq M hM_irred]
        conv_rhs => rw [← Multiset.map_id M]
        refine Multiset.map_congr rfl fun R hR => ?_
        rw [Multiset.mem_sum] at hR
        obtain ⟨Q, _, hRQ⟩ := hR
        rw [Multiset.mem_replicate] at hRQ
        rw [hRQ.2, ((mem_irredMonicsUpTo hq).mp Q.2).1.normalize_eq_self]
        rfl
      rw [← hM_prod, hM_nf]
      dsimp [M]
      rw [Multiset.count_sum']
      rw [Finset.sum_eq_single P]
      · simp
      · intro Q _ hQP
        have hQne : Q.1 ≠ P.1 := fun heq => hQP (Subtype.ext heq)
        simp [Multiset.count_replicate, hQne]
      · intro hP_mem
        exact absurd (Finset.mem_univ P) hP_mem
    ext P
    rw [← hnf r₁ P, hpol_eq, hnf r₂ P]
  · intro v _
    set g := monicOfVec n v
    have hgm : g.Monic := monicOfVec_monic n v
    have hgd : g.natDegree = n := monicOfVec_natDegree n v
    let nf := UniqueFactorizationMonoid.normalizedFactors g
    have hnf_prod : nf.prod = g := by
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hgm.ne_zero, hgm.normalize_eq_self]
    have hnf_in : ∀ P ∈ nf, P ∈ I := by
      intro P hP
      have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hPn : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
      have hPm : P.Monic := (Polynomial.normalize_eq_self_iff_monic hPi.ne_zero).mp hPn
      have hPdvd : P ∣ g := by
        rw [← hnf_prod]
        exact Multiset.dvd_prod hP
      have hPle : P.natDegree ≤ n := by
        rw [← hgd]
        exact Polynomial.natDegree_le_of_dvd hPdvd hgm.ne_zero
      exact (mem_irredMonicsUpTo hq).mpr ⟨hPm, hPi, hPle.trans hn⟩
    have hcount_le : ∀ P : I, nf.count P.1 < K + 1 := by
      intro P
      have hPpos : 1 ≤ P.1.natDegree :=
        natDegree_pos_of_monic_irred ((mem_irredMonicsUpTo hq).mp P.2).1
          ((mem_irredMonicsUpTo hq).mp P.2).2.1
      have hpow_dvd : P.1 ^ (nf.count P.1) ∣ g := by
        rw [← hnf_prod, ← Multiset.prod_replicate]
        exact Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)
      have hdeg_le : (nf.count P.1) * P.1.natDegree ≤ n := by
        rw [← natDegree_pow, ← hgd]
        exact Polynomial.natDegree_le_of_dvd hpow_dvd hgm.ne_zero
      have hle_n : nf.count P.1 ≤ n :=
        (Nat.le_mul_of_pos_right _ hPpos).trans hdeg_le
      omega
    let r : I → Fin (K + 1) := fun P => ⟨nf.count P.1, hcount_le P⟩
    have hr_nf : (∏ P : I, P.1 ^ (r P : ℕ)) = g := by
      have hM_eq : nf = ∑ P ∈ (Finset.univ : Finset I), Multiset.replicate (r P : ℕ) P.1 := by
        ext R
        rw [Multiset.count_sum']
        by_cases hR : R ∈ nf
        · let P₀ : I := ⟨R, hnf_in R hR⟩
          rw [Finset.sum_eq_single P₀]
          · simp [r, P₀]
          · intro Q _ hQP
            have hQne : Q.1 ≠ R := fun heq => hQP (Subtype.ext heq)
            simp [Multiset.count_replicate, hQne]
          · intro h0
            exact absurd (Finset.mem_univ P₀) h0
        · rw [Multiset.count_eq_zero.mpr hR]
          symm
          refine Finset.sum_eq_zero fun Q _ => ?_
          by_cases hQR : Q.1 = R
          · subst hQR
            simp [r, Multiset.count_eq_zero.mpr hR]
          · simp [Multiset.count_replicate, hQR]
      rw [← hnf_prod, hM_eq, Multiset.prod_sum]
      simp [Multiset.prod_replicate]
    have hr_deg : ∑ P : I, (r P : ℕ) * P.1.natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [← hgd, ← hr_nf, natDegree_prod _ _ hm]
      simp only [natDegree_pow]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_deg⟩, ?_⟩
    rw [hr_nf]
    ext i
    exact monicOfVec_coeff n v i
  · intro r hr
    have hm1 : (∏ P : I, P.1 ^ (r P : ℕ)).Monic := monic_prod_of_monic _ _ fun P _ =>
      ((mem_irredMonicsUpTo hq).mp P.2).1.pow _
    have hd1 : (∏ P : I, P.1 ^ (r P : ℕ)).natDegree = n := by
      have hm : ∀ P ∈ (Finset.univ : Finset I), P.1 ^ (r P : ℕ) ≠ 0 := fun P _ =>
        (((mem_irredMonicsUpTo hq).mp P.2).1.pow _).ne_zero
      rw [natDegree_prod _ _ hm]
      simp only [natDegree_pow]
      exact (Finset.mem_filter.mp hr).2
    have heq := eq_monicOfVec hm1
    rw [hd1] at heq
    rw [← heq]

/-- The L-polynomial `L(T) = ∑_{n < A.natDegree} qLcoeff n * T^n ∈ ℂ[T]`. -/
def qLpoly {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X])
     : ℂ[X] :=
  ∑ n ∈ Finset.range A.natDegree, C (qLcoeff χ' A n) * X ^ n

lemma coeff_qLpoly_of_lt {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X])
     {n : ℕ} (hn : n < A.natDegree) :
    (qLpoly χ' A).coeff n = qLcoeff χ' A n := by
  unfold qLpoly
  rw [coeff_finset_sum']
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    exact ite_eq_right_iff.mpr fun h => absurd h hm.symm
  · intro hn_mem
    exact absurd (Finset.mem_range.mpr hn) hn_mem

lemma coeff_qLpoly_of_ge {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X])
     {n : ℕ} (hn : A.natDegree ≤ n) :
    (qLpoly χ' A).coeff n = 0 := by
  unfold qLpoly
  rw [coeff_finset_sum']
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_C_mul_X_pow]
  have hm_lt : m < A.natDegree := Finset.mem_range.mp hm
  exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

lemma natDegree_qLpoly_lt {q : ℕ} [NeZero q] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X])
    (hA : 0 < A.natDegree)  :
    (qLpoly χ' A).natDegree ≤ A.natDegree - 1 := by
  unfold qLpoly
  refine (natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le ?_
  intro m hm
  have hm_lt : m < A.natDegree := Finset.mem_range.mp hm
  refine (natDegree_C_mul_X_pow_le _ m).trans ?_
  have := hA
  omega

lemma eval_zero_qLpoly {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X]) (hA : 0 < A.natDegree)  :
    (qLpoly χ' A).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_qLpoly_of_lt χ' A hA]
  exact qLcoeff_zero hq χ' A

lemma qLpoly_eq_prod_roots {q : ℕ} [NeZero q] (hq : Nat.Prime q) (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X]) (hA : 0 < A.natDegree)  :
    qLpoly χ' A =
      (((qLpoly χ' A).roots.map (fun r => r⁻¹)).map (fun α => 1 - C α * X)).prod := by
  set L := qLpoly χ' A
  have hL0 : L.eval 0 = 1 := eval_zero_qLpoly hq χ' A hA
  have hsplit : L.Splits := IsAlgClosed.splits L
  have hprod := hsplit.eq_prod_roots
  have hnonzero : ∀ r ∈ L.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hL_ne : L ≠ 0 := fun hL => by
      have h0 : L.eval 0 = 0 := by rw [hL, eval_zero]
      rw [hL0] at h0
      exact one_ne_zero h0
    have hroot : L.IsRoot 0 := (mem_roots hL_ne).mp hr
    rw [IsRoot, hL0] at hroot
    exact one_ne_zero hroot
  have hlin : (L.roots.map (fun r => X - C r)).prod =
      (L.roots.map (fun r => C (-r))).prod *
        (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hr0 := hnonzero r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hr0]
    ring
  have hL_fac : L = C (L.leadingCoeff * (L.roots.map (fun r => -r)).prod) *
      (L.roots.map (fun r => 1 - C r⁻¹ * X)).prod := by
    conv_lhs => rw [hprod, hlin]
    have hc : (L.roots.map (fun r => C (-r))).prod = C (L.roots.map (fun r => -r)).prod := by
      have hmap : L.roots.map (fun r => C (-r)) = (L.roots.map (fun x => -x)).map C := by
        rw [Multiset.map_map]; rfl
      rw [hmap, map_multiset_prod]
    rw [hc, C_mul, mul_assoc]
  have hev := congrArg (eval (0 : ℂ)) hL_fac
  rw [hL0, eval_mul, eval_C, eval_multiset_prod] at hev
  have hev1 : (Multiset.map (eval 0) (L.roots.map (fun r => 1 - C r⁻¹ * X))).prod = 1 := by
    rw [Multiset.map_map]
    have h1 : Multiset.map ((eval 0) ∘ (fun r : ℂ => 1 - C r⁻¹ * X)) L.roots =
        Multiset.map (fun _ => (1 : ℂ)) L.roots :=
      Multiset.map_congr rfl fun r _ => by simp
    rw [h1, Multiset.prod_map_one]
  rw [hev1, mul_one] at hev
  conv_lhs => rw [hL_fac, ← hev, C_1, one_mul]
  rw [Multiset.map_map]
  rfl

lemma traceSum_pow {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X]) (hA : 0 < A.natDegree)
     (hnot : ∀ n, A.natDegree ≤ n → qLcoeff χ' A n = 0) :
    traceSum k χ' A =
      -((qLpoly χ' A).roots.map (fun r => (r⁻¹) ^ k)).sum := by
  let L := qLpoly χ' A
  let αs : Multiset ℂ := L.roots.map (·⁻¹)
  let Lps : PowerSeries ℂ := (L : PowerSeries ℂ)
  let Eps : PowerSeries ℂ := ∏ P ∈ irredMonicsUpTo q k,
    (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹
  have hLps0 : PowerSeries.constantCoeff Lps ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_zero_qLpoly hq χ' A hA]
    exact one_ne_zero
  have hEps0 : PowerSeries.constantCoeff Eps ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
    rw [mem_irredMonicsUpTo hq] at hP
    have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
    rw [PowerSeries.constantCoeff_inv]
    simp [hPpos]
  have hdvd : PowerSeries.X ^ (k + 1) ∣ (Eps - Lps) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero]
    rw [prod_irred_coeff_eq_qLcoeff hq χ' A n (Nat.lt_succ_iff.mp hn)]
    have hcoeff_ps : PowerSeries.coeff n Lps = L.coeff n := by
      dsimp [Lps]
      exact Polynomial.coeff_coe L n
    rw [hcoeff_ps]
    by_cases hnA : n < A.natDegree
    · exact (coeff_qLpoly_of_lt χ' A hnA).symm
    · have hge : A.natDegree ≤ n := Nat.le_of_not_lt hnA
      rw [coeff_qLpoly_of_ge χ' A hge, hnot n hge]
  have hlog_eq := coeff_logDeriv_congr_of_X_pow_dvd hEps0 hLps0 hdvd k le_rfl
  have hLHS : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative Eps * Eps⁻¹) =
      traceSum k χ' A := by
    dsimp [Eps]
    rw [logDeriv_finset_prod]
    · have hinv : ∀ P ∈ irredMonicsUpTo q k,
          PowerSeries.X *
              PowerSeries.derivative
                (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹ *
              ((1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹)⁻¹ =
            -(PowerSeries.X *
              PowerSeries.derivative
                (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree) *
              (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹) := by
        intro P hP
        rw [mem_irredMonicsUpTo hq] at hP
        have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
        refine logDeriv_inv_eq ?_
        simp [hPpos]
      rw [Finset.sum_congr rfl hinv, map_sum]
      have hterm : ∀ P ∈ irredMonicsUpTo q k,
          PowerSeries.coeff k
              (-(PowerSeries.X *
                PowerSeries.derivative
                  (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree) *
                (1 - PowerSeries.C (qpolyChar χ' A P) * PowerSeries.X ^ P.natDegree)⁻¹)) =
            if P.natDegree ∣ k then
              (P.natDegree : ℂ) * (qpolyChar χ' A P) ^ (k / P.natDegree)
            else 0 := by
        intro P hP
        rw [mem_irredMonicsUpTo hq] at hP
        have hPpos : 1 ≤ P.natDegree := natDegree_pos_of_monic_irred hP.1 hP.2.1
        exact coeff_one_sub_inv_mul_deriv (qpolyChar χ' A P) hPpos hk
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, traceSum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext P
      rw [Finset.mem_filter, mem_irredMonicsUpTo hq, mem_irredMonicsDividing hq hk]
      constructor
      · rintro ⟨⟨hm, hi, _⟩, hd⟩; exact ⟨hm, hi, hd⟩
      · rintro ⟨hm, hi, hd⟩; exact ⟨⟨hm, hi, Nat.le_of_dvd hk hd⟩, hd⟩
    · intro P hP
      rw [mem_irredMonicsUpTo hq] at hP
      have hPpos : P.natDegree ≠ 0 := (natDegree_pos_of_monic_irred hP.1 hP.2.1).ne'
      rw [PowerSeries.constantCoeff_inv]
      simp [hPpos]
  have hRHS : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative Lps * Lps⁻¹) =
      -(L.roots.map (fun r => (r⁻¹) ^ k)).sum := by
    have hLps_eq : Lps =
        (αs.map (fun α => 1 - PowerSeries.C α * PowerSeries.X)).prod := by
      dsimp [Lps, L, αs]
      have hlp := qLpoly_eq_prod_roots hq χ' A hA
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      conv_lhs => rw [hlp]
      rw [map_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
      simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hLps_eq, logDeriv_multiset_prod]
    · rw [map_multiset_sum, Multiset.map_map]
      have hterm : ∀ α ∈ αs,
          PowerSeries.coeff k
              (PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X) *
                (1 - PowerSeries.C α * PowerSeries.X)⁻¹) =
            -(α ^ k) := by
        intro α _
        have h1 := coeff_one_sub_inv_mul_deriv α (d := 1) (k := k) le_rfl hk
        simp only [one_dvd, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one, pow_one] at h1
        rw [← neg_eq_iff_eq_neg, ← map_neg]
        simpa [pow_one] using h1
      have hsum : (Multiset.map (PowerSeries.coeff k ∘
          fun f => PowerSeries.X * PowerSeries.derivative f * f⁻¹)
          (αs.map fun α => 1 - PowerSeries.C α * PowerSeries.X)).sum =
          (αs.map (fun α => -(α ^ k))).sum := by
        congr 1
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun α hα => hterm α hα
      rw [hsum]
      have hneg_sum : (αs.map (fun α => -(α ^ k))).sum = -(αs.map (fun α => α ^ k)).sum := by
        have hneg_map : αs.map (fun α => -(α ^ k)) = (αs.map (fun α => α ^ k)).map Neg.neg :=
          (Multiset.map_map Neg.neg (fun α => α ^ k) αs).symm
        rw [hneg_map, Multiset.sum_map_neg]
        simp
      rw [hneg_sum]
      congr 1
      dsimp [αs]
      rw [Multiset.map_map]
      rfl
    · intro f hf
      rw [Multiset.mem_map] at hf
      obtain ⟨α, _, rfl⟩ := hf
      simp
  rw [← hLHS, hlog_eq, hRHS]

end
end FiWeil
