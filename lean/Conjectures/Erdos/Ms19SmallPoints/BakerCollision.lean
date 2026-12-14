import Mathlib
import Conjectures.Erdos.Ms19BakerHomogeneousIterateBasisAndCollisionDet
import Conjectures.Erdos.Ms19SmallPoints.CrossRatio

open scoped Matrix NumberField Classical

namespace Ms19SmallPointsProof

section HomogeneousBasis

noncomputable def homPoly {R : Type} [CommRing R] {d : ℕ} (G : Co R d) (c : Fin 2) :
    MvPolynomial (Fin 2) R :=
  ∑ j : Fin (d + 1), MvPolynomial.C (G (c, j)) *
    MvPolynomial.X (0 : Fin 2) ^ j.val * MvPolynomial.X (1 : Fin 2) ^ (d - j.val)

lemma homPoly_isHomogeneous {R : Type} [CommRing R] {d : ℕ} (G : Co R d) (c : Fin 2) :
    (homPoly G c).IsHomogeneous d := by
  unfold homPoly
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 2) R d) fun j _ => ?_
  have h1 : (MvPolynomial.C (G (c, j)) : MvPolynomial (Fin 2) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) (G (c, j))
  have h2 : (MvPolynomial.X (0 : Fin 2) ^ j.val : MvPolynomial (Fin 2) R).IsHomogeneous j.val := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow j.val
  have h3 : (MvPolynomial.X (1 : Fin 2) ^ (d - j.val) : MvPolynomial (Fin 2) R).IsHomogeneous (d - j.val) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (d - j.val)
  have h12 : (MvPolynomial.C (G (c, j)) * MvPolynomial.X (0 : Fin 2) ^ j.val).IsHomogeneous (0 + j.val) :=
    h1.mul h2
  have h123 := h12.mul h3
  have hdeg : 0 + j.val + (d - j.val) = d := by have := j.isLt; omega
  rwa [hdeg] at h123

lemma homPoly_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (G : Co R d) (c : Fin 2) :
    MvPolynomial.map φ (homPoly G c) = homPoly (fun p => φ (G p)) c := by
  simp [homPoly, map_sum, map_mul, map_pow]

lemma homPoly_smul {R : Type} [CommRing R] {d : ℕ} (a : R) (G : Co R d) (c : Fin 2) :
    homPoly (a • G) c = MvPolynomial.C a * homPoly G c := by
  simp only [homPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma homPoly_aeval {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {d : ℕ}
    (G : Co R d) (v : Fin 2 → S) (c : Fin 2) :
    MvPolynomial.aeval v (homPoly G c) =
      ∑ j : Fin (d + 1), algebraMap R S (G (c, j)) * v 0 ^ j.val * v 1 ^ (d - j.val) := by
  simp [homPoly, map_sum, map_mul, map_pow]

lemma homPoly_aeval_self {K : Type} [Field K] {d : ℕ} (G : Co K d) (v : Fin 2 → K) (c : Fin 2) :
    MvPolynomial.aeval v (homPoly G c) = evalK G v c := by
  simpa [evalK] using homPoly_aeval G v c

lemma pow_mem_ideal_of_mat_det_ne_zero {L : Type} [Field L] {d : ℕ} (hd : 2 ≤ d)
    (G : Co L d) (hdet : (sylvMat G).det ≠ 0) :
    MvPolynomial.X (0 : Fin 2) ^ (2 * d - 1) ∈
      Ideal.span ({homPoly G 0, homPoly G 1} : Set (MvPolynomial (Fin 2) L)) ∧
    MvPolynomial.X (1 : Fin 2) ^ (2 * d - 1) ∈
      Ideal.span ({homPoly G 0, homPoly G 1} : Set (MvPolynomial (Fin 2) L)) := by
  let P := MvPolynomial (Fin 2) L
  let I : Ideal P := Ideal.span {homPoly G 0, homPoly G 1}
  let vX : Fin 2 → P := fun i => MvPolynomial.X i
  let vecX : Fin (d + d) → P := fun k =>
    vX 0 ^ k.val * vX 1 ^ (d + d - 1 - k.val)
  let MC : Matrix (Fin (d + d)) (Fin (d + d)) P := (sylvMat G).map MvPolynomial.C
  have hrow_mem : ∀ r : Fin (d + d), (MC *ᵥ vecX) r ∈ I := by
    intro r
    have hmul : ∀ (i : Fin 2) (j : Fin d),
        ∑ k : Fin (d + d), MvPolynomial.C (sylvRow G i j k) * vecX k =
          homPoly G i * (vX 0 ^ j.val * vX 1 ^ (d - 1 - j.val)) := by
      intro i j
      let e : Fin (d + 1) → Fin (d + d) := fun l => ⟨j.val + l.val, by omega⟩
      have he : Function.Injective e := fun a b h =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : j.val + a.val = j.val + b.val))
      rw [homPoly, Finset.sum_mul]
      symm
      refine Fintype.sum_of_injective e he _ _ ?_ ?_
      · intro k hk
        have hn : k.val ∉ Set.Icc j.val (j.val + d) := by
          rw [Set.mem_Icc]
          intro h
          exact hk ⟨⟨k.val - j.val, by omega⟩, Fin.ext (by dsimp [e]; omega)⟩
        simp [sylvRow, hn]
      · intro l
        have hmem : (e l).val ∈ Set.Icc j.val (j.val + d) := by
          rw [Set.mem_Icc]; dsimp [e]; omega
        have hsub : (e l).val - j.val = l.val := by dsimp [e]; omega
        simp only [sylvRow, hmem, ↓reduceIte, hsub,
          coeffPolK G i l.val (by omega), Fin.eta, vecX, vX]
        have hpow : d + d - 1 - (j.val + l.val) = (d - l.val) + (d - 1 - j.val) := by
          have := l.isLt; have := j.isLt; omega
        dsimp [e]
        rw [hpow, pow_add, pow_add]
        ring
    induction r using Fin.addCases with
    | left j =>
      have heq : (MC *ᵥ vecX) (Fin.castAdd d j) =
          homPoly G 1 * (vX 0 ^ j.val * vX 1 ^ (d - 1 - j.val)) := by
        simpa only [MC, Matrix.mulVec, dotProduct, Matrix.map_apply, sylvMat, sylvRow,
          Matrix.transpose_apply, Polynomial.sylvester, Matrix.of_apply,
          Fin.addCases_left] using hmul 1 j
      rw [heq]
      exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    | right j =>
      have heq : (MC *ᵥ vecX) (Fin.natAdd d j) =
          homPoly G 0 * (vX 0 ^ j.val * vX 1 ^ (d - 1 - j.val)) := by
        simpa only [MC, Matrix.mulVec, dotProduct, Matrix.map_apply, sylvMat, sylvRow,
          Matrix.transpose_apply, Polynomial.sylvester, Matrix.of_apply,
          Fin.addCases_right] using hmul 0 j
      rw [heq]
      exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
  have hvec_mem : ∀ k : Fin (d + d), vecX k ∈ I := by
    intro k
    have hident : (MvPolynomial.C (sylvMat G).det : P) • vecX =
        MC.adjugate *ᵥ (MC *ᵥ vecX) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      congr 1
      change (MvPolynomial.C : L →+* P) (sylvMat G).det =
        ((MvPolynomial.C : L →+* P).mapMatrix (sylvMat G)).det
      exact RingHom.map_det (MvPolynomial.C : L →+* P) (sylvMat G)
    have hk := congrFun hident k
    have hmem_scaled : (MvPolynomial.C (sylvMat G).det : P) * vecX k ∈ I := by
      have h1 : (MC.adjugate *ᵥ (MC *ᵥ vecX)) k ∈ I := by
        change ∑ r : Fin (d + d), MC.adjugate k r * (MC *ᵥ vecX) r ∈ I
        exact I.sum_mem fun r _ => I.mul_mem_left _ (hrow_mem r)
      have hk' : (MvPolynomial.C (sylvMat G).det : P) * vecX k =
          (MC.adjugate *ᵥ (MC *ᵥ vecX)) k := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hk
      rw [hk']
      exact h1
    have hmul := I.mul_mem_left (MvPolynomial.C ((sylvMat G).det)⁻¹ : P) hmem_scaled
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul] at hmul
    exact hmul
  constructor
  · have h0 := hvec_mem ⟨d + d - 1, by omega⟩
    simpa [vecX, vX, two_mul] using h0
  · have h1 := hvec_mem ⟨0, by omega⟩
    simpa [vecX, vX, two_mul] using h1

noncomputable def iterPair {R : Type} [CommRing R] {d : ℕ} (G : Co R d) :
    ℕ → Fin 2 → MvPolynomial (Fin 2) R :=
  fun n => Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
    (fun _ prev c => MvPolynomial.bind₁ prev (if c.val = 0 then homPoly G 0 else homPoly G 1)) n

noncomputable def bakerBasis {R : Type} [CommRing R] {d : ℕ} (G : Co R d) (k : ℕ)
    (j : Fin k → Fin d) : MvPolynomial (Fin 2) R :=
  ∏ i : Fin k, (iterPair G i.val 0) ^ (j i).val * (iterPair G i.val 1) ^ (d - 1 - (j i).val)

def geomSum (d n : ℕ) : ℕ := ∑ t ∈ Finset.range n, d ^ t

def scaleExp (d k : ℕ) : ℕ := ∑ i : Fin k, (d - 1) * geomSum d i.val

lemma geomSum_succ (d n : ℕ) : geomSum d (n + 1) = 1 + d * geomSum d n := by
  unfold geomSum
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']

lemma mul_geomSum (d n : ℕ) (hd : 1 ≤ d) : (d - 1) * geomSum d n = d ^ n - 1 := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    rw [geomSum_succ, mul_add, mul_one, mul_left_comm, ih]
    have hpow : 1 ≤ d ^ n := Nat.one_le_pow n d (by omega)
    have hpow1 : 1 ≤ d ^ (n + 1) := Nat.one_le_pow (n + 1) d (by omega)
    zify [hd, hpow, hpow1]
    rw [pow_succ']
    ring

lemma iterPair_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (G : Co R d) (n : ℕ) (c : Fin 2) :
    MvPolynomial.map φ (iterPair G n c) = iterPair (fun p => φ (G p)) n c := by
  induction n generalizing c with
  | zero => simp [iterPair]
  | succ n ih =>
    change MvPolynomial.map φ (MvPolynomial.bind₁ (iterPair G n)
      (if c.val = 0 then homPoly G 0 else homPoly G 1)) =
      MvPolynomial.bind₁ (iterPair (fun p => φ (G p)) n)
        (if c.val = 0 then homPoly (fun p => φ (G p)) 0 else homPoly (fun p => φ (G p)) 1)
    rw [MvPolynomial.map_bind₁]
    have hfun : (fun i => MvPolynomial.map φ (iterPair G n i)) = iterPair (fun p => φ (G p)) n :=
      funext ih
    rw [hfun]
    split_ifs <;> rw [homPoly_map]

lemma bakerBasis_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (G : Co R d) (k : ℕ) (j : Fin k → Fin d) :
    MvPolynomial.map φ (bakerBasis G k j) = bakerBasis (fun p => φ (G p)) k j := by
  simp [bakerBasis, map_prod, map_mul, map_pow, iterPair_map]

lemma bind₁_C_mul_of_isHomogeneous {R : Type} [CommRing R] {m : ℕ}
    (a : R) (f : Fin 2 → MvPolynomial (Fin 2) R) (P : MvPolynomial (Fin 2) R)
    (hP : P.IsHomogeneous m) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C a * f i) P =
      MvPolynomial.C (a ^ m) * MvPolynomial.bind₁ f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.mem_support_iff] at hs
  have hdeg : ∑ i ∈ s.support, s i = m := by
    have := hP hs
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [MvPolynomial.bind₁_monomial, mul_pow, ← map_pow, Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma iterPair_smul {R : Type} [CommRing R] {d : ℕ} (a : R) (G : Co R d) (n : ℕ) (c : Fin 2) :
    iterPair (a • G) n c = MvPolynomial.C (a ^ geomSum d n) * iterPair G n c := by
  induction n generalizing c with
  | zero => simp [iterPair, geomSum]
  | succ n ih =>
    change MvPolynomial.bind₁ (iterPair (a • G) n)
      (if c.val = 0 then homPoly (a • G) 0 else homPoly (a • G) 1) =
      MvPolynomial.C (a ^ geomSum d (n + 1)) *
        MvPolynomial.bind₁ (iterPair G n) (if c.val = 0 then homPoly G 0 else homPoly G 1)
    have hfun : iterPair (a • G) n =
        fun i => MvPolynomial.C (a ^ geomSum d n) * iterPair G n i := funext ih
    rw [hfun]
    have hstep (r : Fin 2) :
        MvPolynomial.bind₁ (fun i => MvPolynomial.C (a ^ geomSum d n) * iterPair G n i)
          (homPoly (a • G) r) =
        MvPolynomial.C (a ^ geomSum d (n + 1)) *
          MvPolynomial.bind₁ (iterPair G n) (homPoly G r) := by
      rw [homPoly_smul, map_mul, MvPolynomial.bind₁_C_right,
        bind₁_C_mul_of_isHomogeneous _ _ _ (homPoly_isHomogeneous G r),
        ← mul_assoc, ← map_mul, ← pow_mul, mul_comm (geomSum d n) d,
        ← pow_succ', geomSum_succ, add_comm 1]
    split_ifs
    · exact hstep 0
    · exact hstep 1

lemma bakerBasis_smul {R : Type} [CommRing R] {d : ℕ} (a : R) (G : Co R d) (k : ℕ)
    (j : Fin k → Fin d) :
    bakerBasis (a • G) k j = MvPolynomial.C (a ^ scaleExp d k) * bakerBasis G k j := by
  unfold bakerBasis scaleExp
  simp_rw [iterPair_smul, mul_pow, ← map_pow]
  have hfac : ∀ i : Fin k,
      MvPolynomial.C ((a ^ geomSum d i.val) ^ (j i).val) * iterPair G i.val 0 ^ (j i).val *
        (MvPolynomial.C ((a ^ geomSum d i.val) ^ (d - 1 - (j i).val)) *
          iterPair G i.val 1 ^ (d - 1 - (j i).val)) =
      MvPolynomial.C (a ^ ((d - 1) * geomSum d i.val)) *
        (iterPair G i.val 0 ^ (j i).val * iterPair G i.val 1 ^ (d - 1 - (j i).val)) := by
    intro i
    have hadd : (j i).val + (d - 1 - (j i).val) = d - 1 := by have := (j i).isLt; omega
    calc
      MvPolynomial.C ((a ^ geomSum d i.val) ^ (j i).val) * iterPair G i.val 0 ^ (j i).val *
          (MvPolynomial.C ((a ^ geomSum d i.val) ^ (d - 1 - (j i).val)) *
            iterPair G i.val 1 ^ (d - 1 - (j i).val))
        = MvPolynomial.C ((a ^ geomSum d i.val) ^ (j i).val *
            (a ^ geomSum d i.val) ^ (d - 1 - (j i).val)) *
            (iterPair G i.val 0 ^ (j i).val * iterPair G i.val 1 ^ (d - 1 - (j i).val)) := by
          rw [map_mul]; ring
      _ = MvPolynomial.C (a ^ ((d - 1) * geomSum d i.val)) *
            (iterPair G i.val 0 ^ (j i).val * iterPair G i.val 1 ^ (d - 1 - (j i).val)) := by
          rw [← pow_add, hadd, ← pow_mul, mul_comm (geomSum d i.val)]
  simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]

noncomputable def monDeg (q : ℕ) (r : Fin q) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![q - 1 - r.val, r.val]

noncomputable def basisMat {R : Type} [CommRing R] {d : ℕ} (G : Co R d) (k : ℕ) :
    Matrix (Fin k → Fin d) (Fin (d ^ k)) R :=
  Matrix.of fun j r => (bakerBasis G k j).coeff (monDeg (d ^ k) r)

lemma basisMat_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (G : Co R d) (k : ℕ) :
    (basisMat G k).map φ = basisMat (fun p => φ (G p)) k := by
  ext j r
  simp only [basisMat, Matrix.map_apply, Matrix.of_apply, ← bakerBasis_map, MvPolynomial.coeff_map]

lemma basisMat_smul {R : Type} [CommRing R] {d : ℕ} (a : R) (G : Co R d) (k : ℕ) :
    basisMat (a • G) k = (a ^ scaleExp d k) • basisMat G k := by
  ext j r
  simp only [basisMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    bakerBasis_smul, MvPolynomial.coeff_C_mul]

lemma bakerBasis_expand {L : Type} [Field L] {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (G : Co L d) (hdet : (sylvMat G).det ≠ 0) (j : Fin k → Fin d) :
    bakerBasis G k j =
      ∑ r : Fin (d ^ k), MvPolynomial.C (basisMat G k j r) *
        (MvPolynomial.X (0 : Fin 2) ^ (d ^ k - 1 - r.val) *
         MvPolynomial.X (1 : Fin 2) ^ r.val) := by
  have hideal := pow_mem_ideal_of_mat_det_ne_zero hd G hdet
  have hb := (Conjectures.Erdos.Ms19BakerHomogeneousIterateBasisAndCollisionDet.1
    L d k (homPoly G 0) (homPoly G 1) hd hk
    (homPoly_isHomogeneous G 0) (homPoly_isHomogeneous G 1) hideal.1 hideal.2).1 j
  rw [(bakerBasis G k j).as_sum]
  symm
  have hinj : Function.Injective (monDeg (d ^ k)) := by
    intro r1 r2 h
    have h1 : monDeg (d ^ k) r1 1 = monDeg (d ^ k) r2 1 := congrFun (congrArg DFunLike.coe h) 1
    simp [monDeg] at h1
    exact Fin.ext h1
  have hterm : ∀ r : Fin (d ^ k),
      MvPolynomial.C (basisMat G k j r) *
        (MvPolynomial.X (0 : Fin 2) ^ (d ^ k - 1 - r.val) * MvPolynomial.X (1 : Fin 2) ^ r.val) =
      MvPolynomial.monomial (monDeg (d ^ k) r) ((bakerBasis G k j).coeff (monDeg (d ^ k) r)) := by
    intro r
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [basisMat, monDeg]
  simp_rw [hterm]
  have hsub : (bakerBasis G k j).support ⊆ Finset.univ.image (monDeg (d ^ k)) := by
    intro s hs
    have hdeg : s 0 + s 1 = d ^ k - 1 := by
      have := hb (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have hlt : s 1 < d ^ k := by
      have : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
      omega
    refine Finset.mem_image.mpr ⟨⟨s 1, hlt⟩, Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i
    · simp [monDeg]; omega
    · simp [monDeg]
  have himg : ∑ v ∈ Finset.univ.image (monDeg (d ^ k)),
      MvPolynomial.monomial v ((bakerBasis G k j).coeff v) =
      ∑ r : Fin (d ^ k),
        MvPolynomial.monomial (monDeg (d ^ k) r) ((bakerBasis G k j).coeff (monDeg (d ^ k) r)) :=
    Finset.sum_image (f := fun v => MvPolynomial.monomial v ((bakerBasis G k j).coeff v))
      (fun a _ b _ h => hinj h)
  rw [← himg]
  refine (Finset.sum_subset hsub ?_).symm
  intro s _ hns
  rw [MvPolynomial.notMem_support_iff.mp hns, map_zero]

noncomputable def idxEquiv (d k : ℕ) : (Fin k → Fin d) ≃ Fin (d ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def basisMatSq {R : Type} [CommRing R] {d : ℕ} (G : Co R d) (k : ℕ) :
    Matrix (Fin (d ^ k)) (Fin (d ^ k)) R :=
  (basisMat G k).submatrix (idxEquiv d k).symm id

lemma basisMatSq_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {d : ℕ}
    (G : Co R d) (k : ℕ) :
    (basisMatSq G k).map φ = basisMatSq (fun p => φ (G p)) k := by
  ext i r
  simp [basisMatSq, ← basisMat_map φ G k]

lemma basisMatSq_smul {R : Type} [CommRing R] {d : ℕ} (a : R) (G : Co R d) (k : ℕ) :
    basisMatSq (a • G) k = (a ^ scaleExp d k) • basisMatSq G k := by
  ext i r
  simp [basisMatSq, basisMat_smul]

lemma basisMatSq_det_ne_zero {L : Type} [Field L] {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (G : Co L d) (hdet : (sylvMat G).det ≠ 0) :
    (basisMatSq G k).det ≠ 0 := by
  have hideal := pow_mem_ideal_of_mat_det_ne_zero hd G hdet
  have hind := (Conjectures.Erdos.Ms19BakerHomogeneousIterateBasisAndCollisionDet.1
    L d k (homPoly G 0) (homPoly G 1) hd hk
    (homPoly_isHomogeneous G 0) (homPoly_isHomogeneous G 1) hideal.1 hideal.2).2
  intro h0
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let g : (Fin k → Fin d) → L := fun j => u (idxEquiv d k j)
  have hsum : ∑ j : Fin k → Fin d, g j • bakerBasis G k j = 0 := by
    have hexp : ∀ j : Fin k → Fin d, g j • bakerBasis G k j =
        ∑ r : Fin (d ^ k), MvPolynomial.C (g j * basisMat G k j r) *
          (MvPolynomial.X (0 : Fin 2) ^ (d ^ k - 1 - r.val) *
           MvPolynomial.X (1 : Fin 2) ^ r.val) := by
      intro j
      rw [bakerBasis_expand hd hk G hdet j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    have hr : ∑ j : Fin k → Fin d, g j * basisMat G k j r = 0 := by
      have hmr := congrFun hu_mul r
      simp only [Matrix.vecMul, dotProduct, basisMatSq, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply] at hmr
      have hsum_eq : ∑ j : Fin k → Fin d, g j * basisMat G k j r =
          ∑ i : Fin (d ^ k), u i * basisMat G k ((idxEquiv d k).symm i) r := by
        rw [← Equiv.sum_comp (idxEquiv d k).symm (fun j => g j * basisMat G k j r)]
        refine Finset.sum_congr rfl fun i _ => by simp [g]
      rw [hsum_eq]
      exact hmr
    rw [hr, map_zero, zero_mul]
  rw [Fintype.linearIndependent_iff] at hind
  have hg0 := hind g hsum
  apply hu_ne
  funext i
  have := hg0 ((idxEquiv d k).symm i)
  simpa [g] using this

end HomogeneousBasis

section Vandermonde
variable {K : Type} [Field K] [NumberField K]

def homVandermonde {q : ℕ} (v : Fin q → Fin 2 → K) : Matrix (Fin q) (Fin q) K :=
  Matrix.of fun a r => v a 0 ^ (q - 1 - r.val) * v a 1 ^ r.val

lemma homVandermonde_det_finitePlace {q : ℕ} (w : NumberField.FinitePlace K)
    (x : Fin q → Option K) :
    w (homVandermonde (fun a => liftK (x a))).det =
      ∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
        w (det2 (liftK (x a)) (liftK (x b))) := by
  by_cases hall : ∀ a : Fin q, x a ≠ none
  · choose z hz using fun a => Option.ne_none_iff_exists'.mp (hall a)
    have hlift : ∀ a : Fin q, liftK (x a) = ![z a, 1] := fun a => by rw [hz a]; rfl
    have hV : homVandermonde (fun a => liftK (x a)) =
        (Matrix.vandermonde z).submatrix id Fin.rev := by
      ext a r
      simp only [homVandermonde, Matrix.of_apply, hlift, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_pow, mul_one, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply, Fin.val_rev]
      congr 1
      omega
    rw [hV, show (Fin.rev : Fin q → Fin q) = Fin.revPerm from rfl, Matrix.det_permute', map_mul]
    have hsign' : w ((Equiv.Perm.sign (Fin.revPerm (n := q)) : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := q))) with h | h <;> simp [h]
    rw [hsign', one_mul, Matrix.det_vandermonde, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_prod]
    have hflt : Finset.Ioi a = Finset.univ.filter (fun b : Fin q => a.val < b.val) := by
      ext b
      simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hflt]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [hlift a, hlift b, det2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul]
    rw [← map_neg_eq_map w, neg_sub]
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    by_cases hdup : ∃ a1 : Fin q, a1 ≠ a0 ∧ x a1 = none
    · obtain ⟨a1, hne, ha1⟩ := hdup
      have hdet0 : (homVandermonde (fun a => liftK (x a))).det = 0 := by
        apply Matrix.det_zero_of_row_eq hne
        funext r
        simp [homVandermonde, ha0, ha1]
      rw [hdet0, map_zero]
      symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ a1) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a0, hlt⟩) ?_
        simp [ha0, ha1, det2, liftK]
      · refine Finset.prod_eq_zero (Finset.mem_univ a0) ?_
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a1, hgt⟩) ?_
        simp [ha0, ha1, det2, liftK]
    · push Not at hdup
      cases q with
      | zero => exact a0.elim0
      | succ q' =>
        let σ : Equiv.Perm (Fin (q' + 1)) := Equiv.swap 0 a0
        let x' : Fin (q' + 1) → Option K := fun a => x (σ a)
        have hx'0 : x' 0 = none := by simp [x', σ, ha0]
        have hx'succ : ∀ i : Fin q', x' i.succ ≠ none := fun i => by
          apply hdup (σ i.succ)
          intro h
          have : i.succ = 0 := σ.injective (by simpa [σ] using h)
          exact Fin.succ_ne_zero i this
        choose z hz using fun i : Fin q' => Option.ne_none_iff_exists'.mp (hx'succ i)
        have hperm : w (homVandermonde (fun a => liftK (x a))).det =
            w (homVandermonde (fun a => liftK (x' a))).det := by
          have hsub : homVandermonde (fun a => liftK (x' a)) =
              (homVandermonde (fun a => liftK (x a))).submatrix σ id := rfl
          rw [hsub, Matrix.det_permute, map_mul]
          have hs : w ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hs, one_mul]
        rw [hperm, Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single (0 : Fin (q' + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
          have h00 : homVandermonde (fun a => liftK (x' a)) 0 0 = 1 := by
            simp [homVandermonde, hx'0, liftK]
          rw [h00, one_mul]
          have hminor : (homVandermonde (fun a => liftK (x' a))).submatrix Fin.succ Fin.succ =
              (Matrix.vandermonde z).submatrix id Fin.rev := by
            ext i r
            have hli : liftK (x' i.succ) = ![z i, 1] := by rw [hz i]; rfl
            simp only [Matrix.submatrix_apply, homVandermonde, Matrix.of_apply, hli,
              Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, id_eq,
              Matrix.vandermonde_apply, Fin.val_succ, Fin.val_rev]
            rw [Nat.add_sub_cancel]
          rw [hminor]
          have hdetV : w (((Matrix.vandermonde z).submatrix id Fin.rev).det) =
              ∏ i : Fin q', ∏ j ∈ Finset.univ.filter (fun j : Fin q' => i.val < j.val),
                w (det2 (liftK (x' i.succ)) (liftK (x' j.succ))) := by
            rw [show (Fin.rev : Fin q' → Fin q') = Fin.revPerm from rfl,
              Matrix.det_permute', map_mul]
            have hs : w ((Equiv.Perm.sign (Fin.revPerm (n := q')) : ℤ) : K) = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := q'))) with h | h <;> simp [h]
            rw [hs, one_mul, Matrix.det_vandermonde, map_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_prod]
            have hflt : Finset.Ioi i = Finset.univ.filter (fun j : Fin q' => i.val < j.val) := by
              ext j
              simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
              rfl
            rw [hflt]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [hz i, hz j, det2]
            simp only [liftK, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one,
              mul_one, one_mul]
            rw [← map_neg_eq_map w, neg_sub]
          rw [hdetV]
          have hpair_prod : ∀ y : Fin (q' + 1) → Option K,
              (∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => a.val < b.val),
                w (det2 (liftK (y a)) (liftK (y b)))) ^ 2 =
              ∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.erase a,
                w (det2 (liftK (y a)) (liftK (y b))) := by
            intro y
            have hsym : ∀ a b : Fin (q' + 1),
                w (det2 (liftK (y a)) (liftK (y b))) = w (det2 (liftK (y b)) (liftK (y a))) := by
              intro a b
              rw [det2_comm, map_neg_eq_map]
            have hsplit : ∀ a : Fin (q' + 1),
                (∏ b ∈ Finset.univ.erase a, w (det2 (liftK (y a)) (liftK (y b)))) =
                (∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => a.val < b.val),
                  w (det2 (liftK (y a)) (liftK (y b)))) *
                (∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => b.val < a.val),
                  w (det2 (liftK (y a)) (liftK (y b)))) := by
              intro a
              have hun : Finset.univ.erase a =
                  Finset.univ.filter (fun b : Fin (q' + 1) => a.val < b.val) ∪
                  Finset.univ.filter (fun b : Fin (q' + 1) => b.val < a.val) := by
                ext b
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_filter, true_and]
                constructor
                · intro hne; exact lt_or_gt_of_ne (Fin.val_ne_of_ne hne.symm)
                · rintro (h | h) <;> exact fun he => by subst he; omega
              have hdisj : Disjoint
                  (Finset.univ.filter (fun b : Fin (q' + 1) => a.val < b.val))
                  (Finset.univ.filter (fun b : Fin (q' + 1) => b.val < a.val)) := by
                rw [Finset.disjoint_left]
                intro b hb1 hb2
                simp only [Finset.mem_filter] at hb1 hb2
                omega
              rw [hun, Finset.prod_union hdisj]
            simp_rw [hsplit, Finset.prod_mul_distrib, sq]
            congr 1
            have hlt_eq :
                ∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => b.val < a.val),
                  w (det2 (liftK (y a)) (liftK (y b))) =
                ∏ b : Fin (q' + 1), ∏ a ∈ Finset.univ.filter (fun a : Fin (q' + 1) => b.val < a.val),
                  w (det2 (liftK (y b)) (liftK (y a))) := by
              simp_rw [Finset.prod_filter]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a _ => ?_
              by_cases h : b.val < a.val <;> simp [h, hsym]
            exact hlt_eq.symm
          have hsq_eq :
              (∏ i : Fin q', ∏ j ∈ Finset.univ.filter (fun j : Fin q' => i.val < j.val),
                w (det2 (liftK (x' i.succ)) (liftK (x' j.succ)))) ^ 2 =
              (∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => a.val < b.val),
                w (det2 (liftK (x a)) (liftK (x b)))) ^ 2 := by
            rw [hpair_prod x]
            have hperm_all :
                ∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.erase a,
                  w (det2 (liftK (x a)) (liftK (x b))) =
                ∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.erase a,
                  w (det2 (liftK (x' a)) (liftK (x' b))) := by
              rw [← Equiv.prod_comp σ]
              refine Finset.prod_congr rfl fun a _ => ?_
              refine Finset.prod_bij (fun b _ => σ.symm b) ?_ ?_ ?_ ?_
              · intro b hb
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
                exact fun h => hb (by rw [← h, σ.apply_symm_apply])
              · intro _ _ _ _ h; exact σ.symm.injective h
              · intro c hc
                refine ⟨σ c, ?_, σ.symm_apply_apply c⟩
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
                exact fun h => hc (σ.injective h)
              · intro b _
                simp only [x', σ.apply_symm_apply]
            rw [hperm_all, ← hpair_prod x']
            congr 1
            rw [Fin.prod_univ_succ]
            have h0_one : ∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => (0 : Fin (q' + 1)).val < b.val),
                w (det2 (liftK (x' 0)) (liftK (x' b))) = 1 := by
              refine Finset.prod_eq_one fun b hb => ?_
              have hbpos : 0 < b.val := by
                have := (Finset.mem_filter.mp hb).2
                simpa using this
              have hbne : b ≠ 0 := fun h => by subst h; simp at hbpos
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hbne
              rw [hx'0, hz j, det2]
              simp [liftK]
            rw [h0_one, one_mul]
            refine Finset.prod_congr rfl fun i _ => ?_
            refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj ⊢
              omega
            · intro _ _ _ _ h; exact Fin.succ_injective _ h
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hb
              have hbne : b ≠ 0 := fun h => by subst h; simp at hb
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hbne
              exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp at hb; omega, rfl⟩
            · intro j _; rfl
          have hnn1 : 0 ≤ ∏ i : Fin q', ∏ j ∈ Finset.univ.filter (fun j : Fin q' => i.val < j.val),
              w (det2 (liftK (x' i.succ)) (liftK (x' j.succ))) :=
            Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => w.1.nonneg _
          have hnn2 : 0 ≤ ∏ a : Fin (q' + 1), ∏ b ∈ Finset.univ.filter (fun b : Fin (q' + 1) => a.val < b.val),
              w (det2 (liftK (x a)) (liftK (x b))) :=
            Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => w.1.nonneg _
          nlinarith
        · intro r _ hr
          have hrpos : r.val ≠ 0 := fun h => hr (Fin.ext h)
          have h0r : homVandermonde (fun a => liftK (x' a)) 0 r = 0 := by
            simp [homVandermonde, hx'0, liftK, zero_pow hrpos]
          simp [h0r]
        · intro h; exact absurd (Finset.mem_univ 0) h

omit [NumberField K] in
lemma homVandermonde_det_ne_zero {q : ℕ} (xs : Fin q → Option K)
    (hxs_inj : Function.Injective xs) :
    (homVandermonde (fun a => liftK (xs a))).det ≠ 0 := by
  by_cases hall : ∀ a : Fin q, xs a ≠ none
  · choose z hz using fun a => Option.ne_none_iff_exists'.mp (hall a)
    have hlift : ∀ a : Fin q, liftK (xs a) = ![z a, 1] := fun a => by rw [hz a]; rfl
    have hVeq : homVandermonde (fun a => liftK (xs a)) =
        (Matrix.vandermonde z).submatrix id Fin.revPerm := by
      ext a r
      simp only [homVandermonde, Matrix.of_apply, hlift, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, mul_one, Matrix.submatrix_apply, id_eq,
        Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.val_rev]
      congr 1; omega
    rw [hVeq, Matrix.det_permute', Matrix.det_vandermonde]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun b hb => ?_)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := q))) with h | h <;> simp [h]
    · exact sub_ne_zero.mpr fun heq =>
        ne_of_gt (Finset.mem_Ioi.mp hb) (hxs_inj (by rw [hz a, hz b, heq]))
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    cases q with
    | zero => exact a0.elim0
    | succ q' =>
      let σ : Equiv.Perm (Fin (q' + 1)) := Equiv.swap 0 a0
      let x' : Fin (q' + 1) → Option K := fun a => xs (σ a)
      have hx'0 : x' 0 = none := by simp [x', σ, ha0]
      have hx'succ : ∀ i : Fin q', x' i.succ ≠ none := fun i h => by
        have h1 : σ i.succ = a0 := hxs_inj (h.trans ha0.symm)
        have h2 : i.succ = 0 := σ.injective (by simpa [σ] using h1)
        exact Fin.succ_ne_zero i h2
      choose z hz using fun i : Fin q' => Option.ne_none_iff_exists'.mp (hx'succ i)
      let V' : Matrix (Fin (q' + 1)) (Fin (q' + 1)) K := homVandermonde (fun a => liftK (x' a))
      have hV'det : V'.det = ((Equiv.Perm.sign σ : ℤ) : K) *
          (homVandermonde (fun a => liftK (xs a))).det :=
        Matrix.det_permute σ (homVandermonde (fun a => liftK (xs a)))
      have hV'_ne : V'.det ≠ 0 := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (q' + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
          have h00 : V' 0 0 = 1 := by simp [V', homVandermonde, hx'0, liftK]
          rw [h00, one_mul]
          have hminor : V'.submatrix Fin.succ Fin.succ =
              (Matrix.vandermonde z).submatrix id Fin.revPerm := by
            ext i r
            have hli : liftK (x' i.succ) = ![z i, 1] := by rw [hz i]; rfl
            simp only [V', Matrix.submatrix_apply, homVandermonde, Matrix.of_apply, hli,
              Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, id_eq,
              Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.val_succ, Fin.val_rev]
            rw [Nat.add_sub_cancel]
          rw [hminor, Matrix.det_permute', Matrix.det_vandermonde]
          refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ =>
            Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
          · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := q'))) with h | h <;>
              simp [h]
          · exact sub_ne_zero.mpr fun heq =>
              ne_of_gt (Finset.mem_Ioi.mp hj)
                (Fin.succ_injective _ (σ.injective (hxs_inj (by
                  change x' j.succ = x' i.succ
                  rw [hz i, hz j, heq]))))
        · intro r _ hr
          have hrpos : r.val ≠ 0 := fun h => hr (Fin.ext h)
          have h0r : V' 0 r = 0 := by simp [V', homVandermonde, hx'0, liftK, zero_pow hrpos]
          simp [h0r]
        · intro h; exact absurd (Finset.mem_univ 0) h
      intro h0
      rw [h0, mul_zero] at hV'det
      exact hV'_ne hV'det

end Vandermonde

lemma pair_prod_pow_pred {q : ℕ} (f : Fin q → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∏ a : Fin q, f a ^ (q - 1) =
    ∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b) := by
  have hsq :
      (∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b)) ^ 2 =
      (∏ a : Fin q, f a ^ (q - 1)) ^ 2 := by
    have hsplit : ∀ a : Fin q,
        (∏ b ∈ Finset.univ.erase a, (f a * f b)) =
        (∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b)) *
        (∏ b ∈ Finset.univ.filter (fun b : Fin q => b.val < a.val), (f a * f b)) := by
      intro a
      have hun : Finset.univ.erase a =
          Finset.univ.filter (fun b : Fin q => a.val < b.val) ∪
          Finset.univ.filter (fun b : Fin q => b.val < a.val) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        constructor
        · intro hne; exact lt_or_gt_of_ne (Fin.val_ne_of_ne hne.symm)
        · rintro (h | h) <;> exact fun he => by subst he; omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun b : Fin q => a.val < b.val))
          (Finset.univ.filter (fun b : Fin q => b.val < a.val)) := by
        rw [Finset.disjoint_left]; intro b h1 h2; simp at h1 h2; omega
      rw [hun, Finset.prod_union hdisj]
    have hpair :
        (∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b)) ^ 2 =
        ∏ a : Fin q, ∏ b ∈ Finset.univ.erase a, (f a * f b) := by
      calc
        (∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b)) ^ 2
          = (∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b)) *
            (∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => b.val < a.val), (f a * f b)) := by
            rw [sq]
            congr 1
            simp_rw [Finset.prod_filter]
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a _ => ?_
            split_ifs <;> ring
        _ = ∏ a : Fin q,
              ((∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), (f a * f b)) *
               (∏ b ∈ Finset.univ.filter (fun b : Fin q => b.val < a.val), (f a * f b))) :=
            (Finset.prod_mul_distrib).symm
        _ = ∏ a : Fin q, ∏ b ∈ Finset.univ.erase a, (f a * f b) :=
            Finset.prod_congr rfl fun a _ => (hsplit a).symm
    rw [hpair]
    have hleft :
        ∏ a : Fin q, ∏ b ∈ Finset.univ.erase a, (f a * f b) =
        (∏ a : Fin q, f a ^ (q - 1)) * (∏ b : Fin q, f b ^ (q - 1)) := by
      simp_rw [Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun a _ => ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
      · have herase : ∀ a : Fin q,
            Finset.univ.erase a = Finset.univ.filter (fun b : Fin q => b ≠ a) :=
          fun a => by ext b; simp
        simp_rw [herase, Finset.prod_filter]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [← Finset.prod_filter]
        have hne : Finset.univ.filter (fun a : Fin q => b ≠ a) = Finset.univ.erase b := by
          ext a; simp [ne_comm]
        rw [hne, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b),
          Finset.card_univ, Fintype.card_fin]
    rw [hleft, sq]
  have hnn1 : 0 ≤ ∏ a : Fin q, f a ^ (q - 1) :=
    Finset.prod_nonneg fun a _ => pow_nonneg (hf a) _
  have hnn2 : 0 ≤ ∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
      (f a * f b) :=
    Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => mul_nonneg (hf a) (hf b)
  nlinarith

section CollisionBound
variable {K : Type} [Field K] [NumberField K]

def iterVec {d : ℕ} (F : Co K d) : ℕ → (Fin 2 → K) → (Fin 2 → K)
  | 0, v => v
  | n + 1, v => evalK F (iterVec F n v)

omit [NumberField K] in
lemma iterVec_ne_zero {d : ℕ} {F : Co K d} (hF : goodK F) (n : ℕ) {v : Fin 2 → K} (hv : v ≠ 0) :
    iterVec F n v ≠ 0 := by
  induction n with
  | zero => exact hv
  | succ n ih => exact evalK_ne_zero hF ih

omit [NumberField K] in
lemma aeval_iterPair {d : ℕ} (F : Co K d) (v : Fin 2 → K) (n : ℕ) (c : Fin 2) :
    MvPolynomial.aeval v (iterPair F n c) = iterVec F n v c := by
  induction n generalizing c with
  | zero => simp [iterPair, iterVec]
  | succ n ih =>
    change MvPolynomial.aeval v (MvPolynomial.bind₁ (iterPair F n)
      (if c.val = 0 then homPoly F 0 else homPoly F 1)) = evalK F (iterVec F n v) c
    rw [MvPolynomial.aeval_bind₁]
    have hfun : (fun i => MvPolynomial.aeval v (iterPair F n i)) = iterVec F n v := funext ih
    rw [hfun]
    fin_cases c
    · simp only [↓reduceIte, homPoly_aeval_self]; rfl
    · simp only [one_ne_zero, ↓reduceIte, homPoly_aeval_self]; rfl

omit [NumberField K] in
lemma projK_iterVec {d : ℕ} {F : Co K d} (hF : goodK F) (n : ℕ) (x : Option K) :
    projK (iterVec F n (liftK x)) = (actK F)^[n] x := by
  induction n with
  | zero => exact projK_liftK x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change projK (evalK F (iterVec F n (liftK x))) = actK F ((actK F)^[n] x)
    obtain ⟨c, hc, hvec⟩ := liftK_projK_exists_smul (iterVec_ne_zero hF n (liftK_ne_zero x))
    rw [ih] at hvec
    have heval : evalK F (iterVec F n (liftK x)) = (c ^ d) • evalK F (liftK ((actK F)^[n] x)) := by
      rw [hvec]
      funext i
      simp only [evalK, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val + (d - j.val) = d := by have := j.isLt; omega
      rw [mul_pow, mul_pow]
      calc
        F (i, j) * (c ^ j.val * liftK ((actK F)^[n] x) 0 ^ j.val) *
            (c ^ (d - j.val) * liftK ((actK F)^[n] x) 1 ^ (d - j.val))
          = (c ^ j.val * c ^ (d - j.val)) *
              (F (i, j) * liftK ((actK F)^[n] x) 0 ^ j.val *
                liftK ((actK F)^[n] x) 1 ^ (d - j.val)) := by ring
        _ = c ^ d * (F (i, j) * liftK ((actK F)^[n] x) 0 ^ j.val *
              liftK ((actK F)^[n] x) 1 ^ (d - j.val)) := by rw [← pow_add, hj]
    rw [heval, projK_smul (pow_ne_zero d hc)]
    rfl

lemma logHeight_iterVec {d : ℕ} {F : Co K d} (hF : goodK F) (n : ℕ) (x : Option K) :
    Height.logHeight (iterVec F n (liftK x)) = Height.logHeight (liftK ((actK F)^[n] x)) := by
  obtain ⟨c, hc, hvec⟩ := liftK_projK_exists_smul (iterVec_ne_zero hF n (liftK_ne_zero x))
  rw [projK_iterVec hF n x] at hvec
  rw [hvec, Height.logHeight_smul_eq_logHeight _ hc]

lemma good_place_iterVec_supFin {d : ℕ} (hd : 2 ≤ d) (F : Co K d) (hF : goodK F)
    {w : NumberField.FinitePlace K} (hw : w ∉ badPlaces F hF) (n : ℕ) (v : Fin 2 → K) :
    supFin w (iterVec F n v) = supFin w F ^ geomSum d n * supFin w v ^ (d ^ n) := by
  induction n with
  | zero => simp [iterVec, geomSum]
  | succ n ih =>
    change supFin w (evalK F (iterVec F n v)) = _
    rw [good_place_eval_norm F hd hF hw, ih, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc,
      ← pow_succ', geomSum_succ, add_comm 1, mul_comm (geomSum d n) d,
      show d ^ n * d = d ^ (n + 1) from (pow_succ d n).symm]

lemma good_place_basisMatSq_det {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (F : Co K d) (hF : goodK F)
    {w : NumberField.FinitePlace K} (hw : w ∉ badPlaces F hF) :
    w (basisMatSq F k).det = supFin w F ^ (d ^ k * scaleExp d k) := by
  obtain ⟨p0, hp0⟩ := exists_eq_supFin w F
  have hF_pos : 0 < supFin w F := supFin_pos w (goodK_ne_zero hF)
  have hc0 : F p0 ≠ 0 := fun h => by rw [← hp0, h, map_zero] at hF_pos; linarith
  let c : K := F p0
  let Ftilde : Co (valRing w) d := fun p =>
    ⟨c⁻¹ * F p, by
      change w (c⁻¹ * F p) ≤ 1
      rw [map_mul, map_inv₀, hp0]
      exact (inv_mul_le_iff₀ hF_pos).mpr (by simpa using le_supFin w F p)⟩
  let Fbar : Co (resField w) d := fun p => resMk w (Ftilde p)
  have hFbar_good : goodK Fbar := good_place_reduction_good F hd hF hw hp0
  have hFbar_det : (sylvMat Fbar).det ≠ 0 := sylvMat_detGood Fbar hFbar_good
  have hbar_nz : (basisMatSq Fbar k).det ≠ 0 := basisMatSq_det_ne_zero hd hk Fbar hFbar_det
  have hmap_bar : (resMk w).mapMatrix (basisMatSq Ftilde k) = basisMatSq Fbar k :=
    basisMatSq_map (resMk w) Ftilde k
  have hw_tilde : w ((basisMatSq Ftilde k).det : K) = 1 := by
    rw [← resMk_ne_zero_iff w (basisMatSq Ftilde k).det, RingHom.map_det (resMk w), hmap_bar]
    exact hbar_nz
  have hmap_sub : (valRing w).subtype.mapMatrix (basisMatSq Ftilde k) = basisMatSq (c⁻¹ • F) k := by
    change (basisMatSq Ftilde k).map (valRing w).subtype = basisMatSq (c⁻¹ • F) k
    rw [basisMatSq_map (valRing w).subtype Ftilde k]
    rfl
  have hdet_sub : ((basisMatSq Ftilde k).det : K) =
      (c⁻¹) ^ (d ^ k * scaleExp d k) * (basisMatSq F k).det := by
    have h1 := RingHom.map_det (valRing w).subtype (basisMatSq Ftilde k)
    rw [hmap_sub, basisMatSq_smul, Matrix.det_smul, Fintype.card_fin, ← pow_mul,
      mul_comm (scaleExp d k)] at h1
    exact h1
  rw [hdet_sub, map_mul, map_pow, map_inv₀, hp0, inv_pow] at hw_tilde
  have hpow_ne : supFin w F ^ (d ^ k * scaleExp d k) ≠ 0 := (pow_pos hF_pos _).ne'
  exact ((inv_mul_eq_one₀ hpow_ne).mp hw_tilde).symm

theorem baker_collision_sum_bound {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (F : Co K d) (hF : goodK F) (Q : Finset (Option K)) (hQ : Q.card = d ^ k) :
    ∑ x ∈ Q, ∑ y ∈ Q, goodE F hF x y ≤
      2 * (((d : ℝ) - 1) * ∑ x ∈ Q, ∑ i ∈ Finset.range k,
        (Height.logHeight (liftK ((actK F)^[i] x)) / (Module.finrank ℚ K : ℝ)) +
        Real.log ((d ^ k).factorial : ℝ)) := by
  let q := d ^ k
  have hq_pos : 0 < q := Nat.pow_pos (by omega)
  let eQ : Fin q ≃ ↥Q := (Fintype.equivFinOfCardEq (by simp [hQ, q])).symm
  let xs : Fin q → Option K := fun a => (eQ a).val
  have hxs_inj : Function.Injective xs := fun a b h => eQ.injective (Subtype.ext h)
  let M_B : Matrix (Fin q) (Fin q) K :=
    Matrix.of fun a col => MvPolynomial.aeval (liftK (xs a))
      (bakerBasis F k ((idxEquiv d k).symm col))
  let V : Matrix (Fin q) (Fin q) K := homVandermonde (fun a => liftK (xs a))
  have hMB_eq : M_B = V * (basisMatSq F k)ᵀ := by
    ext a col
    simp only [M_B, Matrix.of_apply, Matrix.mul_apply, V, homVandermonde, basisMatSq,
      Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [bakerBasis_expand hd hk F (sylvMat_detGood F hF) ((idxEquiv d k).symm col),
      map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      map_pow, MvPolynomial.aeval_X]
    ring
  have hD_det : M_B.det = V.det * (basisMatSq F k).det := by
    rw [hMB_eq, Matrix.det_mul, Matrix.det_transpose]
  have hV_ne : V.det ≠ 0 := homVandermonde_det_ne_zero xs hxs_inj
  have hC_ne : (basisMatSq F k).det ≠ 0 :=
    basisMatSq_det_ne_zero hd hk F (sylvMat_detGood F hF)
  have hD_ne : M_B.det ≠ 0 := by rw [hD_det]; exact mul_ne_zero hV_ne hC_ne
  let rowFin (w : NumberField.FinitePlace K) (a : Fin q) : ℝ :=
    ∏ i : Fin k, supFin w (iterVec F i.val (liftK (xs a))) ^ (d - 1)
  let rowInf (p : NumberField.InfinitePlace K) (a : Fin q) : ℝ :=
    ∏ i : Fin k, supInf p (iterVec F i.val (liftK (xs a))) ^ (d - 1)
  have hrowFin_pos : ∀ w a, 0 < rowFin w a := fun w a =>
    Finset.prod_pos fun i _ => pow_pos (supFin_pos w (iterVec_ne_zero hF i.val (liftK_ne_zero _))) _
  have hrowInf_pos : ∀ p a, 0 < rowInf p a := fun p a =>
    Finset.prod_pos fun i _ => pow_pos (supInf_pos p (iterVec_ne_zero hF i.val (liftK_ne_zero _))) _
  have hMB_fin_entry : ∀ w a col, w (M_B a col) ≤ rowFin w a := by
    intro w a col
    simp only [M_B, Matrix.of_apply, bakerBasis, map_prod, map_mul, map_pow, aeval_iterPair]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have hj : ((idxEquiv d k).symm col i).val + (d - 1 - ((idxEquiv d k).symm col i).val) = d - 1 := by
      have := ((idxEquiv d k).symm col i).isLt; omega
    conv_rhs => rw [← hj, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (w.1.nonneg _) (le_supFin w _ 0) _)
      (pow_le_pow_left₀ (w.1.nonneg _) (le_supFin w _ 1) _)
      (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (supFin_nonneg w _) _)
  have hMB_inf_entry : ∀ p a col, p (M_B a col) ≤ rowInf p a := by
    intro p a col
    simp only [M_B, Matrix.of_apply, bakerBasis, map_prod, map_mul, map_pow, aeval_iterPair]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have hj : ((idxEquiv d k).symm col i).val + (d - 1 - ((idxEquiv d k).symm col i).val) = d - 1 := by
      have := ((idxEquiv d k).symm col i).isLt; omega
    conv_rhs => rw [← hj, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (p.1.nonneg _) (le_supInf p _ 0) _)
      (pow_le_pow_left₀ (p.1.nonneg _) (le_supInf p _ 1) _)
      (pow_nonneg (p.1.nonneg _) _) (pow_nonneg (supInf_nonneg p _) _)
  have hMB_fin_det : ∀ w : NumberField.FinitePlace K, w M_B.det ≤ ∏ a : Fin q, rowFin w a := by
    intro w
    rw [Matrix.det_apply]
    refine finitePlace_sum_le w Finset.univ _ (Finset.prod_nonneg fun a _ => (hrowFin_pos w a).le)
      fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hs : w ((Equiv.Perm.sign σ : ℤ) : K) ≤ 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hp : w (∏ col : Fin q, M_B (σ col) col) ≤ ∏ a : Fin q, rowFin w a := by
      rw [map_prod, ← Equiv.prod_comp σ (fun a => rowFin w a)]
      exact Finset.prod_le_prod₀ (fun _ _ => w.1.nonneg _) fun col _ => hMB_fin_entry w (σ col) col
    calc
      w ((Equiv.Perm.sign σ : ℤ) : K) * w (∏ col : Fin q, M_B (σ col) col)
        ≤ 1 * ∏ a : Fin q, rowFin w a := mul_le_mul hs hp (w.1.nonneg _) zero_le_one
      _ = ∏ a : Fin q, rowFin w a := one_mul _
  have hMB_inf_det : ∀ p : NumberField.InfinitePlace K,
      p M_B.det ≤ (q.factorial : ℝ) * ∏ a : Fin q, rowInf p a := by
    intro p
    rw [Matrix.det_apply]
    calc
      p (∑ σ : Equiv.Perm (Fin q), Equiv.Perm.sign σ • ∏ col : Fin q, M_B (σ col) col)
        ≤ ∑ σ : Equiv.Perm (Fin q), p (Equiv.Perm.sign σ • ∏ col : Fin q, M_B (σ col) col) :=
          AbsoluteValue.sum_le p.1 _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin q), ∏ a : Fin q, rowInf p a := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul, map_mul]
          have hs : p ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
            · simp [h]
            · rw [h]
              change p.1 (((-1 : ℤˣ) : ℤ) : K) = 1
              rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg_eq_map, map_one]
          rw [hs, one_mul, map_prod, ← Equiv.prod_comp σ (fun a => rowInf p a)]
          exact Finset.prod_le_prod₀ (fun _ _ => p.1.nonneg _) fun col _ => hMB_inf_entry p (σ col) col
      _ = (q.factorial : ℝ) * ∏ a : Fin q, rowInf p a := by simp [Fintype.card_perm]
  have hgood_J : ∀ w : NumberField.FinitePlace K, w ∉ badPlaces F hF →
      (∑ a : Fin q, Real.log (rowFin w a)) - Real.log (w M_B.det) =
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          localE w (xs a) (xs b) := by
    intro w hw
    have hrow_prod : ∏ a : Fin q, rowFin w a =
        supFin w F ^ (q * scaleExp d k) *
          ∏ a : Fin q, supFin w (liftK (xs a)) ^ (q - 1) := by
      have hrow_a : ∀ a : Fin q, rowFin w a =
          supFin w F ^ scaleExp d k * supFin w (liftK (xs a)) ^ (q - 1) := by
        intro a
        unfold rowFin
        simp_rw [good_place_iterVec_supFin hd F hF hw, mul_pow, ← pow_mul,
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        · congr 1
          unfold scaleExp
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        · congr 1
          have hsum : ∑ i : Fin k, d ^ i.val * (d - 1) = q - 1 := by
            rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun t => d ^ t) k, mul_comm]
            exact mul_geomSum d k (by omega)
          exact hsum
      simp_rw [hrow_a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm (scaleExp d k)]
    have hsup_pairs :
        ∏ a : Fin q, supFin w (liftK (xs a)) ^ (q - 1) =
        ∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          (supFin w (liftK (xs a)) * supFin w (liftK (xs b))) :=
      pair_prod_pow_pred (fun a => supFin w (liftK (xs a))) (fun a => supFin_nonneg w _)
    have hquot : w M_B.det / ∏ a : Fin q, rowFin w a =
        ∏ a : Fin q, ∏ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          projDist w (xs a) (xs b) := by
      rw [hD_det, map_mul, homVandermonde_det_finitePlace, good_place_basisMatSq_det hd hk F hF hw,
        hrow_prod, hsup_pairs, mul_comm (∏ a, _),
        mul_div_mul_left _ _ (pow_pos (supFin_pos w (goodK_ne_zero hF)) _).ne']
      simp_rw [← Finset.prod_div_distrib]
      rfl
    have hlog_quot : Real.log (w M_B.det) - ∑ a : Fin q, Real.log (rowFin w a) =
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          Real.log (projDist w (xs a) (xs b)) := by
      have hprod_pos : 0 < ∏ a : Fin q, rowFin w a := Finset.prod_pos fun a _ => hrowFin_pos w a
      rw [← Real.log_prod fun a _ => (hrowFin_pos w a).ne',
        ← Real.log_div (NumberField.FinitePlace.pos_iff.mpr hD_ne).ne' hprod_pos.ne', hquot]
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Real.log_prod]
        intro b hb
        rw [Finset.mem_filter] at hb
        exact (projDist_pos w (fun h => by have := hxs_inj h; subst this; omega)).ne'
      · intro a _
        refine (Finset.prod_pos fun b hb => ?_).ne'
        rw [Finset.mem_filter] at hb
        exact projDist_pos w (fun h => by have := hxs_inj h; subst this; omega)
    have hneg :
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          localE w (xs a) (xs b) =
        - ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          Real.log (projDist w (xs a) (xs b)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_filter] at hb
      have hne : xs a ≠ xs b := fun h => by have := hxs_inj h; subst this; omega
      simp [localE, hne]
    linarith
  let S : Finset (NumberField.FinitePlace K) :=
    (NumberField.FinitePlace.hasFiniteMulSupport hD_ne).toFinset ∪
    (Finset.univ : Finset (Fin q × Fin k)).biUnion (fun p =>
      (hasFiniteMulSupport_supFin (iterVec_ne_zero hF p.2.val (liftK_ne_zero (xs p.1)))).toFinset) ∪
    (Finset.univ : Finset (Fin q × Fin q)).biUnion (fun p =>
      (localE_support_finite (xs p.1) (xs p.2)).toFinset)
  have hS_D : ∀ w, w M_B.det ≠ 1 → w ∈ S := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hw))
  have hS_iter : ∀ (a : Fin q) (i : Fin k) (w : NumberField.FinitePlace K),
      supFin w (iterVec F i.val (liftK (xs a))) ≠ 1 → w ∈ S := fun a i w hw =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(a, i), Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr hw⟩))
  have hS_E : ∀ (a b : Fin q) (w : NumberField.FinitePlace K),
      localE w (xs a) (xs b) ≠ 0 → w ∈ S := fun a b w hw =>
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr hw⟩)
  have hJ_nn : ∀ w ∈ S, 0 ≤ (∑ a : Fin q, Real.log (rowFin w a)) - Real.log (w M_B.det) := by
    intro w _
    have h1 := Real.log_le_log (NumberField.FinitePlace.pos_iff.mpr hD_ne) (hMB_fin_det w)
    rw [Real.log_prod fun a _ => (hrowFin_pos w a).ne'] at h1
    linarith
  let Sg := S.filter (fun w => w ∉ badPlaces F hF)
  have hgood_sum_le :
      ∑ w ∈ Sg, ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
        localE w (xs a) (xs b) ≤
      ∑ w ∈ S, ((∑ a : Fin q, Real.log (rowFin w a)) - Real.log (w M_B.det)) := by
    calc
      ∑ w ∈ Sg, ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
          localE w (xs a) (xs b)
        = ∑ w ∈ Sg, ((∑ a : Fin q, Real.log (rowFin w a)) - Real.log (w M_B.det)) :=
          Finset.sum_congr rfl fun w hw => (hgood_J w (Finset.mem_filter.mp hw).2).symm
      _ ≤ ∑ w ∈ S, ((∑ a : Fin q, Real.log (rowFin w a)) - Real.log (w M_B.det)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w hw _ => hJ_nn w hw)
  have hpf := product_formula_log hD_ne S hS_D
  have hinf_arch :
      ∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) *
        (Real.log (p M_B.det) - ∑ a : Fin q, Real.log (rowInf p a)) ≤
      (Module.finrank ℚ K : ℝ) * Real.log (q.factorial : ℝ) := by
    have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    calc
      ∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) *
          (Real.log (p M_B.det) - ∑ a : Fin q, Real.log (rowInf p a))
        ≤ ∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) * Real.log (q.factorial : ℝ) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 := Real.log_le_log (p.pos_iff.mpr hD_ne) (hMB_inf_det p)
          have hprod_pos : 0 < ∏ a : Fin q, rowInf p a :=
            Finset.prod_pos fun a _ => hrowInf_pos p a
          rw [Real.log_mul hfact_pos.ne' hprod_pos.ne',
            Real.log_prod fun a _ => (hrowInf_pos p a).ne'] at h1
          linarith
      _ = (∑ p : NumberField.InfinitePlace K, (p.mult : ℝ)) * Real.log (q.factorial : ℝ) := by
          rw [← Finset.sum_mul]
      _ = (Module.finrank ℚ K : ℝ) * Real.log (q.factorial : ℝ) := by
          have hsum_mult : (∑ p : NumberField.InfinitePlace K, (p.mult : ℝ)) =
              (Module.finrank ℚ K : ℝ) := by
            exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
          rw [hsum_mult]
  have hrow_height :
      (∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) * ∑ a : Fin q, Real.log (rowInf p a)) +
      (∑ w ∈ S, ∑ a : Fin q, Real.log (rowFin w a)) =
      ((d : ℝ) - 1) * ∑ a : Fin q, ∑ i : Fin k, Height.logHeight (liftK ((actK F)^[i.val] (xs a))) := by
    have hlogFin : ∀ w a, Real.log (rowFin w a) =
        ((d : ℝ) - 1) * ∑ i : Fin k, Real.log (supFin w (iterVec F i.val (liftK (xs a)))) := by
      intro w a
      unfold rowFin
      rw [Real.log_prod fun i _ => (pow_pos (supFin_pos w (iterVec_ne_zero hF i.val (liftK_ne_zero _))) _).ne']
      simp_rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [Finset.mul_sum]
    have hlogInf : ∀ p a, Real.log (rowInf p a) =
        ((d : ℝ) - 1) * ∑ i : Fin k, Real.log (supInf p (iterVec F i.val (liftK (xs a)))) := by
      intro p a
      unfold rowInf
      rw [Real.log_prod fun i _ => (pow_pos (supInf_pos p (iterVec_ne_zero hF i.val (liftK_ne_zero _))) _).ne']
      simp_rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [Finset.mul_sum]
    simp_rw [hlogFin, hlogInf, ← Finset.mul_sum, ← mul_assoc, mul_comm _ ((d : ℝ) - 1), mul_assoc,
      ← Finset.mul_sum, ← mul_add]
    congr 1
    have hinf_reord :
        ∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) * ∑ a : Fin q, ∑ i : Fin k,
          Real.log (supInf p (iterVec F i.val (liftK (xs a)))) =
        ∑ a : Fin q, ∑ i : Fin k, ∑ p : NumberField.InfinitePlace K,
          (p.mult : ℝ) * Real.log (supInf p (iterVec F i.val (liftK (xs a)))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hfin_reord :
        ∑ w ∈ S, ∑ a : Fin q, ∑ i : Fin k,
          Real.log (supFin w (iterVec F i.val (liftK (xs a)))) =
        ∑ a : Fin q, ∑ i : Fin k, ∑ w ∈ S,
          Real.log (supFin w (iterVec F i.val (liftK (xs a)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hinf_reord, hfin_reord, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← logHeight_iterVec hF i.val (xs a)]
    exact (logHeight_eq_sum_sup (iterVec_ne_zero hF i.val (liftK_ne_zero (xs a))) S
      (hS_iter a i)).symm
  have hmain_raw :
      ∑ w ∈ Sg, ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
        localE w (xs a) (xs b) ≤
      ((d : ℝ) - 1) * ∑ a : Fin q, ∑ i : Fin k, Height.logHeight (liftK ((actK F)^[i.val] (xs a))) +
        (Module.finrank ℚ K : ℝ) * Real.log (q.factorial : ℝ) := by
    have hsum_sub :
        ∑ w ∈ S, ((∑ a : Fin q, Real.log (rowFin w a)) - Real.log (w M_B.det)) =
        (∑ w ∈ S, ∑ a : Fin q, Real.log (rowFin w a)) - ∑ w ∈ S, Real.log (w M_B.det) :=
      Finset.sum_sub_distrib _ _
    have hinf_sub :
        ∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) *
          (Real.log (p M_B.det) - ∑ a : Fin q, Real.log (rowInf p a)) =
        (∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) * Real.log (p M_B.det)) -
        (∑ p : NumberField.InfinitePlace K, (p.mult : ℝ) * ∑ a : Fin q, Real.log (rowInf p a)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hdouble :
      ∑ x ∈ Q, ∑ y ∈ Q, goodE F hF x y =
      2 * (∑ w ∈ Sg, ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val),
        localE w (xs a) (xs b)) / (Module.finrank ℚ K : ℝ) := by
    have hQ_sum : ∑ x ∈ Q, ∑ y ∈ Q, goodE F hF x y =
        ∑ a : Fin q, ∑ b : Fin q, goodE F hF (xs a) (xs b) := by
      rw [← Finset.sum_coe_sort Q (fun x => ∑ y ∈ Q, goodE F hF x y), ← Equiv.sum_comp eQ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort Q (fun y => goodE F hF (xs a) y), ← Equiv.sum_comp eQ]
    rw [hQ_sum]
    have hge : ∀ a b : Fin q, goodE F hF (xs a) (xs b) =
        (∑ w ∈ Sg, localE w (xs a) (xs b)) / (Module.finrank ℚ K : ℝ) :=
      fun a b => goodE_eq_sum F hF (xs a) (xs b) S (hS_E a b)
    simp_rw [hge, ← Finset.sum_div]
    congr 1
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsplit : ∀ a : Fin q,
        ∑ b : Fin q, localE w (xs a) (xs b) =
        (∑ b ∈ Finset.univ.filter (fun b : Fin q => a.val < b.val), localE w (xs a) (xs b)) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin q => b.val < a.val), localE w (xs a) (xs b)) := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), localE_self, zero_add]
      have hun : Finset.univ.erase a =
          Finset.univ.filter (fun b : Fin q => a.val < b.val) ∪
          Finset.univ.filter (fun b : Fin q => b.val < a.val) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        constructor
        · intro hne; exact lt_or_gt_of_ne (Fin.val_ne_of_ne hne.symm)
        · rintro (h | h) <;> exact fun he => by subst he; omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun b : Fin q => a.val < b.val))
          (Finset.univ.filter (fun b : Fin q => b.val < a.val)) := by
        rw [Finset.disjoint_left]; intro b h1 h2; simp at h1 h2; omega
      rw [hun, Finset.sum_union hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        ∑ a : Fin q, ∑ b ∈ Finset.univ.filter (fun b : Fin q => b.val < a.val),
          localE w (xs a) (xs b) =
        ∑ b : Fin q, ∑ a ∈ Finset.univ.filter (fun a : Fin q => b.val < a.val),
          localE w (xs b) (xs a) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases h : b.val < a.val <;> simp [h, localE_symm]
    rw [hswap, two_mul]
  have hrhs_rew :
      ∑ x ∈ Q, ∑ i ∈ Finset.range k,
        (Height.logHeight (liftK ((actK F)^[i] x)) / (Module.finrank ℚ K : ℝ)) =
      (∑ a : Fin q, ∑ i : Fin k, Height.logHeight (liftK ((actK F)^[i.val] (xs a)))) /
        (Module.finrank ℚ K : ℝ) := by
    rw [← Finset.sum_coe_sort Q, ← Equiv.sum_comp eQ]
    simp_rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Fin.sum_univ_eq_sum_range (fun i => Height.logHeight (liftK ((actK F)^[i] (xs a)))) k).symm
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [hdouble, hrhs_rew]
  rw [div_le_iff₀ hfin_pos]
  have h1 := mul_le_mul_of_nonneg_left hmain_raw (by norm_num : (0 : ℝ) ≤ 2)
  have h2 :
      2 * (((d : ℝ) - 1) *
        ((∑ a : Fin q, ∑ i : Fin k, Height.logHeight (liftK ((actK F)^[i.val] (xs a)))) /
          (Module.finrank ℚ K : ℝ)) + Real.log (q.factorial : ℝ)) * (Module.finrank ℚ K : ℝ) =
      2 * (((d : ℝ) - 1) *
        (∑ a : Fin q, ∑ i : Fin k, Height.logHeight (liftK ((actK F)^[i.val] (xs a)))) +
        (Module.finrank ℚ K : ℝ) * Real.log (q.factorial : ℝ)) := by
    field_simp
  linarith

end CollisionBound

end Ms19SmallPointsProof
