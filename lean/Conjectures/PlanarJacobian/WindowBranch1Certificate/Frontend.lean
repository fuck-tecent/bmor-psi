import Conjectures.PlanarJacobian.WindowBranch2Certificate.Frontend

noncomputable section
open MvPolynomial

namespace B1BranchRows

def ps1 : Finset (ℕ × ℕ) :=
  ((Finset.range 11) ×ˢ (Finset.range 9)).filter fun e =>
    2 ≤ 2 * e.2 + e.1 ∧ e.2 + e.1 ≤ 10

def qs1 : Finset (ℕ × ℕ) :=
  ((Finset.range 16) ×ˢ (Finset.range 13)).filter fun e =>
    3 ≤ 2 * e.2 + e.1 ∧ e.2 + e.1 ≤ 15 ∧ 6 ≤ 3 * e.2 + 2 * e.1

def row {K : Type*} [CommRing K] (p q : ℕ → ℕ → K) (L m : ℕ) : K :=
  ∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 + f.1 = L then
    ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0

def rows {K : Type*} [CommRing K] (p q : ℕ → ℕ → K) : Prop :=
  ∀ L m, row p q L m = if L = 0 ∧ m = 2 then 1 else 0

def scale {K : Type*} [CommRing K] (v α β : K) (p : ℕ → ℕ → K) (u i : ℕ) : K :=
  v * α ^ i * β ^ u * p u i

theorem row_scale {K : Type*} [CommRing K] (p q : ℕ → ℕ → K) (ell μ α β : K) (L m : ℕ) :
    row (scale ell α β p) (scale μ α β q) L m =
      (ell * μ * α ^ (m + 1) * β ^ L) * row p q L m := by
  classical
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs with h
  · rw [← h.1, ← h.2, pow_add, pow_add]
    unfold scale
    ring
  · simp

theorem normalize {K : Type*} [Field K] [IsAlgClosed K] (p q : ℕ → ℕ → K)
    (h : rows p q) (h1 : p 0 1 ≠ 0) (h8 : p 0 8 ≠ 0) (hc : p 2 8 ≠ 0)
    (hd : q 0 12 ≠ 0) :
    ∃ p' q' : ℕ → ℕ → K, rows p' q' ∧ p' 0 1 = 1 ∧ p' 0 8 = 1 ∧ p' 2 8 = 1 ∧
      q' 0 12 ≠ 0 ∧ (∀ u i, p u i = 0 → p' u i = 0) ∧
      (∀ v j, q v j = 0 → q' v j = 0) := by
  obtain ⟨α, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p 0 1 / p 0 8) (n := 7) (by decide)
  obtain ⟨β, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p 0 8 / p 2 8) (n := 2) (by decide)
  have hα : α ≠ 0 := fun e => (div_ne_zero h1 h8) (by simpa [e] using ha.symm)
  have hβ : β ≠ 0 := fun e => (div_ne_zero h8 hc) (by simpa [e] using hb.symm)
  let l := (α ^ 8 * p 0 8)⁻¹
  let n := (l * α ^ 3)⁻¹
  have hl : l ≠ 0 := by dsimp [l]; positivity
  have hn : n ≠ 0 := by dsimp [n]; positivity
  refine ⟨scale l α β p, scale n α β q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L m
    rw [row_scale, h]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      dsimp [n]
      simp only [pow_zero, mul_one]
      field_simp
    · simp
  · simp only [scale, pow_one, pow_zero, mul_one, l]
    rw [show α ^ 8 = α ^ 7 * α by ring, ha]
    field_simp
  · simp only [scale, pow_zero, mul_one, l]
    field_simp
  · simp only [scale, l, hb]
    field_simp
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hα)) (by simp)) hd
  · intro u i hi; simp [scale, hi]
  · intro v j hj; simp [scale, hj]

def idxP (e : ℕ × ℕ) : Fin 2 →₀ ℕ := W2BranchRows.expn e.2 (2 * e.2 + e.1 - 2)
def idxQ (f : ℕ × ℕ) : Fin 2 →₀ ℕ := W2BranchRows.expn f.2 (2 * f.2 + f.1 - 3)

def packP {K : Type*} [CommRing K] (p : ℕ → ℕ → K) : MvPolynomial (Fin 2) K :=
  ∑ e ∈ ps1, monomial (idxP e) (p e.1 e.2)

def packQ {K : Type*} [CommRing K] (q : ℕ → ℕ → K) : MvPolynomial (Fin 2) K :=
  ∑ f ∈ qs1, monomial (idxQ f) (q f.1 f.2)

theorem eps1 (e) (he : e ∈ ps1) : 2 ≤ 2 * e.2 + e.1 := (Finset.mem_filter.mp he).2.1
theorem eqs1 (f) (hf : f ∈ qs1) : 3 ≤ 2 * f.2 + f.1 := (Finset.mem_filter.mp hf).2.1

theorem eulerP {K : Type*} [CommRing K] (p : ℕ → ℕ → K) (i : Fin 2) :
    X i * pderiv i (packP p) =
      ∑ e ∈ ps1, monomial (idxP e) (((idxP e i : ℕ) : K) * p e.1 e.2) := by
  simp only [packP, map_sum, Finset.mul_sum, X_mul_pderiv_monomial, smul_monomial, nsmul_eq_mul]

theorem eulerQ {K : Type*} [CommRing K] (q : ℕ → ℕ → K) (i : Fin 2) :
    X i * pderiv i (packQ q) =
      ∑ f ∈ qs1, monomial (idxQ f) (((idxQ f i : ℕ) : K) * q f.1 f.2) := by
  simp only [packQ, map_sum, Finset.mul_sum, X_mul_pderiv_monomial, smul_monomial, nsmul_eq_mul]

theorem fromJac {K : Type*} [Field K] (p q : ℕ → ℕ → K)
    (h : pderiv 0 (packP p) * pderiv 1 (packQ q) -
         pderiv 1 (packP p) * pderiv 0 (packQ q) = X 0 ^ 2) : rows p q := by
  classical
  intro L m
  have hE :
      (X 0 * pderiv 0 (packP p)) * (X 1 * pderiv 1 (packQ q)) -
        (X 1 * pderiv 1 (packP p)) * (X 0 * pderiv 0 (packQ q)) =
      monomial (W2BranchRows.expn 3 1) 1 := by
    calc
      _ = (X 0 * X 1) * (pderiv 0 (packP p) * pderiv 1 (packQ q) -
              pderiv 1 (packP p) * pderiv 0 (packQ q)) := by ring
      _ = _ := by
        rw [h, show (X 0 * X 1 * X 0 ^ 2 : MvPolynomial (Fin 2) K) = X 0 ^ 3 * X 1 ^ 1 by ring]
        simp only [X_pow_eq_monomial, W2BranchRows.expn, monomial_mul_monomial, one_mul]
  by_cases valid : 5 ≤ 2 * (m + 1) + L
  · let d := W2BranchRows.expn (m + 1) (2 * (m + 1) + L - 5)
    have select (e f) (he : e ∈ ps1) (hf : f ∈ qs1) :
        idxP e + idxQ f = d ↔ e.2 + f.2 = m + 1 ∧ e.1 + f.1 = L := by
      have a := eps1 e he
      have b := eqs1 f hf
      constructor
      · intro eq
        have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) eq
        have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) eq
        simp only [idxP, idxQ, d, Finsupp.add_apply, W2BranchRows.expn0, W2BranchRows.expn1] at h0 h1
        omega
      · intro eq
        ext i
        fin_cases i <;> simp [idxP, idxQ, d] <;> omega
    have target : W2BranchRows.expn 3 1 = d ↔ L = 0 ∧ m = 2 := by
      constructor
      · intro heq
        have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) heq
        have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) heq
        simp only [W2BranchRows.expn0, W2BranchRows.expn1, d] at h0 h1
        omega
      · rintro ⟨rfl, rfl⟩; rfl
    have hc := congrArg (fun r : MvPolynomial (Fin 2) K => r.coeff d) hE
    simp only [eulerP, eulerQ, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial, coeff_sub,
      coeff_sum, coeff_monomial, ← Finset.sum_sub_distrib, target] at hc
    rw [Finset.sum_comm] at hc
    refine Eq.trans ?_ hc
    unfold row
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro f hf
    simp only [select e f he hf]
    split_ifs
    · have ha := eps1 e he
      have hb := eqs1 f hf
      simp only [idxP, idxQ, W2BranchRows.expn0, W2BranchRows.expn1,
        Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp
  · have neq : ¬ (L = 0 ∧ m = 2) := by omega
    rw [ite_eq_right_iff.mpr (fun h => (neq h).elim)]
    unfold row
    apply Finset.sum_eq_zero
    intro e he
    apply Finset.sum_eq_zero
    intro f hf
    have a := eps1 e he
    have b := eqs1 f hf
    rw [ite_eq_right_iff.mpr (fun h => by omega)]

def Vp1 : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)]
def Vq1 : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)]

theorem fitsP1 (i j : ℕ) (hi : i < 9) (hp : W2BranchRows.pt (i, j) ∈ W2BranchRows.hull Vp1) :
    ∃ e ∈ ps1, idxP e = W2BranchRows.expn i j := by
  have l := W2BranchRows.wall Vp1 2 (-1) 2 i j (by norm_num [Vp1, List.forall_mem_cons]) hp
  have u := W2BranchRows.wall Vp1 (-1) 1 8 i j (by norm_num [Vp1, List.forall_mem_cons]) hp
  have l' : 2 * i ≤ j + 2 := by exact_mod_cast (show 2 * (i : ℚ) ≤ (j : ℚ) + 2 by linarith)
  have u' : j ≤ i + 8 := by exact_mod_cast (show (j : ℚ) ≤ (i : ℚ) + 8 by linarith)
  refine ⟨(j + 2 - 2 * i, i), ?_, ?_⟩
  · simp only [ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · dsimp [idxP]; congr 1; omega

theorem fitsQ1 (i j : ℕ) (hi : i < 13) (hp : W2BranchRows.pt (i, j) ∈ W2BranchRows.hull Vq1) :
    ∃ f ∈ qs1, idxQ f = W2BranchRows.expn i j := by
  have l := W2BranchRows.wall Vq1 2 (-1) 3 i j (by norm_num [Vq1, List.forall_mem_cons]) hp
  have u := W2BranchRows.wall Vq1 (-1) 1 12 i j (by norm_num [Vq1, List.forall_mem_cons]) hp
  have w := W2BranchRows.wall Vq1 1 (-2) 0 i j (by norm_num [Vq1, List.forall_mem_cons]) hp
  have l' : 2 * i ≤ j + 3 := by exact_mod_cast (show 2 * (i : ℚ) ≤ (j : ℚ) + 3 by linarith)
  have u' : j ≤ i + 12 := by exact_mod_cast (show (j : ℚ) ≤ (i : ℚ) + 12 by linarith)
  have w' : i ≤ 2 * j := by exact_mod_cast (show (i : ℚ) ≤ 2 * (j : ℚ) by linarith)
  refine ⟨(j + 3 - 2 * i, i), ?_, ?_⟩
  · simp only [qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · dsimp [idxQ]; congr 1; omega

def bandsP {K : Type*} [CommRing K] (F : MvPolynomial (Fin 2) K) (u i : ℕ) : K :=
  if (u, i) ∈ ps1 then F.coeff (idxP (u, i)) else 0

def bandsQ {K : Type*} [CommRing K] (F : MvPolynomial (Fin 2) K) (v j : ℕ) : K :=
  if (v, j) ∈ qs1 then F.coeff (idxQ (v, j)) else 0

theorem packP_bands {K T : Type*} [CommRing K] [Fintype T]
    (u : T → (Fin 2 →₀ ℕ)) (c : T → K)
    (hu : ∀ t, ∃ e ∈ ps1, idxP e = u t) :
    let F := ∑ t, monomial (u t) (c t)
    packP (bandsP F) = F := by
  classical
  intro F
  ext d
  rw [packP, coeff_sum]
  by_cases h : ∃ e ∈ ps1, idxP e = d
  · obtain ⟨e, he, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem e he]
    · simp [bandsP, he]
    · intro f hf hne
      rw [coeff_monomial, ite_eq_right_iff.mpr]
      intro eq
      exfalso
      apply hne
      have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) eq
      have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) eq
      simp only [idxP, W2BranchRows.expn0, W2BranchRows.expn1] at h0 h1
      have a := eps1 f hf
      have b := eps1 e he
      apply Prod.ext _ h0
      omega
  · have z (f) (hf : f ∈ ps1) : idxP f ≠ d := fun eh => h ⟨f, hf, eh⟩
    rw [Finset.sum_eq_zero (fun f hf => by simp [coeff_monomial, z f hf])]
    dsimp only [F]
    rw [coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro t _
    obtain ⟨e, he, hue⟩ := hu t
    simp [coeff_monomial, ← hue, z e he]

theorem packQ_bands {K T : Type*} [CommRing K] [Fintype T]
    (u : T → (Fin 2 →₀ ℕ)) (c : T → K)
    (hu : ∀ t, ∃ f ∈ qs1, idxQ f = u t) :
    let F := ∑ t, monomial (u t) (c t)
    packQ (bandsQ F) = F := by
  classical
  intro F
  ext d
  rw [packQ, coeff_sum]
  by_cases h : ∃ f ∈ qs1, idxQ f = d
  · obtain ⟨f, hf, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem f hf]
    · simp [bandsQ, hf]
    · intro g hg hne
      rw [coeff_monomial, ite_eq_right_iff.mpr]
      intro eq
      exfalso
      apply hne
      have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) eq
      have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) eq
      simp only [idxQ, W2BranchRows.expn0, W2BranchRows.expn1] at h0 h1
      have a := eqs1 g hg
      have b := eqs1 f hf
      apply Prod.ext _ h0
      omega
  · have z (g) (hg : g ∈ qs1) : idxQ g ≠ d := fun eh => h ⟨g, hg, eh⟩
    rw [Finset.sum_eq_zero (fun g hg => by simp [coeff_monomial, z g hg])]
    dsimp only [F]
    rw [coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro t _
    obtain ⟨f, hf, huf⟩ := hu t
    simp [coeff_monomial, ← huf, z f hf]

def terms (L m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (ps1 ×ˢ qs1).filter fun ⟨e, f⟩ =>
    e.2 + f.2 = m + 1 ∧ e.1 + f.1 = L ∧ (2 - (e.1 : ℤ)) * f.2 ≠ (3 - (f.1 : ℤ)) * e.2

def val {K : Type*} [CommRing K] (p q : ℕ → ℕ → K) (ef : (ℕ × ℕ) × (ℕ × ℕ)) : K :=
  ((((2 : K) - ef.1.1) * ef.2.2 - ((3 : K) - ef.2.1) * ef.1.2) *
    p ef.1.1 ef.1.2 * q ef.2.1 ef.2.2)

theorem row_eq_sparse {K : Type*} [CommRing K] (p q : ℕ → ℕ → K) (L m : ℕ) :
    row p q L m = ∑ ef ∈ terms L m, val p q ef := by
  classical
  unfold row terms
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : (2 - (e.1 : ℤ)) * f.2 = (3 - (f.1 : ℤ)) * e.2
  · have h' : ((2 : K) - e.1) * f.2 = ((3 : K) - f.1) * e.2 := by
      simpa using congrArg (fun z : ℤ => (z : K)) h
    simp [h, h']
  · simp [h, val]

def mate (L m : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (L - e.1, m + 1 - e.2)

def quick (L m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (ps1.filter fun e => e.1 ≤ L ∧ e.2 ≤ m + 1 ∧ mate L m e ∈ qs1 ∧
    (2 - (e.1 : ℤ)) * (mate L m e).2 ≠ (3 - ((mate L m e).1 : ℤ)) * e.2).image
    (fun e => (e, mate L m e))

theorem terms_eq_quick (L m : ℕ) : terms L m = quick L m := by
  ext ⟨e, f⟩
  simp only [terms, quick, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
  constructor
  · rintro ⟨⟨he, hf⟩, hi, hb, hn⟩
    have hm : mate L m e = f := by
      apply Prod.ext <;> dsimp [mate] <;> omega
    exact ⟨e, ⟨he, by omega, by omega, hm ▸ hf, hm ▸ hn⟩, by rw [hm]⟩
  · rintro ⟨g, ⟨hg, hb, hi, hf, hn⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨⟨hg, hf⟩, by dsimp [mate]; omega, by dsimp [mate]; omega, hn⟩

end B1BranchRows

open B1BranchRows in
theorem b1_window_frontend
    (bad : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (p q : ℕ → ℕ → K), rows p q → p 0 1 = 1 → p 0 8 = 1 → p 2 8 = 1 → q 0 12 ≠ 0 →
      (∀ u i, (u, i) ∉ ps1 → p u i = 0) → (∀ v j, (v, j) ∉ qs1 → q v j = 0) → False) :
    (by
      classical
      exact
        let eOf : ℕ × ℕ → Fin 2 →₀ ℕ := fun e =>
          Finsupp.single 0 e.1 + Finsupp.single 1 e.2
        let Vp : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)]
        let Vq : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)]
        let point : ℕ × ℕ → ℚ × ℚ := fun e => ((e.1 : ℚ), (e.2 : ℚ))
        let poly : List (ℕ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
          convexHull ℚ (point '' {e | e ∈ vertices})
        let Ep := {e : Fin 9 × Fin 17 // point (e.1.val, e.2.val) ∈ poly Vp}
        let Eq := {e : Fin 13 × Fin 25 // point (e.1.val, e.2.val) ∈ poly Vq}
        let R := MvPolynomial ((Ep ⊕ Eq) ⊕ Unit) ℚ
        let A := MvPolynomial (Fin 2) R
        let P : A := Finset.univ.sum (fun e : Ep =>
          MvPolynomial.monomial (eOf (e.val.1.val, e.val.2.val))
            (MvPolynomial.X (Sum.inl (Sum.inl e)) : R))
        let Q : A := Finset.univ.sum (fun e : Eq =>
          MvPolynomial.monomial (eOf (e.val.1.val, e.val.2.val))
            (MvPolynomial.X (Sum.inl (Sum.inr e)) : R))
        let vprod := (Vp.map (fun e => P.coeff (eOf e))).prod *
          (Vq.map (fun e => Q.coeff (eOf e))).prod
        let z : R := MvPolynomial.X (Sum.inr ())
        let J : A → A → A := fun P Q =>
          MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
            MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
        let difference := J P Q - (MvPolynomial.X (0 : Fin 2) : A) ^ 2
        let I : Ideal R := Ideal.span
          (({z * vprod - 1} : Set R) ∪
            Set.range (fun e : Fin 2 →₀ ℕ => difference.coeff e))
        (1 : R) ∈ I) := by
  classical
  intro eOf vp vq point poly Ep Eq R A P Q vprod z J difference I
  apply W2BranchRows.unitByClosedFields
  intro K _ _ _ φ hG
  have hz := hG (z * vprod - 1) (Or.inl (by simp))
  have hv : φ vprod ≠ 0 := by
    intro e
    simp [map_sub, map_mul, e] at hz
  let P' := MvPolynomial.map φ P
  let Q' := MvPolynomial.map φ Q
  let p := bandsP P'
  let q := bandsQ Q'
  have hP : packP p = P' := by
    change packP (bandsP (map φ P)) = map φ P
    simp only [P, map_sum, map_monomial]
    apply packP_bands
    intro e
    exact fitsP1 _ _ e.val.1.isLt e.property
  have hQ : packQ q = Q' := by
    change packQ (bandsQ (map φ Q)) = map φ Q
    simp only [Q, map_sum, map_monomial]
    apply packQ_bands
    intro e
    exact fitsQ1 _ _ e.val.1.isLt e.property
  have hj0 : MvPolynomial.map φ difference = 0 := by
    ext e
    rw [coeff_map]
    exact hG _ (Or.inr ⟨e, rfl⟩)
  have hrow : rows p q := by
    apply fromJac
    rw [hP, hQ]
    apply sub_eq_zero.mp
    simpa [P', Q', difference, J, pderiv_map] using hj0
  have hp1 : p 0 1 ≠ 0 := by
    have hv1 : φ (P.coeff (eOf (1, 0))) ≠ 0 := by
      intro e; apply hv; simp [vprod, vp, vq, e]
    simpa [p, bandsP, ps1, P', coeff_map, idxP, eOf, W2BranchRows.expn] using hv1
  have hp8 : p 0 8 ≠ 0 := by
    have hv1 : φ (P.coeff (eOf (8, 14))) ≠ 0 := by
      intro e; apply hv; simp [vprod, vp, vq, e]
    simpa [p, bandsP, ps1, P', coeff_map, idxP, eOf, W2BranchRows.expn] using hv1
  have hpc : p 2 8 ≠ 0 := by
    have hv1 : φ (P.coeff (eOf (8, 16))) ≠ 0 := by
      intro e; apply hv; simp [vprod, vp, vq, e]
    simpa [p, bandsP, ps1, P', coeff_map, idxP, eOf, W2BranchRows.expn] using hv1
  have hd : q 0 12 ≠ 0 := by
    have hv1 : φ (Q.coeff (eOf (12, 21))) ≠ 0 := by
      intro e; apply hv; simp [vprod, vp, vq, e]
    simpa [q, bandsQ, qs1, Q', coeff_map, idxQ, eOf, W2BranchRows.expn] using hv1
  obtain ⟨p', q', hr, h1, h8, hc, h12, zp, zq⟩ := normalize p q hrow hp1 hp8 hpc hd
  refine bad K p' q' hr h1 h8 hc h12 ?_ ?_
  · intro u i hb
    apply zp
    simp [p, bandsP, hb]
  · intro v j hb
    apply zq
    simp [q, bandsQ, hb]
