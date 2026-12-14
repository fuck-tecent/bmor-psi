import Mathlib

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

open MvPolynomial

abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k

def J {k : Type*} [CommRing k] (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

def Inv {k : Type*} [CommSemiring k] (F : Fin 2 → A k) : Prop :=
  ∃ G : Fin 2 → A k,
    (fun i => bind₁ F (G i)) = X ∧
    (fun i => bind₁ G (F i)) = X

def mkIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] lemma mkIdx_zero (a b : ℕ) : mkIdx a b 0 = a := by simp [mkIdx]
@[simp] lemma mkIdx_one (a b : ℕ) : mkIdx a b 1 = b := by simp [mkIdx]

lemma finsupp_eq_mkIdx (e : Fin 2 →₀ ℕ) : e = mkIdx (e 0) (e 1) := by
  ext i; fin_cases i <;> simp [mkIdx]

def evalY0 {k : Type*} [CommRing k] : A k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![Polynomial.X, 0]

lemma evalY0_X0 {k : Type*} [CommRing k] : evalY0 (X (0 : Fin 2) : A k) = Polynomial.X := by
  simp [evalY0]

lemma evalY0_X1 {k : Type*} [CommRing k] : evalY0 (X (1 : Fin 2) : A k) = 0 := by
  simp [evalY0]

lemma evalY0_C {k : Type*} [CommRing k] (c : k) : evalY0 (C c : A k) = Polynomial.C c := by
  simp [evalY0]

lemma evalY0_coeff {k : Type*} [CommRing k] (P : A k) (i : ℕ) :
    (evalY0 P).coeff i = P.coeff (mkIdx i 0) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : monomial e c = C c * X 0 ^ (e 0) * X 1 ^ (e 1) := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial,
        mul_one, mul_one, ← mkIdx, ← finsupp_eq_mkIdx]
    conv_lhs => rw [hmon]
    rw [map_mul, map_mul, map_pow, map_pow, evalY0_C, evalY0_X0, evalY0_X1]
    by_cases h1 : e 1 = 0
    · rw [h1, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, coeff_monomial]
      by_cases h0 : e 0 = i
      · have he : e = mkIdx i 0 := by rw [finsupp_eq_mkIdx e, h0, h1]
        simp [he]
      · have he : e ≠ mkIdx i 0 := fun h => h0 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h)
        simp [he, Ne.symm h0]
    · rw [zero_pow h1, mul_zero, Polynomial.coeff_zero, coeff_monomial]
      have he : e ≠ mkIdx i 0 := fun h => h1 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h)
      simp [he]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    simp

lemma evalY0_pderiv0 {k : Type*} [CommRing k] (P : A k) :
    evalY0 (pderiv 0 P) = (evalY0 P).derivative := by
  ext i
  rw [evalY0_coeff, Polynomial.coeff_derivative, evalY0_coeff, coeff_pderiv]
  have h : mkIdx i 0 + Finsupp.single 0 1 = mkIdx (i + 1) 0 := by
    ext j; fin_cases j <;> simp [mkIdx]
  rw [h, mkIdx_zero]

lemma evalY0_pderiv1_coeff {k : Type*} [CommRing k] (P : A k) (i : ℕ) :
    (evalY0 (pderiv 1 P)).coeff i = P.coeff (mkIdx i 1) := by
  rw [evalY0_coeff, coeff_pderiv]
  have h : mkIdx i 0 + Finsupp.single 1 1 = mkIdx i 1 := by
    ext j; fin_cases j <;> simp [mkIdx]
  rw [h, mkIdx_one]
  simp

lemma coeff_eq_zero_of_pderiv_eq_zero {k : Type*} [Field k] [CharZero k]
    {P : A k} (h0 : pderiv 0 P = 0) (h1 : pderiv 1 P = 0) :
    P = C (P.coeff 0) := by
  ext e
  by_cases he : e = 0
  · simp [he]
  · rw [coeff_C, ite_eq_right (Ne.symm he)]
    have hne : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact he (by ext i; fin_cases i <;> simp [h.1, h.2])
    rcases hne with h | h
    · have hsub : (e - Finsupp.single 0 1) + Finsupp.single 0 1 = e := by
        ext i; fin_cases i <;> simp; omega
      have hc := coeff_pderiv (i := 0) P (e - Finsupp.single 0 1)
      rw [h0, hsub] at hc
      have hc0 : (0 : A k).coeff (e - Finsupp.single 0 1) = 0 := rfl
      rw [hc0] at hc
      have hnz : (((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact (mul_eq_zero.mp hc.symm).resolve_right hnz
    · have hsub : (e - Finsupp.single 1 1) + Finsupp.single 1 1 = e := by
        ext i; fin_cases i <;> simp; omega
      have hc := coeff_pderiv (i := 1) P (e - Finsupp.single 1 1)
      rw [h1, hsub] at hc
      have hc0 : (0 : A k).coeff (e - Finsupp.single 1 1) = 0 := rfl
      rw [hc0] at hc
      have hnz : (((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℕ) : k) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact (mul_eq_zero.mp hc.symm).resolve_right hnz

private lemma unit_of_dvd_pderiv {k : Type*} [Field k] [CharZero k]
    (p : A k) (hp : p ≠ 0) (hd : ∀ i, p ∣ pderiv i p) : IsUnit p := by
  classical
  have hz (i : Fin 2) : pderiv i p = 0 := by
    by_contra hn
    have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s i < degreeOf i p := by
      rw [mem_support_iff, coeff_pderiv] at hs
      have hm := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hs))
      simpa using hm
    obtain ⟨s, hs⟩ := support_nonempty.mpr hn
    have hl := (degreeOf_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb
    obtain ⟨r, hr⟩ := hd i
    have hrn : r ≠ 0 := fun h => hn (by simp [hr, h])
    rw [hr, degreeOf_mul_eq hp hrn] at hl
    omega
  have he : p = C (p.coeff 0) := coeff_eq_zero_of_pderiv_eq_zero (hz 0) (hz 1)
  have hc : p.coeff 0 ≠ 0 := fun h => hp (by simpa [h] using he)
  exact he ▸ (isUnit_iff_ne_zero.mpr hc).map C

private lemma associated_of_pderiv_eq {k : Type*} [Field k] [CharZero k]
    (P Q : A k) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : ∀ i, Q * pderiv i P = P * pderiv i Q) : Associated P Q := by
  classical
  let _ := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid (A k)))
  obtain ⟨p, q, hp, hq, hu⟩ := extract_gcd P Q
  let g := GCDMonoid.gcd P Q
  change P = g * p at hp
  change Q = g * q at hq
  have hg : g ≠ 0 := fun hz => hP (by simp [hp, hz])
  have hp0 : p ≠ 0 := fun hz => hP (by simp [hp, hz])
  have hq0 : q ≠ 0 := fun hz => hQ (by simp [hq, hz])
  have hc : IsRelPrime p q := fun _ ha hb => isUnit_of_dvd_unit (dvd_gcd ha hb) hu
  have he (i : Fin 2) : q * pderiv i p = p * pderiv i q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    have hv := h i
    rw [hp, hq, pderiv_mul, pderiv_mul] at hv
    linear_combination hv
  have up := unit_of_dvd_pderiv p hp0 (fun i => hc.dvd_of_dvd_mul_left (he i ▸ dvd_mul_right p _))
  have uq := unit_of_dvd_pderiv q hq0 (fun i => hc.symm.dvd_of_dvd_mul_left ((he i).symm ▸ dvd_mul_right q _))
  rw [hp, hq]
  exact Associated.mul_left g ((associated_one_iff_isUnit.mpr up).trans (associated_one_iff_isUnit.mpr uq).symm)

/-! ### Signed weight `wt a b e = a * e 0 - b * e 1` and leading component -/

def wt (a b : ℕ) (e : Fin 2 →₀ ℕ) : ℤ :=
  (a : ℤ) * (e 0 : ℤ) - (b : ℤ) * (e 1 : ℤ)

lemma wt_add (a b : ℕ) (e f : Fin 2 →₀ ℕ) : wt a b (e + f) = wt a b e + wt a b f := by
  simp [wt]; ring

lemma wt_single0 (a b : ℕ) : wt a b (Finsupp.single 0 1) = a := by simp [wt]
lemma wt_single1 (a b : ℕ) : wt a b (Finsupp.single 1 1) = -b := by simp [wt]

def wdeg {k : Type*} [CommRing k] (a b : ℕ) (P : A k) : ℤ :=
  if h : P.support.Nonempty then P.support.sup' h (wt a b) else 0

lemma wt_le_wdeg {k : Type*} [CommRing k] {a b : ℕ} {P : A k} {e : Fin 2 →₀ ℕ}
    (he : e ∈ P.support) : wt a b e ≤ wdeg a b P := by
  have hne : P.support.Nonempty := ⟨e, he⟩
  rw [wdeg, dite_eq_left hne]
  exact Finset.le_sup' (wt a b) he

lemma exists_mem_support_wt_eq_wdeg {k : Type*} [CommRing k] {a b : ℕ} {P : A k}
    (hP : P ≠ 0) : ∃ e ∈ P.support, wt a b e = wdeg a b P := by
  have hne : P.support.Nonempty := support_nonempty.mpr hP
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' hne (wt a b)
  exact ⟨e, he, by rw [wdeg, dite_eq_left hne, hmax]⟩

lemma wdeg_eq_of_bounds {k : Type*} [CommRing k] {a b : ℕ} {P : A k} {d : ℤ}
    (hup : ∀ e ∈ P.support, wt a b e ≤ d) (hlo : ∃ e ∈ P.support, wt a b e = d) :
    wdeg a b P = d := by
  obtain ⟨e, he, hed⟩ := hlo
  have hne : P.support.Nonempty := ⟨e, he⟩
  rw [wdeg, dite_eq_left hne]
  apply le_antisymm
  · exact Finset.sup'_le hne _ hup
  · rw [← hed]; exact Finset.le_sup' (wt a b) he

def wtop {k : Type*} [CommRing k] (a b : ℕ) (P : A k) : A k :=
  ∑ e ∈ P.support.filter (fun e => wt a b e = wdeg a b P), monomial e (P.coeff e)

lemma wtop_coeff {k : Type*} [CommRing k] (a b : ℕ) (P : A k) (e : Fin 2 →₀ ℕ) :
    (wtop a b P).coeff e = if wt a b e = wdeg a b P then P.coeff e else 0 := by
  classical
  unfold wtop
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hw : wt a b e = wdeg a b P
  · rw [ite_eq_left hw]
    by_cases hm : e ∈ P.support
    · have hmem : e ∈ P.support.filter (fun f => wt a b f = wdeg a b P) :=
        Finset.mem_filter.mpr ⟨hm, hw⟩
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hmem h
    · rw [notMem_support_iff.mp hm]
      apply Finset.sum_eq_zero
      intro f hf
      have hne : f ≠ e := fun h => hm (h ▸ (Finset.mem_filter.mp hf).1)
      simp [hne]
  · rw [ite_eq_right hw]
    apply Finset.sum_eq_zero
    intro f hf
    have hne : f ≠ e := fun h => hw (h ▸ (Finset.mem_filter.mp hf).2)
    simp [hne]

lemma wtop_support_subset {k : Type*} [CommRing k] (a b : ℕ) (P : A k) :
    (wtop a b P).support ⊆ P.support := by
  intro e he
  rw [mem_support_iff, wtop_coeff] at he
  split_ifs at he
  · exact mem_support_iff.mpr he
  · exact absurd rfl he

lemma mem_wtop_support_iff {k : Type*} [CommRing k] (a b : ℕ) (P : A k) (e : Fin 2 →₀ ℕ) :
    e ∈ (wtop a b P).support ↔ e ∈ P.support ∧ wt a b e = wdeg a b P := by
  rw [mem_support_iff, wtop_coeff, mem_support_iff]
  split_ifs with h <;> simp [h]

lemma wtop_ne_zero {k : Type*} [CommRing k] {a b : ℕ} {P : A k} (hP : P ≠ 0) :
    wtop a b P ≠ 0 := by
  obtain ⟨e, he, hw⟩ := exists_mem_support_wt_eq_wdeg (a := a) (b := b) hP
  intro h0
  have := (mem_wtop_support_iff a b P e).mpr ⟨he, hw⟩
  simp [h0] at this

lemma wt_pderiv0_le {k : Type*} [CommRing k] {a b : ℕ} {P : A k} {e : Fin 2 →₀ ℕ}
    (he : e ∈ (pderiv 0 P).support) : wt a b e ≤ wdeg a b P - a := by
  rw [mem_support_iff, coeff_pderiv] at he
  have h1 : e + Finsupp.single 0 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul he)
  have h2 := wt_le_wdeg (a := a) (b := b) h1
  rw [wt_add, wt_single0] at h2
  linarith

lemma wt_pderiv1_le {k : Type*} [CommRing k] {a b : ℕ} {P : A k} {e : Fin 2 →₀ ℕ}
    (he : e ∈ (pderiv 1 P).support) : wt a b e ≤ wdeg a b P + b := by
  rw [mem_support_iff, coeff_pderiv] at he
  have h1 : e + Finsupp.single 1 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul he)
  have h2 := wt_le_wdeg (a := a) (b := b) h1
  rw [wt_add, wt_single1] at h2
  linarith

lemma coeff_pderiv0_mul_pderiv1_top {k : Type*} [CommRing k] (a b : ℕ) (P Q : A k)
    (e : Fin 2 →₀ ℕ) (he : wt a b e = wdeg a b P + wdeg a b Q - a + b) :
    (pderiv 0 P * pderiv 1 Q).coeff e =
      (pderiv 0 (wtop a b P) * pderiv 1 (wtop a b Q)).coeff e := by
  classical
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨u, v⟩ huv
  have hadd : u + v = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  have hwt : wt a b u + wt a b v = wdeg a b P + wdeg a b Q - a + b := by
    rw [← wt_add, hadd, he]
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, wtop_coeff, wtop_coeff]
  by_cases hu : wt a b (u + Finsupp.single 0 1) = wdeg a b P
  · by_cases hv : wt a b (v + Finsupp.single 1 1) = wdeg a b Q
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceIte, zero_mul, mul_zero]
      by_cases hQ : Q.coeff (v + Finsupp.single 1 1) = 0
      · simp [hQ]
      · exfalso
        have hle := wt_le_wdeg (a := a) (b := b) (mem_support_iff.mpr hQ)
        rw [wt_add, wt_single0] at hu
        rw [wt_add, wt_single1] at hle hv
        omega
  · simp only [hu, ↓reduceIte, zero_mul]
    by_cases hP : P.coeff (u + Finsupp.single 0 1) = 0
    · simp [hP]
    · by_cases hQ : Q.coeff (v + Finsupp.single 1 1) = 0
      · simp [hQ]
      · exfalso
        have hleP := wt_le_wdeg (a := a) (b := b) (mem_support_iff.mpr hP)
        have hleQ := wt_le_wdeg (a := a) (b := b) (mem_support_iff.mpr hQ)
        rw [wt_add, wt_single0] at hleP hu
        rw [wt_add, wt_single1] at hleQ
        omega

lemma coeff_J_wtop_eq {k : Type*} [CommRing k] (a b : ℕ) (P Q : A k) (e : Fin 2 →₀ ℕ) :
    (J (wtop a b P) (wtop a b Q)).coeff e =
      if wt a b e = wdeg a b P + wdeg a b Q - a + b then (J P Q).coeff e else 0 := by
  classical
  split_ifs with he
  · unfold J
    rw [coeff_sub, coeff_sub,
      mul_comm (pderiv 1 P) (pderiv 0 Q),
      mul_comm (pderiv 1 (wtop a b P)) (pderiv 0 (wtop a b Q)),
      coeff_pderiv0_mul_pderiv1_top a b P Q e he,
      coeff_pderiv0_mul_pderiv1_top a b Q P e (by linarith)]
  · unfold J
    rw [coeff_sub]
    have hterm : ∀ (R S : A k) (dR dS : ℤ),
        (∀ u ∈ R.support, wt a b u = dR) → (∀ v ∈ S.support, wt a b v = dS) →
        wt a b e ≠ dR + dS - a + b → (pderiv 0 R * pderiv 1 S).coeff e = 0 := by
      intro R S dR dS hR hS hne
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      have hadd : u + v = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      by_cases hu : (pderiv 0 R).coeff u = 0
      · simp [hu]
      · by_cases hv : (pderiv 1 S).coeff v = 0
        · simp [hv]
        · exfalso
          rw [coeff_pderiv] at hu hv
          have hu' := hR _ (mem_support_iff.mpr (left_ne_zero_of_mul hu))
          have hv' := hS _ (mem_support_iff.mpr (left_ne_zero_of_mul hv))
          rw [wt_add, wt_single0] at hu'
          rw [wt_add, wt_single1] at hv'
          apply hne
          rw [← hadd, wt_add]
          omega
    have hPtop : ∀ u ∈ (wtop a b P).support, wt a b u = wdeg a b P :=
      fun u hu => ((mem_wtop_support_iff a b P u).mp hu).2
    have hQtop : ∀ v ∈ (wtop a b Q).support, wt a b v = wdeg a b Q :=
      fun v hv => ((mem_wtop_support_iff a b Q v).mp hv).2
    rw [mul_comm (pderiv 1 (wtop a b P)) (pderiv 0 (wtop a b Q)),
      hterm _ _ _ _ hPtop hQtop he, hterm _ _ _ _ hQtop hPtop (by omega), sub_self]

lemma J_wtop_of_J_eq_C {k : Type*} [CommRing k] (a b : ℕ) (P Q : A k) (c : k)
    (hJ : J P Q = C c) :
    J (wtop a b P) (wtop a b Q) =
      if wdeg a b P + wdeg a b Q - a + b = 0 then C c else 0 := by
  ext e
  rw [coeff_J_wtop_eq, hJ]
  split_ifs with h1 h2
  · rfl
  · rw [coeff_C]
    by_cases he0 : e = 0
    · exfalso; subst he0; simp [wt] at h1; omega
    · simp [Ne.symm he0]
  · rw [coeff_C]
    by_cases he0 : e = 0
    · exfalso; subst he0; simp [wt] at h1; omega
    · simp [Ne.symm he0]
  · simp

lemma weighted_euler {k : Type*} [CommRing k] {a b : ℕ} {d : ℤ} {F : A k}
    (hF : ∀ e ∈ F.support, wt a b e = d) :
    C (a : k) * X 0 * pderiv 0 F - C (b : k) * X 1 * pderiv 1 F = C (d : k) * F := by
  ext e
  rw [mul_assoc (C (a : k)), mul_assoc (C (b : k)),
    coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  have h0 : (X (0 : Fin 2) * pderiv 0 F).coeff e = (e 0 : k) * F.coeff e := by
    rw [mul_comm, coeff_mul_X']
    split_ifs with h
    · rw [coeff_pderiv]
      have hne0 : e 0 ≠ 0 := Finsupp.mem_support_iff.mp h
      have hsub : e - Finsupp.single 0 1 + Finsupp.single 0 1 = e := by
        ext i; fin_cases i <;> simp; omega
      have he0 : ((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 : ℕ) + 1 = e 0 := by
        simp; omega
      have hcast0 : (((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1 = (e 0 : k) := by
        calc (((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1
            = (((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 + 1 : ℕ) : k) := by push_cast; rfl
          _ = (e 0 : k) := congrArg Nat.cast he0
      rw [hsub, hcast0, mul_comm]
    · have he0 : e 0 = 0 := Finsupp.notMem_support_iff.mp h
      simp [he0]
  have h1 : (X (1 : Fin 2) * pderiv 1 F).coeff e = (e 1 : k) * F.coeff e := by
    rw [mul_comm, coeff_mul_X']
    split_ifs with h
    · rw [coeff_pderiv]
      have hne1 : e 1 ≠ 0 := Finsupp.mem_support_iff.mp h
      have hsub : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := by
        ext i; fin_cases i <;> simp; omega
      have he1 : ((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℕ) + 1 = e 1 := by
        simp; omega
      have hcast1 : (((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℕ) : k) + 1 = (e 1 : k) := by
        calc (((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℕ) : k) + 1
            = (((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 + 1 : ℕ) : k) := by push_cast; rfl
          _ = (e 1 : k) := congrArg Nat.cast he1
      rw [hsub, hcast1, mul_comm]
    · have he1 : e 1 = 0 := Finsupp.notMem_support_iff.mp h
      simp [he1]
  rw [h0, h1]
  by_cases hm : e ∈ F.support
  · have hw := hF e hm
    have hcast : ((a : k) * (e 0 : k) - (b : k) * (e 1 : k)) = (d : k) := by
      have := congrArg (Int.cast (R := k)) hw
      simpa [wt] using this
    calc (a : k) * ((e 0 : k) * F.coeff e) - (b : k) * ((e 1 : k) * F.coeff e)
        = ((a : k) * (e 0 : k) - (b : k) * (e 1 : k)) * F.coeff e := by ring
      _ = (d : k) * F.coeff e := by rw [hcast]
  · simp [notMem_support_iff.mp hm]

/-! ### Main Axis Rigidity Theorem -/

private lemma axis_rigidity_case1 {k : Type*} [Field k] [CharZero k]
    (P Q : A k) (c : k) (hc : c ≠ 0)
    (hJ : J P Q = C c) (hP0 : evalY0 P = Polynomial.X)
    (hPcoeff0 : ∀ i, P.coeff (mkIdx i 0) = if i = 1 then 1 else 0)
    (hQcoeff0 : ∀ i, Q.coeff (mkIdx i 0) = 0)
    (hP10 : mkIdx 1 0 ∈ P.support) (hQ_ne : Q ≠ 0)
    (hdegP : ∀ e ∈ P.support, e 0 ≤ 1) : Inv ![P, Q] := by
  classical
  have hdegQ : ∀ e ∈ Q.support, e 0 = 0 := by
    by_contra hex
    push Not at hex
    obtain ⟨eQ, heQ, heQpos⟩ := hex
    let M : ℕ := Q.totalDegree + 2
    have hM : 0 < M := by omega
    have hP_wdeg : wdeg M 1 P = M := by
      apply wdeg_eq_of_bounds
      · intro e he
        have h0 : e 0 ≤ 1 := hdegP e he
        have h0z : (e 0 : ℤ) ≤ 1 := by exact_mod_cast h0
        have h1z : (0 : ℤ) ≤ (e 1 : ℤ) := by positivity
        simp only [wt]; nlinarith
      · exact ⟨mkIdx 1 0, hP10, by simp [wt]⟩
    have hP_top : wtop M 1 P = X 0 := by
      ext e
      rw [wtop_coeff, hP_wdeg, coeff_X]
      by_cases he : e = Finsupp.single 0 1
      · have hmk : Finsupp.single (0 : Fin 2) 1 = mkIdx 1 0 := by
          ext i; fin_cases i <;> simp [mkIdx]
        rw [he, hmk]; simp [wt, hPcoeff0 1]
      · rw [ite_eq_right (Ne.symm he)]
        split_ifs with hw
        · by_cases hm : e ∈ P.support
          · exfalso
            have h0 : e 0 ≤ 1 := hdegP e hm
            have hle : (M : ℤ) * (e 0 : ℤ) - (e 1 : ℤ) = M := by simpa [wt] using hw
            have hcase : e 0 = 0 ∨ e 0 = 1 := by omega
            rcases hcase with h00 | h01
            · simp [h00] at hle
            · have he1 : e 1 = 0 := by simp [h01] at hle; exact hle
              apply he
              ext i; fin_cases i <;> simp [h01, he1]
          · exact notMem_support_iff.mp hm
        · rfl
    have hQ_wdeg : 2 ≤ wdeg M 1 Q := by
      have hle := wt_le_wdeg (a := M) (b := 1) heQ
      have h1 : eQ 1 ≤ Q.totalDegree := by
        have := MvPolynomial.le_totalDegree heQ
        have hsum : eQ 0 + eQ 1 = eQ.sum (fun _ n => n) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        omega
      simp only [wt, Nat.cast_one, one_mul] at hle
      have h0z : (1 : ℤ) ≤ (eQ 0 : ℤ) := by omega
      have h1z : (eQ 1 : ℤ) ≤ (Q.totalDegree : ℤ) := by exact_mod_cast h1
      have hMz : (M : ℤ) = (Q.totalDegree : ℤ) + 2 := by exact_mod_cast (rfl : M = Q.totalDegree + 2)
      nlinarith
    have hsum_pos : wdeg M 1 P + wdeg M 1 Q - M + 1 ≠ 0 := by omega
    have hJt := J_wtop_of_J_eq_C M 1 P Q c hJ
    push_cast at hJt
    rw [ite_eq_right hsum_pos, hP_top] at hJt
    have hp1 : pderiv 1 (wtop M 1 Q) = 0 := by
      unfold J at hJt
      rw [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), one_mul, zero_mul, sub_zero] at hJt
      exact hJt
    obtain ⟨e, he⟩ := support_nonempty.mpr (wtop_ne_zero (a := M) (b := 1) hQ_ne)
    have heQ' : e ∈ Q.support := wtop_support_subset M 1 Q he
    have he1_zero : e 1 = 0 := by
      by_contra h1
      have hsub : (e - Finsupp.single 1 1) + Finsupp.single 1 1 = e := by
        ext i; fin_cases i <;> simp; omega
      have hc0 := coeff_pderiv (i := 1) (wtop M 1 Q) (e - Finsupp.single 1 1)
      rw [hp1, hsub] at hc0
      have hz0 : (0 : A k).coeff (e - Finsupp.single 1 1) = 0 := rfl
      rw [hz0] at hc0
      have hnz : (((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℕ) : k) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact (mem_support_iff.mp he) ((mul_eq_zero.mp hc0.symm).resolve_right hnz)
    have : Q.coeff e = 0 := by
      rw [finsupp_eq_mkIdx e, he1_zero]; exact hQcoeff0 (e 0)
    exact (mem_support_iff.mp heQ') this
  have hp0Q : pderiv 0 Q = 0 := by
    ext e
    rw [coeff_pderiv]
    have hz0 : (0 : A k).coeff e = 0 := rfl
    rw [hz0]
    by_cases hm : e + Finsupp.single 0 1 ∈ Q.support
    · exfalso; have := hdegQ _ hm; simp at this
    · rw [notMem_support_iff.mp hm, zero_mul]
  have hprod : pderiv 0 P * pderiv 1 Q = C c := by
    have := hJ; unfold J at this; rw [hp0Q, mul_zero, sub_zero] at this; exact this
  have hp0P_unit : IsUnit (pderiv 0 P) := isUnit_iff_exists_inv.mpr ⟨C c⁻¹ * pderiv 1 Q, by
    rw [mul_left_comm, hprod, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩
  have hP_form : pderiv 0 P = 1 := by
    obtain ⟨_, hunil⟩ := MvPolynomial.isUnit_iff.mp hp0P_unit
    have hP_const : pderiv 0 P = C ((pderiv 0 P).coeff 0) := by
      ext e
      by_cases he : e = 0
      · simp [he]
      · rw [coeff_C, ite_eq_right (Ne.symm he)]
        exact (hunil e he).eq_zero
    have h1 : evalY0 (pderiv 0 P) = 1 := by rw [evalY0_pderiv0, hP0, Polynomial.derivative_X]
    rw [hP_const, evalY0_C] at h1
    have hu1 : (pderiv 0 P).coeff 0 = 1 := by
      have := congrArg (fun p : Polynomial k => p.coeff 0) h1
      simpa using this
    rw [hP_const, hu1, map_one]
  have hQ_form : Q = C c * X 1 := by
    have hp1Q : pderiv 1 Q = C c := by rw [hP_form, one_mul] at hprod; exact hprod
    have hQdiff0 : pderiv 0 (Q - C c * X 1) = 0 := by
      rw [map_sub, hp0Q, pderiv_C_mul, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_self]
    have hQdiff1 : pderiv 1 (Q - C c * X 1) = 0 := by
      rw [map_sub, hp1Q, pderiv_C_mul, pderiv_X_self, mul_one, sub_self]
    have hconst := coeff_eq_zero_of_pderiv_eq_zero hQdiff0 hQdiff1
    have hc0 : (Q - C c * X 1).coeff 0 = 0 := by
      rw [coeff_sub, coeff_C_mul, coeff_X]
      have h00 : (0 : Fin 2 →₀ ℕ) = mkIdx 0 0 := by ext i; fin_cases i <;> simp [mkIdx]
      have hne : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      rw [ite_eq_right hne, mul_zero, sub_zero, h00, hQcoeff0 0]
    rw [hc0, map_zero] at hconst
    exact sub_eq_zero.mp hconst
  have hR0 : pderiv 0 (P - X 0) = 0 := by
    rw [map_sub, hP_form, pderiv_X_self, sub_self]
  let R : Polynomial k := eval₂Hom Polynomial.C ![0, Polynomial.X] (P - X 0)
  have hP_eq : P = X 0 + Polynomial.aeval (X (1 : Fin 2) : A k) R := by
    have hsub : P - X 0 = Polynomial.aeval (X (1 : Fin 2) : A k) R := by
      have hdeg0 : ∀ e ∈ (P - X 0).support, e 0 = 0 := by
        intro e he
        by_contra h0
        have hsub' : (e - Finsupp.single 0 1) + Finsupp.single 0 1 = e := by
          ext i; fin_cases i <;> simp; omega
        have hc0 := coeff_pderiv (i := 0) (P - X 0) (e - Finsupp.single 0 1)
        rw [hR0, hsub'] at hc0
        have hz0 : (0 : A k).coeff (e - Finsupp.single 0 1) = 0 := rfl
        rw [hz0] at hc0
        have hnz : (((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 : ℕ) : k) + 1 ≠ 0 := by
          rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        exact (mem_support_iff.mp he) ((mul_eq_zero.mp hc0.symm).resolve_right hnz)
      have hgen : ∀ S : A k, (∀ e ∈ S.support, e 0 = 0) →
          S = Polynomial.aeval (X (1 : Fin 2) : A k) (eval₂Hom Polynomial.C ![0, Polynomial.X] S) := by
        intro S hS
        rw [S.as_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro e he
        have h0 := hS e he
        have he_eq : e = Finsupp.single 1 (e 1) := by
          ext i; fin_cases i <;> simp [h0]
        have hm : monomial e (S.coeff e) = C (S.coeff e) * X 1 ^ (e 1) := by
          rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
          exact congrArg (fun f => monomial f (S.coeff e)) he_eq
        rw [hm, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
        simp [Polynomial.aeval_C, Polynomial.aeval_X]
      exact hgen (P - X 0) hdeg0
    linear_combination hsub
  have hbind_aeval : ∀ (G : Fin 2 → A k) (f : A k) (S : Polynomial k),
      bind₁ G (Polynomial.aeval f S) = Polynomial.aeval (bind₁ G f) S := by
    intro G f S
    induction S using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial, algebraMap_eq]
  refine ⟨![X 0 - Polynomial.aeval (C c⁻¹ * X 1) R, C c⁻¹ * X 1], ?_, ?_⟩
  · funext i
    fin_cases i
    · change bind₁ ![P, Q] (X 0 - Polynomial.aeval (C c⁻¹ * X 1) R) = X 0
      rw [map_sub, bind₁_X_right, hbind_aeval, map_mul, bind₁_C_right, bind₁_X_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hQ_form, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, hP_eq]
      rw [add_sub_cancel_right]
    · change bind₁ ![P, Q] (C c⁻¹ * X 1) = X 1
      rw [map_mul, bind₁_C_right, bind₁_X_right]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hQ_form, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  · funext i
    fin_cases i
    · change bind₁ ![X 0 - Polynomial.aeval (C c⁻¹ * X 1) R, C c⁻¹ * X 1] P = X 0
      rw [hP_eq, map_add, bind₁_X_right, hbind_aeval, bind₁_X_right]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]
    · change bind₁ ![X 0 - Polynomial.aeval (C c⁻¹ * X 1) R, C c⁻¹ * X 1] Q = X 1
      rw [hQ_form, map_mul, bind₁_C_right, bind₁_X_right]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

private lemma axis_rigidity_subcase_A {k : Type*} [Field k] [CharZero k]
    (a₀ b₀ : ℕ) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀)
    (P₀ Q₀ : A k) (c : k) (eStar : Fin 2 →₀ ℕ)
    (heStar_top : eStar ∈ P₀.support) (heStar_x : 2 ≤ eStar 0)
    (hQ₀_ne : Q₀ ≠ 0)
    (hP₀_wt : ∀ e ∈ P₀.support, wt a₀ b₀ e = a₀)
    (hQ₀_wt : ∀ e ∈ Q₀.support, wt a₀ b₀ e = -(b₀ : ℤ))
    (hJ0 : J P₀ Q₀ = C c) : False := by
  classical
  obtain ⟨eM, heM, heM_max⟩ := Finset.exists_max_image P₀.support (fun e => e 0) ⟨eStar, heStar_top⟩
  obtain ⟨fM, hfM, hfM_max⟩ := Finset.exists_max_image Q₀.support (fun e => e 0) (support_nonempty.mpr hQ₀_ne)
  have heM_x : 2 ≤ eM 0 := le_trans heStar_x (heM_max eStar heStar_top)
  have heM_wt := hP₀_wt eM heM
  have hfM_wt := hQ₀_wt fM hfM
  have heM_y : 1 ≤ eM 1 := by
    by_contra h
    have hy0 : eM 1 = 0 := by omega
    simp [wt, hy0] at heM_wt
    nlinarith
  have hfM_y : 1 ≤ fM 1 := by
    by_contra h
    have hy0 : fM 1 = 0 := by omega
    simp [wt, hy0] at hfM_wt
    nlinarith
  let target : Fin 2 →₀ ℕ := mkIdx (eM 0 + fM 0 - 1) (eM 1 + fM 1 - 1)
  have htarget_ne0 : target ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [target] at this; omega
  have hcoeff_rhs : (J P₀ Q₀).coeff target = 0 := by
    rw [hJ0, coeff_C, ite_eq_right (Ne.symm htarget_ne0)]
  have hterm0 : (pderiv 0 P₀ * pderiv 1 Q₀).coeff target =
      (eM 0 : k) * P₀.coeff eM * ((fM 1 : k) * Q₀.coeff fM) := by
    rw [coeff_mul]
    let u0 : Fin 2 →₀ ℕ := mkIdx (eM 0 - 1) (eM 1)
    let v0 : Fin 2 →₀ ℕ := mkIdx (fM 0) (fM 1 - 1)
    have hmem0 : (u0, v0) ∈ Finset.HasAntidiagonal.antidiagonal target := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i; fin_cases i <;> simp [u0, v0, target] <;> omega
    rw [Finset.sum_eq_single (u0, v0)]
    · rw [coeff_pderiv, coeff_pderiv]
      have hu1 : u0 + Finsupp.single 0 1 = eM := by
        ext i; fin_cases i <;> simp [u0]; omega
      have hv1 : v0 + Finsupp.single 1 1 = fM := by
        ext i; fin_cases i <;> simp [v0]; omega
      rw [hu1, hv1]
      have h1 : (u0 0 : k) + 1 = (eM 0 : k) := by
        exact_mod_cast (show u0 0 + 1 = eM 0 by simp [u0]; omega)
      have h2 : (v0 1 : k) + 1 = (fM 1 : k) := by
        exact_mod_cast (show v0 1 + 1 = fM 1 by simp [v0]; omega)
      rw [h1, h2]; ring
    · rintro ⟨u, v⟩ huv hne
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [coeff_pderiv, coeff_pderiv]
      by_cases hu : P₀.coeff (u + Finsupp.single 0 1) = 0
      · simp [hu]
      · by_cases hv : Q₀.coeff (v + Finsupp.single 1 1) = 0
        · simp [hv]
        · exfalso
          have huS : u + Finsupp.single 0 1 ∈ P₀.support := mem_support_iff.mpr hu
          have hvS : v + Finsupp.single 1 1 ∈ Q₀.support := mem_support_iff.mpr hv
          have hux := heM_max _ huS
          have hvx := hfM_max _ hvS
          have hsum0 : (u + v) 0 = target 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd
          simp only [Finsupp.add_apply, target, mkIdx_zero, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hux hvx hsum0
          have hu0_eq : u 0 + 1 = eM 0 := by omega
          have hv0_eq : v 0 = fM 0 := by omega
          have huw := hP₀_wt _ huS
          have hvw := hQ₀_wt _ hvS
          simp only [wt, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at huw hvw heM_wt hfM_wt
          rw [hu0_eq] at huw
          rw [hv0_eq] at hvw
          have hu1_eq : u 1 = eM 1 := by
            have : (b₀ : ℤ) * (u 1 : ℤ) = (b₀ : ℤ) * (eM 1 : ℤ) := by linarith
            have := mul_left_cancel₀ (by omega : (b₀ : ℤ) ≠ 0) this
            omega
          have hv1_eq : v 1 + 1 = fM 1 := by
            have : (b₀ : ℤ) * ((v 1 + 1 : ℕ) : ℤ) = (b₀ : ℤ) * (fM 1 : ℤ) := by linarith
            have := mul_left_cancel₀ (by omega : (b₀ : ℤ) ≠ 0) this
            omega
          apply hne
          ext1
          · ext i; fin_cases i <;> simp [u0] <;> omega
          · ext i; fin_cases i <;> simp [v0] <;> omega
    · intro h; exact absurd hmem0 h
  have hterm1 : (pderiv 1 P₀ * pderiv 0 Q₀).coeff target =
      (eM 1 : k) * P₀.coeff eM * ((fM 0 : k) * Q₀.coeff fM) := by
    rw [coeff_mul]
    by_cases hfM0 : fM 0 = 0
    · rw [hfM0, Nat.cast_zero, zero_mul, mul_zero]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      rw [coeff_pderiv, coeff_pderiv]
      by_cases hu : P₀.coeff (u + Finsupp.single 1 1) = 0
      · simp [hu]
      · by_cases hv : Q₀.coeff (v + Finsupp.single 0 1) = 0
        · simp [hv]
        · exfalso
          have hvS : v + Finsupp.single 0 1 ∈ Q₀.support := mem_support_iff.mpr hv
          have hvx := hfM_max _ hvS
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hfM0] at hvx
          omega
    · let u1 : Fin 2 →₀ ℕ := mkIdx (eM 0) (eM 1 - 1)
      let v1 : Fin 2 →₀ ℕ := mkIdx (fM 0 - 1) (fM 1)
      have hmem1 : (u1, v1) ∈ Finset.HasAntidiagonal.antidiagonal target := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext i; fin_cases i <;> simp [u1, v1, target] <;> omega
      rw [Finset.sum_eq_single (u1, v1)]
      · rw [coeff_pderiv, coeff_pderiv]
        have hu1 : u1 + Finsupp.single 1 1 = eM := by
          ext i; fin_cases i <;> simp [u1]; omega
        have hv1 : v1 + Finsupp.single 0 1 = fM := by
          ext i; fin_cases i <;> simp [v1]; omega
        rw [hu1, hv1]
        have h1 : (u1 1 : k) + 1 = (eM 1 : k) := by
          exact_mod_cast (show u1 1 + 1 = eM 1 by simp [u1]; omega)
        have h2 : (v1 0 : k) + 1 = (fM 0 : k) := by
          exact_mod_cast (show v1 0 + 1 = fM 0 by simp [v1]; omega)
        rw [h1, h2]; ring
      · rintro ⟨u, v⟩ huv hne
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        rw [coeff_pderiv, coeff_pderiv]
        by_cases hu : P₀.coeff (u + Finsupp.single 1 1) = 0
        · simp [hu]
        · by_cases hv : Q₀.coeff (v + Finsupp.single 0 1) = 0
          · simp [hv]
          · exfalso
            have huS : u + Finsupp.single 1 1 ∈ P₀.support := mem_support_iff.mpr hu
            have hvS : v + Finsupp.single 0 1 ∈ Q₀.support := mem_support_iff.mpr hv
            have hux := heM_max _ huS
            have hvx := hfM_max _ hvS
            have hsum0 : (u + v) 0 = target 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd
            simp only [Finsupp.add_apply, target, mkIdx_zero, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hux hvx hsum0
            have hu0_eq : u 0 = eM 0 := by omega
            have hv0_eq : v 0 + 1 = fM 0 := by omega
            have huw := hP₀_wt _ huS
            have hvw := hQ₀_wt _ hvS
            simp only [wt, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at huw hvw heM_wt hfM_wt
            rw [hu0_eq] at huw
            rw [hv0_eq] at hvw
            have hu1_eq : u 1 + 1 = eM 1 := by
              have : (b₀ : ℤ) * ((u 1 + 1 : ℕ) : ℤ) = (b₀ : ℤ) * (eM 1 : ℤ) := by linarith
              have := mul_left_cancel₀ (by omega : (b₀ : ℤ) ≠ 0) this
              omega
            have hv1_eq : v 1 = fM 1 := by
              have : (b₀ : ℤ) * (v 1 : ℤ) = (b₀ : ℤ) * (fM 1 : ℤ) := by linarith
              have := mul_left_cancel₀ (by omega : (b₀ : ℤ) ≠ 0) this
              omega
            apply hne
            ext1
            · ext i; fin_cases i <;> simp [u1] <;> omega
            · ext i; fin_cases i <;> simp [v1] <;> omega
      · intro h; exact absurd hmem1 h
  have hdet_eq : ((eM 0 : k) * (fM 1 : k) - (eM 1 : k) * (fM 0 : k)) *
      (P₀.coeff eM * Q₀.coeff fM) = 0 := by
    have hsub : (J P₀ Q₀).coeff target =
        (pderiv 0 P₀ * pderiv 1 Q₀).coeff target - (pderiv 1 P₀ * pderiv 0 Q₀).coeff target := by
      unfold J; rw [coeff_sub]
    rw [hcoeff_rhs, hterm0, hterm1] at hsub
    linear_combination -hsub
  have hdet_pos : (0 : ℤ) < (eM 0 : ℤ) * (fM 1 : ℤ) - (eM 1 : ℤ) * (fM 0 : ℤ) := by
    simp only [wt] at heM_wt hfM_wt
    have hprod_pos : (0 : ℤ) < (a₀ : ℤ) * ((eM 0 : ℤ) * (fM 1 : ℤ) - (eM 1 : ℤ) * (fM 0 : ℤ)) := by
      have hid : (a₀ : ℤ) * ((eM 0 : ℤ) * (fM 1 : ℤ) - (eM 1 : ℤ) * (fM 0 : ℤ)) =
          (a₀ : ℤ) * (fM 1 : ℤ) + (b₀ : ℤ) * (eM 1 : ℤ) := by
        have h1 : (a₀ : ℤ) * (eM 0 : ℤ) = (a₀ : ℤ) + (b₀ : ℤ) * (eM 1 : ℤ) := by linarith
        have h2 : (a₀ : ℤ) * (fM 0 : ℤ) = (b₀ : ℤ) * (fM 1 : ℤ) - (b₀ : ℤ) := by linarith
        nlinarith
      rw [hid]
      nlinarith
    nlinarith
  have hdet_ne : ((eM 0 : k) * (fM 1 : k) - (eM 1 : k) * (fM 0 : k)) ≠ 0 := by
    have hcast : ((eM 0 : k) * (fM 1 : k) - (eM 1 : k) * (fM 0 : k)) =
        (((eM 0 : ℤ) * (fM 1 : ℤ) - (eM 1 : ℤ) * (fM 0 : ℤ) : ℤ) : k) := by push_cast; ring
    rw [hcast]
    exact Int.cast_ne_zero.mpr (ne_of_gt hdet_pos)
  have hmul_ne : P₀.coeff eM * Q₀.coeff fM ≠ 0 :=
    mul_ne_zero (mem_support_iff.mp heM) (mem_support_iff.mp hfM)
  exact mul_ne_zero hdet_ne hmul_ne hdet_eq

private lemma axis_rigidity_subcase_BCD {k : Type*} [Field k] [CharZero k]
    (a₀ b₀ : ℕ) (ha₀ : 1 ≤ a₀) (n₀ : ℤ)
    (P₀ Q₀ : A k) (hP₀_ne : P₀ ≠ 0) (hQ₀_ne : Q₀ ≠ 0)
    (hP₀_wt : ∀ e ∈ P₀.support, wt a₀ b₀ e = a₀)
    (hQ₀_wt : ∀ e ∈ Q₀.support, wt a₀ b₀ e = n₀)
    (hP₀_y0 : evalY0 P₀ = Polynomial.X) (hQ₀_y0 : evalY0 Q₀ = 0)
    (hJ0 : J P₀ Q₀ = 0) : False := by
  have hE_P := weighted_euler hP₀_wt
  simp only [Int.cast_natCast] at hE_P
  have hE_Q := weighted_euler hQ₀_wt
  have hrel : ∀ i : Fin 2, C (a₀ : k) * P₀ * pderiv i Q₀ = C (n₀ : k) * Q₀ * pderiv i P₀ := by
    intro i
    unfold J at hJ0
    fin_cases i
    · change C (a₀ : k) * P₀ * pderiv 0 Q₀ = C (n₀ : k) * Q₀ * pderiv 0 P₀
      linear_combination -(pderiv 0 Q₀) * hE_P + pderiv 0 P₀ * hE_Q + C (b₀ : k) * X 1 * hJ0
    · change C (a₀ : k) * P₀ * pderiv 1 Q₀ = C (n₀ : k) * Q₀ * pderiv 1 P₀
      linear_combination -(pderiv 1 Q₀) * hE_P + pderiv 1 P₀ * hE_Q + C (a₀ : k) * X 0 * hJ0
  rcases lt_trichotomy n₀ 0 with hneg | hzero | hpos
  · let m : ℕ := (-n₀).toNat
    have hm : 1 ≤ m := by omega
    have hcast_n : (n₀ : k) = -(m : k) := by
      have : n₀ = -(m : ℤ) := by omega
      rw [this]; simp
    have hpd : ∀ i : Fin 2, pderiv i (P₀ ^ m * Q₀ ^ a₀) = 0 := by
      intro i
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a₀ ≠ 0)
      rw [pderiv_mul, pderiv_pow, pderiv_pow, hm', ha']
      simp only [Nat.add_one_sub_one, pow_succ]
      have hi := hrel i
      rw [hcast_n, map_neg, map_natCast, map_natCast] at hi
      have h1 : (↑(m' + 1) : A k) = (m : A k) := by rw [hm']
      have h2 : (↑(a' + 1) : A k) = (a₀ : A k) := by rw [ha']
      rw [h1, h2]
      linear_combination P₀ ^ m' * Q₀ ^ a' * hi
    have hconst := coeff_eq_zero_of_pderiv_eq_zero (hpd 0) (hpd 1)
    have hprod_ne : P₀ ^ m * Q₀ ^ a₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero m hP₀_ne) (pow_ne_zero a₀ hQ₀_ne)
    have hev := congrArg evalY0 hconst
    rw [map_mul, map_pow, map_pow, hQ₀_y0, zero_pow (by omega : a₀ ≠ 0), mul_zero,
      evalY0_C] at hev
    have hc0 : (P₀ ^ m * Q₀ ^ a₀).coeff 0 = 0 := by
      have := congrArg (fun p : Polynomial k => p.coeff 0) hev
      simpa using this.symm
    rw [hc0, map_zero] at hconst
    exact hprod_ne hconst
  · have hpdQ : ∀ i : Fin 2, pderiv i Q₀ = 0 := by
      intro i
      have hi := hrel i
      rw [hzero, Int.cast_zero, map_zero, zero_mul, zero_mul] at hi
      have ha_ne : C (a₀ : k) * P₀ ≠ 0 :=
        mul_ne_zero (by rw [Ne, C_eq_zero]; exact Nat.cast_ne_zero.mpr (by omega)) hP₀_ne
      exact (mul_eq_zero.mp hi).resolve_left ha_ne
    have hconst := coeff_eq_zero_of_pderiv_eq_zero (hpdQ 0) (hpdQ 1)
    have hev := congrArg evalY0 hconst
    rw [hQ₀_y0, evalY0_C] at hev
    have hc0 : Q₀.coeff 0 = 0 := by
      have := congrArg (fun p : Polynomial k => p.coeff 0) hev
      simpa using this.symm
    rw [hc0, map_zero] at hconst
    exact hQ₀_ne hconst
  · let m : ℕ := n₀.toNat
    have hm : 1 ≤ m := by omega
    have hcast_n : (n₀ : k) = (m : k) := by
      have : n₀ = (m : ℤ) := by omega
      rw [this]; simp
    have hpow_rel : ∀ i : Fin 2, Q₀ ^ a₀ * pderiv i (P₀ ^ m) = P₀ ^ m * pderiv i (Q₀ ^ a₀) := by
      intro i
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a₀ ≠ 0)
      rw [pderiv_pow, pderiv_pow, hm', ha']
      simp only [Nat.add_one_sub_one, pow_succ]
      have hi := hrel i
      rw [hcast_n, map_natCast, map_natCast] at hi
      have h1 : (↑(m' + 1) : A k) = (m : A k) := by rw [hm']
      have h2 : (↑(a' + 1) : A k) = (a₀ : A k) := by rw [ha']
      rw [h1, h2]
      linear_combination -Q₀ ^ a' * P₀ ^ m' * hi
    have hassoc := associated_of_pderiv_eq (P₀ ^ m) (Q₀ ^ a₀)
      (pow_ne_zero m hP₀_ne) (pow_ne_zero a₀ hQ₀_ne) hpow_rel
    obtain ⟨u, hu⟩ := hassoc
    have hev := congrArg evalY0 hu
    rw [map_mul, map_pow, map_pow, hP₀_y0, hQ₀_y0, zero_pow (by omega : a₀ ≠ 0)] at hev
    have hXne : (Polynomial.X : Polynomial k) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
    have hu_unit : IsUnit (evalY0 (u : A k)) := u.isUnit.map evalY0
    have hX0 : (Polynomial.X : Polynomial k) ^ m = 0 := by
      have := mul_eq_zero.mp hev
      exact this.resolve_right hu_unit.ne_zero
    exact hXne hX0

theorem axis_rigidity {k : Type*} [Field k] [CharZero k]
    (P Q : A k) (c : k) (hc : c ≠ 0)
    (hJ : J P Q = C c)
    (hP0 : evalY0 P = Polynomial.X)
    (hQ0 : evalY0 Q = 0) :
    Inv ![P, Q] := by
  classical
  have hPcoeff0 : ∀ i, P.coeff (mkIdx i 0) = if i = 1 then 1 else 0 := by
    intro i
    rw [← evalY0_coeff, hP0, Polynomial.coeff_X]
    by_cases hi : i = 1 <;> simp [hi, eq_comm]
  have hQcoeff0 : ∀ i, Q.coeff (mkIdx i 0) = 0 := by
    intro i; rw [← evalY0_coeff, hQ0, Polynomial.coeff_zero]
  have hQcoeff1 : ∀ i, Q.coeff (mkIdx i 1) = if i = 0 then c else 0 := by
    have hJy : evalY0 (J P Q) = Polynomial.C c := by rw [hJ, evalY0_C]
    unfold J at hJy
    rw [map_sub, map_mul, map_mul, evalY0_pderiv0, evalY0_pderiv0, hP0, hQ0,
      Polynomial.derivative_X, Polynomial.derivative_zero, one_mul, mul_zero, sub_zero] at hJy
    intro i
    rw [← evalY0_pderiv1_coeff, hJy, Polynomial.coeff_C]
  have hP10 : mkIdx 1 0 ∈ P.support := by
    rw [mem_support_iff, hPcoeff0 1]; simp
  have hQ01 : mkIdx 0 1 ∈ Q.support := by
    rw [mem_support_iff, hQcoeff1 0]; simp [hc]
  have hP_ne : P ≠ 0 := support_nonempty.mp ⟨_, hP10⟩
  have hQ_ne : Q ≠ 0 := support_nonempty.mp ⟨_, hQ01⟩
  by_cases hdegP : ∀ e ∈ P.support, e 0 ≤ 1
  · exact axis_rigidity_case1 P Q c hc hJ hP0 hPcoeff0 hQcoeff0 hP10 hQ_ne hdegP
  · exfalso
    push Not at hdegP
    let S := P.support.filter (fun e => 2 ≤ e 0)
    have hSne : S.Nonempty := by
      obtain ⟨e, he, hgt⟩ := hdegP
      exact ⟨e, Finset.mem_filter.mpr ⟨he, by omega⟩⟩
    have hS_y : ∀ e ∈ S, 1 ≤ e 1 := by
      intro e he
      obtain ⟨hmem, h2⟩ := Finset.mem_filter.mp he
      by_contra h0
      have he1 : e 1 = 0 := by omega
      have : P.coeff e = 0 := by
        rw [finsupp_eq_mkIdx e, he1, hPcoeff0 (e 0), ite_eq_right (by omega)]
      exact (mem_support_iff.mp hmem) this
    let slope : (Fin 2 →₀ ℕ) → ℚ := fun e => ((e 0 - 1 : ℕ) : ℚ) / (e 1 : ℚ)
    obtain ⟨eStar, heStarS, hmax⟩ := Finset.exists_max_image S slope hSne
    have heStar_mem : eStar ∈ P.support := (Finset.mem_filter.mp heStarS).1
    have heStar_x : 2 ≤ eStar 0 := (Finset.mem_filter.mp heStarS).2
    have heStar_y : 1 ≤ eStar 1 := hS_y eStar heStarS
    let a₀ : ℕ := eStar 1
    let b₀ : ℕ := eStar 0 - 1
    have ha₀ : 1 ≤ a₀ := heStar_y
    have hb₀ : 1 ≤ b₀ := by omega
    have hP_wdeg : wdeg a₀ b₀ P = a₀ := by
      apply wdeg_eq_of_bounds
      · intro e he
        by_cases h2 : 2 ≤ e 0
        · have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, h2⟩
          have hy : 1 ≤ e 1 := hS_y e heS
          have hq : slope e ≤ slope eStar := hmax e heS
          dsimp only [slope] at hq
          have haq : (0 : ℚ) < (a₀ : ℚ) := by exact_mod_cast ha₀
          have hyq : (0 : ℚ) < (e 1 : ℚ) := by exact_mod_cast hy
          have hmul : ((e 0 - 1 : ℕ) : ℚ) * (a₀ : ℚ) ≤ (b₀ : ℚ) * (e 1 : ℚ) := by
            rwa [div_le_div_iff₀ hyq haq] at hq
          have hnat : (e 0 - 1) * a₀ ≤ b₀ * e 1 := by exact_mod_cast hmul
          have hz : ((e 0 - 1 : ℕ) : ℤ) * (a₀ : ℤ) ≤ (b₀ : ℤ) * (e 1 : ℤ) := by exact_mod_cast hnat
          have hsub : ((e 0 - 1 : ℕ) : ℤ) = (e 0 : ℤ) - 1 := by omega
          rw [hsub] at hz
          simp only [wt]; nlinarith
        · have h0z : (e 0 : ℤ) ≤ 1 := by omega
          have h1z : (0 : ℤ) ≤ (e 1 : ℤ) := by positivity
          simp only [wt]; nlinarith
      · exact ⟨mkIdx 1 0, hP10, by simp [wt]⟩
    have heStar_top : eStar ∈ (wtop a₀ b₀ P).support := by
      rw [mem_wtop_support_iff, hP_wdeg]
      refine ⟨heStar_mem, ?_⟩
      simp only [wt, a₀, b₀]
      have : (eStar 0 : ℤ) - 1 = ((eStar 0 - 1 : ℕ) : ℤ) := by omega
      nlinarith
    set P₀ := wtop a₀ b₀ P
    set Q₀ := wtop a₀ b₀ Q
    set n₀ := wdeg a₀ b₀ Q
    have hP₀_ne : P₀ ≠ 0 := wtop_ne_zero hP_ne
    have hQ₀_ne : Q₀ ≠ 0 := wtop_ne_zero hQ_ne
    have hP₀_wt : ∀ e ∈ P₀.support, wt a₀ b₀ e = a₀ :=
      fun e he => by simpa [hP_wdeg] using ((mem_wtop_support_iff a₀ b₀ P e).mp he).2
    have hQ₀_wt : ∀ e ∈ Q₀.support, wt a₀ b₀ e = n₀ :=
      fun e he => ((mem_wtop_support_iff a₀ b₀ Q e).mp he).2
    have hP₀_y0 : evalY0 P₀ = Polynomial.X := by
      ext i
      rw [evalY0_coeff, wtop_coeff, hP_wdeg, hPcoeff0 i]
      by_cases hi : i = 1
      · subst hi; simp [wt]
      · simp [Polynomial.coeff_X, hi, eq_comm]
    have hQ₀_y0 : evalY0 Q₀ = 0 := by
      ext i
      rw [evalY0_coeff, wtop_coeff, hQcoeff0 i, Polynomial.coeff_zero]
      split_ifs <;> rfl
    by_cases hcase1 : n₀ = -(b₀ : ℤ)
    · have hJ0 : J P₀ Q₀ = C c := by
        have := J_wtop_of_J_eq_C a₀ b₀ P Q c hJ
        rw [hP_wdeg, ite_eq_left (by omega)] at this
        exact this
      exact axis_rigidity_subcase_A a₀ b₀ ha₀ hb₀ P₀ Q₀ c eStar heStar_top heStar_x hQ₀_ne
        hP₀_wt (fun e he => hcase1 ▸ hQ₀_wt e he) hJ0
    · have hJ0 : J P₀ Q₀ = 0 := by
        have := J_wtop_of_J_eq_C a₀ b₀ P Q c hJ
        rw [hP_wdeg, ite_eq_right (by omega)] at this
        exact this
      exact axis_rigidity_subcase_BCD a₀ b₀ ha₀ n₀ P₀ Q₀ hP₀_ne hQ₀_ne hP₀_wt hQ₀_wt
        hP₀_y0 hQ₀_y0 hJ0

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux
