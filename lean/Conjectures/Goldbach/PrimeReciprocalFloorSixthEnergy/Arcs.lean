import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields

/-! # Formal arcs, leading terms of the sixfold product and initial relations -/

/-!
Formal arcs in a characteristic-zero function field. The coefficient of order n
is a weighted homogeneous polynomial in jet coordinates. The recursion integrates
the chain rule, so no choice of an ordering of the derivations is needed.
-/

noncomputable section
namespace ReciprocalFloor.Jet

open Finset
variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Fintype J] {m : ℕ}

abbrev Index (m : ℕ) (J : Type) := Fin m × J
abbrev V (m : ℕ) (J H : Type) [Field H] := MvPolynomial (Index m J) H

def wt (i : Index m J) := i.1.val + 1

def xvar (m : ℕ) (j : J) (a : ℕ) : V m J H :=
  if h : a < m then MvPolynomial.X (⟨a,h⟩,j) else 0

def tc (m : ℕ) (d : J → Derivation F H H) : ℕ → H → V m J H
  | 0, z => MvPolynomial.C z
  | n+1, z => MvPolynomial.C (((n: H)+1)⁻¹) *
      ∑ j, ∑ a ∈ range (n+1), ((a : V m J H) + 1) * xvar m j a * tc m d (n-a) (d j z)
termination_by n _ => n
decreasing_by omega

variable (d : J → Derivation F H H)

@[simp] lemma tc_zero (z : H) : tc m d 0 z = MvPolynomial.C z := by rw [tc]

lemma tc_succ (n : ℕ) (z : H) :
    tc m d (n+1) z = MvPolynomial.C (((n: H)+1)⁻¹) *
      ∑ j, ∑ a ∈ range (n+1), ((a : V m J H) + 1) * xvar m j a * tc m d (n-a) (d j z) := by
  rw [tc]

lemma tc_add (n : ℕ) (z w : H) :
    tc m d n (z+w) = tc m d n z + tc m d n w := by
  induction n using Nat.strong_induction_on generalizing z w with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h (a : ℕ) := ih (n-a) (by omega)
      simp only [tc_succ, map_add, h, mul_add, sum_add_distrib]

lemma tc_at_zero (n : ℕ) : tc m d n 0 = 0 := by
  have h := tc_add (m := m) d n 0 0
  rw [zero_add] at h
  exact (add_eq_left.mp h.symm)

lemma tc_const (n : ℕ) (z : F) : tc m d (n+1) (algebraMap F H z) = 0 := by
  simp [tc_succ, Derivation.map_algebraMap, tc_at_zero]

open PowerSeries
def arc (m : ℕ) (d : J → Derivation F H H) (z : H) : PowerSeries (V m J H) :=
  PowerSeries.mk (fun n => tc m d n z)

@[simp] lemma coeff_arc (n : ℕ) (z : H) : coeff n (arc m d z) = tc m d n z := coeff_mk _ _

def velocity (m : ℕ) (j : J) : PowerSeries (V m J H) :=
  PowerSeries.mk (fun a => ((a : V m J H)+1) * xvar m j a)

variable [CharZero H]

lemma arc_deriv (z : H) : derivative (arc m d z) = ∑ j, velocity m j * arc m d (d j z) := by
  ext n : 1
  rw [coeff_derivative, coeff_arc, tc_succ, mul_comm, ← mul_assoc,
    show (n : V m J H) + 1 = MvPolynomial.C ((n : H)+1) by simp, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), map_one, one_mul]
  rw [map_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    coeff a (velocity m j) * coeff b (arc m d (d j z)))]
  simp [velocity]

omit [CharZero H] in
lemma arc_add (a b : H) : arc m d (a+b) = arc m d a + arc m d b := by
  ext n : 1
  simp only [map_add, coeff_arc, tc_add]

omit [CharZero H] in
lemma arc_const (a : F) :
    arc m d (algebraMap F H a) = C (MvPolynomial.C (algebraMap F H a)) := by
  ext n : 1
  cases n with
  | zero => simp
  | succ n => simp [tc_const]

lemma coeff_deriv_inj {R : Type} [CommRing R] [IsDomain R] [CharZero R] (n : ℕ)
    (p q : PowerSeries R) (h : coeff n (derivative p) = coeff n (derivative q)) :
    coeff (n+1) p = coeff (n+1) q := by
  simp only [coeff_derivative] at h
  exact mul_right_cancel₀ (show (n:R) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n) h

lemma coeff_congr_right {R : Type} [CommRing R] (n : ℕ)
    (p q r : PowerSeries R) (h : ∀ k, k ≤ n → coeff k q = coeff k r) :
    coeff n (p * q) = coeff n (p * r) := by
  simp only [coeff_mul]
  refine sum_congr rfl (fun ij hij => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

lemma arc_mul (a b : H) : arc m d (a*b) = arc m d a * arc m d b := by
  ext n : 1
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_mul]
    | succ n =>
      apply coeff_deriv_inj
      rw [arc_deriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, arc_deriv, arc_deriv,
        mul_sum, mul_sum, ← sum_add_distrib, map_sum, map_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, arc_add, mul_add, map_add, map_add,
        mul_left_comm (arc m d a), mul_left_comm (arc m d b)]
      exact congrArg₂ (· + ·)
        (coeff_congr_right n _ _ _ (fun k hk => ih k (by omega) _ _))
        (coeff_congr_right n _ _ _ (fun k hk => ih k (by omega) _ _))

def arcHom (m : ℕ) (d : J → Derivation F H H) : H →+* PowerSeries (V m J H) where
  toFun := arc m d
  map_one' := by simpa using arc_const (m:=m) d 1
  map_mul' := arc_mul d
  map_zero' := by simpa using arc_const (m:=m) d 0
  map_add' := arc_add d

@[simp] lemma coeff_arcHom (n : ℕ) (z : H) : coeff n (arcHom m d z) = tc m d n z :=
  coeff_arc _ _ _

lemma tc_coord [DecidableEq J] (y : J → H)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) (j : J) (n : ℕ) :
    tc m d (n+1) (y j) = xvar m j n := by
  have e (i : J) : arc m d (d i (y j)) = if i = j then 1 else 0 := by
    rw [hd]
    change arcHom m d _ = _
    split <;> simp
  have h := congrArg (coeff n) (arc_deriv (m:=m) d (y j))
  rw [coeff_derivative, coeff_arc] at h
  apply mul_right_cancel₀ (show (n : V m J H)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [h]
  simp [e, velocity, mul_comm]

end ReciprocalFloor.Jet
end

/-!
Uniqueness of truncated arcs given their values on a transcendence basis. The
first coefficient of the difference of two extensions is a derivation.
-/

noncomputable section
namespace ReciprocalFloor.Jet

open Finset
variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Fintype J] {m : ℕ}

open PowerSeries OAI.NumberTheory.Transcendence.Fields

section
variable {R : Type} [CommRing R]

lemma coeff_mul_of_vanish (p q : PowerSeries R) (n : ℕ)
    (h : ∀ a, a < n → coeff a q = 0) :
    coeff n (p*q) = coeff 0 p * coeff n q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    coeff a p * coeff b q), sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro a hmem ha
    have := mem_range.mp hmem
    rw [h (n-a) (by omega), mul_zero]

variable [CharZero H] [Algebra F R] [Algebra H R] [IsScalarTower F H R]

omit [Fintype J] in
theorem arc_unique {y : J → H} (hy : IsTranscendenceBasis F y)
    (p q : H →+* PowerSeries R)
    (hp : ∀ z, coeff 0 (p z) = algebraMap H R z)
    (hq : ∀ z, coeff 0 (q z) = algebraMap H R z)
    (hF : ∀ a : F, p (algebraMap F H a) = q (algebraMap F H a))
    (hm : ∀ j k, k ≤ m → coeff k (p (y j)) = coeff k (q (y j))) :
    ∀ k, k ≤ m → ∀ z, coeff k (p z) = coeff k (q z) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let g (z : H) := coeff n (p z - q z)
    have hg (a b : H) : g (a*b) = a • g b + b • g a := by
      have h (z : H) (i : ℕ) (hi : i < n) : coeff i (p z - q z) = 0 := by
        rw [map_sub, ih i hi (by omega) z, sub_self]
      unfold g
      rw [map_mul, map_mul,
        show p a * p b - q a * q b = p a * (p b - q b) + q b * (p a - q a) by ring,
        map_add, coeff_mul_of_vanish _ _ _ (h b), coeff_mul_of_vanish _ _ _ (h a),
        hp, hq, Algebra.smul_def, Algebra.smul_def]
    let D : Derivation F H R :=
      { toFun := g
        map_add' := fun a b => by
          unfold g
          simp only [map_add, map_sub]
          abel
        map_smul' := fun c z => by
          change g (c • z) = c • g z
          rw [Algebra.smul_def, hg, show g (algebraMap F H c) = 0 by
            unfold g; rw [hF, sub_self, map_zero], smul_zero, add_zero, IsScalarTower.algebraMap_smul]
        map_one_eq_zero' := by change g 1 = 0; unfold g; simp
        leibniz' := hg }
    have hD : D = 0 := by
      apply deriv_ext hy
      intro j
      change g (y j) = 0
      unfold g
      rw [map_sub, hm j n hn, sub_self]
    intro z
    have e : g z = 0 := DFunLike.congr_fun hD z
    simpa only [g, map_sub, sub_eq_zero] using e

end

def substArc (m : ℕ) (δ : J → Derivation F H H) (y : J → H) :
    V m J H →ₐ[H] V m J H :=
  MvPolynomial.aeval (fun i : Index m J => tc m δ (wt i) (y i.2))

@[simp] lemma substArc_C (δ : J → Derivation F H H) (y : J → H) (z : H) :
    substArc m δ y (MvPolynomial.C z) = MvPolynomial.C z := MvPolynomial.aeval_C _ _

@[simp] lemma substArc_X (δ : J → Derivation F H H) (y : J → H) (i : Index m J) :
    substArc m δ y (MvPolynomial.X i) = tc m δ (wt i) (y i.2) := MvPolynomial.aeval_X _ _

theorem substArc_tc [CharZero H] [DecidableEq J] (δ d : J → Derivation F H H)
    {y : J → H} (hy : IsTranscendenceBasis F y)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0)
    (n : ℕ) (hn : n ≤ m) (z : H) :
    substArc m δ y (tc m d n z) = tc m δ n z := by
  let φ := (substArc m δ y).toRingHom
  let p := (PowerSeries.map φ).comp (arcHom m d)
  let q := arcHom m δ
  have ep (k : ℕ) (a : H) : coeff k (p a) = substArc m δ y (tc m d k a) := by
    rw [show p a = PowerSeries.map φ (arcHom m d a) from rfl, coeff_map, coeff_arcHom]; rfl
  have eq (k : ℕ) (a : H) : coeff k (q a) = tc m δ k a := coeff_arcHom _ _ _
  rw [← ep, ← eq]
  refine arc_unique (m:=m) hy p q ?_ ?_ ?_ ?_ n hn z
  · intro a; rw [ep,tc_zero,substArc_C]; rfl
  · intro a; rw [eq,tc_zero]; rfl
  · intro a
    change PowerSeries.map φ (arc m d _) = arc m δ _
    rw [arc_const, arc_const, PowerSeries.map_C]
    exact congrArg C (substArc_C δ y _)
  · intro j k hk
    rw [ep,eq]
    cases k with
    | zero => simp
    | succ k =>
      rw [tc_coord _ _ hd, xvar, dite_eq_left (show k < m by omega), substArc_X]
      rfl

end ReciprocalFloor.Jet
end

noncomputable section
namespace ReciprocalFloor.Jet
open Finset
open Polynomial hiding map_sum map_prod

variable {R S : Type} [CommRing R] [CommRing S]

def jetA (p : Fin 6 → Polynomial R) : Polynomial R := ∏ i, p i

def jetB (p : Fin 6 → Polynomial R) : Polynomial R := ∑ i, ∏ j ∈ univ.erase i, p j

def partA (x : Fin 6 → R) (J : Finset (Fin 6)) : R := ∏ i ∈ J, x i

def partB (x : Fin 6 → R) (J : Finset (Fin 6)) : R := ∑ i ∈ J, ∏ j ∈ J.erase i, x j

def proper : Finset (Finset (Fin 6)) := univ.erase univ

theorem mem_proper {J : Finset (Fin 6)} : J ∈ proper ↔ J ≠ univ := by
  simp [proper]

theorem jetA_map (f : R →+* S) (p : Fin 6 → Polynomial R) :
    (jetA p).map f = jetA (fun i => (p i).map f) := by
  simp only [jetA, Polynomial.map_prod]

theorem jetB_map (f : R →+* S) (p : Fin 6 → Polynomial R) :
    (jetB p).map f = jetB (fun i => (p i).map f) := by
  simp only [jetB, Polynomial.map_sum, Polynomial.map_prod]

theorem map_jetA_coeff (f : R →+* S) (p : Fin 6 → Polynomial R) (n : ℕ) :
    f ((jetA p).coeff n) = (jetA (fun i => (p i).map f)).coeff n := by
  rw [← jetA_map, coeff_map]

theorem map_jetB_coeff (f : R →+* S) (p : Fin 6 → Polynomial R) (n : ℕ) :
    f ((jetB p).coeff n) = (jetB (fun i => (p i).map f)).coeff n := by
  rw [← jetB_map, coeff_map]

theorem map_partA (f : R →+* S) (x : Fin 6 → R) (J : Finset (Fin 6)) :
    f (partA x J) = partA (fun i => f (x i)) J := by
  simp only [partA, map_prod]

theorem map_partB (f : R →+* S) (x : Fin 6 → R) (J : Finset (Fin 6)) :
    f (partB x J) = partB (fun i => f (x i)) J := by
  simp only [partB, map_sum, map_prod]

section Domain
variable [IsDomain R] (p : Fin 6 → Polynomial R) (x : Fin 6 → R)
  (h : ∀ i, (p i).coeff 0 = x i) (hx : ∀ i, x i ≠ 0)

include h hx in
theorem jet_degree_split (i : Fin 6) :
    (∏ j ∈ univ.erase i, p j).natDegree + (p i).natDegree = (jetA p).natDegree := by
  have hp : ∀ i, p i ≠ 0 := by
    intro j he
    apply hx j
    rw [← h, he, coeff_zero]
  rw [jetA, Polynomial.natDegree_prod _ _ (fun j _ => hp j),
    Polynomial.natDegree_prod _ _ (fun j _ => hp j)]
  exact sum_erase_add _ (fun j => (p j).natDegree) (mem_univ i)

include h hx in
theorem all_constant (hh : ∀ k, 0 < k → (jetA p).coeff k = 0) :
    ∀ i k, 0 < k → (p i).coeff k = 0 := by
  have hd := natDegree_le_iff_coeff_eq_zero.mpr hh
  intro i k hk
  have hs := jet_degree_split p x h hx i
  exact coeff_eq_zero_of_natDegree_lt (by omega)

include h hx in
theorem top_relation {n : ℕ} (hn : 0 < n) (hh : ∀ k, n < k → (jetA p).coeff k = 0) :
    ∃ J ∈ proper, partA x J * (jetB p).coeff n - partB x J * (jetA p).coeff n = 0 := by
  have hd := natDegree_le_iff_coeff_eq_zero.mpr hh
  let q (i : Fin 6) := ∏ j ∈ univ.erase i, p j
  have hs (i : Fin 6) : (q i).natDegree + (p i).natDegree ≤ n := by
    exact (jet_degree_split p x h hx i).le.trans hd
  let J := univ.filter fun i => (q i).natDegree = n
  have hJ (i : Fin 6) : i ∈ J ↔ (q i).natDegree = n := by simp [J]
  have hdeg (i : Fin 6) (hi : i ∈ J) : (p i).natDegree = 0 := by
    have := hs i
    rw [(hJ i).mp hi] at this
    omega
  have hproper : J ∈ proper := by
    rw [mem_proper]
    intro he
    have he' (j : Fin 6) : (p j).natDegree = 0 := hdeg j (he.symm ▸ mem_univ j)
    have hq : (q 0).natDegree ≤ 0 := by
      apply (natDegree_prod_le _ p).trans
      simp only [he', sum_const_zero, le_refl]
    have hi := (hJ 0).mp (he.symm ▸ mem_univ 0)
    omega
  have hB : (jetB p).coeff n = ∑ i ∈ J, (q i).coeff n := by
    rw [jetB, finsetSum_coeff]
    refine (sum_subset (subset_univ J) ?_).symm
    intro i _ hi
    apply coeff_eq_zero_of_natDegree_lt
    have hne := mt (hJ i).mpr hi
    have := hs i
    change (q i).natDegree < n
    omega
  refine ⟨J, hproper, sub_eq_zero.mpr ?_⟩
  rw [hB, partB, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hpi : p i = C (x i) := (eq_C_of_natDegree_eq_zero (hdeg i hi)).trans (congrArg C (h i))
  have hA : (jetA p).coeff n = (q i).coeff n * x i := by
    rw [jetA, ← prod_erase_mul univ p (mem_univ i), hpi, coeff_mul_C]
  rw [partA, ← prod_erase_mul J x hi, hA, mul_assoc, mul_comm (x i)]

end Domain

private theorem radical_positive (I : Ideal R) {r : R}
    (h : ∀ P : Ideal R, I ≤ P → P.IsPrime → r ∈ P) :
    ∃ e : ℕ, 0 < e ∧ r ^ e ∈ I := by
  have hr : r ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun P hp => h P hp.1 hp.2
  obtain ⟨e, he⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨e + 1, Nat.succ_pos _, by rw [pow_succ]; exact I.mul_mem_right r he⟩

section Powers

variable (p : Fin 6 → Polynomial R) (x : Fin 6 → R)
    (h : ∀ i, (p i).coeff 0 = x i) (hx : ∀ i, IsUnit (x i)) (I : Ideal R)
include h hx

theorem top_power {n : ℕ} (hn : 0 < n) (hh : ∀ k, n < k → (jetA p).coeff k ∈ I) :
    ∃ e : ℕ, 0 < e ∧
      (∏ J ∈ proper, (partA x J * (jetB p).coeff n - partB x J * (jetA p).coeff n)) ^ e ∈ I := by
  apply radical_positive
  intro P hP hp
  let f := Ideal.Quotient.mk P
  have hq (i : Fin 6) : ((p i).map f).coeff 0 = f (x i) := by rw [coeff_map, h]
  have hu (i : Fin 6) : f (x i) ≠ 0 := ((hx i).map f).ne_zero
  have hh' (k : ℕ) (hk : n < k) : (jetA (fun i => (p i).map f)).coeff k = 0 := by
    rw [← map_jetA_coeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP (hh k hk))
  obtain ⟨J, hJ, hj⟩ := top_relation _ _ hq hu hn hh'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_prod]
  refine Finset.prod_eq_zero hJ ?_
  rw [map_sub, map_mul, map_mul, map_partA, map_partB, map_jetB_coeff, map_jetA_coeff]
  exact hj

end Powers

end ReciprocalFloor.Jet
end

noncomputable section
namespace ReciprocalFloor.Jet

open Finset
variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Fintype J] {m : ℕ}

def truncP (m : ℕ) (d : J → Derivation F H H) (z : H) : Polynomial (V m J H) :=
  PowerSeries.trunc (m+1) (arc m d z)

def prodA (m : ℕ) (d : J → Derivation F H H) (x : Fin 6 → H) (n : ℕ) : V m J H :=
  (jetA (fun i => truncP m d (x i))).coeff n

def prodB (m : ℕ) (d : J → Derivation F H H) (x : Fin 6 → H) (n : ℕ) : V m J H :=
  (jetB (fun i => truncP m d (x i))).coeff n

def formL (m : ℕ) (d : J → Derivation F H H) (x : Fin 6 → H)
    (n : ℕ) (S : Finset (Fin 6)) : V m J H :=
  MvPolynomial.C (partA x S) * prodB m d x n - MvPolynomial.C (partB x S) * prodA m d x n

def adjust (x : Fin 6 → H) (c : H) (S : Finset (Fin 6)) : H :=
  -((c * partA x S - partB x S)⁻¹)

variable (d : J → Derivation F H H)
lemma truncP_coeff (z : H) (n : ℕ) :
    (truncP m d z).coeff n = if n ≤ m then tc m d n z else 0 := by
  simp only [truncP, PowerSeries.coeff_trunc, Nat.lt_succ_iff, coeff_arc]
@[simp] lemma truncP_zero (z : H) :
    (truncP m d z).coeff 0 = MvPolynomial.C z := by simp [truncP_coeff]

variable (x : Fin 6 → H)

lemma prodA_high {n : ℕ} (hn : 6*m < n) : prodA m d x n = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans ?_) hn
  calc
    _ ≤ ∑ _i : Fin 6, m := sum_le_sum fun i _ =>
      Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
    _ = _ := by simp

section
variable [CharZero H]

lemma truncP_prod_low (S : Finset (Fin 6)) {n : ℕ} (hn : n ≤ m) :
    (∏ i ∈ S, truncP m d (x i)).coeff n = tc m d n (partA x S) := by
  rw [← coeff_arcHom, partA, map_prod]
  induction S using Finset.induction_on generalizing n with
  | empty => simp only [prod_empty, Polynomial.coeff_one, PowerSeries.coeff_one]
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ab hab => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [truncP_coeff, ite_eq_left (show ab.1 ≤ m by omega), ih (by omega), coeff_arcHom]

lemma prodA_low {n : ℕ} (hn : n ≤ m) : prodA m d x n = tc m d n (partA x univ) :=
  truncP_prod_low d x univ hn

lemma prodB_low {n : ℕ} (hn : n ≤ m) : prodB m d x n = tc m d n (partB x univ) := by
  rw [prodB, jetB, ← Polynomial.lcoeff_apply, map_sum, ← coeff_arcHom, partB, map_sum, map_sum]
  exact sum_congr rfl fun i _ => truncP_prod_low d x _ hn |>.trans (coeff_arcHom d n _).symm

variable [DecidableEq J] (δ : J → Derivation F H H)
  {y : J → H} (hy : IsTranscendenceBasis F y)
  (hd : ∀ i j, d i (y j) = if i = j then 1 else 0)

include hy hd
lemma substArc_truncP (z : H) :
    Polynomial.map (substArc m δ y).toRingHom (truncP m d z) = truncP m δ z := by
  ext n : 2
  rw [Polynomial.coeff_map, truncP_coeff, truncP_coeff]
  split
  · exact substArc_tc δ d hy hd _ (by assumption) _
  · exact map_zero _

lemma substArc_prodA (n : ℕ) :
    substArc m δ y (prodA m d x n) = prodA m δ x n := by
  unfold prodA
  rw [← AlgHom.coe_toRingHom, map_jetA_coeff]
  congr 3
  funext i
  exact substArc_truncP d δ hy hd (x i)

lemma substArc_prodB (n : ℕ) :
    substArc m δ y (prodB m d x n) = prodB m δ x n := by
  unfold prodB
  rw [← AlgHom.coe_toRingHom, map_jetB_coeff]
  congr 3
  funext i
  exact substArc_truncP d δ hy hd (x i)

lemma substArc_formL (n : ℕ) (S : Finset (Fin 6)) :
    substArc m δ y (formL m d x n S) = formL m δ x n S := by
  simp only [formL, map_sub, map_mul, substArc_C, substArc_prodA d x δ hy hd,
    substArc_prodB d x δ hy hd]
end

open MvPolynomial

lemma hom_tc (n : ℕ) (z : H) : (tc m d n z).IsWeightedHomogeneous wt n := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [tc_zero]; exact isWeightedHomogeneous_C _ _
    | succ n =>
      rw [tc_succ]
      have aux {a : V m J H} {b : H} {k : ℕ} (ha : a.IsWeightedHomogeneous wt k) :
          (C b * a).IsWeightedHomogeneous wt k := by
        simpa only [zero_add] using (isWeightedHomogeneous_C wt b).mul ha
      apply aux
      refine IsWeightedHomogeneous.sum _ _ _ fun j _ =>
        IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
      have hx : (xvar m j a : V m J H).IsWeightedHomogeneous wt (a+1) := by
        unfold xvar
        split
        · exact isWeightedHomogeneous_X _ _ _
        · exact isWeightedHomogeneous_zero _ _ _
      have hh := (aux (b := (a:H)+1) hx).mul (ih (n-a) (by omega) (d j z))
      have := mem_range.mp ha
      rw [show a+1+(n-a) = n+1 by omega, map_add, map_natCast, map_one] at hh
      exact hh

lemma hom_truncP_prod (S : Finset (Fin 6)) (n : ℕ) :
    ((∏ i ∈ S, truncP m d (x i)).coeff n).IsWeightedHomogeneous wt n := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, Polynomial.coeff_one]
    split
    · subst n
      simpa only [map_one] using (isWeightedHomogeneous_C (R:=H) (wt (m:=m) (J:=J)) 1)
    · exact isWeightedHomogeneous_zero _ _ _
  | @insert i S hi ih =>
    rw [prod_insert hi, Polynomial.coeff_mul]
    refine IsWeightedHomogeneous.sum _ _ _ fun ab hab => ?_
    have h : ((truncP m d (x i)).coeff ab.1).IsWeightedHomogeneous wt ab.1 := by
      rw [truncP_coeff]
      split
      · exact hom_tc _ _ _
      · exact isWeightedHomogeneous_zero _ _ _
    exact (Finset.HasAntidiagonal.mem_antidiagonal.mp hab) ▸ h.mul (ih ab.2)

lemma hom_prodA (n : ℕ) : (prodA m d x n).IsWeightedHomogeneous wt n :=
  hom_truncP_prod d x univ n

lemma hom_prodB (n : ℕ) : (prodB m d x n).IsWeightedHomogeneous wt n := by
  rw [prodB, jetB, ← Polynomial.lcoeff_apply, map_sum]
  exact IsWeightedHomogeneous.sum _ _ _ (fun i _ => hom_truncP_prod d x (univ.erase i) n)

lemma hom_formL (n : ℕ) (S : Finset (Fin 6)) :
    (formL m d x n S).IsWeightedHomogeneous wt n := by
  have h := ((isWeightedHomogeneous_C wt (partA x S)).mul (hom_prodB (m:=m) d x n)).sub
    ((isWeightedHomogeneous_C wt (partB x S)).mul (hom_prodA d x n))
  rw [zero_add] at h
  exact h

end ReciprocalFloor.Jet
end
