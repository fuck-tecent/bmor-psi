import Mathlib

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovNonzero

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial

variable {F : Type*} [Field F]

private theorem wu1554_stepanov_isSquare_of_sq_mul_eq_sq
    {K : Type*} [Field K] (f r t : K[X]) (hr : r ≠ 0)
    (h : r ^ 2 * f = t ^ 2) : IsSquare f := by
  have hdiv : r ^ 2 ∣ t ^ 2 := ⟨f, h.symm⟩
  obtain ⟨u, hu⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [h, hu]
  ring

theorem stepanov_sq_mul_eq_const_mul_sq
    (f r s : F[X]) (c : F) (hc : c ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (h : r ^ 2 * f = s ^ 2 * C c) : r = 0 ∧ s = 0 := by
  have hr : r = 0 := by
    by_contra hr
    obtain ⟨a, ha⟩ :=
      IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) c)
        (by decide : 0 < 2)
    apply hf
    apply wu1554_stepanov_isSquare_of_sq_mul_eq_sq
      (f.map (algebraMap F (AlgebraicClosure F)))
      (r.map (algebraMap F (AlgebraicClosure F)))
      (s.map (algebraMap F (AlgebraicClosure F)) * C a)
      (by simpa using hr)
    have hm := congrArg (Polynomial.map (algebraMap F (AlgebraicClosure F))) h
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      mul_pow, ← C_pow, ha] using hm
  refine ⟨hr, ?_⟩
  rw [hr, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  have hs : s ^ 2 = 0 := (mul_eq_zero.mp h.symm).resolve_right (by simpa using hc)
  by_contra hs0
  exact pow_ne_zero 2 hs0 hs

variable [Fintype F]

theorem stepanov_X_card_dvd_pow_sub_const (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.eval 0) := by
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨hprime⟩
  have hd : (X : F[X]) ∣ f - C (f.eval 0) := by
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  have hpow := pow_dvd_pow_of_dvd hd (Fintype.card F)
  have he : (f - C (f.eval 0)) ^ Fintype.card F =
      f ^ Fintype.card F - C (f.eval 0) := by
    rw [hcard, sub_pow_char_pow, ← C_pow, ← hcard, FiniteField.pow_card]
  rwa [he] at hpow

omit [Fintype F] in

private theorem wu1554_stepanov_natDegree_le_pred {r : F[X]} {B : ℕ}
    (hr : r.degree < (B : WithBot ℕ)) : r.natDegree ≤ B - 1 := by
  by_cases hzero : r = 0
  · simp [hzero]
  rw [degree_eq_natDegree hzero] at hr
  have hr' : r.natDegree < B := by exact_mod_cast hr
  omega

theorem stepanov_block_eq_zero_of_X_card_dvd
    (f r s : F[X]) (B : ℕ)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : r.degree < (B : WithBot ℕ)) (hs : s.degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hdiv : X ^ Fintype.card F ∣ r + s * f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have he : 2 * ((Fintype.card F - 1) / 2) + 1 = Fintype.card F := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hp : (f ^ ((Fintype.card F - 1) / 2)) ^ 2 * f =
      f ^ Fintype.card F := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hd₁ : X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * f ^ Fintype.card F := by
    have hd := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hdiv (r - s * f ^ ((Fintype.card F - 1) / 2))) f
    convert hd using 1
    rw [← hp]
    ring
  have hd₂ := dvd_mul_of_dvd_right (stepanov_X_card_dvd_pow_sub_const f) (s ^ 2)
  have hd : X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.eval 0) := by
    convert dvd_add hd₁ hd₂ using 1
    ring
  have hrB := wu1554_stepanov_natDegree_le_pred hr
  have hsB := wu1554_stepanov_natDegree_le_pred hs
  have hdr : (r ^ 2 * f).natDegree ≤ 2 * (B - 1) + f.natDegree := by
    calc
      _ ≤ (r ^ 2).natDegree + f.natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_pow]; omega
  have hds : (s ^ 2 * C (f.eval 0)).natDegree ≤ 2 * (B - 1) + f.natDegree := by
    calc
      _ ≤ (s ^ 2).natDegree + (C (f.eval 0)).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_pow, natDegree_C]; omega
  have hz : r ^ 2 * f - s ^ 2 * C (f.eval 0) = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hd
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt
      ((natDegree_sub_le _ _).trans (max_le hdr hds)) hB
  exact stepanov_sq_mul_eq_const_mul_sq f r s (f.eval 0) hf0 hf (sub_eq_zero.mp hz)

def stepanovAnsatz (f : F[X]) {J : ℕ} (r s : Fin J → F[X]) : F[X] :=
  ∑ j : Fin J,
    (r j + s j * f ^ ((Fintype.card F - 1) / 2)) * X ^ (j.val * Fintype.card F)

private theorem wu1554_stepanovAnsatz_succ (f : F[X]) {J : ℕ}
    (r s : Fin (J + 1) → F[X]) :
    stepanovAnsatz f r s =
      r 0 + s 0 * f ^ ((Fintype.card F - 1) / 2) +
        stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) *
          X ^ Fintype.card F := by
  simp [stepanovAnsatz, Fin.sum_univ_succ, Nat.add_mul, pow_add, Finset.sum_mul,
    mul_assoc]

theorem stepanovAnsatz_coefficients_eq_zero
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hz : stepanovAnsatz f r s = 0) : ∀ j, r j = 0 ∧ s j = 0 := by
  induction J with
  | zero => intro j; exact Fin.elim0 j
  | succ J ih =>
      rw [wu1554_stepanovAnsatz_succ] at hz
      have hdiv : X ^ Fintype.card F ∣
          r 0 + s 0 * f ^ ((Fintype.card F - 1) / 2) := by
        rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      have hzero := stepanov_block_eq_zero_of_X_card_dvd
        f (r 0) (s 0) B hq hf0 hf (hr 0) (hs 0) hB hdiv
      have htail :
          stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) = 0 := by
        have ht :
            stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) *
              X ^ Fintype.card F = 0 := by
          simpa only [hzero.1, hzero.2, zero_mul, zero_add] using hz
        exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ X_ne_zero)
      have ht := ih (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ)
        (fun j => hr j.succ) (fun j => hs j.succ) htail
      intro j
      exact Fin.cases hzero (fun i => ht i) j

theorem stepanovAnsatz_ne_zero
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hne : ∃ j, r j ≠ 0 ∨ s j ≠ 0) : stepanovAnsatz f r s ≠ 0 := by
  intro hz
  have hall := stepanovAnsatz_coefficients_eq_zero f r s hq hf0 hf hr hs hB hz
  obtain ⟨j, hj⟩ := hne
  exact hj.elim (fun h => h (hall j).1) (fun h => h (hall j).2)

theorem stepanov_pow_mul_ansatz_ne_zero
    (f : F[X]) (ell : ℕ) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hne : ∃ j, r j ≠ 0 ∨ s j ≠ 0) :
    f ^ ell * stepanovAnsatz f r s ≠ 0 := by
  have hfne : f ≠ 0 := by
    intro hz
    apply hf0
    simp [hz]
  exact mul_ne_zero (pow_ne_zero ell hfne)
    (stepanovAnsatz_ne_zero f r s hq hf0 hf hr hs hB hne)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovHasse

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial

theorem stepanov_pow_dvd_hasseDeriv_mul_pow
    {R : Type*} [CommRing R] (f g : R[X]) (n k : ℕ) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      by_cases hkn : n + 1 ≤ k
      · simp [Nat.sub_eq_zero_of_le hkn]
      have hkn' : k ≤ n := by omega
      rw [pow_succ, ← mul_assoc, hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hj : ij.2 = 0
      · have hi : ij.1 = k := by omega
        simp only [hj, hi, hasseDeriv_zero, LinearMap.id_apply]
        have he : n + 1 - k = (n - k) + 1 := by omega
        rw [he, pow_succ]
        exact mul_dvd_mul_right (ih k) f
      · have he : n + 1 - k ≤ n - ij.1 := by omega
        exact dvd_mul_of_dvd_left ((pow_dvd_pow f he).trans (ih ij.1)) _

variable {F : Type*} [Field F]

private theorem wu1552_stepanov_hasse_div_mul (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (g : F[X]) :
    (hasseDeriv k (g * f ^ n) / f ^ (n - k)) * f ^ (n - k) =
      hasseDeriv k (g * f ^ n) := by
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hf)
    (stepanov_pow_dvd_hasseDeriv_mul_pow f g n k)

def stepanovHasseOperator (f : F[X]) (hf : f ≠ 0) (n k : ℕ) :
    F[X] →ₗ[F] F[X] where
  toFun g := hasseDeriv k (g * f ^ n) / f ^ (n - k)
  map_add' g h := by
    apply mul_right_cancel₀ (pow_ne_zero (n - k) hf)
    rw [wu1552_stepanov_hasse_div_mul f hf]
    simp only [add_mul, wu1552_stepanov_hasse_div_mul f hf, map_add]
  map_smul' c g := by
    apply mul_right_cancel₀ (pow_ne_zero (n - k) hf)
    rw [wu1552_stepanov_hasse_div_mul f hf]
    simp only [RingHom.id_apply, smul_mul_assoc, wu1552_stepanov_hasse_div_mul f hf, map_smul]

theorem stepanovHasseOperator_spec (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      stepanovHasseOperator f hf n k g * f ^ (n - k) :=
  (wu1552_stepanov_hasse_div_mul f hf n k g).symm

theorem stepanovHasseOperator_natDegree_le (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (hkn : k ≤ n) (hm : 1 ≤ f.natDegree) (g : F[X]) :
    (stepanovHasseOperator f hf n k g).natDegree ≤
      g.natDegree + k * (f.natDegree - 1) := by
  by_cases hq : stepanovHasseOperator f hf n k g = 0
  · simp only [hq, natDegree_zero, zero_le]
  have hg : g ≠ 0 := by
    intro hg
    apply hq
    rw [hg, map_zero]
  have hd := natDegree_hasseDeriv_le (g * f ^ n) k
  rw [stepanovHasseOperator_spec f hf n k g,
    natDegree_mul hq (pow_ne_zero _ hf),
    natDegree_mul hg (pow_ne_zero _ hf), natDegree_pow, natDegree_pow] at hd
  have hkm : k ≤ g.natDegree + n * f.natDegree := by nlinarith
  have hnm : (n - k) * f.natDegree + k * f.natDegree = n * f.natDegree := by
    rw [← add_mul, Nat.sub_add_cancel hkn]
  have hkm' : k * (f.natDegree - 1) + k = k * f.natDegree := by
    calc
      k * (f.natDegree - 1) + k = k * ((f.natDegree - 1) + 1) := by ring
      _ = k * f.natDegree := by rw [Nat.sub_add_cancel hm]
  have hsub := Nat.sub_add_cancel hkm
  omega

theorem stepanovHasseOperator_degree_lt (f : F[X]) (hf : f ≠ 0)
    (n k B : ℕ) (hkn : k ≤ n) (hm : 1 ≤ f.natDegree)
    (g : F[X]) (hg : g.degree < (B : WithBot ℕ)) :
    (stepanovHasseOperator f hf n k g).degree <
      ((B + k * (f.natDegree - 1) : ℕ) : WithBot ℕ) := by
  by_cases hq : stepanovHasseOperator f hf n k g = 0
  · rw [hq, degree_zero]
    exact WithBot.bot_lt_coe _
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hq
    rw [hg0, map_zero]
  rw [degree_eq_natDegree hg0] at hg
  rw [degree_eq_natDegree hq]
  exact_mod_cast lt_of_le_of_lt
    (stepanovHasseOperator_natDegree_le f hf n k hkn hm g)
    (Nat.add_lt_add_right (WithBot.coe_lt_coe.mp hg) _)

theorem stepanov_hasse_vanishing_iff_pow_dvd
    {R : Type*} [CommRing R] (h : R[X]) (x : R) (ell : ℕ) :
    (∀ k < ell, (hasseDeriv k h).eval x = 0) ↔
      (X - C x) ^ ell ∣ h := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simp only [← taylor_apply, taylor_coeff]

theorem stepanov_sum_rootMultiplicity_le (h : F[X]) (s : Finset F) :
    ∑ x ∈ s, h.rootMultiplicity x ≤ h.natDegree := by
  classical
  calc
    ∑ x ∈ s, h.rootMultiplicity x = ∑ x ∈ s, h.roots.count x := by
      simp only [count_roots]
    _ ≤ ∑ x ∈ s ∪ h.roots.toFinset, h.roots.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (by intros; exact Nat.zero_le _)
    _ = ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ hx
      exact Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using hx)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

theorem stepanov_sum_hasse_orders_le (h : F[X]) (hh : h ≠ 0)
    (s : Finset F) (orders : F → ℕ)
    (hv : ∀ x ∈ s, ∀ k < orders x, (hasseDeriv k h).eval x = 0) :
    ∑ x ∈ s, orders x ≤ h.natDegree := by
  calc
    ∑ x ∈ s, orders x ≤ ∑ x ∈ s, h.rootMultiplicity x := by
      apply Finset.sum_le_sum
      intro x hx
      exact (le_rootMultiplicity_iff hh).mpr
        ((stepanov_hasse_vanishing_iff_pow_dvd h x (orders x)).mp (hv x hx))
    _ ≤ h.natDegree := stepanov_sum_rootMultiplicity_le h s

theorem stepanov_card_mul_hasse_order_le (h : F[X]) (hh : h ≠ 0)
    (s : Finset F) (ell : ℕ)
    (hv : ∀ x ∈ s, ∀ k < ell, (hasseDeriv k h).eval x = 0) :
    s.card * ell ≤ h.natDegree := by
  simpa using
    stepanov_sum_hasse_orders_le h hh s (fun _ ↦ ell) hv

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovConstraints

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial Finset Module

variable {F : Type*} [Field F]

def stepanovConstraint (f : F[X]) (hf : f ≠ 0) (ell e : ℕ) (a : F)
    (k : ℕ) {J : ℕ} (r s : Fin J → F[X]) : F[X] :=
  ∑ j, (stepanovHasseOperator f hf ell k (r j) +
    a • stepanovHasseOperator f hf (ell + e) k (s j)) * X ^ j.val

theorem stepanovConstraint_degree_lt (f : F[X]) (hf : f ≠ 0)
    (ell e B J k : ℕ) (a : F) (hk : k ≤ ell) (hm : 1 ≤ f.natDegree)
    (hJ : 0 < J) (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (stepanovConstraint f hf ell e a k r s).degree <
      ((B + k * (f.natDegree - 1) + (J - 1) : ℕ) : WithBot ℕ) := by
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro j _
  apply mem_degreeLT.mpr
  rw [degree_mul_X_pow]
  have hr' := stepanovHasseOperator_degree_lt f hf ell k B hk hm (r j) (hr j)
  have hs' := stepanovHasseOperator_degree_lt f hf (ell + e) k B
    (by omega) hm (s j) (hs j)
  have hd := (degree_add_le _ _).trans_lt
    (max_lt hr' ((degree_smul_le a _).trans_lt hs'))
  calc
    _ < ((B + k * (f.natDegree - 1) : ℕ) : WithBot ℕ) + (j.val : WithBot ℕ) :=
      WithBot.add_lt_add_right (by simp) hd
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left (show j.val ≤ J - 1 by omega) _

abbrev StepanovCoefficients (F : Type*) [Field F] (J B : ℕ) :=
  Fin J → degreeLT F B × degreeLT F B

def stepanovConstraintMap (f : F[X]) (hf : f ≠ 0)
    (ell e B J : ℕ) (a : F) (hm : 1 ≤ f.natDegree) (hJ : 0 < J) :
    StepanovCoefficients F J B →ₗ[F]
      (k : Fin ell) → degreeLT F (B + k.val * (f.natDegree - 1) + (J - 1)) where
  toFun v k := ⟨stepanovConstraint f hf ell e a k.val
      (fun j => (v j).1) (fun j => (v j).2),
    mem_degreeLT.mpr (stepanovConstraint_degree_lt f hf ell e B J k.val a
      (Nat.le_of_lt k.is_lt) hm hJ _ _
      (fun j => mem_degreeLT.mp (v j).1.property)
      (fun j => mem_degreeLT.mp (v j).2.property))⟩
  map_add' v w := by
    funext k
    apply Subtype.ext
    simp only [stepanovConstraint, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, map_add, smul_add, add_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  map_smul' c v := by
    funext k
    apply Subtype.ext
    simp only [stepanovConstraint, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Submodule.coe_smul, map_smul, RingHom.id_apply,
      Finset.smul_sum, smul_comm a c]
    apply sum_congr rfl
    intro j _
    rw [← smul_mul_assoc, smul_add]

theorem stepanovCoefficients_finrank (J B : ℕ) :
    finrank F (StepanovCoefficients F J B) = 2 * J * B := by
  have hB : finrank F (degreeLT F B) = B := by
    simpa using (finrank_eq_card_basis (degreeLT.basis F B))
  simp only [StepanovCoefficients, finrank_pi_fintype, finrank_prod, hB, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast
  ring

theorem stepanovConstraints_finrank (ell B J m : ℕ) :
    finrank F ((k : Fin ell) → degreeLT F (B + k.val * (m - 1) + (J - 1))) =
      ∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) := by
  rw [finrank_pi_fintype]
  apply sum_congr rfl
  intro k _
  simpa using (finrank_eq_card_basis
    (degreeLT.basis F (B + k.val * (m - 1) + (J - 1))))

theorem stepanov_exists_coefficients (f : F[X]) (hf : f ≠ 0)
    (ell e B J : ℕ) (a : F) (hm : 1 ≤ f.natDegree) (hJ : 0 < J)
    (hcount : (∑ k : Fin ell, (B + k.val * (f.natDegree - 1) + (J - 1))) <
      2 * J * B) :
    ∃ r s : Fin J → F[X],
      (∀ j, (r j).degree < (B : WithBot ℕ)) ∧
      (∀ j, (s j).degree < (B : WithBot ℕ)) ∧
      (∃ j, r j ≠ 0 ∨ s j ≠ 0) ∧
      ∀ k < ell, stepanovConstraint f hf ell e a k r s = 0 := by
  classical
  let L := stepanovConstraintMap f hf ell e B J a hm hJ
  have hn : ¬ Function.Injective L := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    rw [stepanovCoefficients_finrank, stepanovConstraints_finrank] at hd
    exact (not_lt_of_ge hd) hcount
  have hex : ∃ v, L v = 0 ∧ v ≠ 0 := by
    by_contra h
    apply hn
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv'
    exact h ⟨v, hv, hv'⟩
  obtain ⟨v, hv, hv0⟩ := hex
  refine ⟨(fun j => (v j).1), (fun j => (v j).2),
    (fun j => mem_degreeLT.mp (v j).1.property),
    (fun j => mem_degreeLT.mp (v j).2.property), ?_, ?_⟩
  · by_contra hn
    apply hv0
    funext j
    apply Prod.ext <;> apply Subtype.ext
    · by_contra h
      exact hn ⟨j, Or.inl h⟩
    · by_contra h
      exact hn ⟨j, Or.inr h⟩
  · intro k hk
    have he := congrArg (fun w => ((w ⟨k, hk⟩ :
      degreeLT F (B + k * (f.natDegree - 1) + (J - 1))) : F[X])) hv
    exact he

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovVanishing

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem stepanov_hasseDeriv_X_card_mul (j k : ℕ)
    (hk : 0 < k) (hkq : k < Fintype.card F) :
    hasseDeriv k ((X : F[X]) ^ (j * Fintype.card F)) = 0 := by
  have hd := stepanov_X_card_dvd_pow_sub_const (((X : F[X]) + C 1) ^ j)
  have hc := (X_pow_dvd_iff.mp hd) k hkq
  have ht : (taylor (1 : F) (X ^ (j * Fintype.card F))).coeff k = 0 := by
    simpa [taylor_X_pow, pow_mul, coeff_sub, coeff_C, coeff_one, Nat.ne_of_gt hk]
      using hc
  have hchoose : ((j * Fintype.card F).choose k : F) = 0 := by
    rw [taylor_coeff, X_pow_eq_monomial, hasseDeriv_monomial] at ht
    simpa using ht
  rw [X_pow_eq_monomial, hasseDeriv_monomial, hchoose, zero_mul, monomial_zero_right]

theorem stepanov_hasseDeriv_mul_X_card_mul (g : F[X]) (j k : ℕ)
    (hkq : k < Fintype.card F) :
    hasseDeriv k (g * X ^ (j * Fintype.card F)) =
      hasseDeriv k g * X ^ (j * Fintype.card F) := by
  classical
  rw [hasseDeriv_mul, Finset.sum_eq_single (k, 0)]
  · simp
  · intro ij hij hne
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hj : 0 < ij.2 := by
      by_contra hn
      have hz : ij.2 = 0 := by omega
      apply hne
      apply Prod.ext <;> simp_all
    rw [stepanov_hasseDeriv_X_card_mul j ij.2 hj (by omega), mul_zero]
  · simp

theorem stepanov_hasseDeriv_pow_mul_ansatz
    (f : F[X]) (hf : f ≠ 0) (ell k : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (hk : k ≤ ell) (hkq : k < Fintype.card F) :
    hasseDeriv k (f ^ ell * stepanovAnsatz f r s) =
      f ^ (ell - k) *
        ∑ j : Fin J,
          (stepanovHasseOperator f hf ell k (r j) +
            stepanovHasseOperator f hf (ell + (Fintype.card F - 1) / 2) k (s j) *
              f ^ ((Fintype.card F - 1) / 2)) * X ^ (j.val * Fintype.card F) := by
  classical
  have he : ell + (Fintype.card F - 1) / 2 - k =
      ell - k + (Fintype.card F - 1) / 2 := by omega
  simp only [stepanovAnsatz, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hblock :
      f ^ ell * ((r j + s j * f ^ ((Fintype.card F - 1) / 2)) *
        X ^ (j.val * Fintype.card F)) =
      (r j * f ^ ell + s j * f ^ (ell + (Fintype.card F - 1) / 2)) *
        X ^ (j.val * Fintype.card F) := by
    rw [pow_add]
    ring
  rw [hblock, stepanov_hasseDeriv_mul_X_card_mul _ _ _ hkq, map_add,
    stepanovHasseOperator_spec f hf ell k,
    stepanovHasseOperator_spec f hf (ell + (Fintype.card F - 1) / 2) k,
    he, pow_add]
  ring

theorem stepanov_hasseDeriv_pow_mul_ansatz_eval
    (f : F[X]) (hf : f ≠ 0) (ell k : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (a x : F)
    (hk : k < ell) (hell : ell ≤ Fintype.card F)
    (hx : f.eval x ^ ((Fintype.card F - 1) / 2) = a) :
    (hasseDeriv k (f ^ ell * stepanovAnsatz f r s)).eval x =
      f.eval x ^ (ell - k) *
        (stepanovConstraint f hf ell ((Fintype.card F - 1) / 2) a k r s).eval x := by
  rw [stepanov_hasseDeriv_pow_mul_ansatz f hf ell k r s (Nat.le_of_lt hk)
    (lt_of_lt_of_le hk hell)]
  simp only [stepanovConstraint, eval_mul, eval_pow, eval_finsetSum, eval_add,
    eval_X, eval_smul, smul_eq_mul, hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_comm j.val, pow_mul, FiniteField.pow_card]
  ring

omit [Fintype F] in

theorem stepanov_hasseDeriv_pow_mul_eval_zero
    (f g : F[X]) (ell k : ℕ) (x : F) (hk : k < ell) (hx : f.eval x = 0) :
    (hasseDeriv k (f ^ ell * g)).eval x = 0 := by
  obtain ⟨u, hu⟩ := stepanov_pow_dvd_hasseDeriv_mul_pow f g ell k
  rw [mul_comm (f ^ ell) g, hu, eval_mul, eval_pow, hx,
    zero_pow (by omega : ell - k ≠ 0), zero_mul]

theorem stepanov_constraints_imply_hasse_vanishing
    (f : F[X]) (hf : f ≠ 0) (ell : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (a : F) (hell : ell ≤ Fintype.card F)
    (hc : ∀ k < ell,
      stepanovConstraint f hf ell ((Fintype.card F - 1) / 2) a k r s = 0) :
    ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((Fintype.card F - 1) / 2) = a →
      ∀ k < ell, (hasseDeriv k (f ^ ell * stepanovAnsatz f r s)).eval x = 0 := by
  intro x hx k hk
  rcases hx with hx | hx
  · exact stepanov_hasseDeriv_pow_mul_eval_zero f (stepanovAnsatz f r s) ell k x hk hx
  · rw [stepanov_hasseDeriv_pow_mul_ansatz_eval f hf ell k r s a x hk hell hx,
      hc k hk, eval_zero, mul_zero]

omit [Fintype F] in

private theorem wu1555_stepanov_degree_mul_lt_add_natDegree
    (p g : F[X]) (B : ℕ) (hp : p.degree < (B : WithBot ℕ)) :
    (p * g).degree < ((B + g.natDegree : ℕ) : WithBot ℕ) := by
  calc
    (p * g).degree ≤ p.degree + g.degree := degree_mul_le p g
    _ ≤ p.degree + (g.natDegree : WithBot ℕ) := by
      exact add_le_add le_rfl degree_le_natDegree
    _ < (B : WithBot ℕ) + (g.natDegree : WithBot ℕ) :=
      WithBot.add_lt_add_right (by simp) hp
    _ = _ := by rw [Nat.cast_add]

theorem stepanovAnsatz_degree_lt
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (stepanovAnsatz f r s).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F : ℕ) : WithBot ℕ) := by
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro j _
  apply mem_degreeLT.mpr
  have hr' : (r j).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) := by
    apply (hr j).trans_le
    exact_mod_cast Nat.le_add_right B ((Fintype.card F - 1) / 2 * f.natDegree)
  have hs' : (s j * f ^ ((Fintype.card F - 1) / 2)).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) := by
    simpa only [natDegree_pow] using
      wu1555_stepanov_degree_mul_lt_add_natDegree (s j)
        (f ^ ((Fintype.card F - 1) / 2)) B (hs j)
  have hd := (degree_add_le _ _).trans_lt (max_lt hr' hs')
  rw [degree_mul_X_pow]
  calc
    _ < ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) +
        ((j.val * Fintype.card F : ℕ) : WithBot ℕ) :=
      WithBot.add_lt_add_right WithBot.coe_ne_bot hd
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left
        (Nat.mul_le_mul_right (Fintype.card F) (show j.val ≤ J - 1 by omega)) _

theorem stepanov_pow_mul_ansatz_degree_lt
    (f : F[X]) (ell : ℕ) {J B : ℕ} (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (f ^ ell * stepanovAnsatz f r s).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F + ell * f.natDegree : ℕ) : WithBot ℕ) := by
  rw [mul_comm]
  simpa only [natDegree_pow] using
    wu1555_stepanov_degree_mul_lt_add_natDegree (stepanovAnsatz f r s) (f ^ ell)
      (B + (Fintype.card F - 1) / 2 * f.natDegree + (J - 1) * Fintype.card F)
      (stepanovAnsatz_degree_lt f r s hr hs)

theorem stepanov_exists_auxiliary_polynomial
    (f : F[X]) (ell B J : ℕ) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 1 ≤ f.natDegree) (hJ : 0 < J) (hell : ell ≤ Fintype.card F)
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hcount : (∑ k : Fin ell, (B + k.val * (f.natDegree - 1) + (J - 1))) <
      2 * J * B) :
    ∃ h : F[X], h ≠ 0 ∧
      h.degree < ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F + ell * f.natDegree : ℕ) : WithBot ℕ) ∧
      ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((Fintype.card F - 1) / 2) = a →
        ∀ k < ell, (hasseDeriv k h).eval x = 0 := by
  have hfne : f ≠ 0 := by
    intro hz
    apply hf0
    simp [hz]
  obtain ⟨r, s, hr, hs, hne, hc⟩ :=
    stepanov_exists_coefficients f hfne ell ((Fintype.card F - 1) / 2) B J a hm hJ hcount
  exact ⟨f ^ ell * stepanovAnsatz f r s,
    stepanov_pow_mul_ansatz_ne_zero f ell r s hq hf0 hf hr hs hB hne,
    stepanov_pow_mul_ansatz_degree_lt f ell r s hr hs,
    stepanov_constraints_imply_hasse_vanishing f hfne ell r s a hell hc⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovParameters

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial

def stepanovEll (q : ℕ) : ℕ := ⌈Real.sqrt (q : ℝ)⌉₊

def stepanovB (q m : ℕ) : ℕ := ⌈((q : ℝ) - m) / 2⌉₊

def stepanovJ (q m ell : ℕ) : ℕ :=
  ⌈(ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q⌉₊

theorem stepanov_equation_count_real (ell B J m : ℕ)
    (hell : 0 < ell) (hJ : 0 < J) (hm : 1 ≤ m) :
    ((∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) : ℕ) : ℝ) =
      (ell : ℝ) * (B + J - 1) +
        (ell : ℝ) * (ell - 1) / 2 * (m - 1) := by
  have hsum : (∑ k : Fin ell, (k.val : ℝ)) * 2 =
      (ell : ℝ) * (ell - 1) := by
    have h := Finset.sum_range_id_mul_two ell
    rw [← Fin.sum_univ_eq_sum_range] at h
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hell)), Nat.cast_one] using h'
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hJ)),
    Nat.cast_sub hm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem stepanovEll_bounds {q : ℕ} (hq : 18 < q) :
    0 < stepanovEll q ∧ 3 * stepanovEll q ≤ q ∧ q ≤ stepanovEll q ^ 2 := by
  have hqR : (19 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hs2 := Real.sq_sqrt hq0
  have helo := Nat.le_ceil (Real.sqrt (q : ℝ))
  have hehi := Nat.ceil_lt_add_one hs0
  have hsbound : Real.sqrt (q : ℝ) + 1 ≤ (q : ℝ) / 3 := by
    have hsq : (q : ℝ) ≤ ((q : ℝ) / 3 - 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqR) hq0]
    nlinarith
  have helpos : 0 < stepanovEll q := by
    apply Nat.ceil_pos.mpr
    positivity
  refine ⟨helpos, ?_, ?_⟩
  · have : (3 : ℝ) * stepanovEll q ≤ q := by
      dsimp [stepanovEll]
      linarith
    exact_mod_cast this
  · have : (q : ℝ) ≤ (stepanovEll q : ℝ) ^ 2 := by
      dsimp [stepanovEll]
      nlinarith
    exact_mod_cast this

theorem stepanovB_bounds {q m : ℕ} (hmq : m < q) :
    0 < stepanovB q m ∧
      ((q : ℝ) - m) / 2 ≤ stepanovB q m ∧
      (stepanovB q m : ℝ) < ((q : ℝ) - m) / 2 + 1 ∧
      2 * (stepanovB q m - 1) + m < q := by
  have hmqR : (m : ℝ) < q := by exact_mod_cast hmq
  have ht : 0 < ((q : ℝ) - m) / 2 := by linarith
  have hpos : 0 < stepanovB q m := Nat.ceil_pos.mpr ht
  have hlo := Nat.le_ceil (((q : ℝ) - m) / 2)
  have hhi := Nat.ceil_lt_add_one (le_of_lt ht)
  refine ⟨hpos, hlo, hhi, ?_⟩
  have hcast : ((stepanovB q m - 1 : ℕ) : ℝ) = stepanovB q m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos)), Nat.cast_one]
  have : (2 : ℝ) * ((stepanovB q m - 1 : ℕ) : ℝ) + m < q := by
    rw [hcast]
    dsimp [stepanovB]
    linarith
  exact_mod_cast this

theorem stepanov_parameters_count {q m ell : ℕ}
    (hm : 3 ≤ m) (hmq : 6 * m < q)
    (hell : 0 < ell) (hellq : 3 * ell ≤ q) :
    0 < stepanovJ q m ell ∧
      (∑ k : Fin ell,
        (stepanovB q m + k.val * (m - 1) + (stepanovJ q m ell - 1))) <
        2 * stepanovJ q m ell * stepanovB q m := by
  let B := stepanovB q m
  let J := stepanovJ q m ell
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmqR : (6 : ℝ) * m < q := by exact_mod_cast hmq
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hellqR : (3 : ℝ) * ell ≤ q := by exact_mod_cast hellq
  have hu : 0 < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q := by positivity
  have hJ : 0 < J := Nat.ceil_pos.mpr hu
  have hJlo : (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q ≤ J :=
    Nat.le_ceil _
  obtain ⟨_, hBlo, hBhi, _⟩ := stepanovB_bounds (show m < q by omega)
  change ((q : ℝ) - m) / 2 ≤ (B : ℝ) at hBlo
  change (B : ℝ) < ((q : ℝ) - m) / 2 + 1 at hBhi
  have hJshift : 0 ≤ (J : ℝ) - (ell : ℝ) / 2 := by
    have : 0 ≤ (ell : ℝ) ^ 2 * m / q := by positivity
    linarith
  have hhalf : (q : ℝ) / 2 ≤ q - m - ell := by linarith
  have hshiftq : (ell : ℝ) ^ 2 * m ≤ ((J : ℝ) - (ell : ℝ) / 2) * q :=
    (div_le_iff₀ hq).mp (by linarith)
  have hshift := mul_le_mul_of_nonneg_left hhalf hJshift
  have hdimension :
      (ell : ℝ) * (((q : ℝ) - m) / 2 + J) +
        (ell : ℝ) ^ 2 / 2 * (m - 1) ≤ (J : ℝ) * (q - m) := by
    nlinarith only [hshiftq, hshift]
  have hcountReal := stepanov_equation_count_real ell B J m hell hJ (by omega)
  have hupper :
      ((∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) : ℕ) : ℝ) <
        (ell : ℝ) * (((q : ℝ) - m) / 2 + J) +
          (ell : ℝ) ^ 2 / 2 * (m - 1) := by
    have hmul := mul_lt_mul_of_pos_left hBhi hellR
    have hpay : 0 ≤ (ell : ℝ) * (m - 1) :=
      mul_nonneg (le_of_lt hellR) (by linarith)
    nlinarith only [hcountReal, hmul, hpay]
  have hlower : (J : ℝ) * (q - m) ≤ 2 * J * B := by
    have hmul := mul_le_mul_of_nonneg_left hBlo (show 0 ≤ (2 : ℝ) * J by positivity)
    nlinarith only [hmul]
  refine ⟨hJ, ?_⟩
  have := hupper.trans_le (hdimension.trans hlower)
  exact_mod_cast this

theorem stepanov_parameters_degree {q m ell : ℕ}
    (hm : 3 ≤ m) (hmq : 6 * m < q)
    (hell : 0 < ell) (hellq : 3 * ell ≤ q) (hqsq : q ≤ ell ^ 2) :
    ((stepanovB q m + (q - 1) / 2 * m + (stepanovJ q m ell - 1) * q +
      ell * m : ℕ) : ℝ) <
      (ell : ℝ) * ((q : ℝ) / 2 + 2 * m * ell) := by
  let B := stepanovB q m
  let J := stepanovJ q m ell
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hellqR : (3 : ℝ) * ell ≤ q := by exact_mod_cast hellq
  have hqsqR : (q : ℝ) ≤ (ell : ℝ) ^ 2 := by exact_mod_cast hqsq
  have hu : 0 < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q := by positivity
  have hJ : 0 < J := Nat.ceil_pos.mpr hu
  have hJhi : (J : ℝ) < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q + 1 :=
    Nat.ceil_lt_add_one (le_of_lt hu)
  have hBhi : (B : ℝ) < ((q : ℝ) - m) / 2 + 1 :=
    (stepanovB_bounds (show m < q by omega)).2.2.1
  have hJmul : ((J : ℝ) - 1) * q <
      (ell : ℝ) / 2 * q + (ell : ℝ) ^ 2 * m := by
    have h := (lt_div_iff₀ hq).mp
      (show (J : ℝ) - 1 - (ell : ℝ) / 2 < (ell : ℝ) ^ 2 * m / q by linarith)
    nlinarith only [h]
  have hhalf : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (show 2 * ((q - 1) / 2) ≤ q by omega)
  have hhalfM := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ m by positivity)
  have hellM := mul_le_mul_of_nonneg_right hellqR (show (0 : ℝ) ≤ m by positivity)
  have hmqnonneg : 0 ≤ (q : ℝ) * (m - 3) := by positivity
  have hD :
      ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) =
        (B : ℝ) + (((q - 1) / 2 : ℕ) : ℝ) * m +
          ((J : ℝ) - 1) * q + (ell : ℝ) * m := by
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hJ))]
    rfl
  have hbudget :
      ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) <
        (m : ℝ) * q + (ell : ℝ) * q / 2 + (ell : ℝ) ^ 2 * m := by
    nlinarith only [hD, hBhi, hJmul, hhalfM, hellM, hmqnonneg, hmR]
  have hsqM := mul_le_mul_of_nonneg_right hqsqR (show (0 : ℝ) ≤ m by positivity)
  change ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) < _
  nlinarith only [hbudget, hsqM]

structure StepanovParameterBounds (q m ell B J : ℕ) : Prop where
  ell_pos : 0 < ell
  ell_le_card : ell ≤ q
  three_mul_ell_le : 3 * ell ≤ q
  card_le_ell_sq : q ≤ ell ^ 2
  B_pos : 0 < B
  J_pos : 0 < J
  coefficient_bound : 2 * (B - 1) + m < q
  equation_count_lt :
    (∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1))) < 2 * J * B
  degree_budget :
    ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) <
      (ell : ℝ) * ((q : ℝ) / 2 + 2 * m * ell)

theorem stepanov_integer_parameters (q m : ℕ) (hm : 3 ≤ m) (hmq : 6 * m < q) :
    StepanovParameterBounds q m (stepanovEll q) (stepanovB q m)
      (stepanovJ q m (stepanovEll q)) := by
  obtain ⟨hell, hellq, hqsq⟩ := stepanovEll_bounds (show 18 < q by omega)
  obtain ⟨hB, _, _, hBq⟩ := stepanovB_bounds (show m < q by omega)
  obtain ⟨hJ, hcount⟩ := stepanov_parameters_count hm hmq hell hellq
  exact ⟨hell, by omega, hellq, hqsq, hB, hJ, hBq, hcount,
    stepanov_parameters_degree hm hmq hell hellq hqsq⟩

theorem stepanov_exists_auxiliary_polynomial_of_large_card
    {F : Type*} [Field F] [Fintype F] (f : F[X]) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    let q := Fintype.card F
    let ell := stepanovEll q
    let B := stepanovB q f.natDegree
    let J := stepanovJ q f.natDegree ell
    ∃ h : F[X], h ≠ 0 ∧
      h.degree < ((B + (q - 1) / 2 * f.natDegree +
        (J - 1) * q + ell * f.natDegree : ℕ) : WithBot ℕ) ∧
      (h.natDegree : ℝ) < (ell : ℝ) * ((q : ℝ) / 2 + 2 * f.natDegree * ell) ∧
      ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((q - 1) / 2) = a →
        ∀ k < ell, (hasseDeriv k h).eval x = 0 := by
  dsimp only
  have hp := stepanov_integer_parameters (Fintype.card F) f.natDegree hm hmq
  obtain ⟨h, hnz, hdeg, hvan⟩ := stepanov_exists_auxiliary_polynomial f
    (stepanovEll (Fintype.card F)) (stepanovB (Fintype.card F) f.natDegree)
    (stepanovJ (Fintype.card F) f.natDegree (stepanovEll (Fintype.card F)))
    a hq hf0 hf (by omega) hp.J_pos hp.ell_le_card hp.coefficient_bound
    hp.equation_count_lt
  refine ⟨h, hnz, hdeg, ?_, hvan⟩
  have hnat := (natDegree_lt_iff_degree_lt hnz).mpr hdeg
  have hreal :
      (h.natDegree : ℝ) <
        ((stepanovB (Fintype.card F) f.natDegree +
          (Fintype.card F - 1) / 2 * f.natDegree +
          (stepanovJ (Fintype.card F) f.natDegree (stepanovEll (Fintype.card F)) - 1) *
            Fintype.card F + stepanovEll (Fintype.card F) * f.natDegree : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans hp.degree_budget

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryStepanovPointCount

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def stepanovLocus (f : F[X]) (a : F) : Finset F :=
  Finset.univ.filter fun x => f.eval x = 0 ∨
    f.eval x ^ ((Fintype.card F - 1) / 2) = a

theorem stepanov_locus_card_lt (f : F[X]) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    ((stepanovLocus f a).card : ℝ) < (Fintype.card F : ℝ) / 2 +
      2 * f.natDegree * stepanovEll (Fintype.card F) := by
  classical
  obtain ⟨h, hnz, _, hdeg, hvan⟩ :=
    stepanov_exists_auxiliary_polynomial_of_large_card f a hq hf0 hf hm hmq
  have hroot := stepanov_card_mul_hasse_order_le h hnz (stepanovLocus f a)
    (stepanovEll (Fintype.card F)) (fun x hx => hvan x
      (by simpa only [stepanovLocus, mem_filter, mem_univ, true_and] using hx))
  have hell := (stepanov_integer_parameters (Fintype.card F) f.natDegree hm hmq).ell_pos
  have hrootR : ((stepanovLocus f a).card : ℝ) *
      (stepanovEll (Fintype.card F) : ℝ) ≤ h.natDegree := by exact_mod_cast hroot
  have hellR : (0 : ℝ) < stepanovEll (Fintype.card F) := by exact_mod_cast hell
  nlinarith

omit [DecidableEq F] in

private theorem wu1557_stepanov_char_ne_two (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h
  have hc := FiniteField.even_card_of_char_two h
  obtain ⟨k, hk⟩ := hq
  omega

private theorem wu1557_stepanov_quadraticChar_locus_bounds (f : F[X])
    (hq : Odd (Fintype.card F)) (x : F) :
    (quadraticChar F (f.eval x) : ℝ) ≤
        2 * (if x ∈ stepanovLocus f 1 then 1 else 0 : ℝ) - 1 ∧
      1 - 2 * (if x ∈ stepanovLocus f (-1) then 1 else 0 : ℝ) ≤
        (quadraticChar F (f.eval x) : ℝ) := by
  classical
  have he : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hp := quadraticChar_eq_pow_of_char_ne_two' (wu1557_stepanov_char_ne_two hq) (f.eval x)
  rw [he] at hp
  by_cases hz : f.eval x = 0
  · simp [stepanovLocus, hz]
  rcases quadraticChar_dichotomy hz with h | h
  · have hx : x ∈ stepanovLocus f 1 := by
      simp only [stepanovLocus, mem_filter, mem_univ, true_and]
      right
      simpa [h] using hp.symm
    rw [h, ite_eq_left hx]
    norm_num
    split_ifs <;> norm_num
  · have hx : x ∈ stepanovLocus f (-1) := by
      simp only [stepanovLocus, mem_filter, mem_univ, true_and]
      right
      simpa [h] using hp.symm
    rw [h, ite_eq_left hx]
    norm_num
    split_ifs <;> norm_num

theorem stepanov_quadraticChar_sum_bound_of_eval_zero_ne (f : F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| <
      4 * f.natDegree * stepanovEll (Fintype.card F) := by
  classical
  have hp := stepanov_locus_card_lt f 1 hq hf0 hf hm hmq
  have hn := stepanov_locus_card_lt f (-1) hq hf0 hf hm hmq
  have hu := sum_le_sum (s := (univ : Finset F))
    (fun x _ => (wu1557_stepanov_quadraticChar_locus_bounds f hq x).1)
  have hl := sum_le_sum (s := (univ : Finset F))
    (fun x _ => (wu1557_stepanov_quadraticChar_locus_bounds f hq x).2)
  have hi (a : F) :
      (∑ x : F, (if x ∈ stepanovLocus f a then 1 else 0 : ℝ)) =
        (stepanovLocus f a).card := by simp
  simp only [sum_sub_distrib, ← mul_sum, hi, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at hu hl
  rw [abs_lt]
  constructor <;> linarith

def stepanovPointCount (f : F[X]) : ℕ :=
  (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = f.eval xy.1).card

theorem stepanovPointCount_eq (f : F[X]) (hq : Odd (Fintype.card F)) :
    (stepanovPointCount f : ℝ) =
      Fintype.card F + ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
  classical
  have hfiber (x : F) :
      ((univ.filter fun y : F => y ^ 2 = f.eval x).card : ℝ) =
        (quadraticChar F (f.eval x) : ℝ) + 1 := by
    have h := quadraticChar_card_sqrts (wu1557_stepanov_char_ne_two hq) (f.eval x)
    simp only [Set.toFinset_ofPred] at h
    exact_mod_cast h
  have hsum : stepanovPointCount f =
      ∑ x : F, (univ.filter fun y : F => y ^ 2 = f.eval x).card := by
    simp only [stepanovPointCount, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  rw [hsum, Nat.cast_sum]
  simp only [hfiber, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

theorem stepanov_pointCount_bound_of_eval_zero_ne (f : F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    |(stepanovPointCount f : ℝ) - Fintype.card F| <
      4 * f.natDegree * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  rw [stepanovPointCount_eq f hq, add_sub_cancel_left]
  exact stepanov_quadraticChar_sum_bound_of_eval_zero_ne f hq hf0 hf hm hmq

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosCurve

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial Finset

section Algebra

variable {K : Type*} [Field K]

def harcosCurvePolynomial (p : ℕ) (a b : K) : K[X] :=
  (X ^ p - X) ^ 2 - C (4 * a * b)

theorem harcosCurvePolynomial_eval (p : ℕ) (a b x : K) :
    (harcosCurvePolynomial p a b).eval x = (x ^ p - x) ^ 2 - 4 * a * b := by
  simp [harcosCurvePolynomial]

theorem harcosCurvePolynomial_eval_zero (p : ℕ) (hp : 0 < p) (a b : K) :
    (harcosCurvePolynomial p a b).eval 0 = -(4 * a * b) := by
  simp [harcosCurvePolynomial_eval, hp.ne']

theorem harcosCurvePolynomial_natDegree (p : ℕ) (hp : 1 < p) (a b : K) :
    (harcosCurvePolynomial p a b).natDegree = 2 * p := by
  have hdeg : ((X : K[X]) ^ p - X).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp
  simp only [harcosCurvePolynomial, natDegree_sub_C, natDegree_pow, hdeg]

theorem harcosCurvePolynomial_eval_zero_ne (p : ℕ) (hp : 0 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (harcosCurvePolynomial p a b).eval 0 ≠ 0 := by
  rw [harcosCurvePolynomial_eval_zero p hp]
  have hfour : (4 : K) ≠ 0 := by
    have := mul_ne_zero htwo htwo
    norm_num at this ⊢
    exact this
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hfour ha) hb)

theorem harcosCurvePolynomial_not_isSquare (p : ℕ) (hp : 1 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare (harcosCurvePolynomial p a b) := by
  rintro ⟨g, hg⟩
  have hc : (4 * a * b : K) ≠ 0 := by
    have hfour : (4 : K) ≠ 0 := by
      have := mul_ne_zero htwo htwo
      norm_num at this ⊢
      exact this
    exact mul_ne_zero (mul_ne_zero hfour ha) hb
  have hprod : (X ^ p - X - g) * (X ^ p - X + g) = C (4 * a * b) := by
    have he : (X ^ p - X : K[X]) ^ 2 - C (4 * a * b) = g * g := hg
    linear_combination he
  have hnz : (X ^ p - X - g) * (X ^ p - X + g) ≠ 0 := by
    rw [hprod]
    exact C_ne_zero.mpr hc
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (mul_ne_zero_iff.mp hnz).1 (mul_ne_zero_iff.mp hnz).2,
    natDegree_C] at hd
  have hm := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X - g) (n := p) (by omega)
  have hp' := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X + g) (n := p) (by omega)
  have hp1 : 1 ≠ p := by omega
  simp [coeff_X_pow, coeff_X, hp1] at hm hp'
  apply htwo
  linear_combination hm + hp'

theorem harcosCurvePolynomial_geometrically_not_isSquare
    (p : ℕ) (hp : 1 < p) (htwo : (2 : K) ≠ 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare ((harcosCurvePolynomial p a b).map
      (algebraMap K (AlgebraicClosure K))) := by
  have hi := (algebraMap K (AlgebraicClosure K)).injective
  have ht : (2 : AlgebraicClosure K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ hi).mpr htwo
  simpa [harcosCurvePolynomial, map_ofNat] using
    harcosCurvePolynomial_not_isSquare p hp ht
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)
      ((map_ne_zero_iff _ hi).mpr ha) ((map_ne_zero_iff _ hi).mpr hb)

end Algebra

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def harcosCurvePointCount (p : ℕ) (a b : F) : ℕ :=
  (univ.filter fun xy : F × F =>
    xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b).card

theorem harcosCurvePointCount_eq_stepanovPointCount (p : ℕ) (a b : F) :
    harcosCurvePointCount p a b = stepanovPointCount (harcosCurvePolynomial p a b) := by
  simp only [harcosCurvePointCount, stepanovPointCount, harcosCurvePolynomial_eval]

theorem harcos_curve_pointCount_bound (p : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : 12 * p < Fintype.card F) :
    |(harcosCurvePointCount p a b : ℝ) - Fintype.card F| <
      8 * p * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ht : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  have hodd : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    simpa only [ringChar.eq F p] using hp2
  have hdeg := harcosCurvePolynomial_natDegree p (by omega) a b
  have h := stepanov_pointCount_bound_of_eval_zero_ne (harcosCurvePolynomial p a b)
    hodd (harcosCurvePolynomial_eval_zero_ne p (by omega) ht a b ha hb)
    (harcosCurvePolynomial_geometrically_not_isSquare p (by omega) ht a b ha hb)
    (by omega) (by omega)
  rw [← harcosCurvePointCount_eq_stepanovPointCount, hdeg] at h
  convert h using 1
  push_cast
  ring

theorem harcos_twelve_mul_lt_pow (p n : ℕ) (hp : 3 ≤ p) (hn : 4 ≤ n) :
    12 * p < p ^ n := by
  have h2 : 9 ≤ p ^ 2 := by nlinarith
  have h3 : 27 ≤ p ^ 3 := by nlinarith
  have h4 : 12 * p < p ^ 4 := by nlinarith
  exact h4.trans_le (pow_le_pow_right₀ (by omega) hn)

theorem harcos_curve_pointCount_bound_of_card_eq_pow (p n : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    |(harcosCurvePointCount p a b : ℝ) - (p : ℝ) ^ n| <
      8 * p * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : 12 * p < Fintype.card F := by
    rw [hcard]
    exact harcos_twelve_mul_lt_pow p n hp3 hn
  simpa only [hcard, Nat.cast_pow] using
    harcos_curve_pointCount_bound p hp hp2 a b ha hb hq

end FiniteField

section Translation

variable {K : Type*} [Field K]

end Translation

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

end FiniteField

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosTrace

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Polynomial Finset

section Trace

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

def harcosArtinSchreier : L →ₗ[K] L :=
  (FiniteField.frobeniusAlgHom K L).toLinearMap - LinearMap.id

omit [Fintype L] in

@[simp] theorem harcosArtinSchreier_apply (x : L) :
    harcosArtinSchreier K L x = x ^ Fintype.card K - x := rfl

theorem harcos_trace_pow_card (x : L) :
    Algebra.trace K L (x ^ Fintype.card K) = Algebra.trace K L x :=
  Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x

theorem harcos_trace_artinSchreier (x : L) :
    Algebra.trace K L (harcosArtinSchreier K L x) = 0 := by
  rw [harcosArtinSchreier_apply, map_sub, harcos_trace_pow_card, sub_self]

omit [Fintype L] in

theorem harcos_pow_card_eq_self_iff (x : L) :
    x ^ Fintype.card K = x ↔ ∃ c : K, algebraMap K L c = x := by
  classical
  have hr := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := (X ^ Fintype.card K - X : K[X])) (algebraMap K L).injective
    (by rw [FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X (R := K) Fintype.one_lt_card]; rfl)
  have hn := Polynomial.X_pow_sub_X_ne_zero (R := L) (Fintype.one_lt_card (α := K))
  have hm : (X ^ Fintype.card K - X : L[X]).roots =
      (univ.val : Multiset K).map (algebraMap K L) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      FiniteField.roots_X_pow_card_sub_X] using hr.symm
  rw [← sub_eq_zero, ← show
    (X ^ Fintype.card K - X : L[X]).IsRoot x ↔
      x ^ Fintype.card K - x = 0 by simp [Polynomial.IsRoot],
    ← Polynomial.mem_roots hn, hm]
  simp

omit [Fintype L] in

theorem harcos_artinSchreier_ker :
    (harcosArtinSchreier K L).ker = (Algebra.linearMap K L).range := by
  ext x
  simp only [LinearMap.mem_ker, harcosArtinSchreier_apply, sub_eq_zero,
    LinearMap.mem_range, Algebra.linearMap_apply, harcos_pow_card_eq_self_iff]

omit [Fintype L] in

theorem harcos_artinSchreier_ker_finrank :
    Module.finrank K (harcosArtinSchreier K L).ker = 1 := by
  rw [harcos_artinSchreier_ker,
    LinearMap.finrank_range_of_inj (algebraMap K L).injective]
  exact Module.finrank_self K

theorem harcos_artinSchreier_range :
    (harcosArtinSchreier K L).range = (Algebra.trace K L).ker := by
  have hle : (harcosArtinSchreier K L).range ≤ (Algebra.trace K L).ker := by
    rintro _ ⟨x, rfl⟩
    exact harcos_trace_artinSchreier K L x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have ha := LinearMap.finrank_range_add_finrank_ker (harcosArtinSchreier K L)
  have ht := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [harcos_artinSchreier_ker_finrank] at ha
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L)] at ht
  simp only [finrank_top, Module.finrank_self] at ht
  omega

theorem harcos_artinSchreier_exists_iff (c : L) :
    (∃ x : L, x ^ Fintype.card K - x = c) ↔ Algebra.trace K L c = 0 := by
  change c ∈ (harcosArtinSchreier K L).range ↔ c ∈ (Algebra.trace K L).ker
  rw [harcos_artinSchreier_range]

theorem harcos_artinSchreier_fiber_card [DecidableEq L] [DecidableEq K] (c : L) :
    (univ.filter fun x : L => x ^ Fintype.card K - x = c).card =
      if Algebra.trace K L c = 0 then Fintype.card K else 0 := by
  classical
  change (univ.filter fun x : L => harcosArtinSchreier K L x = c).card = _
  by_cases hc : Algebra.trace K L c = 0
  · rw [ite_eq_left hc]
    obtain ⟨r, hr⟩ := (harcos_artinSchreier_exists_iff K L c).mpr hc
    change harcosArtinSchreier K L r = c at hr
    have hcard : (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card =
        Fintype.card K := by
      simpa only [harcos_artinSchreier_ker_finrank, pow_one,
        Fintype.card_subtype, LinearMap.mem_ker] using
        (Module.card_eq_pow_finrank (K := K) (V := (harcosArtinSchreier K L).ker))
    calc
      _ = (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card := by
        refine card_nbij' (fun x : L => x - r) (fun x : L => x + r) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_sub, hx, hr, sub_self]
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_add, hx, hr, zero_add]
        · intro x _
          exact sub_add_cancel x r
        · intro x _
          exact add_sub_cancel_right x r
      _ = Fintype.card K := hcard
  · rw [ite_eq_right hc]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hc ((harcos_artinSchreier_exists_iff K L c).mp ⟨x, hx⟩)

end Trace

section ChangeOfVariables

variable {F : Type*} [Field F]

theorem harcos_artinSchreier_eq_iff_quadratic (s a b t : F) (ht : t ≠ 0) :
    s = a * t + b / t ↔ a * t ^ 2 - s * t + b = 0 := by
  constructor
  · intro h
    have h' := (eq_div_iff ht).mp (show s - a * t = b / t by rw [h]; ring)
    linear_combination -h'
  · intro h
    have h' : (s - a * t) * t = b := by linear_combination -h
    have := (eq_div_iff ht).mpr h'
    linear_combination this

theorem harcos_square_iff_quadratic (htwo : (2 : F) ≠ 0)
    (s a b t : F) (ha : a ≠ 0) :
    (2 * a * t - s) ^ 2 = s ^ 2 - 4 * a * b ↔
      a * t ^ 2 - s * t + b = 0 := by
  have hfour : (4 : F) ≠ 0 := by
    have h := mul_ne_zero htwo htwo
    norm_num at h ⊢
    exact h
  constructor
  · intro h
    have h' : (4 * a) * (a * t ^ 2 - s * t + b) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hfour ha)
  · intro h
    linear_combination 4 * a * h

theorem harcos_quadratic_parameter_nonzero (s a b t : F) (hb : b ≠ 0)
    (h : a * t ^ 2 - s * t + b = 0) : t ≠ 0 := by
  intro ht
  apply hb
  simpa only [ht, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add] using h

theorem harcos_curve_parameter_inverse (htwo : (2 : F) ≠ 0)
    (s a y : F) (ha : a ≠ 0) :
    2 * a * ((y + s) / (2 * a)) - s = y := by
  field_simp [htwo, ha]
  ring

def harcosCurveArtinSchreierEquiv (p : ℕ) (htwo : (2 : F) ≠ 0)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    {xt : F × Fˣ // xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)} ≃
      {xy : F × F // xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b} :=
  Equiv.ofBijective
    (fun xt => ⟨(xt.1.1, 2 * a * (xt.1.2 : F) - (xt.1.1 ^ p - xt.1.1)),
      (harcos_square_iff_quadratic htwo _ a b _ ha).mpr
        ((harcos_artinSchreier_eq_iff_quadratic _ a b _ (Units.ne_zero _)).mp xt.2)⟩)
    (by
      constructor
      · intro xt xu h
        apply Subtype.ext
        have hx := congrArg (fun z => z.1.1) h
        have hy := congrArg (fun z => z.1.2) h
        dsimp only at hx hy
        apply Prod.ext hx
        apply Units.val_injective
        rw [hx] at hy
        have hmul : (2 * a) * (xt.1.2 : F) = (2 * a) * (xu.1.2 : F) := by
          linear_combination hy
        exact mul_left_cancel₀ (mul_ne_zero htwo ha) hmul
      · intro xy
        let s := xy.1.1 ^ p - xy.1.1
        let t := (xy.1.2 + s) / (2 * a)
        have hinv : 2 * a * t - s = xy.1.2 :=
          harcos_curve_parameter_inverse htwo s a xy.1.2 ha
        have hquad : a * t ^ 2 - s * t + b = 0 := by
          apply (harcos_square_iff_quadratic htwo s a b t ha).mp
          rw [hinv]
          exact xy.2
        have ht := harcos_quadratic_parameter_nonzero s a b t hb hquad
        refine ⟨⟨(xy.1.1, Units.mk0 t ht), ?_⟩, ?_⟩
        · exact (harcos_artinSchreier_eq_iff_quadratic s a b t ht).mpr hquad
        · apply Subtype.ext
          exact Prod.ext rfl hinv)

end ChangeOfVariables

section Counts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem harcosCurvePointCount_eq_artinSchreier_pairCount
    (p : ℕ) (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      (univ.filter fun xt : F × Fˣ =>
        xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)).card := by
  classical
  simpa only [Fintype.card_subtype, harcosCurvePointCount] using
    (Fintype.card_congr (harcosCurveArtinSchreierEquiv p htwo a b ha hb)).symm

theorem harcosCurvePointCount_eq_card_mul_traceZero
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra K F]
    (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount (Fintype.card K) a b =
      Fintype.card K *
        (univ.filter fun t : Fˣ =>
          Algebra.trace K F (a * (t : F) + b / (t : F)) = 0).card := by
  classical
  rw [harcosCurvePointCount_eq_artinSchreier_pairCount _ htwo a b ha hb]
  calc
    _ = ∑ t : Fˣ, (univ.filter fun x : F =>
        x ^ Fintype.card K - x = a * (t : F) + b / (t : F)).card := by
      simp only [card_filter, Fintype.sum_prod_type]
      exact sum_comm
    _ = ∑ t : Fˣ, if Algebra.trace K F (a * (t : F) + b / (t : F)) = 0
        then Fintype.card K else 0 := by
      apply sum_congr rfl
      intro t _
      exact harcos_artinSchreier_fiber_card K F _
    _ = _ := by
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp

theorem harcosCurvePointCount_eq_prime_mul_traceZero (p : ℕ) [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] (hp2 : p ≠ 2)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      p * (univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F (a * (t : F) + b * (t : F)⁻¹) = 0).card := by
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  simpa only [ZMod.card, div_eq_mul_inv] using
    harcosCurvePointCount_eq_card_mul_traceZero (ZMod p) htwo a b ha hb

end Counts

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySlowFactor

noncomputable section

open scoped BigOperators

namespace LiLiuPrereqFouvry.SlowFactor

abbrev Point := Fin 5 → ℝ

def linear (m x : Point) : ℝ := ∑ i, m i * x i

def phaseA : Point := ![1, -1, 0, -1, -1]

def phaseB : Point := ![1, -1, -1, -1, -1]

def amplitude : Point := ![0, -1, 0, -1, -1]

def atom (A B : ℝ) (m x : Point) : ℂ :=
  Complex.exp ((linear m x : ℂ) + Complex.I * (2 * Real.pi) *
    (A * Real.exp (linear phaseA x) + B * Real.exp (linear phaseB x)))

def weight (A B : ℝ) : Point → ℂ := atom A B amplitude

def coeffA (A : ℝ) (j : Fin 5) : ℂ :=
  Complex.I * (2 * Real.pi) * A * phaseA j

def coeffB (B : ℝ) (j : Fin 5) : ℂ :=
  Complex.I * (2 * Real.pi) * B * phaseB j

theorem linear_add (m p x : Point) :
    linear (m + p) x = linear m x + linear p x := by
  simp [linear, add_mul, Finset.sum_add_distrib]

theorem linear_update (m x : Point) (j : Fin 5) (t : ℝ) :
    linear m (Function.update x j t) = linear m x + m j * (t - x j) := by
  classical
  rw [linear, linear, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have heq : (∑ i ∈ Finset.univ.erase j, m i * Function.update x j t i) =
      ∑ i ∈ Finset.univ.erase j, m i * x i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [heq, Function.update_self]
  ring

theorem hasDerivAt_linear (m x : Point) (j : Fin 5) :
    HasDerivAt (fun t => linear m (Function.update x j t)) (m j) (x j) := by
  simp_rw [linear_update]
  simpa using (((hasDerivAt_id (x j)).sub_const (x j)).const_mul (m j)).const_add
    (linear m x)

theorem atom_shift (A B : ℝ) (m p x : Point) :
    atom A B (m + p) x = atom A B m x * (Real.exp (linear p x) : ℂ) := by
  unfold atom
  simp only [linear_add, Complex.ofReal_add, Complex.ofReal_exp]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem norm_atom (A B : ℝ) (m x : Point) :
    ‖atom A B m x‖ = Real.exp (linear m x) := by
  simp [atom, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.mul_im]

theorem hasDerivAt_atom (A B : ℝ) (m x : Point) (j : Fin 5) :
    HasDerivAt (fun t => atom A B m (Function.update x j t))
      ((m j : ℂ) * atom A B m x +
        coeffA A j * atom A B (m + phaseA) x +
        coeffB B j * atom A B (m + phaseB) x) (x j) := by
  have hm := (hasDerivAt_linear m x j).ofReal_comp
  have ha := ((hasDerivAt_linear phaseA x j).exp.const_mul A).ofReal_comp
  have hb := ((hasDerivAt_linear phaseB x j).exp.const_mul B).ofReal_comp
  have hh := (hm.add ((ha.add hb).const_mul (Complex.I * (2 * Real.pi)))).cexp
  simp only [Pi.add_apply, Function.update_eq_self] at hh
  convert hh using 1
  · ext t
    simp only [atom, Complex.ofReal_mul]
  · rw [atom_shift, atom_shift]
    simp only [atom, coeffA, coeffB, Complex.ofReal_mul]
    ring

def jet (A B : ℝ) : List (Fin 5) → Point → Point → ℂ
  | [], m, x => atom A B m x
  | j :: js, m, x =>
      (m j : ℂ) * jet A B js m x +
      coeffA A j * jet A B js (m + phaseA) x +
      coeffB B j * jet A B js (m + phaseB) x

theorem hasDerivAt_jet (A B : ℝ) (js : List (Fin 5)) (m x : Point)
    (j : Fin 5) :
    HasDerivAt (fun t => jet A B js m (Function.update x j t))
      (jet A B (js ++ [j]) m x) (x j) := by
  induction js generalizing m with
  | nil => simpa [jet] using hasDerivAt_atom A B m x j
  | cons i js ih =>
    convert
      (((ih m).const_mul (m i : ℂ)).add
        ((ih (m + phaseA)).const_mul (coeffA A i))).add
          ((ih (m + phaseB)).const_mul (coeffB B i)) using 1
    all_goals rfl

def logBox (x : Point) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ Real.log 2

theorem phaseA_abs_le (j : Fin 5) : |phaseA j| ≤ 1 := by
  revert j
  norm_num [Fin.forall_fin_succ, phaseA]

theorem phaseB_abs_le (j : Fin 5) : |phaseB j| ≤ 1 := by
  revert j
  norm_num [Fin.forall_fin_succ, phaseB]

theorem linear_phaseA_le {x : Point} (hx : logBox x) :
    linear phaseA x ≤ Real.log 2 := by
  have h0 := (hx 0).2
  have h1 := (hx 1).1
  have h3 := (hx 3).1
  have h4 := (hx 4).1
  simp [linear, phaseA, Fin.sum_univ_succ]
  linarith

theorem linear_phaseB_le {x : Point} (hx : logBox x) :
    linear phaseB x ≤ Real.log 2 := by
  have h0 := (hx 0).2
  have h1 := (hx 1).1
  have h2 := (hx 2).1
  have h3 := (hx 3).1
  have h4 := (hx 4).1
  simp [linear, phaseB, Fin.sum_univ_succ]
  linarith

theorem norm_coeffA_le (A : ℝ) (j : Fin 5) :
    ‖coeffA A j‖ ≤ 2 * Real.pi * |A| := by
  calc
    ‖coeffA A j‖ = (2 * Real.pi * |A|) * |phaseA j| := by
      simp [coeffA, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    _ ≤ (2 * Real.pi * |A|) * 1 :=
      mul_le_mul_of_nonneg_left (phaseA_abs_le j) (by positivity)
    _ = _ := mul_one _

theorem norm_coeffB_le (B : ℝ) (j : Fin 5) :
    ‖coeffB B j‖ ≤ 2 * Real.pi * |B| := by
  calc
    ‖coeffB B j‖ = (2 * Real.pi * |B|) * |phaseB j| := by
      simp [coeffB, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    _ ≤ (2 * Real.pi * |B|) * 1 :=
      mul_le_mul_of_nonneg_left (phaseB_abs_le j) (by positivity)
    _ = _ := mul_one _

theorem norm_jet_le (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (js : List (Fin 5)) (m x : Point) (hx : logBox x) (R : ℕ)
    (hm : ∀ j, |m j| ≤ R)
    (hl : linear m x ≤ R * Real.log 2) :
    ‖jet A B js m x‖ ≤
      (2 : ℝ) ^ (R + js.length) *
        ((R + js.length : ℕ) + 2 * Real.pi * V) ^ js.length := by
  have hV0 : 0 ≤ V := le_trans (by positivity : 0 ≤ |A| + |B|) hV
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction js generalizing m R with
  | nil =>
    simp only [jet, norm_atom, List.length_nil, Nat.add_zero, pow_zero, mul_one]
    calc
      Real.exp (linear m x) ≤ Real.exp (R * Real.log 2) := Real.exp_le_exp.mpr hl
      _ = (2 : ℝ) ^ R := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  | cons j js ih =>
    let T : ℝ := (R + 1 + js.length : ℕ) + 2 * Real.pi * V
    let K : ℝ := (2 : ℝ) ^ (R + 1 + js.length) * T ^ js.length
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hr : (R : ℝ) ≤ R + 1 := by linarith
    have hm0 : ∀ i, |m i| ≤ (R + 1 : ℕ) := by
      intro i
      exact (hm i).trans (by exact_mod_cast Nat.le_succ R)
    have hl0 : linear m x ≤ (R + 1 : ℕ) * Real.log 2 := by
      push_cast
      nlinarith
    have hmA : ∀ i, |(m + phaseA) i| ≤ (R + 1 : ℕ) := by
      intro i
      simpa only [Pi.add_apply, Nat.cast_add, Nat.cast_one] using
        (abs_add_le (m i) (phaseA i)).trans (add_le_add (hm i) (phaseA_abs_le i))
    have hmB : ∀ i, |(m + phaseB) i| ≤ (R + 1 : ℕ) := by
      intro i
      simpa only [Pi.add_apply, Nat.cast_add, Nat.cast_one] using
        (abs_add_le (m i) (phaseB i)).trans (add_le_add (hm i) (phaseB_abs_le i))
    have hlA : linear (m + phaseA) x ≤ (R + 1 : ℕ) * Real.log 2 := by
      rw [linear_add]
      have ha := linear_phaseA_le hx
      push_cast
      nlinarith
    have hlB : linear (m + phaseB) x ≤ (R + 1 : ℕ) * Real.log 2 := by
      rw [linear_add]
      have hb := linear_phaseB_le hx
      push_cast
      nlinarith
    have h0 : ‖jet A B js m x‖ ≤ K := ih m (R + 1) hm0 hl0
    have hA : ‖jet A B js (m + phaseA) x‖ ≤ K :=
      ih (m + phaseA) (R + 1) hmA hlA
    have hB : ‖jet A B js (m + phaseB) x‖ ≤ K :=
      ih (m + phaseB) (R + 1) hmB hlB
    have hsum : (R : ℝ) + 2 * Real.pi * |A| + 2 * Real.pi * |B| ≤ T := by
      have hv := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * Real.pi)
      dsimp [T]
      push_cast
      nlinarith [show (0 : ℝ) ≤ js.length by positivity]
    calc
      ‖jet A B (j :: js) m x‖ ≤
          ‖(m j : ℂ) * jet A B js m x‖ +
          ‖coeffA A j * jet A B js (m + phaseA) x‖ +
          ‖coeffB B j * jet A B js (m + phaseB) x‖ := by
        rw [jet]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (R : ℝ) * K + (2 * Real.pi * |A|) * K +
          (2 * Real.pi * |B|) * K := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        · exact hm j
        · exact norm_coeffA_le A j
        · exact norm_coeffB_le B j
      _ ≤ T * K := by nlinarith [mul_le_mul_of_nonneg_right hsum hK]
      _ = _ := by
        simp only [List.length_cons]
        have he : R + (js.length + 1) = R + 1 + js.length := by omega
        rw [he, pow_succ]
        dsimp [T, K]
        ring

theorem norm_weight_jet_le (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (js : List (Fin 5)) (x : Point) (hx : logBox x) :
    ‖jet A B js amplitude x‖ ≤
      (2 : ℝ) ^ (1 + js.length) *
        ((1 + js.length : ℕ) + 2 * Real.pi * V) ^ js.length := by
  apply norm_jet_le A B V hV js amplitude x hx 1
  · norm_num [Fin.forall_fin_succ, amplitude]
  · have h1 := (hx 1).1
    have h3 := (hx 3).1
    have h4 := (hx 4).1
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp [linear, amplitude, Fin.sum_univ_succ]
    linarith

theorem norm_weight_jet_le_five (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (js : List (Fin 5)) (hn : js.length ≤ 5) (x : Point) (hx : logBox x) :
    ‖jet A B js amplitude x‖ ≤
      64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 := by
  have hV0 : 0 ≤ V := le_trans (by positivity : 0 ≤ |A| + |B|) hV
  have hN : ((1 + js.length : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : 1 + js.length ≤ 6)
  have hpi := Real.pi_pos
  have hbase : 1 ≤ 6 + 2 * Real.pi * V := by
    nlinarith [mul_nonneg hpi.le hV0]
  calc
    ‖jet A B js amplitude x‖ ≤
        (2 : ℝ) ^ (1 + js.length) *
          ((1 + js.length : ℕ) + 2 * Real.pi * V) ^ js.length :=
      norm_weight_jet_le A B V hV js x hx
    _ ≤ (2 : ℝ) ^ 6 * (6 + 2 * Real.pi * V) ^ 5 := by
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact (pow_le_pow_left₀ (by positivity) (by linarith) js.length).trans
          (pow_le_pow_right₀ hbase hn)
      · positivity
      · positivity
    _ ≤ 64 * ((6 + 2 * Real.pi) * (1 + V)) ^ 5 := by
      norm_num only [show (2 : ℝ) ^ 6 = 64 by norm_num]
      gcongr
      nlinarith
    _ = _ := by rw [mul_pow]; ring

def normalizedWeight (A B : ℝ) (v : Point) : ℂ :=
  (((v 1 * v 3 * v 4)⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (2 * Real.pi) *
      ((A * v 0 / (v 1 * v 3 * v 4) +
        B * v 0 / (v 1 * v 2 * v 3 * v 4) : ℝ) : ℂ))

theorem weight_log_eq_normalizedWeight (A B : ℝ) (v : Point)
    (hv : ∀ i, 0 < v i) :
    weight A B (fun i => Real.log (v i)) = normalizedWeight A B v := by
  have hexp (i : Fin 5) : Real.exp (Real.log (v i)) = v i := Real.exp_log (hv i)
  have hA : Real.exp (linear phaseA (fun i => Real.log (v i))) =
      v 0 / (v 1 * v 3 * v 4) := by
    simp [linear, phaseA, Fin.sum_univ_succ, Real.exp_add, Real.exp_neg, hexp,
      div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    ring
  have hB : Real.exp (linear phaseB (fun i => Real.log (v i))) =
      v 0 / (v 1 * v 2 * v 3 * v 4) := by
    simp [linear, phaseB, Fin.sum_univ_succ, Real.exp_add, Real.exp_neg, hexp,
      div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    ring
  have hm : Real.exp (linear amplitude (fun i => Real.log (v i))) =
      (v 1 * v 3 * v 4)⁻¹ := by
    simp [linear, amplitude, Fin.sum_univ_succ, Real.exp_add, Real.exp_neg, hexp,
      mul_assoc, mul_comm]
  unfold weight atom normalizedWeight
  rw [Complex.exp_add, ← Complex.ofReal_exp, hm, hA, hB]
  congr 2
  push_cast
  ring

theorem log_mem_logBox (v : Point) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2) :
    logBox (fun i => Real.log (v i)) := by
  intro i
  exact ⟨Real.log_nonneg (hv i).1,
    Real.log_le_log (by linarith [(hv i).1]) (hv i).2⟩

theorem normalized_log_mixed_bound (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (js : List (Fin 5)) (hn : js.length ≤ 5) (v : Point)
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2) :
    ‖jet A B js amplitude (fun i => Real.log (v i))‖ ≤
      64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 :=
  norm_weight_jet_le_five A B V hV js hn _ (log_mem_logBox v hv)

end LiLiuPrereqFouvry.SlowFactor

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySlowFactorNormalized

noncomputable section

namespace LiLiuPrereqFouvry.SlowFactor

def inverseFactors (js : List (Fin 5)) (v : Point) : ℝ :=
  (js.map (fun j => (v j)⁻¹)).prod

def normalizedJet (A B : ℝ) (js : List (Fin 5)) (v : Point) : ℂ :=
  (inverseFactors js v : ℂ) * jet A B js amplitude (fun i => Real.log (v i))

theorem log_update (v : Point) (j : Fin 5) (t : ℝ) :
    (fun i => Real.log (Function.update v j t i)) =
      Function.update (fun i => Real.log (v i)) j (Real.log t) := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [Function.update_of_ne h]

theorem inverseFactors_update (js : List (Fin 5)) (v : Point) (j : Fin 5)
    (hj : j ∉ js) (t : ℝ) :
    inverseFactors js (Function.update v j t) = inverseFactors js v := by
  unfold inverseFactors
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]

theorem inverseFactors_append (js : List (Fin 5)) (v : Point) (j : Fin 5) :
    inverseFactors (js ++ [j]) v = inverseFactors js v * (v j)⁻¹ := by
  simp [inverseFactors]

theorem normalizedJet_nil (A B : ℝ) (v : Point) (hv : ∀ i, 0 < v i) :
    normalizedJet A B [] v = normalizedWeight A B v := by
  simpa [normalizedJet, inverseFactors, jet, weight] using
    weight_log_eq_normalizedWeight A B v hv

theorem hasDerivAt_normalizedJet (A B : ℝ) (js : List (Fin 5)) (v : Point)
    (j : Fin 5) (hj : j ∉ js) (hv : v j ≠ 0) :
    HasDerivAt (fun t => normalizedJet A B js (Function.update v j t))
      (normalizedJet A B (js ++ [j]) v) (v j) := by
  have hh := ((hasDerivAt_jet A B js amplitude (fun i => Real.log (v i)) j).scomp
    (v j) (Real.hasDerivAt_log hv)).const_mul (inverseFactors js v : ℂ)
  convert hh using 1
  · ext t
    simp only [normalizedJet, inverseFactors_update js v j hj, log_update,
      Function.comp_apply]
  · simp only [normalizedJet, inverseFactors_append, Complex.ofReal_mul,
      Complex.real_smul, mul_assoc]

theorem positive_update (v : Point) (hv : ∀ i, 0 < v i) (j : Fin 5)
    (t : ℝ) (ht : 0 < t) :
    ∀ i, 0 < Function.update v j t i := by
  intro i
  by_cases h : i = j
  · subst i
    simpa using ht
  · simpa [Function.update_of_ne h] using hv i

theorem abs_inverseFactors_le_one (js : List (Fin 5)) (v : Point)
    (hv : ∀ i, 1 ≤ v i) :
    |inverseFactors js v| ≤ 1 := by
  induction js with
  | nil => simp [inverseFactors]
  | cons j js ih =>
    have hv0 : 0 < v j := by linarith [hv j]
    have hinv : |(v j)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hv0)]
      exact inv_le_one_of_one_le₀ (hv j)
    simpa only [inverseFactors, List.map_cons, List.prod_cons, abs_mul, mul_one] using
      mul_le_mul hinv ih (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem norm_normalizedJet_le_five (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (js : List (Fin 5)) (hn : js.length ≤ 5) (v : Point)
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2) :
    ‖normalizedJet A B js v‖ ≤ 64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 := by
  rw [normalizedJet, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |inverseFactors js v| * ‖jet A B js amplitude (fun i => Real.log (v i))‖ ≤
        1 * ‖jet A B js amplitude (fun i => Real.log (v i))‖ :=
      mul_le_mul_of_nonneg_right (abs_inverseFactors_le_one js v (fun i => (hv i).1))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact normalized_log_mixed_bound A B V hV js hn v hv

end LiLiuPrereqFouvry.SlowFactor

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySlowFactorDifference

noncomputable section

namespace LiLiuPrereqFouvry.SlowFactor

def boxDiff : List (Fin 5) → Point → Point → (Point → ℂ) → Point → ℂ
  | [], _, _, f, x => f x
  | j :: js, lo, hi, f, x =>
      boxDiff js lo hi f (Function.update x j (hi j)) -
        boxDiff js lo hi f (Function.update x j (lo j))

def sideProduct (js : List (Fin 5)) (lo hi : Point) : ℝ :=
  (js.map (fun i => hi i - lo i)).prod

theorem hasDerivAt_boxDiff (A B : ℝ) (ds js : List (Fin 5)) (lo hi x : Point)
    (j : Fin 5) (hjd : j ∉ ds) (hjj : j ∉ js) (hxj : x j ≠ 0) :
    HasDerivAt
      (fun t => boxDiff js lo hi (normalizedJet A B ds) (Function.update x j t))
      (boxDiff js lo hi (normalizedJet A B (ds ++ [j])) x) (x j) := by
  induction js generalizing x with
  | nil => exact hasDerivAt_normalizedJet A B ds x j hjd hxj
  | cons i js ih =>
    have hji : j ≠ i := fun h => hjj (by simp [h])
    have hij : i ≠ j := hji.symm
    have hjjs : j ∉ js := fun h => hjj (by simp [h])
    have hu := ih (Function.update x i (hi i)) hjjs
      (by simpa [Function.update_of_ne hji] using hxj)
    have hl := ih (Function.update x i (lo i)) hjjs
      (by simpa [Function.update_of_ne hji] using hxj)
    simp only [Function.update_of_ne hji] at hu hl
    have hh := hu.sub hl
    convert hh using 1
    · funext t
      simp only [boxDiff, Pi.sub_apply, Function.update_comm hij]
    · rfl

theorem shell_update (x : Point) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2)
    (j : Fin 5) (t : ℝ) (ht : 1 ≤ t ∧ t ≤ 2) :
    ∀ i, 1 ≤ Function.update x j t i ∧ Function.update x j t i ≤ 2 := by
  intro i
  by_cases h : i = j
  · subst i
    simpa using ht
  · simpa [Function.update_of_ne h] using hx i

theorem norm_boxDiff_normalizedJet_le (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (ds js : List (Fin 5)) (hnd : (ds ++ js).Nodup) (lo hi x : Point)
    (hlohi : ∀ i, 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 2)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2) :
    ‖boxDiff js lo hi (normalizedJet A B ds) x‖ ≤
      (64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5) * sideProduct js lo hi := by
  induction js generalizing ds x with
  | nil =>
    simp only [List.append_nil] at hnd
    simp only [boxDiff, sideProduct, List.map_nil, List.prod_nil, mul_one]
    exact norm_normalizedJet_le_five A B V hV ds
      ((List.Nodup.length_le_card hnd).trans (by decide)) x hx
  | cons j js ih =>
    have hjd : j ∉ ds := by
      intro hj
      have hd := (List.nodup_append.mp hnd).2.2
      exact hd j hj j (by simp) rfl
    have hjjs : j ∉ js := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hn' : ((ds ++ [j]) ++ js).Nodup := by
      simpa only [List.append_assoc, List.singleton_append] using hnd
    have htbox (t : ℝ) (ht : t ∈ Set.Icc (lo j) (hi j)) :
        ∀ i, 1 ≤ Function.update x j t i ∧ Function.update x j t i ≤ 2 :=
      shell_update x hx j t ⟨(hlohi j).1.trans ht.1, ht.2.trans (hlohi j).2.2⟩
    have hd (t : ℝ) (ht : t ∈ Set.Icc (lo j) (hi j)) :
        HasDerivAt
          (fun u => boxDiff js lo hi (normalizedJet A B ds) (Function.update x j u))
          (boxDiff js lo hi (normalizedJet A B (ds ++ [j])) (Function.update x j t)) t := by
      have ht0 : t ≠ 0 := by linarith [ht.1, (hlohi j).1]
      simpa only [Function.update_self, Function.update_idem] using
        hasDerivAt_boxDiff A B ds js lo hi (Function.update x j t) j hjd hjjs
          (by simpa only [Function.update_self] using ht0)
    have hb (t : ℝ) (ht : t ∈ Set.Ico (lo j) (hi j)) :
        ‖boxDiff js lo hi (normalizedJet A B (ds ++ [j])) (Function.update x j t)‖ ≤
          (64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5) * sideProduct js lo hi :=
      ih (ds ++ [j]) hn' _ (htbox t ⟨ht.1, ht.2.le⟩)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hd t ht).hasDerivWithinAt) hb (hi j) ⟨(hlohi j).2.1, le_rfl⟩
    simpa only [boxDiff, sideProduct, List.map_cons, List.prod_cons,
      mul_assoc, mul_left_comm, mul_comm] using hmv

theorem boxDiff_normalizedJet_nil (A B : ℝ) (js : List (Fin 5)) (lo hi x : Point)
    (hlo : ∀ i, 0 < lo i) (hhi : ∀ i, 0 < hi i) (hx : ∀ i, 0 < x i) :
    boxDiff js lo hi (normalizedJet A B []) x =
      boxDiff js lo hi (normalizedWeight A B) x := by
  induction js generalizing x with
  | nil => exact normalizedJet_nil A B x hx
  | cons j js ih =>
    simp only [boxDiff]
    rw [ih _ (positive_update x hx j (hi j) (hhi j)),
      ih _ (positive_update x hx j (lo j) (hlo j))]

theorem norm_boxDiff_normalizedWeight_le (A B V : ℝ) (hV : |A| + |B| ≤ V)
    (js : List (Fin 5)) (hjs : js.Nodup) (lo hi x : Point)
    (hlohi : ∀ i, 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 2)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ 2) :
    ‖boxDiff js lo hi (normalizedWeight A B) x‖ ≤
      (64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5) * sideProduct js lo hi := by
  rw [← boxDiff_normalizedJet_nil A B js lo hi x
    (fun i => by linarith [(hlohi i).1])
    (fun i => by linarith [(hlohi i).1, (hlohi i).2.1])
    (fun i => by linarith [(hx i).1])]
  exact norm_boxDiff_normalizedJet_le A B V hV [] js hjs lo hi x hlohi hx

end LiLiuPrereqFouvry.SlowFactor

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryRectangle

open scoped BigOperators

namespace LiLiuPrereqFouvry.Rectangle

open scoped Classical

variable {ι : Type*} [Fintype ι]

noncomputable def box (lo hi : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))

@[simp] theorem mem_box (lo hi x : ι → ℕ) :
    x ∈ box lo hi ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp [box]

def differenceKernel (t u : ℕ) : ℂ :=
  (if t = u then 1 else 0) - (if t + 1 = u then 1 else 0)

noncomputable def mixedDifference (lo hi : ι → ℕ) (w : (ι → ℕ) → ℂ)
    (t : ι → ℕ) : ℂ :=
  ∑ u ∈ box lo hi, w u * ∏ i, differenceKernel (t i) (u i)

noncomputable def variation (lo hi : ι → ℕ) (w : (ι → ℕ) → ℂ) : ℝ :=
  ∑ t ∈ box lo hi, ‖mixedDifference lo hi w t‖

theorem box_eq_empty_iff (lo hi : ι → ℕ) :
    box lo hi = ∅ ↔ ∃ i, hi i < lo i := by
  classical
  simp [box, Fintype.piFinset_eq_empty]

private theorem wu1535_sum_differenceKernel (x h u : ℕ) (hxh : x ≤ h) (huh : u ≤ h) :
    (∑ t ∈ Finset.Icc x h, differenceKernel t u) =
      if x = u then 1 else 0 := by
  have ht := Finset.sum_Icc_sub hxh (fun t => (if t = u then 1 else 0 : ℂ))
  have hne : h + 1 ≠ u := by omega
  simp only [hne, ↓reduceIte, zero_sub] at ht
  simp only [differenceKernel, Finset.sum_sub_distrib] at *
  linear_combination -ht

private theorem wu1535_prod_eq_indicator (x u : ι → ℕ) :
    (∏ i, (if x i = u i then 1 else 0 : ℂ)) =
      if x = u then 1 else 0 := by
  classical
  by_cases h : x = u
  · subst u
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ u i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem wu1535_sum_tensorKernel (x hi u : ι → ℕ)
    (hx : ∀ i, x i ≤ hi i) (hu : ∀ i, u i ≤ hi i) :
    (∑ t ∈ box x hi, ∏ i, differenceKernel (t i) (u i)) =
      if x = u then 1 else 0 := by
  classical
  rw [box, ← Finset.prod_univ_sum (fun i => Finset.Icc (x i) (hi i))
    (fun i t => differenceKernel t (u i))]
  simp_rw [wu1535_sum_differenceKernel _ _ _ (hx _) (hu _)]
  exact wu1535_prod_eq_indicator x u

theorem reconstruct (lo hi : ι → ℕ) (w : (ι → ℕ) → ℂ) (x : ι → ℕ)
    (hx : x ∈ box lo hi) :
    (∑ t ∈ box x hi, mixedDifference lo hi w t) = w x := by
  classical
  simp only [mixedDifference]
  rw [Finset.sum_comm]
  have hx' := (mem_box lo hi x).mp hx
  calc
    (∑ u ∈ box lo hi, ∑ t ∈ box x hi,
        w u * ∏ i, differenceKernel (t i) (u i)) =
        ∑ u ∈ box lo hi, w u * (if x = u then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.mul_sum, wu1535_sum_tensorKernel x hi u
        (fun i => (hx' i).2) (fun i => ((mem_box lo hi u).mp hu i).2)]
    _ = w x := by simp [hx]

def corner (t : ι → ℕ) (e : ι → Bool) : ι → ℕ :=
  fun i => t i + if e i then 1 else 0

def cornerSign (e : ι → Bool) : ℂ :=
  ∏ i, if e i then (-1 : ℂ) else 1

noncomputable def extendWeight (lo hi : ι → ℕ) (w : (ι → ℕ) → ℂ)
    (x : ι → ℕ) : ℂ :=
  if x ∈ box lo hi then w x else 0

private theorem wu1535_differenceKernel_bool (t u : ℕ) :
    differenceKernel t u =
      ∑ b : Bool, (if b then (-1 : ℂ) else 1) *
        (if u = t + (if b then 1 else 0) then 1 else 0) := by
  simp [differenceKernel, eq_comm, sub_eq_add_neg, add_comm]
  split_ifs <;> norm_num

private theorem wu1535_tensorKernel_corners (t u : ι → ℕ) :
    (∏ i, differenceKernel (t i) (u i)) =
      ∑ e : ι → Bool, cornerSign e * (if u = corner t e then 1 else 0) := by
  classical
  simp_rw [wu1535_differenceKernel_bool]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.prod_mul_distrib]
  change cornerSign e * (∏ i, if u i = corner t e i then (1 : ℂ) else 0) = _
  rw [wu1535_prod_eq_indicator]

theorem mixedDifference_eq_corners (lo hi : ι → ℕ) (w : (ι → ℕ) → ℂ)
    (t : ι → ℕ) :
    mixedDifference lo hi w t =
      ∑ e : ι → Bool, cornerSign e * extendWeight lo hi w (corner t e) := by
  classical
  unfold mixedDifference
  simp_rw [wu1535_tensorKernel_corners, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (∑ u ∈ box lo hi, w u * (cornerSign e * if u = corner t e then 1 else 0)) =
        cornerSign e * (∑ u ∈ box lo hi, w u * if u = corner t e then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = cornerSign e * extendWeight lo hi w (corner t e) := by
      simp [extendWeight]

end LiLiuPrereqFouvry.Rectangle

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryRectangleCoordinates

open scoped BigOperators

namespace LiLiuPrereqFouvry.Rectangle

variable {α ι : Type*} [Fintype ι]

noncomputable def coordinatePrefix (s : Finset α) (coord : α → ι → ℕ)
    (a : α → ℂ) (cap : ι → ℕ) : ℂ :=
  ∑ t ∈ s.filter (fun t => ∀ i, coord t i ≤ cap i), a t

noncomputable def coordinatePrefixMax (lo hi : ι → ℕ) (s : Finset α)
    (coord : α → ι → ℕ) (a : α → ℂ) : ℝ :=
  ((box lo hi).sup (fun cap => ‖coordinatePrefix s coord a cap‖₊) : NNReal)

theorem coordinatePrefix_norm_le_max (lo hi : ι → ℕ) (s : Finset α)
    (coord : α → ι → ℕ) (a : α → ℂ) (cap : ι → ℕ) (hcap : cap ∈ box lo hi) :
    ‖coordinatePrefix s coord a cap‖ ≤ coordinatePrefixMax lo hi s coord a := by
  unfold coordinatePrefixMax
  exact_mod_cast
    (Finset.le_sup (f := fun cap => ‖coordinatePrefix s coord a cap‖₊) hcap)

theorem coordinatePrefixMax_nonneg (lo hi : ι → ℕ) (s : Finset α)
    (coord : α → ι → ℕ) (a : α → ℂ) :
    0 ≤ coordinatePrefixMax lo hi s coord a :=
  NNReal.coe_nonneg _

theorem summation_by_parts_coordinates (lo hi : ι → ℕ) (s : Finset α)
    (coord : α → ι → ℕ) (w : (ι → ℕ) → ℂ) (a : α → ℂ)
    (hcoord : ∀ t ∈ s, coord t ∈ box lo hi) :
    (∑ t ∈ s, w (coord t) * a t) =
      ∑ cap ∈ box lo hi,
        mixedDifference lo hi w cap * coordinatePrefix s coord a cap := by
  classical
  symm
  unfold coordinatePrefix
  simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have hc := (mem_box lo hi (coord t)).mp (hcoord t ht)
  have hfilter :
      (box lo hi).filter (fun cap => ∀ i, coord t i ≤ cap i) = box (coord t) hi := by
    ext cap
    simp only [Finset.mem_filter, mem_box]
    constructor
    · rintro ⟨hcap, htc⟩ i
      exact ⟨htc i, (hcap i).2⟩
    · intro hcap
      exact ⟨fun i => ⟨(hc i).1.trans (hcap i).1, (hcap i).2⟩,
        fun i => (hcap i).1⟩
  calc
    (∑ cap ∈ box lo hi,
        if ∀ i, coord t i ≤ cap i then mixedDifference lo hi w cap * a t else 0) =
        (∑ cap ∈ (box lo hi).filter (fun cap => ∀ i, coord t i ≤ cap i),
          mixedDifference lo hi w cap) * a t := by
      rw [Finset.sum_mul, Finset.sum_filter]
    _ = w (coord t) * a t := by
      rw [hfilter, reconstruct lo hi w (coord t) (hcoord t ht)]

theorem norm_coordinate_sum_le_of_prefix_bound (lo hi : ι → ℕ) (s : Finset α)
    (coord : α → ι → ℕ) (w : (ι → ℕ) → ℂ) (a : α → ℂ)
    (hcoord : ∀ t ∈ s, coord t ∈ box lo hi) (B : ℝ)
    (hB : ∀ cap ∈ box lo hi, ‖coordinatePrefix s coord a cap‖ ≤ B) :
    ‖∑ t ∈ s, w (coord t) * a t‖ ≤ variation lo hi w * B := by
  rw [summation_by_parts_coordinates lo hi s coord w a hcoord]
  calc
    ‖∑ cap ∈ box lo hi,
        mixedDifference lo hi w cap * coordinatePrefix s coord a cap‖ ≤
        ∑ cap ∈ box lo hi,
          ‖mixedDifference lo hi w cap * coordinatePrefix s coord a cap‖ :=
      norm_sum_le _ _
    _ ≤ ∑ cap ∈ box lo hi, ‖mixedDifference lo hi w cap‖ * B := by
      apply Finset.sum_le_sum
      intro cap hcap
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB cap hcap) (norm_nonneg _)
    _ = variation lo hi w * B := by rw [variation, Finset.sum_mul]

theorem norm_coordinate_sum_le_variation_mul_max (lo hi : ι → ℕ) (s : Finset α)
    (coord : α → ι → ℕ) (w : (ι → ℕ) → ℂ) (a : α → ℂ)
    (hcoord : ∀ t ∈ s, coord t ∈ box lo hi) :
    ‖∑ t ∈ s, w (coord t) * a t‖ ≤
      variation lo hi w * coordinatePrefixMax lo hi s coord a :=
  norm_coordinate_sum_le_of_prefix_bound lo hi s coord w a hcoord _
    (coordinatePrefix_norm_le_max lo hi s coord a)

end LiLiuPrereqFouvry.Rectangle

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryRectangleSlowVariation

open scoped BigOperators

namespace LiLiuPrereqFouvry.Rectangle

private theorem wu1577_sum_bool_succ (n : ℕ) [Fintype (Fin (n + 1) → Bool)]
    (F : (Fin (n + 1) → Bool) → ℂ) :
    (∑ e, F e) = ∑ b : Bool, ∑ e : Fin n → Bool, F (Fin.cons b e) := by
  calc
    (∑ e, F e) = ∑ p : Bool × (Fin n → Bool), F (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
        (fun p => F (Fin.cons p.1 p.2)) F (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem wu1577_sum_bool_five (boolFintype : Fintype (Fin 5 → Bool)) (F : (Fin 5 → Bool) → ℂ) :
    (∑ e, F e) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        F ![b0, b1, b2, b3, b4] := by
  simp only [wu1577_sum_bool_succ, Fintype.sum_unique]
  rfl

private theorem wu1577_update_point (x : Fin 5 → ℝ) (i : Fin 5) (v : ℝ) :
    Function.update x i v =
      ![if 0 = i then v else x 0, if 1 = i then v else x 1,
        if 2 = i then v else x 2, if 3 = i then v else x 3,
        if 4 = i then v else x 4] := by
  apply funext
  simp [Fin.forall_fin_succ, Function.update]

def activeCoordinates (b : Fin 5 → Bool) : List (Fin 5) :=
  [0, 1, 2, 3, 4].filter b

def endpointDifference (b : Bool) (l h : ℝ) (f : ℝ → ℂ) : ℂ :=
  if b then f l - f h else f l

def endpointCube (b : Fin 5 → Bool) (l h : Fin 5 → ℝ)
    (f : (Fin 5 → ℝ) → ℂ) : ℂ :=
  endpointDifference (b 0) (l 0) (h 0) fun x0 =>
  endpointDifference (b 1) (l 1) (h 1) fun x1 =>
  endpointDifference (b 2) (l 2) (h 2) fun x2 =>
  endpointDifference (b 3) (l 3) (h 3) fun x3 =>
  endpointDifference (b 4) (l 4) (h 4) fun x4 =>
    f ![x0, x1, x2, x3, x4]

private theorem wu1577_point_eq_vector (x : Fin 5 → ℝ) :
    x = ![x 0, x 1, x 2, x 3, x 4] := by
  apply funext
  simp [Fin.forall_fin_succ]

set_option maxHeartbeats 2000000 in

theorem endpointCube_eq_boxDiff (b : Fin 5 → Bool) (l h : Fin 5 → ℝ)
    (f : (Fin 5 → ℝ) → ℂ) :
    endpointCube b l h f =
      (-1 : ℂ) ^ (activeCoordinates b).length *
        SlowFactor.boxDiff (activeCoordinates b) l h f l := by
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    cases h3 : b 3 <;> cases h4 : b 4 <;>
    simp [endpointCube, endpointDifference, activeCoordinates, h0, h1, h2, h3, h4,
      SlowFactor.boxDiff, wu1577_update_point]
  all_goals rw [wu1577_point_eq_vector l]
  all_goals simp
  all_goals ring

theorem activeCoordinates_nodup (b : Fin 5 → Bool) :
    (activeCoordinates b).Nodup :=
  List.Nodup.filter b (by decide)

theorem norm_endpointCube_eq (b : Fin 5 → Bool) (l h : Fin 5 → ℝ)
    (f : (Fin 5 → ℝ) → ℂ) :
    ‖endpointCube b l h f‖ =
      ‖SlowFactor.boxDiff (activeCoordinates b) l h f l‖ := by
  rw [endpointCube_eq_boxDiff, norm_mul]
  simp

def gridPoint (g : Fin 5 → ℕ → ℝ) (t : Fin 5 → ℕ) : Fin 5 → ℝ :=
  fun i => g i (t i)

private theorem wu1577_gridPoint_vector (g : Fin 5 → ℕ → ℝ) (t : Fin 5 → ℕ) :
    gridPoint g t = ![g 0 (t 0), g 1 (t 1), g 2 (t 2), g 3 (t 3), g 4 (t 4)] :=
  wu1577_point_eq_vector _

set_option maxHeartbeats 4000000 in

theorem mixedDifference_eq_endpointCube (lo hi t : Fin 5 → ℕ)
    (ht : t ∈ box lo hi) (g : Fin 5 → ℕ → ℝ) (f : (Fin 5 → ℝ) → ℂ) :
    mixedDifference lo hi (fun u => f (gridPoint g u)) t =
      endpointCube (fun i => decide (t i < hi i)) (gridPoint g t)
        (gridPoint g (fun i => min (t i + 1) (hi i))) f := by
  let : DecidableEq (Fin 5) := fun a b => Classical.propDecidable (a = b)
  have hl (i : Fin 5) : lo i ≤ t i := ((mem_box lo hi t).mp ht i).1
  have hu (i : Fin 5) : t i ≤ hi i := ((mem_box lo hi t).mp ht i).2
  have hls (i : Fin 5) : lo i ≤ t i + 1 := (hl i).trans (Nat.le_succ _)
  rw [mixedDifference_eq_corners]
  rw [wu1577_sum_bool_five _ _]
  by_cases h0 : t 0 < hi 0 <;> by_cases h1 : t 1 < hi 1 <;>
    by_cases h2 : t 2 < hi 2 <;> by_cases h3 : t 3 < hi 3 <;>
    by_cases h4 : t 4 < hi 4
  all_goals
    simp [cornerSign, Fin.prod_univ_succ, extendWeight, mem_box,
      Fin.forall_fin_succ, corner, wu1577_gridPoint_vector, endpointCube, endpointDifference,
      gridPoint, hl, hu, hls, h0, h1, h2, h3, h4]
  all_goals ring

private theorem wu1577_prod_filter_map (js : List (Fin 5)) (b : Fin 5 → Bool)
    (r : Fin 5 → ℝ) :
    ((js.filter b).map r).prod = (js.map (fun i => if b i then r i else 1)).prod := by
  induction js with
  | nil => simp
  | cons i js ih =>
    cases hb : b i <;> simp [hb, ih]

theorem sideProduct_activeCoordinates (b : Fin 5 → Bool) (l h : Fin 5 → ℝ) :
    SlowFactor.sideProduct (activeCoordinates b) l h =
      ∏ i, if b i then h i - l i else 1 := by
  unfold SlowFactor.sideProduct activeCoordinates
  rw [wu1577_prod_filter_map]
  simp [Fin.prod_univ_succ]

def cellMass (hi : ℕ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < hi then g (t + 1) - g t else 1

theorem sum_cellMass (lo hi : ℕ) (h : lo ≤ hi) (g : ℕ → ℝ) :
    (∑ t ∈ Finset.Icc lo hi, cellMass hi g t) = 1 + g hi - g lo := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top h]
  have hs : (∑ t ∈ Finset.Ico lo hi, cellMass hi g t) =
      ∑ t ∈ Finset.Ico lo hi, (g (t + 1) - g t) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp [cellMass, (Finset.mem_Ico.mp ht).2]
  rw [hs, Finset.sum_Ico_sub g h]
  simp [cellMass]
  ring

theorem norm_mixedDifference_normalizedWeight_le
    (A B V : ℝ) (hV : |A| + |B| ≤ V) (lo hi t : Fin 5 → ℕ)
    (ht : t ∈ box lo hi) (g : Fin 5 → ℕ → ℝ)
    (hg : ∀ i, Monotone (g i))
    (hlo : ∀ i, 1 ≤ g i (lo i)) (hhi : ∀ i, g i (hi i) ≤ 2) :
    ‖mixedDifference lo hi (fun u => SlowFactor.normalizedWeight A B (gridPoint g u)) t‖ ≤
      (64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5) *
        ∏ i, cellMass (hi i) (g i) (t i) := by
  have htl (i : Fin 5) : lo i ≤ t i := ((mem_box lo hi t).mp ht i).1
  have hth (i : Fin 5) : t i ≤ hi i := ((mem_box lo hi t).mp ht i).2
  have htn (i : Fin 5) : t i ≤ min (t i + 1) (hi i) :=
    le_min (Nat.le_succ _) (hth i)
  have hlohi : ∀ i, 1 ≤ gridPoint g t i ∧
      gridPoint g t i ≤ gridPoint g (fun i => min (t i + 1) (hi i)) i ∧
      gridPoint g (fun i => min (t i + 1) (hi i)) i ≤ 2 := by
    intro i
    exact ⟨(hlo i).trans (hg i (htl i)), hg i (htn i),
      (hg i (min_le_right _ _)).trans (hhi i)⟩
  have hx : ∀ i, 1 ≤ gridPoint g t i ∧ gridPoint g t i ≤ 2 :=
    fun i => ⟨(hlohi i).1, (hg i (hth i)).trans (hhi i)⟩
  rw [mixedDifference_eq_endpointCube lo hi t ht g, norm_endpointCube_eq]
  have h := SlowFactor.norm_boxDiff_normalizedWeight_le A B V hV
    (activeCoordinates (fun i => decide (t i < hi i))) (activeCoordinates_nodup _)
    (gridPoint g t) (gridPoint g (fun i => min (t i + 1) (hi i)))
    (gridPoint g t) hlohi hx
  rw [sideProduct_activeCoordinates] at h
  convert h using 2
  apply Finset.prod_congr rfl
  intro i _
  by_cases hti : t i < hi i
  · simp [cellMass, hti, gridPoint]
  · simp [cellMass, hti]

theorem variation_normalizedWeight_le
    (A B V : ℝ) (hV : |A| + |B| ≤ V) (lo hi : Fin 5 → ℕ)
    (hbox : ∀ i, lo i ≤ hi i) (g : Fin 5 → ℕ → ℝ)
    (hg : ∀ i, Monotone (g i))
    (hlo : ∀ i, 1 ≤ g i (lo i)) (hhi : ∀ i, g i (hi i) ≤ 2) :
    variation lo hi (fun u => SlowFactor.normalizedWeight A B (gridPoint g u)) ≤
      2048 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 := by
  let : DecidableEq (Fin 5) := fun a b => Classical.propDecidable (a = b)
  let C : ℝ := 64 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5
  have hV0 : 0 ≤ V := (add_nonneg (abs_nonneg A) (abs_nonneg B)).trans hV
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp :
      (∏ i : Fin 5, (1 + g i (hi i) - g i (lo i))) ≤ (32 : ℝ) := by
    calc
      (∏ i : Fin 5, (1 + g i (hi i) - g i (lo i))) ≤ ∏ _i : Fin 5, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _
          have := hg i (hbox i)
          linarith
        · intro i _
          linarith [hlo i, hhi i]
      _ = 32 := by norm_num
  calc
    variation lo hi (fun u => SlowFactor.normalizedWeight A B (gridPoint g u)) ≤
        ∑ t ∈ box lo hi, C * ∏ i, cellMass (hi i) (g i) (t i) := by
      apply Finset.sum_le_sum
      intro t ht
      exact norm_mixedDifference_normalizedWeight_le A B V hV lo hi t ht g hg hlo hhi
    _ = C * ∏ i, (1 + g i (hi i) - g i (lo i)) := by
      rw [← Finset.mul_sum, box,
        ← Finset.prod_univ_sum (fun i => Finset.Icc (lo i) (hi i))
          (fun i t => cellMass (hi i) (g i) t)]
      simp_rw [sum_cellMass _ _ (hbox _)]
    _ ≤ C * 32 := mul_le_mul_of_nonneg_left hp hC
    _ = 2048 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 := by dsimp [C]; ring

theorem variation_normalizedWeight_div_le
    (A B V : ℝ) (hV : |A| + |B| ≤ V) (lo hi : Fin 5 → ℕ)
    (hbox : ∀ i, lo i ≤ hi i) (R : Fin 5 → ℝ) (hR : ∀ i, 0 < R i)
    (hlo : ∀ i, R i ≤ (lo i : ℝ)) (hhi : ∀ i, (hi i : ℝ) ≤ 2 * R i) :
    variation lo hi (fun u => SlowFactor.normalizedWeight A B (fun i => (u i : ℝ) / R i)) ≤
      2048 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 := by
  apply variation_normalizedWeight_le A B V hV lo hi hbox
    (fun i n => (n : ℝ) / R i)
  · intro i m n hmn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) (hR i).le
  · intro i
    exact (le_div_iff₀ (hR i)).mpr (by simpa using hlo i)
  · intro i
    exact (div_le_iff₀ (hR i)).mpr (hhi i)

theorem variation_eq_zero_of_box_empty (lo hi : Fin 5 → ℕ)
    (w : (Fin 5 → ℕ) → ℂ) (h : box lo hi = ∅) :
    variation lo hi w = 0 := by
  simp [variation, h]

theorem variation_normalizedWeight_div_le_all
    (A B V : ℝ) (hV : |A| + |B| ≤ V) (lo hi : Fin 5 → ℕ)
    (R : Fin 5 → ℝ) (hR : ∀ i, 0 < R i)
    (hlo : ∀ i, R i ≤ (lo i : ℝ)) (hhi : ∀ i, (hi i : ℝ) ≤ 2 * R i) :
    variation lo hi (fun u => SlowFactor.normalizedWeight A B (fun i => (u i : ℝ) / R i)) ≤
      2048 * (6 + 2 * Real.pi) ^ 5 * (1 + V) ^ 5 := by
  by_cases hbox : ∀ i, lo i ≤ hi i
  · exact variation_normalizedWeight_div_le A B V hV lo hi hbox R hR hlo hhi
  · have hempty : box lo hi = ∅ := by
      apply (box_eq_empty_iff lo hi).mpr
      push Not at hbox
      exact hbox
    rw [variation_eq_zero_of_box_empty lo hi _ hempty]
    have hV0 : 0 ≤ V := (add_nonneg (abs_nonneg A) (abs_nonneg B)).trans hV
    positivity

end LiLiuPrereqFouvry.Rectangle

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimePartition

namespace LiLiuPrereqFouvry.CoprimePartition

abbrev BitColor (T : ℕ) := Fin (Nat.log2 T + 1) × Bool

theorem exists_separating_bit {T a b : ℕ} (ha : a ≤ T) (hb : b ≤ T)
    (hab : a ≠ b) :
    ∃ i : Fin (Nat.log2 T + 1), a.testBit i ≠ b.testBit i := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne hab
  have hT : T < 2 ^ (Nat.log2 T + 1) := by
    simpa [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
  have hil : i < Nat.log2 T + 1 := by
    by_contra h
    have hp : 2 ^ (Nat.log2 T + 1) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hi ((Nat.testBit_lt_two_pow (by omega)).trans
      (Nat.testBit_lt_two_pow (by omega)).symm)
  exact ⟨⟨i, hil⟩, hi⟩

noncomputable def bitColor (T a b : ℕ) : BitColor T :=
  if h : ∃ i : Fin (Nat.log2 T + 1), a.testBit i ≠ b.testBit i then
    ⟨Classical.choose h, a.testBit (Classical.choose h).val⟩
  else ⟨⟨0, by omega⟩, false⟩

theorem bitColor_spec {T a b : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hab : a ≠ b) :
    a.testBit (bitColor T a b).1 = (bitColor T a b).2 ∧
      b.testBit (bitColor T a b).1 ≠ (bitColor T a b).2 := by
  classical
  have h := exists_separating_bit ha hb hab
  simpa only [bitColor, dite_eq_left h, ne_eq, true_and] using
    And.intro (rfl : a.testBit (Classical.choose h).val =
      a.testBit (Classical.choose h).val) (Classical.choose_spec h).symm

theorem bitColor_cross_ne {T a b c d : ℕ}
    (ha : a ≤ T) (hb : b ≤ T) (hc : c ≤ T) (hd : d ≤ T)
    (hab : a ≠ b) (hcd : c ≠ d) (hcolor : bitColor T a b = bitColor T c d) :
    a ≠ d := by
  have h₁ := (bitColor_spec ha hb hab).1
  have h₂ := (bitColor_spec hc hd hcd).2
  rw [hcolor] at h₁
  intro h
  exact h₂ (h ▸ h₁)

noncomputable def paddedFactor (ω n pad : ℕ) (i : Fin ω) : ℕ :=
  if h : i.val < n.primeFactors.card then
    n.primeFactors.orderEmbOfFin rfl ⟨i.val, h⟩
  else pad

theorem paddedFactor_mem_or_eq (ω n pad : ℕ) (i : Fin ω) :
    paddedFactor ω n pad i ∈ n.primeFactors ∨ paddedFactor ω n pad i = pad := by
  classical
  unfold paddedFactor
  split
  · exact Or.inl (Finset.orderEmbOfFin_mem _ _ _)
  · exact Or.inr rfl

theorem exists_paddedFactor {ω n p : ℕ} (hω : n.primeFactors.card ≤ ω)
    (hp : p ∈ n.primeFactors) (pad : ℕ) :
    ∃ i : Fin ω, paddedFactor ω n pad i = p := by
  classical
  have hp' : p ∈ Set.range (n.primeFactors.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hp
  obtain ⟨i, hi⟩ := hp'
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hω⟩, ?_⟩
  simpa only [paddedFactor, dite_eq_left i.isLt] using hi

theorem paddedFactor_le {T ω n pad : ℕ} (hn : n ≤ T) (hpad : pad ≤ T)
    (i : Fin ω) : paddedFactor ω n pad i ≤ T := by
  rcases paddedFactor_mem_or_eq ω n pad i with h | h
  · exact (Nat.le_of_mem_primeFactors h).trans hn
  · rw [h]
    exact hpad

theorem paddedFactor_ne {ω a b : ℕ} (hab : a.Coprime b) (i j : Fin ω) :
    paddedFactor ω a 0 i ≠ paddedFactor ω b 1 j := by
  intro heq
  rcases paddedFactor_mem_or_eq ω a 0 i with ha | ha <;>
    rcases paddedFactor_mem_or_eq ω b 1 j with hb | hb
  · exact (Finset.disjoint_left.mp hab.disjoint_primeFactors) ha (heq ▸ hb)
  · exact (Nat.prime_of_mem_primeFactors ha).ne_one (heq.trans hb)
  · exact (Nat.prime_of_mem_primeFactors hb).ne_zero (heq.symm.trans ha)
  · omega

abbrev MatrixColor (T ω : ℕ) := Fin ω → Fin ω → BitColor T

noncomputable def matrixColor (T ω : ℕ) (a : ℕ × ℕ) : MatrixColor T ω :=
  fun i j => bitColor T (paddedFactor ω a.1 0 i) (paddedFactor ω a.2 1 j)

theorem card_matrixColor (T ω : ℕ) :
    Fintype.card (MatrixColor T ω) = (2 * (Nat.log2 T + 1)) ^ (ω ^ 2) := by
  simp [MatrixColor, ← pow_mul, pow_two, Nat.mul_comm]

theorem matrixColor_cross_coprime {T ω a b c d : ℕ} (hT : 1 ≤ T)
    (ha₀ : a ≠ 0) (hd₀ : d ≠ 0)
    (ha : a ≤ T) (hb : b ≤ T) (hc : c ≤ T) (hd : d ≤ T)
    (haω : a.primeFactors.card ≤ ω) (hdω : d.primeFactors.card ≤ ω)
    (hab : a.Coprime b) (hcd : c.Coprime d)
    (hcolor : matrixColor T ω (a, b) = matrixColor T ω (c, d)) :
    a.Coprime d := by
  apply (Nat.disjoint_primeFactors ha₀ hd₀).mp
  rw [Finset.disjoint_left]
  intro p hpa hpd
  obtain ⟨i, hi⟩ := exists_paddedFactor haω hpa 0
  obtain ⟨j, hj⟩ := exists_paddedFactor hdω hpd 1
  have hcol := congrFun (congrFun hcolor i) j
  have hne := bitColor_cross_ne
    (paddedFactor_le ha (Nat.zero_le T) i) (paddedFactor_le hb hT j)
    (paddedFactor_le hc (Nat.zero_le T) i) (paddedFactor_le hd hT j)
    (paddedFactor_ne hab i j) (paddedFactor_ne hcd i j) hcol
  exact hne (hi.trans hj.symm)

def admissiblePairs (T ω : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 T) ×ˢ (Finset.Icc 1 T)).filter
    (fun a => a.1.Coprime a.2 ∧ a.1.primeFactors.card ≤ ω ∧
      a.2.primeFactors.card ≤ ω)

theorem mem_admissiblePairs {T ω : ℕ} {a : ℕ × ℕ} :
    a ∈ admissiblePairs T ω ↔
      (1 ≤ a.1 ∧ a.1 ≤ T) ∧ (1 ≤ a.2 ∧ a.2 ≤ T) ∧
        a.1.Coprime a.2 ∧ a.1.primeFactors.card ≤ ω ∧ a.2.primeFactors.card ≤ ω := by
  simp only [admissiblePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

noncomputable def cell (T ω : ℕ) (κ : MatrixColor T ω) : Finset (ℕ × ℕ) :=
  (admissiblePairs T ω).filter (fun a => matrixColor T ω a = κ)

theorem mem_cell {T ω : ℕ} {κ : MatrixColor T ω} {a : ℕ × ℕ} :
    a ∈ cell T ω κ ↔ a ∈ admissiblePairs T ω ∧ matrixColor T ω a = κ := by
  classical
  exact Finset.mem_filter

theorem cell_cross_coprime {T ω : ℕ} {κ : MatrixColor T ω} {a b : ℕ × ℕ}
    (ha : a ∈ cell T ω κ) (hb : b ∈ cell T ω κ) : a.1.Coprime b.2 := by
  obtain ⟨ha, hca⟩ := mem_cell.mp ha
  obtain ⟨hb, hcb⟩ := mem_cell.mp hb
  obtain ⟨ha₁, ha₂, hac, haw, _⟩ := mem_admissiblePairs.mp ha
  obtain ⟨hb₁, hb₂, hbc, _, hbw⟩ := mem_admissiblePairs.mp hb
  exact matrixColor_cross_coprime (ha₁.1.trans ha₁.2) (by omega) (by omega)
    ha₁.2 ha₂.2 hb₁.2 hb₂.2 haw hbw hac hbc (hca.trans hcb.symm)

noncomputable def partition (T ω : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (((admissiblePairs T ω).image (matrixColor T ω)).image (cell T ω))

theorem mem_partition {T ω : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ partition T ω ↔ ∃ a ∈ admissiblePairs T ω, cell T ω (matrixColor T ω a) = s := by
  classical
  simp [partition]

theorem partition_cross_coprime {T ω : ℕ} {s : Finset (ℕ × ℕ)}
    (hs : s ∈ partition T ω) {a b : ℕ × ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    a.1.Coprime b.2 := by
  obtain ⟨c, _, rfl⟩ := mem_partition.mp hs
  exact cell_cross_coprime ha hb

theorem card_partition_le (T ω : ℕ) :
    (partition T ω).card ≤ (2 * (Nat.log2 T + 1)) ^ (ω ^ 2) := by
  classical
  calc
    (partition T ω).card ≤ ((admissiblePairs T ω).image (matrixColor T ω)).card :=
      Finset.card_image_le
    _ ≤ Fintype.card (MatrixColor T ω) := Finset.card_le_univ _
    _ = _ := card_matrixColor T ω

end LiLiuPrereqFouvry.CoprimePartition

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimePartitionLogarithmic

namespace LiLiuPrereqFouvry.CoprimePartition

noncomputable def partitionConstant : ℝ := 4 / Real.log 2

theorem partitionConstant_pos : 0 < partitionConstant := by
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem bitColor_card_le_log {T : ℕ} (hT : 2 ≤ T) :
    (2 * (Nat.log2 T + 1) : ℕ) ≤ partitionConstant * Real.log T := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log T :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hnat : (Nat.log2 T : ℝ) ≤ Real.log T / Real.log 2 := Real.log2_le_logb T
  have hnat' := (le_div_iff₀ htwo).mp hnat
  have hbound : (2 * (Nat.log2 T + 1) : ℕ) * Real.log 2 ≤ 4 * Real.log T := by
    push_cast
    nlinarith
  rw [partitionConstant, div_mul_eq_mul_div]
  exact (le_div_iff₀ htwo).mpr hbound

theorem card_partition_le_log {T : ℕ} (hT : 2 ≤ T) (ω : ℕ) :
    ((partition T ω).card : ℝ) ≤ (partitionConstant * Real.log T) ^ (ω ^ 2) := by
  calc
    ((partition T ω).card : ℝ) ≤ ((2 * (Nat.log2 T + 1)) ^ (ω ^ 2) : ℕ) := by
      exact_mod_cast card_partition_le T ω
    _ ≤ (partitionConstant * Real.log T) ^ (ω ^ 2) := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast bitColor_card_le_log hT) _

noncomputable def realPartition (T : ℝ) (ω : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  partition ⌊T⌋₊ ω

theorem card_realPartition_le_log {T : ℝ} (hT : 2 ≤ T) (ω : ℕ) :
    ((realPartition T ω).card : ℝ) ≤ (partitionConstant * Real.log T) ^ (ω ^ 2) := by
  have hT₀ : 0 ≤ T := by linarith
  have hfloor : 2 ≤ ⌊T⌋₊ := (Nat.le_floor_iff hT₀).mpr (by exact_mod_cast hT)
  have hfloor₀ : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast (by omega : 0 < ⌊T⌋₊)
  calc
    ((realPartition T ω).card : ℝ) ≤
        (partitionConstant * Real.log (⌊T⌋₊ : ℝ)) ^ (ω ^ 2) :=
      card_partition_le_log hfloor ω
    _ ≤ _ := pow_le_pow_left₀
      (mul_nonneg partitionConstant_pos.le (Real.log_natCast_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.log_le_log hfloor₀ (Nat.floor_le hT₀))
        partitionConstant_pos.le) _

end LiLiuPrereqFouvry.CoprimePartition

end

section

-- Source: QuarterTrimIntegral

open Set MeasureTheory

namespace QuarterTrim

noncomputable def alpha : ℝ := 100 / 1327

noncomputable def d : ℝ := 1 / 4 - 3 * alpha

noncomputable def q : ℝ := 211041 / 10000000

noncomputable def top (x : ℝ) : ℝ := 1 / 2 - 2 * alpha - x

noncomputable def u (x y : ℝ) : ℝ := (1 / 2 - x - y) / alpha

noncomputable def kernel (p : ℝ → ℝ) (x y : ℝ) : ℝ :=
  p (u x y) / (x * y * (1 / 2 - x - y))

def triangle (x y : ℝ) : Prop :=
  x ∈ Icc alpha (alpha + d) ∧ y ∈ Icc (1 / 4) (top x)

noncomputable def loss (p : ℝ → ℝ) : ℝ :=
  4 * ∫ x in alpha..alpha + d, ∫ y in (1 / 4)..top x, kernel p x y

theorem alpha_pos : 0 < alpha := by norm_num [alpha]

theorem d_pos : 0 < d := by norm_num [d, alpha]

theorem q_pos : 0 < q := by norm_num [q]

theorem top_ge {x : ℝ} (hx : x ∈ Icc alpha (alpha + d)) : 1 / 4 ≤ top x := by
  dsimp [top, d] at *
  linarith [hx.2]

theorem triangle_coordinates {x y : ℝ} (h : triangle x y) :
    alpha ≤ x ∧ (1 / 4 : ℝ) ≤ y ∧ 2 * alpha ≤ 1 / 2 - x - y := by
  rcases h with ⟨hx, hy⟩
  dsimp [top] at hy
  exact ⟨hx.1, hy.1, by linarith [hy.2]⟩

theorem kernel_bounds {p : ℝ → ℝ} {x y : ℝ} (h : triangle x y)
    (hp : 0 ≤ p (u x y) ∧ p (u x y) ≤ q) :
    0 ≤ kernel p x y ∧ kernel p x y ≤ 2 * q / alpha ^ 2 := by
  obtain ⟨hx, hy, hz⟩ := triangle_coordinates h
  have ha := alpha_pos
  have hx0 : 0 ≤ x := le_trans (le_of_lt ha) hx
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 < 1 / 2 - x - y := by linarith
  have hxy : alpha * (1 / 4) ≤ x * y :=
    mul_le_mul hx hy (by norm_num) hx0
  have hden : alpha ^ 2 / 2 ≤ x * y * (1 / 2 - x - y) := by
    have hh := mul_le_mul hxy hz (by positivity : 0 ≤ 2 * alpha)
      (mul_nonneg hx0 hy0)
    nlinarith
  have hden0 : 0 < x * y * (1 / 2 - x - y) :=
    mul_pos (mul_pos (lt_of_lt_of_le ha hx) (by linarith)) hz0
  constructor
  · exact div_nonneg hp.1 (le_of_lt hden0)
  · unfold kernel
    apply (div_le_iff₀ hden0).2
    have ha2 : 0 < alpha ^ 2 := sq_pos_of_pos ha
    have hh : q ≤ (2 * q / alpha ^ 2) * (alpha ^ 2 / 2) := by
      have he : (2 * q / alpha ^ 2) * (alpha ^ 2 / 2) = q := by
        field_simp
      rw [he]
    have hq : 0 ≤ q := le_of_lt q_pos
    exact hp.2.trans (hh.trans (mul_le_mul_of_nonneg_left hden (by positivity)))

end QuarterTrim

end

section

-- Source: QuarterTrimGeometry

open Set MeasureTheory

noncomputable section

namespace QuarterTrim

noncomputable def beta : ℝ := 25 / 206

theorem fixed_geometry :
    3 * alpha / 2 < beta ∧ beta < 7 * alpha / 4 ∧
    beta < (1 / 4 : ℝ) ∧ alpha + d < beta := by
  norm_num [alpha, beta, d]

end QuarterTrim

end

end
