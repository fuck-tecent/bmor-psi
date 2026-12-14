import Mathlib
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg
import Conjectures.TwinPrimes.FqtPoleDecoupling

/-
Progression sums, extension fields, and exponential polynomials.

Repeated bases are combined and zero bases discarded at positive times before
applying the pole bound. We keep the missing weight in the progression average
and connect the finite sums with the two finite support sums in the statement.
-/

noncomputable section
namespace TgfqtShortProof

section
open Finset
open scoped Classical

section Merge

variable {ι : Type} (s : Finset ι) (α c : ι → ℂ)

def roots : Finset ℂ := (s.image α).erase 0

def coeff (z : ℂ) : ℂ := ∑ i ∈ s, if α i = z then c i else 0

theorem merge_sum {r : ℕ} (hr : 1 ≤ r) :
    ∑ z ∈ roots s α, coeff s α c z * z^r = ∑ i ∈ s, c i * α i ^ r := by
  simp only [coeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq]
  by_cases h : α i = 0
  · simp [h, zero_pow (show r ≠ 0 by omega)]
  · exact ite_eq_left (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem α hi⟩)

theorem merge_mass :
    ∑ z ∈ roots s α, ‖coeff s α c z‖ ≤ ∑ i ∈ s, ‖c i‖ := by
  calc
    _ ≤ ∑ z ∈ roots s α, ∑ i ∈ s, ‖if α i = z then c i else (0:ℂ)‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [apply_ite (fun x : ℂ => ‖x‖), norm_zero, Finset.sum_ite_eq]
      split
      · exact le_rfl
      · exact norm_nonneg _

theorem poles_unmerged {M C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hM : ∑ i ∈ s, ‖c i‖ ≤ M)
    (h : ∀ r : ℕ, 1 ≤ r → ‖∑ i ∈ s, c i * α i ^ r‖ ≤ C * R ^ r) :
    ∀ r : ℕ, 1 ≤ r → ‖∑ i ∈ s, c i * α i ^ r‖ ≤ M * R ^ r := by
  let t := roots s α
  let e := (Fintype.equivFin ↥t).symm
  let v := fun i => (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv0 : ∀ i, v i ≠ 0 := fun i => (Finset.mem_erase.mp (e i).property).1
  have transfer {β : Type} [AddCommMonoid β] (f : ℂ → β) :
      (∑ i, f (v i)) = ∑ z ∈ t, f z := by
    calc
      _ = ∑ z : ↥t, f z.val := Equiv.sum_comp e (fun z => f z.val)
      _ = ∑ z ∈ t, f z := Finset.sum_attach t f
  let w := fun i => coeff s α c (v i)
  have he (r : ℕ) (hr : 1 ≤ r) :
      (∑ i, w i * v i ^ r) = ∑ i ∈ s, c i * α i ^ r :=
    (transfer (fun z => coeff s α c z * z ^ r)).trans (merge_sum s α c hr)
  have hw : ∑ i, ‖w i‖ ≤ M :=
    (transfer (fun z => ‖coeff s α c z‖)).le.trans ((merge_mass s α c).trans hM)
  have hh (r : ℕ) (hr : 1 ≤ r) : ‖∑ i, w i * v i ^ r‖ ≤ C * R ^ r := by
    rw [he r hr]
    exact h r hr
  have key := Conjectures.TwinPrimes.FqtPoleDecoupling _ v w M C R hv hv0 hC hR hw hh
  intro r hr
  rw [← he r hr]
  exact key.2.1 r hr

end Merge

theorem from_traces {T : ℕ → ℝ} {M C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hbound : ∀ r : ℕ, 1 ≤ r → |T r| ≤ C * R ^ r)
    {ι : Type} (s : Finset ι) (α c : ι → ℂ) (hM : ∑ i ∈ s, ‖c i‖ ≤ M)
    (hexp : ∀ r : ℕ, 1 ≤ r → (T r : ℂ) = ∑ i ∈ s, c i * α i ^ r) :
    ∀ r : ℕ, 1 ≤ r → |T r| ≤ M * R ^ r := by
  have he (r : ℕ) (hr : 1 ≤ r) : ‖∑ i ∈ s, c i * α i ^ r‖ = |T r| := by
    rw [← hexp r hr, Complex.norm_real, Real.norm_eq_abs]
  have hk := poles_unmerged s α c hC hR hM fun r hr => (he r hr).le.trans (hbound r hr)
  exact fun r hr => (he r hr).ge.trans (hk r hr)

end

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
section

def eulerFactor (z : ℂ) : ℂ[X] := 1 - C z * X

theorem euler_prod_succ (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    (Q * eulerFactor z).coeff (n+1) = Q.coeff (n+1) - Q.coeff n * z := by
  rw [eulerFactor, mul_sub, mul_one, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C]

theorem euler_partial (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    ∑ k ∈ range (n+1), z^(k+1) * (Q * eulerFactor z).coeff (n-k) = z * Q.coeff n := by
  induction n with
  | zero => simp [eulerFactor]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, euler_prod_succ]
    simp only [Nat.add_sub_add_right]
    have he : (∑ k ∈ range (n+1), z ^ (k+1+1) * (Q * eulerFactor z).coeff (n-k)) =
        z * (z * Q.coeff n) := by
      conv_rhs => rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ' z (k+1), mul_assoc]
    rw [he]
    ring

theorem euler_column (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    ∑ k ∈ Icc 1 (n+1), -z^k * (Q * eulerFactor z).coeff (n+1-k) =
      (Q * derivative (eulerFactor z)).coeff n := by
  have h : derivative (eulerFactor z) = -C z := by simp [eulerFactor]
  rw [h, mul_neg, coeff_neg, coeff_mul_C, mul_comm (Q.coeff n) z, ← euler_partial,
    ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨k-1, mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [Nat.add_sub_add_right, neg_mul]

def powers {r : ℕ} (α : Fin r → ℂ) (k : ℕ) : ℂ := ∑ i, -(α i)^k

theorem newton_identity {r : ℕ} {α : Fin r → ℂ} {P : ℂ[X]}
    (he : P = ∏ i, eulerFactor (α i)) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), powers α k * P.coeff (n+1-k)) = ((n+1:ℕ):ℂ) * P.coeff (n+1) := by
  have h (i : Fin r) (_ : i ∈ univ) :
      (∑ k ∈ Icc 1 (n+1), -(α i)^k * P.coeff (n+1-k)) =
        ((∏ j ∈ univ.erase i, eulerFactor (α j)) * derivative (eulerFactor (α i))).coeff n := by
    rw [← euler_column, Finset.prod_erase_mul _ _ (mem_univ i), he]
  simp only [powers, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl h, ← finsetSum_coeff, ← derivative_prod_finset,
    ← he, coeff_derivative, Nat.cast_succ, mul_comm]

theorem prod_as_fin {M : Type} [CommMonoid M] (w : Multiset ℂ) (f : ℂ → M) :
    ∃ r : ℕ, r = w.card ∧ ∃ β : Fin r → ℂ,
      (w.map f).prod = ∏ i, f (β i) ∧ ∀ i, β i ∈ w := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep w
  change ∃ r : ℕ, r = (l:Multiset ℂ).card ∧ ∃ β : Fin r → ℂ, _
  refine ⟨l.length, rfl, l.get, ?_, fun i => List.get_mem l i⟩
  change (Multiset.map f (l : Multiset ℂ)).prod = _
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
  have h : List.ofFn (fun i => f (l.get i)) = l.map f := by
    have hm := congrArg (List.map f) (List.ofFn_get l)
    rw [List.map_ofFn] at hm
    exact hm
  rw [h]

theorem factor_polynomial {P : ℂ[X]} (hP : P.coeff 0 = 1) :
    ∃ r : ℕ, r = P.natDegree ∧ ∃ α : Fin r → ℂ, P = ∏ i, eulerFactor (α i) := by
  have hs := IsAlgClosed.splits P
  obtain ⟨r, hr, β, hb, hm⟩ := prod_as_fin P.roots (fun x => X - C x)
  refine ⟨r, hr.trans hs.natDegree_eq_card_roots.symm, (fun i => (β i)⁻¹), ?_⟩
  have hP0 : P.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hP]
  have hp : P ≠ 0 := by intro h; simp [h] at hP0
  have hfactor (i : Fin r) : X - C (β i) = C (-(β i)) * eulerFactor (β i)⁻¹ := by
    have hne : β i ≠ 0 := by
      intro h
      have hroot := (Polynomial.mem_roots hp).mp (hm i)
      rw [Polynomial.IsRoot, h, hP0] at hroot
      exact one_ne_zero hroot
    rw [eulerFactor, mul_sub, mul_one, ← mul_assoc, ← C_mul]
    simp [hne]
    ring
  have he := hs.eq_prod_roots
  rw [hb] at he
  simp_rw [hfactor] at he
  rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul] at he
  have hc := congrArg (fun F : ℂ[X] => F.eval 0) he
  simp [hP0, eval_prod, eulerFactor] at hc
  nth_rw 1 [he]
  rw [← hc, C_1, one_mul]

end

section

theorem positive_poles {r : ℕ} {β : Fin r → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖powers β n‖ ≤ C * R^n) (i : Fin r) : ‖β i‖ ≤ R := by
  let t := roots univ β
  let e := (Fintype.equivFin ↥t).symm
  let v := fun j => (e j).val
  let w := fun j => coeff univ β (fun _ => 1) (v j)
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv0 : ∀ j, v j ≠ 0 := fun j => (mem_erase.mp (e j).property).1
  have hw (j) : w j ≠ 0 := by
    have hj := (mem_erase.mp (e j).property).2
    obtain ⟨l, _, hl⟩ := mem_image.mp hj
    have hp : 0 < (univ.filter fun i => β i = v j).card :=
      card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    unfold w coeff
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hp.ne'
  have hs (n : ℕ) (hn : 1 ≤ n) : ‖∑ j, w j * v j ^ n‖ ≤ C * R^n := by
    have ht : (∑ j, w j * v j^n) = ∑ z ∈ t, coeff univ β (fun _ => 1) z * z^n := by
      exact (Equiv.sum_comp e (fun z => coeff univ β (fun _ => 1) z.val * z.val^n)).trans
        (Finset.sum_attach t (fun z => coeff univ β (fun _ => 1) z * z^n))
    rw [ht, show t = roots univ β from rfl, merge_sum _ _ _ hn]
    simpa only [powers, one_mul, Finset.sum_neg_distrib, norm_neg] using hb n hn
  have h := (Conjectures.TwinPrimes.FqtPoleDecoupling _ v w _ C R hv hv0 hC hR
    le_rfl hs).1
  by_cases hi : β i = 0
  · rw [hi, norm_zero]
    exact hR.le
  have ht : β i ∈ t := mem_erase.mpr ⟨hi, mem_image_of_mem β (mem_univ _)⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨β i, ht⟩
  have he : v j = β i := congrArg Subtype.val hj
  rw [← he]
  exact h j (hw j)

theorem ray_poles {r d : ℕ} (hd : 1 ≤ d) {α : Fin r → ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ s : ℕ, 1 ≤ s → ‖powers α (d*s)‖ ≤ C * R^(d*s)) :
    ∀ i, ‖α i‖ ≤ R := by
  let β := fun i => α i ^ d
  have hh (s : ℕ) (hs : 1 ≤ s) : ‖powers β s‖ ≤ C * (R^d)^s := by
    simpa only [powers, β, pow_mul] using h s hs
  intro i
  have ht := positive_poles hC (pow_pos hR d) hh i
  unfold β at ht
  rw [norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hR.le ht

theorem bound_powers {r : ℕ} {α : Fin r → ℂ} {R : ℝ} (h : ∀ i, ‖α i‖ ≤ R) (n : ℕ) :
    ‖powers α n‖ ≤ r * R^n := by
  calc
    _ ≤ ∑ i, ‖-(α i)^n‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, R^n := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) n
    _ = _ := by simp

end

end

section
open Real

/- Numerical bounds for the fixed logarithmic saving. -/

def saving (q : ℝ) (p : ℕ) : ℝ :=
  Real.logb q (Real.sqrt q / (600 * Real.exp 1 * p)) / 2

def radius (q : ℝ) (d : ℕ) : ℝ :=
  q ^ (((d : ℝ) + 1) / 2)

theorem degree_window {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 101*n/200) :
    2 ≤ n ∧ m < n ∧ 99*n ≤ 200*(n-m) ∧ 49*n ≤ 100*(n-m) ∧
    5*n ≤ 11*(n-m) ∧ n ≤ 3*(n-m) := by
  omega

theorem base_lower {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (4608 : ℝ) < 600 * Real.exp 1 * p := by
  have h2 := hp.two_le
  obtain ⟨k, hk⟩ := ho
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have he := Real.exp_one_gt_d9
  calc
    (4608 : ℝ) < 600 * Real.exp 1 * 3 := by linarith only [he]
    _ ≤ 600 * Real.exp 1 * p := by gcongr

theorem saving_bounds {p : ℕ} {q : ℝ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ) ^ 2 < q) :
    1 < q ∧ 0 < saving q p ∧ saving q p < 1 / 4 := by
  have hb := base_lower hp ho
  have h1 : (1 : ℝ) < 600 * Real.exp 1 * p := by linarith only [hb]
  have h0 := zero_lt_one.trans h1
  have hq : 1 < q := by nlinarith only [h1, h]
  have hq0 := zero_lt_one.trans hq
  have hs : 600 * Real.exp 1 * p < Real.sqrt q := Real.lt_sqrt_of_sq_lt h
  have hr : 1 < Real.sqrt q / (600 * Real.exp 1 * p) := (one_lt_div h0).mpr hs
  have hu : Real.sqrt q / (600 * Real.exp 1 * p) < Real.sqrt q :=
    div_lt_self (Real.sqrt_pos.2 hq0) h1
  refine ⟨hq, div_pos (Real.logb_pos hq hr) (by norm_num), ?_⟩
  have hl := Real.logb_lt_logb hq (zero_lt_one.trans hr) hu
  rw [Real.sqrt_eq_rpow, Real.logb_rpow hq0 hq.ne'] at hl
  unfold saving
  rw [Real.sqrt_eq_rpow]
  linarith only [hl]

theorem target_base {p : ℕ} {q : ℝ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ) ^ 2 < q) :
    4608 * Real.sqrt q ≤ q ^ (1 - saving q p) := by
  obtain ⟨hq, hd, _⟩ := saving_bounds hp ho h
  have hq0 := zero_lt_one.trans hq
  let A := 600 * Real.exp 1 * (p : ℝ)
  have hA : 4608 < A := base_lower hp ho
  have hA0 : 0 < A := by linarith only [hA]
  have hs := Real.sqrt_pos.2 hq0
  have he : 2 * saving q p = Real.logb q (Real.sqrt q / A) := by
    unfold saving A
    ring
  calc
    4608 * Real.sqrt q ≤ A * Real.sqrt q :=
      mul_le_mul_of_nonneg_right hA.le hs.le
    _ = q ^ (1 - 2 * saving q p) := by
      rw [he, Real.rpow_sub hq0, Real.rpow_one, Real.rpow_logb hq0 hq.ne' (div_pos hs hA0)]
      rw [eq_div_iff (div_pos hs hA0).ne']
      calc
        A * Real.sqrt q * (Real.sqrt q / A) = (Real.sqrt q)^2 := by field_simp
        _ = q := Real.sq_sqrt hq0.le
    _ ≤ q ^ (1 - saving q p) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hd])

theorem linear_budget {n d : ℕ} (hnd : n ≤ 3*d) :
    (n : ℝ) ≤ 24 * (9/8 : ℝ)^d := by
  have hn : (n : ℝ) ≤ 3 * d := by exact_mod_cast hnd
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/8 by norm_num) d
  rw [show (1:ℝ) + 1/8 = 9/8 by norm_num] at hb
  linarith only [hn, hb]

theorem radius_eq {q : ℝ} (hq : 0 < q) (d : ℕ) :
    radius q d = Real.sqrt q * (Real.sqrt q)^d := by
  unfold radius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
  congr 1
  ring

theorem absorb_loss {q : ℝ} {p n m : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ)^2 < q) (hmn : m ≤ 101*n/200) :
    (m : ℝ) ≤ 24 * q ^ ((1 - saving q p) * ((n-m : ℕ) : ℝ)) := by
  have hq := (saving_bounds hp ho h).1
  have hq0 := zero_lt_one.trans hq
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hq.le (by norm_num)
  have ht : (9/8:ℝ) ≤ q ^ (1 - saving q p) :=
    le_trans (by linarith only [hs]) (target_base hp ho h)
  rw [Real.rpow_mul_natCast hq0.le]
  exact le_trans (linear_budget (n := m) (d := n-m) (by omega))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) (by norm_num))

end

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
section
open scoped Classical

/- The average over units has a missing term. -/

section

variable {K : Type} [Field K]

def weight (f : Polynomial K) : ℝ :=
  ∑ᶠ P : Polynomial K,
    if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a
    then (P.natDegree : ℝ) else 0

def original (n : ℕ) (g a : Polynomial K) : ℝ :=
  ∑ᶠ f : Polynomial K, if (f.Monic ∧ f.natDegree = n) ∧ g ∣ f - a then weight f else 0

def phi (g : Polynomial K) : ℝ :=
  (Set.ncard {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} : ℝ)

theorem congr_mod (g f a : Polynomial K) :
    g ∣ f - (a % g) ↔ g ∣ f - a := by
  have he := EuclideanDomain.div_add_mod a g
  have h : f - a % g = f - a + g * (a / g) := by linear_combination -he
  rw [h]
  exact dvd_add_left (dvd_mul_right g (a / g))

theorem rep_coprime (g a : Polynomial K) :
    IsCoprime (a % g) g ↔ IsCoprime a g :=
  isCoprime_mod_iff

variable [Fintype K] [DecidableEq K]

def reps (g : Polynomial K) : Finset (Polynomial K) :=
  sel (low g.natDegree) (fun a => IsCoprime a g)

def ap (n : ℕ) (g a : Polynomial K) : ℝ :=
  (sel (mon n) (fun f => g ∣ f - a)).sum Λ

def missing (n : ℕ) (g : Polynomial K) : ℕ :=
  (sel (primes g) (fun P => P.natDegree ∣ n)).sum Polynomial.natDegree

theorem mem_reps {a g : Polynomial K} (hg : g.Monic) :
    a ∈ reps g ↔ a.degree < g.degree ∧ IsCoprime a g := by
  rw [reps, mem_sel, mem_low_iff_degree_lt, Polynomial.degree_eq_natDegree hg.ne_zero]

theorem rep_mem {a g : Polynomial K} (hg : g.Monic) (ha : IsCoprime a g) :
    a % g ∈ reps g :=
  (mem_reps hg).mpr ⟨degree_mod_lt _ hg.ne_zero, (rep_coprime g a).mpr ha⟩

theorem reps_nonempty {g : Polynomial K} (hg : g.Monic) : (reps g).Nonempty :=
  ⟨1 % g, rep_mem hg isCoprime_one_left⟩

theorem phi_eq_card {g : Polynomial K} (hg : g.Monic) : phi g = ((reps g).card : ℝ) := by
  have he : {a : Polynomial K | a.degree < g.degree ∧ IsCoprime a g} = (reps g : Set _) := by
    ext a
    exact (mem_reps hg).symm
  rw [phi, he, Set.ncard_coe_finset]

theorem phi_one_le {g : Polynomial K} (hg : g.Monic) : 1 ≤ phi g := by
  rw [phi_eq_card hg]
  exact_mod_cast Finset.card_pos.mpr (reps_nonempty hg)

theorem phi_pos {g : Polynomial K} (hg : g.Monic) : 0 < phi g :=
  lt_of_lt_of_le zero_lt_one (phi_one_le hg)

theorem weight_eq {f : Polynomial K} (hf : f ≠ 0) : weight f = Λ f := by
  unfold weight Λ
  rw [finsum_eq_sum_of_support_subset _ (s := primes f)]
  · refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hm, hi, _⟩ := (mem_primes_iff hf).mp hP
    simp only [hm, hi, true_and, Nat.succ_le_iff]
  · intro P hP
    have ht : P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a := by
      by_contra hn
      exact hP (ite_eq_right hn)
    obtain ⟨hm, hi, i, hpos, he⟩ := ht
    exact (mem_primes_iff hf).mpr ⟨hm, hi, he.symm ▸ dvd_pow_self _ hpos.ne'⟩

theorem original_eq (n : ℕ) (g a : Polynomial K) : original n g a = ap n g a := by
  unfold original ap
  rw [finsum_eq_sum_of_support_subset _ (s := sel (mon n) (fun f => g ∣ f - a))]
  · refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hmon, hdvd⟩ := mem_sel.mp hf
    have hM := mem_mon_iff.mp hmon
    rw [ite_eq_left ⟨hM, hdvd⟩, weight_eq hM.1.ne_zero]
  · intro f hf
    apply mem_sel.mpr
    rw [mem_mon_iff]
    by_contra hn
    exact hf (ite_eq_right hn)

theorem ap_mod (n : ℕ) (g a : Polynomial K) : ap n g (a % g) = ap n g a := by
  unfold ap
  have he : sel (mon n) (fun f => g ∣ f - a % g) = sel (mon n) (fun f => g ∣ f - a) := by
    ext f
    rw [mem_sel, mem_sel, congr_mod]
  rw [he]

theorem average_exact {n : ℕ} (hn : 1 ≤ n) {g : Polynomial K} (hg : g.Monic) :
    (∑ b ∈ reps g, ap n g b) = (Fintype.card K : ℝ)^n - (missing n g : ℝ) ∧
      missing n g ≤ g.natDegree :=
  (Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg.2.2 K n hn g hg).2

theorem error_identity {n : ℕ} (hn : 1 ≤ n) {g : Polynomial K} (hg : g.Monic)
    (a : Polynomial K) :
    ap n g a - (Fintype.card K : ℝ)^n / phi g =
      ((∑ b ∈ reps g, (ap n g a - ap n g b)) - missing n g) / phi g := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, (average_exact hn hg).1,
    ← phi_eq_card hg]
  have hphi := (phi_pos hg).ne'
  field_simp
  ring

theorem error_le_of_pair {n : ℕ} (hn : 1 ≤ n) {g a : Polynomial K} (hg : g.Monic)
    (_ha : IsCoprime a g) {R : ℝ}
    (hpair : ∀ b ∈ reps g, |ap n g (a % g) - ap n g b| ≤ R) :
    |original n g a - (Fintype.card K : ℝ)^n / phi g| ≤ R + g.natDegree := by
  have hphi := phi_pos hg
  have hE : (missing n g : ℝ) ≤ (g.natDegree : ℝ) := by exact_mod_cast (average_exact hn hg).2
  rw [original_eq, ← ap_mod n g a, error_identity hn hg, abs_div, abs_of_pos hphi]
  apply (div_le_iff₀ hphi).mpr
  have hdiff : |∑ b ∈ reps g, (ap n g (a % g) - ap n g b)| ≤ phi g * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hpair).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, phi_eq_card hg]
  calc
    _ ≤ |∑ b ∈ reps g, (ap n g (a % g) - ap n g b)| + |(missing n g : ℝ)| :=
      abs_sub _ _
    _ ≤ phi g * R + g.natDegree * phi g := by
      rw [abs_of_nonneg (Nat.cast_nonneg (missing n g) : 0 ≤ (missing n g : ℝ))]
      exact add_le_add hdiff (hE.trans (le_mul_of_one_le_right (by positivity) (phi_one_le hg)))
    _ = _ := by ring

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def progression (n : ℕ) (g a : Polynomial K) : Finset (Polynomial K) :=
  sel (mon n) (fun f => g ∣ f - a)

theorem mem_progression {n : ℕ} {g a f : Polynomial K} :
    f ∈ progression n g a ↔ (f.Monic ∧ f.natDegree = n) ∧ g ∣ f - a := by
  rw [progression, mem_sel, mem_mon_iff]

theorem progression_card {n : ℕ} {g : Polynomial K} (hg : g.Monic)
    (hm : g.natDegree ≤ n) (a : Polynomial K) :
    (progression n g a).card = Fintype.card K ^ (n-g.natDegree) := by
  let r := a % g
  have hr : r.degree < (n : WithBot ℕ) :=
    (degree_mod_lt a hg.ne_zero).trans_le (by rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast hm)
  rw [← card_mon (F := K)]
  symm
  refine Finset.card_bij (fun b _ => r + g*b) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, hd⟩ := mem_mon_iff.mp hb
    have hd' : (g*b).natDegree = n := by
      rw [natDegree_mul hg.ne_zero hb.ne_zero, hd, Nat.add_sub_of_le hm]
    have hlt : r.degree < (g*b).degree := by
      rw [degree_eq_natDegree (hg.mul hb).ne_zero, hd']
      exact hr
    rw [mem_progression, ← congr_mod g (r+g*b) a]
    exact ⟨⟨(hg.mul hb).add_of_right hlt, (natDegree_add_eq_right_of_degree_lt hlt).trans hd'⟩,
      b, add_sub_cancel_left r (g*b)⟩
  · intro b _ c _ he
    exact mul_left_cancel₀ hg.ne_zero (add_left_cancel he)
  · intro f hf
    rw [mem_progression, ← congr_mod g f a] at hf
    obtain ⟨⟨hfm, hfn⟩, b, he⟩ := hf
    have hlt : r.degree < f.degree := by rw [degree_eq_natDegree hfm.ne_zero, hfn]; exact hr
    have hmb : (g*b).Monic := he ▸ hfm.sub_of_left hlt
    have hb := hg.of_mul_monic_left hmb
    refine ⟨b, mem_mon_iff.mpr ⟨hb, ?_⟩, ?_⟩
    · have hd : (f-r).natDegree = n :=
        by rw [natDegree, degree_sub_eq_left_of_degree_lt hlt]; exact hfn
      change f - r = g*b at he
      rw [he, natDegree_mul hg.ne_zero hb.ne_zero] at hd
      omega
    · change f - r = g*b at he
      rw [← he, add_sub_cancel]

theorem weight_range {f : Polynomial K} (hf : f.Monic) :
    0 ≤ Λ f ∧ Λ f ≤ f.natDegree := by
  by_cases h : ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P ^ a
  · obtain ⟨P, hm, hi, a, ha, rfl⟩ := h
    rw [lambda_pow hm hi ha]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (natDegree_le_of_dvd (dvd_pow_self _ (by omega)) hf.ne_zero)⟩
  · rw [lambda_eq_zero_of_not_prime_pow h]
    exact ⟨le_rfl, Nat.cast_nonneg _⟩

theorem ap_range {n : ℕ} {g : Polynomial K} (hg : g.Monic) (hm : g.natDegree ≤ n)
    (a : Polynomial K) :
    0 ≤ ap n g a ∧ ap n g a ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - g.natDegree) := by
  change 0 ≤ (progression n g a).sum Λ ∧ (progression n g a).sum Λ ≤ _
  refine ⟨Finset.sum_nonneg fun f hf => (weight_range (mem_progression.mp hf).1.1).1, ?_⟩
  calc
    _ ≤ ∑ _f ∈ progression n g a, (n : ℝ) := by
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨⟨hf, he⟩, _⟩ := mem_progression.mp hf
      exact (weight_range hf).2.trans_eq (congrArg Nat.cast he)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, progression_card hg hm, Nat.cast_pow, mul_comm]

theorem ap_pair_trivial {n : ℕ} {g : Polynomial K} (hg : g.Monic) (hm : g.natDegree ≤ n)
    (a b : Polynomial K) :
    |ap n g a - ap n g b| ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - g.natDegree) := by
  obtain ⟨ha, ha'⟩ := ap_range hg hm a
  obtain ⟨hb, hb'⟩ := ap_range hg hm b
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb).trans ha', (sub_le_self _ ha).trans hb'⟩

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem mon_zero : mon (F := K) 0 = {1} := by
  ext f
  rw [mem_mon_iff, Finset.mem_singleton]
  exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, fun h => h.symm ▸ ⟨monic_one, natDegree_one⟩⟩

end

end

section
open scoped Classical ComplexConjugate
section

section Abstract

variable {R : Type} [CommRing R]

theorem character_unit_norm [Fintype R] (χ : MulChar R ℂ) {a : R} (ha : IsUnit a) :
    ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  apply IsOfFinOrder.norm_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card Rˣ, Fintype.card_pos, ?_⟩
  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]

theorem character_norm [Fintype R] (χ : MulChar R ℂ) (a : R) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · exact (character_unit_norm χ ha).le
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    exact zero_le_one

theorem orthogonal [Fintype R] [Fintype (MulChar R ℂ)] {a : R} (ha : IsUnit a) (x : R) :
    (∑ χ : MulChar R ℂ, χ (Ring.inverse a) * χ x) =
      if x = a then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  simp only [← map_mul]
  by_cases he : x = a
  · rw [ite_eq_left he, he, Ring.inverse_mul_cancel _ ha]
    simp
  rw [ite_eq_right he]
  have hn : Ring.inverse a * x ≠ 1 := by
    intro h
    apply he
    calc
      x = (a * Ring.inverse a) * x := by rw [Ring.mul_inverse_cancel _ ha, one_mul]
      _ = a := by rw [mul_assoc, h, mul_one]
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hn
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)

end Abstract

variable {K : Type} [Field K]

theorem mk_unit_iff {g a : Polynomial K} : IsUnit (AdjoinRoot.mk g a) ↔ IsCoprime a g := by
  rw [isUnit_iff_exists_inv']
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective u
    have he : AdjoinRoot.mk g (v*a) = AdjoinRoot.mk g 1 := by rw [map_mul, hu, map_one]
    obtain ⟨b, hb⟩ := AdjoinRoot.mk_eq_mk.mp he
    exact ⟨v, -b, by linear_combination hb⟩
  · rintro ⟨v, b, hb⟩
    refine ⟨AdjoinRoot.mk g v, ?_⟩
    have he := congrArg (AdjoinRoot.mk g) hb
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at he
    exact he

variable [Fintype K] [DecidableEq K]

theorem mk_monic_inj {g f h : Polynomial K} (hg : g.Monic)
    (hf : f ∈ mon g.natDegree) (hh : h ∈ mon g.natDegree)
    (he : AdjoinRoot.mk g f = AdjoinRoot.mk g h) : f = h := by
  have hc := progression_card hg le_rfl h
  rw [Nat.sub_self, pow_zero] at hc
  have ht : f ∈ progression g.natDegree g h :=
    mem_sel.mpr ⟨hf, AdjoinRoot.mk_eq_mk.mp he⟩
  have hs : h ∈ progression g.natDegree g h :=
    mem_sel.mpr ⟨hh, by rw [sub_self]; exact dvd_zero g⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  rw [hr, Finset.mem_singleton] at ht hs
  exact ht.trans hs.symm

def mk_monic_equiv {g : Polynomial K} (hg : g.Monic) :
    ↥(mon (F := K) g.natDegree) ≃ AdjoinRoot g :=
  Equiv.ofBijective (fun x => AdjoinRoot.mk g x.val) (by
    constructor
    · exact fun a b h => Subtype.ext (mk_monic_inj hg a.property b.property h)
    · intro x
      obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
      have hc := progression_card hg le_rfl r
      rw [Nat.sub_self, pow_zero] at hc
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < _ by rw [hc]; exact zero_lt_one)
      exact ⟨⟨f, (mem_sel.mp hf).1⟩, AdjoinRoot.mk_eq_mk.mpr (mem_sel.mp hf).2⟩)

abbrev quotientFintype {g : Polynomial K} (hg : g.Monic) : Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv _ (mk_monic_equiv hg)

def charCoeff {g : Polynomial K} (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ mon n, χ (AdjoinRoot.mk g f)

def psi {g : Polynomial K} (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ mon n, (Λ f : ℂ) * χ (AdjoinRoot.mk g f)

theorem coeff_zero {g : Polynomial K} (χ : MulChar (AdjoinRoot g) ℂ) : charCoeff χ 0 = 1 := by
  rw [charCoeff, mon_zero, Finset.sum_singleton, map_one, map_one]

theorem coeff_vanish {g : Polynomial K} (hg : g.Monic)
    {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) {n : ℕ} (hn : g.natDegree ≤ n) :
    charCoeff χ n = 0 := by
  let _ := quotientFintype hg
  let t := AdjoinRoot.mk g
  have aux (x : AdjoinRoot g) :
      (∑ f ∈ (mon n).filter (fun f => t f = x), χ (t f)) =
        (Fintype.card K : ℂ)^(n-g.natDegree) * χ x := by
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    have ht : ((mon (F:=K) n).filter fun f => t f = AdjoinRoot.mk g a) = progression n g a := by
      ext f
      rw [Finset.mem_filter, progression, mem_sel, AdjoinRoot.mk_eq_mk]
    rw [ht]
    calc
      _ = ∑ _f ∈ progression n g a, χ (AdjoinRoot.mk g a) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        exact congrArg χ (AdjoinRoot.mk_eq_mk.mpr (mem_sel.mp hf).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, progression_card hg hn, Nat.cast_pow]
  unfold charCoeff
  rw [← Finset.sum_fiberwise (mon n) t, Finset.sum_congr rfl (fun x _ => aux x),
    ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

theorem fourier_ap {g a : Polynomial K} [Fintype (AdjoinRoot g)]
    [Fintype (MulChar (AdjoinRoot g) ℂ)] (ha : IsCoprime a g) (n : ℕ) :
    (∑ χ : MulChar (AdjoinRoot g) ℂ, χ (Ring.inverse (AdjoinRoot.mk g a)) * psi χ n) =
      (Fintype.card (MulChar (AdjoinRoot g) ℂ) : ℂ) * (ap n g a : ℂ) := by
  unfold psi ap sel
  simp only [Finset.mul_sum, Finset.sum_filter, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [mul_left_comm _ (Λ f : ℂ), ← Finset.mul_sum, orthogonal (mk_unit_iff.mpr ha),
    AdjoinRoot.mk_eq_mk]
  split <;> simp [mul_comm]

theorem pair_of_psi {g a b : Polynomial K} (hg : g.Monic)
    (ha : IsCoprime a g) (hb : IsCoprime b g) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbnd : ∀ χ : MulChar (AdjoinRoot g) ℂ, χ ≠ 1 → ‖psi χ n‖ ≤ B) :
    |ap n g a - ap n g b| ≤ 2 * B := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  let Xs := MulChar (AdjoinRoot g) ℂ
  let z := fun a => Ring.inverse (AdjoinRoot.mk g a)
  have inv_unit (a : Polynomial K) (ha : IsCoprime a g) : IsUnit (z a) :=
    isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk g a, Ring.inverse_mul_cancel _ (mk_unit_iff.mpr ha)⟩
  have he : (Fintype.card Xs : ℂ) * ((ap n g a - ap n g b : ℝ) : ℂ) =
      ∑ χ : MulChar (AdjoinRoot g) ℂ, (χ (z a) - χ (z b)) * psi χ n := by
    rw [Complex.ofReal_sub, mul_sub, ← fourier_ap ha, ← fourier_ap hb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun χ _ => (sub_mul _ _ _).symm
  have hb' (χ : MulChar (AdjoinRoot g) ℂ) :
      ‖(χ (z a) - χ (z b)) * psi χ n‖ ≤ 2 * B := by
    by_cases hc : χ = 1
    · rw [hc, MulChar.one_apply (inv_unit a ha), MulChar.one_apply (inv_unit b hb),
        sub_self, zero_mul, norm_zero]
      positivity
    · rw [norm_mul]
      refine mul_le_mul ?_ (hbnd χ hc) (norm_nonneg _) (by norm_num)
      exact (norm_sub_le _ _).trans
        ((add_le_add (character_norm χ _) (character_norm χ _)).trans_eq (by norm_num))
  have hcard : 0 < (Fintype.card Xs : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hcard
  calc
    _ = ‖(Fintype.card Xs : ℂ) * ((ap n g a - ap n g b : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    _ ≤ ∑ _χ : MulChar (AdjoinRoot g) ℂ, (2*B) := by
      rw [he]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hb' χ)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end

section
open scoped IntermediateField

/- Irreducible factors, their roots, and the von Mangoldt weight. -/

section

variable (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]

def orbitPoly (x : L) : K[X] := minpoly K x ^ Module.finrank K⟮x⟯ L

variable [Fintype K] [DecidableEq K] [Fintype L] [Module.Finite K L]

theorem orbit_mem (x : L) :
    orbitPoly K x ∈ mon (Module.finrank K L) := by
  have hx := IsIntegral.of_finite K x
  rw [orbitPoly, mem_mon_iff]
  refine ⟨(minpoly.monic hx).pow _, ?_⟩
  rw [natDegree_pow, Nat.mul_comm, ← IntermediateField.adjoin.finrank hx,
    Module.finrank_mul_finrank]

omit [Fintype K] [DecidableEq K] [Module.Finite K L] in
theorem orbit_zero (x : L) : aeval x (orbitPoly K x) = 0 := by
  let _ : Module.Finite K⟮x⟯ L := .of_finite
  rw [orbitPoly, map_pow, minpoly.aeval, zero_pow Module.finrank_pos.ne']

def orbitFiber (L : Type) [Field L] [Algebra K L] [Fintype L] (f : K[X]) : Finset L :=
  univ.filter (fun x => orbitPoly K x = f)

theorem orbitFiber_le (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L]
    (f : K[X]) : ((orbitFiber K L f).card : ℝ) ≤ Λ f := by
  by_cases h : (orbitFiber K L f).Nonempty
  · obtain ⟨x, hx⟩ := h
    have he := (Finset.mem_filter.mp hx).2
    let _ : Module.Finite K⟮x⟯ L := .of_finite
    have hi := IsIntegral.of_finite K x
    have hp : 1 ≤ Module.finrank K⟮x⟯ L := Module.finrank_pos
    have hw : Λ f = ((minpoly K x).natDegree : ℝ) := by
      rw [← he, orbitPoly, lambda_pow (minpoly.monic hi) (minpoly.irreducible hi) hp]
    have hs : orbitFiber K L f ⊆ ((minpoly K x).aroots L).toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_aroots]
      refine ⟨(minpoly.monic hi).ne_zero, ?_⟩
      have ht := orbit_zero K y
      rw [(Finset.mem_filter.mp hy).2, ← he, orbitPoly, map_pow] at ht
      exact eq_zero_of_pow_eq_zero ht
    rw [hw]
    exact_mod_cast (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    unfold Λ
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem orbitFiber_eq (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L] :
    ∀ f ∈ mon (Module.finrank K L), ((orbitFiber K L f).card : ℝ) = Λ f := by
  apply (Finset.sum_eq_sum_iff_of_le (fun f _ => orbitFiber_le K L f)).mp
  have h := Finset.card_eq_sum_card_fiberwise (f := orbitPoly K) (s := univ (α:=L))
    (t := mon (Module.finrank K L)) (fun x _ => orbit_mem K x)
  rw [Finset.card_univ, Module.card_eq_pow_finrank (K:=K)] at h
  rw [sum_mon_lambda Module.finrank_pos, ← Nat.cast_sum, ← Nat.cast_pow]
  exact congrArg (Nat.cast : ℕ → ℝ) h.symm

theorem orbit_weighted_sum (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L]
    (W : K[X] → ℝ) :
    (∑ f ∈ mon (Module.finrank K L), Λ f * W f) = ∑ x : L, W (orbitPoly K x) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := univ (α:=L)) (g := orbitPoly K)
    (t := mon (Module.finrank K L)) (fun x _ => orbit_mem K x) W]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← orbitFiber_eq K L _ hf]
  rfl

def rootSolutions (L : Type) [Field L] [Algebra K L] [Fintype L] (g a : K[X]) : Finset L :=
  univ.filter (fun x => g ∣ orbitPoly K x - a)

theorem ap_as_roots (L : Type) [Field L] [Algebra K L] [Fintype L] [Module.Finite K L]
    {n : ℕ} (hn : Module.finrank K L = n) (g a : K[X]) :
    ap n g a = ((rootSolutions K L g a).card : ℝ) := by
  have h := orbit_weighted_sum K L (fun f => if g ∣ f-a then 1 else 0)
  rw [hn] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [ap, sel, Finset.sum_filter, h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

end

section

variable (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
  [Module.Finite K L] [IsGalois K L]

def conjugates (x : L) : Finset L := ((minpoly K x).aroots L).toFinset

theorem mem_conjugates {x y : L} : y ∈ conjugates K x ↔ ∃ σ : Gal(L/K), σ x = y := by
  have hx := IsIntegral.of_finite K x
  rw [conjugates, Multiset.mem_toFinset, mem_aroots, and_iff_right (minpoly.monic hx).ne_zero,
    ← show y ∈ MulAction.orbit Gal(L/K) x ↔ ∃ σ : Gal(L/K), σ x = y from Iff.rfl,
    ← Normal.minpoly_eq_iff_mem_orbit L]
  constructor
  · exact fun h => (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) h
      (minpoly.monic hx)).symm
  · intro h
    rw [← h, minpoly.aeval]

omit [Module.Finite K L] in
theorem conjugates_val (x : L) : (conjugates K x).val = (minpoly K x).aroots L := by
  have hs : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  rw [conjugates, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]

omit [Module.Finite K L] in
theorem card_conjugates (x : L) : (conjugates K x).card = (minpoly K x).natDegree := by
  rw [← Finset.card_val, conjugates_val, aroots, ← (Normal.splits (inferInstance : Normal K L)
    x).natDegree_eq_card_roots, Polynomial.natDegree_map]

theorem prod_conjugates (x : L) :
    (∏ y ∈ conjugates K x, (X - C y)) = (minpoly K x).map (algebraMap K L) := by
  rw [Finset.prod_eq_multiset_prod, conjugates_val]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    ((minpoly.monic (IsIntegral.of_finite K x)).map _)
    (Normal.splits (inferInstance : Normal K L) x).natDegree_eq_card_roots.symm

theorem card_aut_fiber {x y : L} (hy : y ∈ conjugates K x) :
    (univ.filter fun σ : Gal(L/K) => σ x = y).card =
      (univ.filter fun σ : Gal(L/K) => σ x = x).card := by
  obtain ⟨g, rfl⟩ := (mem_conjugates K).mp hy
  symm
  refine Finset.card_bij' (fun σ _ => g*σ) (fun σ _ => g⁻¹*σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, by rw [AlgEquiv.mul_apply, (mem_filter.mp hσ).2]⟩
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [AlgEquiv.mul_apply, (mem_filter.mp hσ).2, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  · exact fun _ _ => inv_mul_cancel_left _ _
  · exact fun _ _ => mul_inv_cancel_left _ _

theorem aut_maps (x : L) (σ : Gal(L/K)) (_ : σ ∈ univ) : σ x ∈ conjugates K x :=
  (mem_conjugates K).mpr ⟨σ, rfl⟩

theorem card_aut_stabilizer (x : L) :
    (univ.filter fun σ : Gal(L/K) => σ x = x).card = Module.finrank K⟮x⟯ L := by
  have hp := minpoly.natDegree_pos (IsIntegral.of_finite K x)
  apply Nat.eq_of_mul_eq_mul_left hp
  have h := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=conjugates K x)
    (f := fun σ : Gal(L/K) => σ x) (fun σ hσ => aut_maps K x σ hσ)
  rw [Finset.sum_congr rfl (fun y hy => card_aut_fiber K hy), Finset.sum_const,
    smul_eq_mul, card_conjugates, Finset.card_univ, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank] at h
  rw [← h, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite K x),
    Module.finrank_mul_finrank]

theorem orbitPoly_map (x : L) :
    (orbitPoly K x).map (algebraMap K L) = ∏ σ : Gal(L/K), (X - C (σ x)) := by
  rw [orbitPoly, Polynomial.map_pow, ← prod_conjugates K x, ← Finset.prod_pow,
    ← Finset.prod_fiberwise_of_maps_to' (s:=univ) (t:=conjugates K x)
      (g:=fun σ : Gal(L/K) => σ x) (aut_maps K x) (fun y => X - C y)]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [Finset.prod_const, card_aut_fiber K hy, card_aut_stabilizer]

end

end

section

section

variable {K E : Type} [Field K] [Field E] [Algebra K E] {g : K[X]}

def splitRoots (E : Type) [Field E] [Algebra K E] (g : K[X]) : Finset E :=
  (g.aroots E).toFinset

theorem splitRoots_mem {x : E} :
    x ∈ splitRoots E g ↔ g ≠ 0 ∧ aeval x g = 0 := by
  rw [splitRoots, Multiset.mem_toFinset, mem_aroots]

theorem sigma_eval (σ : Gal(E/K)) (x : E) (f : K[X]) :
    aeval (σ x) f = σ (aeval x f) := by
  rw [Polynomial.aeval_algEquiv]
  rfl

theorem sigma_splitRoots {x : E} (hx : x ∈ splitRoots E g) (σ : Gal(E/K)) :
    σ x ∈ splitRoots E g := by
  rw [splitRoots_mem] at hx ⊢
  exact ⟨hx.1, by rw [sigma_eval, hx.2, map_zero]⟩

theorem splitRoots_card [Fintype K] (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) :
    (splitRoots E g).card = g.natDegree := by
  have hsep := PerfectField.separable_iff_squarefree.mpr hs
  rw [splitRoots, aroots, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    ← he.natDegree_eq_card_roots, natDegree_map]

theorem mk_eq_by_roots [Fintype K] (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) {f h : K[X]}
    (hv : ∀ x ∈ splitRoots E g, aeval x f = aeval x h) :
    AdjoinRoot.mk g f = AdjoinRoot.mk g h := by
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map _ (algebraMap K E).injective hg]
  by_cases hz : (f - h).map (algebraMap K E) = 0
  · rw [hz]; exact dvd_zero _
  refine he.dvd_of_roots_le_roots (hg.map _).ne_zero ?_
  have hsep := PerfectField.separable_iff_squarefree.mpr hs
  apply (Multiset.le_iff_subset (nodup_roots hsep.map)).mpr
  intro a ha
  have hm : a ∈ splitRoots E g := Multiset.mem_toFinset.mpr ha
  rw [mem_roots hz, IsRoot, eval_map, ← aeval_def, map_sub, hv a hm, sub_self]

theorem eval_ne_of_unit {f : K[X]} (hu : IsUnit (AdjoinRoot.mk g f))
    {a : E} (ha : a ∈ splitRoots E g) : aeval a f ≠ 0 := by
  obtain ⟨u, v, huv⟩ := mk_unit_iff.mp hu
  have ht := congrArg (aeval a) huv
  intro h
  rw [map_add, map_one, map_mul, map_mul, h, (splitRoots_mem.mp ha).2] at ht
  simp only [mul_zero, zero_add] at ht
  exact zero_ne_one ht

end

end

section

variable (K : Type) [Field K] [Fintype K] {L : Type} [Field L] [Fintype L]

def orderedWord (n : ℕ) (x : L) (i : Fin n) : L := x ^ (Fintype.card K) ^ i.val

def cyclic {n : ℕ} [NeZero n] (z : Fin n → L) : Prop :=
  ∀ i : Fin n, z (i+1) = z i ^ Fintype.card K

omit [Field K] in
theorem ordered_cyclic {n : ℕ} (hc : Fintype.card L = Fintype.card K^(n+1)) (x : L) :
    cyclic K (orderedWord K (n+1) x) := by
  intro i
  unfold orderedWord
  rw [Fin.val_add_one, ← pow_mul, ← pow_succ]
  split
  · next h => rw [h, Fin.val_last, ← hc, FiniteField.pow_card, pow_zero, pow_one]
  · rfl

variable [Algebra K L] [Module.Finite K L]

theorem ordered_product {n : ℕ} (hn : Module.finrank K L = n) (x : L) :
    (∏ i : Fin n, (X - C (orderedWord K n x i))) =
      (orbitPoly K x).map (algebraMap K L) := by
  let _ : IsGalois K L := inferInstance
  subst n
  rw [orbitPoly_map]
  refine Fintype.prod_bijective _
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L) _ _ (fun i => ?_)
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rfl

end

/- Transport progression sums along finite field equivalences. -/

section

section Transport

variable {K E : Type} [Field K] [Field E]

theorem isPower_map_iff (e : K ≃+* E) (f : K[X]) :
    (∃ P : E[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ mapEquiv e f = P^a)
      ↔ ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P^a := by
  constructor
  · rintro ⟨Q, hQ, hi, a, ha, he⟩
    obtain ⟨P, rfl⟩ := (mapEquiv e).surjective Q
    rw [mapEquiv_apply, monic_map_iff] at hQ
    rw [MulEquiv.irreducible_iff] at hi
    rw [← map_pow, (mapEquiv e).injective.eq_iff] at he
    exact ⟨P, hQ, hi, a, ha, he⟩
  · rintro ⟨P, hP, hi, a, ha, rfl⟩
    exact ⟨mapEquiv e P, hP.map _, (MulEquiv.irreducible_iff _).mpr hi, a, ha, map_pow _ _ _⟩

variable [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E]

theorem lambda_map_equiv (e : K ≃+* E) (f : K[X]) : Λ (mapEquiv e f) = Λ f := by
  by_cases h : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 1 ≤ a ∧ f = P^a
  · obtain ⟨P, hP, hi, a, ha, rfl⟩ := h
    have hm : (mapEquiv e P).Monic := by rw [mapEquiv_apply]; exact hP.map _
    rw [map_pow, lambda_pow hm ((MulEquiv.irreducible_iff _).mpr hi) ha, lambda_pow hP hi ha,
      mapEquiv_apply, natDegree_map]
  rw [lambda_eq_zero_of_not_prime_pow h, lambda_eq_zero_of_not_prime_pow
    (mt (isPower_map_iff e f).mp h)]

theorem ap_map_equiv (e : K ≃+* E) (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    ap n (mapEquiv e g) (mapEquiv e a) = ap n g a := by
  have hmem (f : K[X]) :
      mapEquiv e f ∈ sel (mon n) (fun z => mapEquiv e g ∣ z-mapEquiv e a) ↔
      f ∈ sel (mon n) (fun z => g ∣ z-a) := by
    rw [mem_sel, mem_sel, mem_mon_iff, mem_mon_iff, ← map_sub, mapEquiv_apply,
      monic_map_iff, natDegree_map, mapEquiv_apply, mapEquiv_apply,
      Polynomial.map_dvd_map _ e.injective hg]
  symm
  refine Finset.sum_nbij (mapEquiv e) (fun f hf => (hmem f).mpr hf)
    (mapEquiv e).injective.injOn ?_ (fun f _ => (lambda_map_equiv e f).symm)
  intro z hz
  obtain ⟨f, rfl⟩ := (mapEquiv e).surjective z
  exact ⟨f, (hmem f).mp hz, rfl⟩

theorem ap_map_of_one [Algebra K E] (h : Module.finrank K E = 1)
    (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    ap n (g.map (algebraMap K E)) (a.map (algebraMap K E)) = ap n g a :=
  ap_map_equiv (RingEquiv.ofBijective (algebraMap K E)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)) n hg a

end Transport

variable {K : Type} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

def liftedAP (n : ℕ) (g a : K[X]) (s : ℕ) : ℝ :=
  if hs : 1 ≤ s then
    let _ : NeZero s := ⟨by omega⟩
    let _ := Fintype.ofFinite (FiniteField.Extension K p s)
    let i := algebraMap K (FiniteField.Extension K p s)
    ap n (g.map i) (a.map i)
  else 0

theorem liftedAP_pos (n : ℕ) (g a : K[X]) {s : ℕ} [NeZero s] :
    liftedAP p n g a s =
      let _ := Fintype.ofFinite (FiniteField.Extension K p s)
      let i := algebraMap K (FiniteField.Extension K p s)
      ap n (g.map i) (a.map i) := by
  rw [liftedAP, dite_eq_left (show 1 ≤ s from NeZero.pos s)]

theorem liftedAP_one [DecidableEq K] (n : ℕ) {g : K[X]} (hg : g.Monic) (a : K[X]) :
    liftedAP p n g a 1 = ap n g a := by
  let _ := Fintype.ofFinite (FiniteField.Extension K p 1)
  rw [liftedAP_pos]
  exact ap_map_of_one (FiniteField.finrank_extension K p 1) n hg a

end

end

end

end TgfqtShortProof
