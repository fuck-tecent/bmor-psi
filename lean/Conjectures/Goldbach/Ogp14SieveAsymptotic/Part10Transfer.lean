import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part6Division
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part8Actions
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part4Prime
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part9Fields


open Cutoff Filter Finset
namespace Artin

theorem product_bound (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Finset ℕ, primes A →
      (∏ l ∈ A, (2*(l:ℝ)+1)) * (1 + Real.log (modN A)) ≤
        K * (modN A : ℝ)^e * (modN A : ℝ) := by
  have hh : 0 < e/2 := half_pos he
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hh).comp tendsto_natCast_atTop_atTop) 3
  refine ⟨3^N * (1 + 1/(e/2)), by positivity, ?_⟩
  intro A ha
  have ha1 (l : ℕ) (hl : l ∈ A) : 1 ≤ (l:ℝ) := by
    exact_mod_cast (ha l hl).one_lt.le
  have hm : 1 ≤ (modN A : ℝ) := by
    unfold modN
    rw [Nat.cast_prod]
    exact one_le_prod₀ ha1
  have hp : 0 < (modN A : ℝ) := zero_lt_one.trans_le hm
  have hsmall : (∏ l ∈ A, if l < N then (3:ℝ) else 1) ≤ 3^N := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (show A.filter (· < N) ⊆ range N from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range N).le
  have hf : (∏ l ∈ A, (2*(l:ℝ)+1)) ≤ 3^N * (modN A : ℝ)^(e/2) * (modN A : ℝ) := by
    calc
      _ ≤ ∏ l ∈ A, (if l < N then (3:ℝ) else 1) * (l:ℝ)^(e/2) * (l:ℝ) := by
        refine Finset.prod_le_prod₀ (by intros; positivity) ?_
        intro l hl
        have h := ha1 l hl
        have h3 : (3:ℝ) ≤ (if l < N then (3:ℝ) else 1) * (l:ℝ)^(e/2) := by
          split
          · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h hh.le)
          · rw [one_mul]
            exact hN l (by omega)
        exact (show 2 * (l:ℝ) + 1 ≤ 3 * (l:ℝ) by linarith only [h]).trans
          (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_mul_distrib,
          Real.finsetProd_rpow A (fun l : ℕ => (l:ℝ)) (by intros; positivity),
          ← Nat.cast_prod]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsmall (by positivity)) (by positivity)
  have hl : 1 + Real.log (modN A) ≤ (1 + 1/(e/2)) * (modN A : ℝ)^(e/2) := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add (Real.one_le_rpow hm hh.le) (Real.log_le_rpow_div hp.le hh)
  refine (mul_le_mul hf hl (add_nonneg zero_le_one (Real.log_nonneg hm)) (by positivity)).trans_eq ?_
  rw [show (modN A : ℝ)^e = (modN A : ℝ)^(e/2) * (modN A : ℝ)^(e/2) by
    rw [← Real.rpow_add hp, add_halves]]
  ring

end Artin

open IdealCount OAI.NumberTheory.Transcendence.Arith
namespace Artin

lemma cardinal_log (A : Finset ℕ) (pa : primes A) :
    (A.card : ℝ) ≤ (1 / Real.log 2) * Real.log (modN A) := by
  have h : (2:ℝ)^A.card ≤ (modN A : ℝ) := by
    unfold modN
    rw [Nat.cast_prod, ← prod_const]
    exact Finset.prod_le_prod₀ (by intros; norm_num) fun i hi => by exact_mod_cast (pa i hi).two_le
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact hh

lemma ones_le (F : NF) (p : ℕ) : |ones F p| ≤ deg F := by
  unfold ones
  split
  · rename_i hp
    let : Fact p.Prime := ⟨hp⟩
    rw [abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (card_pPlaces_le F.K p))
  · rw [abs_zero]
    exact dnn F

set_option maxHeartbeats 800000 in
theorem data_bounds (A B : Finset ℕ) (pa : primes A)
    (T : ℕ → Prop) (v : Data) (hb : v.bad = B ∪ A)
    (mass : (∑ i, |v.coeff i| * deg (v.fields i)) ≤ budget A)
    (C : ℝ) (hc : 1 ≤ C)
    (high : ∀ i, wt (v.fields i) ≤ C * (1 + Real.log (modN A)) * deg (v.fields i)) :
    v.cost T ≤ (C + 2 * ((B.card : ℝ) + 1 / Real.log 2)) *
      (budget A * (1 + Real.log (modN A))) := by
  have h1 : 1 ≤ (modN A : ℝ) := by
    unfold modN
    rw [Nat.cast_prod]
    exact one_le_prod₀ fun i hi => by exact_mod_cast (pa i hi).one_lt.le
  have h2 : 1 ≤ budget A := by
    exact one_le_prod₀ fun i _ => le_add_of_nonneg_left (by positivity)
  have hlog := Real.log_nonneg h1
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hbad : (v.bad.card : ℝ) ≤ ((B.card:ℝ) + 1 / Real.log 2) * (1 + Real.log (modN A)) := by
    rw [hb]
    refine (Nat.cast_le.mpr (card_union_le B A)).trans ?_
    rw [Nat.cast_add]
    nlinarith only [hlog, cardinal_log A pa, show (0:ℝ) ≤ 1 / Real.log 2 by positivity,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) hlog]
  have hpoint (p : ℕ) : |bit T p - v.traceAt p| ≤ 2 * budget A := by
    have hc1 : |bit T p| ≤ 1 := by unfold bit; split <;> simp
    have hc2 : |v.traceAt p| ≤ budget A := by
      unfold Data.traceAt
      refine (abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum ?_) mass)
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ones_le _ _) (abs_nonneg _)
    exact (abs_sub ..).trans (by linarith only [h2,hc1,hc2])
  unfold Data.cost
  rw [add_comm, add_mul]
  apply add_le_add
  · rw [mul_left_comm C]
    calc
      _ ≤ ∑ i, |v.coeff i| * (C * (1 + Real.log (modN A)) * deg (v.fields i)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (high i) (abs_nonneg _)
      _ = (∑ i, |v.coeff i| * deg (v.fields i)) * (C * (1 + Real.log (modN A))) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right mass (by positivity)
  · refine (Finset.sum_le_sum (s := v.bad) (fun p _ => hpoint p)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hbad (by positivity : 0 ≤ 2 * budget A)).trans_eq ?_
    ring

end Artin

-- Transfer argument adapted from local OGP14 reduction 9249.
section
-- Transfer
open Filter Topology FiniteLevel SieveBalance Cutoff
open scoped Classical
noncomputable section
namespace IdealCount

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

/-- Pointwise representation for the joint failure at a squarefree modulus.
    A single field list works at every prime outside its finite exceptional set.
    No uniform asymptotic for the failure event is assumed. -/
def Fields : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, 0 < K ∧ ∀ A : Cutoff.F, Cutoff.primes A →
    ∃ v : Data, v.represents (event P A ∅) ∧
      ∀ Y : ℝ, 1 ≤ Y → (modN A : ℝ) ≤ 2*Y →
        v.cost (event P A ∅) ≤ K * Y^e * (modN A : ℝ)

theorem estimates (psi : DegreeInput) (hr : 7 ≤ r) (hf : Fields P) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ A : F, primes A → (modN A:ℝ) ≤ 2*X^alpha r →
        |mass P A ∅ ⌊X⌋₊ - dens P A ∅ * li X| ≤
          C * X^e * X^((1:ℝ)/2) * (modN A:ℝ) := by
  intro e he
  have de : 0 < e/2 := half_pos he
  obtain ⟨C,hc,uni⟩ := count_degree_one psi (e/2) de
  obtain ⟨K,hk,repr⟩ := hf (e/2) de
  refine ⟨(C+1)*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), uni] with X hx hu
  intro A pa small
  obtain ⟨v,hv,costEq⟩ := repr A pa
  have eq : dens P A ∅ = v.mean := (v.coefficient _ hv).limUnder_eq
  rw [eq]
  have c1 : 1 ≤ C + 1 := by linarith only [hc]
  have x : 0 < X := zero_lt_one.trans_le hx
  have ha := (exponents (r := r) (by exact_mod_cast hr)).2.1
  have lt : X ^ alpha r ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx ha
  have c := costEq X hx (small.trans (by gcongr))
  have b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le c1 (Real.one_le_rpow hx de.le))
    (Real.one_le_rpow hx (show (0:ℝ) ≤ 1/2 by norm_num))
  have h := v.count _ hv (X := X) b (fun F =>
    (hu F).trans (by
      have hw : 0 ≤ wt F := zero_le_one.trans (w1 F)
      gcongr
      linarith only [hc]))
  rw [bit_count] at h
  unfold mass
  refine h.trans ((mul_le_mul_of_nonneg_left c (zero_le_one.trans b)).trans ?_)
  rw [show X^e = X^(e/2) * X^(e/2) by rw [← Real.rpow_add x]; ring_nf]
  exact le_of_eq (by ring)

end IdealCount
end
end

open FiniteLevel Cutoff IdealCount
open scoped Classical
namespace Artin

theorem field_estimates {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    {r : ℕ} (P : Fin r → (Curve W).Point) :
    Fields P := by
  obtain ⟨D,B,hB⟩ := compatible_family P
  obtain ⟨C,hc,hd⟩ := discriminant r B
  intro e he
  obtain ⟨K,hk,hprod⟩ := product_bound e he
  let L := C + 2 * ((B.card : ℝ) + 1 / Real.log 2)
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L*K*(2:ℝ)^e, by positivity, ?_⟩
  intro A pa
  obtain ⟨E⟩ := expand D hB (fun l => two_terms _) A pa
  obtain ⟨v,hv,hbad,mass,high⟩ := materialize E C
    (fun i => hd A pa (E.s i) (E.degree i) (E.unram i))
  have hcost := data_bounds A B pa (event P A ∅) v hbad mass C hc high
  refine ⟨v,hv,?_⟩
  intro Y hy ha
  have y : 0 ≤ Y := zero_le_one.trans hy
  calc
    _ ≤ L * (K * (modN A : ℝ)^e * (modN A : ℝ)) :=
      hcost.trans (mul_le_mul_of_nonneg_left (hprod A pa) hl.le)
    _ ≤ L * (K * (2*Y)^e * (modN A : ℝ)) := by gcongr
    _ = L*K*(2:ℝ)^e * Y^e * (modN A : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) y]
      ring

end Artin
