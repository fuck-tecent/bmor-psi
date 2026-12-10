import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Bilinear

open Finset OAI.Problem337

namespace KcSqrtLogBilinear

abbrev TuplePair (ι : Type*) (s : ℕ) := (Fin s → ι) × (Fin s → ι)

def frequency {ι : Type*} {s : ℕ} (g : ι → ℤ) (z : TuplePair ι s) : ℤ :=
  (∑ i, g (z.1 i)) - ∑ i, g (z.2 i)

noncomputable def pairWeight {ι : Type*} {s : ℕ} (b : ι → ℂ) (z : TuplePair ι s) : ℂ :=
  (∏ i, b (z.1 i)) * (starRingEnd ℂ) (∏ i, b (z.2 i))

private theorem phase_add (x y : ℝ) : HyperbolaCorrelation.phase (x+y) =
    HyperbolaCorrelation.phase x * HyperbolaCorrelation.phase y := by
  unfold HyperbolaCorrelation.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem prod_phase {ι : Type*} (I : Finset ι) (x : ℝ) (g : ι → ℤ) :
    (∏ i ∈ I, HyperbolaCorrelation.phase (x * (g i : ℝ))) =
      HyperbolaCorrelation.phase (x * ((∑ i ∈ I, g i : ℤ) : ℝ)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [HyperbolaCorrelation.phase]
  | insert k I hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, Int.cast_add, mul_add, phase_add, ih]

private theorem pow_phase_sum {ι : Type*} [Fintype ι] (b : ι → ℂ) (g : ι → ℤ)
    (s : ℕ) (x : ℝ) :
    (∑ n, b n * HyperbolaCorrelation.phase (x * (g n : ℝ)))^s =
      ∑ v : Fin s → ι, (∏ i, b (v i)) *
        HyperbolaCorrelation.phase (x * ((∑ i, g (v i) : ℤ) : ℝ)) := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.prod_mul_distrib, prod_phase]

theorem even_moment {ι : Type*} [Fintype ι] (b : ι → ℂ) (g : ι → ℤ)
    (s : ℕ) (x : ℝ) :
    ((‖∑ n, b n * HyperbolaCorrelation.phase (x * (g n : ℝ))‖^(2*s) : ℝ) : ℂ) =
      ∑ z : TuplePair ι s, pairWeight b z *
        HyperbolaCorrelation.phase (x * (frequency g z : ℝ)) := by
  push_cast
  rw [pow_mul, ← Complex.mul_conj', mul_pow, ← map_pow, pow_phase_sum]
  rw [Fintype.sum_prod_type]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [pairWeight, frequency]
  rw [Int.cast_sub, mul_sub, HyperbolaCorrelation.phase_sub]
  ring

private theorem pairWeight_le {ι : Type*} {s : ℕ} {b : ι → ℂ} (hb : ∀ i, ‖b i‖ ≤ 1)
    (z : TuplePair ι s) : ‖pairWeight b z‖ ≤ 1 := by
  rw [pairWeight, norm_mul, Complex.norm_conj, norm_prod, norm_prod]
  calc
    _ ≤ (1 : ℝ)*1 := mul_le_mul
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hb _))
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hb _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = _ := one_mul _


theorem eliminated_moment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℤ) (g : κ → ℤ) (b : κ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (s : ℕ) (θ : ℝ) :
    (∑ m, ‖∑ n, b n * HyperbolaCorrelation.phase ((θ*(f m : ℝ))*(g n : ℝ))‖^(2*s)) ≤
      ∑ z : TuplePair κ s, ‖∑ m, HyperbolaCorrelation.phase ((θ*(f m : ℝ)) *
        (frequency g z : ℝ))‖ := by
  have heq : ((∑ m, ‖∑ n, b n * HyperbolaCorrelation.phase ((θ*(f m : ℝ))*(g n : ℝ))‖^(2*s) : ℝ) : ℂ) =
      ∑ z : TuplePair κ s, pairWeight b z * ∑ m, HyperbolaCorrelation.phase
        ((θ*(f m : ℝ))*(frequency g z : ℝ)) := by
    push_cast only [Complex.ofReal_sum]
    simp_rw [even_moment b g s]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hr := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.re_sum] at hr
  rw [hr]
  apply Finset.sum_le_sum
  intro z _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (pairWeight_le hb z)

private theorem sum_power_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ S, f i)^p ≤ (S.card : ℝ)^(p-1) * ∑ i ∈ S, (f i)^p := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f := f)
    (p := (p : ℝ)) (by exact_mod_cast hp) hf
  simpa only [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp, Real.rpow_natCast] using h

private theorem weighted_power_bound {ι : Type*} [Fintype ι]
    (a F : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (p : ℕ) (hp : 1 ≤ p) :
    ‖∑ i, a i * F i‖^p ≤ (Fintype.card ι : ℝ)^(p-1) * ∑ i, ‖F i‖^p := by
  have h0 : ‖∑ i, a i * F i‖ ≤ ∑ i, ‖F i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h0 p).trans
    (sum_power_bound univ (fun i => ‖F i‖) (fun _ _ => norm_nonneg _) p hp)

theorem fiber_majoration {ι : Type*} [Fintype ι] (F : ι → ℤ) (S : Finset ℤ)
    (hS : ∀ i, F i ∈ S) (A : ℝ)
    (hA : ∀ u ∈ S, (((univ : Finset ι).filter (fun i => F i = u)).card : ℝ) ≤ A)
    (G : ℤ → ℝ) (hG : ∀ u, 0 ≤ G u) :
    (∑ i, G (F i)) ≤ A * ∑ u ∈ S, G u := by
  classical
  calc
    _ = ∑ u ∈ S, ∑ i ∈ univ.filter (fun i => F i = u), G (F i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => hS i) _).symm
    _ = ∑ u ∈ S, (((univ : Finset ι).filter (fun i => F i = u)).card : ℝ)*G u := by
      apply sum_congr rfl
      intro u _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hA u hu) (hG u)

theorem rectangle_moment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℤ) (g : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (θ : ℝ)
    (U V : Finset ℤ)
    (hu : ∀ z : TuplePair κ s, frequency g z ∈ U)
    (hv : ∀ z : TuplePair ι t, frequency f z ∈ V)
    (A B : ℝ) (ha0 : 0 ≤ A)
    (hA : ∀ u ∈ U, (((univ : Finset (TuplePair κ s)).filter
      (fun z => frequency g z = u)).card : ℝ) ≤ A)
    (hB : ∀ v ∈ V, (((univ : Finset (TuplePair ι t)).filter
      (fun z => frequency f z = v)).card : ℝ) ≤ B) :
    ‖∑ m, a m * ∑ n, b n * HyperbolaCorrelation.phase ((θ*(f m : ℝ))*(g n : ℝ))‖^
        ((2*s)*(2*t)) ≤
      ((Fintype.card ι : ℝ)^(2*s-1))^(2*t) *
        ((Fintype.card (TuplePair κ s) : ℝ)^(2*t-1) *
          (A * (B * ∑ v ∈ V, ‖∑ u ∈ U, HyperbolaCorrelation.phase ((θ*(u : ℝ))*(v : ℝ))‖))) := by
  classical
  let F := fun u : ℤ => ∑ m, HyperbolaCorrelation.phase ((θ*(f m : ℝ))*(u : ℝ))
  have hpow := (weighted_power_bound a _ ha (2*s) (by omega)).trans
    (mul_le_mul_of_nonneg_left (eliminated_moment f g b hb s θ) (by positivity))
  have hinner : (∑ z : TuplePair κ s, ‖F (frequency g z)‖)^(2*t) ≤
      (Fintype.card (TuplePair κ s) : ℝ)^(2*t-1) * ∑ z : TuplePair κ s, ‖F (frequency g z)‖^(2*t) :=
    sum_power_bound univ _ (fun _ _ => norm_nonneg _) _ (by omega)
  have he := eliminated_moment (fun u : U => (u : ℤ)) f (fun _ => (1 : ℂ))
    (fun _ => norm_one.le) t θ
  have hf (u : U) : (∑ m, (1 : ℂ)*HyperbolaCorrelation.phase
        ((θ*((u : ℤ) : ℝ))*(f m : ℝ))) = F u := by
    apply sum_congr rfl
    intro m _
    rw [one_mul, mul_right_comm]
  simp_rw [hf] at he
  have hg (v : ℤ) : (∑ u : U, HyperbolaCorrelation.phase
      ((θ*((u : ℤ) : ℝ))*(v : ℝ))) =
      ∑ u ∈ U, HyperbolaCorrelation.phase ((θ*(u : ℝ))*(v : ℝ)) :=
    Finset.sum_coe_sort U (fun u : ℤ => HyperbolaCorrelation.phase ((θ*(u : ℝ))*(v : ℝ)))
  simp_rw [hg] at he
  rw [Finset.sum_coe_sort U (fun u : ℤ => ‖F u‖^(2*t))] at he
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hpow (2*t)).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hinner.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (fiber_majoration (frequency g) U hu A hA (fun u => ‖F u‖^(2*t))
    (fun _ => pow_nonneg (norm_nonneg _) _)).trans (mul_le_mul_of_nonneg_left ?_ ha0)
  exact he.trans (fiber_majoration (frequency f) V hv B hB
    (fun v => ‖∑ u ∈ U, HyperbolaCorrelation.phase ((θ*(u : ℝ))*(v : ℝ))‖)
    (fun _ => norm_nonneg _))

end KcSqrtLogBilinear
