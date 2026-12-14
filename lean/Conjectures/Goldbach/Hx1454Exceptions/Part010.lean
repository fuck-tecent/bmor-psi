import Conjectures.Goldbach.Hx1454Exceptions.Part003
import Conjectures.Goldbach.Hx1454Exceptions.Part009
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.CriticalCount -/
section
namespace HXEX19.ArcChoice

open ExtendedModel HXEX19.Additive AddCircle Finset Filter

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def Critical (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (V P : ℝ) : Prop :=
  (X:ℝ)^(3/8 + δ/2) < P ∧
  (X:ℝ)^(3/8 + δ/2) < (J.card:ℝ) ∧
  (X:ℝ)^(15/8 + 3*δ/4) < P * V^2 ∧
  V^2 ≤ (X:ℝ)^(3/2 + δ/4) ∧
  ∀ (q : ℕ) (T : ℝ), 0 < q → q ≤ 4*X → 0 ≤ T →
    let Y := 4*(X:ℝ)
    ((foldedSet X q t J T).card:ℝ) * V^2 ≤
      (X:ℝ)^(δ/4) * Y * ((q:ℝ) + Y*T)

def CriticalCount (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ t J V P, Block ψ X δ t J V P → Critical X δ t J V P →
      (J.card:ℝ) * V^4 ≤ K * (4*(X:ℝ)) * (X:ℝ)^(19/8 + δ)

variable {ψ : ℝ → ℝ} {δ : ℝ}

private theorem log_budget (hδ : 0 < δ) {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      C * Real.log (12*(X:ℝ))^4 ≤ (X:ℝ)^(δ/4) := by
  let d := δ/32
  have hd : 0 < d := by unfold d; positivity
  let A := 12^d / d
  have ha : 0 < A := by unfold A; positivity
  have hp := (tendsto_rpow_atTop (show 0 < δ/8 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop (C*A^4)))
  refine ⟨max 1 N,?_⟩
  intro X hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hy : 0 < (X:ℝ) := by linarith
  have hl : Real.log (12*(X:ℝ)) ≤ A*(X:ℝ)^d := by
    refine (Real.log_le_rpow_div (by positivity : 0 ≤ 12*(X:ℝ)) hd).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) hy.le]
    unfold A
    ring
  have h0 : 0 ≤ Real.log (12*(X:ℝ)) := Real.log_nonneg (by linarith)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hl 4) hC.le).trans
  rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast hy.le]
  have h1 : C*A^4 ≤ (X:ℝ)^(δ/8) := hN X (by omega)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (X:ℝ)^(d * ↑(4:ℕ)))).trans_eq ?_
  rw [← Real.rpow_add hy]
  congr 1
  unfold d
  push_cast
  ring

private theorem forced {x V P M : ℝ} (hx : 0 < x) (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hv : V^2 ≤ x^(3/2 + δ/4))
    (he : M * V^2 ≤ P * x^(3/2 + δ/4))
    (h : x * x^(19/8+δ) < M * V^4) :
    x^(3/8 + δ/2) < P ∧ x^(3/8 + δ/2) < M ∧ x^(15/8 + 3*δ/4) < P * V^2 := by
  let D := x^(3/2 + δ/4)
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 : x^(3/8 + δ/2) * D = x^(15/8 + 3*δ/4) := by
    unfold D
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have h2 : x^(15/8 + 3*δ/4) * D = x * x^(19/8+δ) := by
    unfold D
    rw [← Real.rpow_add hx]
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hvp : x^(15/8 + 3*δ/4) < P * V^2 := by
    apply lt_of_mul_lt_mul_right _ hd
    rw [h2]
    apply h.trans_le
    apply le_trans _ (show P * D * V^2 = P * V^2 * D by ring).le
    exact (show M*V^4 = M*V^2*V^2 by ring).le.trans (mul_le_mul_of_nonneg_right he (sq_nonneg V))
  refine ⟨?_,?_,hvp⟩
  · apply lt_of_mul_lt_mul_right _ hd
    rw [h1]
    exact hvp.trans_le (mul_le_mul_of_nonneg_left hv hp)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  rw [sq, ← mul_assoc, h1, h2]
  apply h.trans_le
  rw [← sq D]
  exact mul_le_mul_of_nonneg_left ((show V^4 = (V^2)^2 by ring).le.trans
    (pow_le_pow_left₀ (sq_nonneg _) hv 2)) hm

theorem critical_of_excess (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ t J V P, Block ψ X δ t J V P →
      (X:ℝ) * (X:ℝ)^(19/8+δ) < (J.card:ℝ) * V^4 → Critical X δ t J V P := by
  obtain ⟨A,hA,ha⟩ := Block.range_energy hg hψ hreg
  obtain ⟨B,hB,hb⟩ := Block.folded hg hψ hreg
  obtain ⟨M,hM⟩ := log_budget hδ hA
  obtain ⟨N,hN⟩ := log_budget hδ hB
  refine ⟨max 1 (max N M),?_⟩
  intro X hX t J V P h he
  have hx : 0 < X := by omega
  have hy : 0 < (X:ℝ) := by positivity
  have hn : J.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,zero_mul] at he
    exact (not_lt_of_ge (by positivity)) he
  obtain ⟨hv,hm⟩ := ha X δ t J V P hx h hn
  have hd : A * (X:ℝ)^(3/2:ℝ) * Real.log (12*(X:ℝ))^4 ≤ (X:ℝ)^(3/2+δ/4) := by
    rw [Real.rpow_add hy,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM X (by omega)) (by positivity)
  have hp : 0 ≤ P := zero_le_one.trans h.2.2.1
  obtain ⟨h1,h2,h3⟩ := forced hy hp (Nat.cast_nonneg _)
    (hv.trans hd) (hm.trans (mul_le_mul_of_nonneg_left hd hp)) he
  refine ⟨h1,h2,h3,hv.trans hd,?_⟩
  intro q T hq hqX ht
  apply (hb X δ t J V P hx h q T hq hqX ht).trans
  rw [show (3:ℝ) * (4*X) = 12*X by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hN X (by omega)) (by positivity : 0 ≤ 4*(X:ℝ))) (by positivity : 0 ≤ (q:ℝ)+4*(X:ℝ)*T))
  ring

theorem grid_of_critical (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) (hδ : 0 < δ)
    (hcrit : CriticalCount ψ δ) : GridCount ψ δ := by
  obtain ⟨N,hN⟩ := critical_of_excess hg hψ hreg hδ
  obtain ⟨K,hK,M,hM⟩ := hcrit
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),max N M,?_⟩
  intro X hx t J V P h
  rcases le_or_gt ((J.card:ℝ) * V^4) ((X:ℝ) * (X:ℝ)^(19/8+δ)) with hle|he
  · apply hle.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show (X:ℝ) ≤ 4*X by linarith [Nat.cast_nonneg (α := ℝ) X]).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  apply (hM X (by omega) t J V P h (hN X (by omega) t J V P h he)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

end HXEX19.ArcChoice
end

/- Goldbach19.FactorSupport -/
section
namespace HXEX19.Boxes

open ArithmeticFunction Finset

theorem pair_nonzero {f g : ArithmeticFunction ℝ} {n : ℕ} (h : (f*g) n ≠ 0) :
    ∃ a b : ℕ, a * b = n ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨p, hp, hfg⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1,
    left_ne_zero_of_mul hfg, right_ne_zero_of_mul hfg⟩

private theorem prod_nonzero_on {ι : Type*} (f : ι → ArithmeticFunction ℝ)
    (s : Finset ι) {n : ℕ} (h : (∏ i ∈ s, f i) n ≠ 0) :
    ∃ m : ι → ℕ, (∏ i ∈ s, m i) = n ∧ ∀ i ∈ s, f i (m i) ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty] at h
    have hn : n = 1 := Classical.byContradiction fun hne => h (one_apply_ne hne)
    exact ⟨fun _ => 1, by rw [prod_empty, hn], by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi] at h
    obtain ⟨a, b, hab, ha, hb⟩ := pair_nonzero h
    obtain ⟨m, hm, hf⟩ := ih hb
    refine ⟨Function.update m i a, ?_, ?_⟩
    · rw [prod_insert hi, Function.update_self, prod_update_of_notMem hi, hm, hab]
    · intro j hj
      rcases mem_insert.mp hj with rfl | hjs
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)]
        exact hf j hjs

theorem prod_nonzero {ι : Type*} [Fintype ι] (f : ι → ArithmeticFunction ℝ)
    {n : ℕ} (h : (∏ i, f i) n ≠ 0) :
    ∃ m : ι → ℕ, (∏ i, m i) = n ∧ ∀ i, f i (m i) ≠ 0 := by
  obtain ⟨m, hm, hf⟩ := prod_nonzero_on f univ h
  exact ⟨m, hm, fun i => hf i (mem_univ i)⟩

end HXEX19.Boxes
end

/- Goldbach19.FactorTuples -/
section
namespace HXEX19.Boxes

open ArithmeticFunction Finset
open scoped Classical

noncomputable def factorTuples (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => n.divisors).filter fun m => (∏ i, m i) = n ∧ n ≠ 0

theorem mem_factorTuples {ι : Type*} [Fintype ι] {n : ℕ} {m : ι → ℕ} :
    m ∈ factorTuples ι n ↔ (∏ i, m i) = n ∧ n ≠ 0 := by
  rw [factorTuples, mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h => ⟨fun i => Nat.mem_divisors.mpr ⟨?_, h.2⟩, h⟩⟩
  rw [← h.1]
  exact dvd_prod_of_mem m (mem_univ i)

private noncomputable def point (d : ℕ) (x : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if d = k ∧ k ≠ 0 then x else 0, by simp⟩

private theorem point_apply (d : ℕ) (x : ℝ) (k : ℕ) :
    point d x k = if d = k ∧ k ≠ 0 then x else 0 := rfl

private theorem point_mul (a b : ℕ) (x y : ℝ) :
    point a x * point b y = point (a * b) (x * y) := by
  ext k
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = ∑ p ∈ k.divisorsAntidiagonal, if (a, b) = p then x * y else 0 := by
      refine sum_congr rfl ?_
      rintro ⟨u, v⟩ hp
      obtain ⟨hu, hv⟩ : u ≠ 0 ∧ v ≠ 0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      by_cases ha : a = u <;> by_cases hb : b = v <;> simp [point_apply, ha, hb, hu, hv]
    _ = _ := by simp [point_apply]

private theorem point_prod {ι : Type*} (s : Finset ι) (m : ι → ℕ) (x : ι → ℝ) :
    (∏ i ∈ s, point (m i) (x i)) = point (∏ i ∈ s, m i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext k
    by_cases hk : k = 1 <;> simp [point_apply, hk, eq_comm]
  | insert i s hi ih => rw [prod_insert hi, ih, point_mul, prod_insert hi, prod_insert hi]

private theorem prod_congr_divisors {ι : Type*} {f g : ι → ArithmeticFunction ℝ}
    {n : ℕ} (h : ∀ i, ∀ d ∈ n.divisors, f i d = g i d)
    (s : Finset ι) {k : ℕ} (hk : k ∈ n.divisors) :
    (∏ i ∈ s, f i) k = (∏ i ∈ s, g i) k := by
  induction s using Finset.induction_on generalizing k with
  | empty => rw [prod_empty, prod_empty]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hk
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1] at hd
    rw [h i _ (Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd, hn⟩),
      ih (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd, hn⟩)]

theorem prod_apply_eq_sum_factorTuples {ι : Type*} [Fintype ι]
    (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∏ i, f i) n = ∑ m ∈ factorTuples ι n, ∏ i, f i (m i) := by
  by_cases hn : n = 0
  · simp [hn, factorTuples]
  have h (i : ι) (d : ℕ) (hd : d ∈ n.divisors) :
      f i d = (∑ a ∈ n.divisors, point a (f i a)) d := by
    have hne := (Nat.pos_of_mem_divisors hd).ne'
    simp [sum_apply, point_apply, hne, hd]
  rw [prod_congr_divisors (g := fun i => ∑ a ∈ n.divisors, point a (f i a))
        h univ (Nat.mem_divisors_self n hn),
    prod_univ_sum (κ := fun _ => ℕ) (fun _ : ι => n.divisors) (fun i a => point a (f i a)),
    sum_apply, factorTuples, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [point_prod univ m (fun i => f i (m i)), point_apply]

theorem prod_nonzero_of_nonneg {ι : Type*} [Fintype ι]
    {f : ι → ArithmeticFunction ℝ} (hf : ∀ i d, 0 ≤ f i d)
    {n : ℕ} {m : ι → ℕ} (hm : (∏ i, m i) = n) (hx : ∀ i, f i (m i) ≠ 0) :
    (∏ i, f i) n ≠ 0 := by
  have hn : n ≠ 0 := by
    rw [← hm, prod_ne_zero_iff]
    intro i _ hi
    exact hx i (by rw [hi, ArithmeticFunction.map_zero])
  rw [prod_apply_eq_sum_factorTuples]
  exact (sum_pos' (fun _ _ => prod_nonneg fun i _ => hf i _)
    ⟨m, mem_factorTuples.mpr ⟨hm, hn⟩, prod_pos fun i _ => (hf i _).lt_of_ne (hx i).symm⟩).ne'

end HXEX19.Boxes
end

/- Goldbach19.GridParseval -/
section
namespace HXEX19.Boxes

open AddCircle Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem fourier_grid (d : ℤ) (j N : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier d (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) =
    fourier d t * fourier d (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) ^ j := by
  have hj : (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) =
      j • (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
  rw [hj, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul, smul_comm d j,
    toCircle_nsmul, Circle.coe_pow]
  rfl

theorem grid_orthogonality {N k l : ℕ} (hN : 0 < N) (hk : k < N) (hl : l < N)
    (t : AddCircle (1 : ℝ)) :
    (∑ j ∈ range N, fourier (k : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) *
      conj (fourier (l : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))))) =
      if k = l then (N : ℂ) else 0 := by
  simp_rw [← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
  by_cases hkl : k = l
  · simp only [hkl, sub_self, fourier_zero, ite_true, sum_const, card_range, nsmul_eq_mul,
      mul_one]
  rw [ite_eq_right hkl]
  let x : AddCircle (1 : ℝ) := (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ))
  have hx : addOrderOf x = N := addOrderOf_period_div hN
  have hxN : N • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  have hne : fourier ((k : ℤ) - l) x ≠ 1 := by
    rw [fourier_apply, Ne, Circle.coe_eq_one, ← toCircle_zero (T := 1),
      (injective_toCircle one_ne_zero).eq_iff, sub_zsmul, natCast_zsmul, natCast_zsmul,
      ← sub_eq_add_neg, sub_eq_zero]
    intro he
    apply hkl
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ he
    · rwa [Set.mem_Iio, hx]
    · rwa [Set.mem_Iio, hx]
  have hpow : fourier ((k : ℤ) - l) x ^ N = 1 := by
    rw [fourier_apply, ← Circle.coe_pow, ← toCircle_nsmul, smul_comm, hxN, smul_zero,
      toCircle_zero, Circle.coe_one]
  simp_rw [fourier_grid]
  rw [← Finset.mul_sum, geom_sum_eq hne, hpow, sub_self, zero_div, mul_zero]

theorem parseval {N : ℕ} (hN : 0 < N) (w : ℕ → ℂ) (t : AddCircle (1 : ℝ)) :
    (∑ j ∈ range N, ‖∑ k ∈ range N, w k *
        fourier (k : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) =
      (N : ℝ) * ∑ k ∈ range N, ‖w k‖ ^ 2 := by
  let v (k j : ℕ) := fourier (k : ℤ) (t + (((j : ℝ) / N : ℝ) : AddCircle (1 : ℝ)))
  have hpair (k l : ℕ) (hk : k ∈ range N) (hl : l ∈ range N) :
      (∑ j ∈ range N, w k * v k j * (conj (w l) * conj (v l j))) =
        w k * conj (w l) * (if k = l then (N : ℂ) else 0) := by
    rw [← grid_orthogonality hN (mem_range.mp hk) (mem_range.mp hl) t, Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm, sum_eq_single_of_mem k hk]
  · rw [hpair k k hk hk, ite_eq_left rfl, mul_comm]
  · intro l hl hlk
    rw [hpair k l hk hl, ite_eq_right hlk.symm, mul_zero]

end HXEX19.Boxes
end

/- Goldbach19.DyadicBoxes -/
section
namespace HXEX19.Boxes

open ArithmeticFunction Finset HeathBrown

def depth (Y : ℕ) : ℕ := Nat.log 2 Y + 1

noncomputable def band (f : ArithmeticFunction ℝ) (b : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Nat.log 2 n = b then f n else 0, by simp⟩

theorem band_mem {f : ArithmeticFunction ℝ} {b n : ℕ} (h : band f b n ≠ 0) :
    2^b ≤ n ∧ n < 2 * 2^b ∧ f n ≠ 0 := by
  have hn : n ≠ 0 := by intro he; simp [he] at h
  change (if Nat.log 2 n = b then f n else 0) ≠ 0 at h
  split at h
  · subst b
    exact ⟨Nat.pow_log_le_self 2 hn,by
      rw [mul_comm,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) n,h⟩
  contradiction

variable {Y n j : ℕ}

private noncomputable def cover (Y : ℕ) (f : ArithmeticFunction ℝ) :=
  ∑ i : Fin (depth Y), band f i.val

private theorem cover_apply (hn : n ≤ Y) (f : ArithmeticFunction ℝ) :
    cover Y f n = f n := by
  let a : Fin (depth Y) := ⟨Nat.log 2 n,Nat.lt_succ_of_le (Nat.log_mono_right hn)⟩
  unfold cover
  rw [sum_apply,sum_eq_single a]
  · change (if Nat.log 2 n = a.val then f n else 0) = f n
    exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right fun h => hb (Fin.ext h.symm)
  exact fun h => (h (mem_univ a)).elim

private theorem same_mul {f f' g g' : ArithmeticFunction ℝ}
    (hf : ∀ n ≤ Y, f n = f' n) (hg : ∀ n ≤ Y, g n = g' n) :
    ∀ n ≤ Y, (f*g) n = (f'*g') n := by
  intro n hn
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (show d.1 ∣ n from ⟨_,he.symm⟩)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (show d.2 ∣ n from ⟨_,by rw [mul_comm,he]⟩)
  rw [hf _ (h1.trans hn),hg _ (h2.trans hn)]

private theorem cover_pow (Y k : ℕ) (f : ArithmeticFunction ℝ) :
    ∀ n ≤ Y, (cover Y f ^ k) n = (f ^ k) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact same_mul ih (fun _ h => cover_apply h _)

abbrev Shape (Y j : ℕ) :=
  (Fin j → Fin (depth Y)) × (Fin (j-1) → Fin (depth Y)) × Fin (depth Y)

noncomputable def piece (Y j : ℕ) (s : Shape Y j) : ArithmeticFunction ℝ :=
  (∏ i, band (paperMoebius ⌊Real.sqrt Y⌋₊) (s.1 i).val) *
    (∏ i, band (zeta : ArithmeticFunction ℝ) (s.2.1 i).val) * band log s.2.2.val

theorem shape_card (Y : ℕ) (hj : 1 ≤ j) :
    Fintype.card (Shape Y j) = depth Y ^ (2*j) := by
  simp only [Shape,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_succ,← pow_add,show j + (j-1+1) = 2*j by omega]

private theorem piece_sum (hn : n ≤ Y) (j : ℕ) :
    ∑ s : Shape Y j, piece Y j s n =
      (paperMoebius ⌊Real.sqrt Y⌋₊ ^ j * (zeta : ArithmeticFunction ℝ) ^ (j-1) * log) n := by
  let f := paperMoebius ⌊Real.sqrt Y⌋₊
  let g := (zeta : ArithmeticFunction ℝ)
  have h := same_mul (same_mul (cover_pow Y j f) (cover_pow Y (j-1) g))
    (fun _ h => cover_apply h log) n hn
  refine Eq.trans ?_ h
  unfold cover
  rw [Fintype.sum_pow,Fintype.sum_pow]
  simp only [Fintype.sum_prod_type, piece, f, g, ← sum_apply, ← mul_sum, ← sum_mul]

noncomputable def scalar (j : ℕ) : ℝ := (-1 : ℝ) ^ (j-1) * (Nat.choose 40 j : ℝ)

theorem expand (hy : 16 ≤ Y) (hn : n ≤ Y) :
    vonMangoldt n = ∑ j ∈ Icc 1 40, scalar j * ∑ s : Shape Y j, piece Y j s n := by
  rw [identity_forty (Y := (Y:ℝ)) (by exact_mod_cast hy) (by exact_mod_cast hn)]
  exact sum_congr rfl fun j _ => by rw [piece_sum hn]; rfl

end HXEX19.Boxes
end
