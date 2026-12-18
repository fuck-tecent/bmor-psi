import Mathlib

/- Adapted from the proof submitted by JenW1N to conjectures.io.
https://conjectures.io/results/c16c51a8-730f-4a9c-8f3c-b6d417249936
Definitions adapted from Formal Conjectures, ErdosProblems/269 (Apache-2.0).
The final sum omits the empty initial segment. -/
namespace Erdos269
def HasPrimeFactorsIn (P : Set ℕ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P
noncomputable def a (P : Set ℕ) := Nat.nth (HasPrimeFactorsIn P)
noncomputable def partialLcm (P : Set ℕ) (n : ℕ) := (Finset.range n).lcm (a P)
noncomputable def series (P : Set ℕ) := ∑' n : ℕ, (1 : ℝ) / partialLcm P n
end Erdos269
noncomputable section
/- Inlined local module MainFilterPair. -/
section


/-! Terminal pair alignment from a translated anisotropic lattice mesh. -/
namespace Erdos269Proof

open scoped Classical

section

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

theorem main_pair_wall_direction (time : E →ₗ[ℝ] ℝ) (phase : ι → E →ₗ[ℝ] ℝ)
    (i j : ι) (hsep : ∀ x, time x = 0 → (∀ k, phase k x = 0) → x = 0)
    (hdim : 3 ≤ Module.finrank ℝ E) :
    ∃ y : E, time y = 0 ∧ phase i y = phase j y ∧ ∃ k, phase k y ≠ 0 := by
  let f : E →ₗ[ℝ] ℝ × ℝ := time.prod (phase i - phase j)
  have hni : ¬ Function.Injective f := by
    intro h
    have hr := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_prod, Module.finrank_self] at hr
    omega
  change ¬ (∀ a b, f a = f b → a = b) at hni
  push Not at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  let y := a - b
  have hf : f y = 0 := by
    dsimp [y]
    rw [map_sub, hab, sub_self]
  have ht : time y = 0 := congrArg Prod.fst hf
  have hp : phase i y - phase j y = 0 := congrArg Prod.snd hf
  refine ⟨y, ht, sub_eq_zero.mp hp, ?_⟩
  by_contra! hzero
  exact hne (sub_eq_zero.mp (hsep y ht hzero))

theorem main_terminal_pair_from_mesh
    (time : E →ₗ[ℝ] ℝ) (phase : ι → E →ₗ[ℝ] ℝ) (i j : ι)
    (hsep : ∀ x, time x = 0 → (∀ k, phase k x = 0) → x = 0)
    (hdim : 3 ≤ Module.finrank ℝ E) (trajectory : E)
    (htrajectory : time trajectory = 1) (hzero : ∀ k, phase k trajectory = 0)
    (lattice : Set E) (T ρ w : ℝ) (hρ : 0 < ρ)
    (hmesh : ∀ c : E, ∃ x ∈ lattice,
      |time x - time c| ≤ T ∧ ∀ k, |phase k x - phase k c| ≤ w) :
    ∃ x ∈ lattice, T ≤ time x ∧ time x ≤ 3 * T ∧
      (∀ k, |phase k x| ≤ ρ + w) ∧ (∃ k, ρ - w ≤ |phase k x|) ∧
      |phase i x - phase j x| ≤ 2 * w := by
  classical
  obtain ⟨y, hy0, hywall, k, hky⟩ := main_pair_wall_direction time phase i j hsep hdim
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a => |phase a y|) ⟨k, Finset.mem_univ _⟩
  let b := |phase a y|
  have hb : 0 < b := (abs_pos.mpr hky).trans_le (hmax k (Finset.mem_univ _))
  let c : E := (2 * T) • trajectory + (ρ / b) • y
  have htime : time c = 2 * T := by
    simp [c, htrajectory, hy0]
  have hphase (k : ι) : phase k c = ρ / b * phase k y := by
    simp [c, hzero]
  have hwtraj : phase i c = phase j c := by rw [hphase i, hphase j, hywall]
  have hca : |phase a c| = ρ := by
    rw [hphase, abs_mul, abs_of_pos (div_pos hρ hb)]
    change ρ / b * b = ρ
    exact div_mul_cancel₀ _ (ne_of_gt hb)
  have hcp (k : ι) : |phase k c| ≤ ρ := by
    rw [hphase, abs_mul, abs_of_pos (div_pos hρ hb)]
    calc
      _ ≤ ρ / b * b := mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ _)) (div_pos hρ hb).le
      _ = _ := div_mul_cancel₀ _ (ne_of_gt hb)
  obtain ⟨x, hx, hxt, hxp⟩ := hmesh c
  rw [htime] at hxt
  refine ⟨x, hx, ?_, ?_, ?_, ⟨a, ?_⟩, ?_⟩
  · linarith [(abs_le.mp hxt).1]
  · linarith [(abs_le.mp hxt).2]
  · intro k
    have hsum := abs_add_le (phase k x - phase k c) (phase k c)
    rw [sub_add_cancel] at hsum
    linarith [hcp k, hxp k]
  · have hsum := abs_add_le (phase a c - phase a x) (phase a x)
    rw [sub_add_cancel, hca, abs_sub_comm] at hsum
    linarith [hxp a]
  · have heq : phase i x - phase j x =
      (phase i x - phase i c) - (phase j x - phase j c) := by
      rw [hwtraj]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hxp i, hxp j])

end

end Erdos269Proof


end

/- Inlined local module LatticeRounding. -/
section



/-! Nearest-integer reduction in the coordinates of a real lattice basis. -/

namespace Erdos269Proof

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

noncomputable def nearestLatticePoint (basis : Module.Basis ι ℝ E) (x : E) :
    Submodule.span ℤ (Set.range basis) := by
  classical
  exact ∑ i, round (basis.repr x i) • basis.restrictScalars ℤ i

theorem nearestLatticePoint_repr (basis : Module.Basis ι ℝ E) (x : E) (i : ι) :
    basis.repr (nearestLatticePoint basis x : E) i = (round (basis.repr x i) : ℝ) := by
  classical
  simp only [nearestLatticePoint, ← Int.cast_smul_eq_zsmul ℝ, basis.repr.map_smul,
    Finsupp.single_apply, Finset.sum_apply', Module.Basis.repr_self, Finsupp.smul_single',
    mul_one, Finset.sum_ite_eq', Submodule.coe_sum, Finset.mem_univ, ite_true,
    Submodule.coe_smul_of_tower, Module.Basis.restrictScalars_apply, map_sum]

theorem nearestLatticePoint_error_expansion (basis : Module.Basis ι ℝ E) (x : E) :
    x - (nearestLatticePoint basis x : E) =
      ∑ i, (basis.repr x i - (round (basis.repr x i) : ℝ)) • basis i := by
  classical
  calc
    x - (nearestLatticePoint basis x : E) =
        ∑ i, basis.repr (x - (nearestLatticePoint basis x : E)) i • basis i :=
      (basis.sum_repr _).symm
    _ = _ := by simp only [map_sub, Finsupp.sub_apply, nearestLatticePoint_repr]

theorem nearestLatticePoint_error_bound (basis : Module.Basis ι ℝ E) (x : E) :
    ‖x - (nearestLatticePoint basis x : E)‖ ≤ (1 / 2 : ℝ) * ∑ i, ‖basis i‖ := by
  classical
  rw [nearestLatticePoint_error_expansion]
  calc
    _ ≤ ∑ i, ‖(basis.repr x i - (round (basis.repr x i) : ℝ)) • basis i‖ :=
      norm_sum_le _ _
    _ = ∑ i, |basis.repr x i - (round (basis.repr x i) : ℝ)| * ‖basis i‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖basis i‖ := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem nearestLatticePoint_mem_of_basis_mem (basis : Module.Basis ι ℝ E)
    (L : Submodule ℤ E) (hbasis : ∀ i, basis i ∈ L) (x : E) :
    (nearestLatticePoint basis x : E) ∈ L := by
  have hspan : Submodule.span ℤ (Set.range basis) ≤ L := Submodule.span_le.mpr (by
    rintro z ⟨i, rfl⟩
    exact hbasis i)
  exact hspan (nearestLatticePoint basis x).property

end Erdos269Proof

end

/- Inlined local module MainFilterPairBasis. -/
section



/-! A short normalized basis gives the translated mesh used by the terminal pair. -/
namespace Erdos269Proof

open scoped Classical

variable {E τ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype τ] [Fintype ι]

theorem main_linear_rounding_error (basis : Module.Basis τ ℝ E)
    (f : E →ₗ[ℝ] ℝ) (c : E) :
    |f c - f (nearestLatticePoint basis c : E)| ≤ (1 / 2 : ℝ) * ∑ i, |f (basis i)| := by
  rw [← map_sub, nearestLatticePoint_error_expansion, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i, |(basis.repr c i - (round (basis.repr c i) : ℝ)) * f (basis i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1 / 2 : ℝ) * |f (basis i)| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub_round (basis.repr c i)) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem main_terminal_pair_from_short_basis
    (basis : Module.Basis τ ℝ E) (lattice : Submodule ℤ E) (hbasis : ∀ i, basis i ∈ lattice)
    (time : E →ₗ[ℝ] ℝ) (phase : ι → E →ₗ[ℝ] ℝ) (i j : ι)
    (hsep : ∀ x, time x = 0 → (∀ k, phase k x = 0) → x = 0)
    (hdim : 3 ≤ Module.finrank ℝ E) (trajectory : E)
    (htrajectory : time trajectory = 1) (hzero : ∀ k, phase k trajectory = 0)
    (T ρ w : ℝ) (hρ : 0 < ρ)
    (hT : (1 / 2 : ℝ) * (∑ a, |time (basis a)|) ≤ T)
    (hwidth : ∀ k, (1 / 2 : ℝ) * (∑ a, |phase k (basis a)|) ≤ w) :
    ∃ x ∈ lattice, T ≤ time x ∧ time x ≤ 3 * T ∧
      (∀ k, |phase k x| ≤ ρ + w) ∧ (∃ k, ρ - w ≤ |phase k x|) ∧
      |phase i x - phase j x| ≤ 2 * w := by
  apply main_terminal_pair_from_mesh time phase i j hsep hdim trajectory htrajectory hzero
    (lattice : Set E) T ρ w hρ
  intro c
  refine ⟨(nearestLatticePoint basis c : E), nearestLatticePoint_mem_of_basis_mem basis lattice hbasis c,
    ?_, ?_⟩
  · rw [abs_sub_comm]
    exact (main_linear_rounding_error basis time c).trans hT
  · intro k
    rw [abs_sub_comm]
    exact (main_linear_rounding_error basis (phase k) c).trans (hwidth k)

end Erdos269Proof

end

/- Inlined local module PrimeLogs. -/
section


/-! Prime-logarithm separation from unique factorization. -/

namespace Erdos269Proof

theorem prime_power_product_injective {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    Function.Injective (fun e : ι → ℕ => ∏ i, p i ^ e i) := by
  classical
  intro e f h
  funext i
  have factor (v : ι → ℕ) : (∏ j, p j ^ v j).factorization (p i) = v i := by
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
    simp_rw [(hp _).factorization_pow, Finsupp.single_apply]
    simpa only [hinj.eq_iff, Finset.mem_univ, ite_true] using
      (Finset.sum_ite_eq' Finset.univ i (fun j => v j))
  have hh := congrArg (fun n : ℕ => n.factorization (p i)) h
  rwa [factor e, factor f] at hh

theorem prime_log_nat_relation {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (e f : ι → ℕ)
    (h : (∑ i, (e i : ℝ) * Real.log (p i)) =
      ∑ i, (f i : ℝ) * Real.log (p i)) : e = f := by
  have log_prod (v : ι → ℕ) :
      Real.log ((∏ i, p i ^ v i : ℕ) : ℝ) =
        ∑ i, (v i : ℝ) * Real.log (p i) := by
    push_cast
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hp i).ne_zero))]
    simp_rw [Real.log_pow]
  have hlogs : Real.log ((∏ i, p i ^ e i : ℕ) : ℝ) =
      Real.log ((∏ i, p i ^ f i : ℕ) : ℝ) := by rw [log_prod, log_prod, h]
  have hprod : (∏ i, p i ^ e i : ℕ) = ∏ i, p i ^ f i := by
    have posprod (v : ι → ℕ) : (0 : ℝ) < ((∏ i, p i ^ v i : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => pow_pos (hp i).pos (v i))
    have hreal := congrArg Real.exp hlogs
    rw [Real.exp_log (posprod e), Real.exp_log (posprod f)] at hreal
    exact_mod_cast hreal
  exact prime_power_product_injective p hp hinj hprod

theorem prime_log_int_relation {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (c : ι → ℤ) (h : (∑ i, (c i : ℝ) * Real.log (p i)) = 0) :
    ∀ i, c i = 0 := by
  let e : ι → ℕ := fun i => (c i).toNat
  let f : ι → ℕ := fun i => (-c i).toNat
  have hc (i : ι) : (c i : ℝ) = (e i : ℝ) - f i := by
    have hi : c i = (e i : ℤ) - f i := by dsimp [e, f]; omega
    exact_mod_cast hi
  have heq : (∑ i, (e i : ℝ) * Real.log (p i)) =
      ∑ i, (f i : ℝ) * Real.log (p i) := by
    simp_rw [hc, sub_mul] at h
    rw [Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hef := prime_log_nat_relation p hp hinj e f heq
  intro i
  have hefi := congrFun hef i
  dsimp [e, f] at hefi
  omega

theorem prime_logs_linearIndependent {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i => Real.log (p i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) c
  choose a ha using hd
  have hd0 : (d : ℤ) ≠ 0 := by simpa only [mem_nonZeroDivisors_iff_ne_zero] using d.property
  have ha' (i : ι) : (a i : ℝ) = (d : ℤ) * (c i : ℝ) := by
    have h := ha i
    change (a i : ℚ) = (d : ℤ) * c i at h
    exact_mod_cast h
  have hrel : (∑ i, (a i : ℝ) * Real.log (p i)) = 0 := by
    simp only [Rat.smul_def] at hc
    simp_rw [ha', mul_assoc]
    rw [← Finset.mul_sum, hc, mul_zero]
  have hz := prime_log_int_relation p hp hinj a hrel
  intro i
  have hai := ha i
  change (a i : ℚ) = (d : ℤ) * c i at hai
  rw [hz i, Int.cast_zero] at hai
  have hdq : ((d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd0
  exact (mul_eq_zero.mp hai.symm).resolve_left hdq

theorem prime_logs_complex_linearIndependent {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i => (Real.log (p i) : ℂ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (prime_logs_linearIndependent p hp hinj) c
  have hre := congrArg Complex.re hc
  simpa only [Rat.smul_def, map_sum, Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.zero_re] using hre

end Erdos269Proof

end

/- Inlined local module MainQuantile. -/
section


/-! First projected slab widths and one-witness-per-index selection. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainProjected {A B : Type*} (S : Finset A)
    (own : A → B) (height : A → ℝ) (w : ℝ) : Finset B :=
  (S.filter (fun z => height z ≤ w)).image own

noncomputable def mainProjectedBelow {A B : Type*} (S : Finset A)
    (own : A → B) (height : A → ℝ) (w : ℝ) : Finset B :=
  (S.filter (fun z => height z < w)).image own

theorem main_mem_projected {A B : Type*} {S : Finset A} {own : A → B}
    {height : A → ℝ} {w : ℝ} {n : B} :
    n ∈ mainProjected S own height w ↔ ∃ a ∈ S, own a = n ∧ height a ≤ w := by
  classical
  unfold mainProjected
  simp only [Finset.mem_image, Finset.mem_filter]
  tauto
theorem main_projected_quantile {A B : Type*} (S : Finset A)
    (own : A → B) (height : A → ℝ) {K J : ℕ} (hK : 0 < K) {W : ℝ}
    (hfull : K ≤ (mainProjected S own height W).card)
    (hjump : ∀ w, (S.filter (fun z => height z = w)).card ≤ J) :
    ∃ w ≤ W, K ≤ (mainProjected S own height w).card ∧
      (mainProjected S own height w).card < K + J ∧
      ∀ t < w, (mainProjected S own height t).card < K := by
  classical
  let widths := (S.image height).filter (fun w => K ≤ (mainProjected S own height w).card)
  have hasWidth (t : ℝ) (ht : K ≤ (mainProjected S own height t).card) :
      ∃ m ∈ widths, m ≤ t := by
    have hn : (mainProjected S own height t).Nonempty := Finset.card_pos.mp (hK.trans_le ht)
    obtain ⟨x, hx⟩ := hn
    obtain ⟨z, hz, -⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      (S.filter (fun z => height z ≤ t)) height ⟨z, hz⟩
    obtain ⟨haS, hat⟩ := Finset.mem_filter.mp ha
    refine ⟨height a, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haS, ?_⟩, hat⟩
    refine ht.trans (Finset.card_le_card ?_)
    exact Finset.image_subset_image (fun b hb =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, hmax b hb⟩)
  obtain ⟨m, hm, hmW⟩ := hasWidth W hfull
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image widths id ⟨m, hm⟩
  have hwbound : w ≤ W := (hmin m hm).trans hmW
  have hthreshold (t : ℝ) (ht : t < w) : (mainProjected S own height t).card < K := by
    by_contra! htK
    obtain ⟨q, hq, hqt⟩ := hasWidth t htK
    exact (not_lt_of_ge (hmin q hq)) (hqt.trans_lt ht)
  have hbelow : (mainProjectedBelow S own height w).card < K := by
    by_cases he : mainProjectedBelow S own height w = ∅
    · simpa [he]
    have hn := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨x, hx⟩ := hn
    obtain ⟨z, hz, -⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
      (S.filter (fun z => height z < w)) height ⟨z, hz⟩
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (hthreshold _ (Finset.mem_filter.mp ha).2)
    exact Finset.image_subset_image (fun b hb =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, hmax b hb⟩)
  let equal := (S.filter (fun z => height z = w)).image own
  have hsplit : mainProjected S own height w ⊆ mainProjectedBelow S own height w ∪ equal := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hzS, hzw⟩ := Finset.mem_filter.mp hz
    rcases hzw.lt_or_eq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzS, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzS, h⟩))
  refine ⟨w, hwbound, (Finset.mem_filter.mp hw).2, ?_, hthreshold⟩
  have hle := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hequal : equal.card ≤ J := Finset.card_image_le.trans (hjump w)
  omega

theorem main_log_height_eq_or_neg {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {z z' : ι → ℤ}
    (h : |∑ j, (z j : ℝ) * Real.log (p j)| =
      |∑ j, (z' j : ℝ) * Real.log (p j)|) : z = z' ∨ z = -z' := by
  rcases abs_eq_abs.mp h with heq | hneg
  · left
    have hz : ∑ j, ((z j - z' j : ℤ) : ℝ) * Real.log (p j) = 0 := by
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    funext j
    exact sub_eq_zero.mp (prime_log_int_relation p hp hinj (fun j => z j - z' j) hz j)
  · right
    have hz : ∑ j, ((z j + z' j : ℤ) : ℝ) * Real.log (p j) = 0 := by
      simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, hneg, neg_add_cancel]
    funext j
    change z j = -z' j
    have hj := prime_log_int_relation p hp hinj (fun j => z j + z' j) hz j
    omega

theorem main_log_height_fiber_card {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (S : Finset (ι → ℤ)) (w : ℝ) :
    (S.filter (fun z => |∑ j, (z j : ℝ) * Real.log (p j)| = w)).card ≤ 2 := by
  classical
  let T := S.filter (fun z => |∑ j, (z j : ℝ) * Real.log (p j)| = w)
  by_cases hT : T.Nonempty
  · obtain ⟨z, hz⟩ := hT
    have hsub : T ⊆ {z, -z} := by
      intro u hu
      have heq := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hz).2.symm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        main_log_height_eq_or_neg p hp hinj heq
    apply (Finset.card_le_card hsub).trans
    exact (Finset.card_insert_le _ _).trans (by simp)
  · change T.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
    decide

theorem main_prime_quantile {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (S : Finset (ι → ℤ)) (i : ι) {K : ℕ} (hK : 1 < K) {W : ℝ}
    (hfull : K ≤ (mainProjected S (fun z => z i)
      (fun z => |∑ j, (z j : ℝ) * Real.log (p j)|) W).card) :
    ∃ w, 0 < w ∧ w ≤ W ∧
      K ≤ (mainProjected S (fun z => z i) (fun z => |∑ j, (z j : ℝ) * Real.log (p j)|) w).card ∧
      (mainProjected S (fun z => z i) (fun z => |∑ j, (z j : ℝ) * Real.log (p j)|) w).card ≤ K + 1 ∧
      ∀ t < w, (mainProjected S (fun z => z i) (fun z => |∑ j, (z j : ℝ) * Real.log (p j)|)
        t).card < K := by
  classical
  obtain ⟨w, hwW, hwK, hwJ, hmin⟩ := main_projected_quantile S
    (fun z => z i) (fun z => |∑ j, (z j : ℝ) * Real.log (p j)|)
    (by omega) hfull (main_log_height_fiber_card p hp hinj S)
  refine ⟨w, ?_, hwW, hwK, by omega, hmin⟩
  by_contra! hw
  have hsubset : mainProjected S (fun z => z i)
      (fun z => |∑ j, (z j : ℝ) * Real.log (p j)|) w ⊆ ({0} : Finset ℤ) := by
    intro a ha
    obtain ⟨z, hz, rfl, hzheight⟩ := main_mem_projected.mp ha
    have hb := hzheight.trans hw
    have hzero := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
    rw [prime_log_int_relation p hp hinj z hzero i]
    exact Finset.mem_singleton_self _
  have hcard := hwK.trans (Finset.card_le_card hsubset)
  simp at hcard
  omega

theorem main_choose_witnesses {A B : Type*} (S : Finset A) (own : A → B)
    (height : A → ℝ) (w : ℝ) :
    ∃ witness : B → Option A,
      ∀ n ∈ mainProjected S own height w,
        ∃ z ∈ S, witness n = some z ∧ own z = n ∧ height z ≤ w := by
  classical
  let witness (n : B) := if h : n ∈ mainProjected S own height w then
    some (Classical.choose (Finset.mem_image.mp h)) else none
  refine ⟨witness, ?_⟩
  intro n hn
  obtain ⟨hz, heq⟩ := Classical.choose_spec (Finset.mem_image.mp hn)
  exact ⟨_, (Finset.mem_filter.mp hz).1, dite_eq_left hn, heq, (Finset.mem_filter.mp hz).2⟩

theorem main_anchored_projected_support {A : Type*} [AddGroup A]
    (S T : Finset A) (own : A →+ ℤ) (height : A → ℝ) (w : ℝ)
    (hclose : ∀ a ∈ T, ∀ b ∈ T, a - b ∈ S ∧ height (a - b) ≤ w) :
    (T.image own).card ≤ (mainProjected S own height w).card := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨b, hb⟩ := hT
    apply Finset.card_le_card_of_injOn (fun n => n - own b)
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hd, hh⟩ := hclose a ha b hb
      exact main_mem_projected.mpr ⟨a - b, hd, map_sub own a b, hh⟩
    · intro n hn n' hn' hh
      exact sub_left_injective hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end Erdos269Proof



end

/- Inlined local module MainFilterCover. -/
section


/-! Maximal translated covers and the finite search for wide common clock differences. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainTranslate (A : Finset ℤ) (q : ℤ) : Finset ℤ :=
  A.image (fun a => q + a)

theorem main_disjoint_translate_cover (A Q U : Finset ℤ) (hA : A.Nonempty)
    (hU : ∀ q ∈ Q, mainTranslate A q ⊆ U) :
    ∃ C ⊆ Q, C.card * A.card ≤ U.card ∧
      (∀ q ∈ Q, ∃ c ∈ C, ∃ a ∈ A, ∃ a' ∈ A, q = c + a - a') := by
  classical
  let choices := Q.powerset.filter (fun C : Finset ℤ =>
    (C : Set ℤ).PairwiseDisjoint (mainTranslate A))
  have hn : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image choices Finset.card hn
  obtain ⟨hCQ, hdisjoint⟩ := Finset.mem_filter.mp hC
  have hCQ := Finset.mem_powerset.mp hCQ
  refine ⟨C, hCQ, ?_, ?_⟩
  · have hsubset : C.biUnion (mainTranslate A) ⊆ U := by
      intro z hz
      obtain ⟨q, hq, hqz⟩ := Finset.mem_biUnion.mp hz
      exact hU q (hCQ hq) hqz
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_biUnion hdisjoint] at hcard
    have heq (q : ℤ) : (mainTranslate A q).card = A.card :=
      Finset.card_image_of_injective _ (fun x y h => by omega)
    simpa only [heq, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using hcard
  · intro q hq
    by_cases hqC : q ∈ C
    · obtain ⟨a, ha⟩ := hA
      exact ⟨q, hqC, a, ha, a, ha, by omega⟩
    · have hn_disj : ¬ ∀ c ∈ C, Disjoint (mainTranslate A q) (mainTranslate A c) := by
        intro h
        have hi : insert q C ∈ choices := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq hCQ), ?_⟩
          rw [Finset.coe_insert]
          exact hdisjoint.insert_of_notMem h
        have h := hmax _ hi
        rw [Finset.card_insert_of_notMem hqC] at h
        omega
      push Not at hn_disj
      obtain ⟨c, hc, hmeet⟩ := hn_disj
      have hne := Finset.not_disjoint_iff_nonempty_inter.mp hmeet
      obtain ⟨v, hv⟩ := hne
      obtain ⟨a', ha', heq'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
      exact ⟨c, hc, a, ha, a', ha', by omega⟩

theorem main_four_witness {G : Type*} [AddCommGroup G] (own : G →+ ℤ)
    (S : Finset G) (A Q U : Finset ℤ)
    (hA : A.Nonempty) (hU : ∀ q ∈ Q, mainTranslate A q ⊆ U)
    (hwit : ∀ a ∈ A, ∃ z ∈ S, own z = a) :
    ∃ (C : Finset ℤ) (label : ℤ → ℤ), C.card * A.card ≤ U.card ∧
      (∀ q ∈ Q, label q ∈ C) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, label q = label q' →
        ∃ u ∈ S, ∃ v ∈ S, ∃ u' ∈ S, ∃ v' ∈ S,
          own ((u - v) - (u' - v')) = q - q' := by
  classical
  obtain ⟨C, -, hcard, hcover⟩ := main_disjoint_translate_cover A Q U hA hU
  let label (q : ℤ) := if h : q ∈ Q then Classical.choose (hcover q h) else 0
  have hlabel (q : ℤ) (hq : q ∈ Q) :
      label q ∈ C ∧ ∃ a ∈ A, ∃ a' ∈ A, q = label q + a - a' := by
    simp only [label, dite_eq_left hq]
    exact Classical.choose_spec (hcover q hq)
  refine ⟨C, label, hcard, fun q hq => (hlabel q hq).1, ?_⟩
  intro q hq q' hq' hsame
  obtain ⟨a, ha, b, hb, hqeq⟩ := (hlabel q hq).2
  obtain ⟨a', ha', b', hb', hq'eq⟩ := (hlabel q' hq').2
  obtain ⟨u, hu, hownu⟩ := hwit a ha
  obtain ⟨v, hv, hownv⟩ := hwit b hb
  obtain ⟨u', hu', hownu'⟩ := hwit a' ha'
  obtain ⟨v', hv', hownv'⟩ := hwit b' hb'
  refine ⟨u, hu, v, hv, u', hu', v', hv', ?_⟩
  simp only [map_sub, hownu, hownv, hownu', hownv']
  omega

theorem main_four_witness_bound {G : Type*} [AddCommGroup G] (f : G →+ ℝ)
    {u v u' v' : G} {B : ℝ}
    (h : |f u - f v| ≤ B) (h' : |f u' - f v'| ≤ B) :
    |f ((u - v) - (u' - v'))| ≤ 2 * B := by
  simp only [map_sub]
  exact (abs_sub _ _).trans (by linarith)

theorem main_largest_cell {A B : Type*} (S : Finset A) (C : Finset B)
    (label : A → B) (hn : S.Nonempty) (hm : ∀ a ∈ S, label a ∈ C) :
    ∃ c ∈ C, S.card ≤ C.card * (S.filter (fun a => label a = c)).card := by
  classical
  obtain ⟨a, ha⟩ := hn
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image C
    (fun b => (S.filter (fun a => label a = b)).card) ⟨label a, hm a ha⟩
  refine ⟨c, hc, ?_⟩
  calc
    _ = ∑ b ∈ C, (S.filter (fun a => label a = b)).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _b ∈ C, (S.filter (fun a => label a = c)).card :=
      Finset.sum_le_sum hmax
    _ = _ := by simp

theorem main_find_outside_bad_cell {A B : Type*} (S : Finset A) (C : Finset B)
    (label : A → B) (hm : ∀ a ∈ S, label a ∈ C) (bad : A → A → Prop)
    (M : ℕ) (hbad : ∀ a ∈ S, (S.filter (bad a)).card ≤ M)
    (hsize : C.card * M < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, label a = label b ∧ ¬ bad a b := by
  classical
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hc, hcell⟩ := main_largest_cell S C label hn hm
  let T := S.filter (fun a => label a = c)
  have hTl : M < T.card := by
    by_contra! h
    exact (not_le_of_gt hsize) (hcell.trans (Nat.mul_le_mul_left _ h))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have ha' := Finset.mem_filter.mp ha
  have hex : ∃ b ∈ T, ¬ bad a b := by
    by_contra! h
    have hsub : T ⊆ S.filter (bad a) := fun b hb =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, h b hb⟩
    exact (not_le_of_gt hTl) ((Finset.card_le_card hsub).trans (hbad a ha'.1))
  obtain ⟨b, hb, hgood⟩ := hex
  have hb' := Finset.mem_filter.mp hb
  exact ⟨a, ha'.1, b, hb'.1, ha'.2.trans hb'.2.symm, hgood⟩

noncomputable def mainClockPhase {ι : Type*} (period : ι → ℝ)
    (ref : ι) (e : ι → ℤ) (j : ι) : ℝ :=
  period j * (e j : ℝ) - period ref * (e ref : ℝ)

theorem main_clock_phase_sub {ι : Type*} (period : ι → ℝ)
    (ref : ι) (a b : ι → ℤ) (j : ι) :
    mainClockPhase period ref (a - b) j =
      mainClockPhase period ref a j - mainClockPhase period ref b j := by
  simp only [mainClockPhase, Pi.sub_apply, Int.cast_sub]
  ring

theorem main_wide_clock_in_cell {ι A B : Type*} (S : Finset A) (C : Finset B)
    (label : A → B) (clock : A → ι → ℤ) (period : ι → ℝ) (ref : ι)
    (low high length : ℝ) (M : ℕ)
    (hm : ∀ a ∈ S, label a ∈ C)
    (hbad : ∀ a ∈ S, (S.filter (fun b =>
      ∀ j, |mainClockPhase period ref (clock b - clock a) j| < low)).card ≤ M)
    (hsize : C.card * M < S.card)
    (hphase : ∀ a ∈ S, ∀ b ∈ S, label a = label b →
      ∀ j, |mainClockPhase period ref (clock b) j -
        mainClockPhase period ref (clock a) j| ≤ high)
    (hheight : ∀ a ∈ S, ∀ b ∈ S, label a = label b →
      |period ref * ((clock b ref : ℝ) - (clock a ref : ℝ))| ≤ length) :
    ∃ a ∈ S, ∃ b ∈ S, label a = label b ∧
      (∃ j, low ≤ |mainClockPhase period ref (clock b - clock a) j|) ∧
      (∀ j, |mainClockPhase period ref (clock b - clock a) j| ≤ high) ∧
      |period ref * (((clock b - clock a) ref : ℤ) : ℝ)| ≤ length := by
  classical
  obtain ⟨a, ha, b, hb, hab, hgood⟩ := main_find_outside_bad_cell S C label hm _ M hbad hsize
  push Not at hgood
  refine ⟨a, ha, b, hb, hab, hgood, ?_, ?_⟩
  · intro j
    rw [main_clock_phase_sub]
    exact hphase a ha b hb hab j
  · simpa only [Pi.sub_apply, Int.cast_sub] using hheight a ha b hb hab

end Erdos269Proof



end

/- Inlined local module MainQuantileCaps. -/
section



/-! Explicit bins and the genuine nearest-index reference section. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def mainBin (w x : ℝ) : ℤ := ⌊x / w⌋

theorem main_bin_distance (w : ℝ) (hw : 0 < w) (x y : ℝ)
    (h : mainBin w x = mainBin w y) : |x - y| < w := by
  have h' := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hw, div_lt_iff₀ hw, one_mul] at h'
  exact h'

theorem main_bin_mem (w x l r : ℝ) (hw : 0 < w) (hl : l ≤ x) (hr : x ≤ r) :
    mainBin w x ∈ Finset.Icc (mainBin w l) (mainBin w r) :=
  Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hw.le),
    Int.floor_mono (div_le_div_of_nonneg_right hr hw.le)⟩

theorem main_bin_count (w l r : ℝ) (hw : 0 < w) (hlr : l ≤ r) :
    ((Finset.Icc (mainBin w l) (mainBin w r)).card : ℝ) ≤ (r - l) / w + 2 := by
  have hfloor : mainBin w l ≤ mainBin w r :=
    Int.floor_mono (div_le_div_of_nonneg_right hlr hw.le)
  have heq := Int.card_Icc_of_le _ _ (show mainBin w l ≤ mainBin w r + 1 by omega)
  have hcast : ((Finset.Icc (mainBin w l) (mainBin w r)).card : ℝ) =
      (mainBin w r : ℝ) + 1 - mainBin w l := by
    exact_mod_cast heq
  rw [hcast]
  have hl := Int.sub_one_lt_floor (l / w)
  have hr := Int.floor_le (r / w)
  simp only [mainBin]
  rw [sub_div]
  linarith

theorem main_floor_cells {A κ : Type*} [Fintype κ]
    (S : Finset A) (f : κ → A → ℝ) (w l r : κ → ℝ)
    (hw : ∀ j, 0 < w j) (hr : ∀ j, l j ≤ r j)
    (hc : ∀ a ∈ S, ∀ j, l j ≤ f j a ∧ f j a ≤ r j) (hn : S.Nonempty) :
    ∃ T ⊆ S, (S.card : ℝ) ≤
      (∏ j, ((r j - l j) / w j + 2)) * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ j, |f j a - f j b| < w j := by
  classical
  let label (a : A) (j : κ) := mainBin (w j) (f j a)
  let cells := Fintype.piFinset (fun j => Finset.Icc (mainBin (w j) (l j)) (mainBin (w j) (r j)))
  have hlabel (a : A) (ha : a ∈ S) : label a ∈ cells := by
    apply Fintype.mem_piFinset.mpr
    intro j
    exact main_bin_mem _ _ _ _ (hw j) (hc a ha j).1 (hc a ha j).2
  obtain ⟨c, hc', hsize⟩ := main_largest_cell S cells label hn hlabel
  letI : DecidableEq (κ → ℤ) := Classical.decEq _
  let T := S.filter (fun a => label a = c)
  refine ⟨T, fun a ha => (Finset.mem_filter.mp ha).1, ?_, ?_⟩
  · have hreal : (S.card : ℝ) ≤ (cells.card : ℝ) * T.card := by
      have hcast : (S.card : ℝ) ≤ ((cells.card * T.card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsize
      simpa only [Nat.cast_mul] using hcast
    refine hreal.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simp only [cells, Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => main_bin_count _ _ _ (hw j) (hr j))
  · intro a ha b hb j
    have heq := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact main_bin_distance _ (hw j) _ _ (congrFun heq j)

noncomputable def mainNearestClock {ι : Type*} (period : ι → ℝ)
    (ref : ι) (n : ℤ) (j : ι) : ℤ :=
  round ((n : ℝ) * period ref / period j)

theorem main_nearest_clock_ref {ι : Type*} (period : ι → ℝ)
    (ref : ι) (n : ℤ) (hp : 0 < period ref) : mainNearestClock period ref n ref = n := by
  simp [mainNearestClock, ne_of_gt hp]

theorem main_nearest_clock_phase {ι : Type*} (period : ι → ℝ)
    (ref : ι) (n : ℤ) (hp : ∀ j, 0 < period j) (j : ι) :
    |mainClockPhase period ref (mainNearestClock period ref n) j| ≤ period j / 2 := by
  have h := abs_sub_round ((n : ℝ) * period ref / period j)
  have hscale := mul_le_mul_of_nonneg_right h (hp j).le
  have heq : ((n : ℝ) * period ref / period j -
      (mainNearestClock period ref n j : ℝ)) * period j =
        - mainClockPhase period ref (mainNearestClock period ref n) j := by
    unfold mainClockPhase
    rw [main_nearest_clock_ref period ref n (hp ref)]
    field_simp [ne_of_gt (hp j)]
    <;> ring
  have hr : (|(n : ℝ) * period ref / period j - mainNearestClock period ref n j| *
      period j) = |mainClockPhase period ref (mainNearestClock period ref n) j| := by
    calc
      _ = |((n : ℝ) * period ref / period j - mainNearestClock period ref n j) * period j| := by
        rw [abs_mul, abs_of_pos (hp j)]
      _ = _ := by rw [heq, abs_neg]
  change |(n : ℝ) * period ref / period j - mainNearestClock period ref n j| *
    period j ≤ _ at hscale
  rw [hr] at hscale
  linarith

theorem main_same_sign_return {ι : Type*} (period : ι → ℝ)
    (ref : ι) (e : ι → ℤ) (hp : ∀ i, 0 < period i)
    (he : 0 < e ref)
    (hphase : ∀ i, |mainClockPhase period ref e i| < period ref) :
    ∀ i, 0 < e i := by
  intro i
  have h1 : (1 : ℝ) ≤ e ref := by exact_mod_cast (show (1 : ℤ) ≤ e ref by omega)
  have href : period ref ≤ period ref * (e ref : ℝ) := by nlinarith [hp ref]
  have h := (abs_lt.mp (hphase i)).1
  change -period ref < period i * (e i : ℝ) - period ref * (e ref : ℝ) at h
  have hpos : 0 < period i * (e i : ℝ) := by linarith
  have hcast := pos_of_mul_pos_right hpos (hp i).le
  exact_mod_cast hcast

noncomputable def mainCenteredBox {ι : Type*} [Fintype ι] (cap : ι → ℤ) :
    Finset (ι → ℤ) :=
  Fintype.piFinset (fun j => Finset.Icc (-cap j) (cap j))

theorem main_centered_box_mem {ι : Type*} [Fintype ι] (cap : ι → ℤ) (z : ι → ℤ) :
    z ∈ mainCenteredBox cap ↔ ∀ j, |z j| ≤ cap j := by
  simp only [mainCenteredBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem main_prime_slab_rounding {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (i j : ι) (hij : i ≠ j)
    (cap : ι → ℤ) (hcap : ∀ k, 0 ≤ cap k) (N : ℤ)
    (hown : N ≤ cap i)
    (hfree : (N : ℝ) * Real.log (p i) / Real.log (p j) + 1 / 2 ≤ cap j) :
    Finset.Icc (-N) N ⊆ mainProjected (mainCenteredBox cap) (fun z => z i)
      (fun z => |∑ k, (z k : ℝ) * Real.log (p k)|) (Real.log (p j) / 2) := by
  classical
  let wgt (k : ι) := Real.log (p k)
  have hpos (k : ι) : 0 < wgt k := Real.log_pos (by exact_mod_cast (hp k).one_lt)
  intro n hn
  have hnb := Finset.mem_Icc.mp hn
  let x := (n : ℝ) * wgt i / wgt j
  let q := round x
  let v : ι → ℤ := fun k => if k = i then n else 0
  let u : ι → ℤ := fun k => if k = j then q else 0
  let z : ι → ℤ := v - u
  have hqsmall : |x - (q : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hncap : |(n : ℝ)| ≤ (N : ℝ) := by
    exact_mod_cast (abs_le.mpr hnb : |n| ≤ N)
  have hx : |x| ≤ (N : ℝ) * wgt i / wgt j := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_pos (hpos i), abs_of_pos (hpos j)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      hncap (hpos i).le) (hpos j).le
  have hqR : |(q : ℝ)| ≤ cap j := calc
    _ = |(q : ℝ) - x + x| := by rw [sub_add_cancel]
    _ ≤ |(q : ℝ) - x| + |x| := abs_add_le _ _
    _ ≤ (N : ℝ) * wgt i / wgt j + 1 / 2 := by
      rw [abs_sub_comm]
      linarith
    _ ≤ _ := hfree
  have hqcap : |q| ≤ cap j := by exact_mod_cast hqR
  refine main_mem_projected.mpr ⟨z, (main_centered_box_mem _ _).mpr ?_, ?_, ?_⟩
  · intro k
    by_cases hi : k = i
    · subst k
      simpa [z, v, u, hij] using (abs_le.mpr hnb).trans hown
    · by_cases hj : k = j
      · subst k
        simpa [z, v, u, hij.symm] using hqcap
      · simpa [z, v, u, hi, hj] using hcap k
  · simp [z, v, u, hij]
  · have heq : (∑ k, (z k : ℝ) * wgt k) = (n : ℝ) * wgt i - (q : ℝ) * wgt j := by
      change (∑ k, ((v k - u k : ℤ) : ℝ) * wgt k) = _
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      have hv : ∑ k, (v k : ℝ) * wgt k = (n : ℝ) * wgt i := by
        rw [Finset.sum_eq_single i]
        · simp [v]
        · intro k hk hki
          simp [v, hki]
        · simp
      have hu : ∑ k, (u k : ℝ) * wgt k = (q : ℝ) * wgt j := by
        rw [Finset.sum_eq_single j]
        · simp [u]
        · intro k hk hkj
          simp [u, hkj]
        · simp
      rw [hv, hu]
    change |∑ k, (z k : ℝ) * wgt k| ≤ wgt j / 2
    rw [heq]
    have hrewrite : ((n : ℝ) * wgt i - (q : ℝ) * wgt j) = (x - (q : ℝ)) * wgt j := by
      dsimp [x]
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt (hpos j))]
    rw [hrewrite, abs_mul, abs_of_pos (hpos j)]
    linarith [mul_le_mul_of_nonneg_right hqsmall (hpos j).le]

theorem main_prime_quantile_at_rounding_width {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (i j : ι) (hij : i ≠ j) (cap : ι → ℤ) (hcap : ∀ k, 0 ≤ cap k)
    (N : ℤ) (hown : N ≤ cap i)
    (hfree : (N : ℝ) * Real.log (p i) / Real.log (p j) + 1 / 2 ≤ cap j)
    (K : ℕ) (hK : 1 < K) (hsize : K ≤ (Finset.Icc (-N) N).card) :
    ∃ w, 0 < w ∧ w ≤ Real.log (p j) / 2 ∧
      K ≤ (mainProjected (mainCenteredBox cap) (fun z => z i)
        (fun z => |∑ k, (z k : ℝ) * Real.log (p k)|) w).card ∧
      (mainProjected (mainCenteredBox cap) (fun z => z i)
        (fun z => |∑ k, (z k : ℝ) * Real.log (p k)|) w).card ≤ K + 1 ∧
      ∀ t < w, (mainProjected (mainCenteredBox cap) (fun z => z i)
        (fun z => |∑ k, (z k : ℝ) * Real.log (p k)|) t).card < K :=
  main_prime_quantile p hp hinj (mainCenteredBox cap) i hK
    (hsize.trans (Finset.card_le_card (main_prime_slab_rounding p hp i j hij cap hcap N hown hfree)))
end Erdos269Proof







end

/- Inlined local module MainFilterClock. -/
section


/-! Main return selection on the actual section of the reference prime. -/
namespace Erdos269Proof

open scoped Classical Pointwise

theorem main_genuine_wide_return {ι A : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (hp : ∀ j, 0 < period j) (ref : ι)
    (S : Finset ℤ) (C : Finset A) (label : ℤ → A)
    (hl : ∀ n ∈ S, label n ∈ C)
    (L U length low high : ℝ) (ht : ∀ n ∈ S, L ≤ (n : ℝ) * period ref ∧
      (n : ℝ) * period ref ≤ U)
    (hLU : L ≤ U) (hlen : 0 < length) (hhigh : 0 < high) (hlow : 0 < low)
    (M : ℕ) (hbad : ∀ n ∈ S, (S.filter (fun n' =>
      ∀ j, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j| < low)).card ≤ M)
    (hsize : (C.card : ℝ) * ((U - L) / length + 2) *
        (∏ j : {j : ι // j ≠ ref}, (period j / high + 2)) * M < S.card) :
    ∃ n ∈ S, ∃ n' ∈ S, n ≠ n' ∧ label n = label n' ∧
      (∃ j, low ≤ |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j|) ∧
      (∀ j, |mainClockPhase period ref (mainNearestClock period ref n' -
        mainNearestClock period ref n) j| ≤ high) ∧
      |((n' : ℝ) - n) * period ref| ≤ length := by
  classical
  let K := {j : ι // j ≠ ref}
  let P (j : K) : Finset ℤ := Finset.Icc (mainBin high (-(period j / 2)))
    (mainBin high (period j / 2))
  let time := Finset.Icc (mainBin length L) (mainBin length U)
  let cells := (C ×ˢ time) ×ˢ Fintype.piFinset P
  let clk := mainNearestClock period ref
  let col (n : ℤ) := ((label n, mainBin length ((n : ℝ) * period ref)),
    fun j : K => mainBin high (mainClockPhase period ref (clk n) j))
  have hcol (n : ℤ) (hn : n ∈ S) : col n ∈ cells := by
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hl n hn, ?_⟩, ?_⟩
    · exact main_bin_mem _ _ _ _ hlen (ht n hn).1 (ht n hn).2
    · apply Fintype.mem_piFinset.mpr
      intro j
      obtain ⟨hlo, hhi⟩ := abs_le.mp (main_nearest_clock_phase period ref n hp j)
      exact main_bin_mem _ _ _ _ hhigh hlo hhi
  have hP (j : K) : ((P j).card : ℝ) ≤ period j / high + 2 := by
    have h := main_bin_count high (-(period j / 2)) (period j / 2) hhigh (by linarith [hp j])
    change ((P j).card : ℝ) ≤ _
    convert h using 2
    ring
  have hcp : ((Fintype.piFinset P).card : ℝ) ≤ ∏ j : K, (period j / high + 2) := by
    simp only [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hP j)
  have hct : (time.card : ℝ) ≤ (U - L) / length + 2 :=
    main_bin_count length L U hlen hLU
  have hM : cells.card * M < S.card := by
    have hprod : (cells.card : ℝ) * M ≤
        (C.card : ℝ) * ((U - L) / length + 2) *
          (∏ j : K, (period j / high + 2)) * M := by
      simp only [cells, Finset.card_product, Nat.cast_mul]
      have hC0 : 0 ≤ (C.card : ℝ) := Nat.cast_nonneg _
      have hP0 : 0 ≤ ((Fintype.piFinset P).card : ℝ) := Nat.cast_nonneg _
      have ht0 : 0 ≤ (U - L) / length + 2 :=
        (add_nonneg) (div_nonneg (sub_nonneg.mpr hLU) hlen.le) (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hct hC0) hcp hP0 (mul_nonneg hC0 ht0))
        (Nat.cast_nonneg _)
    exact_mod_cast hprod.trans_lt hsize
  have hbad' (n : ℤ) (hn : n ∈ S) :
      (@Finset.filter ℤ (fun n' => ∀ j, |mainClockPhase period ref (clk n' - clk n) j| < low)
        (fun _ => Classical.propDecidable _) S).card ≤ M := by
    rw [Finset.filter_congr_decidable]
    exact hbad n hn
  obtain ⟨n, hn, n', hn', heq, hwide, hnarrow, hshort⟩ :=
    main_wide_clock_in_cell S cells col clk period ref low high length M hcol hbad' hM
      (by
        intro a ha b hb hsame j
        by_cases hj : j = ref
        · subst j
          simp [mainClockPhase, hhigh.le]
        · have e := congrFun (congrArg Prod.snd hsame) ⟨j, hj⟩
          exact (main_bin_distance _ hhigh _ _ e.symm).le)
      (by
        intro a ha b hb hsame
        change |period ref * ((mainNearestClock period ref b ref : ℝ) -
          (mainNearestClock period ref a ref : ℝ))| ≤ length
        rw [main_nearest_clock_ref period ref b (hp ref), main_nearest_clock_ref period ref a (hp ref),
          mul_comm, sub_mul]
        exact (main_bin_distance _ hlen _ _ (congrArg (fun p => p.1.2) hsame).symm).le)
  refine ⟨n, hn, n', hn', ?_, congrArg (fun p => p.1.1) heq, hwide, hnarrow, ?_⟩
  · intro e
    subst n'
    obtain ⟨j, hj⟩ := hwide
    simp [mainClockPhase, clk] at hj
    linarith
  · simpa [clk, Pi.sub_apply, Int.cast_sub, mul_comm (period ref),
      main_nearest_clock_ref period ref n (hp ref),
      main_nearest_clock_ref period ref n' (hp ref)] using hshort

end Erdos269Proof




end

/- Inlined local module OneLogRow. -/
section







/-! Determinants with one logarithmic row and rationally proportional log rows. -/

namespace Erdos269Proof

open Matrix

noncomputable def logRow {ι P : Type*} [Fintype P]
    (logs : P → ℝ) (coefficients : P → ι → ℤ) : ι → ℝ :=
  fun i => ∑ p, (coefficients p i : ℝ) * logs p

noncomputable def oneLogRowMatrix {ι P : Type*} [Fintype P] [DecidableEq ι]
    (rows : Matrix ι ι ℤ) (selected : ι) (logs : P → ℝ) (coefficients : P → ι → ℤ) :
    Matrix ι ι ℝ :=
  (rows.map (Int.castRingHom ℝ)).updateRow selected (logRow logs coefficients)

theorem logRow_eq_sum {ι P : Type*} [Fintype P]
    (logs : P → ℝ) (coefficients : P → ι → ℤ) :
    logRow logs coefficients = ∑ p, logs p • (fun i => (coefficients p i : ℝ)) := by
  funext i
  simp [logRow, mul_comm]

theorem oneLogRowMatrix_det {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
    (rows : Matrix ι ι ℤ) (selected : ι) (logs : P → ℝ) (coefficients : P → ι → ℤ) :
    (oneLogRowMatrix rows selected logs coefficients).det =
      ∑ p, (((rows.updateRow selected (coefficients p)).det : ℤ) : ℝ) * logs p := by
  let rowDet : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun row => ((rows.map (Int.castRingHom ℝ)).updateRow selected row).det
      map_add' := Matrix.det_updateRow_add _ selected
      map_smul' := fun c row => Matrix.det_updateRow_smul _ selected c row }
  have hsum := map_sum rowDet (fun p => logs p • (fun i => (coefficients p i : ℝ))) Finset.univ
  simp only [map_smul, smul_eq_mul] at hsum
  change ((rows.map (Int.castRingHom ℝ)).updateRow selected
      (∑ p, logs p • (fun i => (coefficients p i : ℝ)))).det = _ at hsum
  rw [← logRow_eq_sum] at hsum
  change (oneLogRowMatrix rows selected logs coefficients).det = _ at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro p hp
  have hmap : ((rows.updateRow selected (coefficients p)).map (Int.castRingHom ℝ)) =
      (rows.map (Int.castRingHom ℝ)).updateRow selected (fun i => (coefficients p i : ℝ)) := by
    exact Matrix.map_updateRow _
  have hdet := (Int.castRingHom ℝ).map_det (rows.updateRow selected (coefficients p))
  change (((rows.updateRow selected (coefficients p)).det : ℤ) : ℝ) =
    ((rows.updateRow selected (coefficients p)).map (Int.castRingHom ℝ)).det at hdet
  rw [hmap] at hdet
  change logs p * ((rows.map (Int.castRingHom ℝ)).updateRow selected
    (fun i => (coefficients p i : ℝ))).det = _
  rw [← hdet]
  ring

theorem det_zero_of_proportional_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) (c : ℝ)
    (hrow : A j = c • A i) : A.det = 0 := by
  have hupdate : A.updateRow j (c • A i) = A := by
    rw [← hrow, Matrix.updateRow_eq_self]
  rw [← hupdate, Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero hij, mul_zero]

theorem one_log_coefficient_bound {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (rows : Matrix ι ι ℤ) (selected : ι) (coefficients : P → ι → ℤ)
    {B : ℝ} (hrows : ∀ i j, |(rows i j : ℝ)| ≤ B)
    (hcoeff : ∀ p i, |(coefficients p i : ℝ)| ≤ B) (p : P) :
    |(((rows.updateRow selected (coefficients p)).det : ℤ) : ℝ)| ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
  have hentry : ∀ i j, |((rows.updateRow selected (coefficients p)) i j : ℝ)| ≤ B := by
    intro i j
    by_cases hi : i = selected
    · subst i
      simpa using hcoeff p j
    · rw [Matrix.updateRow_apply, ite_eq_right hi]
      exact hrows i j
  have h := Matrix.det_le (A := (rows.updateRow selected (coefficients p)).map (Int.castRingHom ℝ))
    (abv := AbsoluteValue.abs) hentry
  have hmap := (Int.castRingHom ℝ).map_det (rows.updateRow selected (coefficients p))
  change (((rows.updateRow selected (coefficients p)).det : ℤ) : ℝ) =
    ((rows.updateRow selected (coefficients p)).map (Int.castRingHom ℝ)).det at hmap
  have hbound : |((rows.updateRow selected (coefficients p)).map (Int.castRingHom ℝ)).det| ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
    simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using h
  rwa [← hmap] at hbound

end Erdos269Proof

end

/- Inlined local module SourceGates. -/
section




/-! Exact strict and weak source gates and their thin difference supports. -/

namespace Erdos269Proof

inductive GateBoundary
  | strict
  | weak

def GateBoundary.flip : GateBoundary → GateBoundary
  | .strict => .weak
  | .weak => .strict

theorem GateBoundary.flip_flip (boundary : GateBoundary) : boundary.flip.flip = boundary := by
  cases boundary <;> rfl

def upperCondition : GateBoundary → ℝ → ℝ → Prop
  | .strict, a, x => x < a
  | .weak, a, x => x ≤ a

noncomputable def predicateBit (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

noncomputable def upperGate (boundary : GateBoundary) (a x : ℝ) : ℤ :=
  predicateBit (upperCondition boundary a x)

noncomputable def lowerGate (boundary : GateBoundary) (a x : ℝ) : ℤ :=
  1 - upperGate boundary.flip a x

noncomputable def intervalGate (left right : GateBoundary) (a b x : ℝ) : ℤ :=
  lowerGate left a x * upperGate right b x

theorem upperGate_values (boundary : GateBoundary) (a x : ℝ) :
    upperGate boundary a x = 0 ∨ upperGate boundary a x = 1 := by
  classical
  unfold upperGate predicateBit
  split_ifs <;> simp

theorem lowerGate_values (boundary : GateBoundary) (a x : ℝ) :
    lowerGate boundary a x = 0 ∨ lowerGate boundary a x = 1 := by
  obtain h | h := upperGate_values boundary.flip a x <;> simp [lowerGate, h]

theorem lowerGate_eq (boundary : GateBoundary) (a x : ℝ) :
    lowerGate boundary a x = predicateBit (upperCondition boundary x a) := by
  classical
  cases boundary with
  | strict =>
      by_cases h : a < x
      · have hn : ¬ x ≤ a := not_le.mpr h
        simp [lowerGate, GateBoundary.flip, upperGate, upperCondition, predicateBit, h, hn]
      · have hx : x ≤ a := le_of_not_gt h
        simp [lowerGate, GateBoundary.flip, upperGate, upperCondition, predicateBit, h, hx]
  | weak =>
      by_cases h : a ≤ x
      · have hn : ¬ x < a := not_lt.mpr h
        simp [lowerGate, GateBoundary.flip, upperGate, upperCondition, predicateBit, h, hn]
      · have hx : x < a := lt_of_not_ge h
        simp [lowerGate, GateBoundary.flip, upperGate, upperCondition, predicateBit, h, hx]

theorem intervalGate_eq (left right : GateBoundary) (a b x : ℝ) :
    intervalGate left right a b x =
      predicateBit (upperCondition left x a ∧ upperCondition right b x) := by
  classical
  rw [intervalGate, lowerGate_eq]
  unfold upperGate predicateBit
  by_cases hl : upperCondition left x a <;>
    by_cases hr : upperCondition right b x <;> simp [hl, hr]

theorem lowerGate_eq_upper_neg (boundary : GateBoundary) (a x : ℝ) :
    lowerGate boundary a x = upperGate boundary (-a) (-x) := by
  rw [lowerGate_eq]
  unfold upperGate
  congr 1
  apply propext
  cases boundary <;> simp only [upperCondition] <;> constructor <;> intro h <;> linarith

theorem upperGate_complement (boundary : GateBoundary) (a x : ℝ) :
    1 - upperGate boundary a x = upperGate boundary.flip (-a) (-x) := by
  have h := lowerGate_eq_upper_neg boundary.flip a x
  simpa only [lowerGate, GateBoundary.flip_flip] using h

theorem upperGate_difference_support (boundary : GateBoundary) {a b x : ℝ}
    (hne : upperGate boundary a x ≠ upperGate boundary b x) :
    min a b ≤ x ∧ x ≤ max a b := by
  constructor
  · by_contra hx
    have hx' : x < min a b := lt_of_not_ge hx
    have ha : x < a := hx'.trans_le (min_le_left _ _)
    have hb : x < b := hx'.trans_le (min_le_right _ _)
    cases boundary <;> simp [upperGate, predicateBit, upperCondition, ha, hb, ha.le, hb.le] at hne
  · by_contra hx
    have hx' : max a b < x := lt_of_not_ge hx
    have ha : a < x := (le_max_left _ _).trans_lt hx'
    have hb : b < x := (le_max_right _ _).trans_lt hx'
    cases boundary <;> simp [upperGate, predicateBit, upperCondition, not_lt_of_ge ha.le,
      not_lt_of_ge hb.le, not_le_of_gt ha, not_le_of_gt hb] at hne

theorem between_endpoints_abs_bound {a b x : ℝ}
    (hx : min a b ≤ x ∧ x ≤ max a b) : |x - a| ≤ |b - a| := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith [hx.2]
  · rw [min_eq_right hba, max_eq_left hba] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hba)]
    linarith [hx.1]

theorem upperGate_translate (boundary : GateBoundary) (a x d : ℝ) :
    upperGate boundary a (x + d) = upperGate boundary (a - d) x := by
  classical
  have h : upperCondition boundary a (x + d) ↔ upperCondition boundary (a - d) x := by
    cases boundary <;> simp [upperCondition, lt_sub_iff_add_lt, le_sub_iff_add_le]
  exact ite_cond_congr (propext h)

theorem zeroGate_difference_interval (boundary : GateBoundary) {x y : ℝ}
    (hne : upperGate boundary 0 x ≠ upperGate boundary 0 y) :
    min 0 (x - y) ≤ x ∧ x ≤ max 0 (x - y) := by
  have hshift : upperGate boundary 0 y = upperGate boundary (x - y) x := by
    convert upperGate_translate boundary 0 x (y - x) using 1 <;> congr 1 <;> ring
  rw [hshift] at hne
  exact upperGate_difference_support boundary hne

theorem zeroGate_difference_support (boundary : GateBoundary) {x y : ℝ}
    (hne : upperGate boundary 0 x ≠ upperGate boundary 0 y) :
    |x| ≤ |y - x| := by
  have h := between_endpoints_abs_bound (zeroGate_difference_interval boundary hne)
  simpa only [sub_zero, abs_sub_comm] using h

theorem lowerGate_difference_support (boundary : GateBoundary) {a b x : ℝ}
    (hne : lowerGate boundary a x ≠ lowerGate boundary b x) :
    |x - a| ≤ |b - a| := by
  apply between_endpoints_abs_bound
  apply upperGate_difference_support boundary.flip
  intro h
  exact hne (by simp only [lowerGate, h])

theorem intervalGate_difference (left right : GateBoundary) (a b d x : ℝ) :
    intervalGate left right (a + d) (b + d) x - intervalGate left right a b x =
      (lowerGate left (a + d) x - lowerGate left a x) * upperGate right b x +
      lowerGate left (a + d) x * (upperGate right (b + d) x - upperGate right b x) := by
  unfold intervalGate
  ring

end Erdos269Proof

end

/- Inlined local module SignedSource. -/
section





namespace Erdos269Proof

section Clip

variable {ι G : Type*} [AddCommGroup G]

def alignedClip (B : Set G) (shifts : ι → G) (S : Finset ι)
    (packets : Finset (Finset ι)) : Set G :=
  {z | ∃ T ∈ packets, z - ∑ i ∈ S, shifts i + ∑ i ∈ T, shifts i ∈ B}

theorem original_mem_alignedClip {B : Set G} {shifts : ι → G} {S : Finset ι}
    {packets : Finset (Finset ι)} (hS : S ∈ packets) {z : G} (hz : z ∈ B) :
    z ∈ alignedClip B shifts S packets := by
  refine ⟨S, hS, ?_⟩
  simpa only [sub_add_cancel] using hz

theorem reindexed_alignedClip (B : Set G) (shifts : ι → G) (S : Finset ι)
    (packets : Finset (Finset ι)) (z : G) :
    z + (∑ i ∈ S, shifts i) ∈ alignedClip B shifts S packets ↔
      ∃ T ∈ packets, z + (∑ i ∈ T, shifts i) ∈ B := by
  simp only [alignedClip, Set.mem_ofPred_eq, add_sub_cancel_right]

end Clip

section Product

variable {R : Type*} [CommRing R]

def rowTelescoping : List (R × R) → R
  | [] => 0
  | (a, b) :: rest => (a - b) * (rest.map Prod.snd).prod + a * rowTelescoping rest

theorem product_difference (rows : List (R × R)) :
    (rows.map Prod.fst).prod - (rows.map Prod.snd).prod = rowTelescoping rows := by
  induction rows with
  | nil => simp [rowTelescoping]
  | cons row rest ih =>
    rcases row with ⟨a, b⟩
    simp only [List.map_cons, List.prod_cons, rowTelescoping]
    rw [← ih]
    ring

end Product

end Erdos269Proof

end

/- Inlined local module FiniteSourceClips. -/
section



/-! Finite aligned clips with exact preservation of source-count multiplicities. -/

namespace Erdos269Proof

noncomputable def commonSourceClip {ι G : Type*} [AddCommGroup G]
    (B : Finset G) (shifts : ι → G) (packets : Finset (Finset ι)) : Finset G := by
  classical
  exact packets.biUnion (fun T => B.image (fun z => z - ∑ i ∈ T, shifts i))

noncomputable def finiteAlignedClip {ι G : Type*} [AddCommGroup G]
    (B : Finset G) (shifts : ι → G) (S : Finset ι)
    (packets : Finset (Finset ι)) : Finset G := by
  classical
  exact (commonSourceClip B shifts packets).image (fun z => z + ∑ i ∈ S, shifts i)

theorem mem_finiteAlignedClip {ι G : Type*} [AddCommGroup G]
    (B : Finset G) (shifts : ι → G) (S : Finset ι)
    (packets : Finset (Finset ι)) (z : G) :
    z ∈ finiteAlignedClip B shifts S packets ↔
      z ∈ alignedClip (B : Set G) shifts S packets := by
  classical
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨T, hT, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨T, hT, ?_⟩
    simpa only [add_sub_cancel_right, sub_add_cancel, Finset.mem_coe] using hb
  · rintro ⟨T, hT, hz⟩
    apply Finset.mem_image.mpr
    refine ⟨z - ∑ i ∈ S, shifts i, ?_, by simp⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨T, hT, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨z - ∑ i ∈ S, shifts i + ∑ i ∈ T, shifts i, hz, ?_⟩
    simp

theorem original_subset_finiteAlignedClip {ι G : Type*} [AddCommGroup G]
    (B : Finset G) (shifts : ι → G) {S : Finset ι}
    {packets : Finset (Finset ι)} (hS : S ∈ packets) :
    B ⊆ finiteAlignedClip B shifts S packets := by
  intro z hz
  apply (mem_finiteAlignedClip B shifts S packets z).mpr
  exact original_mem_alignedClip hS hz

theorem finite_sum_reindex_add {G M : Type*} [AddCommGroup G] [DecidableEq G] [AddCommMonoid M]
    (B : Finset G) (shift : G) (f : G → M) :
    (∑ z ∈ B.image (fun z => z + shift), f z) = ∑ z ∈ B, f (z + shift) := by
  classical
  apply Finset.sum_image
  intro a ha b hb hab
  exact add_right_cancel hab

theorem finite_aligned_sum {ι G M : Type*} [AddCommGroup G] [AddCommMonoid M]
    (B : Finset G) (shifts : ι → G) (S : Finset ι)
    (packets : Finset (Finset ι)) (f : G → M) :
    (∑ z ∈ finiteAlignedClip B shifts S packets, f z) =
      ∑ z ∈ commonSourceClip B shifts packets, f (z + ∑ i ∈ S, shifts i) := by
  classical
  exact finite_sum_reindex_add (commonSourceClip B shifts packets) _ f

end Erdos269Proof

end

/- Inlined local module SourcePairing. -/
section




/-! Source reindexing, exact finite differences, and the resulting thin supports. -/

namespace Erdos269Proof

theorem predicateBit_and (p q : Prop) :
    predicateBit p * predicateBit q = predicateBit (p ∧ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [predicateBit, hp, hq]

theorem product_predicateBits (predicates : List Prop) :
    (predicates.map predicateBit).prod = predicateBit (∀ p ∈ predicates, p) := by
  induction predicates with
  | nil => simp [predicateBit]
  | cons p rest ih =>
      rw [List.map_cons, List.prod_cons, ih, predicateBit_and]
      congr 1
      apply propext
      constructor
      · rintro ⟨hp, hrest⟩ q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hrest q hq
      · intro hall
        exact ⟨hall p (by simp), fun q hq => hall q (by simp [hq])⟩

theorem sum_predicateBit_eq_card {G : Type*} [DecidableEq G]
    (points : Finset G) (predicate : G → Prop) [DecidablePred predicate] :
    (∑ z ∈ points, predicateBit (predicate z)) = ((points.filter predicate).card : ℤ) := by
  classical
  induction points using Finset.induction_on with
  | empty => simp
  | @insert a points ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hp : predicate a
      · rw [ite_eq_left hp, Finset.card_insert_of_notMem (by simp [ha])]
        rw [ih]
        simp [predicateBit, hp, add_comm]
      · rw [ite_eq_right hp, ih]
        simp [predicateBit, hp]

theorem finite_source_count_eq_card {G : Type*} [DecidableEq G]
    (points : Finset G) (rows : List (G → Prop))
    [DecidablePred (fun z => ∀ row ∈ rows, row z)] :
    (∑ z ∈ points, (rows.map (fun row => predicateBit (row z))).prod) =
      ((points.filter (fun z => ∀ row ∈ rows, row z)).card : ℤ) := by
  have hproduct (z : G) : (rows.map (fun row => predicateBit (row z))).prod =
      predicateBit (∀ row ∈ rows, row z) := by
    have hforall : (∀ p ∈ rows.map (fun row => row z), p) ↔ ∀ row ∈ rows, row z := by
      constructor
      · intro hall row hrow
        exact hall (row z) (List.mem_map.mpr ⟨row, hrow, rfl⟩)
      · intro hall p hp
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
        exact hall row hrow
    have h := product_predicateBits (rows.map (fun row => row z))
    rw [propext hforall] at h
    simpa only [List.map_map, Function.comp_def] using h
  simp_rw [hproduct]
  exact sum_predicateBit_eq_card points _

noncomputable def sourceRowValue {X κ : Type*}
    (row : (κ → ℝ) →ₗ[ℝ] ℝ) (base : X → ℝ) (own scale : ℝ)
    (x : X) (z : κ → ℤ) (h m : ℤ) : ℝ :=
  row (fun j => (z j : ℝ)) - base x - own * h - scale * m

theorem sourceRow_reindex {X κ : Type*}
    (row : (κ → ℝ) →ₗ[ℝ] ℝ) (base : X → ℝ) (own scale : ℝ)
    (x : X) (z d : κ → ℤ) (h m e : ℤ) :
    sourceRowValue row base own scale x (z + m • d) (h + m * e) m =
      sourceRowValue row base own scale x z h m +
        (m : ℝ) * (row (fun j => (d j : ℝ)) - own * e) := by
  have hcast : (fun j => (((z + m • d) j : ℤ) : ℝ)) =
      (fun j => (z j : ℝ)) + (m : ℝ) • (fun j => (d j : ℝ)) := by
    funext j
    simp
  unfold sourceRowValue
  rw [hcast, map_add, map_smul]
  simp only [smul_eq_mul]
  push_cast
  ring

theorem source_gate_difference_thin {X κ : Type*}
    (boundary : GateBoundary) (row : (κ → ℝ) →ₗ[ℝ] ℝ)
    (base : X → ℝ) (own scale : ℝ) (x : X) (z d : κ → ℤ) (h m e : ℤ)
    {width : ℝ}
    (herror : |(m : ℝ) * (own * e - row (fun j => (d j : ℝ)))| < width)
    (hne : upperGate boundary 0 (sourceRowValue row base own scale x z h m) ≠
      upperGate boundary 0 (sourceRowValue row base own scale x (z + m • d) (h + m * e) m)) :
    |sourceRowValue row base own scale x z h m| < width := by
  have hsupport := zeroGate_difference_support boundary hne
  rw [sourceRow_reindex, add_sub_cancel_left] at hsupport
  have hsign : (m : ℝ) * (row (fun j => (d j : ℝ)) - own * e) =
      -((m : ℝ) * (own * e - row (fun j => (d j : ℝ)))) := by ring
  rw [hsign, abs_neg] at hsupport
  exact hsupport.trans_lt herror

theorem finite_source_product_difference {G : Type*}
    (points : Finset G) (rows : List (G → ℤ × ℤ)) :
    (∑ z ∈ points, (rows.map (fun row => (row z).1)).prod) -
        (∑ z ∈ points, (rows.map (fun row => (row z).2)).prod) =
      ∑ z ∈ points, rowTelescoping (rows.map (fun row => row z)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  simpa only [List.map_map, Function.comp_def] using product_difference (rows.map (fun row => row z))

theorem changed_product_has_changed_row {R : Type*} [CommRing R] (rows : List (R × R))
    (hne : (rows.map Prod.fst).prod ≠ (rows.map Prod.snd).prod) :
    ∃ row ∈ rows, row.1 ≠ row.2 := by
  by_contra h
  have hall : ∀ row ∈ rows, row.1 = row.2 := by
    intro row hrow
    by_contra hn
    exact h ⟨row, hrow, hn⟩
  exact hne (congrArg List.prod (List.map_congr_left hall))

end Erdos269Proof

end

/- Inlined local module IntegerSourceCharts. -/
section







/-! Exact integral charts for fibers of the source quotient. -/

namespace Erdos269Proof

noncomputable def integerKernelProjection {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) : G →ₗ[ℤ] q.ker :=
  (LinearMap.id - sectionMap.comp q).codRestrict q.ker (by
    intro z
    have hs := LinearMap.congr_fun hsection (q z)
    simpa using sub_eq_zero.mpr hs.symm)

theorem integerKernelProjection_coe {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) (z : G) :
    (integerKernelProjection q sectionMap hsection z : G) = z - sectionMap (q z) := rfl

noncomputable def integerKernelSplit {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) : G ≃ₗ[ℤ] H × q.ker where
  toLinearMap := q.prod (integerKernelProjection q sectionMap hsection)
  invFun y := sectionMap y.1 + y.2
  left_inv z := by simp [integerKernelProjection_coe]
  right_inv y := by
    have hs : ∀ v, q (sectionMap v) = v := LinearMap.congr_fun hsection
    apply Prod.ext
    · simp [hs]
    · apply Subtype.ext
      simp [integerKernelProjection_coe, hs]

noncomputable def integerFiberEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) (v : H) :
    {z : G // q z = v} ≃ q.ker where
  toFun z := integerKernelProjection q sectionMap hsection z
  invFun k := ⟨sectionMap v + k, by
    have hs := LinearMap.congr_fun hsection v
    simpa using hs⟩
  left_inv z := by
    apply Subtype.ext
    simp only [integerKernelProjection_coe, z.property]
    abel
  right_inv k := by
    apply Subtype.ext
    have hs : q (sectionMap v) = v := LinearMap.congr_fun hsection v
    simp [integerKernelProjection_coe, hs]

noncomputable def integerFiberCoordinates {G H κ : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype κ]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) (v : H)
    (basis : Module.Basis κ ℤ q.ker) : {z : G // q z = v} ≃ (κ → ℤ) :=
  (integerFiberEquiv q sectionMap hsection v).trans basis.equivFun.toEquiv

theorem integerFiberCoordinates_inverse {G H κ : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype κ]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) (v : H)
    (basis : Module.Basis κ ℤ q.ker) (c : κ → ℤ) :
    ((integerFiberCoordinates q sectionMap hsection v basis).symm c : G) =
      sectionMap v + ∑ j, c j • (basis j : G) := by
  simp [integerFiberCoordinates, integerFiberEquiv, Module.Basis.equivFun_symm_apply]

theorem integer_source_section {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Module.Free ℤ H] (q : G →ₗ[ℤ] H) (hq : Function.Surjective q) :
    ∃ sectionMap : H →ₗ[ℤ] G, q.comp sectionMap = LinearMap.id := by
  exact q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)

theorem integer_kernel_basis_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (hq : Function.Surjective q) :
    ∃ n : ℕ, ∃ _basis : Module.Basis (Fin n) ℤ q.ker,
      n + Fintype.card κ = Fintype.card ι := by
  obtain ⟨sectionMap, hsection⟩ := integer_source_section q hq
  obtain ⟨n, basis⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) q.ker
  let : Module.Free ℤ q.ker := Module.Free.of_basis basis
  let : Module.Finite ℤ q.ker := Module.Finite.of_basis basis
  refine ⟨n, basis, ?_⟩
  have hrank := (integerKernelSplit q sectionMap hsection).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi] at hrank
  have hkernel : Module.finrank ℤ q.ker = n := by
    simpa using Module.finrank_eq_card_basis basis
  simp only [hkernel] at hrank
  omega

theorem integer_kernel_rank_strict {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (q : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (hq : Function.Surjective q) :
    ∃ n < Fintype.card ι, Nonempty (Module.Basis (Fin n) ℤ q.ker) := by
  obtain ⟨n, basis, hrank⟩ := integer_kernel_basis_rank q hq
  have hcard : 0 < Fintype.card κ := Fintype.card_pos
  exact ⟨n, by omega, ⟨basis⟩⟩

theorem finite_integer_fiber_sum {G H κ R : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H] [Fintype κ] [AddCommMonoid R]
    (q : G →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] G)
    (hsection : q.comp sectionMap = LinearMap.id) (v : H)
    (basis : Module.Basis κ ℤ q.ker) (points : Finset G) (f : G → R) :
    (∑ z ∈ points with q z = v, f z) =
      ∑ c ∈ (points.subtype (fun z => q z = v)).map
        (integerFiberCoordinates q sectionMap hsection v basis).toEmbedding,
        f (sectionMap v + ∑ j, c j • (basis j : G)) := by
  classical
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z hz
  have hinv := integerFiberCoordinates_inverse q sectionMap hsection v basis
    (integerFiberCoordinates q sectionMap hsection v basis z)
  rw [Equiv.symm_apply_apply] at hinv
  exact congrArg f hinv

theorem integer_fiber_row_substitution {ι κ τ : Type*} [Fintype κ]
    (q : (ι → ℤ) →ₗ[ℤ] (τ → ℤ)) (sectionMap : (τ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hsection : q.comp sectionMap = LinearMap.id) (v : τ → ℤ)
    (basis : Module.Basis κ ℤ q.ker) (row : (ι → ℝ) →ₗ[ℝ] ℝ) (c : κ → ℤ) :
    row (fun i => (((integerFiberCoordinates q sectionMap hsection v basis).symm c :
      ι → ℤ) i : ℝ)) = row (fun i => (sectionMap v i : ℝ)) +
        ∑ j, (c j : ℝ) * row (fun i => ((basis j : ι → ℤ) i : ℝ)) := by
  rw [integerFiberCoordinates_inverse]
  have hcast : (fun i => ((sectionMap v + ∑ j, c j • (basis j : ι → ℤ)) i : ℝ)) =
      (fun i => (sectionMap v i : ℝ)) +
        ∑ j, (c j : ℝ) • (fun i => ((basis j : ι → ℤ) i : ℝ)) := by
    funext i
    simp
  rw [hcast, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

end Erdos269Proof

end

/- Inlined local module SourceChartRows. -/
section


/-! Pulling every raw row through an exact integral source chart. -/

namespace Erdos269Proof

noncomputable def integerVectorCast (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun z i := (z i : ℝ)
  map_add' z w := by ext i; simp
  map_smul' c z := by ext i; simp

theorem integerVectorCast_apply {ι : Type*} (z : ι → ℤ) :
    integerVectorCast ι z = fun i => (z i : ℝ) := rfl

noncomputable def sourceKernelRow {ι κ H : Type*} [AddCommGroup H] [Fintype κ]
    {q : (ι → ℤ) →ₗ[ℤ] H} (basis : Module.Basis κ ℤ q.ker)
    (row : (ι → ℝ) →ₗ[ℝ] ℝ) : (κ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, row (integerVectorCast ι (basis j : ι → ℤ)) • LinearMap.proj j

theorem sourceKernelRow_apply {ι κ H : Type*} [AddCommGroup H] [Fintype κ]
    {q : (ι → ℤ) →ₗ[ℤ] H} (basis : Module.Basis κ ℤ q.ker)
    (row : (ι → ℝ) →ₗ[ℝ] ℝ) (c : κ → ℝ) :
    sourceKernelRow basis row c =
      ∑ j, c j * row (integerVectorCast ι (basis j : ι → ℤ)) := by
  simp [sourceKernelRow, mul_comm]

theorem source_chart_row_value {ι κ H X : Type*} [AddCommGroup H] [Fintype κ]
    (q : (ι → ℤ) →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] (ι → ℤ))
    (basis : Module.Basis κ ℤ q.ker) (row : (ι → ℝ) →ₗ[ℝ] ℝ)
    (base : X → ℝ) (own scale : ℝ) (parameterBase : X → H) (parameterOwn parameterScale : H)
    (x : X) (c : κ → ℤ) (h m : ℤ) :
    sourceRowValue row base own scale x
      (sectionMap (parameterBase x + h • parameterOwn + m • parameterScale) +
        ∑ j, c j • (basis j : ι → ℤ)) h m =
      sourceRowValue (sourceKernelRow basis row)
        (fun y => base y - row (integerVectorCast ι (sectionMap (parameterBase y))))
        (own - row (integerVectorCast ι (sectionMap parameterOwn)))
        (scale - row (integerVectorCast ι (sectionMap parameterScale))) x c h m := by
  let f : (ι → ℤ) →ₗ[ℤ] ℝ := (row.restrictScalars ℤ).comp (integerVectorCast ι)
  have hf (z : ι → ℤ) : f z = row (fun i => (z i : ℝ)) := rfl
  have hvalue : f (sectionMap (parameterBase x + h • parameterOwn + m • parameterScale) +
      ∑ j, c j • (basis j : ι → ℤ)) =
      f (sectionMap (parameterBase x)) + (h : ℝ) * f (sectionMap parameterOwn) +
        (m : ℝ) * f (sectionMap parameterScale) +
          ∑ j, (c j : ℝ) * f (basis j : ι → ℤ) := by
    simp only [map_add, map_sum, map_zsmul]
    simp only [zsmul_eq_mul]
  simp only [sourceRowValue, sourceKernelRow_apply]
  rw [← hf, hvalue]
  simp only [hf, integerVectorCast_apply]
  ring

theorem source_chart_gate_count {ι κ H X ρ : Type*}
    [AddCommGroup H] [DecidableEq H] [Fintype κ]
    (q : (ι → ℤ) →ₗ[ℤ] H) (sectionMap : H →ₗ[ℤ] (ι → ℤ))
    (hsection : q.comp sectionMap = LinearMap.id) (basis : Module.Basis κ ℤ q.ker)
    (points : Finset (ι → ℤ)) (labels : List ρ) (boundary : ρ → GateBoundary)
    (rows : ρ → (ι → ℝ) →ₗ[ℝ] ℝ) (base : ρ → X → ℝ) (own scale : ρ → ℝ)
    (parameterBase : X → H) (parameterOwn parameterScale : H) (x : X) (h m : ℤ) :
    (∑ z ∈ points with q z = parameterBase x + h • parameterOwn + m • parameterScale,
      (labels.map (fun a => upperGate (boundary a) 0
        (sourceRowValue (rows a) (base a) (own a) (scale a) x z h m))).prod) =
    ∑ c ∈ (points.subtype (fun z => q z = parameterBase x + h • parameterOwn + m • parameterScale)).map
        (integerFiberCoordinates q sectionMap hsection
          (parameterBase x + h • parameterOwn + m • parameterScale) basis).toEmbedding,
      (labels.map (fun a => upperGate (boundary a) 0
        (sourceRowValue (sourceKernelRow basis (rows a))
          (fun y => base a y - rows a (integerVectorCast ι (sectionMap (parameterBase y))))
          (own a - rows a (integerVectorCast ι (sectionMap parameterOwn)))
          (scale a - rows a (integerVectorCast ι (sectionMap parameterScale))) x c h m))).prod := by
  have heq := finite_integer_fiber_sum q sectionMap hsection
    (parameterBase x + h • parameterOwn + m • parameterScale) basis points
    (fun z => (labels.map (fun a => upperGate (boundary a) 0
      (sourceRowValue (rows a) (base a) (own a) (scale a) x z h m))).prod)
  simpa only [source_chart_row_value] using heq

end Erdos269Proof

end

/- Inlined local module LogRowPullback. -/
section



/-! Integral source substitutions preserve the single logarithmic normal direction. -/

namespace Erdos269Proof

theorem logRow_integer_pullback {ι P : Type*} [Fintype ι] [Fintype P]
    (logs : P → ℝ) (coefficients : P → ι → ℤ) (v : ι → ℤ) :
    (∑ i, logRow logs coefficients i * (v i : ℝ)) =
      ∑ p, ((∑ i, coefficients p i * v i : ℤ) : ℝ) * logs p := by
  simp only [logRow, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro i hi
  ring

noncomputable def logSourceFunctional {ι P : Type*} [Fintype ι] [Fintype P]
    (logs : P → ℝ) (coefficients : P → ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, logRow logs coefficients i • LinearMap.proj i

theorem logSourceFunctional_apply {ι P : Type*} [Fintype ι] [Fintype P]
    (logs : P → ℝ) (coefficients : P → ι → ℤ) (v : ι → ℝ) :
    logSourceFunctional logs coefficients v = ∑ i, logRow logs coefficients i * v i := by
  simp [logSourceFunctional]

theorem sourceKernelRow_log_functional {ι κ H P : Type*}
    [Fintype ι] [Fintype κ] [Fintype P] [AddCommGroup H]
    {q : (ι → ℤ) →ₗ[ℤ] H} (basis : Module.Basis κ ℤ q.ker)
    (logs : P → ℝ) (coefficients : P → ι → ℤ) :
    sourceKernelRow basis (logSourceFunctional logs coefficients) =
      logSourceFunctional logs (fun p j => ∑ i, coefficients p i * (basis j : ι → ℤ) i) := by
  ext v
  rw [sourceKernelRow_apply, logSourceFunctional_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [logSourceFunctional_apply, integerVectorCast_apply]
  rw [logRow_integer_pullback]
  simp only [logRow]
  ring

theorem integer_log_coefficients_pullback_bound {ι κ P : Type*} [Fintype ι]
    (coefficients : P → ι → ℤ) (vectors : κ → ι → ℤ) {A B : ℝ}
    (hcoeff : ∀ p i, |(coefficients p i : ℝ)| ≤ A)
    (hvectors : ∀ j i, |(vectors j i : ℝ)| ≤ B) (p : P) (j : κ) :
    |((∑ i, coefficients p i * vectors j i : ℤ) : ℝ)| ≤
      Fintype.card ι * A * B := by
  push_cast
  calc
    _ ≤ ∑ i, |(coefficients p i : ℝ) * vectors j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, A * B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hcoeff p i) (hvectors j i) (abs_nonneg _)
        ((abs_nonneg _).trans (hcoeff p i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos269Proof

end

/- Inlined local module SourceCramerHeight. -/
section






/-! Uniform coordinate heights for the active linear systems of a source chart. -/

namespace Erdos269Proof

open Matrix

theorem source_cramer_coordinate_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b x : ι → ℝ) (hsolve : A *ᵥ x = b)
    {B δ : ℝ} (hδ : 0 < δ) (hdet : δ ≤ |A.det|)
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B) (i : ι) :
    |x i| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι / δ := by
  have hcramer : Matrix.cramer A b = A.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hsolve, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hentry : ∀ j k, |(A.updateCol i b) j k| ≤ B := by
    intro j k
    by_cases hk : k = i
    · simp [Matrix.updateCol, hk, hb]
    · simpa [Matrix.updateCol, hk] using hA j k
  have hbound : |Matrix.cramer A b i| ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
    rw [Matrix.cramer_apply]
    simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using
      (Matrix.det_le (A := A.updateCol i b) (abv := AbsoluteValue.abs) hentry)
  have heq := congrFun hcramer i
  simp only [Pi.smul_apply, smul_eq_mul] at heq
  have hmul : |A.det| * |x i| ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
    rw [← abs_mul, ← heq]
    exact hbound
  apply (le_div_iff₀ hδ).mpr
  calc
    |x i| * δ ≤ |x i| * |A.det| := mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hmul

theorem source_cramer_power_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b x : ι → ℝ) (hsolve : A *ᵥ x = b)
    {Y H D : ℝ} (hY : 0 < Y) (hdet : Y ^ (-D) ≤ |A.det|)
    (hA : ∀ i j, |A i j| ≤ Y ^ H) (hb : ∀ i, |b i| ≤ Y ^ H) (i : ι) :
    |x i| ≤ (Nat.factorial (Fintype.card ι) : ℝ) *
      Y ^ (H * Fintype.card ι + D) := by
  have hbound := source_cramer_coordinate_bound A b x hsolve
    (Real.rpow_pos_of_pos hY (-D)) hdet hA hb i
  have heq : (Y ^ H) ^ Fintype.card ι / Y ^ (-D) = Y ^ (H * Fintype.card ι + D) := by
    rw [← Real.rpow_mul_natCast hY.le, div_eq_mul_inv, ← Real.rpow_neg hY.le, neg_neg,
      ← Real.rpow_add hY]
  calc
    |x i| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * (Y ^ H) ^ Fintype.card ι / Y ^ (-D) := hbound
    _ = _ := by rw [mul_div_assoc, heq]

theorem eventually_uniform_source_cramer_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ H D : ℝ,
      ∀ (A : Matrix ι ι ℝ) (b x : ι → ℝ), A *ᵥ x = b →
        Y ^ (-D) ≤ |A.det| → (∀ i j, |A i j| ≤ Y ^ H) → (∀ i, |b i| ≤ Y ^ H) →
        ∀ i, |x i| ≤ Y ^ (H * Fintype.card ι + D + ε) := by
  have hfactorial : ∀ᶠ Y : ℝ in Filter.atTop,
      (Nat.factorial (Fintype.card ι) : ℝ) ≤ Y ^ ε :=
    (tendsto_rpow_atTop hε).eventually
      (Filter.eventually_ge_atTop (Nat.factorial (Fintype.card ι) : ℝ))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hfactorial] with Y hY hfactor
  intro H D A b x hsolve hdet hA hb i
  calc
    |x i| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * Y ^ (H * Fintype.card ι + D) :=
      source_cramer_power_bound A b x hsolve hY hdet hA hb i
    _ ≤ Y ^ ε * Y ^ (H * Fintype.card ι + D) :=
      mul_le_mul_of_nonneg_right hfactor (Real.rpow_pos_of_pos hY _).le
    _ = _ := by rw [← Real.rpow_add hY]; congr 1; ring

end Erdos269Proof

end

/- Inlined local module IntegerMatrixGram. -/
section





/-! Integral Gram systems for bounded sections of source quotients. -/

namespace Erdos269Proof

open Matrix

theorem integer_surjection_gram_det_ne_zero {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℤ) (hsurjective : Function.Surjective A.mulVec) :
    (A * Aᵀ).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hkernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A * Aᵀ)).mpr hdet
  have htranspose : Aᵀ *ᵥ v = 0 := by
    apply dotProduct_self_eq_zero.mp
    calc
      (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) = (v ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ v) :=
        congrArg (fun w => w ⬝ᵥ (Aᵀ *ᵥ v)) (Matrix.mulVec_transpose A v)
      _ = v ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v A (Aᵀ *ᵥ v)).symm
      _ = 0 := by rw [Matrix.mulVec_mulVec, hkernel, dotProduct_zero]
  obtain ⟨z, hz⟩ := hsurjective v
  apply hv
  apply dotProduct_self_eq_zero.mp
  calc
    v ⬝ᵥ v = v ⬝ᵥ (A *ᵥ z) := by rw [hz]
    _ = (v ᵥ* A) ⬝ᵥ z := Matrix.dotProduct_mulVec v A z
    _ = 0 := by rw [← Matrix.mulVec_transpose, htranspose, zero_dotProduct]

theorem integer_gram_entry_bound {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℤ) {B : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ B) (i j : κ) :
    |((A * Aᵀ) i j : ℝ)| ≤ Fintype.card ι * B ^ 2 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, mul_assoc] using
    integer_log_coefficients_pullback_bound A A hA hA i j

theorem integer_matrix_det_cast {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) :
    (A.det : ℝ) = (A.map (Int.castRingHom ℝ)).det := by
  exact (Int.castRingHom ℝ).map_det A

theorem integer_matrix_det_abs_lower {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) (hdet : A.det ≠ 0) :
    (1 : ℝ) ≤ |(A.map (Int.castRingHom ℝ)).det| := by
  rw [← integer_matrix_det_cast]
  have hpositive : (0 : ℤ) < |A.det| := abs_pos.mpr hdet
  exact_mod_cast (show (1 : ℤ) ≤ |A.det| by omega)

theorem integer_matrix_det_abs_upper {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) {B : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    |(A.det : ℝ)| ≤ (Nat.factorial (Fintype.card κ) : ℝ) * B ^ Fintype.card κ := by
  rw [integer_matrix_det_cast]
  simpa only [AbsoluteValue.abs_apply, nsmul_eq_mul] using
    (Matrix.det_le (A := A.map (Int.castRingHom ℝ)) (abv := AbsoluteValue.abs) hA)

end Erdos269Proof

end

/- Inlined local module IntegerMatrixCoordinates. -/
section


/-! Bounds for coordinates in an arbitrary integral lattice basis. -/

namespace Erdos269Proof

open Matrix

theorem integer_injection_gram_det_ne_zero {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℤ) (hinjective : Function.Injective A.mulVec) :
    (Aᵀ * A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hkernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Aᵀ * A)).mpr hdet
  have hzero : A *ᵥ v = 0 := by
    apply dotProduct_self_eq_zero.mp
    calc
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by
        rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec v Aᵀ (A *ᵥ v)).symm
      _ = 0 := by rw [Matrix.mulVec_mulVec, hkernel, dotProduct_zero]
  exact hv (hinjective (hzero.trans (Matrix.mulVec_zero A).symm))

theorem integer_matrix_coordinate_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) (b x : κ → ℤ) (hsolve : A *ᵥ x = b) (hdet : A.det ≠ 0)
    {H : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (hb : ∀ i, |(b i : ℝ)| ≤ H) (i : κ) :
    |(x i : ℝ)| ≤ (Nat.factorial (Fintype.card κ) : ℝ) * H ^ Fintype.card κ := by
  have hreal : (A.map (Int.castRingHom ℝ)) *ᵥ (fun j => (x j : ℝ)) =
      fun j => (b j : ℝ) := by
    funext j
    change (A.map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ x)) j = _
    rw [← (Int.castRingHom ℝ).map_mulVec]
    exact congrArg (fun z : ℤ => (z : ℝ)) (congrFun hsolve j)
  simpa only [div_one] using source_cramer_coordinate_bound
    (A.map (Int.castRingHom ℝ)) (fun j => (b j : ℝ)) (fun j => (x j : ℝ)) hreal
    (by norm_num : (0 : ℝ) < 1) (integer_matrix_det_abs_lower A hdet) hA hb i

noncomputable def integerBasisMatrix {m k : ℕ} {H : Submodule ℤ (Fin m → ℤ)}
    (basis : Module.Basis (Fin k) ℤ H) : Matrix (Fin m) (Fin k) ℤ :=
  fun i j => (basis j : Fin m → ℤ) i

theorem integerBasisMatrix_mulVec {m k : ℕ} {H : Submodule ℤ (Fin m → ℤ)}
    (basis : Module.Basis (Fin k) ℤ H) (c : Fin k → ℤ) :
    integerBasisMatrix basis *ᵥ c = (basis.equivFun.symm c : Fin m → ℤ) := by
  funext i
  simp [integerBasisMatrix, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]

theorem integerBasisMatrix_injective {m k : ℕ} {H : Submodule ℤ (Fin m → ℤ)}
    (basis : Module.Basis (Fin k) ℤ H) :
    Function.Injective (integerBasisMatrix basis).mulVec := by
  intro c d h
  apply basis.equivFun.symm.injective
  apply Subtype.ext
  simpa only [integerBasisMatrix_mulVec] using h

theorem integerBasisMatrix_coordinates {m k : ℕ} {H : Submodule ℤ (Fin m → ℤ)}
    (basis : Module.Basis (Fin k) ℤ H) (y : H) :
    integerBasisMatrix basis *ᵥ basis.equivFun y = (y : Fin m → ℤ) := by
  rw [integerBasisMatrix_mulVec, LinearEquiv.symm_apply_apply]

theorem integer_basis_coordinate_bound {m k : ℕ} {H : Submodule ℤ (Fin m → ℤ)}
    (basis : Module.Basis (Fin k) ℤ H) (y : H) {K Y : ℝ}
    (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hbasis : ∀ j i, |((basis j : Fin m → ℤ) i : ℝ)| ≤ K)
    (hy : ∀ i, |((y : Fin m → ℤ) i : ℝ)| ≤ Y) (j : Fin k) :
    |(basis.equivFun y j : ℝ)| ≤ (Nat.factorial k : ℝ) *
      ((m : ℝ) * K ^ 2 + m * K * Y) ^ k := by
  let A := integerBasisMatrix basis
  let gram := Aᵀ * A
  have hentry : ∀ i j, |(A i j : ℝ)| ≤ K := fun i j => hbasis j i
  have hgram : ∀ i j, |(gram i j : ℝ)| ≤ (m : ℝ) * K ^ 2 := by
    intro i j
    simpa only [Matrix.transpose_transpose, Fintype.card_fin] using
      integer_gram_entry_bound Aᵀ (fun i j => hentry j i) i j
  have hrhs : ∀ i, |((Aᵀ *ᵥ (y : Fin m → ℤ)) i : ℝ)| ≤ (m : ℝ) * K * Y := by
    intro i
    simpa only [Matrix.mulVec, dotProduct, Fintype.card_fin] using
      integer_log_coefficients_pullback_bound Aᵀ (fun _ : Unit => (y : Fin m → ℤ))
        (fun i j => hentry j i) (fun _ i => hy i) i ()
  have hsolve : gram *ᵥ basis.equivFun y = Aᵀ *ᵥ (y : Fin m → ℤ) := by
    change (Aᵀ * A) *ᵥ basis.equivFun y = _
    rw [← Matrix.mulVec_mulVec]
    rw [show A *ᵥ basis.equivFun y = (y : Fin m → ℤ) from integerBasisMatrix_coordinates basis y]
  have hg0 : 0 ≤ (m : ℝ) * K ^ 2 := by positivity
  have hy0 : 0 ≤ (m : ℝ) * K * Y := by positivity
  have h := integer_matrix_coordinate_bound gram (Aᵀ *ᵥ (y : Fin m → ℤ))
    (basis.equivFun y) hsolve (integer_injection_gram_det_ne_zero A (integerBasisMatrix_injective basis))
    (fun i j => (hgram i j).trans (le_add_of_nonneg_right hy0))
    (fun i => (hrhs i).trans (le_add_of_nonneg_left hg0)) j
  simpa only [Fintype.card_fin] using h

end Erdos269Proof

end

/- Inlined local module BoundedIndexBasis. -/
section




/-! Bounded bases for sublattices containing a fixed multiple of the integer grid. -/

namespace Erdos269Proof

noncomputable def integerTailEmbedding (n : ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun v := Fin.cons 0 v
  map_add' u v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem integerTailEmbedding_injective (n : ℕ) :
    Function.Injective (integerTailEmbedding n) := by
  intro u v h
  funext j
  exact congrFun h j.succ

theorem bounded_principal_head_lift {n : ℕ}
    (H : Submodule ℤ (Fin (n + 1) → ℤ)) {D : ℤ} (hD : 0 < D)
    (hfull : ∀ z : Fin (n + 1) → ℤ, D • z ∈ H) :
    ∃ v : H, (v : Fin (n + 1) → ℤ) 0 ≠ 0 ∧
      (∀ i, |(v : Fin (n + 1) → ℤ) i| ≤ D) ∧
      ∀ z : H, (v : Fin (n + 1) → ℤ) 0 ∣ (z : Fin (n + 1) → ℤ) 0 := by
  let head : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 0
  let image : Ideal ℤ := H.map head
  let generator := Submodule.IsPrincipal.generator image
  have hDmem : D ∈ image := by
    refine Submodule.mem_map.mpr ⟨D • Pi.basisFun ℤ (Fin (n + 1)) 0, hfull _, ?_⟩
    simp [head, Pi.basisFun_apply]
  have hdivides : generator ∣ D := (Submodule.IsPrincipal.mem_iff_generator_dvd image).mp hDmem
  have hnonzero : generator ≠ 0 := by
    intro hzero
    have : D = 0 := by simpa only [hzero, zero_dvd_iff] using hdivides
    omega
  have hgeneratorBound : |generator| ≤ D := by
    have h := Int.natAbs_le_of_dvd_ne_zero hdivides hD.ne'
    have hcast : (generator.natAbs : ℤ) ≤ (D.natAbs : ℤ) := by exact_mod_cast h
    simpa only [Int.natCast_natAbs, abs_of_pos hD] using hcast
  obtain ⟨z, hz, hhead⟩ := Submodule.mem_map.mp (Submodule.IsPrincipal.generator_mem image)
  change z 0 = generator at hhead
  let correction : Fin (n + 1) → ℤ := Fin.cons 0 (fun j => z j.succ / D)
  let reduced := z - D • correction
  have hreduced : reduced ∈ H := H.sub_mem hz (hfull correction)
  have hzero : reduced 0 = generator := by
    simpa [reduced, correction] using hhead
  have htail (j : Fin n) : reduced j.succ = z j.succ % D := by
    change z j.succ - D * (z j.succ / D) = z j.succ % D
    have h := Int.emod_add_mul_ediv (z j.succ) D
    linarith
  refine ⟨⟨reduced, hreduced⟩, ?_, ?_, ?_⟩
  · change reduced 0 ≠ 0
    rw [hzero]
    exact hnonzero
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hzero] using hgeneratorBound
    · change |reduced j.succ| ≤ D
      rw [htail, abs_of_nonneg (Int.emod_nonneg _ hD.ne')]
      simpa only [Int.natCast_natAbs, abs_of_pos hD] using (Int.emod_lt (z j.succ) hD.ne').le
  · intro x
    change reduced 0 ∣ (x : Fin (n + 1) → ℤ) 0
    rw [hzero]
    exact Submodule.IsPrincipal.generator_map_dvd_of_mem head x.property

end Erdos269Proof

end

/- Inlined local module CoordinateBasisExtension. -/
section


/-! Exact basis extension along one integer coordinate. -/

namespace Erdos269Proof

noncomputable def integerTailLift {n : ℕ} (H : Submodule ℤ (Fin (n + 1) → ℤ)) :
    H.comap (integerTailEmbedding n) →ₗ[ℤ] H :=
  ((integerTailEmbedding n).comp (H.comap (integerTailEmbedding n)).subtype).codRestrict H
    (fun z => z.property)

theorem integerTailLift_injective {n : ℕ} (H : Submodule ℤ (Fin (n + 1) → ℤ)) :
    Function.Injective (integerTailLift H) := by
  intro x y h
  apply Subtype.ext
  exact integerTailEmbedding_injective n (congrArg (fun z : H => z.val) h)

theorem integer_zero_head_basis {n k : ℕ}
    (H : Submodule ℤ (Fin (n + 1) → ℤ))
    (hhead : ∀ z : H, (z : Fin (n + 1) → ℤ) 0 = 0)
    (basis : Module.Basis (Fin k) ℤ (H.comap (integerTailEmbedding n))) :
    ∃ extended : Module.Basis (Fin k) ℤ H,
      ∀ i, extended i = integerTailLift H (basis i) := by
  have hsurjective : Function.Surjective (integerTailLift H) := by
    intro z
    let tail : Fin n → ℤ := fun i => (z : Fin (n + 1) → ℤ) i.succ
    have heq : integerTailEmbedding n tail = (z : Fin (n + 1) → ℤ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hhead z).symm
      · rfl
    have hmember : tail ∈ H.comap (integerTailEmbedding n) := by
      change integerTailEmbedding n tail ∈ H
      rw [heq]
      exact z.property
    exact ⟨⟨tail, hmember⟩, Subtype.ext heq⟩
  let equiv := LinearEquiv.ofBijective (integerTailLift H)
    ⟨integerTailLift_injective H, hsurjective⟩
  exact ⟨basis.map equiv, fun i => basis.map_apply equiv i⟩

theorem integer_nonzero_head_basis {n k : ℕ}
    (H : Submodule ℤ (Fin (n + 1) → ℤ)) (v : H)
    (hv : (v : Fin (n + 1) → ℤ) 0 ≠ 0)
    (hdivides : ∀ z : H, (v : Fin (n + 1) → ℤ) 0 ∣ (z : Fin (n + 1) → ℤ) 0)
    (basis : Module.Basis (Fin k) ℤ (H.comap (integerTailEmbedding n))) :
    ∃ extended : Module.Basis (Fin (k + 1)) ℤ H,
      extended 0 = v ∧ ∀ i, extended i.succ = integerTailLift H (basis i) := by
  let lift := integerTailLift H
  let tailVectors : Fin k → H := fun i => lift (basis i)
  have htailIndependent : LinearIndependent ℤ tailVectors :=
    basis.linearIndependent.map' lift (LinearMap.ker_eq_bot.mpr (integerTailLift_injective H))
  let head : H →ₗ[ℤ] ℤ := (LinearMap.proj 0).comp H.subtype
  have htailZero : Submodule.span ℤ (Set.range tailVectors) ≤ head.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rfl
  have hindependent : LinearIndependent ℤ (Fin.cons v tailVectors) := by
    apply LinearIndependent.finCons' v tailVectors htailIndependent
    intro c y hy heq
    have hyZero : head y = 0 := htailZero hy
    have hhead := congrArg head heq
    simp only [map_add, map_smul, map_zero, hyZero, add_zero, smul_eq_mul] at hhead
    exact (mul_eq_zero.mp hhead).resolve_right hv
  have htailSpan : Submodule.span ℤ (Set.range tailVectors) = lift.range := by
    calc
      Submodule.span ℤ (Set.range tailVectors) =
          Submodule.map lift (Submodule.span ℤ (Set.range basis)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      _ = lift.range := by rw [basis.span_eq, Submodule.map_top]
  let span := Submodule.span ℤ (Set.range (Fin.cons v tailVectors))
  have htailLe : Submodule.span ℤ (Set.range tailVectors) ≤ span := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, rfl⟩
  have hvSpan : v ∈ span := Submodule.subset_span ⟨0, rfl⟩
  have hspan : ⊤ ≤ span := by
    intro z hz
    obtain ⟨c, hc⟩ := hdivides z
    let remainder : H := z - c • v
    have hheadZero : (remainder : Fin (n + 1) → ℤ) 0 = 0 := by
      change (z : Fin (n + 1) → ℤ) 0 - c * (v : Fin (n + 1) → ℤ) 0 = 0
      rw [hc]
      ring
    let tail : Fin n → ℤ := fun i => (remainder : Fin (n + 1) → ℤ) i.succ
    have hembed : integerTailEmbedding n tail = (remainder : Fin (n + 1) → ℤ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hheadZero.symm
      · rfl
    have htailMember : tail ∈ H.comap (integerTailEmbedding n) := by
      change integerTailEmbedding n tail ∈ H
      rw [hembed]
      exact remainder.property
    have hlift : lift ⟨tail, htailMember⟩ = remainder := Subtype.ext hembed
    have hremainder : remainder ∈ Submodule.span ℤ (Set.range tailVectors) := by
      rw [htailSpan]
      exact ⟨⟨tail, htailMember⟩, hlift⟩
    have hsum := span.add_mem (span.smul_mem c hvSpan) (htailLe hremainder)
    have heq : c • v + remainder = z := by dsimp [remainder]; abel
    rwa [heq] at hsum
  refine ⟨Module.Basis.mk hindependent hspan, ?_, ?_⟩
  · exact Module.Basis.mk_apply _ _ 0
  · intro i
    exact Module.Basis.mk_apply _ _ i.succ

end Erdos269Proof

end

/- Inlined local module BoundedIntegerSection. -/
section





/-! Bounded representatives for a primitive integer source row. -/

namespace Erdos269Proof

theorem bounded_integer_row_representative {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a z : κ → ℤ) (j : κ) (hj : a j ≠ 0) {B : ℤ}
    (ha : ∀ i, |a i| ≤ B) :
    ∃ w : κ → ℤ, (∑ i, a i * w i) = ∑ i, a i * z i ∧
      ∀ i, |w i| ≤ |∑ l, a l * z l| + Fintype.card κ * B := by
  let residue : κ → ℤ := fun i => z i % a j
  let correction : ℤ := ∑ i, a i * (z i / a j)
  let w : κ → ℤ := fun i => residue i + if i = j then correction else 0
  let value : ℤ := ∑ i, a i * z i
  have hB : 0 ≤ B := (abs_nonneg (a j)).trans (ha j)
  have hA : 0 < |a j| := abs_pos.mpr hj
  have hA1 : 1 ≤ |a j| := by omega
  have hresidue : ∀ i, |residue i| < |a j| := by
    intro i
    have hn : 0 ≤ residue i := Int.emod_nonneg _ hj
    rw [abs_of_nonneg hn]
    simpa [residue] using Int.emod_lt (z i) hj
  have hsame : (∑ i, a i * w i) = value := by
    calc
      _ = (∑ i, a i * residue i) + a j * correction := by
        simp [w, mul_add, Finset.sum_add_distrib]
      _ = ∑ i, a i * (residue i + a j * (z i / a j)) := by
        dsimp [correction]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = value := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [residue]
        rw [Int.emod_add_mul_ediv]
  have hrest (i : κ) (hi : i ≠ j) : w i = residue i := by simp [w, hi]
  have hrestBound : |∑ i ∈ Finset.univ.erase j, a i * w i| ≤
      (Fintype.card κ : ℤ) * B * |a j| := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase j, |a i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase j, B * |a j| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, hrest i (Finset.mem_erase.mp hi).1]
        exact mul_le_mul (ha i) (hresidue i).le (abs_nonneg _) hB
      _ = ((Finset.univ.erase j).card : ℤ) * (B * |a j|) := by simp
      _ ≤ (Fintype.card κ : ℤ) * B * |a j| := by
        have hc : ((Finset.univ.erase j).card : ℤ) ≤ (Fintype.card κ : ℤ) := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset (s := Finset.univ) j))
        have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hB hA.le)
        simpa only [mul_assoc] using hm
  have hsplit : a j * w j = value - ∑ i ∈ Finset.univ.erase j, a i * w i := by
    have heq := Finset.add_sum_erase (s := Finset.univ) (fun i => a i * w i) (Finset.mem_univ j)
    linarith
  have hpivot : |w j| ≤ |value| + (Fintype.card κ : ℤ) * B := by
    have hcalc : |a j| * |w j| ≤ |a j| * (|value| + (Fintype.card κ : ℤ) * B) := by
      calc
        |a j| * |w j| = |a j * w j| := (abs_mul _ _).symm
        _ = |value - ∑ i ∈ Finset.univ.erase j, a i * w i| := by rw [hsplit]
        _ ≤ |value| + |∑ i ∈ Finset.univ.erase j, a i * w i| := abs_sub _ _
        _ ≤ |value| + (Fintype.card κ : ℤ) * B * |a j| := by linarith [hrestBound]
        _ ≤ |a j| * (|value| + (Fintype.card κ : ℤ) * B) := by
          have hv := le_mul_of_one_le_left (abs_nonneg value) hA1
          nlinarith [hv]
    exact le_of_mul_le_mul_left hcalc hA
  refine ⟨w, hsame, ?_⟩
  intro i
  by_cases hij : i = j
  · subst i
    exact hpivot
  · rw [hrest i hij]
    have hn : (1 : ℤ) ≤ Fintype.card κ := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨j⟩)
    have hnB : B ≤ (Fintype.card κ : ℤ) * B := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hB
    exact (hresidue i).le.trans ((ha j).trans (by linarith [abs_nonneg value]))

noncomputable def integerRowMap {κ : Type*} [Fintype κ] (a : κ → ℤ) :
    (κ → ℤ) →ₗ[ℤ] ℤ := ∑ i, a i • LinearMap.proj i

theorem integerRowMap_apply {κ : Type*} [Fintype κ] (a z : κ → ℤ) :
    integerRowMap a z = ∑ i, a i * z i := by simp [integerRowMap]

theorem bounded_integer_row_section {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → ℤ) (hq : Function.Surjective (integerRowMap a)) {B : ℤ}
    (ha : ∀ i, |a i| ≤ B) :
    ∃ sectionMap : ℤ →ₗ[ℤ] (κ → ℤ),
      (integerRowMap a).comp sectionMap = LinearMap.id ∧
      ∀ i, |sectionMap 1 i| ≤ 1 + Fintype.card κ * B := by
  obtain ⟨z, hz⟩ := hq 1
  rw [integerRowMap_apply] at hz
  have hnonzero : ∃ j, a j ≠ 0 := by
    by_contra hn
    push Not at hn
    simp [hn] at hz
  obtain ⟨j, hj⟩ := hnonzero
  obtain ⟨w, hw, hbound⟩ := bounded_integer_row_representative a z j hj ha
  let sectionMap : ℤ →ₗ[ℤ] (κ → ℤ) :=
    { toFun := fun n => n • w
      map_add' := by intro n m; simp [add_smul]
      map_smul' := by intro n m; simp [mul_smul] }
  refine ⟨sectionMap, ?_, ?_⟩
  · apply LinearMap.ext
    intro n
    have hwone : integerRowMap a w = 1 := by rw [integerRowMap_apply, hw, hz]
    change integerRowMap a (n • w) = n
    rw [map_zsmul, hwone]
    simp
  · intro i
    simpa [sectionMap, hz] using hbound i

end Erdos269Proof

end

/- Inlined local module BoundedGeneratingHead. -/
section




/-! A bounded primitive head lift from bounded generators of an integer lattice. -/

namespace Erdos269Proof

theorem bounded_generating_head_lift {n : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J]
    (H : Submodule ℤ (Fin (n + 1) → ℤ)) (generators : J → H)
    (hspan : Submodule.span ℤ (Set.range generators) = ⊤)
    {B : ℤ} (hB : 0 ≤ B)
    (hbound : ∀ j i, |(generators j : Fin (n + 1) → ℤ) i| ≤ B)
    (hnonzero : ∃ j, (generators j : Fin (n + 1) → ℤ) 0 ≠ 0) :
    ∃ v : H, (v : Fin (n + 1) → ℤ) 0 ≠ 0 ∧
      (∀ i, |(v : Fin (n + 1) → ℤ) i| ≤
        Fintype.card J * (Fintype.card J + 1) * B ^ 2) ∧
      ∀ z : H, (v : Fin (n + 1) → ℤ) 0 ∣ (z : Fin (n + 1) → ℤ) 0 := by
  let head : H →ₗ[ℤ] ℤ := (LinearMap.proj 0).comp H.subtype
  let image : Ideal ℤ := head.range
  let g := Submodule.IsPrincipal.generator image
  let a : J → ℤ := fun j => head (generators j)
  have hdivides (z : H) : g ∣ head z :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd image).mp ⟨z, rfl⟩
  obtain ⟨j₀, hj₀⟩ := hnonzero
  have hg : g ≠ 0 := by
    intro hzero
    have h := hdivides (generators j₀)
    rw [hzero, zero_dvd_iff] at h
    exact hj₀ h
  have hgBound : |g| ≤ B := by
    have h := Int.natAbs_le_of_dvd_ne_zero (hdivides (generators j₀)) hj₀
    have hcast : (g.natAbs : ℤ) ≤ ((head (generators j₀)).natAbs : ℤ) := by exact_mod_cast h
    have habs : |g| ≤ |head (generators j₀)| := by
      simpa only [Int.natCast_natAbs] using hcast
    exact habs.trans (hbound j₀ 0)
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (Submodule.IsPrincipal.generator_mem image)
  have hzSpan : z ∈ Submodule.span ℤ (Set.range generators) := by rw [hspan]; trivial
  obtain ⟨coefficients, hcoefficients⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hzSpan
  have hvalue : (∑ j, a j * coefficients j) = g := by
    have h := congrArg head hcoefficients
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ j, coefficients j * a j) = head z at h
    simpa only [mul_comm, hz] using h
  obtain ⟨reduced, hreduced, hheight⟩ := bounded_integer_row_representative a coefficients j₀
    hj₀ (fun j => hbound j 0)
  have hcoefficientBound (j : J) : |reduced j| ≤ (Fintype.card J + 1) * B := by
    have h := hheight j
    rw [hvalue] at h
    nlinarith
  let v : H := ∑ j, reduced j • generators j
  have hvHead : head v = g := by
    change head (∑ j, reduced j • generators j) = g
    simp only [map_sum, map_smul, smul_eq_mul]
    simpa only [mul_comm] using hreduced.trans hvalue
  refine ⟨v, ?_, ?_, ?_⟩
  · change head v ≠ 0
    rwa [hvHead]
  · intro i
    have hvalueAt : (v : Fin (n + 1) → ℤ) i =
        ∑ j, reduced j * (generators j : Fin (n + 1) → ℤ) i := by simp [v]
    rw [hvalueAt]
    calc
      _ ≤ ∑ j, |reduced j * (generators j : Fin (n + 1) → ℤ) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, ((Fintype.card J : ℤ) + 1) * B * B := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hcoefficientBound j) (hbound j i) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro x
    change head v ∣ head x
    rw [hvHead]
    exact hdivides x

end Erdos269Proof

end

/- Inlined local module TailGenerators. -/
section


/-! Bounded generating sets after deleting a primitive head coordinate. -/

namespace Erdos269Proof

theorem zero_head_tail_generators {n : ℕ} {J : Type*} [Fintype J]
    (H : Submodule ℤ (Fin (n + 1) → ℤ))
    (hhead : ∀ z : H, (z : Fin (n + 1) → ℤ) 0 = 0)
    (generators : J → H) (hspan : Submodule.span ℤ (Set.range generators) = ⊤)
    {B : ℤ} (hbound : ∀ j i, |(generators j : Fin (n + 1) → ℤ) i| ≤ B) :
    ∃ tailGenerators : J → H.comap (integerTailEmbedding n),
      Submodule.span ℤ (Set.range tailGenerators) = ⊤ ∧
      ∀ j i, |(tailGenerators j : Fin n → ℤ) i| ≤ B := by
  classical
  let tail : J → Fin n → ℤ := fun j i => (generators j : Fin (n + 1) → ℤ) i.succ
  have hembed (j : J) : integerTailEmbedding n (tail j) = (generators j : Fin (n + 1) → ℤ) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact (hhead (generators j)).symm
    · rfl
  have hmember (j : J) : tail j ∈ H.comap (integerTailEmbedding n) := by
    change integerTailEmbedding n (tail j) ∈ H
    rw [hembed]
    exact (generators j).property
  let tailGenerators : J → H.comap (integerTailEmbedding n) := fun j => ⟨tail j, hmember j⟩
  have hlift (j : J) : integerTailLift H (tailGenerators j) = generators j := Subtype.ext (hembed j)
  refine ⟨tailGenerators, ?_, fun j i => hbound j i.succ⟩
  apply top_unique
  intro z hz
  have hmem : integerTailLift H z ∈ Submodule.span ℤ (Set.range generators) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
  refine ⟨c, ?_⟩
  apply integerTailLift_injective H
  simpa only [map_sum, map_smul, hlift] using hc

theorem bounded_tail_generators {n : ℕ} {J : Type*} [Fintype J]
    (H : Submodule ℤ (Fin (n + 1) → ℤ)) (generators : J → H)
    (hspan : Submodule.span ℤ (Set.range generators) = ⊤)
    (v : H) (hv : (v : Fin (n + 1) → ℤ) 0 ≠ 0)
    (hdivides : ∀ z : H, (v : Fin (n + 1) → ℤ) 0 ∣ (z : Fin (n + 1) → ℤ) 0)
    {B V : ℤ} (hB : 0 ≤ B)
    (hgenerators : ∀ j i, |(generators j : Fin (n + 1) → ℤ) i| ≤ B)
    (hvBound : ∀ i, |(v : Fin (n + 1) → ℤ) i| ≤ V) :
    ∃ tailGenerators : J → H.comap (integerTailEmbedding n),
      Submodule.span ℤ (Set.range tailGenerators) = ⊤ ∧
      ∀ j i, |(tailGenerators j : Fin n → ℤ) i| ≤ B + B * V := by
  classical
  let g := (v : Fin (n + 1) → ℤ) 0
  let coefficient : J → ℤ := fun j => (generators j : Fin (n + 1) → ℤ) 0 / g
  have hcoefficient (j : J) : g * coefficient j = (generators j : Fin (n + 1) → ℤ) 0 := by
    simpa only [mul_comm] using Int.ediv_mul_cancel (hdivides (generators j))
  have hcoefficientBound (j : J) : |coefficient j| ≤ B := by
    have hgPositive : (0 : ℤ) < |g| := abs_pos.mpr hv
    have hg : (1 : ℤ) ≤ |g| := by omega
    have hm : |coefficient j| * |g| = |(generators j : Fin (n + 1) → ℤ) 0| := by
      rw [← abs_mul, mul_comm, hcoefficient]
    have hle := le_mul_of_one_le_right (abs_nonneg (coefficient j)) hg
    exact hle.trans (hm.le.trans (hgenerators j 0))
  let remainder : J → H := fun j => generators j - coefficient j • v
  have hheadZero (j : J) : (remainder j : Fin (n + 1) → ℤ) 0 = 0 := by
    change (generators j : Fin (n + 1) → ℤ) 0 - coefficient j * g = 0
    rw [mul_comm, hcoefficient, sub_self]
  let tail : J → Fin n → ℤ := fun j i => (remainder j : Fin (n + 1) → ℤ) i.succ
  have hembed (j : J) : integerTailEmbedding n (tail j) = (remainder j : Fin (n + 1) → ℤ) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact (hheadZero j).symm
    · rfl
  have hmember (j : J) : tail j ∈ H.comap (integerTailEmbedding n) := by
    change integerTailEmbedding n (tail j) ∈ H
    rw [hembed]
    exact (remainder j).property
  let tailGenerators : J → H.comap (integerTailEmbedding n) := fun j => ⟨tail j, hmember j⟩
  have hlift (j : J) : integerTailLift H (tailGenerators j) = remainder j := Subtype.ext (hembed j)
  refine ⟨tailGenerators, ?_, ?_⟩
  · apply top_unique
    intro z hz
    have hmem : integerTailLift H z ∈ Submodule.span ℤ (Set.range generators) := by
      rw [hspan]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    let head : H →ₗ[ℤ] ℤ := (LinearMap.proj 0).comp H.subtype
    have hsumHead : (∑ j, c j * (generators j : Fin (n + 1) → ℤ) 0) = 0 := by
      have h := congrArg head hc
      simp only [map_sum, map_smul, smul_eq_mul] at h
      exact h
    have hsumCoefficient : (∑ j, c j * coefficient j) = 0 := by
      have hmul : g * (∑ j, c j * coefficient j) = 0 := by
        calc
          _ = ∑ j, c j * (g * coefficient j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = _ := by simp only [hcoefficient, hsumHead]
      exact (mul_eq_zero.mp hmul).resolve_left hv
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨c, ?_⟩
    apply integerTailLift_injective H
    simp only [map_sum, map_smul, hlift]
    change (∑ j, c j • (generators j - coefficient j • v)) = integerTailLift H z
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsumCoefficient, zero_smul, sub_zero, hc]
  · intro j i
    change |(generators j : Fin (n + 1) → ℤ) i.succ -
      coefficient j * (v : Fin (n + 1) → ℤ) i.succ| ≤ _
    calc
      _ ≤ |(generators j : Fin (n + 1) → ℤ) i.succ| +
          |coefficient j * (v : Fin (n + 1) → ℤ) i.succ| := abs_sub _ _
      _ = |(generators j : Fin (n + 1) → ℤ) i.succ| +
          |coefficient j| * |(v : Fin (n + 1) → ℤ) i.succ| := by rw [abs_mul]
      _ ≤ B + B * V := add_le_add (hgenerators j i.succ)
        (mul_le_mul (hcoefficientBound j) (hvBound i.succ) (abs_nonneg _) hB)

end Erdos269Proof

end

/- Inlined local module GeneratedLatticeBasis. -/
section


/-! Bounded bases in every rank from a bounded finite generating family. -/

namespace Erdos269Proof

def generatedLatticeBasisBound : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | n + 1, count, B =>
      let headBound : ℤ := count * (count + 1) * B ^ 2
      headBound + generatedLatticeBasisBound n count (B + B * headBound)

theorem generatedLatticeBasisBound_nonnegative (n count : ℕ) {B : ℤ} (hB : 0 ≤ B) :
    0 ≤ generatedLatticeBasisBound n count B := by
  induction n generalizing B with
  | zero => exact le_rfl
  | succ n ih =>
      simp only [generatedLatticeBasisBound]
      have hhead : (0 : ℤ) ≤ count * (count + 1) * B ^ 2 := by positivity
      have hnext : 0 ≤ B + B * (count * (count + 1) * B ^ 2) := by positivity
      exact add_nonneg hhead (ih hnext)

theorem bounded_generated_integer_lattice_basis {J : Type*}
    [Fintype J] [DecidableEq J] (n : ℕ)
    (H : Submodule ℤ (Fin n → ℤ)) (generators : J → H)
    (hspan : Submodule.span ℤ (Set.range generators) = ⊤)
    {B : ℤ} (hB : 0 ≤ B)
    (hbound : ∀ j i, |(generators j : Fin n → ℤ) i| ≤ B) :
    ∃ k ≤ n, ∃ basis : Module.Basis (Fin k) ℤ H,
      ∀ i j, |(basis i : Fin n → ℤ) j| ≤ generatedLatticeBasisBound n (Fintype.card J) B := by
  induction n generalizing B with
  | zero =>
      refine ⟨0, le_rfl, Module.Basis.empty H, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      let tailModule := H.comap (integerTailEmbedding n)
      let headBound : ℤ := Fintype.card J * (Fintype.card J + 1) * B ^ 2
      let nextBound := B + B * headBound
      have hheadNonnegative : 0 ≤ headBound := by dsimp [headBound]; positivity
      have hnextNonnegative : 0 ≤ nextBound := by dsimp [nextBound]; positivity
      have htailNonnegative : 0 ≤ generatedLatticeBasisBound n (Fintype.card J) nextBound :=
        generatedLatticeBasisBound_nonnegative n (Fintype.card J) hnextNonnegative
      have htotal : generatedLatticeBasisBound (n + 1) (Fintype.card J) B =
          headBound + generatedLatticeBasisBound n (Fintype.card J) nextBound := rfl
      by_cases hhead : ∀ j, (generators j : Fin (n + 1) → ℤ) 0 = 0
      · let head : H →ₗ[ℤ] ℤ := (LinearMap.proj 0).comp H.subtype
        have hheadZero : ∀ z : H, (z : Fin (n + 1) → ℤ) 0 = 0 := by
          have hle : Submodule.span ℤ (Set.range generators) ≤ head.ker := by
            apply Submodule.span_le.mpr
            rintro _ ⟨j, rfl⟩
            exact hhead j
          rw [hspan] at hle
          intro z
          exact hle (Submodule.mem_top : z ∈ (⊤ : Submodule ℤ H))
        obtain ⟨tailGenerators, htailSpan, htailBound⟩ :=
          zero_head_tail_generators H hheadZero generators hspan hbound
        have htailBound' : ∀ j i, |(tailGenerators j : Fin n → ℤ) i| ≤ nextBound := by
          intro j i
          exact (htailBound j i).trans (le_add_of_nonneg_right (mul_nonneg hB hheadNonnegative))
        obtain ⟨k, hk, tailBasis, htailBasis⟩ := ih tailModule tailGenerators htailSpan
          hnextNonnegative htailBound'
        obtain ⟨basis, hbasis⟩ := integer_zero_head_basis H hheadZero tailBasis
        refine ⟨k, hk.trans (Nat.le_succ n), basis, ?_⟩
        intro i j
        rw [htotal, hbasis i]
        refine Fin.cases ?_ (fun j => ?_) j
        · change |(0 : ℤ)| ≤ _
          exact add_nonneg hheadNonnegative htailNonnegative
        · exact (htailBasis i j).trans (le_add_of_nonneg_left hheadNonnegative)
      · push Not at hhead
        obtain ⟨v, hv, hvBound, hvDivides⟩ :=
          bounded_generating_head_lift H generators hspan hB hbound hhead
        obtain ⟨tailGenerators, htailSpan, htailBound⟩ :=
          bounded_tail_generators H generators hspan v hv hvDivides hB hbound hvBound
        obtain ⟨k, hk, tailBasis, htailBasis⟩ := ih tailModule tailGenerators htailSpan
          hnextNonnegative htailBound
        obtain ⟨basis, hzero, hrest⟩ := integer_nonzero_head_basis H v hv hvDivides tailBasis
        refine ⟨k + 1, Nat.succ_le_succ hk, basis, ?_⟩
        intro i j
        rw [htotal]
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [hzero]
          exact (hvBound j).trans (le_add_of_nonneg_right htailNonnegative)
        · rw [hrest i]
          refine Fin.cases ?_ (fun j => ?_) j
          · change |(0 : ℤ)| ≤ _
            exact add_nonneg hheadNonnegative htailNonnegative
          · exact (htailBasis i j).trans (le_add_of_nonneg_left hheadNonnegative)

end Erdos269Proof

end

/- Inlined local module BoundedMatrixRepresentative. -/
section


/-! Bounded representatives in every fiber of a full-row-rank integer matrix. -/

namespace Erdos269Proof

open Matrix

def integerMatrixRepresentativeBound (sourceRank targetRank : ℕ) (entryBound targetBound : ℝ) : ℝ :=
  let gramBound := (sourceRank : ℝ) * entryBound ^ 2
  let determinantBound := (Nat.factorial targetRank : ℝ) * gramBound ^ targetRank
  let rhsBound := gramBound + targetBound + sourceRank * entryBound * determinantBound
  let solutionBound := (Nat.factorial targetRank : ℝ) * rhsBound ^ targetRank
  determinantBound + targetRank * entryBound * solutionBound

theorem bounded_integer_matrix_representative {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℤ) (z : ι → ℤ) (hdet : (A * Aᵀ).det ≠ 0)
    {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (htarget : ∀ i, |((A *ᵥ z) i : ℝ)| ≤ Y) :
    ∃ w : ι → ℤ, A *ᵥ w = A *ᵥ z ∧
      ∀ j, |(w j : ℝ)| ≤
        integerMatrixRepresentativeBound (Fintype.card ι) (Fintype.card κ) B Y := by
  let gram := A * Aᵀ
  let determinant := gram.det
  let residue : ι → ℤ := fun j => z j % determinant
  let quotient : ι → ℤ := fun j => z j / determinant
  let solution := gram.adjugate *ᵥ (A *ᵥ quotient)
  let witness := residue + Aᵀ *ᵥ solution
  let gramBound : ℝ := Fintype.card ι * B ^ 2
  let determinantBound : ℝ := (Nat.factorial (Fintype.card κ) : ℝ) * gramBound ^ Fintype.card κ
  let rhsBound : ℝ := gramBound + Y + Fintype.card ι * B * determinantBound
  let solutionBound : ℝ := (Nat.factorial (Fintype.card κ) : ℝ) * rhsBound ^ Fintype.card κ
  have hdeterminant : determinant ≠ 0 := hdet
  have hdecompose : z = residue + determinant • quotient := by
    funext j
    exact (Int.emod_add_mul_ediv (z j) determinant).symm
  have hgramSolve : gram *ᵥ solution = determinant • (A *ᵥ quotient) := by
    dsimp [solution]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have htargetDecompose : A *ᵥ z = A *ᵥ residue + determinant • (A *ᵥ quotient) := by
    rw [hdecompose, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hsolve : gram *ᵥ solution = A *ᵥ z - A *ᵥ residue := by
    rw [hgramSolve, htargetDecompose]
    abel
  have hwitness : A *ᵥ witness = A *ᵥ z := by
    change A *ᵥ (residue + Aᵀ *ᵥ solution) = A *ᵥ z
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    change A *ᵥ residue + gram *ᵥ solution = A *ᵥ z
    rw [hgramSolve]
    exact htargetDecompose.symm
  have hgramEntry : ∀ i j, |(gram i j : ℝ)| ≤ gramBound := integer_gram_entry_bound A hA
  have hdetBound : |(determinant : ℝ)| ≤ determinantBound :=
    integer_matrix_det_abs_upper gram hgramEntry
  have hresidue : ∀ j, |(residue j : ℝ)| ≤ determinantBound := by
    intro j
    have hn : 0 ≤ residue j := Int.emod_nonneg _ hdeterminant
    have hi : |residue j| ≤ |determinant| := by
      rw [abs_of_nonneg hn]
      simpa [residue] using (Int.emod_lt (z j) hdeterminant).le
    exact (by exact_mod_cast hi : |(residue j : ℝ)| ≤ |(determinant : ℝ)|).trans hdetBound
  have hresidueImage (i : κ) :
      |((A *ᵥ residue) i : ℝ)| ≤ Fintype.card ι * B * determinantBound := by
    simpa only [Matrix.mulVec, dotProduct] using
      integer_log_coefficients_pullback_bound A (fun _ : Unit => residue) hA
        (fun _ j => hresidue j) i ()
  have hrhs (i : κ) :
      |((A *ᵥ z - A *ᵥ residue) i : ℝ)| ≤ Y + Fintype.card ι * B * determinantBound := by
    change |(((A *ᵥ z) i - (A *ᵥ residue) i : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (htarget i) (hresidueImage i))
  have hgramNonnegative : 0 ≤ gramBound := by dsimp [gramBound]; positivity
  have hdetNonnegative : 0 ≤ determinantBound := by dsimp [determinantBound]; positivity
  have hrhsNonnegative : 0 ≤ Y + Fintype.card ι * B * determinantBound := by positivity
  have hsolveReal : (gram.map (Int.castRingHom ℝ)) *ᵥ (fun i => (solution i : ℝ)) =
      fun i => ((A *ᵥ z - A *ᵥ residue) i : ℝ) := by
    funext i
    change (gram.map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ solution)) i = _
    rw [← (Int.castRingHom ℝ).map_mulVec]
    exact congrArg (fun v : ℤ => (v : ℝ)) (congrFun hsolve i)
  have hsolution : ∀ i, |(solution i : ℝ)| ≤ solutionBound := by
    intro i
    have h := source_cramer_coordinate_bound (gram.map (Int.castRingHom ℝ))
      (fun i => ((A *ᵥ z - A *ᵥ residue) i : ℝ)) (fun i => (solution i : ℝ))
      hsolveReal (by norm_num : (0 : ℝ) < 1) (integer_matrix_det_abs_lower gram hdet)
      (fun j k => (hgramEntry j k).trans (by
        change gramBound ≤ gramBound + Y + Fintype.card ι * B * determinantBound
        linarith))
      (fun j => (hrhs j).trans (by
        change Y + Fintype.card ι * B * determinantBound ≤
          gramBound + Y + Fintype.card ι * B * determinantBound
        linarith)) i
    simpa only [div_one] using h
  have hcorrection (j : ι) :
      |((Aᵀ *ᵥ solution) j : ℝ)| ≤ Fintype.card κ * B * solutionBound := by
    simpa only [Matrix.mulVec, dotProduct] using
      integer_log_coefficients_pullback_bound Aᵀ (fun _ : Unit => solution)
        (fun j i => hA i j) (fun _ i => hsolution i) j ()
  refine ⟨witness, hwitness, ?_⟩
  intro j
  change |((residue j + (Aᵀ *ᵥ solution) j : ℤ) : ℝ)| ≤
    determinantBound + Fintype.card κ * B * solutionBound
  rw [Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hresidue j) (hcorrection j))

theorem bounded_integer_matrix_fiber {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℤ) (hsurjective : Function.Surjective A.mulVec)
    {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) (y : κ → ℤ)
    (hy : ∀ i, |(y i : ℝ)| ≤ Y) :
    ∃ w : ι → ℤ, A *ᵥ w = y ∧
      ∀ j, |(w j : ℝ)| ≤
        integerMatrixRepresentativeBound (Fintype.card ι) (Fintype.card κ) B Y := by
  obtain ⟨z, hz⟩ := hsurjective y
  obtain ⟨w, hw, hbound⟩ := bounded_integer_matrix_representative A z
    (integer_surjection_gram_det_ne_zero A hsurjective) hB hY hA (by simpa only [hz] using hy)
  exact ⟨w, hw.trans hz, hbound⟩

end Erdos269Proof

end

/- Inlined local module BoundedMatrixSection. -/
section


/-! Bounded integral sections and generators for every surjective source matrix. -/

namespace Erdos269Proof

open Matrix

theorem bounded_integer_matrix_section {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℤ) (hsurjective : Function.Surjective A.mulVec)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ sectionMap : (κ → ℤ) →ₗ[ℤ] (ι → ℤ),
      A.mulVecLin.comp sectionMap = LinearMap.id ∧
      ∀ i j, |(sectionMap (Pi.basisFun ℤ κ i) j : ℝ)| ≤
        integerMatrixRepresentativeBound (Fintype.card ι) (Fintype.card κ) B 1 := by
  classical
  let basis := Pi.basisFun ℤ κ
  have hunit (i j : κ) : |(basis i j : ℝ)| ≤ 1 := by
    by_cases hij : i = j <;> simp [basis, Pi.basisFun_apply, hij]
  have hexists (i : κ) := bounded_integer_matrix_fiber A hsurjective hB
    (by norm_num : (0 : ℝ) ≤ 1) hA (basis i) (hunit i)
  choose lifts hlifts hheight using hexists
  let sectionMap := basis.constr ℤ lifts
  refine ⟨sectionMap, ?_, ?_⟩
  · apply basis.ext
    intro i
    change A *ᵥ (sectionMap (basis i)) = basis i
    rw [show sectionMap (basis i) = lifts i from basis.constr_basis ℤ lifts i]
    exact hlifts i
  · intro i j
    change |(sectionMap (basis i) j : ℝ)| ≤ _
    rw [show sectionMap (basis i) = lifts i from basis.constr_basis ℤ lifts i]
    exact hheight i j

theorem integer_section_image_bound {ι κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (sectionMap : (κ → ℤ) →ₗ[ℤ] (ι → ℤ)) {H Y : ℝ}
    (hsection : ∀ i j, |(sectionMap (Pi.basisFun ℤ κ i) j : ℝ)| ≤ H)
    (y : κ → ℤ) (hy : ∀ i, |(y i : ℝ)| ≤ Y) (j : ι) :
    |(sectionMap y j : ℝ)| ≤ Fintype.card κ * Y * H := by
  classical
  have hdecompose : y = ∑ i, y i • Pi.basisFun ℤ κ i := by
    funext k
    simp [Pi.basisFun_apply, Pi.single_apply]
  have hsum : sectionMap y = ∑ i, y i • sectionMap (Pi.basisFun ℤ κ i) := by
    calc
      sectionMap y = sectionMap (∑ i, y i • Pi.basisFun ℤ κ i) := congrArg sectionMap hdecompose
      _ = _ := by simp only [map_sum, map_smul]
  rw [hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ i, |(y i : ℝ) * (sectionMap (Pi.basisFun ℤ κ i) j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : κ, Y * H := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hy i) (hsection i j) (abs_nonneg _) ((abs_nonneg _).trans (hy i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem bounded_integer_matrix_kernel_generators {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℤ) (hsurjective : Function.Surjective A.mulVec)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ generators : ι → A.mulVecLin.ker,
      Submodule.span ℤ (Set.range generators) = ⊤ ∧
      ∀ i j, |((generators i : ι → ℤ) j : ℝ)| ≤ 1 + Fintype.card κ * B *
        integerMatrixRepresentativeBound (Fintype.card ι) (Fintype.card κ) B 1 := by
  obtain ⟨sectionMap, hsection, hheight⟩ := bounded_integer_matrix_section A hsurjective hB hA
  let basis := Pi.basisFun ℤ ι
  let projection := integerKernelProjection A.mulVecLin sectionMap hsection
  let generators : ι → A.mulVecLin.ker := fun i => projection (basis i)
  have hsurj : Function.Surjective projection := by
    intro z
    refine ⟨z, ?_⟩
    apply Subtype.ext
    simp [projection, integerKernelProjection_coe]
  refine ⟨generators, ?_, ?_⟩
  · calc
      Submodule.span ℤ (Set.range generators) =
          Submodule.map projection (Submodule.span ℤ (Set.range basis)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      _ = ⊤ := by rw [basis.span_eq, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  · intro i j
    have hunit : |(basis i j : ℝ)| ≤ 1 := by
      by_cases hij : i = j <;> simp [basis, Pi.basisFun_apply, hij]
    have hcolumn : A.mulVecLin (basis i) = fun k => A k i := by
      simp only [basis, Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      rfl
    have himage := integer_section_image_bound sectionMap hheight
      (A.mulVecLin (basis i)) (fun k => by simpa only [hcolumn] using hA k i) j
    change |((projection (basis i) : ι → ℤ) j : ℝ)| ≤ _
    rw [integerKernelProjection_coe]
    change |((basis i j - sectionMap (A.mulVecLin (basis i)) j : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add hunit himage)

end Erdos269Proof

end

/- Inlined local module BoundedKernelBasis. -/
section




/-! Bounded integral bases of the actual kernels of surjective source matrices. -/

namespace Erdos269Proof

noncomputable def integerKernelBasisBound (sourceRank targetRank : ℕ) (B : ℝ) : ℤ :=
  generatedLatticeBasisBound sourceRank sourceRank
    (Int.ceil (1 + targetRank * B * integerMatrixRepresentativeBound sourceRank targetRank B 1))

theorem bounded_integer_matrix_kernel_basis {n : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (Fin n) ℤ) (hsurjective : Function.Surjective A.mulVec)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ k : ℕ, ∃ basis : Module.Basis (Fin k) ℤ A.mulVecLin.ker,
      k + Fintype.card κ = n ∧
      ∀ i j, |(basis i : Fin n → ℤ) j| ≤ integerKernelBasisBound n (Fintype.card κ) B := by
  obtain ⟨generators, hspan, hheight⟩ := bounded_integer_matrix_kernel_generators A hsurjective hB hA
  let height := 1 + (Fintype.card κ : ℝ) * B *
    integerMatrixRepresentativeBound n (Fintype.card κ) B 1
  let integerHeight := Int.ceil height
  have hheightNonnegative : 0 ≤ height := by
    dsimp [height, integerMatrixRepresentativeBound]
    positivity
  have hintegerHeight : 0 ≤ integerHeight := Int.ceil_nonneg hheightNonnegative
  have hgenerators : ∀ i j, |(generators i : Fin n → ℤ) j| ≤ integerHeight := by
    intro i j
    have hbound : |((generators i : Fin n → ℤ) j : ℝ)| ≤ height := by
      simpa only [Fintype.card_fin] using hheight i j
    exact_mod_cast hbound.trans (Int.le_ceil height)
  obtain ⟨k, _, basis, hbasis⟩ := bounded_generated_integer_lattice_basis n
    A.mulVecLin.ker generators hspan hintegerHeight hgenerators
  let : Module.Free ℤ A.mulVecLin.ker := Module.Free.of_basis basis
  let : Module.Finite ℤ A.mulVecLin.ker := Module.Finite.of_basis basis
  obtain ⟨sectionMap, hsection⟩ := integer_source_section A.mulVecLin hsurjective
  have hrank := (integerKernelSplit A.mulVecLin sectionMap hsection).finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hrank
  have hkernel : Module.finrank ℤ A.mulVecLin.ker = k := by
    simpa using Module.finrank_eq_card_basis basis
  rw [hkernel] at hrank
  refine ⟨k, basis, by omega, ?_⟩
  simpa only [Fintype.card_fin, integerKernelBasisBound] using hbasis

theorem bounded_integer_matrix_kernel_rank_drop {n : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix κ (Fin n) ℤ) (hsurjective : Function.Surjective A.mulVec)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ k < n, ∃ basis : Module.Basis (Fin k) ℤ A.mulVecLin.ker,
      ∀ i j, |(basis i : Fin n → ℤ) j| ≤ integerKernelBasisBound n (Fintype.card κ) B := by
  obtain ⟨k, basis, hrank, hbound⟩ := bounded_integer_matrix_kernel_basis A hsurjective hB hA
  have hpositive : 0 < Fintype.card κ := Fintype.card_pos
  exact ⟨k, by omega, basis, hbound⟩

end Erdos269Proof

end
