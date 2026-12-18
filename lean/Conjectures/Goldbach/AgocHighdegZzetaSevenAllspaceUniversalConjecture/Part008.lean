import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part007
import Mathlib.RingTheory.Prime
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

-- FiberSmall
section
open Filter
namespace Seven
noncomputable section

/-- Choose all fixed parameters before enlarging the unit box. -/
structure FiberParameters (a C ε K v ρ B : ℝ) (M : ℕ) : Prop where
  large : K ≤ v
  one : 1 ≤ v
  tail : 2*C ≤ ε*v
  order : 0 < M
  gain : 8*v ≤ Real.sqrt M * a
  pos : 0 < ρ
  size : ρ ≤ 1
  compare : M * ρ < 1/2
  auxiliary : 0 < B
  remainder : 8 * M * C ≤ ε * ρ^2 * B

theorem fiber_parameters {a C ε : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (he : 0 < ε) (K : ℝ) :
    ∃ v ρ B : ℝ, ∃ M : ℕ, FiberParameters a C ε K v ρ B M := by
  let v := max K (max 1 (2*C/ε))
  have h1 : 1 ≤ v := le_trans (le_max_left _ _) (le_max_right _ _)
  have hv : 0 < v := zero_lt_one.trans_le h1
  have htail : 2*C/ε ≤ v := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M,hm⟩ := exists_nat_gt ((8*v/a)^2)
  have hM : 0 < (M:ℝ) := (sq_nonneg _).trans_lt hm
  let ρ := 1 / (4 * (M:ℝ))
  have hρ : 0 < ρ := by unfold ρ; positivity
  let B := 1 + (8 * M * C) / (ε * ρ^2)
  have hM' : 0 < M := by exact_mod_cast hM
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from hM')
  refine ⟨v, ρ, B, M, le_max_left _ _, h1, ?_, hM', ?_, hρ, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ he).mp htail |>.trans_eq (mul_comm _ _)
  · rw [← div_le_iff₀ ha]
    exact (Real.le_sqrt (by positivity) hM.le).mpr hm.le
  · exact (div_le_one (by positivity)).mpr (by linarith)
  · dsimp only [ρ]
    rw [← mul_div_assoc, lt_div_iff₀' (by norm_num : (0:ℝ) < 2),
      ← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  · unfold B
    positivity
  · rw [mul_comm (ε * ρ^2), ← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_left zero_le_one

namespace FiberParameters

variable {a C ε K v ρ B : ℝ} {M : ℕ} (p : FiberParameters a C ε K v ρ B M)
include p

lemma box {G : Type*} [Fintype G] {α : Type*} {l : Filter α} {H W : α → ℕ}
    (hH : Tendsto H l atTop) (hW : Tendsto W l atTop) :
    ∀ᶠ t in l, (M:ℝ) * (ρ + fiberBoxError G (H t) (W t)) ≤ 1/2 :=
  fiber_box_error_eventually G hH hW M p.compare

lemma row_threshold (J : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    4 * v * t * J ≤ Real.sqrt M * (a * t) / 2 * J := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg J)
  linarith only [mul_le_mul_of_nonneg_right p.gain ht]

lemma small {m X Y U : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hz : B ≤ U) (hY : Y ≤ C * m / (v * Real.sqrt v))
    (hX : ρ ^ 2 * X ≤ ρ ^ 2 * Y +
      ((M - 1 : ℕ) : ℝ) * (C * m * (Real.exp (-U / 2) + 2 / B))) :
    X ≤ ε * m := by
  have hv := zero_lt_one.trans_le p.one
  have hB := p.auxiliary
  have hρ := p.pos
  have hY' : Y ≤ ε * m / 2 := by
    have hvs : v ≤ v * Real.sqrt v :=
      le_mul_of_one_le_right hv.le (Real.one_le_sqrt.mpr p.one)
    refine hY.trans ((div_le_div_of_nonneg_left (mul_nonneg hC hm) hv hvs).trans ?_)
    rw [div_le_div_iff₀ hv (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right p.tail hm]
  have hexp : Real.exp (-U/2) ≤ 2/B := by
    rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hB]
    linarith only [Real.add_one_le_exp (U/2), hz]
  have hrest : ((M - 1 : ℕ):ℝ) * (C*m * (Real.exp (-U/2) + 2/B)) ≤ ρ^2 * (ε*m/2) := by
    calc
      _ ≤ (M:ℝ) * (C*m * (2/B + 2/B)) := by gcongr; exact Nat.sub_le _ _
      _ = (4*M*C*m) / B := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ hB]
        linarith only [mul_le_mul_of_nonneg_right p.remainder hm]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hρ)
  exact hX.trans ((add_le_add (mul_le_mul_of_nonneg_left hY' (sq_nonneg _)) hrest).trans_eq (by ring))

end FiberParameters


variable {A ι I G : Type*} [AddCommGroup A] [Fintype A]
    [Fintype I] [DecidableEq I] [CommGroup G] [Fintype G] {F : I → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/- The single tail hypothesis is on the combined table event. No factor for
the size of the residue field or the number of rows appears on the right. -/
set_option maxHeartbeats 600000 in
theorem FiberParameters.event {a C ε K v ρ B : ℝ} {M : ℕ}
    (p : FiberParameters a C ε K v ρ B M)
    {H W : ℕ} [NeZero H] [NeZero W] {s : Finset ι} (e : (Fin H × Fin W) ≃ ↥s)
    (q : A →+ (∀ i, F i)) (b : ∀ i, F i) (P : A → ℂ)
    (hP : ∀ x, q x + b ∉ fiberUnits F → P x = 0)
    {m : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C)
    (hloc : ∀ y ∈ fiberUnits F, fiberMass q b P y ≤ C*m / Fintype.card (∀ i, (F i)ˣ))
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ)) (hz : B ≤ residueH F)
    (x : ι → A) (y : ι → ∀ i, F i) (hy : ∀ i ∈ s, q (x i) = y i)
    (σ : Multiplicative (ℤ × ℤ) →* G) (hσ : Function.Surjective σ) (g₀ : G)
    (hl : ∀ i, q (x (e i)) = fiberUnitLabel π d
        (g₀ * σ (Multiplicative.ofAdd ((i.1.val : ℤ), (i.2.val : ℤ)))))
    (hsmall : (M : ℝ) * (ρ + fiberBoxError G H W) ≤ 1 / 2)
    (E : Finset (AddChar A ℂ)) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ ξ ∈ E, a * t ≤ ‖fiberMultiplier (fun i => x (e i)) ξ‖)
    (htail : fiberWeight P (fiberTableEvent s x y M (4*v*t*s.card)) ≤ C*m/(v * Real.sqrt v)) :
    fiberWeight P E ≤ ε * m := by
  refine p.small hC hm hz htail ?_
  exact fiber_transfer_table e q b P hP (mul_nonneg hC hm) hloc π d hd p.auxiliary hcard x y hy
    p.pos.le p.size (fiber_box_error_nonneg G H W)
    (fiber_box_from_lattice q (fiberUnitLabel π d) σ hσ g₀ H W _ hl)
    M p.order hsmall E ha (p.row_threshold s.card ht)

/-- The use of fixed parameters is inside each eventual statement. -/
theorem fiber_small_tendsto {α : Type*} {l : Filter α} {X m : α → ℝ}
    (hX : ∀ᶠ t in l, 0 ≤ X t) (hm : ∀ᶠ t in l, 0 < m t)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (K : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ v ρ B : ℝ, ∀ M : ℕ, FiberParameters a C ε K v ρ B M →
        ∀ᶠ t in l, ∃ Y U : ℝ, B ≤ U ∧ Y ≤ C * m t / (v * Real.sqrt v) ∧
          ρ ^ 2 * X t ≤ ρ ^ 2 * Y +
            ((M - 1 : ℕ) : ℝ) * (C * m t * (Real.exp (-U / 2) + 2 / B))) :
    Tendsto (fun t => X t / m t) l (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,ρ,B,M,p⟩ := fiber_parameters ha hC (half_pos hε) K
  filter_upwards [hX, hm, h _ (half_pos hε) v ρ B M p] with t hx hmt ht
  obtain ⟨Y,U,hz,hy,hx'⟩ := ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hx hmt.le)]
  exact ((div_le_iff₀ hmt).mpr (p.small hC hmt.le hz hy hx')).trans_lt (half_lt_self hε)

end
end Seven
end

-- Pair
section
/- Prime pairs at a prescribed difference up to a unit. -/
namespace Seven

noncomputable section

variable {R : Type*} [CommRing R]

def Represents (z : R) : Prop :=
  ∃ p q : R, Prime p ∧ Prime q ∧ p + q = z

theorem of_unit_difference {x y z e : R} (hx : Prime x) (hy : Prime y)
    (he : IsUnit e) (h : y - x = z * e) : Represents z := by
  obtain ⟨v, rfl⟩ := he
  refine ⟨y * ↑v⁻¹, -x * ↑v⁻¹, (prime_mul_isUnit (v⁻¹).isUnit).mpr hy,
    (prime_mul_isUnit (v⁻¹).isUnit).mpr hx.neg, ?_⟩
  rw [← add_mul, ← sub_eq_add_neg, h, mul_assoc, Units.mul_inv, mul_one]

def displacement (z : R) (a : Fin 6 → R) (i j : Fin 6) (u : R) : R :=
  z * (a j - a i) * (u - 1)

theorem of_prime_edge (z b x u : R) (a : Fin 6 → R) {i j : Fin 6}
    (ha : IsUnit (a j - a i)) (hu : IsUnit u)
    (hi : Prime (x + (b + z * a i)))
    (hj : Prime ((x + displacement z a i j u) + (b + z * a j))) :
    Represents z := by
  apply of_unit_difference hi hj (ha.mul hu)
  unfold displacement
  ring

def pairSum (z : R) (a : Fin 6 → R) (s U : Finset R) (P : Fin 6 → R → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    ∑ u ∈ U, ∑ x ∈ s, P i x * P j (x + displacement z a i j u)

theorem of_pairSum_pos {z b : R} {a : Fin 6 → R} {s U : Finset R} {P : Fin 6 → R → ℝ}
    (ha : ∀ i j, i ≠ j → IsUnit (a j - a i))
    (hu : ∀ u ∈ U, IsUnit u)
    (hp : ∀ i x, P i x ≠ 0 → Prime (x + (b + z * a i)))
    (h : 0 < pairSum z a s U P) : Represents z := by
  by_contra hn
  apply ne_of_gt h
  unfold pairSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · rfl
  · rename_i hij
    refine Finset.sum_eq_zero fun u uU => Finset.sum_eq_zero fun x _ => ?_
    by_cases hi : P i x = 0
    · exact mul_eq_zero_of_left hi _
    apply mul_eq_zero_of_right
    by_contra hj
    exact hn (of_prime_edge z b x u a (ha i j hij) (hu u uU) (hp i x hi) (hp j _ hj))

theorem represents_ringEquiv {A : Type*} [CommRing A] (e : R ≃+* A) {z : R} :
    Represents (e z) → Represents z := by
  rintro ⟨p, q, hp, hq, he⟩
  refine ⟨e.symm p, e.symm q, (MulEquiv.prime_iff e.symm.toMulEquiv).mpr hp,
    (MulEquiv.prime_iff e.symm.toMulEquiv).mpr hq, ?_⟩
  rw [← map_add, he, e.symm_apply_apply]

end
end Seven
end

-- EdgeSpectrum
section
open scoped BigOperators ComplexConjugate

namespace Seven
noncomputable section

variable {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]

def realTransform (f : Γ → ℝ) : AddChar Γ ℂ → ℂ :=
  fiberFourier (fun x => (f x : ℂ))

theorem edge_orthogonality (f g : Γ → ℝ) (d : Γ) :
    (𝔼 ξ : AddChar Γ ℂ,
      (realTransform f ξ * conj (realTransform g ξ) * ξ d).re)
      = ∑ x, f x * g (x + d) := by
  classical
  have e (ξ : AddChar Γ ℂ) (x y : Γ) :
      (f x * ξ x) * conj (g y * ξ y) * ξ d =
        (f x * g y : ℂ) * ξ (x + d - y) := by
    rw [map_mul, Complex.conj_ofReal, AddChar.map_sub_eq_div,
      AddChar.map_add_eq_mul, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    ring
  rw [← Complex.re_expect]
  unfold realTransform fiberFourier
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, e]
  rw [Finset.expect_sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, AddChar.expect_apply_eq_ite, sub_eq_zero]
  simp

def power6 (v : Fin 6 → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def offForm (A : Fin 6 → Fin 6 → ℂ) (v : Fin 6 → ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (v i * conj (v j) * A i j).re

def edgeSymbol (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (ξ : AddChar Γ ℂ) (i j : Fin 6) : ℂ :=
  𝔼 u ∈ U, ξ (π (displacement z a i j u))

def edgeForm (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (F : Fin 6 → Γ → ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  offForm (edgeSymbol π z a U ξ) (fun i => realTransform (F i) ξ)

theorem edge_integral (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    (U : Finset R) (F : Fin 6 → Γ → ℝ) :
    (𝔼 ξ, edgeForm π z a U F ξ) =
      ∑ i, ∑ j, if i = j then 0 else
        𝔼 u ∈ U, ∑ x, F i x * F j (x + π (displacement z a i j u)) := by
  unfold edgeForm offForm
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  simp only [ite_eq_right hij, edgeSymbol, Finset.mul_expect, Complex.re_expect]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun u _ => edge_orthogonality _ _ _

variable [DecidableEq Γ]

def liftWeights (π : R →+ Γ) (s : Finset R) (f : R → ℝ) (y : Γ) : ℝ :=
  ∑ x ∈ s, if π x = y then f x else 0

omit [Fintype Γ] in
lemma lift_at (π : R →+ Γ) (s : Finset R) (f : R → ℝ)
    (hf : ∀ x ∉ s, f x = 0) (w : R)
    (h : ∀ x ∈ s, π x = π w → x = w) :
    liftWeights π s f (π w) = f w := by
  classical
  unfold liftWeights
  rw [Finset.sum_eq_single w]
  · simp
  · exact fun x hx hne => ite_eq_right fun he => hne (h x hx he)
  · intro hw
    simp [hf w hw]

lemma lift_product (π : R →+ Γ) (s : Finset R) (f g : R → ℝ)
    (hg : ∀ x ∉ s, g x = 0) (d : R)
    (h : ∀ x ∈ s, ∀ y ∈ s, π y = π (x+d) → y = x+d) :
    (∑ y, liftWeights π s f y * liftWeights π s g (y + π d)) =
      ∑ x ∈ s, f x * g (x + d) := by
  simp only [liftWeights, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← map_add]
  exact congrArg (f x * ·) (lift_at π s g hg (x+d) (h x hx))

theorem edge_exact (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    (s U : Finset R) (P : Fin 6 → R → ℝ)
    (hs : ∀ i x, x ∉ s → P i x = 0)
    (h : ∀ i j, i ≠ j → ∀ u ∈ U, ∀ x ∈ s, ∀ y ∈ s,
      π y = π (x + displacement z a i j u) → y = x + displacement z a i j u) :
    (𝔼 ξ, edgeForm π z a U (fun i => liftWeights π s (P i)) ξ) =
      pairSum z a s U P / U.card := by
  rw [edge_integral]
  unfold pairSum
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  rw [ite_eq_right hij, ite_eq_right hij, Finset.expect_eq_sum_div_card]
  exact congrArg (· / (U.card : ℝ)) (Finset.sum_congr rfl fun u hu =>
    lift_product π s (P i) (P j) (hs j) _ (h i j hij u hu))

omit [DecidableEq Γ] in
lemma represents_of_edge_pos (π : R →+ Γ) (z b : R) (a : Fin 6 → R)
    (s U : Finset R) (P : Fin 6 → R → ℝ) [DecidableEq Γ]
    (ha : ∀ i j, i ≠ j → IsUnit (a j - a i))
    (hu : ∀ u ∈ U, IsUnit u)
    (hp : ∀ i x, P i x ≠ 0 → Prime (x + (b + z * a i)))
    (hs : ∀ i x, x ∉ s → P i x = 0)
    (h : ∀ i j, i ≠ j → ∀ u ∈ U, ∀ x ∈ s, ∀ y ∈ s,
      π y = π (x + displacement z a i j u) → y = x + displacement z a i j u)
    (he : 0 < 𝔼 ξ, edgeForm π z a U (fun i => liftWeights π s (P i)) ξ) :
    Represents z := by
  rw [edge_exact π z a s U P hs h] at he
  apply of_pairSum_pos ha hu hp (s := s)
  exact lt_of_not_ge fun hn => he.not_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))

end
end Seven
end

-- Gram
section
/- Quadratic forms for the six displacements. All estimates here use the
sum of the five off-diagonal entries per row without dividing by five. -/
open scoped BigOperators ComplexConjugate

namespace Seven
noncomputable section

abbrev SixVector := Fin 6 → ℂ
abbrev SixArray := Fin 6 → Fin 6 → ℂ

lemma power6_nonneg (v : SixVector) : 0 ≤ power6 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma power6_eq_zero {v : SixVector} (h : power6 v = 0) : v = 0 := by
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h
  simpa using he i (Finset.mem_univ _)

def phaseGram (w : SixVector) : SixArray := fun i j => w i * conj (w j)

lemma norm_sq_real (w : ℂ) : (w * conj w).re = ‖w‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma offForm_add_diag (A : SixArray) (v : SixVector) (ha : ∀ i, A i i = 1) :
    offForm A v + power6 v = ∑ i, ∑ j, (v i * conj (v j) * A i j).re := by
  unfold offForm power6
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : ‖v i‖ ^ 2 = ∑ j : Fin 6, if i = j then ‖v i‖ ^ 2 else 0 := by simp
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp only [ite_true, ha, mul_one, norm_sq_real, zero_add]
  · simp [h]

theorem gram_square (w v : SixVector) (hw : ∀ i, ‖w i‖ = 1) :
    offForm (phaseGram w) v + power6 v = ‖∑ i, v i * w i‖ ^ 2 := by
  have ha (i : Fin 6) : phaseGram w i i = 1 := by
    simp [phaseGram, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  rw [offForm_add_diag _ _ ha, ← norm_sq_real]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold phaseGram
  congr 1
  ring

theorem offForm_avg {ι : Type*} (s : Finset ι) (A : ι → SixArray) (v : SixVector) :
    offForm (fun i j => 𝔼 u ∈ s, A u i j) v = 𝔼 u ∈ s, offForm (A u) v := by
  unfold offForm
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  simp only [ite_eq_right h, Finset.mul_expect, Complex.re_expect]

variable {Γ R : Type*} [AddCommGroup Γ] [CommRing R]

def phaseVector (π : R →+ Γ) (z : R) (a : Fin 6 → R) (u : R)
    (ξ : AddChar Γ ℂ) (i : Fin 6) : ℂ :=
  ξ (π (-(z * a i * (u - 1))))

lemma phaseVector_gram [Finite Γ] (π : R →+ Γ) (z : R) (a : Fin 6 → R) (u : R)
    (ξ : AddChar Γ ℂ) (i j : Fin 6) :
    phaseGram (phaseVector π z a u ξ) i j = ξ (π (displacement z a i j u)) := by
  unfold phaseGram phaseVector
  rw [← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv, ← AddChar.map_sub_eq_div, ← map_sub]
  unfold displacement
  congr 2
  ring

theorem edge_square [Fintype Γ] (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (hu : U.Nonempty) (ξ : AddChar Γ ℂ) (v : SixVector) :
    offForm (edgeSymbol π z a U ξ) v + power6 v =
      𝔼 u ∈ U, ‖∑ i, v i * phaseVector π z a u ξ i‖ ^ 2 := by
  have he : edgeSymbol π z a U ξ =
      fun i j => 𝔼 u ∈ U, phaseGram (phaseVector π z a u ξ) i j := by
    funext i j
    simp only [phaseVector_gram, edgeSymbol]
  rw [he, offForm_avg]
  conv_lhs => rhs; rw [← Finset.expect_const hu (power6 v)]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun u _ =>
    gram_square _ _ (fun i => AddChar.norm_apply _ _)

end
end Seven
end

-- Cost
section
open scoped BigOperators ComplexConjugate
namespace Seven
noncomputable section

def cost6 (A : SixArray) : ℝ :=
  ⨆ v : SixVector, -offForm A v / power6 v

private lemma entry_loss (x y a : ℂ) {c : ℝ} (hc : 0 ≤ c) (ha : ‖a‖ ≤ c) :
    -(x * conj y * a).re ≤ c / 2 * (‖x‖^2 + ‖y‖^2) := by
  calc
    _ ≤ |(x * conj y * a).re| := neg_le_abs _
    _ ≤ ‖x * conj y * a‖ := Complex.abs_re_le_norm _
    _ = ‖x‖ * ‖y‖ * ‖a‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj]
    _ ≤ ‖x‖ * ‖y‖ * c := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hc (sq_nonneg (‖x‖ - ‖y‖))]

lemma offForm_bound (A : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i j, i ≠ j → ‖A i j‖ ≤ c) (v : SixVector) :
    -offForm A v ≤ 5 * c * power6 v := by
  let E (i j : Fin 6) :=
    c / 2 * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) - if i = j then c * ‖v i‖ ^ 2 else 0
  have h : -offForm A v ≤ ∑ i, ∑ j, E i j := by
    unfold offForm
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [E, ite_true]
      linarith
    · simp only [E, ite_eq_right hij, sub_zero]
      exact entry_loss _ _ _ hc (ha _ _ hij)
  apply h.trans
  have hrow (i : Fin 6) : (∑ j, E i j) =
      c / 2 * (6 * ‖v i‖ ^ 2 + power6 v) - c * ‖v i‖ ^ 2 := by
    unfold E power6
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, power6]
  exact le_of_eq (by ring)

lemma cost6_bounded (A : SixArray) :
    BddAbove (Set.range fun v => -offForm A v / power6 v) := by
  let c : ℝ := ∑ i, ∑ j, ‖A i j‖
  have hc : 0 ≤ c := by unfold c; positivity
  have ha (i j : Fin 6) (_ : i ≠ j) : ‖A i j‖ ≤ c := by
    exact (Finset.single_le_sum (f := fun j => ‖A i j‖) (by intros; positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖)
        (by intros; positivity) (Finset.mem_univ i))
  refine ⟨5 * c, ?_⟩
  rintro _ ⟨v,rfl⟩
  change -offForm A v / power6 v ≤ 5 * c
  rcases (power6_nonneg v).eq_or_lt with hv|hv
  · rw [← hv, div_zero]
    positivity
  exact (div_le_iff₀ hv).mpr (offForm_bound _ hc ha _)

lemma cost6_nonneg (A : SixArray) : 0 ≤ cost6 A := by
  have hh := le_ciSup (cost6_bounded A) (0 : SixVector)
  simpa [power6, cost6] using hh

theorem cost6_le_of_bound (A : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, -offForm A v ≤ c * power6 v) : cost6 A ≤ c := by
  apply ciSup_le
  intro v
  rcases (power6_nonneg v).eq_or_lt with hv|hv
  · rwa [← hv, div_zero]
  exact (div_le_iff₀ hv).mpr (h v)

lemma offForm_cost6 (A : SixArray) (v : SixVector) :
    -offForm A v ≤ cost6 A * power6 v := by
  rcases (power6_nonneg v).eq_or_lt with hv|hv
  · rw [← hv, power6_eq_zero hv.symm]
    simp [offForm]
  exact (div_le_iff₀ hv).mp (le_ciSup (cost6_bounded A) v)

theorem cost6_le_five (A : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i j, i ≠ j → ‖A i j‖ ≤ c) : cost6 A ≤ 5 * c :=
  cost6_le_of_bound A (by positivity) (offForm_bound _ hc ha)

theorem cost6_avg {ι : Type*} (s : Finset ι) (A : ι → SixArray) :
    cost6 (fun i j => 𝔼 u ∈ s, A u i j) ≤ 𝔼 u ∈ s, cost6 (A u) := by
  apply cost6_le_of_bound _ (Finset.expect_nonneg fun _ _ => cost6_nonneg _)
  intro v
  rw [offForm_avg, ← Finset.expect_neg_distrib, Finset.expect_mul]
  exact Finset.expect_le_expect fun u _ => offForm_cost6 _ _

theorem cost6_edge_le_one {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]
    (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (hu : U.Nonempty) (ξ : AddChar Γ ℂ) :
    cost6 (edgeSymbol π z a U ξ) ≤ 1 := by
  apply cost6_le_of_bound _ zero_le_one
  intro v
  have he := edge_square π z a hu ξ v
  rw [one_mul, neg_le_iff_add_nonneg, add_comm, he]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

lemma offForm_sub (A B : SixArray) (v : SixVector) :
    offForm (A - B) v = offForm A v - offForm B v := by
  unfold offForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp only [hij, Pi.sub_apply, mul_sub, Complex.sub_re,
    ite_true, ite_false, sub_zero]

lemma cost6_sub_le (A B : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, i ≠ j → ‖A i j - B i j‖ ≤ c) :
    cost6 A - cost6 B ≤ 5 * c := by
  apply sub_le_iff_le_add.mpr
  apply cost6_le_of_bound _ (add_nonneg (by positivity) (cost6_nonneg _))
  intro v
  have h1 := offForm_bound (A-B) hc h v
  rw [offForm_sub] at h1
  rw [add_mul]
  linarith [offForm_cost6 B v]

lemma cost6_lipschitz (A B : SixArray) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, i ≠ j → ‖A i j - B i j‖ ≤ c) :
    |cost6 A - cost6 B| ≤ 5 * c := by
  rw [abs_sub_le_iff]
  exact ⟨cost6_sub_le A B hc h, cost6_sub_le B A hc fun i j hij => by
    rw [norm_sub_rev]
    exact h i j hij⟩

end
end Seven
end

-- Major
section
open scoped BigOperators ComplexConjugate Classical
namespace Seven
noncomputable section

lemma phase_ones : phaseGram (fun _ => 1) = (fun _ _ => 1) := by
  funext i j
  simp [phaseGram]

lemma cost6_ones : cost6 (fun _ _ => 1) = 1 := by
  have h (v : SixVector) :
      offForm (fun _ _ => 1) v + power6 v = ‖∑ i, v i‖ ^ 2 := by
    simpa only [phase_ones, mul_one] using gram_square (fun _ => 1) v (by simp)
  apply le_antisymm
  · apply cost6_le_of_bound _ zero_le_one
    intro v
    have he := h v
    linarith [sq_nonneg ‖∑ i, v i‖]
  let v : SixVector := fun i => (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)
  have hv : (∑ i, v i) = 0 := by simp [v, Finset.sum_sub_distrib]
  have hp : 0 < power6 v := by
    apply lt_of_le_of_ne (power6_nonneg v)
    intro he
    have hf := congrFun (power6_eq_zero he.symm) 0
    simp [v] at hf
  have he := h v
  rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  exact le_of_mul_le_mul_right (by rw [one_mul]; linarith [offForm_cost6 (fun _ _ => 1) v]) hp

variable {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]

def trivialOn (Δ : AddSubgroup Γ) (ξ : AddChar Γ ℂ) : Prop :=
  ξ.compAddMonoidHom Δ.subtype = 0

omit [Fintype Γ] in
lemma trivialOn_apply {Δ : AddSubgroup Γ} {ξ : AddChar Γ ℂ}
    (h : trivialOn Δ ξ) {x : Γ} (hx : x ∈ Δ) : ξ x = 1 :=
  DFunLike.congr_fun (show ξ.compAddMonoidHom Δ.subtype = 0 from h) (⟨x,hx⟩ : Δ)

lemma trivialOn_density (Δ : AddSubgroup Γ) :
    (𝔼 ξ : AddChar Γ ℂ, if trivialOn Δ ξ then (1 : ℝ) else 0) =
      1 / (Fintype.card Δ : ℝ) := by
  have h (ξ : AddChar Γ ℂ) :
      (if trivialOn Δ ξ then (1 : ℝ) else 0) = (𝔼 u : Δ, ξ (u : Γ)).re := by
    change _ = (𝔼 u : Δ, (ξ.compAddMonoidHom Δ.subtype) u).re
    rw [AddChar.expect_eq_ite]
    by_cases he : trivialOn Δ ξ <;> simp [trivialOn] at he ⊢ <;> simp [he]
  simp_rw [h, ← Complex.re_expect]
  rw [Finset.expect_comm]
  have hz (u : Δ) : (u : Γ) = 0 ↔ u = 0 := ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  simp_rw [AddChar.expect_apply_eq_ite, hz, Fintype.expect_eq_sum_div_card]
  simp

def spectralPower (F : Fin 6 → Γ → ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  power6 (fun i => realTransform (F i) ξ)

def totalMass (F : Fin 6 → Γ → ℝ) : ℝ := ∑ i, ∑ x, F i x

lemma transform_trivialOn {Δ : AddSubgroup Γ} {ξ : AddChar Γ ℂ}
    (h : trivialOn Δ ξ) {f : Γ → ℝ} (hf : ∀ x, x ∉ Δ → f x = 0) :
    realTransform f ξ = ↑(∑ x, f x) := by
  unfold realTransform fiberFourier
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Δ
  · rw [trivialOn_apply h hx, mul_one]
  simp [hf x hx]

omit [Fintype Γ] in
lemma edge_trivialOn (π : R →+ Γ) (z : R) (a : Fin 6 → R) {U : Finset R}
    (hu : U.Nonempty) {Δ : AddSubgroup Γ} {ξ : AddChar Γ ℂ} (h : trivialOn Δ ξ)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z a i j u) ∈ Δ) :
    edgeSymbol π z a U ξ = (fun _ _ => 1) := by
  funext i j
  exact (Finset.expect_congr rfl fun u hU =>
    trivialOn_apply h (hd i j u hU)).trans (Finset.expect_const hu _)

def loss (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (F : Fin 6 → Γ → ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  cost6 (edgeSymbol π z a U ξ) * spectralPower F ξ

lemma corrected_on_major (π : R →+ Γ) (z : R) (a : Fin 6 → R) {U : Finset R}
    (hu : U.Nonempty) (F : Fin 6 → Γ → ℝ) {Δ : AddSubgroup Γ}
    (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z a i j u) ∈ Δ)
    {ξ : AddChar Γ ℂ} (h : trivialOn Δ ξ) :
    edgeForm π z a U F ξ + loss π z a U F ξ = totalMass F ^ 2 := by
  unfold edgeForm loss spectralPower
  rw [edge_trivialOn π z a hu h hd, cost6_ones, one_mul]
  have ht := gram_square (fun _ => 1) (fun i => realTransform (F i) ξ) (by simp)
  have he (i) : realTransform (F i) ξ = ↑(∑ x, F i x) := transform_trivialOn h (hs i)
  simp only [phase_ones, mul_one] at ht
  rw [ht]
  simp_rw [he, ← Complex.ofReal_sum]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

theorem principal_lower (π : R →+ Γ) (z : R) (a : Fin 6 → R) {U : Finset R}
    (hu : U.Nonempty) (F : Fin 6 → Γ → ℝ) {Δ : AddSubgroup Γ}
    (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z a i j u) ∈ Δ) :
    totalMass F ^ 2 / Fintype.card Δ ≤
      (𝔼 ξ, edgeForm π z a U F ξ) + 𝔼 ξ, loss π z a U F ξ := by
  rw [← Finset.expect_add_distrib, div_eq_mul_one_div, ← trivialOn_density,
    Finset.mul_expect]
  refine Finset.expect_le_expect fun ξ _ => ?_
  by_cases h : trivialOn Δ ξ
  · rw [ite_eq_left h, mul_one, corrected_on_major π z a hu F hs hd h]
  rw [ite_eq_right h, mul_zero]
  rw [add_comm, ← neg_le_iff_add_nonneg]
  exact offForm_cost6 _ _

lemma spectralPower_nonneg (F : Fin 6 → Γ → ℝ) (ξ : AddChar Γ ℂ) :
    0 ≤ spectralPower F ξ := power6_nonneg _

lemma spectralPower_eq (F : Fin 6 → Γ → ℝ) :
    (𝔼 ξ, spectralPower F ξ) = ∑ i, ∑ x, F i x ^ 2 := by
  unfold spectralPower power6
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold realTransform
  rw [fiber_fourier_parseval]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma spectralPower_of_indicator (F : Fin 6 → Γ → ℝ)
    (hF : ∀ i x, F i x = 0 ∨ F i x = 1) :
    (𝔼 ξ, spectralPower F ξ) = totalMass F := by
  rw [spectralPower_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rcases hF i x with he|he <;> rw [he] <;> norm_num

theorem edge_positive (π : R →+ Γ) (z : R) (a : Fin 6 → R) {U : Finset R}
    (hu : U.Nonempty) (F : Fin 6 → Γ → ℝ) {Δ : AddSubgroup Γ}
    (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z a i j u) ∈ Δ)
    {p : ℝ} (hp : 0 < p)
    (hm : (29/5 : ℝ) * p * Fintype.card Δ ≤ totalMass F)
    (hl : (𝔼 ξ, loss π z a U F ξ) ≤ 11/2 * p * totalMass F) :
    0 < 𝔼 ξ, edgeForm π z a U F ξ := by
  have hc : (0 : ℝ) < Fintype.card Δ := by positivity
  have ht : 0 < totalMass F := lt_of_lt_of_le (by positivity) hm
  have h := principal_lower π z a hu F hs hd
  have hlow : 29/5 * p * totalMass F ≤ totalMass F ^ 2 / Fintype.card Δ := by
    rw [le_div_iff₀ hc, mul_right_comm, sq]
    exact mul_le_mul_of_nonneg_right hm ht.le
  linarith only [h, hlow, hl, mul_pos hp ht]

end
end Seven
end

-- FiberDyadic
section
open scoped BigOperators
namespace Seven
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def upperMass (w y : Ω → ℝ) (u : ℝ) :=
  𝔼 ξ, if u ≤ y ξ then w ξ else 0

private lemma fiber_dyadic_step {K t C S : ℝ}
    (hK : 0 < K) (ht : 0 ≤ t) (hC : 0 ≤ C) (hS : 0 ≤ S) :
    8*K*t * (C*S/(K * Real.sqrt K)) + 32*C*S*t / Real.sqrt (2*K) ≤
      32*C*S*t / Real.sqrt K := by
  have hrt := Real.sqrt_pos.mpr hK
  have hs : 4 ≤ 3 * Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hp : 32*C*S*t / (Real.sqrt 2 * Real.sqrt K) ≤ 24*C*S*t / Real.sqrt K := by
    rw [div_le_div_iff₀ (by positivity) hrt]
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 8*C*S*t*Real.sqrt K by positivity)]
  exact (add_le_add_right hp _).trans_eq (by field_simp; ring)

private lemma fiber_dyadic_aux (w y : Ω → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    {K t C S D : ℝ} (hK : 0 < K) (ht : 0 < t) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (htail : ∀ v, K ≤ v → 4*v*t < D → upperMass w y (4*v*t) ≤ C*S/(v * Real.sqrt v))
    (n : ℕ) (hn : D ≤ 4*K*t * 2^n) :
    (𝔼 ξ, max 0 (min (y ξ) D - 4*K*t) * w ξ) ≤ 32*C*S*t / Real.sqrt K := by
  induction n generalizing K with
  | zero =>
    rw [pow_zero, mul_one] at hn
    have hz (ξ) : max 0 (min (y ξ) D - 4*K*t) = 0 :=
      max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hn))
    simp [hz]
    positivity
  | succ n ih =>
    by_cases h : 4*K*t < D
    · have hne : D ≤ 4*(2*K)*t * 2^n := hn.trans_eq (by rw [pow_succ]; ring)
      have hnext := ih (K := 2*K) (by positivity)
        (fun v hv => htail v (by linarith)) hne
      have hpt (ξ) : max 0 (min (y ξ) D - 4*K*t) * w ξ ≤
          8*K*t * (if 4*K*t ≤ y ξ then w ξ else 0) +
          max 0 (min (y ξ) D - 4*(2*K)*t) * w ξ := by
        by_cases hu : 4*K*t ≤ y ξ
        · rw [ite_eq_left hu, ← add_mul]
          apply mul_le_mul_of_nonneg_right _ (hw ξ)
          apply max_le
          · exact add_nonneg (by positivity) (le_max_left _ _)
          linarith only [le_max_right 0 (min (y ξ) D - 4*(2*K)*t),
            show 0 ≤ 4*K*t by positivity]
        · rw [ite_eq_right hu, mul_zero, zero_add, max_eq_left
            (sub_nonpos.mpr ((min_le_left _ _).trans (lt_of_not_ge hu).le)), zero_mul]
          exact mul_nonneg (le_max_left _ _) (hw ξ)
      refine (Finset.expect_le_expect fun ξ _ => hpt ξ).trans ?_
      rw [Finset.expect_add_distrib, ← Finset.mul_expect]
      exact (add_le_add (mul_le_mul_of_nonneg_left (htail K le_rfl h) (by positivity)) hnext).trans
        (fiber_dyadic_step hK ht.le hC hS)
    · have hz (ξ) : max 0 (min (y ξ) D - 4*K*t) = 0 :=
        max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (le_of_not_gt h)))
      simp [hz]
      positivity

theorem fiber_dyadic (w y : Ω → ℝ) (hw : ∀ ξ, 0 ≤ w ξ)
    {a ε K t C S D : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (ht : 0 < t)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (htot : (𝔼 ξ, w ξ) ≤ S)
    (hsmall : upperMass w y (a*t) ≤ ε*S)
    (htail : ∀ v, K ≤ v → 4*v*t < D → upperMass w y (4*v*t) ≤ C*S/(v * Real.sqrt v)) :
    (𝔼 ξ, min (y ξ) D * w ξ) ≤ (a + 4*K*ε + 32*C/Real.sqrt K) * S * t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D / (4*K*t)) (by norm_num : (1:ℝ) < 2)
  have hb := fiber_dyadic_aux w y hw hK ht hC hS htail n
    (((div_lt_iff₀ (by positivity)).mp hn).le.trans_eq (mul_comm _ _))
  have hpt (ξ) : min (y ξ) D * w ξ ≤
      a*t*w ξ + 4*K*t * (if a*t ≤ y ξ then w ξ else 0) +
      max 0 (min (y ξ) D - 4*K*t) * w ξ := by
    split
    · rw [← add_mul, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hw ξ)
      linarith only [le_max_right (0:ℝ) (min (y ξ) D - 4*K*t), mul_nonneg ha ht.le]
    · next hh =>
      rw [mul_zero, add_zero, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hw ξ)
      exact (min_le_left _ _).trans ((lt_of_not_ge hh).le.trans
        (le_add_of_nonneg_right (le_max_left _ _)))
  refine (Finset.expect_le_expect fun ξ _ => hpt ξ).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left htot (by positivity))
    (mul_le_mul_of_nonneg_left hsmall (by positivity))) hb).trans_eq (by ring)


def clippedEntry (A : SixArray) (D : ℝ) (i j : Fin 6) : ℝ :=
  if i = j then 0 else min ‖A i j‖ D

lemma clipped_nonneg (A : SixArray) {D : ℝ} (hD : 0 ≤ D) (i j : Fin 6) :
    0 ≤ clippedEntry A D i j := by
  unfold clippedEntry
  split
  · exact le_rfl
  · exact le_min (norm_nonneg _) hD

lemma cost6_clipped (A : SixArray) {D : ℝ} (hD : 0 ≤ D) (hc : cost6 A ≤ D) :
    cost6 A ≤ 5 * ∑ i, ∑ j, clippedEntry A D i j := by
  let Z := ∑ i, ∑ j, clippedEntry A D i j
  have hz : 0 ≤ Z := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    clipped_nonneg A hD i j
  by_cases he : D ≤ Z
  · exact hc.trans (he.trans (le_mul_of_one_le_left hz (by norm_num)))
  apply cost6_le_five A hz
  intro i j hij
  have h : clippedEntry A D i j ≤ Z :=
    (Finset.single_le_sum (f := clippedEntry A D i) (fun j _ => clipped_nonneg A hD i j)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, clippedEntry A D i j)
        (fun i _ => Finset.sum_nonneg fun j _ => clipped_nonneg A hD i j) (Finset.mem_univ i))
  rw [clippedEntry, ite_eq_right hij, min_le_iff] at h
  exact h.resolve_right he

variable {Γ R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]

def lowLoss (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (F : Fin 6 → Γ → ℝ) (D : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  if cost6 (edgeSymbol π z a U ξ) ≤ D then loss π z a U F ξ else 0

theorem low_loss_sum (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (F : Fin 6 → Γ → ℝ) {D X : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hs : ∀ i j, i ≠ j → ∀ d, (𝔼 ξ, min ‖edgeSymbol π z a U ξ i j‖ D *
      ‖realTransform (F d) ξ‖ ^ 2) ≤ X) :
    (𝔼 ξ, lowLoss π z a U F D ξ) ≤ 1080 * X := by
  let v (ξ : AddChar Γ ℂ) (i j d : Fin 6) :=
    clippedEntry (edgeSymbol π z a U ξ) D i j * ‖realTransform (F d) ξ‖^2
  have hv (i j d) : (𝔼 ξ, v ξ i j d) ≤ X := by
    by_cases he : i = j
    · simpa [v, clippedEntry, he] using hX
    · simpa [v, clippedEntry, he] using hs i j he d
  have hpt (ξ : AddChar Γ ℂ) :
      lowLoss π z a U F D ξ ≤ 5 * ∑ i, ∑ j, ∑ d, v ξ i j d := by
    unfold lowLoss
    split
    · next hc =>
      refine (mul_le_mul_of_nonneg_right (cost6_clipped _ hD hc)
        (spectralPower_nonneg F ξ)).trans_eq ?_
      simp only [spectralPower, power6, v, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (clipped_nonneg _ hD _ _) (sq_nonneg _))
  refine (Finset.expect_le_expect fun ξ _ => hpt ξ).trans ?_
  rw [← Finset.mul_expect]
  simp_rw [Finset.expect_sum_comm]
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun d _ => hv i j d) (show (0:ℝ) ≤ 5 by norm_num)).trans_eq
    (by simp; ring)


variable {κ : Type*} [Fintype κ]

def edgeLabels (π : R →+ Γ) (z : R) (a : Fin 6 → R) {U : Finset R}
    (e : κ ≃ ↥U) (i j : Fin 6) (w : κ) := π (z * (a j - a i) * (e w : R))

/-- The subtraction of one in the displacement contributes only one
character of modulus one, common to the whole unit box. -/
theorem edge_label_norm (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (e : κ ≃ ↥U) (i j : Fin 6) (ξ : AddChar Γ ℂ) :
    ‖edgeSymbol π z a U ξ i j‖ = ‖fiberMultiplier (edgeLabels π z a e i j) ξ‖ := by
  let d := z * (a j - a i)
  have he : edgeSymbol π z a U ξ i j =
      fiberMultiplier (edgeLabels π z a e i j) ξ / ξ (π d) := by
    rw [edgeSymbol, fiberMultiplier, Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      (Fintype.card_congr e).trans (Fintype.card_coe U)]
    have hh (u : R) : ξ (π (displacement z a i j u)) = ξ (π (d * u)) / ξ (π d) := by
      rw [displacement, mul_sub, mul_one, map_sub, AddChar.map_sub_eq_div]
    simp_rw [hh]
    rw [← Finset.sum_div, div_right_comm, ← fiber_sum_reindex e]
    rfl
  rw [he, norm_div, AddChar.norm_apply, div_one]

open scoped Classical

def fiberEvent (l : κ → Γ) (u : ℝ) : Finset (AddChar Γ ℂ) :=
  Finset.univ.filter fun ξ => u ≤ ‖fiberMultiplier l ξ‖

theorem edge_upper_mass (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (e : κ ≃ ↥U) (i j : Fin 6) (f : Γ → ℝ) (u : ℝ) :
    upperMass (fun ξ => ‖realTransform f ξ‖ ^ 2) (fun ξ => ‖edgeSymbol π z a U ξ i j‖) u =
      fiberWeight (fun x => (f x : ℂ)) (fiberEvent (edgeLabels π z a e i j) u) := by
  simp only [upperMass, edge_label_norm π z a e i j, realTransform, fiberWeight, fiberEvent,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem low_loss_dyadic (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (e : κ ≃ ↥U) (F : Fin 6 → Γ → ℝ)
    {u ε K t C S D : ℝ} (hu : 0 ≤ u) (hK : 0 < K) (ht : 0 < t)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (htot : ∀ d, ∑ x, F d x ^ 2 ≤ S)
    (hsmall : ∀ i j, i ≠ j → ∀ d,
      fiberWeight (fun x => (F d x : ℂ)) (fiberEvent (edgeLabels π z a e i j) (u*t)) ≤ ε*S)
    (htail : ∀ v, K ≤ v → 4*v*t < D → ∀ i j, i ≠ j → ∀ d,
      fiberWeight (fun x => (F d x : ℂ)) (fiberEvent (edgeLabels π z a e i j) (4*v*t)) ≤
        C*S/(v * Real.sqrt v)) :
    (𝔼 ξ, lowLoss π z a U F D ξ) ≤ 1080 * ((u + 4*K*ε + 32*C/Real.sqrt K) * S * t) := by
  refine low_loss_sum π z a U F hD (by positivity) ?_
  intro i j hij d
  refine fiber_dyadic _ _ (fun _ => sq_nonneg _) hu hK ht hC hS ?_ ?_ ?_
  · simpa only [realTransform, fiber_fourier_parseval, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] using htot d
  · rw [edge_upper_mass π z a e]
    exact hsmall i j hij d
  · intro v hv hvt
    rw [edge_upper_mass π z a e]
    exact htail v hv hvt i j hij d

end
end Seven
end

-- FiberClosure
section
open scoped BigOperators Classical
namespace Seven
noncomputable section

/-- The constants are fixed before the auxiliary residues or box size are chosen. -/
structure LowParameters (T C K₀ K u ε : ℝ) : Prop where
  large : K₀ ≤ K
  pos : 0 < K
  lower : 0 < u
  small : 0 < ε
  budget : 1080 * (u + 4*K*ε + 32*C/Real.sqrt K) * T ≤ 1/2

theorem low_parameters {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (K₀ : ℝ) :
    ∃ K u ε, LowParameters T C K₀ K u ε := by
  let u := 1 / (6480*T)
  let K := max K₀ (max 1 ((32*C/u)^2))
  have hu : 0 < u := by unfold u; positivity
  have hK : 0 < K := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hru : 32*C / u ≤ Real.sqrt K :=
    (Real.le_sqrt (by positivity) hK.le).mpr ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ : 32*C / Real.sqrt K ≤ u := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ hu).mp hru).trans_eq (mul_comm _ _)
  have h₂ : 4*K*(u/(4*K)) = u := mul_div_cancel₀ _ (by positivity)
  refine ⟨K,u,u/(4*K),le_max_left _ _,hK,hu,by positivity,?_⟩
  rw [h₂]
  calc
    _ ≤ 1080 * (u + u + u) * T := by gcongr
    _ = 1/2 := by dsimp only [u]; field_simp; ring

variable {Γ R κ : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R] [Fintype κ]

def highLoss (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (F : Fin 6 → Γ → ℝ) (D : ℝ) (ξ : AddChar Γ ℂ) : ℝ :=
  if D < cost6 (edgeSymbol π z a U ξ) then loss π z a U F ξ else 0

lemma loss_split (π : R →+ Γ) (z : R) (a : Fin 6 → R) (U : Finset R)
    (F : Fin 6 → Γ → ℝ) (D : ℝ) :
    (𝔼 ξ, loss π z a U F ξ) =
      (𝔼 ξ, highLoss π z a U F D ξ) + (𝔼 ξ, lowLoss π z a U F D ξ) := by
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun ξ _ => ?_
  rcases lt_or_ge D (cost6 (edgeSymbol π z a U ξ)) with h|h
  · simp [highLoss, lowLoss, h, h.not_ge]
  · simp [highLoss, lowLoss, h, h.not_gt]

omit [AddCommGroup Γ] in
lemma binary_mass (F : Fin 6 → Γ → ℝ) (hF : ∀ i x, F i x = 0 ∨ F i x = 1) (d : Fin 6) :
    (∑ x, F d x ^ 2) ≤ totalMass F := by
  have he (x) : F d x ^ 2 = F d x := by rcases hF d x with h|h <;> simp [h]
  simp_rw [he]
  exact Finset.single_le_sum (f := fun i => ∑ x, F i x) (fun i _ =>
    Finset.sum_nonneg fun x _ => by rcases hF i x with h|h <;> simp [h]) (Finset.mem_univ d)

theorem LowParameters.loss {T C K₀ K u ε : ℝ} (g : LowParameters T C K₀ K u ε)
    (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (e : κ ≃ ↥U) (F : Fin 6 → Γ → ℝ)
    {t S D p : ℝ} (ht : 0 < t) (htp : t ≤ T*p)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hD : 0 ≤ D) (hp : 0 ≤ p)
    (htot : ∀ d, ∑ x, F d x ^ 2 ≤ S)
    (hsmall : ∀ i j, i ≠ j → ∀ d,
      fiberWeight (fun x => (F d x : ℂ)) (fiberEvent (edgeLabels π z a e i j) (u*t)) ≤ ε*S)
    (htail : ∀ v, K₀ ≤ v → 4*v*t < D → ∀ i j, i ≠ j → ∀ d,
      fiberWeight (fun x => (F d x : ℂ)) (fiberEvent (edgeLabels π z a e i j) (4*v*t)) ≤
        C*S/(v * Real.sqrt v)) :
    (𝔼 ξ, lowLoss π z a U F D ξ) ≤ 1/2 * p * S := by
  refine (low_loss_dyadic π z a e F g.lower.le g.pos ht hC hS hD g.small.le htot
    hsmall (fun v hv => htail v (g.large.trans hv))).trans ?_
  have hu := g.lower
  have hε := g.small
  have hK := g.pos
  calc
    _ ≤ 1080 * ((u + 4*K*ε + 32*C/Real.sqrt K) * S * (T*p)) := by gcongr
    _ = (1080 * (u + 4*K*ε + 32*C/Real.sqrt K) * T) * p * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.budget hp) hS

theorem edge_of_high_bound {T C K₀ K u ε : ℝ} (g : LowParameters T C K₀ K u ε)
    (π : R →+ Γ) (z : R) (a : Fin 6 → R)
    {U : Finset R} (hu : U.Nonempty) (e : κ ≃ ↥U) (F : Fin 6 → Γ → ℝ)
    (hF : ∀ i x, F i x = 0 ∨ F i x = 1)
    {Δ : AddSubgroup Γ} (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ w ∈ U, π (displacement z a i j w) ∈ Δ)
    {t D p : ℝ} (ht : 0 < t) (htp : t ≤ T*p) (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 < p)
    (hm : (29/5 : ℝ) * p * Fintype.card Δ ≤ totalMass F)
    (hsmall : ∀ i j, i ≠ j → ∀ d,
      fiberWeight (fun x => (F d x : ℂ)) (fiberEvent (edgeLabels π z a e i j) (u*t)) ≤
        ε * totalMass F)
    (htail : ∀ v, K₀ ≤ v → 4*v*t < D → ∀ i j, i ≠ j → ∀ d,
      fiberWeight (fun x => (F d x : ℂ)) (fiberEvent (edgeLabels π z a e i j) (4*v*t)) ≤
        C * totalMass F / (v * Real.sqrt v))
    (hhigh : (𝔼 ξ, highLoss π z a U F D ξ) ≤ 5*p*totalMass F) :
    0 < 𝔼 ξ, edgeForm π z a U F ξ := by
  apply edge_positive π z a hu F hs hd hp hm
  rw [loss_split π z a U F D]
  have hS : 0 ≤ totalMass F := le_trans (by positivity) hm
  have hlow := g.loss π z a e F ht htp hC hS hD hp.le (binary_mass F hF) hsmall htail
  exact (add_le_add hhigh hlow).trans_eq (by ring)

end
end Seven
end

