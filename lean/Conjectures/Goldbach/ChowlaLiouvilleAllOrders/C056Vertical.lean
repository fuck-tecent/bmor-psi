import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0026
import Conjectures.Erdos.ProgressionsPort.G0027
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C037LocalSieve

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Transport.Flag
/-! # An abelian flag for a filtered subgroup of the trajectory group

At stage t the degree-j coefficient lies in the sum of the target
space and ambient filtration level max(t,j). Move the ambient level
to t+1 in descending order of j. Each step has a quotient of a single
homogeneous degree, even when the target filtration is smaller than the
one induced from the ambient group. -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

abbrev Orbit (F : NilpotentLieFiltration L s) :=
  F.PolynomialOrbit (fun _ : Unit => 1)

/-- Only inclusion, nesting, and the bracket condition are needed.
The target need not equal the induced filtration. -/
structure Target (F : NilpotentLieFiltration L s) where
  space : ℕ → Submodule ℚ L
  le : ∀ j, space j ≤ F.layer j
  mono : Antitone space
  bracket : ∀ {i j : ℕ} {x y : L}, x ∈ space i → y ∈ space j → ⁅x,y⁆ ∈ space (i+j)

def index (t k j : ℕ) := max j (if j < k then t else t+1)

namespace Target

variable (A : Target F) {t k i j : ℕ}

def cut (t k j : ℕ) : Submodule ℚ L :=
  A.space j ⊔ F.layer (index t k j)

theorem sub (t k j : ℕ) : A.space j ≤ A.cut t k j := le_sup_left

theorem ambient (t k j : ℕ) : A.cut t k j ≤ F.layer j :=
  sup_le (A.le j) (F.antitone (le_max_left _ _))

theorem nested (t k : ℕ) : Antitone (A.cut t k) := by
  intro i j hij
  apply sup_le_sup (A.mono hij)
  apply F.antitone
  unfold index
  split_ifs <;> omega

theorem down (t k j : ℕ) : A.cut t k j ≤ A.cut t (k+1) j := by
  apply sup_le_sup le_rfl
  apply F.antitone
  unfold index
  split_ifs <;> omega

theorem same (hjk : j ≠ k) (t : ℕ) : A.cut t k j = A.cut t (k+1) j := by
  unfold cut index
  split_ifs <;> first | rfl | omega

theorem higher (hkj : k < j) (t : ℕ) : A.cut t (k+1) j ≤ A.cut t k k := by
  rw [← A.same hkj.ne' t]
  exact A.nested _ _ hkj.le

theorem start : A.cut 1 2 = F.layer := by
  funext j
  have hj : index 1 2 j = max j 1 := by unfold index; split <;> omega
  rw [cut, hj]
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp [F.one_eq_top, show F.layer 0 = ⊤ from top_unique
      (F.one_eq_top ▸ F.antitone (by decide : 0 ≤ 1))]
  · rw [max_eq_left hj', sup_eq_right.mpr (A.le _)]

theorem transition (t : ℕ) : A.cut t 0 = A.cut (t+1) (t+2) := by
  funext j
  have h : index t 0 j = index (t+1) (t+2) j := by unfold index; split_ifs <;> omega
  rw [cut, cut, h]

theorem finish : A.cut s 0 = A.space := by
  funext j
  have hz : F.layer (index s 0 j) = ⊥ := by
    refine bot_unique ((F.antitone ?_).trans F.terminal.le)
    unfold index
    split_ifs <;> omega
  rw [cut, hz, sup_bot_eq]

private lemma bracket_bound {x y : L} (hx : x ∈ F.layer i) (hy : y ∈ F.layer j)
    (hxy : t ≤ i ∨ t ≤ j) {i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) :
    ⁅x,y⁆ ∈ F.layer (index t k (i'+j')) := by
  have hx' : x ∈ F.layer (max i 1) := by
    rcases le_total i 1 with hh | hh
    · rw [max_eq_right hh, F.one_eq_top]; trivial
    rwa [max_eq_left hh]
  have hy' : y ∈ F.layer (max j 1) := by
    rcases le_total j 1 with hh | hh
    · rw [max_eq_right hh, F.one_eq_top]; trivial
    rwa [max_eq_left hh]
  exact F.antitone (by unfold index; split_ifs <;> omega) (F.lie_mem hx' hy')

theorem lie_next {x y : L} (hx : x ∈ A.cut t k i) (hy : y ∈ A.cut t k j)
    (r : ℕ) : ⁅x,y⁆ ∈ A.cut t r (i+j) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc,e,he,rfl⟩ := Submodule.mem_sup.mp hy
  have ht (d) : t ≤ index t k d := by unfold index; split <;> omega
  have hi (d) : d ≤ index t k d := le_max_left _ _
  rw [add_lie, lie_add, lie_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (A.sub _ _ _ (A.bracket ha hc)) ?_)
    (Submodule.add_mem _ ?_ ?_)
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound (A.le _ ha) he (Or.inr (ht _)) le_rfl (hi _))
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound hb (A.le _ hc) (Or.inl (ht _)) (hi _) le_rfl)
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound hb he (Or.inl (ht _)) (hi _) (hi _))

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.Orbit
/-! # Graded subgroups of one-variable polynomial trajectories -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

abbrev Poly (L : Type*) [LieRing L] [LieAlgebra ℚ L] := VectorPolynomial Unit ℚ L
def monoIndex (n : ℕ) : Unit →₀ ℕ := Finsupp.single () n
def deg (a : Unit →₀ ℕ) : ℕ := Finsupp.weight (fun _ : Unit => (1:ℕ)) a

@[simp] theorem deg_monoIndex (n : ℕ) : deg (monoIndex n) = n := by
  simp [deg, monoIndex, Finsupp.weight_single]

@[simp] theorem monoIndex_deg (a : Unit →₀ ℕ) : monoIndex (deg a) = a := by
  apply Finsupp.ext
  intro i
  cases i
  simp [monoIndex, deg, Finsupp.weight_eq_sum]

def polySpace (W : ℕ → Submodule ℚ L) : Submodule ℚ (Poly L) := by
  refine { carrier := {p | ∀ α, coefficients p α ∈ W (deg α)},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro p q hp hq α
    simpa only [map_add, Finsupp.add_apply] using (W _).add_mem (hp α) (hq α)
  · intro α
    simp
  · intro c p hp α
    simpa only [map_smul, Finsupp.smul_apply] using (W _).smul_mem c (hp α)

theorem polySpace_mono {U V : ℕ → Submodule ℚ L} (h : ∀ j, U j ≤ V j) :
    polySpace U ≤ polySpace V := fun _ hp a => h _ (hp a)

theorem mono_mem {W : ℕ → Submodule ℚ L} (a : Unit →₀ ℕ) {x : L}
    (hx : x ∈ W (deg a)) : monomial (R := ℚ) a x ∈ polySpace W := by
  intro b
  by_cases he : a = b
  · subst b
    simpa using hx
  · simp [he]

theorem poly_bracket {U V : ℕ → Submodule ℚ L}
    (h : ∀ i j : ℕ, ∀ x ∈ U i, ∀ y ∈ U j, ⁅x,y⁆ ∈ V (i+j))
    {p q : Poly L} (hp : p ∈ polySpace U) (hq : q ∈ polySpace U) :
    ⁅p,q⁆ ∈ polySpace V := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  rw [lie_monomial]
  apply mono_mem
  rw [show deg (a+b) = deg a + deg b from map_add _ _ _]
  exact h _ _ _ (hp a) _ (hq b)

namespace Target

variable (A : Target F)

def flag (t k : ℕ) : Subgroup (Orbit F) where
  carrier := {g | g.log ∈ polySpace (A.cut t k)}
  one_mem' := (polySpace _).zero_mem
  inv_mem' := fun hg => (polySpace _).neg_mem hg
  mul_mem' := by
    intro a b ha hb
    let K : LieSubalgebra ℚ (Poly L) :=
      { polySpace (A.cut t k) with
          lie_mem' := fun hx hy => poly_bracket (U := A.cut t k) (V := A.cut t k)
            (fun _ _ _ hx _ hy => A.lie_next hx hy k) hx hy }
    exact lieBCH_mem K s (a := a.log) (b := b.log) ha hb

theorem mem_flag {g : Orbit F} {t k : ℕ} :
    g ∈ A.flag t k ↔ ∀ a, coefficients g.log a ∈ A.cut t k (deg a) := Iff.rfl

theorem flag_start : A.flag 1 2 = ⊤ := by
  refine top_unique fun g _ => ?_
  rw [A.mem_flag, A.start]
  exact (F.adapted_iff_coefficients _ _).mp g.adapted

theorem flag_transition (t : ℕ) : A.flag t 0 = A.flag (t+1) (t+2) := by
  ext g
  rw [A.mem_flag, A.mem_flag, A.transition]

def group : Subgroup (Orbit F) := A.flag s 0

theorem mem_group {g : Orbit F} : g ∈ A.group ↔ ∀ a, coefficients g.log a ∈ A.space (deg a) := by
  rw [group, A.mem_flag, A.finish]

theorem group_le (t k : ℕ) : A.group ≤ A.flag t k :=
  fun _ h => A.mem_flag.mpr fun a => A.sub _ _ _ (A.mem_group.mp h a)

theorem flag_down (t k : ℕ) : A.flag t k ≤ A.flag t (k+1) :=
  fun _ h => A.mem_flag.mpr fun a => A.down _ _ _ (A.mem_flag.mp h a)

theorem flag_bch (hs : 1 ≤ s) {t k : ℕ} {g h : Orbit F}
    (hg : g ∈ A.flag t (k+1)) (hh : h ∈ A.flag t (k+1)) :
    (g*h).log - (g.log+h.log) ∈ polySpace (A.cut t k) :=
  lieBCH_sub_add_mem_submodule hs (polySpace (A.cut t (k+1))) _
    (polySpace_mono (A.down t k))
    (fun _ hp _ hq => poly_bracket (fun _ _ _ hx _ hy => A.lie_next hx hy k) hp hq)
    g.log h.log hg hh

theorem flag_kernel {t k : ℕ} {g : Orbit F} (hg : g ∈ A.flag t (k+1)) :
    g ∈ A.flag t k ↔ coefficients g.log (monoIndex k) ∈ A.cut t k k := by
  constructor
  · exact fun h => by simpa using A.mem_flag.mp h (monoIndex k)
  intro h
  apply A.mem_flag.mpr
  intro a
  by_cases he : deg a = k
  · have haa : monoIndex k = a := by rw [← he, monoIndex_deg]
    rw [haa] at h
    rw [he]
    exact h
  rw [A.same he t]
  exact A.mem_flag.mp hg a

end Target
end Chowla.Transport
end
end

-- Chowla.Vertical.Scalar
/-! # Scalar projection of a one-variable vector polynomial -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators
namespace Chowla.Vertical
open Transport

theorem scalar_orbit {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : V →ₗ[ℚ] ℝ) (P : VectorPolynomial Unit ℚ V) {s : ℕ}
    (hd : DegreeLE (fun _ => 1) s P) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧ ∀ n : ℤ,
      L (eval (fun _ => (n:ℚ)) P) = Q.eval (n:ℝ) := by
  classical
  let f (a : Unit →₀ ℕ) := Polynomial.monomial (deg a) (L (coefficients P a))
  refine ⟨∑ a ∈ (coefficients P).support, f a,
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha =>
      (Polynomial.natDegree_monomial_le _).trans ((degreeLE_iff _ _ _).mp hd a ha)),?_⟩
  intro n
  have ha (a : Unit →₀ ℕ) : (a.prod fun _ i => (n:ℚ)^i) = (n:ℚ)^deg a := by
    conv_lhs => rw [← monoIndex_deg a]
    simp only [monoIndex,Finsupp.prod_single_index,pow_zero]
  conv_lhs => rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum,map_sum,eval_monomial,ha,map_smul,Polynomial.eval_finsetSum,
    f,Polynomial.eval_monomial]
  exact sum_congr rfl fun a _ => by simp [Rat.smul_def,mul_comm]

end Chowla.Vertical
end
end

-- Chowla.Vertical.Mean
/-! # Averaging an admissible family along a central circle -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open MeasureTheory

abbrev Angle := CircleFourier.Circle

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q : ℕ} {F : ℕ → X → ℂ}

def avg (f : X → ℂ) (x : X) := ∫ t : Angle, f (A.act t x) ∂circleHaar

def family (F : ℕ → X → ℂ) (n : ℕ) : X → ℂ := avg A (F n)

theorem avg_invariant (f : X → ℂ) (a : Angle) (x : X) :
    avg A f (A.act a x) = avg A f x := by
  simp only [avg, ← A.add_act]
  exact integral_add_right_eq_self (fun t => f (A.act t x)) a

theorem avg_const (c : ℂ) (x : X) : avg A (fun _ => c) x = c := by
  simp [avg]

theorem avg_norm {f : X → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖avg A f x‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x))))
    (integrable_const B) (ae_of_all circleHaar (fun t => hf (A.act t x)))

theorem along_continuous {f : X → ℂ} (hf : Continuous f) (x : X) :
    Continuous (fun t => f (A.act t x)) :=
  hf.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const))

theorem avg_sub_le {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    {x y : X} {B : ℝ} (h : ∀ t, ‖f (A.act t x) - g (A.act t y)‖ ≤ B) :
    ‖avg A f x - avg A g y‖ ≤ B := by
  rw [avg, avg, ← integral_sub (circle_integrable_of_continuous (along_continuous A hf x))
    (circle_integrable_of_continuous (along_continuous A hg y))]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x) - g (A.act t y))))
    (integrable_const B) (ae_of_all circleHaar h)

theorem allowed_lip (hf : LocalSieve.Allowed N Q dist F) {n : ℕ} (hn : n < N) :
    LipschitzWith (Q : ℝ≥0) (F n) := by
  obtain ⟨_,q,_,_,c,_,h⟩ := hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm_sub, sub_self, abs_zero, zero_add, NNReal.coe_natCast] using
    h n hn n hn rfl rfl x y

theorem allowed (hf : LocalSieve.Allowed N Q dist F) :
    LocalSieve.Allowed N Q dist (family A F) := by
  have hlip := fun n hn => (allowed_lip hf (n := n) hn).continuous
  obtain ⟨hb,q,hq,hQ,c,hc,h⟩ := hf
  refine ⟨fun n hn => avg_norm A (hb n hn), q,hq,hQ,c,hc,?_⟩
  intro n hn m hm h₁ h₂ x y
  refine avg_sub_le A (hlip n hn) (hlip m hm) fun t => ?_
  simpa only [(A.isometry_act t).dist_eq] using h n hn m hm h₁ h₂ (A.act t x) (A.act t y)

theorem expect_family {ι : Type*} (s : Finset ι) (f : ι → X → ℂ) (g : ι → X)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (𝔼 i ∈ s, (avg A (f i) (g i)).re) =
      ∫ t : Angle, (𝔼 i ∈ s, (f i (A.act t (g i))).re) ∂circleHaar := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    exact sum_congr rfl fun i hi =>
      (integral_re (circle_integrable_of_continuous (along_continuous A (hf i hi) (g i)))).symm
  · intro i hi
    exact circle_integrable_of_continuous (Complex.continuous_re.comp (along_continuous A (hf i hi) (g i)))

theorem avg_re_nonneg {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, 0 ≤ (f x).re) (x : X) :
    0 ≤ (avg A f x).re := by
  refine le_trans ?_ (integral_re
    (circle_integrable_of_continuous (along_continuous A hf x))).le
  exact integral_nonneg (fun _ => hn _)

/-- The same translate works across the entire trajectory. -/
theorem overall_translate (hf : LocalSieve.Allowed N Q dist F) (g : ℕ → X) :
    ∃ t : Angle, LocalLift.overall N (family A F) g ≤
      LocalLift.overall N F (fun n => A.act t (g n)) := by
  let m (t : Angle) := LocalLift.overall N F (fun n => A.act t (g n))
  have hc : Continuous m := by
    simp only [m, LocalLift.overall, expect_eq_sum_div_card, div_eq_inv_mul]
    exact continuous_const.mul (continuous_finsetSum _ (fun n hn =>
      Complex.continuous_re.comp (along_continuous A (allowed_lip hf (mem_range.mp hn)).continuous (g n))))
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨t, ?_⟩
  unfold LocalLift.overall family
  rw [expect_family A _ _ _ (fun n hn => (allowed_lip hf (mem_range.mp hn)).continuous)]
  have hm : ∀ u : Angle, m u ≤ m t := fun u => ht (Set.mem_univ u)
  have h := integral_mono (circle_integrable_of_continuous hc)
    (integrable_const (m t)) hm
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

end Chowla.Vertical
end
end

-- Chowla.Vertical.Freeze
/-! # A significant frozen discrepancy on a single long progression -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q p J : ℕ} {b : Fin p} {F : ℕ → X → ℂ}

theorem freeze (hp : p ≤ N) (hf : Allowed N Q dist F)
    (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ) (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (f : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a + q*t < length N b) ∧
      LipschitzWith (Q:ℝ≥0) f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      δ/4 ≤ ‖𝔼 t ∈ range M, (f (h (a+q*t)) - avg A f (h (a+q*t)))‖ := by
  let n (i : ℕ) := b.val + p*i
  let g (i : ℕ) := (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re
  have h₁ (i : ℕ) (hi : i < length N b) : g i ≤ 2 := by
    have hb := hf.1 (n i) (lt_length.mp hi)
    have h₂ := (Complex.abs_re_le_norm _).trans (avg_norm A hb (h i))
    have h₃ := (Complex.re_le_norm _).trans (hb (h i))
    unfold g
    linarith only [(abs_le.mp h₂).1,h₃]
  have h₂ : δ ≤ 𝔼 i ∈ range (length N b), g i := by
    simp only [g,expect_sub_distrib]
    exact hc
  have hl := fun i hi => allowed_lip hf (n:=n i) (lt_length.mp hi)
  obtain ⟨hb,q,hq,hq',c,ht,he⟩ := hf
  obtain ⟨a,M,hM,hsize,hsub,ha⟩ :=
    cell_progression b hJ hq c ht (length_pos hp b) g hδ h₁ h₂
  let f := F (n a)
  have ha' : a < length N b := by simpa using (hsub 0 hM).1
  refine ⟨a,M,q,f,hM,hq,hq',hsize,fun t ht => (hsub t ht).1,hl a ha',
    hb (n a) (lt_length.mp ha'),?_⟩
  let v := fun t => f (h (a+q*t)) - avg A f (h (a+q*t))
  have hdiff (t : ℕ) (ht : t ∈ range M) : g (a+q*t) ≤ (v t).re + δ/4 := by
    let i := a + q*t
    obtain ⟨hi,hi'⟩ := hsub t (mem_range.mp ht)
    have hn := lt_length.mp hi
    have hn' := lt_length.mp ha'
    have hmod : n i % q = n a % q := by
      dsimp [n,i]
      rw [Nat.add_mod, Nat.mul_mod p, Nat.add_mul_mod_self_left, ← Nat.mul_mod, ← Nat.add_mod]
    have hclose (y : X) : ‖F (n i) y - f y‖ ≤ δ/8 := by
      have hx := he (n i) hn (n a) hn' (congrArg Prod.fst hi') hmod y y
      rw [dist_self, add_zero] at hx
      have hw := grid_width hJ hn hn' (congrArg (fun w => w.2.1) hi')
      refine hx.trans ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr hJ)]
      linarith
    have hclose' := avg_sub_le A (hl i hi).continuous (hl a ha').continuous
      (x := h i) (y := h i) (fun t => hclose (A.act t (h i)))
    have h₃ := (Complex.abs_re_le_norm _).trans hclose'
    have h₄ := (Complex.abs_re_le_norm _).trans (hclose (h i))
    simp only [Complex.sub_re] at h₃ h₄
    change (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re ≤
      (f (h i) - avg A f (h i)).re + δ/4
    rw [Complex.sub_re]
    unfold f at *
    linarith only [(abs_le.mp h₃).1, (abs_le.mp h₄).2]
  have hmean := ha.trans (expect_le_expect hdiff)
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hM.ne')] at hmean
  refine le_trans ?_ (Complex.re_le_norm (𝔼 t ∈ range M, v t))
  rw [Complex.re_expect]
  linarith

end Chowla.Vertical
end
end

-- Chowla.Transport.Growth
/-! # The cost class used in the finite descent

The input dimension is at most p. The input heights and coefficient
bounds are at most exp p. Every cost below is at most exp of a fixed
polynomial in p, uniformly over all these inputs. -/

noncomputable section
noncomputable section
open OAI.Erdos3 Polynomial

namespace Chowla.Transport

def parameter (d H D : ℕ) : ℝ :=
  (d:ℝ)+1 + Real.log ((H:ℝ)+1) + (Real.log ((D:ℝ)+1) + Real.log ((D:ℝ)+1))

def productCap (C K d H D : ℕ) :=
  max D (max ⌈Real.exp ((parameter d H D + C)^C)⌉₊
    ⌈Real.exp ((parameter d H D + K)^K)⌉₊)

lemma parameter_bounds (d H D : ℕ) :
    1 ≤ parameter d H D ∧ (d:ℝ) ≤ parameter d H D ∧
    (H:ℝ) ≤ Real.exp (parameter d H D) ∧
    (D:ℝ)^2 ≤ Real.exp (parameter d H D) ∧
    (D:ℝ) ≤ Real.exp (parameter d H D) := by
  have hh := Real.log_nonneg (show 1 ≤ (H:ℝ)+1 by simp)
  have hd := Real.log_nonneg (show 1 ≤ (D:ℝ)+1 by simp)
  have h₁ : Real.log ((H:ℝ)+1) ≤ parameter d H D := by
    unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₂ : Real.log ((D:ℝ)+1) + Real.log ((D:ℝ)+1) ≤ parameter d H D := by
    unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₃ := Real.exp_le_exp.mpr h₁
  have h₄ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_log (by positivity)] at h₃
  rw [Real.exp_add, Real.exp_log (by positivity)] at h₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  · unfold parameter; linarith
  · linarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) D]
  · nlinarith [Nat.cast_nonneg (α := ℝ) D]

structure Data where
  d : ℕ
  H : ℕ
  D : ℕ
  p : ℝ
  hp : 0 ≤ p
  hd : (d:ℝ) ≤ p
  hh : (H:ℝ) ≤ Real.exp p
  hb : (D:ℝ) ≤ Real.exp p

def Cost (f : Data → ℕ) :=
  ∃ R : Polynomial ℕ, ∀ u : Data, (f u:ℝ) ≤ Real.exp (R.eval₂ (Nat.castRingHom ℝ) u.p)

namespace Cost
variable {f g : Data → ℕ}

theorem bound (h : Cost f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : Data, (f u:ℝ) ≤ Real.exp ((u.p + C)^C) := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget R
  exact ⟨C,hC,fun u => (hR u).trans (Real.exp_le_exp.mpr (h u.p u.hp))⟩

lemma down (hg : Cost g) (h : ∀ u, f u ≤ g u) : Cost f := by
  obtain ⟨R,hR⟩ := hg
  exact ⟨R, fun u => (Nat.cast_le.mpr (h u)).trans (hR u)⟩

private lemma le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

lemma const (a : ℕ) : Cost (fun _ => a) := by
  refine ⟨C a, fun u => ?_⟩
  simpa using (le_exp (a:ℝ))

lemma dim : Cost Data.d := by
  refine ⟨X, fun u => ?_⟩
  simpa using u.hd.trans (le_exp u.p)

lemma height : Cost Data.H := ⟨X, fun u => by simpa using u.hh⟩
lemma input : Cost Data.D := ⟨X, fun u => by simpa using u.hb⟩

lemma mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨R,hR⟩ := hf
  obtain ⟨S,hS⟩ := hg
  refine ⟨R+S, fun u => ?_⟩
  rw [Nat.cast_mul, eval₂_add, Real.exp_add]
  exact mul_le_mul (hR u) (hS u) (Nat.cast_nonneg _) (Real.exp_pos _).le

private lemma add_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.exp x + Real.exp y ≤ Real.exp (x+y+1) := by
  have h₁ := Real.exp_le_exp.mpr (show x ≤ x+y by linarith)
  have h₂ := Real.exp_le_exp.mpr (show y ≤ x+y by linarith)
  rw [Real.exp_add (x+y)]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (x+y)]

lemma add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨R,hR⟩ := hf
  obtain ⟨S,hS⟩ := hg
  refine ⟨R+S+1, fun u => ?_⟩
  rw [Nat.cast_add, eval₂_add, eval₂_add, eval₂_one]
  exact (add_le_add (hR u) (hS u)).trans
    (add_exp (natPolynomial_eval_nonneg R u.hp) (natPolynomial_eval_nonneg S u.hp))

lemma sup (hf : Cost f) (hg : Cost g) : Cost (fun u => max (f u) (g u)) :=
  (hf.add hg).down (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

lemma pow (hf : Cost f) (n : ℕ) : Cost (fun u => f u ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma dim_pow (hf : Cost f) : Cost (fun u => f u ^ u.d) := by
  obtain ⟨R,hR⟩ := hf
  refine ⟨X*R, fun u => ?_⟩
  rw [Nat.cast_pow, eval₂_mul, eval₂_X]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR u) _).trans
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u.hd
    (natPolynomial_eval_nonneg R u.hp))

private lemma rounded (a : ℕ) (hf : Cost f) :
    Cost (fun u => ⌈Real.exp ((parameter u.d u.H (f u) + a)^a)⌉₊) := by
  obtain ⟨R,hR⟩ := height.add (const 1)
  obtain ⟨S,hS⟩ := hf.add (const 1)
  let Q : Polynomial ℕ := (X+1+R+(S+S)+C a)^a
  refine ⟨Q+0+1, fun u => ?_⟩
  have hh := Real.log_le_log (by positivity) (hR u)
  have hd := Real.log_le_log (by positivity) (hS u)
  rw [Real.log_exp, Nat.cast_add, Nat.cast_one] at hh hd
  have hq : (parameter u.d u.H (f u) + a)^a ≤ Q.eval₂ (Nat.castRingHom ℝ) u.p := by
    simp only [Q, eval₂_pow, eval₂_add, eval₂_C, eval₂_X, eval₂_one, Nat.coe_castRingHom]
    apply pow_le_pow_left₀ (add_nonneg (zero_le_one.trans (parameter_bounds _ _ _).1)
      (Nat.cast_nonneg _))
    unfold parameter
    exact add_le_add (add_le_add (add_le_add (add_le_add u.hd le_rfl) hh)
      (add_le_add hd hd)) le_rfl
  rw [eval₂_add, eval₂_add, eval₂_zero, eval₂_one]
  apply (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
  exact (add_le_add (Real.exp_le_exp.mpr hq) (Real.exp_zero.ge)).trans
    (add_exp (natPolynomial_eval_nonneg Q u.hp) le_rfl)

lemma product (C K : ℕ) (hf : Cost f) :
    Cost (fun u => productCap C K u.d u.H (f u)) :=
  hf.sup ((rounded C hf).sup (rounded K hf))

end Cost
end Chowla.Transport
end
end

-- Chowla.Vertical.Summand
/-! # Extracting one summand from a uniformly approximated average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {Ω J : Type*} [Fintype J] {S : Finset Ω} {δ M : ℝ}

theorem one_norm (S : Finset Ω) (g : Ω → ℂ) :
    ‖finiteCorrelation S (fun _ => 1) g‖ = ‖𝔼 t ∈ S, g t‖ := by
  have h : (𝔼 t ∈ S, star (g t)) = star (𝔼 t ∈ S, g t) := by
    simp [Finset.expect, star_sum]
  simp only [finiteCorrelation, one_mul, h, norm_star]

theorem biased_summand (hS : S.Nonempty) (f : Ω → ℂ) (v : J → Ω → ℂ)
    (hδ : 0 < δ) (hM : 0 < M) (hcard : (Fintype.card J : ℝ) ≤ M)
    (herr : ∀ t ∈ S, ‖(∑ j, v j t) - f t‖ ≤ δ / 2)
    (hbias : δ ≤ ‖𝔼 t ∈ S, f t‖) :
    ∃ j, δ / (2*M) ≤ ‖𝔼 t ∈ S, v j t‖ := by
  have h := exists_correlating_summand hS (fun _ => 1) f v hδ hM hcard
    (fun _ _ => by simp) herr
  simpa only [one_norm] using h (by rwa [one_norm])

end Chowla.Vertical
end
end

-- Chowla.Vertical.Circle
/-! # The nonconstant part of a central circle average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open MeasureTheory

variable {X Ω : Type*} [PseudoMetricSpace X] {m : ℕ}

def cap (O δ : ℝ) := (O + 1)^3 / δ^3 + 2

theorem cap_pos {O δ : ℝ} (ho : 0 ≤ O) (hδ : 0 < δ) :
    0 < cap O δ := by unfold cap; positivity

theorem zero_mem (hm : 0 < m) : (0:ℤ) ∈ fejerFrequencies m :=
  mem_image.mpr ⟨(⟨0,hm⟩,⟨0,hm⟩),mem_univ _,sub_self _⟩

theorem zero_coefficient (hm : 0 < m) : fejerCoefficient m 0 = 1 := by
  have hd : univ.filter (fun t : Fin m × Fin m => fejerPairFrequency t = 0) =
      (univ : Finset (Fin m)).diag := by
    ext ⟨i,j⟩
    simp [fejerPairFrequency, sub_eq_zero, Fin.ext_iff]
  rw [fejerCoefficient, hd, diag_card, card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr hm.ne')]

variable (A : IsometricCircleAction X)

theorem zero_component (hm : 0 < m) (f : X → ℂ) (x : X) :
    A.component m 0 f x = avg A f x := by
  let := A.toAddAction
  change (fejerCoefficient m 0 : ℂ) *
    (∫ t : Angle, character ((-(-0:ℤ)) • t) * f (A.act t x) ∂circleHaar) = _
  simp only [zero_coefficient hm, Complex.ofReal_one, neg_zero, zero_smul,
    character_zero, one_mul, avg]

theorem sum_nonzero (hm : 0 < m) (f : X → ℂ) (x : X) :
    ∑ j : (fejerFrequencies m).erase 0, A.component m j.val f x =
      A.smooth m f x - avg A f x := by
  rw [sum_coe_sort _ (fun j => A.component m j f x), eq_sub_iff_add_eq,
    ← zero_component A hm, sum_erase_add _ _ (zero_mem hm), A.smooth_eq_sum]

/-- The nonconstant Fejér terms have a large component whenever
subtracting the central mean changes a finite average significantly. -/
theorem circle_frequency {D L : ℝ≥0} (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {S : Finset Ω} (hs : S.Nonempty) (x : Ω → X) {f : X → ℂ}
    (hf : LipschitzWith L f) (hb : ∀ y, ‖f y‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hc : δ ≤ ‖𝔼 i ∈ S, (f (x i) - avg A f (x i))‖) :
    ∃ (k : ℤ) (v : X → ℂ), k ≠ 0 ∧ |(k:ℝ)| ≤ cap (L * (D:ℝ)) (δ/2) ∧
      LipschitzWith L v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      δ / (2 * (cap (L * (D:ℝ)) (δ/2))^2) ≤ ‖𝔼 i ∈ S, v (x i)‖ := by
  let O := (L:ℝ) * D
  have hO : 0 ≤ O := by unfold O; positivity
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨m,hm,hcut,hmax⟩ := exists_fejer_cutoff hO hδ'
  let J := (fejerFrequencies m).erase 0
  have hcard : (Fintype.card ↥J : ℝ) ≤ (cap O (δ/2))^2 := by
    rw [Fintype.card_coe]
    have h₁ : J.card ≤ m^2 := (card_erase_le ..).trans (card_fejerFrequencies_le m)
    refine (Nat.cast_le.mpr h₁).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmax 2
  have he (y : X) : ‖A.smooth m f y - f y‖ ≤ δ/2 := by
    refine (A.smooth_error hm hf.continuous hO
      (show 0 < (δ/2) / (2 * (O+1)) by positivity) ?_ y).trans
        (fejer_error_le_of_cutoff hO hδ' hm hcut)
    intro t z
    rw [← dist_eq_norm, show O * ‖t‖ = (L:ℝ) * (D * ‖t‖) from mul_assoc ..]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd t z) L.coe_nonneg)
  have herr (i : Ω) (_hi : i ∈ S) :
      ‖(∑ j : J, A.component m j.val f (x i)) - (f (x i) - avg A f (x i))‖ ≤ δ/2 := by
    rw [sum_nonzero A hm, sub_sub_sub_cancel_right]
    exact he _
  obtain ⟨j,hj⟩ := biased_summand hs _ (fun j : J => fun i => A.component m j.val f (x i))
    hδ (pow_pos (cap_pos hO hδ') 2) hcard herr hc
  have hmem := mem_erase.mp j.property
  have hfreq : |(j.val:ℝ)| < m := by exact_mod_cast abs_lt_of_mem_fejerFrequencies hmem.2
  refine ⟨-j.val,A.component m j.val f, neg_ne_zero.mpr hmem.1, ?_,
    A.component_lipschitz hm _ hf, ?_, A.component_character _ _ _,hj⟩
  · rw [Int.cast_neg, abs_neg]
    exact hfreq.le.trans hmax
  · simpa using A.component_norm_le hm j.val (f:=f) (B:=1) (by simpa using hb)

end Chowla.Vertical
end
end

-- Chowla.Vertical.Torus
/-! # A polynomial-size Fejér expansion on a fixed-dimensional central torus

The frequencies and the indexing set work simultaneously for all
observables with the prescribed bounds. Each summand inherits every
equivariance commuting with the torus action.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

def height (d : ℕ) (O δ : ℝ) := cap O (δ / (d+1))

theorem height_pos (d : ℕ) {O δ : ℝ} (h : 0 ≤ O) (hδ : 0 < δ) :
    0 < height d O δ := cap_pos h (by positivity)

/-- The frequency bound is cubic in the Lipschitz constant, the orbit
speed, and the inverse tolerance. The number of summands is at most
the frequency bound raised to twice the torus dimension. -/
theorem torus (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (ν : J → ι → ℤ) (V : J → (X → ℂ) → X → ℂ),
        (Fintype.card J : ℝ) ≤
          (height (Fintype.card ι) (L * (D:ℝ)) δ)^(2 * Fintype.card ι) ∧
        (∀ j i, |(ν j i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) δ) ∧
        ∀ f : X → ℂ, LipschitzWith L f → (∀ y, ‖f y‖ ≤ 1) →
          (∀ j, LipschitzWith L (V j f) ∧ ∀ y, ‖V j f y‖ ≤ 1) ∧
          (∀ j i (t : Angle) y, V j f ((A i).act t y) = character (ν j i • t) * V j f y) ∧
          (∀ (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
            (∀ y, f (g y) = z * f y) → ∀ j y, V j f (g y) = z * V j f y) ∧
          ∀ y, ‖(∑ j, V j f y) - f y‖ ≤ δ := by
  classical
  let s := (univ : Finset ι).toList
  have hs : s.length = Fintype.card ι := by simp [s]
  have hi (i : ι) : ∃ t : Fin s.length, s.get t = i :=
    List.mem_iff_get.mp (by simp [s])
  choose u hu using hi
  let O := (L:ℝ)*D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (s.length + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN,hcut,hcap⟩ := exists_fejer_cutoff hO hε
  have hmax : (N:ℝ) ≤ height (Fintype.card ι) O δ := by rw [←hs]; exact hcap
  let J := Fin s.length → FejerChoice N
  let ν (j : J) (i : ι) := -(j (u i) : ℤ)
  let V (j : J) := iteratedCircleComponent N A s (fun r => (j r : ℤ))
  refine ⟨J,inferInstance,ν,V,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_fejerChoices N s.length)).trans ?_
    rw [Nat.cast_pow,hs]
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hmax _
  · intro j i
    have h : |(j (u i) : ℤ)| < (N:ℤ) := abs_lt_of_mem_fejerFrequencies (j (u i)).property
    simp only [ν, Int.cast_neg, abs_neg]
    exact (show |((j (u i) : ℤ):ℝ)| ≤ N by exact_mod_cast h.le).trans hmax
  · intro f hf hb
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      refine ⟨iteratedCircleComponent_lipschitz hN A s _ hf, ?_⟩
      have h := iteratedCircleComponent_norm_le hN A s (fun r => (j r : ℤ)) (B:=1)
        (f:=f) (by simpa using hb)
      simpa only [NNReal.coe_one] using h
    · intro j i t x
      have h := iteratedCircleComponent_character N A s (fun r => (j r : ℤ))
        (fun i _ j _ => hc i j) f (u i) t x
      rw [hu i] at h
      exact h
    · intro g z hg hz j
      exact iteratedCircleComponent_equivariant N A s _ g z (fun i _ => hg i) hz
    · intro y
      have hη : 0 < ε / (2*(O+1)) := by positivity
      unfold V
      rw [← iteratedCircleSmooth_eq_sum hN A s hf y]
      refine (iteratedCircleSmooth_orbit_error hN A s hf hη
        (fun i _ => hd i) y).trans ?_
      refine (mul_le_mul_of_nonneg_left (fejer_error_le_of_cutoff hO hε hN hcut)
        (Nat.cast_nonneg _)).trans ?_
      unfold ε
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

end Chowla.Vertical
end
end

-- Chowla.Vertical.WeightedTorus
/-! # Common torus frequency on weighted subintervals -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι Ω V J : Type*} [Fintype J]

/-- Uniform approximation of a test only costs its error times the
total mass. Individual weights may be arbitrarily large. -/
theorem weighted_component (S : Finset Ω) (w u : Ω → ℂ) (v : J → Ω → ℂ)
    {δ B M : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hM : 0 < M)
    (hm : (Fintype.card J : ℝ) ≤ M) (hw : ∑ i ∈ S, ‖w i‖ ≤ B)
    (he : ∀ i ∈ S, ‖(∑ j, v j i) - u i‖ ≤ δ/2)
    (hc : δ*B ≤ ‖∑ i ∈ S, w i * u i‖) :
    ∃ j, δ*B/(2*M) ≤ ‖∑ i ∈ S, w i * v j i‖ := by
  let r := fun j => ∑ i ∈ S, w i * v j i
  have he' : ‖(∑ j, r j) - ∑ i ∈ S, w i * u i‖ ≤ B * (δ/2) := by
    unfold r
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ δ/2))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
  have hr : δ*B/2 ≤ ∑ j, ‖r j‖ := by
    have h := norm_le_norm_add_norm_sub (∑ j, r j) (∑ i ∈ S, w i * u i)
    linarith only [h,hc,he',norm_sum_le univ r]
  have hn : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hr
    exact (not_lt_of_ge hr) (by positivity)
  have hsmall : (∑ _j : J, δ*B/(2*M)) ≤ δ*B/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ δ*B/(2*M))).trans_eq ?_
    field_simp
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le hn (hsmall.trans hr)
  exact ⟨j,hj⟩

theorem large_colour [Fintype V] [Nonempty V] (c : V → J) {M : ℝ}
    (hm : (Fintype.card J:ℝ) ≤ M) :
    ∃ (j : J) (W : Finset V), W.Nonempty ∧ (Fintype.card V:ℝ) ≤ M * W.card ∧
      ∀ t ∈ W, c t = j := by
  classical
  have hJ : Nonempty J := Nonempty.map c inferInstance
  let w := fun j => univ.filter (fun t => c t = j)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (w j).card) univ_nonempty
  have hs : Fintype.card V ≤ Fintype.card J * (w j).card := calc
    Fintype.card V = ∑ t : V, (1:ℕ) := by simp
    _ = ∑ i : J, ∑ _ ∈ w i, (1:ℕ) :=
      (sum_fiberwise_of_maps_to (fun v _ => mem_univ (c v)) _).symm
    _ ≤ ∑ _i : J, (w j).card := sum_le_sum fun i hi => by simpa using hj i hi
    _ = _ := by simp
  have hn : (w j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hs
    exact Fintype.card_pos.not_ge hs
  refine ⟨j,w j,hn,?_,fun t ht => (mem_filter.mp ht).2⟩
  have hreal : (Fintype.card V:ℝ) ≤ (Fintype.card J:ℝ) * (w j).card := by exact_mod_cast hs
  exact hreal.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

variable [Fintype ι] [PseudoMetricSpace X] [Fintype V] [Nonempty V]

def count (d : ℕ) (O δ : ℝ) := (height d O (δ/2))^(2*d)

/-- Each vertex can carry its own weighted interval, orbit and
observable. Both extraction costs are explicit, independent of the
number of vertices and of the number of points on an interval. -/
theorem common_frequency (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (B : V → ℝ) (hB : ∀ v, 0 < B v)
    (S : V → Finset Ω) (w : V → Ω → ℂ) (x : V → Ω → X)
    (F : V → X → ℂ) (hl : ∀ v, LipschitzWith L (F v)) (hb : ∀ v y, ‖F v y‖ ≤ 1)
    (hw : ∀ v, ∑ i ∈ S v, ‖w v i‖ ≤ B v)
    (hu : ∀ v, δ*B v ≤ ‖∑ i ∈ S v, w v i * F v (x v i)‖) :
    ∃ (ν : ι → ℤ) (W : Finset V) (G : V → X → ℂ),
      W.Nonempty ∧ (Fintype.card V:ℝ) ≤ count (Fintype.card ι) (L * (D:ℝ)) δ * W.card ∧
      (∀ i, |(ν i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) (δ/2)) ∧
      (∀ v, LipschitzWith L (G v) ∧ ∀ y, ‖G v y‖ ≤ 1) ∧
      (∀ v i (t : Angle) y, G v ((A i).act t y) = character (ν i • t) * G v y) ∧
      (∀ v (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
        (∀ y, F v (g y) = z * F v y) → ∀ y, G v (g y) = z * G v y) ∧
      ∀ v ∈ W, δ*B v/(2*count (Fintype.card ι) (L * (D:ℝ)) δ) ≤
        ‖∑ i ∈ S v, w v i * G v (x v i)‖ := by
  obtain ⟨J,inst,ν,U,hcard,hfreq,hU⟩ := torus A hc hd L (show 0 < δ/2 by positivity)
  let R := count (Fintype.card ι) (L * (D:ℝ)) δ
  have hR : 0 < R := pow_pos (height_pos _ (mul_nonneg L.coe_nonneg D.coe_nonneg)
    (by positivity : 0 < δ/2)) _
  have hgood (v : V) := hU (F v) (hl v) (hb v)
  have pick (v : V) : ∃ j : J, δ*B v/(2*R) ≤
      ‖∑ i ∈ S v, w v i * U j (F v) (x v i)‖ :=
    weighted_component (S v) (w v) (fun i => F v (x v i))
      (fun j i => U j (F v) (x v i)) hδ (hB v) hR hcard (hw v)
      (fun i _ => (hgood v).2.2.2 (x v i)) (hu v)
  choose c hchoose using pick
  obtain ⟨j,W,hn,hm,hconst⟩ := large_colour c hcard
  exact ⟨ν j, W, fun v => U j (F v), hn,hm,hfreq j,fun v => (hgood v).1 j,
    fun v => (hgood v).2.1 j, fun v g z hg hz => (hgood v).2.2.1 g z hg hz j,
    fun v hv => hconst v hv ▸ hchoose v⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.Extract
/-! # A vertical character from a local discrepancy -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]

/-- A local discrepancy supplies a single, genuine character on a long
progression inside the original line, at explicit polynomial cost. -/
theorem extract (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p J : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ cap (Q * (D:ℝ)) (δ/4/2) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      (δ/4) / (2 * (cap (Q * (D:ℝ)) (δ/4/2))^2) ≤
        ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  obtain ⟨a,M,q,f,hM,hq,hq',hsize,hline,hl,hb,hfrozen⟩ := freeze A hp hf h hδ hJ hgrid hc
  obtain ⟨k,v,hk,hcap,hv,hunit,hchar,hbias⟩ :=
    circle_frequency A hd (nonempty_range_iff.mpr hM.ne') (fun i => h (a+q*i)) hl hb
      (div_pos hδ (by norm_num : (0:ℝ)<4)) hfrozen
  rw [NNReal.coe_natCast] at hcap hbias
  exact ⟨a,M,q,k,v,hM,hq,hq',hsize,hline,hk,hcap,hv,hunit,hchar,hbias⟩

end Chowla.Vertical
end
end

-- Chowla.Vertical.ExtractExp
/-! # Explicit costs for the local circle extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Budget

variable {x y : ℝ}

theorem mesh {Q : ℕ} (hx : 3 ≤ x) (hQ : (Q:ℝ) ≤ x) :
    ∃ J : ℕ, 0 < J ∧ 8*(Q:ℝ) ≤ x⁻¹*J ∧ (J:ℝ) ≤ x^4 := by
  have hp : 0 < x := by linarith
  let J := ⌈8*x^2⌉₊
  have hJ : 8*x^2 ≤ (J:ℝ) := Nat.le_ceil _
  refine ⟨J, Nat.cast_pos.mp ((show 0 < 8*x^2 by positivity).trans_le hJ), ?_, ?_⟩
  · rw [← div_eq_inv_mul, le_div_iff₀ hp]
    apply le_trans _ hJ
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hp.le
  · have h₂ : 9 ≤ x^2 := by nlinarith
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*x^2)).le.trans ?_
    nlinarith only [h₂,mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]

theorem cutoff (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    cap y (x⁻¹/4/2) ≤ x^19 := by
  have hp : 0 < x := by linarith
  have h₂ : 9 ≤ x^2 := by nlinarith
  have h₁ : y + 1 ≤ x^3 := by
    nlinarith only [h,h₂,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₃ : (x⁻¹/4/2)⁻¹ ≤ x^3 := by
    rw [inv_div, div_div_eq_mul_div, div_inv_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le,hp]
  rw [cap, div_eq_mul_inv, ← inv_pow]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₃ 3) (by positivity) (by positivity)) le_rfl).trans ?_
  have h₄ := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 0 ≤ 18 by decide)
  rw [pow_zero] at h₄
  nlinarith only [h₄,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le 18)]

theorem bias (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    (x^41)⁻¹ ≤ (x⁻¹/4)/(2 * (cap y (x⁻¹/4/2))^2) := by
  have hp : 0 < x := by linarith
  have hc := cap_pos hy (by positivity : 0 < x⁻¹/4/2)
  have h₂ : 8 ≤ x^2 := by nlinarith
  rw [div_div]
  have ht : 4 * (2*(cap y (x⁻¹/4/2))^2) ≤ x^40 := calc
    _ = 8 * (cap y (x⁻¹/4/2))^2 := by ring
    _ ≤ x^2 * (x^19)^2 :=
      mul_le_mul h₂ (pow_le_pow_left₀ hc.le (cutoff hx hy h) _) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  refine le_trans ?_ (div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity) ht)
  exact le_of_eq (by field_simp)

theorem length_cost (hx : 3 ≤ x) {Q J q M H T : ℕ} (hQ : (Q:ℝ) ≤ x)
    (hJ : (J:ℝ) ≤ x^4) (hq : q ≤ Q) (hH : H ≤ T)
    (hs : x⁻¹*T ≤ 4 * (Q:ℝ) * J * q * M) :
    (x^41)⁻¹ * H ≤ M := by
  have hp : 0 < x := by linarith
  have h₂ : 4 ≤ x^2 := by nlinarith
  have ht : 4 * (Q:ℝ) * J * q ≤ x^40 := calc
    _ ≤ x^2 * x * x^4 * x :=
      mul_le_mul (mul_le_mul (mul_le_mul h₂ hQ (by positivity) (sq_nonneg _))
        hJ (by positivity) (by positivity)) ((Nat.cast_le.mpr hq).trans hQ)
          (by positivity) (by positivity)
    _ = x^8 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hm := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (inv_nonneg.mpr hp.le)).trans
    (hs.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul, div_le_iff₀ hp] at hm
  exact hm.trans_eq (by ring)

end Budget

open LocalSieve Minimax LocalLift Real

variable {X : Type*} [PseudoMetricSpace X]

/-- All three losses are bounded by a factor of exp(41 r), including
the length lost at the freezing step. -/
theorem extract_exp (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) (H : ℕ) (hH : H ≤ length N b)
    {r : ℝ} (hr : 2 ≤ r) (hQ : (Q:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp r)
    (hc : exp (-r) ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      exp (-(41*r)) * H ≤ M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ exp (41*r) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      exp (-(41*r)) ≤ ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  have hx : 3 ≤ exp r := by linarith only [hr,Real.add_one_le_exp r]
  have hy := mul_nonneg (Nat.cast_nonneg Q) D.coe_nonneg
  have hprod : (Q:ℝ)*D ≤ (exp r)^2 := (mul_le_mul hQ hD D.coe_nonneg
    (exp_nonneg r)).trans_eq (sq _).symm
  obtain ⟨J,hJ,hgrid,hJ'⟩ := Budget.mesh hx hQ
  rw [exp_neg] at hc
  obtain ⟨a,M,q,k,v,hM,hq,hq',hs,hi,hk,hw,hl,hu,hv,hb⟩ :=
    extract A hd hp hf h (inv_pos.mpr (exp_pos r)) hJ hgrid hc
  have he : exp (41*r) = (exp r)^41 := by simpa using Real.exp_nat_mul r 41
  rw [exp_neg,he]
  exact ⟨a,M,q,k,v,hM,hq,hq',Budget.length_cost hx hQ hJ' hq' hH hs,hi,hk,
    hw.trans ((Budget.cutoff hx hy hprod).trans (pow_le_pow_right₀ (by linarith) (by decide))),
    hl,hu,hv,(Budget.bias hx hy hprod).trans hb⟩

end Chowla.Vertical
end
end

-- Chowla.OrbitReduction.Triangular
/-! # Triangularity for a single lattice correction

We use the filtration by Lie layers on the whole polynomial Lie algebra.
A right correction in layer k affects the logarithm additively in the
quotient by layer k+1, coefficient by coefficient.
-/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}

theorem log_mul_remainder (p q : F.PolynomialOrbit w) {k : ℕ}
    (h : ∀ α, coefficients q.log α ∈ F.layer k) (α : σ →₀ ℕ) :
    coefficients (p*q).log α - (coefficients p.log α + coefficients q.log α) ∈
      F.layer (k+1) := by
  let P : NilpotentLieFiltration (VectorPolynomial σ ℚ M) s := F.polynomialFiltration
  have hp : p.log ∈ P.layer 1 := by rw [P.one_eq_top]; exact Submodule.mem_top
  have hq : q.log ∈ P.layer k := h
  have hr := lieBCH_sub_add_mem P.lowerCentralSeries_eq_bot
    (P.layerIdeal (k+1)) p.log q.log (by
      change ⁅p.log, q.log⁆ ∈ P.layer (k+1)
      simpa only [Nat.add_comm 1 k] using P.lie_mem hp hq)
  change (p*q).log - (p.log + q.log) ∈ F.polynomialLayer (k+1) at hr
  simpa only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] using hr α

/-- A monomial in a single adapted direction gives a valid orbit. -/
def shift (F : NilpotentLieFiltration M s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (v : M) (h : v ∈ F.layer (Finsupp.weight w α)) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial α v)
    ((F.mem_adaptedSubmodule w _).mp (F.monomial_mem_adaptedSubmodule w α h))

@[simp] theorem shift_log (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) :
    (shift F w α v h).log = monomial α v := rfl

theorem eval_shift (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x (shift F w α v h)).coord =
      (α.prod fun i n => x i ^ n) • v := by
  rw [polynomialOrbitEval_coord, shift_log, eval_monomial]
  simp only [Finsupp.prod, ← Int.cast_pow, ← Int.cast_prod, Int.cast_smul_eq_zsmul]

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Axis
/-! # Reducing one coordinate without changing earlier coordinates -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

/-- A sorted basis indexed by layer, with a common step along all axes
contained in the given subgroup. -/
structure Grid (F : NilpotentLieFiltration M s) (b : Basis (Fin d) ℝ M)
    (Γ : Subgroup F.Group) (ω : Fin d → ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  sorted : Monotone ω
  enters : ∀ j (t : ℝ), t • b j ∈ F.layer (ω j)
  zero : ∀ k j, ω j < k → ∀ v ∈ F.layer k, b.repr v j = 0
  step : ∀ (j : Fin d) (n : ℤ), (⟨((n:ℝ)*B) • b j⟩ : F.Group) ∈ Γ

def Same (Γ : Subgroup F.Group) (p q : F.PolynomialOrbit w) : Prop :=
  ∀ x : σ → ℤ, (QuotientGroup.mk (F.polynomialOrbitEval w x p) : F.Group ⧸ Γ) =
    QuotientGroup.mk (F.polynomialOrbitEval w x q)

def coord (b : Basis (Fin d) ℝ M) (p : F.PolynomialOrbit w) (α : σ →₀ ℕ) (j : Fin d) :=
  b.repr (coefficients p.log α) j

omit [Module ℝ M] in
theorem Same.trans {p q r : F.PolynomialOrbit w} (h : Same Γ p q) (h' : Same Γ q r) :
    Same Γ p r := fun x => (h x).trans (h' x)

omit [Module ℝ M] in
theorem Same.refl (Γ : Subgroup F.Group) (p : F.PolynomialOrbit w) :
    Same Γ p p := fun _ => rfl

theorem round_coeff (hB : 0 < B) (t : ℝ) : ∃ z : ℤ, |t + (z:ℝ) * B| ≤ B := by
  refine ⟨-⌊t/B⌋,?_⟩
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have h := (le_div_iff₀ hB).mp (Int.floor_le (t/B))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [(div_lt_iff₀ hB).mp (Int.lt_floor_add_one (t/B))]

namespace Grid

theorem coord_mul (H : Grid F b Γ ω B) (p q : F.PolynomialOrbit w)
    {j i : Fin d} (h : ∀ α, coefficients q.log α ∈ F.layer (ω j))
    (hi : i ≤ j) (α : σ →₀ ℕ) :
    coord b (p*q) α i = coord b p α i + coord b q α i := by
  have hz := H.zero (ω j + 1) i (Nat.lt_succ_of_le (H.sorted hi))
    _ (log_mul_remainder p q h α)
  rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hz
  exact sub_eq_zero.mp hz

theorem same_shift (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (z : ℤ) (α : σ →₀ ℕ)
    (hv : ((z:ℝ)*B) • b j ∈ F.layer (Finsupp.weight w α)) :
    Same Γ (p * shift F w α (((z:ℝ)*B) • b j) hv) p := by
  intro x
  rw [map_mul]
  apply QuotientGroup.mk_mul_of_mem
  let m := α.prod fun i n => x i ^ n
  have he : F.polynomialOrbitEval w x (shift F w α (((z:ℝ)*B) • b j) hv) =
      (⟨(((m*z:ℤ):ℝ)*B) • b j⟩ : F.Group) := by
    apply NilpotentLieBCHGroup.ext
    rw [eval_shift]
    change m • (((z:ℝ)*B) • b j) = (((m*z:ℤ):ℝ)*B) • b j
    rw [← Int.cast_smul_eq_zsmul ℝ m, Int.cast_mul, mul_assoc, mul_smul (m:ℝ)]
  rw [he]
  exact H.step _ _

/-- One correction controls one monomial in a chosen coordinate.
It preserves all earlier coordinates and all other monomials in this one. -/
theorem move (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (α : σ →₀ ℕ) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ |coord b q α j| ≤ B ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ≠ α) → coord b q β i = coord b p β i := by
  classical
  by_cases hw : Finsupp.weight w α ≤ ω j
  · obtain ⟨z,hz⟩ := round_coeff H.pos (coord b p α j)
    let v := ((z:ℝ)*B) • b j
    have hv : v ∈ F.layer (ω j) := H.enters j _
    let r := shift F w α v (F.antitone hw hv)
    have hr : ∀ β, coefficients r.log β ∈ F.layer (ω j) :=
      F.monomial_mem_polynomialLayer _ α hv
    refine ⟨p*r,H.same_shift p j z α _,?_,?_⟩
    · rw [H.coord_mul p r hr le_rfl α]
      simpa [coord,r,v] using hz
    · intro β i hi h
      rw [H.coord_mul p r hr hi β]
      suffices hzero : coord b r β i = 0 by rw [hzero,add_zero]
      by_cases hβ : β = α
      · have hij := h.resolve_right (not_not.mpr hβ)
        simp [coord,r,v,hβ,hij]
      · simp [coord,r,hβ]
  · refine ⟨p,Same.refl Γ p,?_,fun _ _ _ _ => rfl⟩
    have h := (F.adapted_iff_coefficients w p.log).mp p.adapted α
    rw [coord,H.zero _ _ (lt_of_not_ge hw) _ h,abs_zero]
    exact H.pos.le

end Grid
end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Reduce
/-! # Simultaneous reduction of all polynomial coefficients

At each basis index we correct the finite support of the current logarithm.
The support can change after a correction. The triangular identities show
that earlier basis indices stay fixed and that no new monomials appear at
the current index.
-/

noncomputable section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction.Grid

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

theorem adjust (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (S : Finset (σ →₀ ℕ)) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α ∈ S, |coord b q α j| ≤ B) ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ∉ S) → coord b q β i = coord b p β i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p,Same.refl Γ p,by simp,fun _ _ _ _ => rfl⟩
  | @insert α S hα ih =>
    obtain ⟨p',hp',ha,hb⟩ := ih
    obtain ⟨q,hq,hqα,hq'⟩ := H.move p' j α
    refine ⟨q,hq.trans hp',?_,?_⟩
    · intro β hβ
      rcases mem_insert.mp hβ with h | h
      · exact h.symm ▸ hqα
      · rw [hq' _ _ le_rfl (.inr (fun he => hα (he ▸ h)))]
        exact ha β h
    · intro β i hi h
      rw [hq' _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inl he))))]
      exact hb _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inr he))))

theorem adjust_row (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) (j : Fin d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α, |coord b q α j| ≤ B) ∧
      ∀ β i, i < j → coord b q β i = coord b p β i := by
  classical
  obtain ⟨q,hq,hb,hu⟩ := H.adjust p j (coefficients p.log).support
  refine ⟨q,hq,?_,fun β i hi => hu _ _ hi.le (.inl hi.ne)⟩
  intro α
  by_cases ha : α ∈ (coefficients p.log).support
  · exact hb _ ha
  · rw [hu _ _ le_rfl (.inr ha),coord,Finsupp.notMem_support_iff.mp ha]
    simpa only [map_zero,Finsupp.zero_apply,abs_zero] using H.pos.le

theorem adjust_first (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (n : ℕ) (hn : n ≤ d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧
      ∀ α (j : Fin d), j.val < n → |coord b q α j| ≤ B := by
  induction n with
  | zero => exact ⟨p,Same.refl Γ p,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨p',hp',h⟩ := ih (Nat.le_of_succ_le hn)
    let j : Fin d := ⟨n,hn⟩
    obtain ⟨q,hq,hj,he⟩ := H.adjust_row p' j
    refine ⟨q,hq.trans hp',?_⟩
    intro α i hi
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt | hr
    · rw [he _ _ (show i < j from hlt)]
      exact h α i hlt
    · rw [show i = j from Fin.ext hr]
      exact hj α

theorem reduce (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ ∀ α j, |coord b q α j| ≤ B := by
  obtain ⟨q,hq,h⟩ := H.adjust_first p d le_rfl
  exact ⟨q,hq,fun α j => h α j j.isLt⟩

end Chowla.OrbitReduction.Grid
end
end

-- Chowla.OrbitReduction.Integral
/-! # A common integral step along every adapted basis direction

When replacing the given rational basis by an adapted one, clear the finitely
many rational change-of-basis entries with one positive integer. Only the
inner grid of the input lattice is needed.
-/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s d l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

def gridStep (b : Basis (Fin d) ℚ L) (l : ℕ) : ℕ :=
  l * arrayDenominator (fun ji : Fin d × ι => e.repr (b ji.1) ji.2)

theorem axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ), (⟨((n:ℚ) * (B:ℚ)) • b j⟩ : F.Group) ∈ Γ := by
  classical
  let q : Fin d × ι → ℚ := fun ji => e.repr (b ji.1) ji.2
  refine ⟨Nat.mul_pos hl (arrayDenominator_pos q),?_⟩
  intro j n
  apply (bchSubgroupCoordinates_repr e Γ _).mp
  apply hin
  refine ⟨fun i => n * clearedArray q (j,i),?_⟩
  funext i
  change e.equivFun (((n:ℚ) * ((l * arrayDenominator q : ℕ):ℚ)) • b j) i = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
    Int.cast_mul, clearedArray_cast, Nat.cast_mul]
  change _ = l * ((n:ℚ) * ((arrayDenominator q:ℚ) * e.repr (b j) i))
  ring

theorem real_axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B : ℝ := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ),
      (⟨((n:ℝ) * B) • (b.baseChange ℝ) j⟩ : F.realification.Group) ∈
        Γ.map NilpotentLieBCHGroup.realificationHom := by
  let B := gridStep e b l
  obtain ⟨hB,h⟩ := axes F e Γ hl hin b
  refine ⟨Nat.cast_pos.mpr hB, ?_⟩
  intro j n
  refine ⟨_, h j n, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((n:ℚ) * (B:ℚ)) • b j) = ((n:ℝ) * (B:ℝ)) • (b.baseChange ℝ) j
  rw [map_smul, ← algebraMap_smul ℝ ((n:ℚ) * (B:ℚ))]
  simp only [map_mul, map_intCast, map_natCast, rationalLieInclusion_apply,
    Basis.baseChange_apply]

omit [Fintype ι] in
theorem real_layer (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) (k : ℕ) :
    (F.realLayer k).toSubmodule = Submodule.span ℝ ((b.baseChange ℝ) '' {j | k ≤ ω j}) := by
  change (F.layer k).baseChange ℝ = _
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

theorem grid_for_basis (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ) (hsort : Monotone ω)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) :
    Grid F.realification (b.baseChange ℝ) (Γ.map NilpotentLieBCHGroup.realificationHom)
      ω (gridStep e b l) := by
  obtain ⟨hB,hstep⟩ := real_axes F e Γ hl hin b
  refine ⟨hB,hsort,?_,?_,hstep⟩
  · intro j t
    change t • (b.baseChange ℝ) j ∈ (F.realLayer (ω j)).toSubmodule
    rw [real_layer F b ω h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,by simp,rfl⟩)
  · intro k j hj v hv
    change v ∈ (F.realLayer k).toSubmodule at hv
    rw [real_layer F b ω h, (b.baseChange ℝ).mem_span_image] at hv
    by_contra hne
    exact (not_le_of_gt hj) (hv (Finsupp.mem_support_iff.mpr hne))

theorem exists_grid (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ) (B : ℝ),
      Grid F.realification (b.baseChange ℝ)
        (Γ.map NilpotentLieBCHGroup.realificationHom) ω B := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b,ω,hsort,_,h⟩ := F.exists_sorted_adapted_basis
  exact ⟨b,ω,_,grid_for_basis F e Γ hl hin b ω hsort h⟩

end Chowla.OrbitReduction
end
end

-- Chowla.OrbitReduction.Bounded
/-! # Uniform reduction for polynomial orbits in a rational filtered group

The bound depends only on the original rational model and its inner grid.
It is independent of the number of parameters and their weights.
-/

noncomputable section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

theorem basis_transfer {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M]
    [Module ℝ M] (b : Basis κ ℝ M) (e : Basis ι ℝ M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M, (∀ j, |b.repr v j| ≤ B) → ∀ i, |e.repr v i| ≤ C := by
  classical
  let f : ι → ℝ := fun i => ∑ j, B * |e.repr (b j) i|
  have hp (i : ι) : 0 ≤ f i :=
    sum_nonneg (fun j _ => mul_nonneg hB.le (abs_nonneg _))
  have hsum := sum_nonneg (s := univ) (fun i _ => hp i)
  refine ⟨1 + ∑ i, f i, by linarith, ?_⟩
  intro v h i
  have hu : f i ≤ ∑ k, f k := single_le_sum (fun k _ => hp k) (mem_univ i)
  refine le_trans ?_ (show f i ≤ 1 + ∑ k, f k by linarith)
  change |e.coord i v| ≤ f i
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

/-- Right multiplication by integer-valued polynomial corrections produces
a representative with every logarithmic coefficient in a fixed box. -/
theorem exists_bounded_representative (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type*} (w : σ → ℕ) (p : F.realification.PolynomialOrbit w),
      ∃ q : F.realification.PolynomialOrbit w,
        Same (Γ.map NilpotentLieBCHGroup.realificationHom) q p ∧
          ∀ α i, |(e.baseChange ℝ).repr (coefficients q.log α) i| ≤ C := by
  obtain ⟨b,ω,B,h⟩ := exists_grid F e Γ hl hin
  obtain ⟨C,hC,hv⟩ := basis_transfer (b.baseChange ℝ) (e.baseChange ℝ) h.pos
  refine ⟨C,hC,?_⟩
  intro σ w p
  obtain ⟨q,hq,hq'⟩ := h.reduce p
  exact ⟨q,hq,fun α => hv _ (hq' α)⟩

end Chowla.OrbitReduction
end
end
