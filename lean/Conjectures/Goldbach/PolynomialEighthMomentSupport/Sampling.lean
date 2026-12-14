import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Counting
import Conjectures.Goldbach.PolynomialTripleCollisions

-- EightAbsDef
section
/-! Row certificate with one absolute factor and unbounded relative degree. -/
noncomputable section
namespace EightAbs
open BLRowCert BLRowDeriv

variable {F H I J σ : Type} [Field F] [Field H] [CharZero H]
    [Algebra ℚ H] [Algebra F H] [Fintype J] [DecidableEq J]

def Bound (x : σ → H) (j : J → σ) (hz : IsTranscendenceBasis F (x ∘ j))
    [Fintype I] [DecidableEq I] (t : I → F)
    (ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) (x ∘ j)))
    (q : ℕ) (f : H) : Prop :=
  ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
    (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1) →
    ∀ u : Prop, (u → ∃ τ : ℝ, 0 < τ ∧ ∀ a : H, Real.log (v a) ≤ 0 ∨ τ ≤ Real.log (v a)) →
      (u → ∀ i, v (x i) ≤ 1) →
      ∀ R : ℝ, 0 ≤ R → test v (partialD hz) u R →
      ∀ S : ℝ, 0 ≤ S → test v (partialD ha) u S →
        v f ≤ S * R^q * ∏ i, max 1 (v (algebraMap F H (t i))) ^ 2

def Available [Algebra ℚ F] (x : σ → H) (j : J → σ)
    (hz : IsTranscendenceBasis F (x ∘ j)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (t : I → F),
    IsTranscendenceBasis ℚ t ∧
    ∃ ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H ∘ t) (x ∘ j)),
      ∀ L : ℕ, ∃ q : ℕ, L ≤ q ∧ ∃ f : H, f ≠ 0 ∧ Bound x j hz t ha q f

end EightAbs
end

end

-- EightAbsBudget
section
/-! Absolute differential envelopes of a row in the common field.
The lifting computation adapts OpenAI/math, Vojta/Geometry/Slope/JacobianEnvelope,
chart_lift, to arbitrary field embeddings. -/
noncomputable section
namespace EightAbs
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open OAI.NumberTheory.Transcendence.Fields
open MeasureTheory Module KaehlerDifferential BLRowCert BLRowDeriv BLJacAggregate

variable {V E H I : Type} [MeasurableSpace V] [Field E] [Field H]
    [Algebra ℚ E] [Algebra ℚ H] [CharZero H] [Fintype I] [DecidableEq I]
    {G : GloballyValuedField E V} {τ : V → ℝ}

theorem slope (hd : G.DetBound ℚ τ) (hs : G.Steps τ)
    (φ : H →+* E) {w : I → H} (ha : IsTranscendenceBasis ℚ w) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, test (pull (G.abs v) φ) (partialD ha) (0 < τ v) (Real.exp (g v)) ∧
        (-2:ℝ) * (∑ i, price G (φ (w i)) v) ≤ g v := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let : Algebra H E := φ.toAlgebra
  let : IsScalarTower ℚ H E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let e := IsScalarTower.toAlgHom ℚ H E
  have hi : AlgebraicIndependent ℚ (φ ∘ w) := ha.1.map' (f := e) e.injective
  let U := Submodule.span E (Set.range (D ℚ E ∘ φ ∘ w))
  let b : Basis I E U := Basis.span (ai_iff_li_differential.mp hi)
  have hb (i : I) : U.subtype (b i) = D ℚ E (φ (w i)) := by
    rw [show b = Basis.span (ai_iff_li_differential.mp hi) from rfl, Basis.span_apply]
    rfl
  obtain ⟨g,gi,gn,gb⟩ := hd hi b U.subtype U.subtype_injective hb
  let b' := kaehlerBasis ha
  let u (y : H) := b.equivFun.symm (fun i => algebraMap H E (b'.repr (dlog ℚ y) i))
  have hu (y : H) : U.subtype (u y) = dlog ℚ (φ y) := by
    change _ = dlog ℚ (algebraMap H E y)
    rw [← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    have hb' (i : I) : U.subtype (b i) = KaehlerDifferential.map ℚ ℚ H E (b' i) := by
      rw [hb,show b' = kaehlerBasis ha from rfl,kaehlerBasis_apply,map_D]
      rfl
    simp_rw [map_smul,hb',IsScalarTower.algebraMap_smul]
    have h := congrArg (KaehlerDifferential.map ℚ ℚ H E) (b'.sum_repr (dlog ℚ y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((KaehlerDifferential.map ℚ ℚ H E).map_smul _ _).symm
  refine ⟨g,gi,gn,?_⟩
  filter_upwards [gb,hs.nonneg] with v hv hn
  constructor
  · intro y hy
    have h := hv (u ∘ y) (fun i => by
      rw [Function.comp_apply,hu]
      apply lat_mem
      rcases hn.eq_or_lt with e|e
      · exact Or.inl e.symm
      · exact Or.inr (hy e i))
    have eq : b.det (u ∘ y) =
        φ (Matrix.of (fun i j => partialD ha i (y j) / y j)).det := by
      rw [Basis.det_apply,RingHom.map_det]
      congr 1
      ext i j
      rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
      unfold u
      rw [LinearEquiv.apply_symm_apply]
      change _ = φ (partialD ha i (y j) / y j)
      rw [dlog,map_smul,Finsupp.smul_apply,smul_eq_mul,div_eq_inv_mul]
      rfl
    rw [eq] at h
    exact h
  · have h := hv (fun i => scalar G (φ (w i)) v • b i) (fun i => by
      rw [map_smul,hb]
      exact scalar_mem _ _ _ _)
    rw [b.det.map_smul_univ,Basis.det_self,smul_eq_mul,mul_one,map_prod] at h
    apply Real.exp_le_exp.mp
    rw [Finset.mul_sum,Real.exp_sum]
    simpa only [scalar_abs] using h

end EightAbs
end

/-! Budgets with one auxiliary absolute test per row. -/
noncomputable section
namespace EightAbs
open OAI.NumberTheory.Vojta.Geometry GloballyValuedField
open MeasureTheory Module KaehlerDifferential BLDetRows BLJacAggregate BLJacColumns
open BLJacPrime BLJacGain BLJacBudget

variable {V K : Type} [MeasurableSpace V] [Field K] [Algebra ℚ K]
  {G : GloballyValuedField K V} {τ : V → ℝ}
  {I J ρ : Type} [Fintype I] [Fintype J] [Fintype ρ]
  [DecidableEq I] [DecidableEq J] [DecidableEq ρ]
  {t : Index I J ρ → K} {b : Frame I J ρ K}

theorem budget [CharZero K] {B : Type} [Fintype B]
    (hd : G.DetBound ℚ τ) (hs : G.Steps τ)
    (hrat : ∀ v (a : ℚ), a ≠ 0 → G.abs v (algebraMap ℚ K a) = 1)
    (ht : AlgebraicIndependent ℚ t) (hb : ∀ i, b i = D ℚ K (t i))
    {a : J → K} {p : K} {f : ρ → K} {q : ℕ} {A : B → K}
    (h0 : p ≠ 0) (ha : ∀ j, common b (a j)) (hp : common b p)
    (hf : ∀ r, f r ≠ 0) (hq : 0 < q)
    (hprime : ∀ v, G.abs v p < 1 → ∀ r, G.abs v (f r) = 1 ∧
      ∀ j, G.abs v ((t (.inr (j,r)) - a j) / p) ≤ 1)
    {g : ρ → V → ℝ}
    (hInt : ∀ r, Integrable (g r) G.μ) (hNeg : ∀ r, (∫ v, g r v ∂G.μ) ≤ 0)
    (hcert : ∀ᵐ v ∂G.μ, ∀ r,
      (G.abs v p < 1 → 0 ≤ g r v + loss G 2 A v) ∧
      ∀ R : ℝ, 0 ≤ R → upper G τ v b r R →
        G.abs v (f r) ≤ R ^ q * Real.exp (g r v + loss G 2 A v)) :
    (Fintype.card ρ:ℝ) * (Fintype.card J * H G p⁻¹ - 2 * (∑ i, H G (A i)) / q) ≤
      2 * ∑ i, H G (t (.inl i)) := by
  obtain ⟨_,hi,he⟩ := loss_integral G 2 A
  let cost (r : ρ) := fun v => g r v + loss G 2 A v
  have ci (r : ρ) : Integrable (cost r) G.μ := (hInt r).add hi
  let z (r : ρ) := credit G (Fintype.card J) q p (f r) (cost r)
  have hu : ∀ᵐ v ∂G.μ, ∀ r, Single G τ b v r (z r v) := by
    filter_upwards [hs.nonneg, hs.discrete, hcert] with v ht' gap cert r
    have hint (m : ℤ) (hm : m ≠ 0) : G.abs v (m:K) = 1 := by
      simpa only [map_intCast] using hrat v (m:ℚ) (Int.cast_ne_zero.mpr hm)
    rcases lt_or_ge (G.abs v p) 1 with h|h
    · exact single hb (loss := cost r) ((cert r).1 h) h0 ha hp (hf r) hq
        (fun h => hprime v h r) hint ht' gap (cert r).2
    · intro R hR ub
      have e : price G p⁻¹ v = 0 := by
        apply max_eq_right
        exact Real.log_nonpos ((G.abs v).nonneg _) (by
          rw [map_inv₀]
          exact inv_le_one_of_one_le₀ h)
      unfold z credit
      rw [e, mul_zero, add_zero]
      exact exp_compare ((G.abs v).pos (hf r)) hR hq
        ((cert r).2 R hR (upper_of_test hint ht' gap ub))
  have h := integrate hd t ht b hb z (fun r => credit_int G _ _ _ (f r) (ci r)) hu
  rw [rent_value] at h
  have lower (r : ρ) :
      Fintype.card J * H G p⁻¹ - 2 * (∑ i, H G (A i)) / q ≤ ∫ v, z r v ∂G.μ := by
    unfold z
    rw [integral_credit G _ _ _ _ (ci r)]
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold cost
    rw [integral_add (hInt r) hi,he]
    push_cast
    exact add_le_of_nonpos_left (hNeg r)
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun r _ => lower r)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h'
  exact h'.trans (by linarith)

section Local
open BLRowDeriv
variable {F J' H' σ : Type} [Field F] [Field H']
    [Algebra F H'] [Algebra ℚ H'] [CharZero H'] [Fintype J'] [DecidableEq J']

omit [Algebra ℚ K] in
theorem fixed_cost {D : Type} [Fintype D]
    (G : GloballyValuedField K V) (A : D → K) (v : V) :
    (∏ i, max 1 (G.abs v (A i)) ^ 2) = Real.exp (loss G 2 A v) := by
  unfold loss
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold price
  rw [Real.exp_nat_mul]
  rcases le_or_gt (G.abs v (A i)) 1 with h|h
  · rw [max_eq_left h, max_eq_right (Real.log_nonpos ((G.abs v).nonneg _) h), Real.exp_zero]
  · rw [max_eq_right h.le, max_eq_left (Real.log_pos h).le,Real.exp_log (one_pos.trans h)]

omit [Fintype I] [Fintype ρ] [DecidableEq I] in
theorem propagate {x : σ → H'} {j : J → σ} {B : J' → F}
    {hz : IsTranscendenceBasis F (x ∘ j)}
    {ha : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F H' ∘ B) (x ∘ j))}
    {q : ℕ} {f : H'} (cert : Bound x j hz B ha q f)
    (hb : ∀ i, b i = D ℚ K (t i)) (φ : H' →+* K) (r : ρ)
    (hc : ∀ a : F, common b (φ (algebraMap F H' a)))
    (hp : ∀ i, φ (x (j i)) = t (.inr (i,r)))
    (v : V) (ht : ∀ a : ℚ, a ≠ 0 → G.abs v (algebraMap ℚ K a) = 1)
    (hx : 0 < τ v → ∀ i, G.abs v (φ (x i)) ≤ 1)
    (gap : ∀ a, Real.log (G.abs v a) ≤ 0 ∨ τ v ≤ Real.log (G.abs v a))
    {g : ℝ}
    (htest : BLRowCert.test (BLRowCert.pull (G.abs v) φ) (partialD ha) (0 < τ v) (Real.exp g))
    (R : ℝ) (hR : 0 ≤ R) (hu : upper G τ v b r R) :
    G.abs v (φ f) ≤ R ^ q * Real.exp (g + loss G 2 (fun i => φ (algebraMap F H' (B i))) v) := by
  have hφ : φ.comp (algebraMap ℚ H') = algebraMap ℚ K := Subsingleton.elim _ _
  rw [Real.exp_add, ← fixed_cost, ← mul_assoc, mul_comm (R^q)]
  apply cert (BLRowCert.pull (G.abs v) φ) _ _ (0 < τ v) _ hx R hR _ (Real.exp g)
    (Real.exp_pos _).le htest
  · intro a c
    change G.abs v (φ (a+c)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  · intro a ha'
    change G.abs v (φ (algebraMap ℚ H' a)) = 1
    rw [← RingHom.comp_apply,hφ]
    exact ht _ ha'
  · exact fun h => ⟨τ v,h,fun a => gap (φ a)⟩
  · intro y hy
    exact BLRowCert.restrict_test hz hb φ r hc hp hu y (fun h => hy h.1)

end Local

end EightAbs
end

end

-- EightRows
section
/-! Stable four-coordinate rows and the fixed coefficient field.
The ultrafilter, arithmetic limit and height estimates are those proved
for the sixth moment. The level now has two positive and two negative terms. -/
namespace EightPower
open Finset MvPolynomial Filter
abbrev Coord := Fin 4 → ℚ
abbrev Stage := BLAvoid.Stage (Fin 4)
abbrev Test := BLAvoid.Test (Fin 4)
abbrev Quad (A : Finset ℕ) := Fin 4 → A

def point {A : Finset ℕ} (x : Quad A) : Coord := fun i => ((x i : ℕ) : ℚ)
def mix (P : Polynomial ℤ) {A : Finset ℕ} (x : Quad A) : ℤ :=
  P.eval ((x 0).val:ℤ) + P.eval ((x 1).val:ℤ) - P.eval ((x 2).val:ℤ) - P.eval ((x 3).val:ℤ)

noncomputable def levelSum {R : Type} [Field R] (P : Polynomial ℤ) (x : Fin 4 → R) : R :=
  Polynomial.aeval (x 0) P + Polynomial.aeval (x 1) P -
  Polynomial.aeval (x 2) P - Polynomial.aeval (x 3) P

def Subpower (P : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ (b : ℕ) (g : Test), ∀ M : ℕ, 2 ≤ M → b < M →
    ∀ A ⊆ Icc 1 M, ∀ n : ℤ, (EightComb.mixed P A g.1 n).card ^ d < M

def Rows (P : Polynomial ℤ) (d : ℕ) (l : Ultrafilter Stage)
    (M : Stage → ℕ) (n : Stage → ℤ) (S : Stage → Finset Coord) : Prop :=
  Tendsto M (l : Filter Stage) atTop ∧
  (∀ i, 2 ≤ M i ∧ M i ≤ (S i).card ^ d) ∧
  (∀ i, ∀ x ∈ S i, levelSum P x = (n i : ℚ) ∧
    ∀ k, ∃ a : ℕ, 1 ≤ a ∧ a ≤ M i ∧ x k = (a : ℚ)) ∧
  ∀ p : Test, ∀ᶠ i in (l : Filter Stage), ∀ x ∈ S i, eval x p.1 ≠ 0

theorem cast_mix (P : Polynomial ℤ) {A : Finset ℕ} (x : Quad A) :
    levelSum P (point x) = (mix P x : ℚ) := by
  change _ = ((P.eval ((x 0).val:ℤ) + P.eval ((x 1).val:ℤ) - P.eval ((x 2).val:ℤ) - P.eval ((x 3).val:ℤ) : ℤ) : ℚ)
  have hh (i : Fin 4) : Polynomial.aeval (point x i) P = Int.cast (R:=ℚ) (P.eval ((x i).val:ℤ)) := by
    change _ = algebraMap ℤ ℚ (P.eval ((x i).val:ℤ))
    rw [←Polynomial.aeval_map_algebraMap ℚ]
    change (P.map (algebraMap ℤ ℚ)).eval (point x i) = _
    simp [point]
  simp only [levelSum, hh, Int.cast_add, Int.cast_sub]

theorem rows (P : Polynomial ℤ) (d : ℕ) (h : ¬Subpower P d) :
    ∃ l M n S, Rows P d l M n S := by
  classical
  let G (s : Stage) : Test := ⟨∏ p ∈ s.2, p.val,prod_ne_zero_iff.mpr (fun p _ => p.2)⟩
  unfold Subpower at h
  push Not at h
  choose M hm hbig A ha n hn using fun s : Stage => h s.1 (G s)
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter Stage)
  let S (s : Stage) := (EightComb.mixed P (A s) (G s).val (n s)).image point
  refine ⟨l,M,n,S,?_,?_,?_,?_⟩
  · apply tendsto_atTop.2
    intro b
    refine ((eventually_ge_atTop ((b,∅) : Stage)).filter_mono hl).mono (fun s hs => ?_)
    exact le_trans hs.1 (hbig s).le
  · intro i
    refine ⟨hm i,?_⟩
    have hi : Function.Injective (@point (A i)) := by
      intro x y he
      funext k
      exact Subtype.ext (Nat.cast_injective (R:=ℚ) (congrFun he k))
    unfold S
    rw [card_image_of_injective _ hi]
    exact hn i
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine ⟨(cast_mix P y).trans (congrArg (Int.cast (R:=ℚ)) (mem_filter.mp hy).2.2), ?_⟩
    intro k
    obtain ⟨a,b⟩ := mem_Icc.mp (ha i (y k).property)
    exact ⟨_,a,b,rfl⟩
  · intro p
    refine ((eventually_ge_atTop ((0,{p}) : Stage)).filter_mono hl).mono ?_
    intro i hi x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have keep : eval (point y) (G i).val ≠ 0 :=
      (mem_filter.mp hy).2.1
    have mem : p ∈ i.2 := (show ({p} : Finset Test) ⊆ i.2 from hi.2) (by simp)
    simp only [G,map_prod,ne_eq,prod_eq_zero_iff] at keep
    exact fun e => keep ⟨p,mem,e⟩

end EightPower

namespace EightPick
open Filter MvPolynomial BLLarge BLBasisPick
noncomputable section
open scoped Classical
variable {ι k : Type*} [Field k] {l : Ultrafilter ι} {M : ι → ℕ}

theorem card_four_bound {V : Set (Fin 4 → k)} {s : Finset (Fin 4)}
    (hs : 0 < s.card) (hd : Dense V s)
    (h : ∃ p : MvPolynomial (Fin 4) k, p ≠ 0 ∧ ∀ x ∈ V, eval x p = 0) :
    s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by
  have hlt : s.card < 4 := by
    by_contra hn
    have he : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa using le_of_not_gt hn)
    subst s
    obtain ⟨p, hp, hvan⟩ := h
    let f := fun j : Fin 4 => (⟨j, Finset.mem_univ j⟩ : ↥(Finset.univ : Finset (Fin 4)))
    have hi : Function.Injective f := fun _ _ e => congrArg Subtype.val e
    have hz : rename f p = 0 := hd _ fun x hx => by rw [eval_rename]; exact hvan x hx
    exact hp (rename_injective f hi (hz.trans (map_zero _).symm))
  omega

theorem mixed_relation [Infinite k] (P : Polynomial k) (hp : 0 < P.natDegree)
    (n : k) {V : Set (Fin 4 → k)}
    (h : ∀ x ∈ V, P.eval (x 0) + P.eval (x 1) - P.eval (x 2) - P.eval (x 3) = n) :
    ∃ p : MvPolynomial (Fin 4) k, p ≠ 0 ∧ ∀ x ∈ V, eval x p = 0 := by
  let f := fun i : Fin 4 => P.eval₂ C (X i : MvPolynomial (Fin 4) k)
  have he (x : Fin 4 → k) (i : Fin 4) : eval x (f i) = P.eval (x i) := by
    have e : (eval x).comp C = RingHom.id k := RingHom.ext (fun _ => eval_C _)
    unfold f
    rw [Polynomial.hom_eval₂, eval_X, e, Polynomial.eval₂_id]
  refine ⟨f 0 + f 1 - f 2 - f 3 - C n, ?_, ?_⟩
  · intro e
    have hn : P = Polynomial.C (n + P.eval 0) := by
      apply Polynomial.funext
      intro a
      have ha := congrArg (eval ![a,0,0,0]) e
      simp only [map_sub, map_add, he, eval_C, map_zero] at ha
      change P.eval a + P.eval 0 - P.eval 0 - P.eval 0 - n = 0 at ha
      rw [Polynomial.eval_C]
      linear_combination ha
    rw [hn, Polynomial.natDegree_C] at hp
    exact (lt_irrefl _) hp
  · intro x hx
    rw [map_sub, map_sub, map_sub, map_add, he, he, he, he, eval_C, h x hx, sub_self]

/-- Projection and coefficient field are fixed before the further
subfamily, the countable overfield and the number of rows are chosen. -/
theorem basis_four {T : ι → Finset (Fin 4 → ℚ)}
    (hm : Tendsto M (l : Filter ι) atTop) (hl : Large l M T)
    (D : IntermediateField ℚ (K l)) (hd : ∀ x ∈ points l T, ∀ i, x i ∈ D)
    (B : Finset (K l)) (hb : ∀ b ∈ B, b ∈ D)
    (h : ∃ p : MvPolynomial (Fin 4) (K l), p ≠ 0 ∧ ∀ x ∈ points l T, eval x p = 0) :
    ∃ (s : Finset (Fin 4)) (F₀ : IntermediateField ℚ (K l)),
      (s.card = 1 ∨ s.card = 2 ∨ s.card = 3) ∧ Dense (points l T) s ∧
      F₀ ≤ D ∧ F₀.FG ∧ Countable ↥F₀ ∧ (∀ b ∈ B, b ∈ F₀) ∧
      Relations (points l T) s F₀ := by
  obtain ⟨s, hs, hx, hm'⟩ := exists_maximal (points_infinite hm hl)
  obtain ⟨F₀, hF, hfg, hc, hB, hr⟩ := field_of_relations D hd B hb hm'
  exact ⟨s, F₀, card_four_bound hs hx h, hx, hF, hfg, hc, hB, hr⟩

end

end EightPick

namespace EightStable

open Filter MvPolynomial BLLarge BLBasisPick
open EightPower (Stage Coord Rows levelSum)
open EightPick

noncomputable section
open scoped Classical

variable {P : Polynomial ℤ} {d : ℕ} {l : Ultrafilter Stage}
    {M : Stage → ℕ} {n : Stage → ℤ} {S T U : Stage → Finset Coord}

def level (l : Ultrafilter Stage) (n : Stage → ℤ) : K l :=
  Germ.ofFun fun i => (n i : ℚ)

theorem independent (h : Rows P d l M n S) {x : Fin 4 → K l} (hx : x ∈ points l S) :
    AlgebraicIndependent ℚ x := by
  obtain ⟨y, hy, rfl⟩ := hx
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  have hz := (BLGerm.eval_germ_eq_zero l y p).mp hp
  obtain ⟨i, hi, hz', hv⟩ := (hy.and (hz.and (h.2.2.2 ⟨p, hn⟩))).exists
  exact hv _ hi hz'

theorem uniform (h : Rows P d l M n S) (j : Fin 4) :
    BLHeight.Uniform l M S (fun _ x => x j) := by
  refine ⟨1, Eventually.of_forall fun i x hx => ?_⟩
  obtain ⟨a, _, ha, e⟩ := (h.2.2.1 i x hx).2 j
  have h₁ : 1 ≤ M i := le_trans (by decide) (h.2.1 i).1
  simpa [BLHeight.Within, e] using And.intro ha h₁

theorem coord_mem (h : Rows P d l M n S) {x : Fin 4 → K l} (hx : x ∈ points l S)
    (j : Fin 4) : x j ∈ BLHeight.growthField h.1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (BLHeight.mem_growthField_iff h.1 _).mpr ((uniform h j).along hy)

theorem eval_level (l : Ultrafilter Stage) (P : Polynomial ℤ) (y : Stage → ℚ) :
    Polynomial.aeval (Germ.ofFun (l := (l : Filter Stage)) y) P =
      Germ.ofFun (fun i => Polynomial.aeval (y i) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | monomial m a =>
    have hc : algebraMap ℤ (K l) a =
        Germ.ofFun (l := (l : Filter Stage)) (fun _ => algebraMap ℤ ℚ a) := by
      let ψ := (Germ.coeRingHom (l : Filter Stage)).comp (algebraMap ℤ (Stage → ℚ))
      exact DFunLike.congr_fun (RingHom.ext_int (algebraMap ℤ (K l)) ψ) a
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, hc]
    rfl

theorem equation (h : Rows P d l M n S) {x : Fin 4 → K l} (hx : x ∈ points l S) :
    levelSum P x = level l n := by
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [levelSum, point, eval_level, level]
  have he : ∀ᶠ i in (l : Filter Stage), levelSum P (y i) = (n i : ℚ) :=
    hy.mono fun i hi => (h.2.2.1 i _ hi).1
  exact Germ.coe_eq.mpr he

theorem eval_mem (D : IntermediateField ℚ (K l)) (P : Polynomial ℤ)
    {x : K l} (hx : x ∈ D) : Polynomial.aeval x P ∈ D := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact D.add_mem hp hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact D.mul_mem (D.intCast_mem a) (D.toSubfield.pow_mem hx m)

theorem level_mem (h : Rows P d l M n S) {x : Fin 4 → K l} (hx : x ∈ points l S) :
    level l n ∈ BLHeight.growthField h.1 := by
  rw [← equation h hx]
  let D := BLHeight.growthField h.1
  have he (i) := eval_mem D P (coord_mem h hx i)
  exact D.sub_mem (D.sub_mem (D.add_mem (he 0) (he 1)) (he 2)) (he 3)

theorem level_transcendental (h : Rows P d l M n S) (hd : 0 < P.natDegree)
    {x : Fin 4 → K l} (hx : x ∈ points l S) : Transcendental ℚ (level l n) := by
  rw [← equation h hx]
  let J : Set (Fin 4) := {1, 2, 3}
  let R := Algebra.adjoin ℚ (x '' J)
  have ha (i : Fin 4) (hi : i ∈ J) : IsAlgebraic R (x i) :=
    isAlgebraic_algebraMap (A := K l) (⟨x i, Algebra.subset_adjoin ⟨i, hi, rfl⟩⟩ : R)
  have h0 : Transcendental R (x 0) :=
    (independent h hx).transcendental_adjoin (by decide : (0 : Fin 4) ∉ J)
  intro hbad
  have h1 := BLBadLevel.algebraic_apply P (ha 1 (by simp [J]))
  have h2 := BLBadLevel.algebraic_apply P (ha 2 (by simp [J]))
  have h3 := BLBadLevel.algebraic_apply P (ha 3 (by simp [J]))
  have e := (((hbad.extendScalars (algebraMap ℚ R).injective).add h3).add h2).sub h1
  rw [levelSum, sub_add_cancel, sub_add_cancel, add_sub_cancel_right] at e
  exact BLBadLevel.transcendental_apply P hd h0 e

theorem proper (h : Rows P d l M n S) (hd : 0 < P.natDegree)
    (hs : ∀ i, T i ⊆ S i) :
    ∃ p : MvPolynomial (Fin 4) (K l), p ≠ 0 ∧ ∀ x ∈ points l T, eval x p = 0 := by
  apply EightPick.mixed_relation (P.map (algebraMap ℤ (K l))) _ (level l n)
  · intro x hx
    have he := equation h (points_mono (Eventually.of_forall hs) hx)
    unfold levelSum at he
    simpa only [Polynomial.eval_map_algebraMap] using he
  · rw [Polynomial.natDegree_map_eq_of_injective (f := algebraMap ℤ (K l)) Int.cast_injective]
    exact hd

structure Data (P : Polynomial ℤ) (d : ℕ) (l : Ultrafilter Stage)
    (M : Stage → ℕ) (n : Stage → ℤ) (S : Stage → Finset Coord) where
  rows : Rows P d l M n S
  T : Stage → Finset Coord
  sub : ∀ i, T i ⊆ S i
  large : Large l M T
  stable : Stable l M T
  hv : ∀ j : Fin 4, BLHeight.Uniform l M T (fun _ x => x j)
  hInt : ∀ᶠ i in (l : Filter Stage), ∀ x ∈ T i, ∀ j, ∃ a : ℤ, x j = (a : ℚ)
  indep : ∀ x ∈ points l T, AlgebraicIndependent ℚ x
  eqn : ∀ x ∈ points l T, levelSum P x = level l n
  coord_mem : ∀ x ∈ points l T, ∀ j, x j ∈ BLHeight.growthField rows.1
  n_mem : level l n ∈ BLHeight.growthField rows.1
  n_trans : Transcendental ℚ (level l n)
  s : Finset (Fin 4)
  F₀ : IntermediateField ℚ (K l)
  card : s.card = 1 ∨ s.card = 2 ∨ s.card = 3
  dense : Dense (points l T) s
  le : F₀ ≤ BLHeight.growthField rows.1
  fg : F₀.FG
  countable : Countable ↥F₀
  n_mem_F₀ : level l n ∈ F₀
  rel : Relations (points l T) s F₀

/-- Produce all data to be fixed before choosing the auxiliary congruence. -/
theorem prepare (h : Rows P d l M n S) (hd : 0 < P.natDegree) :
    Nonempty (Data P d l M n S) := by
  have hl : Large l M S := ⟨d, Eventually.of_forall fun i => (h.2.1 i).2⟩
  obtain ⟨E, hlarge, hstable⟩ := BLLarge.extract hl
  let T := cut l S E
  have hs : ∀ i, T i ⊆ S i := fun _ => Finset.filter_subset _ _
  have hi : points l T ⊆ points l S := points_mono (Eventually.of_forall hs)
  obtain ⟨x, hx⟩ := (points_infinite h.1 hl).nonempty
  have hmem := level_mem h hx
  have hc : ∀ z ∈ points l T, ∀ j, z j ∈ BLHeight.growthField h.1 :=
    fun _ hz => coord_mem h (hi hz)
  obtain ⟨s, F₀, hcard, hdense, hle, hfg, hcount, hn, hr⟩ :=
    basis_four h.1 hlarge (BLHeight.growthField h.1) hc {level l n}
      (by simpa using hmem) (proper h hd hs)
  refine ⟨⟨h, T, hs, hlarge, hstable, ?_, ?_, fun _ hz => independent h (hi hz),
    fun _ hz => equation h (hi hz), hc, hmem, level_transcendental h hd hx,
    s, F₀, hcard, hdense, hle, hfg, hcount, hn _ (Finset.mem_singleton_self _), hr⟩⟩
  · intro j
    obtain ⟨b, h'⟩ := uniform h j
    exact ⟨b, h'.mono fun i hi' y hy => hi' y (hs i hy)⟩
  · refine Eventually.of_forall fun i y hy j => ?_
    obtain ⟨a, _, _, e⟩ := (h.2.2.1 i _ (hs i hy)).2 j
    exact ⟨a, by simpa using e⟩

theorem Data.sample (A : Data P d l M n S) (ρ : Type) [Finite ρ]
    {F : IntermediateField ℚ (K l)} [Countable ↥F] (hf : A.F₀ ≤ F)
    (hu : ∀ᶠ i in (l : Filter Stage), U i ⊆ A.T i) (hl : Large l M U) :
    ∃ x : ρ → Fin 4 → K l, (∀ i, x i ∈ points l U) ∧
      AlgebraicIndependent F (fun a : ↥A.s × ρ => x a.2 a.1.val) ∧
      ∀ i, Law F (points l A.T) (x i) ∧ Law A.F₀ (points l A.T) (x i) ∧
        ∀ j, IsAlgebraic (IntermediateField.adjoin A.F₀
          (Set.range fun a : ↥A.s => x i a.val)) (x i j) :=
  sample_over ρ hf A.rows.1 A.stable hu hl A.dense A.rel

end

end EightStable

namespace EightGrid
open Filter MvPolynomial EightPower EightStable BLBasisPick BLLarge
open BLRowField BLPrime BLRowsFrame
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {P : Polynomial ℤ} {d : ℕ} {l : Ultrafilter Stage}
    {M : Stage → ℕ} {n : Stage → ℤ} {S : Stage → Finset Coord}

theorem choose_rate {θ : ℝ} (ht : 0 < θ) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q c : ℕ, 0 < q → (c:ℝ) / q < ε → (c:ℝ) * C / q < θ := by
  have hr : 0 < |C| + 1 := by positivity
  refine ⟨θ / (|C| + 1), div_pos ht hr, fun q c _ h => ?_⟩
  rw [mul_div_right_comm]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hr).mp h)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp)) (by positivity)

theorem no_certificate (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (A : Data P d l M n S) {x : Fin 4 → K l} (hx : x ∈ points l A.T)
    (hl : Law A.F₀ (points l A.T) x)
    {hz : IsTranscendenceBasis A.F₀ (coord A.F₀ x ∘ (Subtype.val : ↥A.s → Fin 4))} :
    ¬ BLRowCert.Available (coord A.F₀ x) Subtype.val hz := by
  classical
  rintro ⟨b,B,hB⟩
  obtain ⟨η,hη,hs⟩ :=
    select_grid A.rows.1 A.large A.stable A.hv A.hInt (Subtype.val : ↥A.s → Fin 4)
  let θ := η / 2
  have ht : 0 < θ := half_pos hη
  obtain ⟨ε,hε,hcost⟩ := choose_rate ht (∑ i, BLArith.H M (B i : K l))
  obtain ⟨q,c,hq,hc,f,hf,cert⟩ := hB ε hε
  obtain ⟨U,W,hu,hw,he⟩ := represent x f hf
  have good (u : MvPolynomial (Fin 4) A.F₀) (h : aeval x u ≠ 0) :
      map (algebraMap A.F₀ (K l)) u ∉ ideal l A.T := by
    intro h'
    have hr := mem_vanishingIdeal_iff.mp h' x hx
    change eval x (map (algebraMap A.F₀ (K l)) u) = 0 at hr
    rw [eval_map] at hr
    exact h hr
  obtain ⟨p,a,T,g⟩ := hs θ ht (half_lt_self hη) A.F₀ A.le U W (good U hu) (good W hw)
  let F := g.baseField A.F₀
  have hle : A.F₀ ≤ F := g.le_baseField _
  have hF : F ≤ BLHeight.growthField A.rows.1 := g.baseField_le A.rows.1 A.le
  have hfg : F.FG := g.baseField_fg A.fg
  let : Countable ↥F := g.baseField_countable A.fg
  obtain ⟨s,h₀⟩ := finite_basis hfg
  let π₀ : F := ⟨_,g.prime_in_base A.F₀⟩
  let a₀ := fun i => (⟨_, g.residue_in_base A.F₀ i⟩ : F)
  obtain ⟨k,hk⟩ := BLJacBudget.many_rows ht (hcost _ _ hq hc)
    (B := 2 * ∑ i : ↥s, BLArith.H M (i.val : K l))
  obtain ⟨y,hy,hi,hy'⟩ := A.sample (Fin k) hle g.subset g.large
  obtain ⟨T'⟩ := BLRowsFrame.build (j:=Subtype.val) (x:=y) hfg hle h₀ hi
    (fun r => (hy' r).2.2)
  have h := BLGridBudget.budget ar iso A.rows.1 g hle hF h₀ π₀ a₀ rfl
    (fun _ => rfl) hl hy (fun i => (hy' i).2.1) T' he hq cert
  rw [Fintype.card_fin] at h
  have hp : 0 < Fintype.card ↥A.s := by
    rw [Fintype.card_coe]
    rcases A.card with e|e|e <;> omega
  exact (not_lt_of_ge h) (hk _ hp)

theorem witness (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (A : Data P d l M n S) :
    ∃ x : Fin 4 → K l, x ∈ points l A.T ∧
      ∃ hz : IsTranscendenceBasis A.F₀
        (coord A.F₀ x ∘ (Subtype.val : ↥A.s → Fin 4)),
        ¬ BLRowCert.Available (coord A.F₀ x) Subtype.val hz := by
  let : Countable ↥A.F₀ := A.countable
  obtain ⟨x,hx,_,hl⟩ := A.sample Unit (le_refl A.F₀)
    (Eventually.of_forall fun _ => Finset.Subset.refl _) A.large
  have hi := Law.independent A.dense (hl ()).2.1
  have hz := BLRowPlace.basis (j:=(Subtype.val : ↥A.s → Fin 4)) hi (hl ()).2.2
  exact ⟨x (),hx (),hz,no_certificate ar iso A (hx ()) (hl ()).2.1⟩

end
end EightGrid

end

-- EightBudget
section
/-! Budget and obstruction for the sampled four-coordinate rows. -/
noncomputable section
namespace EightBudget
open Filter MeasureTheory MvPolynomial
open BLRowField BLBasisPick BLLarge BLRowsFrame BLPrime
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry

variable {ι σ J I ρ : Type} {u : Ultrafilter ι} {M : ι → ℕ}
  {S T : ι → Finset (σ → ℚ)} {θ : ℝ} {j : J → σ}
  {p : ι → ℕ} {a : ι → J → ℕ}
  {F₀ F : IntermediateField ℚ (K u)} {P Q : MvPolynomial σ F₀}
  {x : σ → K u} {y : ρ → σ → K u} {t₀ : I → F}
  [Fintype J] [Fintype I] [Fintype ρ]
  [DecidableEq J] [DecidableEq I] [DecidableEq ρ]

theorem budget (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (hM : Tendsto M (u : Filter ι) atTop)
    (g : Grid u M θ S (fraction u (map (algebraMap F₀ (K u)) P)
      (map (algebraMap F₀ (K u)) Q)) j p a T)
    (hle : F₀ ≤ F) (hF : F ≤ BLHeight.growthField hM)
    (h₀ : IsTranscendenceBasis ℚ t₀)
    (π₀ : F) (a₀ : J → F)
    (hπ : (π₀ : K u) = Germ.ofFun (fun i => (p i : ℚ)))
    (ha : ∀ k, (a₀ k : K u) = Germ.ofFun (fun i => (a i k : ℚ)))
    (hx : Law F₀ (points u S) x) (hy : ∀ r, y r ∈ points u T)
    (hl : ∀ r, Law F₀ (points u S) (y r))
    (A : Frame F t₀ y j)
    {f : H F₀ x} {q : ℕ} {β : Type} [Fintype β] [DecidableEq β] {B : β → F₀}
    (hf : f = aeval (coord F₀ x) P / aeval (coord F₀ x) Q)
    (hq : 0 < q)
    {hz : IsTranscendenceBasis F₀ (coord F₀ x ∘ j)}
    {hAbs : IsTranscendenceBasis ℚ (Sum.elim (algebraMap F₀ (H F₀ x) ∘ B) (coord F₀ x ∘ j))}
    (cert : EightAbs.Bound (coord F₀ x) j hz B hAbs q f) :
    (Fintype.card ρ : ℝ) * (Fintype.card J * θ -
        2 * (∑ i, BLArith.H M (B i : K u)) / q) ≤
      2 * ∑ i, BLArith.H M (t₀ i : K u) := by
  let : Countable ↥A.E := A.countable
  obtain ⟨V,meas,G,τ,L⟩ := BLArith.exists_model ar hM
    (A.le hF (fun r => g.point_mem hM (hy r)))
  have hd : G.DetBound ℚ τ := by
    intro I' M' hM' hM'' hI' hI'' z hi
    refine L.jac.detBound L.steps ?_ iso hi
    exact Eventually.of_forall fun v z => by
      by_cases he : z = 0
      · simp [he]
      exact (L.trivial_rat v z he).le
  choose φ hφ hcommon heval using fun r => BLRowPlace.place A hle r hx (hl r)
  let inc := IntermediateField.inclusion A.hf
  let π := inc π₀
  let a' := fun k => inc (a₀ k)
  let f' := fun r => φ r f
  let B' := fun i => inc (IntermediateField.inclusion hle (B i))
  have ht (k : J) (r : ρ) : (A.t (.inr (k,r)) : K u) = y r (j k) := by
    rw [A.inr]
    exact A.coe_y _ _
  have he (r : ρ) : (f' r : K u) =
      eval (y r) (map (algebraMap F₀ (K u)) P) / eval (y r) (map (algebraMap F₀ (K u)) Q) := by
    rw [eval_map, eval_map]
    exact heval r f P Q hf
  have Hdata := g.to_model (π:=π) (A:=a') (f:=f') L hπ ha hy ht he
  let b := kaehlerBasis A.basis
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ A.E (A.t i) :=
    kaehlerBasis_apply A.basis
  have hc : ∀ z, BLJacColumns.common b (inc z) :=
    BLRowCert.common_field h₀ hb inc.toRingHom (fun i => (A.inl i).symm)
  choose u' hi' hn' hg' using fun r => EightAbs.slope hd L.steps (φ r) hAbs
  have hc' : ∀ᵐ v ∂G.μ, ∀ r,
      (G.abs v π < 1 → 0 ≤ u' r v + BLJacBudget.loss G 2 B' v) ∧
      ∀ R : ℝ, 0 ≤ R → BLJacGain.upper G τ v b r R →
        G.abs v (f' r) ≤ R ^ q * Real.exp (u' r v + BLJacBudget.loss G 2 B' v) := by
    filter_upwards [ae_all_iff.mpr hg', L.steps.discrete] with v htest gap r
    have hcf (z : F₀) : BLJacColumns.common b (φ r (algebraMap F₀ (H F₀ x) z)) := by
      rw [hcommon]
      exact hc _
    have hv (k) : φ r (coord F₀ x (j k)) = A.t (.inr (k,r)) := by
      rw [hφ,A.inr]
    have hi (hv : 0 < τ v) (i) : G.abs v (φ r (coord F₀ x i)) ≤ 1 :=
      g.positive L (hy r) (k:=i) (by rw [hφ]; exact A.coe_y _ _) v hv
    constructor
    · intro hπ'
      have hix (k : J) : G.abs v (φ r (coord F₀ x (j k))) ≤ 1 := by
        obtain ⟨X,hX,he'⟩ := hy r
        rw [hv]
        have he'' : Germ.ofFun (fun i => X i (j k)) = (A.t (.inr (k,r)) : K u) := by
          rw [ht,← he']
          rfl
        apply L.prime_int g.prime (P := π) hπ.symm v hπ' he''
        filter_upwards [g.integral, hX] with i hi₀ hi₁
        exact hi₀ _ hi₁ _
      have hh (k : J) : BLJacAggregate.price G (φ r (coord F₀ x (j k))) v = 0 :=
        max_eq_right (Real.log_nonpos ((G.abs v).nonneg _) (hix k))
      have hlow := (htest r).2
      rw [Fintype.sum_sum_type] at hlow
      simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,hh,hcommon,Finset.sum_const_zero, add_zero] at hlow
      change -2 * (∑ i, BLJacAggregate.price G (B' i) v) ≤ u' r v at hlow
      unfold BLJacBudget.loss
      push_cast
      linarith
    intro R hR hu
    have hr := EightAbs.propagate cert hb (φ r) r hcf hv v (L.trivial_rat v) hi gap
      (htest r).1 R hR hu
    simp only [hcommon] at hr
    exact hr
  have hbnd := EightAbs.budget hd L.steps L.trivial_rat A.basis.1 hb
    Hdata.nonzero (fun k => hc (a₀ k)) (hc π₀) Hdata.values hq Hdata.prime hi' hn' hc'
  have hbase : (∑ i, BLJacBudget.H G (A.t (.inl i))) =
      ∑ i, BLArith.H M (t₀ i : K u) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [A.inl]
    exact L.H_eq (inc (t₀ i))
  have hpen : (∑ i, BLJacBudget.H G (B' i)) = ∑ i, BLArith.H M (B i : K u) :=
    L.sum_H B'
  have hm : BLJacBudget.H G π⁻¹ = θ := Hdata.mass
  rwa [hbase,hpen,hm] at hbnd

end EightBudget
end

namespace EightBudget
open Filter MvPolynomial EightPower EightStable BLBasisPick BLLarge
open BLRowField BLPrime BLRowsFrame
open OAI.NumberTheory.Vojta.Geometry
noncomputable section

variable {P : Polynomial ℤ} {d : ℕ} {l : Ultrafilter Stage}
    {M : Stage → ℕ} {n : Stage → ℤ} {S : Stage → Finset Coord}

theorem no_certificate (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (A : Data P d l M n S) {x : Fin 4 → K l} (hx : x ∈ points l A.T)
    (hl : Law A.F₀ (points l A.T) x)
    {hz : IsTranscendenceBasis A.F₀ (coord A.F₀ x ∘ (Subtype.val : ↥A.s → Fin 4))} :
    ¬ EightAbs.Available (coord A.F₀ x) Subtype.val hz := by
  classical
  rintro ⟨β,fi,de,B,_,ha,hB⟩
  obtain ⟨η,hη,hs⟩ :=
    select_grid A.rows.1 A.large A.stable A.hv A.hInt (Subtype.val : ↥A.s → Fin 4)
  let θ := η / 2
  have ht : 0 < θ := half_pos hη
  obtain ⟨ε,hε,hcost⟩ := EightGrid.choose_rate ht (∑ i, BLArith.H M (B i : K l))
  obtain ⟨L,hL⟩ := exists_nat_gt (2 / ε)
  obtain ⟨q,hLq,f,hf,cert⟩ := hB L
  have h' := hL.trans_le (Nat.cast_le.mpr hLq)
  have hq' : (0:ℝ) < q := (by positivity : (0:ℝ) < 2 / ε).trans h'
  have hq : 0 < q := by exact_mod_cast hq'
  have hc : ((2:ℕ):ℝ) / q < ε := by
    rw [div_lt_iff₀ hq',mul_comm]
    push_cast
    exact (div_lt_iff₀ hε).mp h'
  obtain ⟨U,W,hu,hw,he⟩ := represent x f hf
  have good (u : MvPolynomial (Fin 4) A.F₀) (h : aeval x u ≠ 0) :
      map (algebraMap A.F₀ (K l)) u ∉ ideal l A.T := by
    intro h'
    have hr := mem_vanishingIdeal_iff.mp h' x hx
    change eval x (map (algebraMap A.F₀ (K l)) u) = 0 at hr
    rw [eval_map] at hr
    exact h hr
  obtain ⟨p,a,T,g⟩ := hs θ ht (half_lt_self hη) A.F₀ A.le U W (good U hu) (good W hw)
  let F := g.baseField A.F₀
  have hle : A.F₀ ≤ F := g.le_baseField _
  have hF : F ≤ BLHeight.growthField A.rows.1 := g.baseField_le A.rows.1 A.le
  have hfg : F.FG := g.baseField_fg A.fg
  let : Countable ↥F := g.baseField_countable A.fg
  obtain ⟨s,h₀⟩ := finite_basis hfg
  let π₀ : F := ⟨_,g.prime_in_base A.F₀⟩
  let a₀ := fun i => (⟨_, g.residue_in_base A.F₀ i⟩ : F)
  obtain ⟨k,hk⟩ := BLJacBudget.many_rows ht (hcost _ _ hq hc)
    (B := 2 * ∑ i : ↥s, BLArith.H M (i.val : K l))
  obtain ⟨y,hy,hi,hy'⟩ := A.sample (Fin k) hle g.subset g.large
  obtain ⟨T'⟩ := BLRowsFrame.build (j:=Subtype.val) (x:=y) hfg hle h₀ hi
    (fun r => (hy' r).2.2)
  have h := EightBudget.budget ar iso A.rows.1 g hle hF h₀ π₀ a₀ rfl
    (fun _ => rfl) hl hy (fun i => (hy' i).2.1) T' he hq cert
  rw [Fintype.card_fin] at h
  have hp : 0 < Fintype.card ↥A.s := by
    rw [Fintype.card_coe]
    rcases A.card with e|e|e <;> omega
  exact (not_lt_of_ge h) (hk _ hp)

theorem witness (ar : ArithmeticLimitTheorem) (iso : DlogIsometry)
    (A : Data P d l M n S) :
    ∃ x : Fin 4 → K l, x ∈ points l A.T ∧
      ∃ hz : IsTranscendenceBasis A.F₀
        (coord A.F₀ x ∘ (Subtype.val : ↥A.s → Fin 4)),
        ¬ BLRowCert.Available (coord A.F₀ x) Subtype.val hz ∧
        ¬ EightAbs.Available (coord A.F₀ x) Subtype.val hz := by
  let : Countable ↥A.F₀ := A.countable
  obtain ⟨x,hx,_,hl⟩ := A.sample Unit (le_refl A.F₀)
    (Eventually.of_forall fun _ => Finset.Subset.refl _) A.large
  have hi := Law.independent A.dense (hl ()).2.1
  have hz := BLRowPlace.basis (j:=(Subtype.val : ↥A.s → Fin 4)) hi (hl ()).2.2
  exact ⟨x (),hx (),hz,EightGrid.no_certificate ar iso A (hx ()) (hl ()).2.1,
    no_certificate ar iso A (hx ()) (hl ()).2.1⟩

end
end EightBudget

end
