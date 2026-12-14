import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part077Rank
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part090Kaehler
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part062Length
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank
section

/-!
# Rank of the logarithmic jet space

When the transcendence degree is at most `r`, the order-`n` jet space has rank at most
`(n + 1)^r`. Projecting along linear functionals shows that derivatives over a field
extension still carry each jet space into the next.

Translate the center to zero and choose transverse axes in the image of `omega y z`. The
raising operators extend each pivot in the retained axes to a family of transverse
pivots. Counting this family bounds the number of retained pivots. See the section on
jets on the sheet group in the Schanuel manuscript.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups

variable {ι K : Type*} [Fintype ι] {d : ℕ}

section Width
variable [Field K] [CharZero K]

private lemma exists_partials {I : Type*} [Finite I] {x : I → K}
    (hx : IsTranscendenceBasis ℚ x) :
    ∃ f : I → Derivation ℚ K K, (∀ i j, Function.Commute (f i) (f j)) ∧
      Submodule.span K (Set.range f) = ⊤ := by
  classical
  let := Fintype.ofFinite I
  choose f hf using fun i => Fields.exists_derivation hx.1 (fun j => if i = j then (1 : K) else 0)
  refine ⟨f, fun i j a => ?_, ?_⟩
  · have he : ⁅f i, f j⁆ = 0 := by
      refine Fields.deriv_ext hx (fun k => ?_)
      change f i (f j (x k)) - f j (f i (x k)) = 0
      simp [hf, apply_ite]
    exact sub_eq_zero.mp (show ⁅f i, f j⁆ a = 0 from by rw [he]; rfl)
  · refine top_unique fun D _ => ?_
    have he : D = ∑ i, D (x i) • f i := by
      refine Fields.deriv_ext hx (fun j => ?_)
      symm
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      change ∑ i, D (x i) * f i (x j) = D (x j)
      simp [hf]
    rw [he]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

lemma jet_width {r : ℕ} (hr : Algebra.trdeg ℚ K ≤ (r : Cardinal)) (y z : ι → K) (n : ℕ) :
    Module.finrank K (jet d y z n) ≤ (n + 1)^r := by
  classical
  obtain ⟨I,hI⟩ := exists_isTranscendenceBasis ℚ K
  rw [← hI.cardinalMk_eq_trdeg] at hr
  have := Cardinal.mk_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite I
  rw [Cardinal.mk_fintype, Nat.cast_le] at hr
  obtain ⟨f,hf,hs⟩ := exists_partials hI
  obtain ⟨b,hb⟩ := jet_cover (d:=d) (n:=n) (y:=y) (z:=z) f hf hs
  refine (Submodule.finrank_mono hb).trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans ((Mon.card_le _ _).trans (Nat.pow_le_pow_right (by simp) hr))

end Width

section Extension
variable [Field K] {F : Type*} [Field F]

private lemma extractVec [Algebra K F] (l : F →ₗ[K] K) (v : ι → F) :
    (isBC_vecMap (algebraMap K F)).extract l v = l ∘ v := by
  induction v using (isBC_vecMap (n := ι) (algebraMap K F)).induction with
  | smul s x =>
    rw [IsBC.extract_smul_apply]
    ext i; simp [mul_comm s, ← Algebra.smul_def, mul_comm (l s)]
  | add _ _ a b => ext; simp [a,b]

variable [CharZero K] [CharZero F]

private lemma nabla_extract [Algebra K F] (l : F →ₗ[K] K) (D : Derivation ℚ F F)
    (y : ι → K) (v : Mon ι d → K) :
    l ∘ nabla D (vecMap (algebraMap K F) y) (vecMap (algebraMap K F) v) =
    nabla (l.compDer (D.compAlgebraMap K)) y v := by
  ext m
  simp only [nabla_apply, Function.comp_apply, vecMap_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = l (D (algebraMap K F (y i))) / _ * _
  rw [div_eq_mul_inv, mul_assoc, ← map_inv₀, ← map_natCast (algebraMap K F),
      ← map_mul, ← map_mul, mul_comm _ (algebraMap K F _),
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm _ (l _),
      div_eq_mul_inv, mul_assoc]

lemma nabla_mem_vecSpanJet (σ : K →+* F) (D : Derivation ℚ F F)
    {y z : ι → K} {v : Mon ι d → F} {n : ℕ} (hv : v ∈ vecSpan σ (jet d y z n)) :
    nabla D (vecMap σ y) v ∈ vecSpan σ (jet d y z (n+1)) := by
  let := σ.toAlgebra
  refine nabla_mem_of_mem_span (vecSpan_mono σ (jet_mono (Nat.le_succ n))) ?_ hv
  rintro _ ⟨v,hv,rfl⟩
  apply (isBC_vecMap (algebraMap K F)).mem_spanMap_iff.mpr
  intro l
  rw [extractVec]
  change _ ∘ nabla D (vecMap (algebraMap K F) y) (vecMap (algebraMap K F) v) ∈ _
  rw [nabla_extract]
  exact nabla_mem_jet hv

end Extension

section Motion

variable [CommRing K]

private lemma deriv_evalVec {R : Type*} [CommRing R] [Algebra R K]
    (D : Derivation R K K) (x : ι → K) :
    D ∘ evalVec d x = raiseL (D ∘ x) (evalVec d x) := by
  classical
  have product (f : ι → K) (s : Finset ι) :
      D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, Finset.erase_insert h, D.leibniz,
        smul_eq_mul, smul_eq_mul, add_comm, ih, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (by exact ne_of_mem_of_not_mem hj h |>.symm),
        Finset.prod_insert (fun hx => h (Finset.mem_of_mem_erase hx)), mul_assoc]
  ext m
  rw [raiseL_apply, Function.comp_apply, evalVec_eq, monoEval_prod, product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [evalVec_eq, monoEval_prod, ← Finset.mul_prod_erase _ _ hi, D.leibniz_pow,
    show (lower m i).val i = m.val i - 1 by simp [lower_val], show
      ∏ j ∈ Finset.univ.erase i, x j ^ (lower m i).val j =
      ∏ j ∈ Finset.univ.erase i, x j ^ m.val j by
        exact Finset.prod_congr rfl fun j hj => by
          simp [lower_val,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1],
    Function.comp_apply, smul_eq_mul, nsmul_eq_mul]
  ring

open Polynomial

private def line (x a : ι → K) := fun i => C (x i) + C (a i) * X

private def slopePoly (p : K[X]) : K := (evalRingHom 0) (derivative' p)

private lemma slope_line (x a : ι → K) :
    slopePoly ∘ evalVec d (line x a) = raiseL a (evalVec d x) := by
  change (evalRingHom 0) ∘ (⇑derivative' ∘ _) = _
  rw [deriv_evalVec]
  ext m
  simp only [Function.comp_apply, raiseL_apply, map_sum, map_mul, map_natCast,
    evalVec_eq, map_monoEval]
  simp [line, derivative'_apply]

private lemma slope_mulVec {J : Type*} (M : Matrix J ι K) (p : ι → K[X]) :
    slopePoly ∘ (M.map C *ᵥ p) = M *ᵥ (slopePoly ∘ p) := by
  ext
  simp only [mulVec, dotProduct, slopePoly, Function.comp_apply, Matrix.map_apply, map_sum,
    derivative'_apply, derivative_C_mul, map_mul]
  simp

private lemma raise_eval {J : Type*} [Fintype J] (M : Matrix J ι K) (b : J → K) (x a : ι → K) :
    affMat d M b *ᵥ raiseL a (evalVec d x) = raiseL (M *ᵥ a) (affMat d M b *ᵥ evalVec d x) := by
  rw [← slope_line, ← slope_mulVec, map_affMat, affMat_mulVec_evalVec, affMat_mulVec_evalVec,
    ← slope_line]
  congr 2
  ext i
  simp [line, mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_add, Finset.sum_add_distrib]
  abel

end Motion

variable [Field K] [CharZero K]

lemma raise_aff {J : Type*} [Fintype J] (M : Matrix J ι K) (b : J → K) (a : ι → K)
    (v : Mon ι d → K) :
    affMat d M b *ᵥ raiseL a v = raiseL (M *ᵥ a) (affMat d M b *ᵥ v) := by
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hv : v ∈ Submodule.span K (Set.range (evalVec d)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ hv => obtain ⟨_,rfl⟩ := hv; exact raise_eval ..
  | zero => simp
  | add _ _ _ _ hv hw => simp [mulVec_add, hv, hw]
  | smul _ _ _ hv => simp [mulVec_smul, hv]

lemma nabla_translate [DecidableEq ι] (D : Derivation ℚ K K)
    (y z : ι → K) (v : Mon ι d → K) :
    nabla D y (affMat d 1 z *ᵥ v) =
      affMat d 1 z *ᵥ (D ∘ v + raiseL (D ∘ z - dlog y D) v) := by
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hv : v ∈ Submodule.span K (Set.range (evalVec d)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨x,rfl⟩ := hv
    rw [deriv_evalVec, mulVec_add, raise_aff, raise_aff, affMat_mulVec_evalVec,
      nabla, deriv_evalVec, one_mulVec, one_mulVec, one_mulVec,
      show D ∘ (x+z) = D ∘ x + D ∘ z from funext fun _ => map_add D _ _]
    simp; abel
  | zero =>
    have e : D ∘ (0 : Mon ι d → K) = 0 := by ext; simp
    simp [e,nabla_zero]
  | add v w _ _ hv hw =>
    rw [mulVec_add, nabla_add, hv, hw,
      show D ∘ (v+w) = D ∘ v + D ∘ w from funext fun _ => map_add D _ _,
      map_add, ← mulVec_add, add_add_add_comm]
  | smul c v _ hv =>
    have dc : D ∘ (c • v) = D c • v + c • (D ∘ v) := by ext; simp [D.leibniz]; ring
    rw [mulVec_smul, nabla_smul, hv, dc, map_smul, add_assoc, ← smul_add]
    simp [mulVec_add,mulVec_smul]

/-! ## Highest weight coordinate

We'll count pivots in graded lex order after a linear change of variables.
-/

section Pivot

variable {J : Type*}

def low (ι : Type*) (K : Type*) [Field K] (d l : ℕ) :
    Submodule K (Mon ι d → K) := {
  carrier := {v | ∀ a, l < a.val.degree → v a = 0}
  , add_mem' hx hy a ha := by rw [Pi.add_apply, hx a ha, hy a ha, add_zero]
  smul_mem' _ _ hx a ha := by rw [Pi.smul_apply,hx a ha,smul_zero]
  zero_mem' := fun _ _ => rfl }

omit [CharZero K] in
lemma aff_mem_low {l} (M : Matrix J ι K) {v} (hv : v ∈ low ι K d l) :
    affMat d M 0 *ᵥ v ∈ low J K d l := by
  intro a ha
  refine Finset.sum_eq_zero fun b _ => ?_
  change affMat d M 0 a b * v b = 0
  by_cases h : affMat d M 0 a b = 0
  · rw [h, zero_mul]
  rw [hv b (by rwa [degree_eq_of_affMat h]), mul_zero]

variable [LinearOrder J]

def leads (a : Mon J d) (v : Mon J d → K) : Prop :=
  v a ≠ 0 ∧ ∀ b, toDegLex a.val < toDegLex b.val → v b = 0

def pivots (S : Submodule K (Mon J d → K)) : Set (Mon J d) :=
  {a | ∃ v ∈ S, leads a v}

omit [CharZero K] in
lemma card_pivots [Finite J] (S : Submodule K (Mon J d → K)) :
    Nat.card (pivots S) = Module.finrank K S := by
  classical
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · have ex (a : pivots S) : ∃ v : S, leads a.val v.val :=
      let ⟨v,hv,l⟩ := a.prop; ⟨⟨v,hv⟩,l⟩
    choose v hv using ex
    refine LinearIndependent.fintype_card_le_finrank (b:=v) ?_
    rw [Fintype.linearIndependent_iff]
    intro f h a
    by_contra ha
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => f i ≠ 0))
      (fun i => toDegLex i.val.val) ⟨a, by simp [ha]⟩
    let pr := (LinearMap.proj b.val).comp S.subtype
    replace h := congrArg pr h
    rw [map_zero,map_sum,Finset.sum_eq_single b,map_smul,smul_eq_mul] at h
    · exact mul_ne_zero (Finset.mem_filter.mp hb).2 (hv b).1 h
    · intro c hc hcb
      by_cases f0 : f c = 0
      · rw [f0,zero_smul,map_zero]
      have lt := (hmax c (Finset.mem_filter.mpr ⟨hc,f0⟩)).lt_of_ne (fun e =>
        hcb (Subtype.ext (Mon.ext (toDegLex_injective e))))
      rw [map_smul, show pr (v c) = 0 from (hv c).2 _ lt, smul_zero]
    · simp
  · let f : S →ₗ[K] (pivots S → K) :=
      LinearMap.pi fun a => (LinearMap.proj a.val).comp S.subtype
    suffices Function.Injective f by simpa using LinearMap.finrank_le_finrank_of_injective this
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    ext a
    by_contra ha
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => v.val i ≠ 0))
      (fun i => toDegLex i.val) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    have nz := (Finset.mem_filter.mp hb).2
    have hb : b ∈ pivots S := by
      refine ⟨_,v.prop,nz,fun c hc => by_contra fun ne => hc.not_ge (hmax c ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
    exact nz (congrFun hv ⟨b,hb⟩)

variable {a b : Mon J d} {v u : Mon J d → K}

omit [CharZero K] in
lemma leads.mem_low (hv : leads a v) : v ∈ low J K d a.val.degree :=
  fun _ hc => hv.2 _ (Finsupp.DegLex.lt_iff.mpr (.inl hc))

lemma leads.raise [Fintype J] (hv : leads a v)
    (hu : u ∈ low J K d a.val.degree)
    (j : J) (hb : b.val = a.val + Finsupp.single j 1) :
    leads b (u + raiseL (Pi.single j 1) v) := by
  have aux (c) : (u + raiseL (Pi.single j 1) v) c =
      u c + c.val j * v (lower c j) := by
    rw [Pi.add_apply, raiseL_apply, Finset.sum_eq_single j, Pi.single_eq_same, one_mul]
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne, zero_mul]
    · simp
  have lt : a.val.degree < b.val.degree := by simp [hb]
  constructor
  · rw [aux, hu b lt, zero_add, show lower b j = a by
      exact Mon.ext (by simp [lower_val,hb])]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) hv.1
    simp [hb]
  · intro c hc
    have le : b.val.degree ≤ c.val.degree := by
      rcases Finsupp.DegLex.lt_iff.mp hc with h | ⟨h,_⟩
      · exact h.le
      exact le_of_eq h
    rw [aux, hu c (lt.trans_le le), zero_add]
    by_cases hz : c.val j = 0
    · rw [hz,Nat.cast_zero,zero_mul]
    rw [hv.2 (lower c j) ?_,mul_zero]
    have le : Finsupp.single j 1 ≤ c.val := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
    by_contra! h
    apply hc.not_ge
    rw [hb,toDegLex_add, ← tsub_add_cancel_of_le le, toDegLex_add]
    gcongr
    exact h

end Pivot

/-- At a chosen (prospective) logarithm `z`, discrepancy of `D`
from the rule of logarithmic differentiation. -/
def omega (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D := D ∘ z - dlog y D
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [mul_sub]

def sectionJet {J : Type*} [Fintype J] (S : Submodule K (Mon ι d → K))
    (z : ι → K) (B : Matrix ι J K) : Submodule K (Mon J d → K) :=
  S.comap (affMat d B z).mulVecLin

/-- Advancing a pivot of the jet subspace expressed in an arbitrary basis.
To leading order the derivative just multiplies an appropriate polynomial
by a variable. Derivatives of the (possibly moving!) basis affect only
lower terms, due to homogeneity. -/
lemma advance {J : Type*} [Fintype J] [LinearOrder J]
    {S T : Submodule K (Mon ι d → K)} {B : Matrix ι J K}
    (C : Matrix J ι K) [DecidableEq ι] (inv : B * C = 1)
    {y z : ι → K} {a b : Mon J d}
    (hs : ∀ D v, v ∈ S → nabla D y v ∈ T)
    (ha : a ∈ pivots (sectionJet S z B)) (j : J)
    (dir : B *ᵥ Pi.single j 1 ∈ LinearMap.range (omega y z))
    (hb : b.val = a.val + Finsupp.single j 1) :
    b ∈ pivots (sectionJet T z B) := by
  obtain ⟨v,hv,l⟩ := ha
  obtain ⟨D,e⟩ := dir
  change D ∘ z - dlog y D = _ at e
  let dv := D ∘ (affMat d B 0 *ᵥ v)
  have lowDV : dv ∈ low ι K d a.val.degree := by
    intro m hm
    unfold dv; rw [Function.comp_apply,aff_mem_low B l.mem_low m hm,map_zero]
  refine ⟨_, ?_, l.raise (aff_mem_low C lowDV) j hb⟩
  change affMat d B z *ᵥ _ ∈ T
  change affMat d B z *ᵥ _ ∈ S at hv
  rw [show affMat d B z = affMat d 1 z * affMat d B 0 by simp [affMat_mul],
    ← mulVec_mulVec] at hv ⊢
  specialize hs D _ hv
  rw [nabla_translate, e, ← raise_aff] at hs
  rwa [mulVec_add (affMat _ B _), mulVec_mulVec, ← affMat_mul_linear, inv,
    affMat_one, one_mulVec]

section ShiftCount
variable {J R : Type*} [Fintype J] [Fintype R]

omit [Fintype R] in
private lemma singleInd {P : (R →₀ ℕ) → Prop} (u : R →₀ ℕ) (zero : P 0)
    (succ : ∀ v j, P v → P (v + Finsupp.single j 1)) : P u := by
  induction u using Finsupp.induction₂ with
  | zero => exact zero
  | add_single j c _ _ _ ih =>
    rename_i hc
    clear hc
    induction c with
    | zero => simpa
    | succ c ih => rw [Finsupp.single_add, ← add_assoc]; exact succ _ _ ih

omit [CharZero K] in
lemma shiftCount [LinearOrder (J ⊕ R)]
    {l m : ℕ} (hl : 2*l ≤ d) (S : ℕ → Submodule K (Mon (J ⊕ R) d → K))
    (mono : Monotone S)
    (step : ∀ n a b j, a ∈ pivots (S n) →
      b.val = a.val + Finsupp.single (.inr j) 1 → b ∈ pivots (S (n+1)))
    (V : Submodule K (Mon (J ⊕ R) d → K))
    (sub : V ≤ S m)
    (status : ∀ a ∈ pivots V, a.val.degree ≤ l ∧ ∀ j, a.val (.inr j) = 0) :
    Module.finrank K V * Fintype.card (Mon R l) ≤ Module.finrank K (S (m+l)) := by
  rw [← card_pivots, ← Nat.card_eq_fintype_card, ← Nat.card_prod, ← card_pivots]
  have lift (a : pivots V) (u : R →₀ ℕ) (hu : u.degree ≤ l) :
      ∃ b ∈ pivots (S (m+u.degree)), b.val = a.val.val + u.mapDomain Sum.inr := by
    induction u using singleInd with
    | zero =>
      simp only [map_zero, add_zero]
      obtain ⟨v,hv,h⟩ := a.prop
      exact ⟨_, ⟨_,sub hv,h⟩, by simp⟩
    | succ u j ih =>
      let e := a.val.val + (u + Finsupp.single j 1).mapDomain Sum.inr
      have ele : e.degree ≤ d := by
        have := (status _ a.prop).1
        rw [show e.degree = a.val.val.degree + (u + Finsupp.single j 1).degree by
          simp [e,Finsupp.degree_mapDomain]]
        omega
      rw [map_add,Finsupp.degree_single] at hu ⊢
      obtain ⟨b,hb,he⟩ := ih (by omega)
      exact ⟨⟨e,ele⟩, step _ _ _ j hb
        (by rw [he,add_assoc]; simp [e,Finsupp.mapDomain_add]),rfl⟩
  choose f hf eqn using (fun (a : pivots V) (u : Mon R l) => lift a u.val u.le)
  have h (a) (u : Mon R l) : f a u ∈ pivots (S (m+l)) :=
    let ⟨v,hv,h⟩ := hf a u; ⟨v,mono (Nat.add_le_add_left u.le m) hv,h⟩
  refine Nat.card_le_card_of_injective (fun x => ⟨_,h x.1 x.2⟩) ?_
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  have e := congrArg Mon.val (show f a u = f b v from congrArg Subtype.val he)
  rw [eqn,eqn] at e
  have uv : u = v := by
    apply Mon.ext; ext j
    simpa [(status _ a.prop).2,(status _ b.prop).2,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective] using congrArg (fun g => g (Sum.inr j)) e
  subst v
  exact Prod.ext (Subtype.ext (Mon.ext (add_right_cancel e))) rfl

omit [CharZero K] in
lemma aff_inj {M : Matrix ι J K} [DecidableEq J]
    (b : ι → K) (N : Matrix J ι K) (h : N * M = 1) :
    Function.Injective (affMat d M b).mulVecLin := by
  intro x y hxy
  simpa [mulVec_mulVec,affMat_mul,h] using congrArg ((affMat d N (-(N *ᵥ b))).mulVecLin) hxy

omit [CharZero K] in
lemma aff_tail (M : Matrix ι J K) (v : Mon J d → K) (i : ι)
    (h : ∀ j, M i j = 0) (a : Mon ι d)
    (nz : (affMat d M 0 *ᵥ v) a ≠ 0) :
    a.val i = 0 := by
  by_contra ne
  refine nz (Finset.sum_eq_zero fun b _ => ?_)
  have van : affMat d M 0 a b = 0 := by
    rw [affMat_apply,monoEval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    · rfl
    simp [affine,h,ne]
  exact mul_eq_zero_of_left van _

lemma count [LinearOrder (J ⊕ R)] [DecidableEq ι]
    (S : ℕ → Submodule K (Mon ι d → K)) (mono : Monotone S)
    (y z : ι → K) (step : ∀ n D v, v ∈ S n → nabla D y v ∈ S (n+1))
    (A : Matrix ι J K) (A' : Matrix ι R K)
    (C : Matrix (J ⊕ R) ι K)
    (inv : A.fromCols A' * C = 1) (inv' : C * A.fromCols A' = 1)
    (dir : ∀ j, A.fromCols A' *ᵥ Pi.single (.inr j) 1 ∈ LinearMap.range (omega y z))
    {l : ℕ} (hl : 2*l ≤ d) (m : ℕ) :
    Module.finrank K ↥(low J K d l ⊓ sectionJet (S m) z A) * Fintype.card (Mon R l) ≤
      Module.finrank K (S (m+l)) := by
  let : DecidableEq J := Classical.typeDecidableEq _
  let B := A.fromCols A'
  let E : Matrix (J ⊕ R) J K := Matrix.fromRows 1 0
  have inj := aff_inj (d:=d) (M:=E) 0 (Matrix.fromCols 1 0)
    (by simp [E, Matrix.fromCols_mul_fromRows])
  have be : B * E = A := by simp [B,E,Matrix.fromCols_mul_fromRows]
  let T n := sectionJet (S n) z B
  have wt : Module.finrank K (T (m+l)) ≤ Module.finrank K (S (m+l)) :=
    (Submodule.equivMapOfInjective _ (aff_inj z C inv') _).finrank_eq.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _))
  rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq]
  refine le_trans (shiftCount hl T (fun _ _ h => Submodule.comap_mono (mono h))
    (fun n a b j ha hb => advance C inv (step n) ha (.inr j) (dir j) hb)
    _ ?_ ?_) wt
  · rintro _ ⟨v,⟨_,hv⟩,rfl⟩
    change affMat d B z *ᵥ (affMat d E 0 *ᵥ v) ∈ S m
    rw [mulVec_mulVec,affMat_mul,be,mulVec_zero,zero_add]
    exact hv
  · rintro a ⟨_,⟨v,⟨hv,_⟩,rfl⟩,h⟩
    constructor
    · exact not_lt.mp (fun hlt => h.1 (aff_mem_low E hv a hlt))
    · exact fun j => aff_tail E v _ (by simp [E]) _ h.1

end ShiftCount
end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.Codimension
section

/-!
# Codimension of a moment jet section

For a tuple of length `n` and multiplicity ratio `M`, choose the degree cutoff `d =
degree n M`. Under the transcendence degree and transversality hypotheses, the section
at order `M * d` misses at least a fraction `1 / mulGap n` of the ambient dimension.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module
open Fintype (card)

variable {ι J R K F : Type*} [Fintype ι] [Fintype J] [Fintype R] [Field K] [Field F]

private lemma extend [DecidableEq ι] [DecidableEq (J ⊕ R)]
    (cardR : card J + card R = card ι)
    {A : Matrix ι J F}
    (inj : Function.Injective A.mulVecLin)
    {V : Submodule F (ι → F)}
    (sup : A.mulVecLin.range ⊔ V = ⊤) :
    ∃ (B : Matrix ι R F) (C : Matrix (J ⊕ R) ι F),
      A.fromCols B * C = 1 ∧ C * A.fromCols B = 1 ∧
      ∀ j, A.fromCols B *ᵥ Pi.single (.inr j) 1 ∈ V := by
  obtain ⟨W, sub, hc⟩ := (codisjoint_iff.mpr sup).symm.exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [LinearMap.finrank_range_of_inj inj, finrank_pi, finrank_pi] at dim
  obtain ⟨B, hB⟩ := MumfordTate.F.exists_range W (show finrank F W ≤ card R by omega)
  obtain ⟨C, hC⟩ := (A.fromCols B).mulVecLin.exists_rightInverse_of_surjective
    (by rw [range_fromCols,hB,hc.symm.sup_eq_top])
  have one : A.fromCols B * LinearMap.toMatrix' C = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact hC
  refine ⟨B, _, one, (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by simpa))).mpr one, fun j => ?_⟩
  classical
  apply sub
  rw [mulVec_single_one, ← hB]
  exact ⟨_, mulVec_single_one B j⟩

private lemma cardLower {u n : ℕ} (h : card J ≤ n) :
    u ^ card J ≤ card (Mon J ((n+1)*u)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (card J))
  rw [Mon.card,← Nat.descFactorial_eq_factorial_mul_choose]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)) ?_
  rw [← mul_pow]
  refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right u
    (show card J ≤ n+1 by omega)).trans (by omega)) _

private lemma finrank_low {l d : ℕ} (h : l ≤ d) :
    card (Mon J l) ≤ finrank F (low J F d l) := by
  let r : low J F d l →ₗ[F] Mon J l → F :=
    LinearMap.pi fun a => (LinearMap.proj ⟨a.val,a.le.trans h⟩).comp (low J F d l).subtype
  suffices Function.Surjective r by simpa using LinearMap.finrank_le_finrank_of_surjective this
  intro v
  let w := fun a : Mon J d => if ha : a.val.degree ≤ l then v ⟨a.val,ha⟩ else 0
  refine ⟨⟨w,fun a ha => dite_eq_right (not_le_of_gt ha)⟩, ?_⟩
  ext a
  change w _ = _
  exact dite_eq_left a.le

def extent (n M : ℕ) : ℕ :=
  2 * ((2*M + 2) * (n + 1)) ^ (n-1)

lemma extent_pos (n M : ℕ) : 0 < extent n M := by unfold extent; positivity

def radius (n M : ℕ) : ℕ := (n+1)*extent n M

def degree (n M : ℕ) : ℕ := 2*radius n M

lemma degree_pos (n M : ℕ) : 0 < degree n M := by
  unfold degree radius; have := extent_pos n M; positivity

private lemma upper {n : ℕ} (hn : 0 < n) (M : ℕ) :
    2*(M*degree n M + radius n M + 1)^(n-1) ≤ (extent n M)^n := by
  let u := extent n M
  have hu : 1 ≤ radius n M := Nat.mul_pos (Nat.succ_pos _) (extent_pos n M)
  calc
    _ ≤ 2*((2*M + 2)*(n+1) * u)^(n-1) := by
      gcongr
      calc
        _ ≤ M*degree n M + radius n M + radius n M := by gcongr
        _ = _ := by dsimp only [degree,radius,u]; ring
    _ = u * u^(n-1) := by rw [mul_pow, ← mul_assoc]; rfl
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hn]

def mulGap (n : ℕ) : ℕ :=
  2 * (2*n + 3) ^ n

lemma mulGap_pos (n : ℕ) : 0 < mulGap n := by unfold mulGap; positivity

private lemma conclude {n M : ℕ} (hn : card J ≤ n)
    (V : Submodule F (Mon J (degree n M) → F))
    (h : 2 * finrank F ↥(low J F (degree n M) (radius n M) ⊓ V) ≤ extent n M ^ card J) :
    card (Mon J (degree n M)) ≤
      mulGap n * (card (Mon J (degree n M)) - finrank F V) := by
  let L := low J F (degree n M) (radius n M)
  have tl : extent n M ^ card J ≤ finrank F L :=
    (cardLower hn).trans (finrank_low (show radius n M ≤ degree n M by unfold degree; omega))
  have count := Submodule.finrank_sup_add_finrank_inf_eq L V
  have full := (L ⊔ V).finrank_le
  rw [finrank_pi] at full
  have half : extent n M ^ card J ≤ 2*(card (Mon J (degree n M)) - finrank F V) := by
    change 2 * finrank F ↥(L ⊓ V) ≤ _ at h
    omega
  calc
    _ ≤ (degree n M + 1)^card J := Mon.card_le ..
    _ ≤ ((2*n + 3) * extent n M) ^ card J := by
      gcongr
      calc
        _ ≤ degree n M + extent n M := Nat.add_le_add_left (extent_pos n M) _
        _ = _ := by dsimp only [degree,radius]; ring
    _ ≤ _ := by
      rw [mul_pow,mulGap,mul_comm 2 (_^n),mul_assoc]
      gcongr

variable [CharZero K] [CharZero F]

/-- The preimage of the order-`m` logarithmic jet along the plane `z + Q * v` after
scalar extension from `K` to `F`. -/
def planeJet (i : K →+* F) (y z : ι → K) (Q : Matrix ι J F)
    (d m : ℕ) : Submodule F (Mon J d → F) :=
  sectionJet (vecSpan i (jet d y z m)) (vecMap i z) Q

/-- The jet gap. -/
theorem jet_gap (i : K →+* F) (y z : ι → K) (tr : Algebra.trdeg ℚ K < card ι)
    (Q : Matrix ι J F) (inj : Function.Injective Q.mulVecLin)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (M : ℕ) :
    let d := degree (card ι) M
    card (Mon J d) ≤ mulGap (card ι) * (card (Mon J d) - finrank F (planeJet i y z Q d (M*d))) := by
  intro d
  let n := card ι
  have hn : 0 < n := Nat.cast_pos.mp (bot_le.trans_lt tr)
  have hr : Algebra.trdeg ℚ K ≤ ((n-1 : ℕ) : Cardinal) := by
    rwa [← Cardinal.lt_natCast_add_one_iff, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have jc : card J ≤ n := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  apply conclude jc
  classical
  let R := Fin (n-card J)

  have cardR : card J + card R = n := by simpa [R] using Nat.add_sub_of_le jc
  let : LinearOrder (J ⊕ R) := linearOrderOfSTO WellOrderingRel
  let : DecidableEq (J ⊕ R) := LinearOrder.toDecidableEq
  obtain ⟨B,C,inv₁,inv₂,dir⟩ := extend cardR inj sup
  have h := count (d:=d) (fun k => vecSpan i (jet d y z k))
    (fun _ _ le => vecSpan_mono i (jet_mono le))
    (vecMap i y) (vecMap i z) (fun _ D _ => nabla_mem_vecSpanJet i D)
    Q B C inv₁ inv₂ dir (l:=radius n M) le_rfl (M*d)
  rw [finrank_vecSpan] at h
  let V := low J F d (radius n M) ⊓ planeJet i y z Q d (M*d)
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (extent_pos n M) (card R))
  calc
    _ ≤ 2 * finrank F V * card (Mon R (radius n M)) :=
      Nat.mul_le_mul_left _ (cardLower (by omega))
    _ ≤ 2 * (M*d + radius n M + 1)^(n-1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (h.trans (jet_width hr ..))
    _ ≤ extent n M ^ n := upper hn M
    _ = _ := by rw [← pow_add,cardR]

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep
section

/-!
# Two-step flags and jet preimages

The flag is constant, equal to a chosen subspace, below a degree threshold. From the
threshold onward it is the whole space. For preimages of jet spaces, the construction is
compatible with pullback and scalar extension.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module Specialization MovingFlags
open Fintype (card)

variable {I J K F : Type*} [Fintype I] [Fintype J] [Field K] [Field F]
  [DecidableEq I] [DecidableEq J]

/-- Frame for a single crease jumping up to ⊤ at depth m. -/
structure TwoStep (S : Submodule K (I → K)) (m : ℕ) (A : Frame I K) : Prop where
  levels : ∀ i, A.degree i = 0 ∨ A.degree i = m
  size : (Finset.univ.filter (fun i => A.degree i = 0)).card = finrank K S
  atZero : ∀ v, A.Mem 0 v ↔ v ∈ S

variable {m : ℕ} {A : Frame I K} {S : Submodule K (I → K)}

lemma exists_twoStep (S : Submodule K (I → K)) (hm : 0 < m) :
    ∃ A, TwoStep S m A := by
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq
    (show finrank K S ≤ (Finset.univ : Finset I).card by simpa using S.finrank_le)
  let T := Submodule.span K (Pi.basisFun K I '' (s : Set I))
  have he : finrank K S = finrank K T := by
    rw [← hs]; unfold T; rw [Set.image_eq_range,finrank_span_eq_card]
    · simp
    exact (Pi.basisFun K I).linearIndependent.comp _ Subtype.val_injective
  obtain ⟨f⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  obtain ⟨M,hM⟩ := GeneralLinearGroup.toLin.surjective (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
  refine ⟨⟨fun i => if i ∈ s then 0 else m, M⁻¹⟩,
    (by intro i; by_cases h : i ∈ s <;> simp [h]), ?_, ?_⟩
  · simp [hm.ne',hs]
  intro v
  have hgv : M.val *ᵥ v = g v := by
    change _ = (LinearMap.GeneralLinearGroup.ofLinearEquiv g).val v
    rw [← hM]; rfl
  change (∀ i, 0 < (if i ∈ s then 0 else m) → ((M⁻¹)⁻¹.val *ᵥ v) i = 0) ↔ _
  rw [inv_inv,hgv]
  have hc : v ∈ S ↔ g v ∈ T := by
    constructor
    · exact fun hv => show g (⟨v,hv⟩ : S).val ∈ T from (hg _).symm ▸ (f _).prop
    · intro hv
      obtain ⟨x,hx⟩ := f.surjective ⟨g v,hv⟩
      have e := hg x
      rw [hx] at e
      rw [g.injective e]
      exact x.prop
  rw [hc,Basis.mem_span_image]
  simp [Set.subset_def]
  exact forall_congr' fun i => by by_cases h : i ∈ s <;> simp [h,hm]

lemma TwoStep.le (h : TwoStep S m A) (i : I) : A.degree i ≤ m := by
  rcases h.levels i with e|e <;> simp [e]

lemma TwoStep.map (h : TwoStep S m A) (σ : K →+* F) :
    TwoStep (vecSpan σ S) m (A.map σ) := by
  refine ⟨h.levels, h.size.trans (finrank_vecSpan σ S).symm, ?_⟩
  let I' := {i // 0 < A.degree i}
  let C := A.coor.submatrix (fun i : I' => i.val) id
  have e : S = C.mulVecLin.ker := by
    ext v
    rw [← h.atZero]
    exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩
  rw [e,vecSpan_ker]
  intro v
  exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩

lemma TwoStep.arrow_into (h : TwoStep S m A) {B : Frame J K}
    {P : Matrix I J K} (good : ∀ l, l < m → ∀ v, B.Mem l v → P *ᵥ v ∈ S) :
    B.Arrow A P := by
  intro i j hlt
  dsimp only at hlt
  have hm := h.le i
  have b : B.Mem (B.degree j) (B.mat *ᵥ Pi.single j 1) := by
    intro k hk
    rw [mulVec_mulVec,B.coor_mul_mat,one_mulVec, Pi.single_eq_of_ne]
    exact ne_of_apply_ne _ hk.ne'
  have w := (h.atZero _).mpr (good _ (by omega) _ b) i (by omega)
  rw [mulVec_mulVec,mulVec_mulVec,mulVec_single_one] at w
  exact w

lemma TwoStep.mem (h : TwoStep S m A) {v l} (lt : l < m) (hv : A.Mem l v) :
    v ∈ S := by
  rw [← h.atZero]
  intro i hi
  apply hv
  rcases h.levels i with e|e <;> omega

private lemma crease_retract {V X : Type*} [AddCommGroup V] [AddCommGroup X]
    [Module K V] [Module K X] (S : Submodule K X) (f : V →ₗ[K] X)
    (inj : Function.Injective f) :
    ∃ r : X →ₗ[K] V, r ∘ₗ f = LinearMap.id ∧ ∀ x ∈ S, f (r x) ∈ S := by
  obtain ⟨W,disjoint,sup⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (show f.range ⊓ S ≤ S from inf_le_right)
  have sub : W ≤ S := le_sup_right.trans sup.le
  have ker : (W.mkQ ∘ₗ f).ker = ⊥ := by
    refine bot_unique fun v hv => ?_
    have hw : f v ∈ W := Submodule.Quotient.mk_eq_zero _ |>.mp hv
    have hzero := Submodule.disjoint_def.mp disjoint _ ⟨⟨_,rfl⟩, sub hw⟩ hw
    exact show v = 0 from inj (hzero.trans (map_zero f).symm)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  refine ⟨g ∘ₗ W.mkQ,hg,fun x hx => ?_⟩
  rw [← sup] at hx
  obtain ⟨_,⟨⟨v,rfl⟩,h⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [LinearMap.comp_apply,map_add, show W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw, add_zero, show g (W.mkQ (f v)) = v from LinearMap.congr_fun hg v]

  exact h

lemma TwoStep.inj (h : TwoStep S m A) {B : Frame J K} {P : Matrix I J K}
    (inj : Function.Injective P.mulVecLin)
    (src : TwoStep (S.comap P.mulVecLin) m B) :
    B.Inj A P := by
  obtain ⟨r,e,g⟩ := crease_retract S P.mulVecLin inj
  refine ⟨h.arrow_into (fun _ lt _ hv => src.mem lt hv),
    LinearMap.toMatrix' r, src.arrow_into (fun _ lt x hx => ?_), ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact g x (h.mem lt hx)
  · apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact e

variable [CharZero K] {y z : I → K} {τ : K} {d : ℕ}

def jetPreimage (y z : I → K) (τ : K) (d m : ℕ) : Submodule K (Mon I d → K) :=
  sectionJet (jet d y z m) z (τ • 1)

lemma baseChange_eq (i : K →+* F) :
    vecSpan i (jetPreimage y z τ d m) = planeJet i y z ((i τ) • 1) d m := by
  rw [jetPreimage,sectionJet,vecSpan_comap,map_affMat,
    show (τ • (1 : Matrix I I K)).map i = i τ • 1 by
      ext; simp [Matrix.one_apply,apply_ite i]]
  rfl

omit [DecidableEq J] in
lemma pullback_eq (i : K →+* F) (Q : Matrix I J F) {c : F} (c0 : c ≠ 0) :
    (vecSpan i (jetPreimage y z τ d m)).comap (c • affMat d Q 0).mulVecLin =
      planeJet i y z ((i τ) • Q) d m := by
  rw [baseChange_eq]
  ext v
  simp only [planeJet,sectionJet,Submodule.mem_comap,mulVecLin_apply,
    smul_mulVec,mulVec_smul,mulVec_mulVec]
  rw [affMat_mul,mulVec_zero,zero_add,Matrix.smul_mul,Matrix.one_mul]
  exact Submodule.smul_mem_iff _ c0

/-- The width gap for a list of degrees. Used on the source, where
we need a fixed positive fraction of frame columns at the expensive step. -/
def TopDegreeBound (t m : ℕ) {D : Type*} [Fintype D] (s : D → ℕ) : Prop :=
  (∀ i, s i ≤ m) ∧ card D ≤ t * (Finset.univ.filter (fun i => s i = m)).card

lemma twoStep_gap [CharZero F] (i : K →+* F) (τ0 : τ ≠ 0)
    (tr : Algebra.trdeg ℚ K < card I)
    (Q : Matrix I J F)
    (N : Matrix J I F) (left : N * Q = 1)
    (sup : Q.mulVecLin.range ⊔ LinearMap.range (omega (vecMap i y) (vecMap i z)) = ⊤)
    (M : ℕ) (hM : 0 < M) (hd : d = degree (card I) M) (hm : m = M*d)
    {c : F} (c0 : c ≠ 0) :
    ∃ (U : Frame (Mon I d) K) (V : Frame (Mon J d) F),
      TwoStep (jetPreimage y z τ d m) m U ∧
      TopDegreeBound (mulGap (card I)) m V.degree ∧
      V.Inj (U.map i) (c • affMat d Q 0) := by
  have mp : 0 < m := by rw [hm,hd]; exact Nat.mul_pos hM (degree_pos ..)
  obtain ⟨U,hU⟩ := exists_twoStep (jetPreimage y z τ d m) mp
  obtain ⟨V,hV⟩ := exists_twoStep (planeJet i y z (i τ • Q) d m) mp
  refine ⟨U,V,hU,⟨hV.le,?_⟩,(hU.map i).inj ?_ (by rwa [pullback_eq i Q c0])⟩
  · have width : (Finset.univ.filter (fun j => V.degree j = m)).card =
        card (Mon J d) - finrank F (planeJet i y z (i τ • Q) d m) := by
      rw [← hV.size, ← Finset.card_compl]
      congr 1
      ext j; rcases hV.levels j with e|e <;> simp [e,mp.ne,mp.ne']
    rw [width]
    have t0 := i.injective.ne τ0
    rw [map_zero] at t0
    subst d m
    apply jet_gap i y z tr
    · intro v w e
      rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
      simpa [mulVec_mulVec,left] using congrArg (N.mulVec) (smul_right_injective _ t0 e)
    · rw [show (i τ • Q).mulVecLin = i τ • Q.mulVecLin from map_smul toLin' _ _,
        LinearMap.range_smul _ _ t0]
      exact sup
  · intro v w e
    rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec] at e
    exact aff_inj _ N left (smul_right_injective _ c0 e)

variable {D : Type*} {u : Ultrafilter D} {k : LogScale u}

/-- The frame U over K supervises the pointwise active flag X over ℂ:
identity respects flags from X to U at the fixed embedding.
At the predicting embedding it still respects them up to tiny errors. -/
lemma override (h : K →+* ℂ) (X : Frame (Mon I d) ℂ)
    (good : ∀ v, X.Mem m v → v ∈ planeJet h y z ((h τ) • 1) d m)
    (U : Frame (Mon I d) K) (hU : TwoStep (jetPreimage y z τ d m) m U)
    (f : K →+* UltraGerm u ℂ)
    (close : ∀ a, k.Tiny (f a - constGerm u (h a)))
    (i j) (inv : X.degree j < U.degree i) :
    k.Tiny (Frame.Twist (X.map (constGerm u)) (U.map f) 1 i j) := by
  have ok : X.Arrow (U.map h) 1 := by
    apply (hU.map h).arrow_into
    rw [baseChange_eq]
    intro l lt v hv
    rw [one_mulVec]
    exact good v (fun a ha => hv a (lt.trans ha))
  have van : Frame.Twist X (U.map h) 1 i j = 0 := ok (by
    change -((U.degree i : ℕ) : ℤ) - -(X.degree j : ℤ) < 0
    omega)
  have small : k.All .tiny ((U.map f).coor - (U.map h).coor.map (constGerm u)) :=
    fun p q => close _
  have bound := small.tiny_mul (LogScale.All.constGerm X.mat).toMild i j
  rw [Frame.Twist,Matrix.mul_one] at van ⊢
  rw [Matrix.sub_mul, ← Matrix.map_mul, Matrix.sub_apply, Matrix.map_apply,
    van,map_zero,sub_zero] at bound
  exact bound

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching
section

/-!
# Approximating maps of finite abelian groups by permutations

Hall’s theorem extracts a permutation of a finite set from one on a Cartesian product. For
approximately additive maps with an approximate right inverse, this gives a nearby permutation
at the same scale. We apply it to integer matrix actions on finite cyclic groups.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Filter MovingFlags

/-! ## Recovering a permutation from a coupling -/

/-- Given an amplified permutation, its projected relation contains a permutation on
the smaller set. -/
lemma exists_matching_perm {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y]
    (p : Equiv.Perm (X × Y)) :
    ∃ e : Equiv.Perm X, ∃ j : X → Y, ∀ x, e x = (p (x, j x)).1 := by
  classical
  let := Fintype.ofFinite Y
  let t (x : X) := Finset.univ.image fun y => (p (x,y)).1
  have h (s : Finset X) : s.card ≤ (s.biUnion t).card := by
    have h := Finset.card_le_card (show (s ×ˢ Finset.univ).image p ⊆ (s.biUnion t) ×ˢ Finset.univ from by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨x,y⟩, hxy, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨x, (Finset.mem_product.mp hxy).1, Finset.mem_image.mpr
          ⟨y, Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _⟩)
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_product,
      Finset.card_product, Finset.card_univ] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  obtain ⟨f, hf, g⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
  choose j _ hj using fun x => Finset.mem_image.mp (g x)
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
    j, fun x => (hj x).symm⟩

variable {ι : Type*} {s : Scale ι}

/-- A mesoscopic epimorphism endomap is represented by permutations. -/
lemma permuteQuasi
    {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {f g : ∀ i, X i → X i}
    (hf : s.QuasiAdditive f) (h : s.Near (fun i x => f i (g i x)) (fun _ x => x)) :
    ∃ e : ∀ i, Equiv.Perm (X i), s.Near f (fun i x => e i x) := by
  let p (i : ι) : Equiv.Perm (X i × X i) :=
    { toFun := fun (x,y) => (f i (x - g i y) + y, x - g i y)
      invFun := fun (z,w) => (w + g i (-f i w + z), -f i w + z)
      left_inv := by intro (x,y); simp
      right_inv := by intro (z,w); simp }
  choose e j he using fun i => exists_matching_perm (p i)
  let w (i : ι) (x : X i) := x - g i (j i x)
  have hz := hf.map_add w (fun i x => g i (j i x))
  simp only [w, sub_add_cancel] at hz
  exact ⟨e, hz.trans (((Scale.Near.refl (fun i x => f i (w i x))).add
    (h.comp_right j)).congr_right (fun i x => (he i x).symm))⟩

variable {A : Type*} [Finite A]

/-- Finite error set from Euclidean division coordinate-by-coordinate. -/
private lemma divide {X : Type*} [AddCommGroup X] (π : (A → ℤ) →+ X)
    (hπ : Function.Surjective π) (c : ℤ) (f : X → X) :
    ∃ g : X → X, c ≠ 0 → (∀ x : X, c • x ∈ Set.range f) →
      (Set.range (fun x => f (g x) - x)).encard ≤ ↑(c.natAbs ^ Nat.card A) := by
  by_cases h : c ≠ 0 ∧ ∀ x : X, c • x ∈ Set.range f
  swap
  · exact ⟨id, fun hc hx => (h ⟨hc, hx⟩).elim⟩
  let r : (A → Fin c.natAbs) → X := fun e => π (fun a => -((e a).val : ℤ))
  have h₁ (x : X) : ∃ y, f y - x ∈ Set.range r := by
    obtain ⟨z, rfl⟩ := hπ x
    obtain ⟨y, hy⟩ := h.2 (π (fun a => z a / c))
    let e (a) : Fin c.natAbs := ⟨(z a % c).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ h.1)).mpr (Int.emod_lt _ h.1)⟩
    refine ⟨y, e, ?_⟩
    unfold r
    rw [hy, ← map_zsmul, ← map_sub]
    congr 1
    ext a
    rw [Pi.sub_apply, Pi.smul_apply]
    simp only [e, Int.toNat_of_nonneg (Int.emod_nonneg _ h.1), smul_eq_mul]
    linarith [Int.emod_add_mul_ediv (z a) c]
  choose g hg using h₁
  refine ⟨g, fun _ _ => (Set.encard_le_encard <| Set.range_subset_iff.mpr hg).trans ?_⟩
  rw [← Set.image_univ]
  apply (Set.encard_image_le _ _).trans
  rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ, Nat.card_fun, Nat.card_fin]

/-- Sub-growth ensures negligible logarithms at the associated scale. -/
lemma sub_log_small (r : LogScale s.U)
    (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (hc : r.Sub (seqGerm s.U c)) :
    s.eval (fun i => Real.log (c i).natAbs) = 0 := by
  rw [s.eval_eq_zero_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw, (r.sub_seqGerm _).mp hc (ε/2) (half_pos hε)] with i hi hci
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (s.nonneg _) (Real.log_natCast_nonneg _))]
  by_cases hz : (c i).natAbs = 0
  · rw [hz, Nat.cast_zero, Real.log_zero, mul_zero]
    exact hε
  have h : Real.log (c i).natAbs ≤ ε/2 * r.height i := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    simpa [Int.norm_eq_abs] using hci
  refine (mul_le_mul_of_nonneg_left h (s.nonneg i)).trans_lt ?_
  rw [mul_left_comm, hi, mul_one]
  exact half_lt_self hε

/-- Cokernel killed by sub-growth integers, bounded number of generators. -/
lemma permute_of_denominator {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {f : ∀ i, X i → X i}
    (π : ∀ i, (A → ℤ) →+ X i) (hπ : ∀ i, Function.Surjective (π i))
    (hf : s.QuasiAdditive f)
    (r : LogScale s.U) (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (c : ι → ℤ) (hc : r.Sub (seqGerm s.U c))
    (den : ∀ᶠ i in s.U, c i ≠ 0 ∧ ∀ x : X i, c i • x ∈ Set.range (f i)) :
    ∃ e : ∀ i, Equiv.Perm (X i), s.Near f (fun i x => e i x) := by
  choose g hg using fun i => divide (π i) (hπ i) (c i) (f i)
  refine permuteQuasi hf (g := g)
    (Scale.Thin.of_encard_bound (fun i => (c i).natAbs ^ Nat.card A) ?_
      (den.mono fun i hi => hg i hi.1 hi.2))
  simp_rw [Nat.cast_pow, Real.log_pow]
  rw [s.eval_const_mul, sub_log_small r hw c hc, mul_zero]

/-! ## Application to digit bands -/

open Matrix

lemma permute_iAct {J : Type} [Fintype J] [DecidableEq J]
    (digits : ι → ℕ)
    (r : LogScale s.U) (hw : ∀ᶠ i in s.U, s.weight i * r.height i = 1)
    (M : ι → Matrix J J ℤ)
    (small : r.Sub (seqGerm s.U (fun i => (M i).det)))
    (nonzero : ∀ᶠ i in s.U, (M i).det ≠ 0) :
    ∃ e : ∀ i, Equiv.Perm (ComplexDigits (digits i) J),
      s.Near (fun i x => ComplexDigits.iAct (digits i) (M i) x) (fun i x => e i x) := by
  let π (i) : (J ⊕ J → ℤ) →+ ComplexDigits (digits i) J :=
    { toFun := fun z j => (z (.inl j), z (.inr j))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp }
  refine permute_of_denominator π ?_ (.of_additive (fun i => map_add _))
    r hw (fun i => (M i).det) small ?_
  · intro i x
    refine ⟨Sum.elim (fun j => (x j).1.val) (fun j => (x j).2.val), ?_⟩
    ext <;> simp [π]
  · filter_upwards [nonzero] with i hi
    refine ⟨hi, fun x => ⟨ComplexDigits.iAct _ (M i).adjugate x, ?_⟩⟩
    beta_reduce
    rw [← ComplexDigits.iAct_mul, mul_adjugate]
    funext j
    rw [ComplexDigits.iAct_apply]
    simp [Matrix.smul_apply, Matrix.one_apply]

/-! ## Applying a matrix to each band

Record also that projection and inclusion intertwine the action on a band. -/

variable {J K : Type} [Fintype K] {n m : ℕ}

lemma line_smul (e : Line n →+ Line m) (z : ℤ_[2]) (x : Line n) :
    e (PadicInt.toZModPow n z • x) = PadicInt.toZModPow m z • e x := by
  let u := (PadicInt.toZModPow (max n m) z).val
  have h (t : ℕ) (ht : t ≤ max n m) :
      PadicInt.toZModPow t z = (u : Bits t) := by
    rw [← PadicInt.cast_toZModPow _ _ ht]
    exact ZMod.cast_eq_val _
  rw [h _ (le_max_left ..), h _ (le_max_right ..), Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul]

lemma line_pAct (e : Line n →+ Line m) (M : Matrix J K ℤ_[2])
    (x : ComplexDigits n K) (j : J) :
    e (ComplexDigits.pAct n M x j) = ComplexDigits.pAct m M (e ∘ x) j := by
  simp [ComplexDigits.pAct_apply, line_smul]

lemma proj_pAct (a b : ℕ) (h : n = a + b)
    (M : Matrix J K ℤ_[2]) (x : ComplexDigits n K) :
    (ComplexDigits.goodChart a b h _).proj (ComplexDigits.pAct n M x) =
      ComplexDigits.pAct a M ((ComplexDigits.goodChart a b h _).proj x) :=
  funext (line_pAct (Line.goodChart a b h).proj M x)

lemma incl_pAct (a b : ℕ) (h : n = a + b)
    (M : Matrix J K ℤ_[2]) (x : ComplexDigits b K) :
    (ComplexDigits.goodChart a b h _).incl (ComplexDigits.pAct b M x) =
      ComplexDigits.pAct n M ((ComplexDigits.goodChart a b h _).incl x) :=
  funext (line_pAct (Line.goodChart a b h).incl M x)

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum
section

/-!
# A strict degree bound for jet profiles

The upper estimate uses a two-step flag pulled back from the jet space over the
auxiliary field. The lower estimate uses the degree-zero part of the active flag.
Together they give the strict inequality required by `Certificates`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking
open Fintype (card)

/-- Parameters tuned to an active slope floor set before path seed
generation. -/
structure GapParameters (n : ℕ) (floor : ℝ) (d m : ℕ) : Prop where
  d_pos : 0 < d
  le : d ≤ m
  shape : ∃ M, 0 < M ∧ d = degree n M ∧ m = M*d
  margin : 2 * (d : ℝ) * mulGap n < floor * m

lemma exists_gapParameters (n : ℕ) {floor : ℝ} (h : 0 < floor) :
    ∃ d m, GapParameters n floor d m := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (mulGap n : ℝ) / floor)
  have h0 : 0 < M := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hM)
  let d := degree n M
  have dp : 0 < d := degree_pos ..
  refine ⟨d,M*d,dp, Nat.le_mul_of_pos_left d h0, ⟨M,h0,rfl,rfl⟩, ?_⟩
  rw [mul_right_comm, Nat.cast_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀' h).mp hM) (Nat.cast_pos.mpr dp)

private lemma sum_cut {n d m : ℕ} {floor : ℝ} (h : GapParameters n floor d m)
    {I : Type*} [Fintype I] [Nonempty I] {a : I → ℕ} (w : TopDegreeBound (mulGap n) m a)
    {f : ℕ → ℝ} (pos : ∀ i, 0 ≤ f (a i)) (high : floor * m ≤ f m) :
    2 * (d : ℝ) * card I < ∑ i, f (a i) := by
  let s := Finset.univ.filter (fun i => a i = m)
  have sp : 0 < s.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le w.2)
  calc
    _ ≤ 2 * (d : ℝ) * (mulGap n * (s.card : ℝ)) := by
      gcongr
      exact_mod_cast w.2
    _ < f m * s.card := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (h.margin.trans_le high) (by positivity)
    _ = ∑ i ∈ s, f m := by simp [mul_comm]
    _ = ∑ i ∈ s, f (a i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i)

section Flat

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Type} {u : Ultrafilter D}
  {k s : LogScale u} {N b d m : ℕ}

/-- Flat profiles, with all weight and dormancy data trivialized. -/
def flat (w e : ℕ) (A : Frame I (UltraGerm u ℂ)) : Profile u I :=
  ⟨fun _ => w, A, ⟨fun _ => e,1⟩⟩

lemma tame_flat {w e : ℕ} {A : Frame I (UltraGerm u ℂ)}
    (hw : w ≤ N) (he : e ≤ N) (ha : ∀ i, A.degree i ≤ N)
    (mat : s.All .mild A.mat) (coor : s.All .mild A.coor) :
    (flat w e A).Tame k s N :=
  ⟨fun _ => hw, ha, fun _ => he, mat, coor,
    LogScale.All.sub_one, LogScale.All.sub_one, ShiftGE.one⟩

def oneRow (u : Ultrafilter D) (b d : ℕ) : Profile u Unit :=
  flat b (b+d) ⟨fun _ => 0,1⟩

lemma tame_oneRow (h : b+d ≤ N) : (oneRow u b d).Tame k s N :=
  tame_flat (by omega) h (fun _ => Nat.zero_le _) LogScale.All.sub_one.toMild LogScale.All.sub_one.toMild

/-- The heart of tuning. Weight/dormancy losses cost at most
2d per column relative to the lower profile. -/
lemma price_flat {n : ℕ} {floor : ℝ} [Nonempty I]
    (tune : GapParameters n floor d m) (hm : m ≤ N) (bd : b+d ≤ N)
    {A : Frame I (UltraGerm u ℂ)} (w : TopDegreeBound (mulGap n) m A.degree)
    {a : ℕ → ℝ} (rate : Rate floor N m a) :
    (flat (b+d) b A).degreeSum a < card I * (oneRow u b d).degreeSum a := by
  have cut := sum_cut tune w
    (fun i => rate.base ▸ rate.mono 0 _ (Nat.zero_le _) ((w.1 i).trans hm)) rate.pay
  have dorm := mul_le_mul_of_nonneg_left
    (rate.mono b _ (by omega) bd) (Nat.cast_nonneg (α:=ℝ) (card I))
  simp [oneRow,flat,Profile.degreeSum,rate.base,Finset.sum_sub_distrib]
  linarith only [cut,dorm]

end Flat

lemma via_wt {I L R : Type*} [Zero R]
    {w : I → ℕ} {w' : L → ℕ} {M : Matrix L I R}
    (h : ∀ i j, w j ≤ w' i) : PreservesWeights w w' M := by
  intro i j inv; dsimp only at inv; specialize h i j; omega

lemma via_deg {I L R : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    [CommRing R] {A : Frame I R} {B : Frame L R} {M : Matrix L I R}
    (h : ∀ i j, B.degree i ≤ A.degree j) : A.Arrow B M := by
  intro i j inv; dsimp only at inv; specialize h i j; omega

namespace Focus

variable {ι J D : Type} [Fintype ι] [Fintype J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} {P : ApproxData J y z U}
    {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u}

lemma small_momentMap (d : ℕ) (h : t.Fits k s) :
    k.log.All .sub (momentMap d t.p t.W) :=
  momentMap_sub _ (t.p_small h.high) (t.W_small h.high)

lemma see_momentMap (d : ℕ) :
    (momentMap d t.p t.W).map (glow u) =
    t.see (den P ^ d) • affMat d (P.Q.map t.see) 0 := by
  rw [map_momentMap,t.see_W,← see_den,momentMap_eq,map_pow]

lemma as_seen (d : ℕ) :
    (momentMap d t.p t.W).map (glow u) =
    ((den P ^ d) • affMat d P.Q 0).map t.see := by
  rw [Matrix.map_smulₛₗ t.see t.see _ (map_mul t.see _), map_affMat_linear, see_momentMap]

lemma split_momentMap [DecidableEq J] (d : ℕ) (k : LogScale u) :
    ∃ R : Matrix (Mon J d) (Mon (Option ι) d) (UltraGerm u ℂ),
      R * (momentMap d t.p t.W).map (glow u) = 1 ∧ k.log.All .sub R := by
  classical
  refine ⟨(t.see (den P ^ d))⁻¹ • affMat d (proj P _) 0, ?_, ?_⟩
  · have ne : t.see (den P ^ d) ≠ 0 :=
      (map_ne_zero t.see).mpr (pow_ne_zero d (den_ne _))
    rw [see_momentMap,Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ ne, ← affMat_mul_linear,
      ← proj_map P t.see, ← Matrix.map_mul, proj_left,
      Matrix.map_one _ (map_zero _) (map_one _), affMat_one]
  · rw [map_pow,see_den,← inv_pow, ← proj_map P (constGerm u (A:=ℂ)), ← map_affMat_linear]
    have hp : k.log.Sub (((glow u t.p)⁻¹)^d) :=
      Subring.pow_mem k.log.subRing (x:=(glow u t.p)⁻¹) t.p_inv d
    exact fun i j => hp.mul (k.log.sub_const _)

lemma map_evalColumn_zero {R S : Type*} [CommRing R] [CommRing S]
    {I : Type*} (d : ℕ) (f : R →+* S) :
    (evalColumn d (0 : I → R)).map f = evalColumn d 0 := by
  rw [map_evalColumn, show f ∘ (0 : I → R) = 0 from funext fun _ => map_zero _]

lemma momentMap_evalColumn (d : ℕ) :
    ((momentMap d t.p t.W) * evalColumn d 0).map (glow u) =
      t.see (den P ^ d) • (evalColumn d 0).map (constGerm u (A:=ℂ)) := by
  rw [Matrix.map_mul, see_momentMap, map_evalColumn_zero, map_evalColumn_zero, Matrix.smul_mul]
  congr 1
  ext i j
  change (affMat _ _ _ *ᵥ evalVec d _) i = evalVec d 0 i
  rw [affMat_mulVec_evalVec,mulVec_zero,zero_add]

variable [DecidableEq ι]
    {d b m : ℕ} {X : Profile u (Mon (Option ι) d)}

lemma from_lower (h : t.Fits k s) (p : JetProfile y z m b X) :
    (oneRow u b d).Arrow k s X (momentMap d t.p t.W * evalColumn d 0) := by
  refine Profile.Arrow.strict ((t.small_momentMap d h).mul ?_) (via_wt (fun i _ => (p.weight i).1)) ?_
    (via_deg (fun i _ => (p.dormant i).2))
  · rw [← map_evalColumn_zero d (constGerm u (A:=ℤ))]
    exact .constGerm _
  obtain ⟨F,act,eval,-⟩ := p.steps
  rw [momentMap_evalColumn,act]
  apply Flags.arrow_smul
  intro i j inv
  rw [Frame.Twist, show (oneRow u b d).act.mat = 1 from rfl, Matrix.mul_one]
  apply Flags.mem_map eval (constGerm u) i
  change -(F.degree i : ℤ) - -((0:ℕ):ℤ) < 0 at inv
  change 0 < F.degree i
  omega

lemma into_flat (h : t.Fits k s) (p : JetProfile y z m b X)
    {A : Frame (Mon (Option ι) d) K}
    (hA : TwoStep (jetPreimage y z (z none) d m) m A) :
    X.Arrow k s (flat (b+d) b ((A.map P.lift).map t.see)) 1 := by
  refine ⟨.sub_one, via_wt (fun _ j => (p.weight j).2), ?_,
    fun _ j lt => ((p.dormant j).1.not_gt lt).elim⟩
  obtain ⟨F,act,-,good⟩ := p.steps
  rw [act, Matrix.map_one _ (map_zero _) (map_one _)]
  intro i j inv
  exact override K.val.toRingHom F (by rw [P.adv.tau]; exact good)
    A hA (t.see.comp P.lift) (t.close h.high) i j inv

variable [DecidableEq J]

lemma pull_flat (h : t.Fits k s) (w e : ℕ)
    {A : Frame (Mon (Option ι) d) P.M}
    {B : Frame (Mon J d) P.M}
    (inj : B.Inj A ((den P ^ d) • affMat d P.Q 0)) :
    (flat w e (B.map t.see)).Inj k s (flat w e (A.map t.see)) (momentMap d t.p t.W) := by
  refine ⟨Profile.Arrow.strict (t.small_momentMap d h) (via_wt (fun _ _ => le_rfl)) ?_
    (via_deg (fun _ _ => le_rfl)), ?_, ?_⟩
  · rw [as_seen]
    exact Flags.arrow_map inj.1 _
  · rw [as_seen]
    obtain ⟨R,arr,left⟩ := inj.2
    refine ⟨R.map t.see, ?_, fun _ _ => t.mild h _, Flags.arrow_map arr _⟩
    rw [← Matrix.map_mul,left,Matrix.map_one _ (map_zero _) (map_one _)]
  · obtain ⟨R,left,sub⟩ := t.split_momentMap d k
    exact ⟨R,left,sub,via_wt (fun _ _ => le_rfl), via_deg (fun _ _ => le_rfl)⟩

end Focus

theorem proveCertificates : Certificates := by
  intro ι J _ _ _ _ K y z U P floor h0
  obtain ⟨d,m,tune⟩ := exists_gapParameters (card (Option ι)) h0
  refine ⟨d,m,tune.d_pos,tune.le,?_⟩
  obtain ⟨M,hM,hd,hm⟩ := tune.shape
  obtain ⟨A,B,crease,width,inj⟩ := twoStep_gap (y:=y) (z:=z)
    P.lift (P.adv.z_ne none)
    (by rw [P.adv.trdeg]; exact_mod_cast (by simp : card ι < card (Option ι)))
    P.Q _ (Focus.proj_left P)
    (by rw [sup_comm,Matrix.range_mulVecLin]; exact P.transverse)
    M hM hd hm (pow_ne_zero d (Focus.den_ne P))
  intro D u t k s N b X h mN bd poin
  have bn : b ≤ N := (Nat.le_add_right b d).trans bd
  refine ⟨_, _, _, ?_, ?_, tame_oneRow bd, t.into_flat h poin crease,
    t.pull_flat h _ _ inj, t.from_lower h poin, fun _ => price_flat tune mN bd width⟩
  · exact tame_flat bd bn (fun i => (crease.le i).trans mN)
      (fun _ _ => t.mild h _) (fun _ _ => t.mild h _)
  · exact tame_flat bd bn (fun i => (width.1 i).trans mN)
      (fun _ _ => t.mild h _) (fun _ _ => t.mild h _)

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Transport
section

/-!
# Transport of moment evaluations

Up to the arithmetic depth, a 2-adic evaluation column agrees modulo powers of two with a
column of the integer sample matrix. Affine transport preserves the strict length inequality
for the restricted state.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Growth Growth.LimitState Filter Places PolyAction ArithmeticPlane Kummer DiskDiagram
open scoped Matrix Alphabet

variable {ι I J : Type} [Fintype I] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option I → K} {U : Ultrafilter ℕ}
variable (P : ApproxData J y z U) (d : ℕ)

abbrev packetMap (k : ℕ) := momentMap d (P.p k : ℤ) (P.W k)

abbrev packetColumn (k : ℕ) (σ : Arch) : Matrix (Mon J d) Unit ℤ_[2] :=
  evalColumn d ((χ σ)⁻¹ • -(P.b k σ ∘ P.pivot))

/-! ### Columns agree to arithmetic depth -/

variable {k : ℕ} {σ : Arch}

private lemma pivot_mod {u : J → ℤ} (h : σ ∈ P.packet k u)
    {n} (hn : n ≤ P.d k) (j : J) :
    PadicInt.toZModPow n ((χ σ)⁻¹ • -(P.b k σ (P.pivot j))) =
      ↑((P.p k : ℤ) * u j) := by
  have hs := P.b_shoot h (P.pivot j)
  have a : (P.W k *ᵥ u) (P.pivot j) = (P.p k : ℤ) * u j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j, P.diag]
    · exact fun i _ hi => by rw [P.offdiag _ (Ne.symm hi), zero_mul]
    · simp
  rw [a] at hs
  rw [← map_intCast (PadicInt.toZModPow n), ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [Nat.cast_ofNat]
  apply dvd_trans (pow_dvd_pow _ hn)
  rw [Units.smul_def, smul_eq_mul, mul_neg]
  exact (dvd_mul_of_dvd_right hs (-↑((χ σ)⁻¹))).trans (by
    rw [neg_mul, mul_add, Units.inv_mul_cancel_left, neg_add, sub_eq_add_neg])

theorem packetColumn_action {v : Mon J d} (h : σ ∈ P.packet k (samplePoints J d v)) {n} (hn : n ≤ P.d k) :
    ComplexDigits.pAct n (packetColumn P d k σ)ᵀ =
      ComplexDigits.iAct n ((sampleMatrix J d (P.p k)).submatrix id (fun _ : Unit => v))ᵀ := by
  rw [ComplexDigits.pAct, ComplexDigits.iAct]
  change ComplexDigits.act (((packetColumn P d k σ).map (PadicInt.toZModPow n))ᵀ) =
    ComplexDigits.act (((evalColumn d ((P.p k : ℤ) • samplePoints J d v)).map (Int.castRingHom _))ᵀ)
  rw [packetColumn, map_evalColumn, map_evalColumn]
  have e : PadicInt.toZModPow n ∘ ((χ σ)⁻¹ • -(P.b k σ ∘ P.pivot)) =
      (Int.castRingHom _) ∘ ((P.p k : ℤ) • samplePoints J d v) :=
    funext (pivot_mod P h hn)
  rw [e]

/-! ### Squares -/

variable [DecidableEq J]
open Specialization (returning)

private abbrev pivotAction (k : ℕ) (σ : Arch) (s : ℤ_[2]ˣ) :=
  momentTransport d (χ σ) s (P.b k σ ∘ P.pivot)

private theorem evalColumn_commutes (s : ℤ_[2]ˣ) (n : ℕ) (x) :
    returning n (s • 1) (ComplexDigits.iAct n (evalColumn d 0)ᵀ x) =
      ComplexDigits.pAct n (packetColumn P d k σ)ᵀ (returning n (pivotAction P d k σ s) x) := by
  rw [← ComplexDigits.pAct_cast]
  apply Specialization.returning_pAct (N := (evalColumn d 0).map (Int.castRingHom _))
  rw [packetColumn, pivotAction, momentTransport_evalColumn, map_evalColumn,
    show (Int.castRingHom ℤ_[2]) ∘ (0 : J → ℤ) = 0 from funext fun _ => map_zero _]

variable [DecidableEq I]

abbrev packetAction (k : ℕ) (σ : Arch) (s : ℤ_[2]ˣ) :=
  momentTransport d (χ σ) s (P.b k σ)

private theorem pivotAction_commutes {u : J → ℤ} (h : σ ∈ P.packet k u)
    (s : ℤ_[2]ˣ) (n : ℕ) (x) :
    returning n (pivotAction P d k σ s) (ComplexDigits.iAct n (packetMap P d k)ᵀ x) =
      ComplexDigits.iAct n (packetMap P d k)ᵀ (returning n (packetAction P d k σ s) x) := by
  apply Specialization.returning_iAct (M := packetMap P d k) (N := packetMap P d k)
  change _ * (packetMap P d k).map (Int.castRingHom ℤ_[2]) =
    (packetMap P d k).map (Int.castRingHom ℤ_[2]) * _
  rw [packetMap, map_momentMap]
  simp only [Int.coe_castRingHom, Int.cast_natCast]
  apply momentTransport_momentMap d _ _ _ _ _ _ _ PadicInt.Coe.ringHom
    (fun _ _ he => Subtype.ext he) (Nat.cast_ne_zero.mpr (P.pos k).ne')
  exact funext fun i => (P.b_linear h i).symm

section

variable [StateSpace.Facts] {B : ScaledFamily ι}

abbrev restrictedState (r n : ι → ℕ)
    (x : LimitState B (fun i => ComplexDigits (n i) (Mon (Option I) d))) :
    LimitState B (fun i => ComplexDigits (n i) (Mon J d)) :=
  forward (fun i a => ComplexDigits.iAct _ (packetMap P d (r i))ᵀ a) 1 x

theorem gap_restrictedState {r n : ι → ℕ} {v : Mon J d} {σ : ι → Arch}
    (mem : ∀ᶠ i in B.U, σ i ∈ P.packet (r i) (samplePoints J d v))
    (s : ι → ℤ_[2]ˣ)
    (x : LimitState B (fun i => ComplexDigits (n i) (Mon (Option I) d)))
    (gap : let y := restrictedState P d r n x
           length y < Fintype.card (Mon J d) *
             length (forward (fun i a => ComplexDigits.iAct (n i) (evalColumn d 0)ᵀ a) 1 y)) :
    let z := restrictedState P d r n (relabel
      (fun i => (returning _ (packetAction P d (r i) (σ i) (s i))).toEquiv) x)
    length z < Fintype.card (Mon J d) *
      length (forward (fun i a => ComplexDigits.pAct (n i) (packetColumn P d (r i) (σ i))ᵀ a) 1 z) := by
  dsimp only [restrictedState]
  have h := forward_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (packetMap P d (r i))ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (mem.mono fun i hi => pivotAction_commutes P d hi (s i) (n i))) 1 x

  rw [h, length_relabel (.addEquiv _)]
  have h' := forward_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (evalColumn d 0)ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (.of_forall fun i =>
      evalColumn_commutes P d (k := r i) (σ := σ i) (s i) (n i))) 1 (restrictedState P d r n x)
  dsimp only [restrictedState] at h'
  rw [h', length_relabel (.addEquiv _)]
  exact gap

end
/-! ### Rates -/

section

open MovingFlags

variable {V : Type} {R : DiagramScale ι V} {b : ℕ → ℕ} (B : Bandwidth R b)
variable (ht : Tendsto R.k R.U U)
variable (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)

include B hw in
omit [DecidableEq J] [DecidableEq I] in
theorem depth_rate :
    ∃ m : ℕ, ∀ᶠ i in R.U, b (R.k i) ≤ 2 ^ m * P.d (R.k i) := by
  obtain ⟨C,hC⟩ := B
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((|C| * Real.log 2) / P.η)
    (by norm_num : (1:ℝ)<2)
  have hm' : |C| * Real.log 2 ≤ (2:ℝ)^m * P.η :=
    (div_le_iff₀ P.margin.1).mp hm.le
  use m
  filter_upwards [hC, hw] with i hi hw
  have hk : 1 < (P.k (R.k i) : ℝ) := by exact_mod_cast P.k_large (R.k i)
  have hd := Real.log_le_log (by positivity) (P.depth (R.k i)).1
  rw [Real.log_rpow (by positivity), Real.log_pow] at hd
  rw [hw, ← div_eq_inv_mul, div_le_iff₀ (Real.log_pos hk)] at hi

  have : (b (R.k i) : ℝ) ≤ 2 ^ m * P.d (R.k i) := by
    apply (mul_le_mul_iff_left₀ P.margin.1).mp
    calc
      _ ≤ |C| * Real.log (P.k (R.k i)) * P.η := by
        gcongr
        · exact P.margin.1.le
        · exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_pos hk).le)
      _ = |C| * (P.η * Real.log (P.k (R.k i))) := by ring
      _ ≤ |C| * (P.d (R.k i) * Real.log 2) := by gcongr
      _ = |C| * Real.log 2 * P.d (R.k i) := by ring
      _ ≤ (2 ^ m * P.η) * P.d (R.k i) := by gcongr
      _ = _ := by ring
  exact_mod_cast this

include ht hw in
omit [DecidableEq I] in
theorem sampleMatrix_rate :
    ∃ r : LogScale R.U, (∀ᶠ i in R.U, R.weight i * r.height i = 1) ∧
      r.Sub (seqGerm R.U (fun i => (sampleMatrix J d (P.p (R.k i))).det)) := by
  let f : JetBound.Focus P R.U := ⟨R.k, ht⟩
  let k : LogScale R.U :=
    ⟨fun i => P.k (R.k i), tendsto_natCast_atTop_atTop.comp (P.k_grows.comp ht)⟩
  refine ⟨k.log, ?_, sampleMatrix_det_sub J d (f.p_small (k := k) (fun _ => rfl))⟩
  filter_upwards [hw, k.log.grows.eventually (eventually_gt_atTop 0)] with i h h'
  rw [h]
  exact inv_mul_cancel₀ h'.ne'

end
end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingBounds
section

/-!
# Digit estimates for matrices

Discharge of DigitScale.Facts. For the block estimates:
* block of rounded map: on low input, the output before rounding divided
  by the output threshold is speck-sized; reading high output is thin.
* composition error on low input: first rounding subtracts fractional part
  (bounded), then wraps (thin by the previous analysis of size divided by
  threshold, here the full register width as threshold). Wrap is harmless.
  Error due to fractional part: before final rounding, divided by the output
  threshold, it's speck-sized.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace DigitScale
namespace Check

open Register

variable {X : ι → Type} {M : DigitScale ι}

variable {A : Type}

/-- Subpower bound on absolute size, uniformly in input x. -/
def SubpowerBound (M : DigitScale ι) [Norm A] (f : ∀ i, X i → A) : Prop :=
  ∃ c : ι → ℝ, M.K.log.Sub (seqGerm M.U c) ∧ ∀ i x, ‖f i x‖ ≤ c i

namespace SubpowerBound

section

variable [SeminormedAddCommGroup A] {f g : ∀ i, X i → A}

lemma of_bound (c : ℝ) (h : ∀ i x, ‖f i x‖ ≤ c) : SubpowerBound M f :=
  ⟨fun _ => c, M.K.log.sub_const c, h⟩

lemma const (f : ι → A) (hf : M.K.log.Sub (seqGerm M.U f)) :
    SubpowerBound M (fun i (_ : X i) => f i) :=
  ⟨fun i => ‖f i‖, hf.map (‖·‖) (by simp), fun _ _ => le_rfl⟩

lemma mono {B : Type} [Norm B] {g : ∀ i, X i → B} (hf : SubpowerBound M f)
    (h : ∀ i x, ‖g i x‖ ≤ ‖f i x‖) : SubpowerBound M g :=
  let ⟨c, hc, hf⟩ := hf
  ⟨c, hc, fun i x => (h i x).trans (hf i x)⟩

lemma congr (hf : SubpowerBound M f) (h : ∀ i x, f i x = g i x) : SubpowerBound M g :=
  hf.mono fun i x => (h i x).symm ▸ le_rfl

lemma add (hf : SubpowerBound M f) (hg : SubpowerBound M g) : SubpowerBound M (fun i x => f i x + g i x) :=
  let ⟨c, hc, hf⟩ := hf
  let ⟨d, hd, hg⟩ := hg
  ⟨c+d, hc.add hd, fun i x => (norm_add_le ..).trans (add_le_add (hf i x) (hg i x))⟩

lemma sum {f : α → ∀ i, X i → A} (s : Finset α) (hf : ∀ a, SubpowerBound M (f a)) :
    SubpowerBound M (fun i x => ∑ a ∈ s, f a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_bound 0 (by simp)
  | insert a _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

end

lemma mul [SeminormedRing A] {f g : ∀ i, X i → A}
    (hf : SubpowerBound M f) (hg : SubpowerBound M g) : SubpowerBound M (fun i x => f i x * g i x) :=
  let ⟨c, hc, hf⟩ := hf
  let ⟨d, hd, hg⟩ := hg
  ⟨c*d, hc.mul hd, fun i x => (norm_mul_le ..).trans
    (mul_le_mul (hf i x) (hg i x) (norm_nonneg _) ((norm_nonneg _).trans (hf i x)))⟩

private lemma floor_le (r : ℝ) : ‖⌊r⌋‖ ≤ ‖r‖ + 1 := by
  rw [Int.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_le_abs r, Int.lt_floor_add_one r]
  · linarith [le_abs_self r, Int.floor_le r]

lemma floor {f : ∀ i, X i → ℝ} (hf : SubpowerBound M f) :
    SubpowerBound M (fun i x => ⌊f i x⌋) :=
  let ⟨c, hc, hf⟩ := hf
  ⟨fun i => c i + 1, hc.add M.K.log.sub_one,
    fun i x => (floor_le _).trans (add_le_add (hf i x) le_rfl)⟩

lemma thin {f : ∀ i, X i → ℤ} (hf : SubpowerBound M f) : M.Thin f := by
  obtain ⟨c, hc, hf⟩ := hf
  let b (i : ι) := ⌊c i⌋
  have hc' : M.K.log.Sub (seqGerm M.U (fun i => ‖c i‖ + 1)) :=
    (hc.map (‖·‖) (by simp)).add M.K.log.sub_one
  have hb : M.K.log.Sub (seqGerm M.U b) :=
    hc'.mono <| Germ.coe_le.mpr (.of_forall fun i => (floor_le (c i)).trans (le_abs_self _))
  let d (i : ι) := b i + 1 + b i
  have hd : M.K.log.Sub (seqGerm M.U d) := (hb.add M.K.log.sub_one).add hb
  refine .of_encard_bound (fun i => (d i).natAbs) (MomentPacking.sub_log_small M.K.log ?_ d hd).le ?_
  · exact .of_forall fun i => by rw [M.weight_eq]; exact inv_mul_cancel₀ (M.r_pos i).ne'
  · refine .of_forall fun i => ?_
    have e : Set.range (f i) ⊆ (Finset.Icc (-b i) (b i) : Set ℤ) := by
      rintro _ ⟨x,rfl⟩
      exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by
        simpa [Int.norm_eq_abs] using hf i x)))
    refine (Set.encard_le_encard e).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc, sub_neg_eq_add]
    exact_mod_cast show (d i).toNat ≤ (d i).natAbs by omega

variable {f : ∀ i, X i → ℂ}

lemma re (hf : SubpowerBound M f) : SubpowerBound M (fun i x => (f i x).re) :=
  hf.mono fun _ _ => Complex.abs_re_le_norm _

lemma im (hf : SubpowerBound M f) : SubpowerBound M (fun i x => (f i x).im) :=
  hf.mono fun _ _ => Complex.abs_im_le_norm _

lemma rd (hf : SubpowerBound M f) (n : ι → ℕ) : M.Thin (fun i x => Line.rd (n i) (f i x)) :=
  (hf.re.floor.thin.comp_left fun i a => (a : Bits (n i))).pair
    (hf.im.floor.thin.comp_left fun i a => (a : Bits (n i)))

end SubpowerBound

/-! ## QuasiAdditive-additivity on a single wire -/

variable (M)

lemma quasi_floor : M.QuasiAdditive (fun (_ : ι) (x : ℝ) => ⌊x⌋) := by
  apply SubpowerBound.thin
  apply SubpowerBound.of_bound 2
  rintro _ ⟨a,b⟩
  change ‖⌊a+b⌋ - (⌊a⌋ + ⌊b⌋)‖ ≤ 2
  rw [Int.norm_eq_abs, abs_le]
  push_cast
  constructor
  · linarith [Int.floor_le a, Int.floor_le b, Int.lt_floor_add_one (a+b)]
  · linarith [Int.lt_floor_add_one a, Int.lt_floor_add_one b, Int.floor_le (a+b)]

variable (n : ι → ℕ)

lemma quasi_bits_rd : M.QuasiAdditive (fun i => Bits.rd (n i)) :=
  have c : M.QuasiAdditive (fun i (x : ℤ) => (x : Bits (n i))) :=
    .of_additive fun _ => Int.cast_add
  c.comp (quasi_floor M)

lemma quasi_rd : M.QuasiAdditive (fun i => Line.rd (n i)) :=
  have r : M.QuasiAdditive (fun _ => Complex.re) := .of_additive fun _ _ _ => rfl
  have l : M.QuasiAdditive (fun _ => Complex.im) := .of_additive fun _ _ _ => rfl
  ((quasi_bits_rd M n).comp r).pair ((quasi_bits_rd M n).comp l)

open scoped ComplexConjugate

lemma rd_conj :
    M.Near (fun i z => Line.rd (n i) (conj z)) (fun i z => Line.bar _ (Line.rd (n i) z)) :=
  .pair (.refl _) ((quasi_bits_rd M n).map_neg fun _ => Complex.im)

lemma quasi_bits_frac : M.QuasiAdditive (fun i (x : Bits (n i)) => x.frac) := by
  apply Scale.Thin.of_encard_bound (fun _ => 2) (M.eval_const _).le
  refine .of_forall fun i => ?_
  have h : ({0, -1} : Set ℝ).encard ≤ ↑(2:ℕ) := by
    norm_num [Set.encard_insert_of_notMem]
  refine (Set.encard_le_encard ?_).trans h
  rintro _ ⟨⟨a,b⟩,rfl⟩
  change (a+b).frac - (a.frac + b.frac) ∈ _
  rcases Bits.frac_add a b with e|e
  · exact Or.inl (sub_eq_zero.mpr e)
  · rw [← e, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact Or.inr rfl

lemma quasi_bits_val : M.QuasiAdditive (fun i (x : Bits (n i)) => (x.val : ℝ)) :=
  have c : M.QuasiAdditive (fun i (r : ℝ) => r * 2 ^ n i) := .of_additive fun _ _ _ => add_mul ..
  (c.comp (quasi_bits_frac M n)).congr fun _ _ => div_mul_cancel₀ _ (by positivity)

private lemma quasi_mk : M.QuasiAdditive (fun _ (x : ℝ × ℝ) => Complex.mk x.1 x.2) :=
  .of_additive fun _ _ _ => rfl

lemma quasi_value : M.QuasiAdditive (fun i (x : Line (n i)) => x.value) :=
  have r : M.QuasiAdditive (fun i (x : Line (n i)) => x.1) := .of_additive fun _ _ _ => rfl
  have l : M.QuasiAdditive (fun i (x : Line (n i)) => x.2) := .of_additive fun _ _ _ => rfl
  (quasi_mk M).comp (((quasi_bits_val M n).comp r).pair ((quasi_bits_val M n).comp l))

private lemma value_bar_eq {n} (x : Line n) :
    (Line.bar _ x).value = ⟨x.1.val, (-x.2).val⟩ := rfl

private lemma bar_value_eq {n} (x : Line n) :
    conj x.value = ⟨x.1.val, -(x.2.val : ℝ)⟩ := rfl

lemma value_bar : M.Near (fun i (x : Line (n i)) => (Line.bar _ x).value)
    (fun _ x => conj x.value) := by
  simp only [value_bar_eq, bar_value_eq]
  have h := (quasi_mk M).map_near (.pair (.refl fun i (x : Line (n i)) => (x.1.val : ℝ))
    ((quasi_bits_val M n).map_neg fun _ x => x.2))
  exact h

section

variable {a s b : ℕ}

private lemma bits_cut (x : Bits a) : Bits.rd b (x.val / 2 ^ s) = Bits.cut s b x := by
  have : ⌊(x.val : ℝ) / 2 ^ s⌋ = ↑(x.val / 2 ^ s) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.natCast_ediv, Int.floor_natCast] using
      Int.floor_div_natCast (x.val : ℝ) (2 ^ s)
  rw [Bits.rd, this, Int.cast_natCast]
  rfl

private lemma bits_place (x : Bits a) : Bits.rd b (x.val * 2 ^ s) = Bits.place s b x := by
  rw [mul_comm, show (2:ℝ)^s * x.val = ↑(2^s * x.val) by push_cast; rfl,
    Bits.rd_natCast]
  rfl

private lemma rd_cut (x : Line a) : Line.rd b (x.value / 2 ^ s) = Line.cut s b x := by
  rw [show (2:ℂ)^s = ((2^s : ℝ) : ℂ) by simp]
  simp only [Line.rd, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Line.value_re, Line.value_im, bits_cut]
  rfl

private lemma rd_place (x : Line a) : Line.rd b (x.value * 2 ^ s) = Line.place s b x := by
  rw [show (2:ℂ)^s = ((2^s : ℝ) : ℂ) by simp]
  simp only [Line.rd, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Line.value_re, Line.value_im, mul_zero, sub_zero, zero_add, bits_place]
  rfl

end

lemma quasi_cut (s b : ι → ℕ) : M.QuasiAdditive (fun i (x : Line (n i)) => Line.cut (s i) (b i) x) :=
  have h : M.QuasiAdditive (fun i (z : ℂ) => z / 2 ^ s i) := .of_additive fun _ _ _ => add_div ..
  ((quasi_rd M b).comp (h.comp (quasi_value M n))).congr fun _ x => rd_cut x

lemma quasi_place (s b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : Line (n i)) => Line.place (s i) (b i) x) :=
  have h : M.QuasiAdditive (fun i (z : ℂ) => z * 2 ^ s i) := .of_additive fun _ _ _ => add_mul ..
  ((quasi_rd M b).comp (h.comp (quasi_value M n))).congr fun _ x => rd_place x

/-! ## Wrap discrepancy -/

private lemma bits_wrap (a : ℕ) (r : ℝ) :
    r - (Bits.rd a r).val = Int.fract r + 2 ^ a * ⌊r / 2 ^ a⌋ := by
  rw [Int.fract, sub_add, sub_right_inj, eq_sub_iff_add_eq]
  have : ⌊r / 2 ^ a⌋ = ⌊r⌋ / 2 ^ a := by simpa using Int.floor_div_natCast r (2 ^ a)
  rw [this]
  norm_cast
  rw [Bits.rd, ZMod.val_intCast, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.emod_add_mul_ediv ..

/-- Discrepancy due to flooring. -/
def fract (z : ℂ) : ℂ := ⟨Int.fract z.re, Int.fract z.im⟩

/-- Discrepancy due to taking unsigned reps modulo the register modulus. -/
def wrap (a : ℕ) (z : ℂ) : ℂ :=
  let r := z / 2 ^ a
  2 ^ a * Complex.mk ⌊r.re⌋ ⌊r.im⌋

lemma wrap_eq (a : ℕ) (z : ℂ) :
    z - (Line.rd a z).value = fract z + wrap a z := by
  rw [wrap, show (2:ℂ)^a = ((2^a : ℝ) : ℂ) by simp]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, zero_mul, sub_zero, add_zero,
      Line.rd, Line.value_re, Line.value_im, fract, bits_wrap]

lemma speck_fract (f : ∀ i, X i → ℂ) : SubpowerBound M (fun i x => fract (f i x)) := by
  apply SubpowerBound.of_bound (1 + 1)
  intro i x
  have h (r : ℝ) : |Int.fract r| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h _) (h _))

lemma thin_wrap {f : ∀ i, X i → ℂ} (hf : SubpowerBound M (fun i x => f i x / 2 ^ n i)) :
    M.Thin (fun i x => wrap (n i) (f i x)) :=
  (hf.re.floor.thin.pair hf.im.floor.thin).comp_left fun i p =>
    2 ^ n i * Complex.mk p.1 p.2

private lemma bits_low (a : ℕ) {b : ℕ} (x : Bits b) :
    |((Bits.place 0 a x).val : ℝ)| ≤ 2 ^ b := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  norm_cast
  rw [Bits.place, ZMod.val_natCast, pow_zero, one_mul]
  exact (Nat.mod_le ..).trans (ZMod.val_lt x).le

lemma speck_low (t : ι → ℕ) (f : ∀ i, X i → Line (t i)) :
    SubpowerBound M (fun i x => (Line.place 0 (n i) (f i x)).value / 2 ^ t i) := by
  apply SubpowerBound.of_bound 2
  intro i x
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity), two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (bits_low ..) (bits_low ..))

end Check
namespace Check

open Register

/-! ## Estimates for matrices -/

variable {X : ι → Type} {M : DigitScale ι}

variable (M) (n : ι → ℕ)

section

variable (α) [Finite α]

private lemma slice (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.slice (fun j => s j i) (b i) x) :=
  Scale.QuasiAdditive.piMap (f := fun j i => Line.cut (s j i) (b i)) fun j =>
    quasi_cut M n (s j) b

private lemma inject (s : α → ι → ℕ) (b : ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => ComplexDigits.injectAt (fun j => s j i) (b i) x) :=
  Scale.QuasiAdditive.piMap (f := fun j i => Line.place (s j i) (b i)) fun j =>
    quasi_place M n (s j) b

private lemma value : M.QuasiAdditive (fun i (x : ComplexDigits (n i) α) => x.value) :=
  Scale.QuasiAdditive.piMap (f := fun _ _ => Line.value) fun _ => quasi_value M n

private lemma rd : M.QuasiAdditive (fun i (z : α → ℂ) => ComplexDigits.rd (n i) z) :=
  Scale.QuasiAdditive.piMap (f := fun _ i => Line.rd (n i)) fun _ => quasi_rd M n

private lemma bar_value :
    M.Near (fun i (x : ComplexDigits (n i) α) => (ComplexDigits.bar _ _ x).value)
      (fun _ x => star x.value) := by
  apply Scale.Near.pi
  intro j
  exact (value_bar M n).comp_right fun i (x : ComplexDigits (n i) α) => x j

private lemma bar_rd :
    M.Near (fun i (z : α → ℂ) => ComplexDigits.rd (n i) (star z))
      (fun i z => ComplexDigits.bar _ _ (ComplexDigits.rd (n i) z)) := by
  apply Scale.Near.pi
  intro j
  exact (rd_conj M n).comp_right fun _ (x : α → ℂ) => x j

end

private lemma mulVec [Fintype β] (g : ι → Matrix α β ℂ) :
    M.QuasiAdditive (fun i z => g i *ᵥ z) :=
  .of_additive fun _ _ _ => Matrix.mulVec_add ..

variable [Finite α]

private lemma rounding [Fintype β] (g : ι → Matrix β α ℂ) :
    M.Near (q n (matrixGerm M.U g)) (fun i => ComplexDigits.round (g i)ᵀ) :=
  .of_eventually ((q_flicker ..).mono fun _ h => congrFun h)

section

variable [Finite β]

private lemma quasi (g : Matrix β α (UltraGerm M.U ℂ)) : M.QuasiAdditive (q n g) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  exact (rounding M n g).symm.quasi ((rd α M n).comp
    ((mulVec M (fun i => (g i)ᵀ)).comp (value β M n)))

private lemma add (g h : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near (q n (g + h)) (fun i x => q n g i x + q n h i x) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨h,rfl⟩ := matrixGerm_surjective M.U h
  rw [← matrixGerm_add]
  refine (rounding M n _).trans (.trans ?_ ((rounding M n g).add (rounding M n h)).symm)
  unfold ComplexDigits.round
  simp only [Matrix.transpose_add, Matrix.add_mulVec]
  exact (rd α M n).map_add
    (fun i (x : ComplexDigits (n i) β) => (g i)ᵀ *ᵥ x.value)
    (fun i (x : ComplexDigits (n i) β) => (h i)ᵀ *ᵥ x.value)

private lemma conjugate (g : Matrix β α (UltraGerm M.U ℂ)) :
    M.Near
      (fun i x => q n (g.map (germConj M.U)) i (ComplexDigits.bar _ _ x))
      (fun i x => ComplexDigits.bar _ _ (q n g i x)) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  rw [← matrix_germConj]
  refine ((rounding M n _).comp_right (fun i => ComplexDigits.bar (n i) β)).trans ?_
  have qa : M.QuasiAdditive (fun i => (ComplexDigits.bar (n i) α : _ → _)) := .of_additive fun _ => map_add _
  refine .trans ?_ (qa.map_near (rounding M n g).symm)
  refine .trans ?_ ((bar_rd α M n).comp_right
    (fun i (x : ComplexDigits (n i) β) => (g i)ᵀ *ᵥ x.value))
  unfold ComplexDigits.round
  apply (rd α M n).map_near
  refine ((mulVec M _).map_near (bar_value β M n)).congr_right ?_
  intro i x
  rw [Matrix.star_mulVec, ← Matrix.mulVec_transpose]
  rfl

end

/-! ## Low-high blocks -/

variable {s t : ι → ℕ}

private lemma cut_rd (n s : ℕ) (z : ℂ) :
    Line.cut s (n-s) (Line.rd n z) = Line.rd (n-s) (z / 2 ^ s) := by
  by_cases hs : s ≤ n
  · exact Line.cut_rd (by omega) z
  · rw [show n-s = 0 by omega]
    exact @Subsingleton.elim (ZMod 1 × ZMod 1) _ _ _

private lemma block {f : ∀ i, ComplexDigits (n i) β → ComplexDigits (n i) α}
    (z : ∀ i, ComplexDigits (t i) β → α → ℂ)
    (sz : ∀ j, SubpowerBound M (fun i x => z i x j / 2 ^ s i))
    (near : M.Near (fun i x => ComplexDigits.rd (n i) (z i x))
      (fun i x => f i (ComplexDigits.place 0 (n i) x))) :
    M.BlockThin s t f := by
  refine ((slice α M n (fun _ => s) (n-s)).map_near near).thin ?_
  apply Scale.Thin.pi
  intro j
  exact ((sz j).rd (n-s)).congr fun _ _ => (cut_rd ..).symm

omit [Finite α] in
private lemma speck_mulVec [Fintype β] {g : ι → Matrix β α ℂ}
    (hg : M.Small ((M.dy t / M.dy s) • matrixGerm M.U g)) (f : ∀ i, X i → β → ℂ)
    (hf : ∀ k, SubpowerBound M (fun i x => f i x k / 2 ^ t i)) (j : α) :
    SubpowerBound M (fun i x => ((g i)ᵀ *ᵥ f i x) j / 2 ^ s i) := by
  change SubpowerBound M (fun i x => (∑ k, g i k j * f i x k) / 2 ^ s i)
  simp only [Finset.sum_div]
  refine SubpowerBound.sum Finset.univ fun k =>
    ((SubpowerBound.const (fun i => (2 ^ t i / 2 ^ s i) * g i k j)
      (hg k j)).mul (hf k)).congr fun i x => ?_
  field_simp

omit [Finite α] in
private lemma speck_msg [Fintype β] {g : ι → Matrix β α ℂ}
    (hg : M.Small ((M.dy t / M.dy s) • matrixGerm M.U g)) (j : α) :
    SubpowerBound M (fun i (x : ComplexDigits (t i) β) =>
      ((g i)ᵀ *ᵥ (ComplexDigits.place 0 (n i) x).value) j / 2 ^ s i) := by
  refine speck_mulVec M hg (fun i (x : ComplexDigits (t i) β) => (ComplexDigits.place 0 (n i) x).value) ?_ j
  intro k
  simp only [ComplexDigits.value, ComplexDigits.place_apply]
  exact speck_low M n t fun i (x : ComplexDigits (t i) β) => x k

private lemma msg [Finite β] {g : Matrix β α (UltraGerm M.U ℂ)}
    (hg : M.Small ((M.dy t / M.dy s) • g)) :
    M.BlockThin s t (q n g) := by
  let := Fintype.ofFinite β
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  exact block M n _ (speck_msg M n hg)
    ((rounding M n g).symm.comp_right (fun i (x : ComplexDigits (t i) β) => ComplexDigits.place 0 (n i) x))

private lemma wrap_rd (z : ∀ i, X i → α → ℂ)
    (hz : ∀ j, SubpowerBound M (fun i x => z i x j / 2 ^ n i)) :
    M.Near
      (fun i x => z i x - (ComplexDigits.rd (n i) (z i x)).value)
      (fun i x j => fract (z i x j)) := by
  apply Scale.Near.pi
  intro j
  refine (thin_wrap M n (hz j)).congr ?_
  intro i x
  simp only [Pi.sub_apply, ComplexDigits.rd, ComplexDigits.value, wrap_eq, add_sub_cancel_left]

variable [Fintype β]

private lemma wrap_near (g : ι → Matrix β α ℂ) (z : ∀ i, X i → β → ℂ)
    (hz : ∀ j, SubpowerBound M (fun i x => z i x j / 2 ^ n i)) :
    M.Near
      (fun i x => ComplexDigits.rd (n i) ((g i)ᵀ *ᵥ fun j => fract (z i x j)))
      (fun i x => ComplexDigits.rd (n i) ((g i)ᵀ *ᵥ z i x) -
        ComplexDigits.round (g i)ᵀ (ComplexDigits.rd (n i) (z i x))) := by
  refine ((rd α M n).map_near
    ((mulVec M (fun i => (g i)ᵀ)).map_near (wrap_rd M n z hz).symm)).trans ?_
  simp only [Matrix.mulVec_sub, ComplexDigits.round]
  exact (rd α M n).map_sub _ _

private lemma err [Finite γ]
    {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
    (hg : M.Small ((M.dy s)⁻¹ • g))
    (hh : M.Small ((M.dy t / M.dy n) • h)) :
    M.BlockThin s t (fun i x => q n (h * g) i x - q n g i (q n h i x)) := by
  let := Fintype.ofFinite γ
  obtain ⟨g,rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨h,rfl⟩ := matrixGerm_surjective M.U h
  let z (i : ι) (x : ComplexDigits (t i) γ) := (h i)ᵀ *ᵥ (ComplexDigits.place 0 (n i) x).value
  refine block M n (fun i x => (g i)ᵀ *ᵥ fun j => fract (z i x j)) ?_ ?_
  · refine speck_mulVec M (t := 0) (by simpa only [dy_zero, one_div]) _ ?_
    intro j
    simp only [Pi.zero_apply, pow_zero, div_one]
    exact speck_fract M fun i x => z i x j
  · refine (wrap_near M n g z (speck_msg M n hh)).trans ?_
    apply Scale.Near.of_eventually
    rw [← matrixGerm_mul]
    filter_upwards [q_flicker M.U n g, q_flicker M.U n h,
      q_flicker M.U n (fun i => h i * g i)] with i gi hi mi x
    rw [gi, hi, mi]
    simp only [ComplexDigits.round, z, Matrix.transpose_mul, Matrix.mulVec_mulVec]

end Check

theorem Facts.of_estimates : DigitScale.Facts where
  quasi_slice M n := Check.slice _ M n
  quasi_injectAt M n := Check.inject _ M n
  quasi_q M n := Check.quasi M n
  q_add M n := Check.add M n
  q_germConj M n := Check.conjugate M n
  blockThin_q M n := Check.msg M n
  blockThin_error M := Check.err M _

end DigitScale

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Packing
section

/-!
# Packing moment evaluations

The packing inequality holds up to the arithmetic depth and is stable under addition of
depths. Extending it to the required bandwidth gives `PackingBound` by choosing a sample point
of minimal evaluation length.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

open Growth Growth.LimitState Filter Places PolyAction ArithmeticPlane Kummer DiskDiagram MovingFlags
open scoped Matrix Alphabet

section

variable [StateSpace.Facts]
variable {ι V : Type} [Fintype V] {R : DiagramScale ι V} (S : Center R)

abbrev States (R : DiagramScale ι V) (b : ℕ → ℕ) (α : Type) [Finite α] :=
  ∀ v, Register (R.batch v) (fun i => b (R.k i)) α

/-- Packing ascribed to probes u in a specified bandwidth. Dropping the condition
that the target bound is attained within the grades simplifies the induction. -/
def Pack (u : V → ι → Matrix V Unit ℤ_[2]) (b : ℕ → ℕ) : Prop :=
  ∀ (B : Bandwidth R b) (x : States R b V) (r : States R b Unit),
    S.Related (B.wire V) x → (∀ v, Band 0 1 (x v)) → (∀ v, Band 0 1 (r v)) →
    (∀ v, Map (fun i => ⇑(ComplexDigits.pAct _ (u v i)ᵀ)) (x v) (r v)) →
    ∀ w, ∑ v, length (B := R.batch v) (r v) ≤ length (x w)

/-- Base case. -/
theorem pack_const (u : V → ι → Matrix V Unit ℤ_[2]) (M : ℕ → Matrix V V ℤ)
    (b : ℕ → ℕ)
    (acts : ∀ v, ∀ᶠ i in R.U,
      ComplexDigits.pAct (b (R.k i)) (u v i)ᵀ =
      ComplexDigits.iAct _ ((M (R.k i)).submatrix id (fun _ : Unit => v))ᵀ)
    (near : ∃ e : ∀ i, Equiv.Perm (ComplexDigits (b (R.k i)) V),
      R.Near (fun i => ⇑(ComplexDigits.iAct _ (M (R.k i))ᵀ)) (fun i => ⇑(e i))) : Pack S u b := by
  intro B x r rel _ band arr w
  -- Transfer all probes to packet w.
  let f (v : V) k := ComplexDigits.iAct (b k) ((M k).submatrix id (fun _ : Unit => v))ᵀ
  let p (v : V) : States R b Unit :=
    fun j => forward (fun i => ⇑(f v (R.k i))) 1 (x j)
  have rp v : S.Related (B.wire Unit) (p v) := S.forward rel (B.wire Unit) (f v) 1
  have le (v) : r v ≤ p v v := by
    unfold p
    apply Map.le_forward _ (band v).upper
    exact (arr v).congr_eventually ((acts v).mono fun _ h t => DFunLike.congr_fun h t)
  -- Combined arrow leads to a product.
  have all : Map (fun i => ⇑(ComplexDigits.iAct _ (M (R.k i))ᵀ)) (x w)
      (Register.lineup (fun v => p v w)) := by
    rw [Register.map_to_lineup]
    intro v
    exact map_forward (f := fun i => ⇑(f v (R.k i))) (.of_additive fun _ => map_add _) 1 _
  obtain ⟨e,he⟩ := near
  have eqv := all.of_near he
  have hq : R.QuasiAdditiveEquiv e := eqv.quasi
  calc
    _ ≤ ∑ v, length (p v w) := Finset.sum_le_sum fun v _ =>
      (length_mono (le v)).trans_eq (S.length_eq (rp v) v w)
    _ ≤ _ := by
      rw [← Register.length_lineup, ← length_relabel hq (x w)]
      exact length_mono ((le_relabel hq).mpr eqv)

/-- Glue two bands by grading. -/
theorem pack_add (u : V → ι → Matrix V Unit ℤ_[2]) {a b : ℕ → ℕ}
    (ha : Pack S u a) (hb : Pack S u b) : Pack S u (a+b) := by
  intro W x r rel hx hr arr w
  have A : Bandwidth R a := W.mono (.of_forall fun _ => Nat.le_add_right ..)
  have B : Bandwidth R b := W.mono (.of_forall fun _ => Nat.le_add_left ..)
  let e (α : Type) i : ComplexDigits ((a+b) (R.k i)) α ≃ ComplexDigits (a (R.k i)) α × ComplexDigits (b (R.k i)) α :=
    ComplexDigits.chart _ _ rfl α
  have tile (α) : Tile (e α) := fun _ => ComplexDigits.goodChart ..
  have rq : S.Related (A.wire V) (fun v => gradeQuotient (e V) (x v)) := by
    erw [← funext (fun v => forward_proj_of_le (tile V) (hx v).upper)]
    exact S.forward rel (A.wire V) (fun k => (ComplexDigits.goodChart (a k) (b k) rfl V).proj) 1
  have rk : S.Related (B.wire V) (fun v => gradeKernel (e V) (x v)) := by
    erw [← funext (fun v => back_incl_of_le (tile V) (hx v).lower)]
    exact S.back rel (B.wire V) (fun k => (ComplexDigits.goodChart (a k) (b k) rfl V).incl) 0
  simp_rw [← length_grade (tile Unit), ← length_grade (tile V), Finset.sum_add_distrib]
  apply add_le_add
  · apply ha A _ _ rq (fun v => (hx v).gradeQuotient (tile V)) (fun v => (hr v).gradeQuotient (tile Unit))
    exact fun v => (arr v).gradeQuotient (tile V) (tile Unit)
      (.of_eventually (.of_forall fun _ t => proj_pAct _ _ rfl _ t))
  · apply hb B _ _ rk (fun v => (hx v).gradeKernel (tile V)) (fun v => (hr v).gradeKernel (tile Unit))
    exact fun v => (arr v).gradeKernel (tile V) (tile Unit)
      (.of_eventually (.of_forall fun _ t => (incl_pAct _ _ rfl _ t).symm))

/-- If a depth establishes packing, so do all bands of comparable width. -/
theorem pack_extend (u : V → ι → Matrix V Unit ℤ_[2]) (d : ℕ → ℕ)
    (base : ∀ a, (∀ᶠ i in R.U, a (R.k i) ≤ d (R.k i)) → Pack S u a)
    (m : ℕ) {a : ℕ → ℕ} (h : ∀ᶠ i in R.U, a (R.k i) ≤ 2^m * d (R.k i)) :
    Pack S u a := by
  induction m generalizing a with
  | zero => exact base a (by simpa using h)
  | succ m ih =>
    simp_rw [pow_succ', mul_assoc] at h
    rw [show a = (fun k => a k / 2) + (fun k => a k - a k / 2)
      from funext fun k => by simp only [Pi.add_apply]; omega]
    apply pack_add S u <;> apply ih <;> filter_upwards [h] <;> intros <;> omega

theorem pack_bound [Nonempty V] (u : V → ι → Matrix V Unit ℤ_[2]) (b : ℕ → ℕ)
    (pack : Pack S u b) (B : Bandwidth R b)
    (x : States R b V) (rel : S.Related (B.wire V) x) (hx : ∀ v, Band 0 1 (x v)) :
    ∃ v, Fintype.card V *
      length (forward (fun i => ⇑(ComplexDigits.pAct _ (u v i)ᵀ)) 1 (x v)) ≤ length (x v) := by
  let r : States R b Unit :=
    fun v => forward (fun i => ⇑(ComplexDigits.pAct _ (u v i)ᵀ)) 1 (x v)
  let val : V → RealGerm R.U := fun v => length (r v)
  obtain ⟨v,-,hv⟩ := Finset.exists_min_image _ val Finset.univ_nonempty
  use v
  calc
    _ = ∑ _w : V, val v := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ w, val w := Finset.sum_le_sum hv
    _ ≤ _ := pack B x r rel hx
      (fun j => (hx j).forward (.of_additive fun _ => map_add _))
      (fun _ => map_forward (.of_additive fun _ => map_add _) 1 _) v

end

theorem PackingBound.of_estimates : PackingBound := by
  constructor
  intro _ ι I J _ _ _ _ K y z U P d R ht hw b B S σ mem s x band rel gap
  let u := fun v i => packetColumn P d (R.k i) (σ v i)
  have pack : Pack S u b := by
    obtain ⟨m,hm⟩ := depth_rate P B hw
    apply pack_extend S u P.d _ m hm
    intro a ha
    apply pack_const S u (fun k => sampleMatrix J d (P.p k))
    · intro v
      filter_upwards [mem v, ha] with i h h'
      exact packetColumn_action P d h h'
    · obtain ⟨r,h,small⟩ := sampleMatrix_rate P d ht hw
      apply permute_iAct _ r h
      · simpa only [Matrix.det_transpose]
      · exact .of_forall fun i => by
          rw [Matrix.det_transpose]
          exact sampleMatrix_ne J d (by exact_mod_cast (P.pos (R.k i)).ne')
  let probe : States R b (Mon J d) :=
    fun v => restrictedState P d R.k _ (relabel
      (fun i => (Specialization.returning _ (packetAction P d (R.k i) (σ v i) (s v i))).toEquiv) (x v))
  obtain ⟨v,le⟩ := pack_bound S u b pack B probe
    (S.forward rel (B.wire (Mon J d)) (fun k => ComplexDigits.iAct _ (packetMap P d k)ᵀ) 1)
    (fun v => ((band v).relabel (.addEquiv _)).forward (.of_additive fun _ => map_add _))
  exact not_lt.mpr le (gap_restrictedState P d (mem v) (s v) (x v) (gap v))

end OAI.NumberTheory.Transcendence.Schanuel.MomentPacking

end
end
