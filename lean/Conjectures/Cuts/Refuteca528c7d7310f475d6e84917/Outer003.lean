import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer002
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part061Transfer
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part077Main
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src022

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt Finsupp

variable {σ : Type*} {s p : ℕ} [Fact p.Prime]

theorem smallWt_le_pow [NeZero s] (i : Slot σ s) :
    smallWt p i ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    (Nat.le_pred_of_lt (i.2.isLt.trans_le (step_le i.1)))

variable [Fintype σ] [NeZero s]

theorem sum_smallWt_le (p : ℕ) [Fact p.Prime] :
    (∑ i : Slot σ s, smallWt p i) ≤ (Fintype.card (Slot σ s) : ℝ)*(p:ℝ)^(s-1) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Slot σ s) _ => smallWt_le_pow (p:=p) i)

private noncomputable abbrev weightedFintype {ι : Type*} [Finite ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (d : ℝ) : Fintype {m : ι →₀ ℕ // weight w m ≤ d} :=
  @Fintype.ofFinite _ (finite_weight_le hw d)

def smallMonomials (σ : Type*) [Fintype σ] (s : ℕ) (p : ℕ) [Fact p.Prime] (d : ℝ) :
    Finset (Slot σ s →₀ ℕ) :=
  @Set.toFinset _ {m | weight (smallWt p) m ≤ d}
    (weightedFintype _ (fun i => zero_lt_one.trans_le (smallWt_one_le i)) d)

def largeMonomials (σ : Type*) [Fintype σ] (s : ℕ) [NeZero s] (p : ℕ)
    [Fact p.Prime] (d : ℝ) : Finset (Slot σ s →₀ ℕ) :=
  @Set.toFinset _ {m | weight (largeWt p) m ≤ d}
    (weightedFintype _ (fun i => zero_lt_one.trans_le (largeWt_one_le i)) d)

omit [NeZero s] in
@[simp] theorem mem_smallMonomials {d : ℝ} {m : Slot σ s →₀ ℕ} :
    m ∈ smallMonomials σ s p d ↔ weight (smallWt p) m ≤ d :=
  @Set.mem_toFinset (Slot σ s →₀ ℕ) {n | weight (smallWt p) n ≤ d}
    (weightedFintype (smallWt p) (fun i => zero_lt_one.trans_le (smallWt_one_le i)) d) m

@[simp] theorem mem_largeMonomials {d : ℝ} {m : Slot σ s →₀ ℕ} :
    m ∈ largeMonomials σ s p d ↔ weight (largeWt p) m ≤ d :=
  @Set.mem_toFinset (Slot σ s →₀ ℕ) {n | weight (largeWt p) n ≤ d}
    (weightedFintype (largeWt p) (fun i => zero_lt_one.trans_le (largeWt_one_le i)) d) m

omit [NeZero s] in
theorem smallMonomials_card_pos {d : ℝ} (hd : 0 ≤ d) :
    0 < (smallMonomials σ s p d).card :=
  Finset.card_pos.mpr ⟨0, mem_smallMonomials.mpr (by simpa using hd)⟩

theorem slot_card_pos : 0 < Fintype.card (Slot σ s) := by
  let r : Root σ s := .inr ⟨0, by simp⟩
  let i : Slot σ s := ⟨r, ⟨0, step_pos r⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨i⟩

omit [NeZero s] in
private theorem count_ratio_aux {X : Type*} [Fintype X]
    {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    {f : X → Slot σ s →₀ ℕ} (hf : Function.Injective f)
    (h : ∀ x, weight (smallWt p) (f x) + ∑ i : Slot σ s, smallWt p i ≤ a*C) :
    (Fintype.card X : ℝ) ≤ C^Fintype.card (Slot σ s)*(smallMonomials σ s p a).card := by
  letI inst := weightedFintype (smallWt (σ:=σ) (s:=s) p)
    (fun i => zero_lt_one.trans_le (smallWt_one_le i)) a
  have hc := OAI.NumberTheory.ABC.Decoder.count_ratio (w:=smallWt p)
    (fun i => (smallWt_one_le i).trans' zero_le_one) hf ha hC h
  have he : (smallMonomials σ s p a).card = @Fintype.card _ inst :=
    @Set.toFinset_card _ {m | weight (smallWt p) m ≤ a} inst
  rw [he]
  exact hc

theorem largeMonomials_card_div_smallMonomials_card_le
    {a₀ L₀ q : ℝ} (ha : 0 < a₀) (hq : 0 < q) (hL : 0 ≤ L₀) :
    ((largeMonomials σ s p (L₀*q*(p:ℝ)^(s-1))).card : ℝ) /
      (smallMonomials σ s p (a₀*q*(p:ℝ)^(s-1))).card ≤
      ((L₀ + (Fintype.card (Slot σ s) : ℝ)/q)/a₀)^Fintype.card (Slot σ s) := by
  let P := (p:ℝ)^(s-1)
  let W₀ := Fintype.card (Slot σ s)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 < (W₀:ℝ) := by exact_mod_cast (slot_card_pos (σ:=σ) (s:=s))
  have hC : 0 < (L₀+(W₀:ℝ)/q)/a₀ := by positivity
  let X := ↥(largeMonomials σ s p (L₀*q*P))
  have hc := count_ratio_aux (p:=p) (X:=X) (a:=a₀*q*P) (C:=(L₀+(W₀:ℝ)/q)/a₀)
    (by positivity) hC (f := fun x => x.val) Subtype.val_injective ?_
  · rw [div_le_iff₀]
    · simpa [X, W₀, P] using hc
    · change (0:ℝ) < ((smallMonomials σ s p (a₀*q*P)).card : ℝ)
      exact_mod_cast (smallMonomials_card_pos (σ:=σ) (s:=s) (p:=p)
        (d:=a₀*q*P) (by positivity))
  · intro x
    have hx := mem_largeMonomials.mp x.property
    calc
      _ ≤ L₀*q*P + (W₀:ℝ)*P := add_le_add ((OAI.NumberTheory.ABC.Witt.weight_mono (smallWt_le_largeWt p) x.val).trans hx) (sum_smallWt_le p)
      _ = _ := by field_simp

theorem smallMonomials_card_growth
    {a₀ t q : ℝ} (ha : 0 < a₀) (hq : 0 < q) (ht : 0 ≤ t) :
    ((smallMonomials σ s p ((a₀+t)*q*(p:ℝ)^(s-1))).card : ℝ) /
      (smallMonomials σ s p (a₀*q*(p:ℝ)^(s-1))).card ≤
      (1+(t+(Fintype.card (Slot σ s) : ℝ)/q)/a₀)^Fintype.card (Slot σ s) := by
  let P := (p:ℝ)^(s-1)
  let W₀ := Fintype.card (Slot σ s)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hC : 0 < 1+(t+(W₀:ℝ)/q)/a₀ := by positivity
  let X := ↥(smallMonomials σ s p ((a₀+t)*q*P))
  have hc := count_ratio_aux (p:=p) (X:=X) (a:=a₀*q*P) (C:=1+(t+(W₀:ℝ)/q)/a₀)
    (by positivity) hC (f := fun x => x.val) Subtype.val_injective ?_
  · rw [div_le_iff₀]
    · simpa [X, W₀, P] using hc
    · change (0:ℝ) < ((smallMonomials σ s p (a₀*q*P)).card : ℝ)
      exact_mod_cast (smallMonomials_card_pos (σ:=σ) (s:=s) (p:=p)
        (d:=a₀*q*P) (by positivity))
  · intro x
    calc
      _ ≤ (a₀+t)*q*P + (W₀:ℝ)*P := add_le_add (mem_smallMonomials.mp x.property) (sum_smallWt_le p)
      _ = _ := by field_simp; ring

end Singmaster.Graph
end

end Src022

section Src023

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
open scoped Classical Matrix
variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable (S T : Finset (Slot σ s →₀ ℕ))

def actionMat (g : G σ s (W p s K)) : Matrix (↥S) (↥T) K :=
  Matrix.of fun i j => (aeval (point g) (monomial i.val (1 : K))).coeff j.val

def tests (K : Type*) [CommRing K] : Matrix (↥T) (↥S) K :=
  Matrix.of fun b v => if b.val = v.val then 1 else 0

def frame (g : G σ s (W p s K)) : Matrix (↥S) (↥T) K :=
  actionMat S T g * (actionMat T T g)⁻¹

def packetSpan (g : G σ s (W p s K)) : Submodule K (↥S → K) :=
  (actionMat S T g).mulVecLin.range

variable {S T}
omit [Fintype σ] [NeZero s] [Fact p.Prime] in
theorem tests_mul {ι : Type*} (h : T ⊆ S) (M : Matrix (↥S) ι K) (b : ↥T) (i : ι) :
    (tests S T K * M) b i = M ⟨b.val, h b.property⟩ i := by
  classical
  have he (v : ↥S) : b.val = v.val ↔ (⟨b.val, h b.property⟩ : ↥S) = v :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  simp [Matrix.mul_apply, tests, he]

theorem tests_actionMat (h : T ⊆ S) (g : G σ s (W p s K)) :
    tests S T K * actionMat S T g = actionMat T T g := by
  ext b i
  rw [tests_mul h]
  rfl

variable [CharP K p]
theorem det_actionMat (T : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    (actionMat T T g).det = 1 :=
  det_translate g Subtype.val Subtype.val_injective

theorem tests_frame (h : T ⊆ S) (g : G σ s (W p s K)) :
    tests S T K * frame S T g = 1 := by
  rw [frame, ← Matrix.mul_assoc, tests_actionMat h, Matrix.mul_nonsing_inv]
  rw [det_actionMat]
  exact isUnit_one

theorem frame_actionMat (S T : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    frame S T g * actionMat T T g = actionMat S T g := by
  rw [frame, Matrix.mul_assoc, Matrix.nonsing_inv_mul, Matrix.mul_one]
  rw [det_actionMat]
  exact isUnit_one

theorem frame_range (S T : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    (frame S T g).mulVecLin.range = packetSpan S T g := by
  apply le_antisymm
  · rw [frame, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [packetSpan, ← frame_actionMat S T g, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

theorem frame_tests_mem {g : G σ s (W p s K)} (h : T ⊆ S)
    {u : ↥S → K} (hu : u ∈ packetSpan S T g) :
    (frame S T g) *ᵥ (tests S T K *ᵥ u) = u := by
  rw [← frame_range] at hu
  obtain ⟨b,rfl⟩ := hu
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec _ (tests _ _ _) _, tests_frame h,
    Matrix.one_mulVec]

theorem frame_eq_of_span {g h : G σ s (W p s K)} (hTS : T ⊆ S)
    (he : packetSpan S T g ≤ packetSpan S T h) : frame S T g = frame S T h := by
  apply Matrix.ext_of_mulVec_single
  intro b
  have hm := frame_tests_mem (g:=h) hTS (he (by
    rw [← frame_range]
    exact LinearMap.mem_range_self (frame S T g).mulVecLin (Pi.single b 1)))
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec _ (tests _ _ _) _, tests_frame hTS, Matrix.one_mulVec] at hm
  exact hm.symm

theorem finrank_packetSpan [Nontrivial K] (h : T ⊆ S) (g : G σ s (W p s K)) :
    Module.finrank K (packetSpan S T g) = T.card := by
  have hi : Function.Injective (frame S T g).mulVecLin := by
    intro x y he
    have := congrArg (tests S T K).mulVec he
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,tests_frame h,Matrix.one_mulVec]
      using this
  rw [←frame_range, LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_coe]

omit [CharP K p] in
theorem packetSpan_mono {T' : Finset (Slot σ s →₀ ℕ)} (h : T ⊆ T')
    (S : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    packetSpan S T g ≤ packetSpan S T' g := by
  rw [packetSpan, packetSpan, Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val,h i.property⟩,rfl⟩

theorem packetSpan_full (S : Finset (Slot σ s →₀ ℕ)) (g : G σ s (W p s K)) :
    packetSpan S S g = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨(actionMat S S g)⁻¹ *ᵥ x,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv,Matrix.one_mulVec]
  rw [det_actionMat]
  exact isUnit_one

omit [Fintype σ] [CharP K p] [Fact p.Prime] in
theorem weight_small_le_large (m : Slot σ s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (largeWt p) m := by
  rw [weight_apply,weight_apply]
  exact Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (smallWt_le_largeWt p i) _

omit [CharP K p] [Fact p.Prime] in
theorem weight_large_le (m : Slot σ s →₀ ℕ) :
    weight (largeWt p) m ≤ s * weight (smallWt p) m := by
  simp only [weight_eq_sum,nsmul_eq_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left (largeWt_le p i) (by positivity)

theorem tests_subset {D d : ℝ} (h : s*d ≤ D) :
    smallMonomials σ s p d ⊆ largeMonomials σ s p D := by
  intro m hm
  exact mem_largeMonomials.mpr ((weight_large_le m).trans
    ((mul_le_mul_of_nonneg_left (mem_smallMonomials.mp hm) (Nat.cast_nonneg _)).trans h))

theorem packetSpan_unrestricted (D : ℝ) (g : G σ s (W p s K)) :
    packetSpan (largeMonomials σ s p D) (smallMonomials σ s p D) g = ⊤ := by
  apply top_unique
  rw [←packetSpan_full (largeMonomials σ s p D) g]
  exact packetSpan_mono (fun m hm => mem_smallMonomials.mpr
    ((weight_small_le_large m).trans (mem_largeMonomials.mp hm))) _ _

def packet (ι : Type) [Fintype ι] (p s : ℕ) [Fact p.Prime] [NeZero s]
    (D d : ℝ) (hd : 0 ≤ d) (h : s*d ≤ D) :
    OAI.NumberTheory.ABC.Decoder.Packet (G ι s (W p s (ZMod p))) p where
  V := ↥(largeMonomials ι s p D)
  B := ↥(smallMonomials ι s p d)
  inhV := ⟨0, tests_subset h (mem_smallMonomials.mpr (by simpa using hd))⟩
  inhB := ⟨0, mem_smallMonomials.mpr (by simpa using hd)⟩
  π := tests _ _ _
  F := frame _ _
  left_inv g := tests_frame (tests_subset h) g

end Singmaster.Graph
end

end Src023

section Src024

noncomputable section
namespace Singmaster.Graph

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Classical

variable {σ τ K : Type*} [CommRing K]
variable {w : σ → ℝ} {u : τ → ℝ} {d : ℝ}

theorem low_aeval_monomial (f : σ → MvPolynomial τ K) (hf : ∀ i, Low u (w i) (f i))
    (m : σ →₀ ℕ) (c : K) :
    Low u (Finsupp.weight w m) (aeval f (monomial m c)) := by
  rw [aeval_monomial, algebraMap_eq]
  apply Low.C_mul
  have hprod : Low u (∑ i ∈ m.support, (m i:ℝ)*w i)
      (∏ i ∈ m.support, f i ^ m i) :=
    Low.prod (fun i _ => (hf i).pow (m i))
  simpa only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, nsmul_eq_mul] using hprod

theorem high_aeval (f : σ → MvPolynomial τ K) (hf : ∀ i, Low u (w i) (f i))
    {P : MvPolynomial σ K} (hP : High w d P) : High u d (aeval f P) := by
  rw [P.as_sum, map_sum]
  apply OnSupp.sum
  intro m hm
  exact (low_aeval_monomial f hf m (P.coeff m)).high (hP m hm)

theorem coeff_aeval_eq_of_low (f : σ → MvPolynomial τ K) (hf : ∀ i, Low u (w i) (f i))
    {P Q : MvPolynomial σ K} (hPQ : ∀ m, Finsupp.weight w m ≤ d → P.coeff m = Q.coeff m)
    (k : τ →₀ ℕ) (hk : Finsupp.weight u k ≤ d) :
    (aeval f P).coeff k = (aeval f Q).coeff k := by
  have hsub : High w d (P-Q) := by
    intro m hm
    apply lt_of_not_ge
    intro hn
    exact mem_support_iff.mp hm (by rw [coeff_sub]; exact sub_eq_zero.mpr (hPQ m hn))
  have hhigh := high_aeval f hf hsub
  apply sub_eq_zero.mp
  by_contra hn
  have hs : k ∈ (aeval f (P-Q)).support := mem_support_iff.mpr (by
    simpa only [map_sub, coeff_sub] using hn)
  exact (not_lt_of_ge hk) (hhigh k hs)

theorem keep_weight_eq_sum (P : MvPolynomial σ K) (T : Finset (σ →₀ ℕ))
    (hT : ∀ m, Finsupp.weight w m ≤ d → m ∈ T) :
    keep (fun m => Finsupp.weight w m ≤ d) P =
      ∑ m ∈ T.filter (fun m => Finsupp.weight w m ≤ d), monomial m (P.coeff m) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_keep]
  simp only [coeff_sum_apply, coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases hm : Finsupp.weight w m ≤ d
  · simp [hm, hT m hm]
  · simp [hm]

theorem coeff_aeval_eq_sum_of_low (f : σ → MvPolynomial τ K)
    (hf : ∀ i, Low u (w i) (f i)) (P : MvPolynomial σ K)
    (T : Finset (σ →₀ ℕ)) (hT : ∀ m, Finsupp.weight w m ≤ d → m ∈ T)
    (k : τ →₀ ℕ) (hk : Finsupp.weight u k ≤ d) :
    (aeval f P).coeff k = ∑ m ∈ T, P.coeff m * (aeval f (monomial m (1:K))).coeff k := by
  have hPQ : ∀ m, Finsupp.weight w m ≤ d →
      P.coeff m = (keep (fun m => Finsupp.weight w m ≤ d) P).coeff m := by
    intro m hm
    unfold MvPolynomial.coeff
    rw [coeff_keep, ite_eq_left hm]
  rw [coeff_aeval_eq_of_low f hf hPQ k hk, keep_weight_eq_sum P T hT, map_sum, coeff_sum_apply]
  have he (m : σ →₀ ℕ) :
      (aeval f (monomial m (P.coeff m))).coeff k =
        P.coeff m * (aeval f (monomial m (1:K))).coeff k := by
    have hm : monomial m (P.coeff m) = C (P.coeff m) * monomial m 1 := by rw [C_mul_monomial, mul_one]
    simp only [hm, map_mul, aeval_C, algebraMap_eq, coeff_C_mul_apply]
  simp_rw [he]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m _ hm
  have hd : d < Finsupp.weight w m := lt_of_not_ge (fun h => hm (Finset.mem_filter.mpr ⟨hT m h,h⟩))
  have hz : (aeval f (monomial m (1:K))).coeff k = 0 :=
    (low_aeval_monomial f hf m (1:K)).coeff_eq_zero (hk.trans_lt hd)
  exact mul_eq_zero_of_right _ hz

def weightLeFinset [Finite σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finset (σ →₀ ℕ) :=
  letI : Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := finite_weight_le hw d
  letI := Fintype.ofFinite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}
  (Finset.univ : Finset {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_weightLeFinset [Finite σ] (hw : ∀ i, 0 < w i) (m : σ →₀ ℕ) :
    m ∈ weightLeFinset w hw d ↔ Finsupp.weight w m ≤ d := by
  classical
  simp [weightLeFinset]

end Singmaster.Graph
end

end Src024

section Src025

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt Finsupp
open scoped Classical Matrix
variable {σ τ K R : Type*} [CommRing K] [CommRing R] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {g h : G σ s (W p s K)}

theorem Deep.map (hh : Deep h) (f : K →+* R) : Deep (Graph.map (W.map f) h) := by
  refine ⟨fun i => map_mem_V f (hh.1 i),fun a => ?_⟩
  rw [map_poly,coeff_map_apply]
  exact map_mem_V f (hh.2 a)

variable [Fintype σ] [CharP K p]
variable (S : Finset (Slot σ s →₀ ℕ)) {d : ℝ}

theorem point_of_increment (g : G σ s (W p s K)) (x : G σ s (W p s (MvPolynomial τ K))) :
    (fun i => aeval (get (normal x)) (point g i)) =
      get (normal (map (W.map C) g * x)) := by
  rw [aeval_point,algebraMap_eq,act,cell_get_of_short (short_normal x),normal_mul_normal]

theorem jet_mem (g : G σ s (W p s K)) {w : τ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : G σ s (W p s (MvPolynomial τ K))} (hx : Small w x)
    (k : τ →₀ ℕ) (hk : weight w k ≤ d) :
    (fun v : ↥S => (aeval (get (normal (map (W.map C) g * x)))
      (monomial v.val (1:K))).coeff k) ∈ packetSpan S (smallMonomials σ s p d) g := by
  let y := get (normal x)
  let b : ↥(smallMonomials σ s p d) → K := fun i => (aeval y (monomial i.val (1:K))).coeff k
  refine ⟨b,?_⟩
  funext v
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply,dotProduct,←point_of_increment,
    ←aeval_bind₁,←aeval_eq_bind₁]
  have hy : ∀ i, Low w (smallWt p i) (y i) := (hx.normal hw).get
  refine Eq.trans ?_ (coeff_aeval_eq_sum_of_low y hy (aeval (point g) (monomial v.val (1:K)))
    (smallMonomials σ s p d) (fun _ h => mem_smallMonomials.mpr h) k hk).symm
  exact Finset.sum_attach (smallMonomials σ s p d)
    (fun m => (aeval (point g) (monomial v.val (1:K))).coeff m *
      (aeval y (monomial m (1:K))).coeff k)

theorem packetSpan_mul_deep_le (g : G σ s (W p s K)) (hh : Deep h) (d : ℝ) :
    packetSpan S (smallMonomials σ s p d) (g*h) ≤
      packetSpan S (smallMonomials σ s p d) g := by
  rw [packetSpan,Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let x : G σ s (W p s (MvPolynomial (Slot σ s) K)) := cell p X
  let a : G σ s (W p s (MvPolynomial (Slot σ s) K)) := map (W.map C) h
  have hx : Small (smallWt p) x := small_cell (fun _ => Low.X le_rfl)
  have hw : ∀ j : Slot σ s, 0 ≤ smallWt p j := fun _ => zero_le_one.trans (smallWt_one_le _)
  have ha : Deep a := hh.map C
  have he : get (normal (map (W.map C) g * (a*x*a⁻¹))) = point (g*h) := by
    rw [← mul_assoc, normal_mul_deep _ ha.inv, ← mul_assoc,point,map_mul]
    rfl
  have hm := jet_mem S g hw (hx.conjugate hw a) i.val (mem_smallMonomials.mp i.property)
  rw [he] at hm
  exact hm

theorem packetSpan_normal_eq (he : normal g = normal h) (d : ℝ) :
    packetSpan S (smallMonomials σ s p d) g =
      packetSpan S (smallMonomials σ s p d) h := by
  apply le_antisymm
  · simpa only [mul_inv_cancel_left] using
      (packetSpan_mul_deep_le S h (normal_eq_iff.mp he.symm) d)
  · simpa only [mul_inv_cancel_left] using
      (packetSpan_mul_deep_le S g (normal_eq_iff.mp he) d)

theorem frame_normal_eq (he : normal g = normal h) (hB : (smallMonomials σ s p d) ⊆ S) :
    frame S (smallMonomials σ s p d) g = frame S (smallMonomials σ s p d) h :=
  frame_eq_of_span hB (packetSpan_normal_eq S he d).le

end Singmaster.Graph
end

end Src025

section Src026

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open scoped Classical
variable {σ K R : Type*} [CommRing K] [CommRing R] {p s E : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]

abbrev Param (σ : Type*) (s : ℕ) := Option (Slot σ s)
abbrev Axis (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] := MvPolynomial (Param σ s) K

def evalAt (x : K) : Axis σ s K →+* MvPolynomial (Slot σ s) K :=
  (aeval (fun j => Option.elim j (C x) X)).toRingHom

def around (x : K) : Axis σ s K →+* Axis σ s K :=
  (aeval (fun j => Option.elim j (C x + X none) (fun v => X (some v)))).toRingHom

def axisWt (E : ℕ) (j : Param σ s) : ℝ :=
  Option.elim j ((E:ℝ)⁻¹) (fun _ => 0)

def jetWt (p : ℕ) (j : Param σ s) : ℝ := Option.elim j 1 (smallWt p)

omit [NeZero s] [Fintype σ] in
theorem jetWt_nonneg (j : Param σ s) : 0 ≤ jetWt p j := by
  cases j with
  | none => exact zero_le_one
  | some i => exact zero_le_one.trans (smallWt_one_le i)

structure Path (E : ℕ) (u : K → G σ s (W p s K)) where
  poly : G σ s (W p s (Axis σ s K))
  grade : Graded (axisWt E) poly
  eval : ∀ x, map (W.map (evalAt x)) poly = map (W.map C) (u x)
  shift : ∀ x, ∃ t : G σ s (W p s (Axis σ s K)), Small (jetWt p) t ∧
    normal (map (W.map (around x)) poly) = normal (map (W.map C) (u x) * t)

variable {u : K → G σ s (W p s K)}

omit [Fintype σ] in
theorem map_C_fixed {τ ι : Type*} (f : MvPolynomial τ K →+* MvPolynomial ι K)
    (hf : ∀ x, f (C x) = C x) (g : G σ s (W p s K)) :
    map (W.map f) (map (W.map C) g) = map (W.map C) g := by
  apply entry_injective
  funext r
  apply W.ext
  intro j
  simp only [entry_map,W.slot_map,hf]

variable [CharP K p]

def Path.left (h : Path E u) (a : G σ s (W p s K)) :
    Path E (fun x => a * u x) where
  poly := map (W.map C) a * h.poly
  grade := (Graded.constant _).mul h.grade
  eval x := by
    rw [map_mul,map_C_fixed _ (fun z => aeval_C _ _),h.eval,map_mul]
  shift x := by
    obtain ⟨t,ht,he⟩ := h.shift x
    refine ⟨t,ht,?_⟩
    rw [map_mul,map_C_fixed _ (fun z => aeval_C _ _),← normal_mul_normal,he,
      normal_mul_normal,map_mul,mul_assoc]

def Path.axes (h : Path E u) : Slot σ s → Axis σ s K :=
  act h.poly (fun i => X (some i))

omit [CharP K p] in
theorem Path.degree (h : Path E u) (i : Slot σ s) :
    Deg (axisWt E) (largeWt p i) (h.axes i) :=
  deg_act h.grade (fun j => Deg.X (i:=some j) (zero_le_one.trans (largeWt_one_le (p:=p) j))) i

omit [CharP K p] in
theorem Path.specialize (h : Path E u) (x : K) :
    evalAt x ∘ h.axes = point (u x) := by
  have hx : (evalAt (σ:=σ) (s:=s) x) ∘ (fun i => X (some i)) = X := by
    funext i
    exact aeval_X (fun j => Option.elim j (C x) X) (some i)
  rw [axes,act_map,h.eval,hx,point]

theorem Path.change (h : Path E u) (x : K) :
    ∃ t : G σ s (W p s (Axis σ s K)), Small (jetWt p) t ∧
      around x ∘ h.axes = get (normal (map (W.map C) (u x) * t)) := by
  obtain ⟨t,ht,he⟩ := h.shift x
  let a : G σ s (W p s (Axis σ s K)) := map (W.map C) (u x)
  let b := map (W.map (around x)) h.poly
  let c := (a*t)⁻¹*b
  let y : G σ s (W p s (Axis σ s K)) := cell p (fun i => X (some i))
  have hc : Deep c := normal_eq_iff.mp he.symm
  have hbe : b = a*t*c := (mul_inv_cancel_left _ _).symm
  have hy : Small (jetWt p) y := small_cell (fun i => Low.X le_rfl)
  have hw : ∀ i : Param σ s, 0 ≤ jetWt p i := jetWt_nonneg
  refine ⟨t*(c*y*c⁻¹),ht.mul hw (hy.conjugate hw c),?_⟩
  have hx : (around (σ:=σ) (s:=s) x) ∘ (fun i => X (some i)) =
      (fun i => X (some i)) := by
    funext i
    exact aeval_X (fun j => Option.elim j (C x + X none) (fun v => X (some v))) (some i)
  rw [axes,act_map,hx,act]
  change get (normal (b*y)) = get (normal (a*(t*(c*y*c⁻¹))))
  have heq : a*(t*(c*y*c⁻¹)) = b*y*c⁻¹ := by rw [hbe]; simp only [mul_assoc]
  rw [heq, normal_mul_deep _ hc.inv]

end Singmaster.Graph
end

end Src026

section Src027

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
open scoped Classical
variable {σ K : Type*} [CommRing K] {p s E D : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]

omit [NeZero s] [Fintype σ] in
theorem axis_degree (hE : 0 < E) {f : Axis σ s K}
    (hf : Deg (axisWt E) (D:ℝ) f) (m : Slot σ s →₀ ℕ) :
    ((optionEquivRight K (Slot σ s) f).coeff m).natDegree ≤ E * D := by
  have h : (E:ℝ) • axisWt (σ:=σ) (s:=s) E =
      fun j => Option.elim j 1 (fun _ => (0:ℝ)) := by
    funext i
    cases i <;> simp [axisWt,hE.ne']
  have hs := hf.scaled (Nat.cast_nonneg E)
  rw [h,←Nat.cast_mul] at hs
  exact option_degree_coarse (fun _ => le_rfl) hs m

variable {u : ZMod p → G σ s (W p s (ZMod p))} {d : ℝ}

def Extends (E : ℕ) (d : ℝ) (u : ZMod p → G σ s (W p s (ZMod p)))
    (t : ℤ) (z : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) → ZMod p) : Prop :=
  ∃ f : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) → Polynomial (ZMod p),
    (∀ v, (f v).natDegree ≤ E * D) ∧
    (∀ v, (f v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (j : ℕ), (fun v => (Polynomial.taylor (x : ZMod p) (f v)).coeff j)
      ∈ packetSpan (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p ((d+(j:ℝ)+1)*((p:ℝ)^(s-1)))) (u x)

theorem Path.generator (H : Path E u) (hE : 0 < E) (t : ℤ) (m : ↥(smallMonomials σ s p (d*((p:ℝ)^(s-1))))) :
    Extends (D:=D) E d u t ((actionMat (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u t)).col m) := by
  let M (v : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1))))) := monomial v.val (1 : ZMod p)
  let f (v : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1))))) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval H.axes (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v),?_,?_,?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    rw [mul_assoc]
    have hMv : Deg (largeWt p) ((D*p^(s-1) : ℕ):ℝ) (M v) := by
      push_cast
      exact Deg.monomial (mem_largeMonomials.mp v.property)
    exact axis_degree hE (hMv.aeval H.degree) _
  · intro v
    have he : (fun i => aeval (fun j => Option.elim j (C (t:ZMod p)) X) (H.axes i)) =
        point (u t) := H.specialize _
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff,←AlgHom.comp_apply,comp_aeval,he]
    rfl
  · intro x j
    apply Cartier.taylor_coeff_lower_mem
    intro r hr
    obtain ⟨y,hy,hx⟩ := H.change (x:ZMod p)
    have he : (fun i => aeval (fun j => Option.elim j
        (C (x:ZMod p)+X none) (fun v => X (some v))) (H.axes i)) =
        get (normal (map (W.map C) (u x) * y)) := hx
    simp only [f,optionEquivRight_taylor_coeff,optionEquivRight_coeff_coeff,
      ←AlgHom.comp_apply,comp_aeval,he]
    refine jet_mem (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (u x) jetWt_nonneg hy _ ?_
    unfold jetWt
    rw [weight_option]
    have hm := mem_smallMonomials.mp m.property
    have hb : (r:ℝ) ≤ (j+1:ℝ)*((p:ℝ)^(s-1)) := by exact_mod_cast hr.le
    linarith only [hm,hb]

theorem Path.interpolate (H : Path E u) (hE : 0 < E) (t : ℤ) {z : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) → ZMod p}
    (hz : z ∈ packetSpan (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u t)) : Extends E d u t z := by
  rw [packetSpan,Matrix.range_mulVecLin] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m,rfl⟩ := hy
    exact H.generator hE t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x j => ?_⟩
    simp only [map_zero,Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w,hd,he,hw⟩ := ih
    obtain ⟨w',hd',he',hw'⟩ := ih'
    refine ⟨fun v => w v + w' v,fun v => ?_,by simp [he,he'],fun x j => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add,Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x j) (hw' x j)
  | smul r y _ ih =>
    obtain ⟨w,hd,he,hw⟩ := ih
    refine ⟨fun v => r • w v,fun v => ?_,by simp [Polynomial.eval_smul,he],fun x j => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul,Polynomial.coeff_smul]
      exact Submodule.smul_mem _ _ (hw x j)

theorem Path.interpolate_field (H : Path E u) (hE : 0 < E) (t : ZMod p)
    {z : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) → ZMod p} (hz : z ∈ packetSpan (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u t)) :
    ∃ f : ↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) → Polynomial (ZMod p),
      (∀ v, (f v).natDegree ≤ E * D) ∧
      (∀ v, (f v).eval t = z v) ∧
      ∀ (x : ZMod p) (j : ℕ), (fun v => (Polynomial.taylor x (f v)).coeff j)
        ∈ packetSpan (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p ((d+(j:ℝ)+1)*((p:ℝ)^(s-1)))) (u x) := by
  have ht : ((t.val:ℤ):ZMod p) = t := by simp
  obtain ⟨f,hf,hv,hj⟩ := H.interpolate (d:=d) hE (t.val:ℤ) (z:=z) (by rwa [ht])
  rw [ht] at hv
  exact ⟨f,hf,hv,fun x j => by simpa using hj (x.val:ℤ) j⟩

end Singmaster.Graph
end

end Src027

section Src028

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport
open scoped Classical Matrix
variable {σ : Type} {p s E D ν m q : ℕ} [Fact p.Prime] [NeZero s] [Fintype σ]
variable {d d' ε a ω : ℝ}
variable {u : ZMod p → G σ s (W p s (ZMod p))}

omit [NeZero s] [Fact p.Prime] [Fintype σ] in
theorem small_power_bound {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (h : 2*n*t ≤ 1) :
    (1+t)^n ≤ 1+2*n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at h ⊢
    have hx : 2*n*t ≤ 1 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hx) (by positivity : 0 ≤ 1+t)).trans
    linarith only [mul_le_mul_of_nonneg_right hx ht]

omit [NeZero s] in
theorem small_incl (h : d ≤ d') :
    smallMonomials σ s p (d*((p:ℝ)^(s-1))) ⊆ smallMonomials σ s p (d'*((p:ℝ)^(s-1))) :=
  fun _ hm => mem_smallMonomials.mpr ((mem_smallMonomials.mp hm).trans
    (mul_le_mul_of_nonneg_right h (by positivity)))

theorem raw_line_rank (H : Path E u) (hE : 0 < E)
    (hν : d + ν ≤ d') (hD : s*d' ≤ D)
    (hg : (((smallMonomials σ s p (d'*((p:ℝ)^(s-1))))).card:ℝ) ≤ (1+ε)*((smallMonomials σ s p (d*((p:ℝ)^(s-1))))).card) (hm : m ≤ p) (z : ZMod p) :
    ((discrepancy (fun j : Hermite.Slot m ν => frame (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u j.1.val))
      (fun i => frame (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u (z + i.1.val))) (Hermite.matrix z)).rank : ℝ) ≤
      (2*ε*(m*ν : ℝ) + (E:ℝ)*D) * (((smallMonomials σ s p (d*((p:ℝ)^(s-1))))).card:ℝ) := by
  have ht : (smallMonomials σ s p (d'*((p:ℝ)^(s-1)))) ⊆ (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) := tests_subset (by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hD (by positivity))
  have hsmall : (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) ⊆ (smallMonomials σ s p (d'*((p:ℝ)^(s-1)))) := small_incl ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hν)
  have hw (i : ↥(smallMonomials σ s p (d*((p:ℝ)^(s-1))))) :
      Extends E d u (0:ℤ) ((frame (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u ((0:ℤ):ZMod p))).col i) := by
    apply H.interpolate hE
    rw [←frame_range]
    exact ⟨_, Matrix.mulVec_single_one _ i⟩
  choose w wd we ws using hw
  let L : Hermite.Line (ZMod p) (↥(largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1))))) (↥(smallMonomials σ s p (d*((p:ℝ)^(s-1))))) ν (E*D) ε :=
    { F := fun x => frame (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (u x)
      π := tests (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d*((p:ℝ)^(s-1)))) (ZMod p)
      left_inv := fun _ => tests_frame (hsmall.trans ht) _
      plus := fun x => packetSpan (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (d'*((p:ℝ)^(s-1)))) (u x)
      sub := fun x => by rw [frame_range]; exact packetSpan_mono hsmall (largeMonomials σ s p ((D:ℝ)*((p:ℝ)^(s-1)))) (u x)
      size := fun x => by rw [finrank_packetSpan ht,Fintype.card_coe]; exact hg
      w := w
      degree := wd
      constantCoeff := fun i v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero,Matrix.col_apply] using we i v
      samples := fun i x j hj => by
        have hj' : (j:ℝ)+1 ≤ ν := by exact_mod_cast hj
        exact packetSpan_mono (small_incl (by linarith only [hν,hj'])) _ _ (ws i x j) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro i j e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at hv
    exact Fin.ext hv
  simpa only [L,Int.cast_natCast,Int.cast_add,ZMod.natCast_zmod_val,Nat.cast_mul,
    Fintype.card_coe] using L.rank_bound m (z.val:ℤ) hinj

theorem aperture_growth (ha : 0 < a) (hq : 0 < q) (hω : 0 ≤ ω)
    (hs : 4*(Fintype.card (Slot σ s))*ω ≤ a) (hb : ((Fintype.card (Slot σ s)):ℝ) ≤ ω*q) :
    ((smallMonomials σ s p ((a+ω)*q*((p:ℝ)^(s-1)))).card:ℝ) ≤
      (1+4*(Fintype.card (Slot σ s))*ω/a) * (smallMonomials σ s p (a*q*((p:ℝ)^(s-1)))).card := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hm : ((Fintype.card (Slot σ s)):ℝ)/q ≤ ω := (div_le_iff₀ hq').mpr hb
  have ht : 0 ≤ (ω+((Fintype.card (Slot σ s)):ℝ)/q)/a := by positivity
  have h' : 2*(Fintype.card (Slot σ s))*((ω+((Fintype.card (Slot σ s)):ℝ)/q)/a) ≤ 4*(Fintype.card (Slot σ s))*ω/a := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ha.le
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Slot σ s)))]
  have hy := h'.trans ((div_le_one ha).mpr hs)
  have hL : 0 < ((smallMonomials σ s p (a*q*((p:ℝ)^(s-1)))).card:ℝ) := by
    exact_mod_cast smallMonomials_card_pos (σ:=σ) (s:=s) (p:=p) (d:=a*q*((p:ℝ)^(s-1))) (by positivity)
  rw [←div_le_iff₀ hL]
  exact (smallMonomials_card_growth ha hq' hω).trans
    ((small_power_bound (Fintype.card (Slot σ s)) ht hy).trans (by gcongr))

theorem primitive_rank (H : Path E u) (hE : 0 < E) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hq : 0 < q) (hω : 0 ≤ ω) (hs : 4*(Fintype.card (Slot σ s))*ω ≤ a) (hb : ((Fintype.card (Slot σ s)):ℝ) ≤ ω*q)
    (hm : m ≤ p) (hν : (ν:ℝ) ≤ ω*q) (he : E*(((4 * s^2 * q : ℕ)):ℝ) ≤ ω*(m*ν))
    (z : ZMod p) :
    ((discrepancy (fun j : Hermite.Slot m ν => frame (largeMonomials σ s p ((((4 * s^2 * q : ℕ)):ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (a*q*((p:ℝ)^(s-1)))) (u j.1.val))
      (fun i => frame (largeMonomials σ s p ((((4 * s^2 * q : ℕ)):ℝ)*((p:ℝ)^(s-1)))) (smallMonomials σ s p (a*q*((p:ℝ)^(s-1)))) (u (z + i.1.val))) (Hermite.matrix z)).rank : ℝ) ≤
      (8*(Fintype.card (Slot σ s))*ω/a+ω)*(m*ν)*((smallMonomials σ s p (a*q*((p:ℝ)^(s-1))))).card := by
  have hW : (1:ℝ) ≤ (Fintype.card (Slot σ s)) := by exact_mod_cast (slot_card_pos (σ:=σ) (s:=s) : 1 ≤ (Fintype.card (Slot σ s)))
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)
  have hω' : ω ≤ 1/4 := by
    linarith only [hs,ha',hω,mul_le_mul_of_nonneg_right hW hω]
  have hD : s*((a+ω)*q) ≤ (((4 * s^2 * q : ℕ)):ℝ) := by
    push_cast
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha' hω') (Nat.cast_nonneg s)]
  have hi := raw_line_rank (m:=m) (ν:=ν) (ε:=4*(Fintype.card (Slot σ s))*ω/a) H hE (d:=a*q) (d':=(a+ω)*q) (D:=((4 * s^2 * q : ℕ)))
    (by linarith only [hν]) hD (aperture_growth (p:=p) (σ:=σ) (s:=s) ha hq hω hs hb) hm z
  refine hi.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (add_le_add_right he _).trans (le_of_eq (by ring))

end Singmaster.Graph
end

end Src028

section Src029

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph

variable {σ : Type*} {s : ℕ}

private def grid (s : ℕ) := Matrix.vandermonde (fun j : Fin (s+2) => (j.val : ℤ))

def scale (s : ℕ) : ℤ := (grid s).det

theorem scale_ne_zero (s : ℕ) : scale s ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.ofNat_injective h)

def wt (s : ℕ) (j : Fin (s+2)) : ℤ := (grid s).adjugate ⟨1, by omega⟩ j

theorem moment {k : ℕ} (hk : k ≤ s) :
    (∑ j : Fin (s+2), wt s j * (j.val : ℤ) ^ k) =
      if k = 1 then scale s else 0 := by
  let r : Fin (s+2) := ⟨1, by omega⟩
  let c : Fin (s+2) := ⟨k, by omega⟩
  change ((grid s).adjugate * grid s) r c = _
  rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : k = 1
  · rw [ite_eq_left (show r = c from Fin.ext h.symm), ite_eq_left h, smul_eq_mul, mul_one]; rfl
  · rw [ite_eq_right (show r ≠ c from fun he => h (congrArg Fin.val he.symm)), ite_eq_right h, smul_zero]

variable [DecidableEq σ]

private theorem moments_on_axis (i : σ) (t : ℤ) (m : σ →₀ ℕ) (hm : m.degree ≤ s) :
    (∑ j : Fin (s+2), wt s j * (m.prod fun a k => (Pi.single (M:=fun _ => ℤ) i ((j.val : ℤ)*t) a)^k)) =
      if m = Finsupp.single i 1 then scale s * t else 0 := by
  by_cases h : m.support ⊆ {i}
  · obtain ⟨k, rfl⟩ := Finsupp.support_subset_singleton'.mp h
    simp only [Finsupp.degree_single] at hm
    have hp (j : Fin (s+2)) :
        ((Finsupp.single i k).prod fun a k =>
          (Pi.single (M:=fun _ => ℤ) i ((j.val : ℤ)*t) a)^k) = ((j.val:ℤ)*t)^k := by
      rw [Finsupp.prod_single_index (h:=fun a k => (Pi.single (M:=fun _ => ℤ) i ((j.val : ℤ)*t) a)^k) (pow_zero _), Pi.single_eq_same]
    simp only [hp, mul_pow, ← mul_assoc, ← Finset.sum_mul, moment hm,
      (Finsupp.single_injective i).eq_iff]
    split <;> simp_all
  · obtain ⟨a, ha, hai⟩ := Finset.not_subset.mp h
    have he : m ≠ Finsupp.single i 1 := fun hm => h (Finsupp.eq_single_iff.mp hm).1
    rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finsupp.prod, Finset.prod_eq_zero ha, mul_zero]
    rw [Pi.single_eq_of_ne (show a ≠ i from fun h => hai (by simp [h]))]
    exact zero_pow (Finsupp.mem_support_iff.mp ha)

theorem extract_one (hs₀ : 0 < s) (i : σ) (t : ℤ) (p : MvPolynomial σ ℤ) (hp : p.totalDegree ≤ s) :
    (∑ j : Fin (s+2), wt s j • translate (Pi.single i ((j.val : ℤ)*t)) p) =
      (scale s * t) • hasse (Finsupp.single i 1) p := by
  simp only [translate_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hs (m : σ →₀ ℕ) (hm : m ∈ (hasseSeries p).support) :
      m.degree ≤ s := (degree_le_of_hasse_ne_zero ((mem_support_hasseSeries m p).mp hm)).trans hp
  rw [Finset.sum_eq_single (Finsupp.single i 1)]
  · rw [← Finset.sum_smul, moments_on_axis _ _ _ (by simpa using (show 1 ≤ s from hs₀)), ite_eq_left rfl]
  · intro m hm hne
    rw [← Finset.sum_smul, moments_on_axis _ _ _ (hs m hm), ite_eq_right hne, zero_smul]
  · intro h
    have hzero := not_not.mp (mt (mem_support_hasseSeries _ _).mpr h)
    simp [hzero]

theorem extract_monomial (i : σ) (t c : ℤ) (a : σ →₀ ℕ) (ha : a.degree < s) :
    (∑ j : Fin (s+2), translate (Pi.single i ((j.val : ℤ)*t))
      (monomial (a + Finsupp.single i 1) (wt s j * c))) =
      monomial a (scale s * (a i + 1 : ℤ) * c * t) := by
  let p := monomial (a + Finsupp.single i 1) c
  have hp : p.totalDegree ≤ s := (totalDegree_monomial_le _ _).trans (by
    change (a + Finsupp.single i 1).degree ≤ s
    rw [map_add, Finsupp.degree_single]; omega)
  have h := extract_one (by omega) i t p hp
  simp only [p, ← map_smul, hasse_monomial, add_tsub_cancel_right,
    Finsupp.choose_single, Finsupp.add_apply, Finsupp.single_eq_same, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one, smul_eq_mul] at h
  convert h using 2
  ring

end Singmaster.Transport
end

end Src029

section Src030

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph
open scoped Pointwise

variable {σ : Type*} {s L B N : ℕ} [NeZero s] [DecidableEq σ]

abbrev Direction (σ : Type*) (s : ℕ) := σ ⊕ {a : σ →₀ ℕ // a.degree + 1 = s}

def line {R : Type*} [CommRing R] (d : Direction σ s) (t : R) : G σ s R :=
  match d with
  | .inl i => ⟨Pi.single i t, 0, by simpa using Nat.pos_of_ne_zero (NeZero.ne s)⟩
  | .inr a => ⟨0, monomial a.val t, (totalDegree_monomial_le _ _).trans_lt a.property.le⟩

@[simp] theorem line_zero {R : Type*} [CommRing R] (d : Direction σ s) :
    line d (0 : R) = 1 := by
  cases d <;> apply G.ext <;> simp [line]

theorem line_add {R : Type*} [CommRing R] (d : Direction σ s) (x y : R) :
    line d (x+y) = line d x * line d y := by
  cases d <;> apply G.ext <;> simp [line, Pi.single_add]

theorem line_neg {R : Type*} [CommRing R] (d : Direction σ s) (x : R) :
    line d (-x) = (line d x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← line_add, neg_add_cancel, line_zero]

@[simp] theorem map_line {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : Direction σ s) (x : R) : Graph.map φ (line d x) = line d (φ x) := by
  cases d with
  | inl i =>
    apply G.ext
    · funext a
      by_cases ha : a = i <;> simp [line, ha]
    · simp [line]
  | inr a =>
    apply G.ext
    · funext i; simp [line]
    · simp [line]

def letters (σ : Type*) (s : ℕ) [NeZero s] [DecidableEq σ] (L B : ℕ) : Set (G σ s ℤ) :=
  {g | ∃ (d : Direction σ s) (t : ℤ), t.natAbs ≤ B ∧ g = line d ((L:ℤ)*t)}

theorem letters_mono {B' : ℕ} (h : B ≤ B') :
    letters σ s L B ⊆ letters σ s L B' := by
  rintro x ⟨d,t,ht,rfl⟩
  exact ⟨d,t,ht.trans h,rfl⟩

theorem one_letters [Nonempty σ] : 1 ∈ letters σ s L B := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  exact ⟨.inl i,0,by simp,by simp⟩

theorem word_mono [Nonempty σ] {B' N' : ℕ} (hB : B ≤ B') (hN : N ≤ N') :
    letters σ s L B ^ N ⊆ letters σ s L B' ^ N' :=
  (Set.pow_subset_pow_left (letters_mono hB)).trans (Set.pow_subset_pow_right one_letters hN)

theorem inv_word {g : G σ s ℤ} (h : g ∈ letters σ s L B ^ N) :
    g⁻¹ ∈ letters σ s L B ^ N := by
  have hinv : (letters σ s L B)⁻¹ ⊆ letters σ s L B := by
    rintro x ⟨d,t,ht,hx⟩
    exact ⟨d,-t,by simpa using ht, by rw [mul_neg, line_neg, ← hx, inv_inv]⟩
  refine Set.pow_subset_pow_left hinv ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h

theorem mul_word {g h : G σ s ℤ} {M : ℕ} (hg : g ∈ letters σ s L B ^ N)
    (hh : h ∈ letters σ s L B ^ M) : g*h ∈ letters σ s L B ^ (N+M) := by
  rw [pow_add]
  exact Set.mul_mem_mul hg hh

def lattice (σ : Type*) (s : ℕ) [NeZero s] [DecidableEq σ] : Subgroup (G σ s ℤ) where
  carrier := {g | ∃ B N : ℕ, g ∈ letters σ s 1 B ^ N}
  one_mem' := ⟨0,0,by simp⟩
  inv_mem' := by
    rintro _ ⟨b,n,h⟩
    exact ⟨b,n,inv_word h⟩
  mul_mem' := by
    rintro _ _ ⟨b,n,h⟩ ⟨d,m,k⟩
    exact ⟨max b d,n+m,mul_word (Set.pow_subset_pow_left (letters_mono (le_max_left b d)) h)
      (Set.pow_subset_pow_left (letters_mono (le_max_right b d)) k)⟩

theorem line_mem (d : Direction σ s) (t : ℤ) : line d t ∈ lattice σ s := by
  refine ⟨t.natAbs,1,?_⟩
  rw [pow_one]
  exact ⟨d,t,le_rfl,by simp⟩

theorem word_mem {g : G σ s ℤ} (hg : g ∈ letters σ s L B ^ N) : g ∈ lattice σ s := by
  induction N generalizing g with
  | zero =>
    simp only [pow_zero, Set.mem_one] at hg
    rw [hg]; exact (lattice σ s).one_mem
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,_,⟨d,t,_,rfl⟩,rfl⟩ := hg
    exact (lattice σ s).mul_mem (ih hx) (line_mem _ _)

def Writes (s : ℕ) [NeZero s] (L B N : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  ∃ g ∈ letters σ s L B ^ N, g.u = 0 ∧ g.poly = p

namespace Writes
variable {p q : MvPolynomial σ ℤ}

theorem zero : Writes s L B 0 (0 : MvPolynomial σ ℤ) := ⟨1,by simp,rfl,rfl⟩

theorem mono [Nonempty σ] {B' N' : ℕ} (hp : Writes s L B N p)
    (hB : B ≤ B') (hN : N ≤ N') : Writes s L B' N' p := by
  obtain ⟨x,hx,h⟩ := hp
  exact ⟨x,word_mono hB hN hx,h⟩

theorem add {M : ℕ} (hp : Writes s L B N p) (hq : Writes s L B M q) :
    Writes s L B (N+M) (p+q) := by
  obtain ⟨x,hx,hxu,hxp⟩ := hp
  obtain ⟨y,hy,hyu,hyp⟩ := hq
  exact ⟨x*y,mul_word hx hy,by simp [hxu,hyu],by simp [hxp,hyp,hyu]⟩

theorem sum {ι : Type*} (X : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ X, Writes s L B N (f i)) :
    Writes s L B (X.card*N) (∑ i ∈ X, f i) := by
  classical
  induction X using Finset.induction_on with
  | empty => simpa using (zero (s:=s) (L:=L) (B:=B) (σ:=σ))
  | insert i X hi ih =>
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

theorem translate_single (hp : Writes s L B N p) (i : σ) (t : ℤ)
    (ht : t.natAbs ≤ B) :
    Writes s L B (1+N+1) (translate (Pi.single i ((L:ℤ)*t)) p) := by
  obtain ⟨x,hx,hxu,hxp⟩ := hp
  let y := line (s:=s) (.inl i) ((L:ℤ)*t)
  have hy : y ∈ letters σ s L B ^ 1 := by
    rw [pow_one]
    exact ⟨.inl i,t,ht,rfl⟩
  refine ⟨y⁻¹*x*y,mul_word (mul_word (inv_word hy) hx) hy,?_,?_⟩
  · simp [hxu]
  · simp [hxp,y,line]

end Writes
end Singmaster.Transport
end

end Src030
