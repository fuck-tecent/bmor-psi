import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part003Factor
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

private alias outerBase_map_add := map_add

private alias outerBase_map_mul := map_mul

private alias outerBase_map_pow := map_pow

private alias outerBase_map_prod := map_prod

private alias outerBase_map_smul := map_smul

private alias outerBase_map_sub := map_sub

private alias outerBase_map_sum := map_sum

private alias outerBase_map_zero := map_zero

section Src001

noncomputable section

namespace Singmaster.Transport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
variable {D V B K I : Type} [Fintype D] [Fintype V] [Fintype B] [Field K]

def SplitLeak (r t : ℝ) (x : D → Matrix V B K)
    (z : I → D → Matrix V B K) (W : I → Matrix D D K) : Prop :=
  ∃ U : Submodule K ((D × B) → K),
    (Module.finrank K (((D × B) → K) ⧸ U):ℝ) ≤ r ∧
    ∀ i, ∃ E E' : Matrix (D × V) (D × B) K,
      discrepancy x (z i) (W i) = E + E' ∧ U ≤ LinearMap.ker E.mulVecLin ∧ LowRank t E'

theorem common_prefix {r t : ℝ} {x y : D → Matrix V B K}
    {z : I → D → Matrix V B K} {R : Matrix D D K} {S : I → Matrix D D K}
    (hR : LowRank r (discrepancy x y R))
    (hS : ∀ i, LowRank t (discrepancy y (z i) (S i))) :
    SplitLeak r t x z (fun i => S i * R) := by
  classical
  let P := discrepancy x y R
  refine ⟨LinearMap.ker P.mulVecLin, ?_, fun i => ?_⟩
  · rw [P.mulVecLin.quotKerEquivRange.finrank_eq]
    exact hR
  · refine ⟨(S i ⊗ₖ (1 : Matrix V V K)) * P,
      discrepancy y (z i) (S i) * (R ⊗ₖ (1 : Matrix B B K)),
      discrepancy_mul x y (z i) R (S i), ?_, (hS i).mul_right _⟩
    rw [mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _

theorem common_prefix_map {A : Type} [CommRing A] (f : A →+* K)
    {r t : ℝ} {x y : D → Matrix V B K}
    {z : I → D → Matrix V B K} {R : Matrix D D A} {S : I → Matrix D D A}
    (hR : LowRank r (discrepancy x y (R.map f)))
    (hS : ∀ i, LowRank t (discrepancy y (z i) ((S i).map f))) :
    SplitLeak r t x z (fun i => (S i * R).map f) := by
  simp only [Matrix.map_mul]
  exact common_prefix hR hS

theorem chain_leak {r t : ℝ} {x y z : D → Matrix V B K} {R S : Matrix D D K}
    (hR : LowRank r (discrepancy x y R)) (hS : LowRank t (discrepancy y z S)) :
    LowRank (r+t) (discrepancy x z (S*R)) := by
  classical
  rw [discrepancy_mul x y z R S]
  exact (hR.mul_left _).add (hS.mul_right _)

end Singmaster.Transport
end

end Src001

section Src002

noncomputable section
namespace Singmaster.Transport.Axis

open Polynomial Finset
open OAI.NumberTheory.ABC.Transport.Hermite

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m ν b : ℕ}

def corrector (b : ℕ) (w : ℕ → R) : R[X] →ₗ[R] R[X] :=
  ∑ l ∈ range b, w l • hasseDeriv l

def corrected (b : ℕ) (w : ℕ → R) (z : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample z (corrector b w (fundamental R j)) i

lemma corrector_apply (b : ℕ) (w : ℕ → R) (p : R[X]) :
    corrector b w p = ∑ l ∈ range b, w l • hasseDeriv l p := by
  simp only [corrector,LinearMap.sum_apply,LinearMap.smul_apply]

lemma corrector_coeff (b : ℕ) (w : ℕ → R) (p : R[X]) (k : ℕ) :
    (corrector b w p).coeff k = ∑ l ∈ range b, w l * ((k+l).choose l * p.coeff (k+l)) := by
  simp only [corrector_apply, finsetSum_coeff, Polynomial.coeff_smul, hasseDeriv_coeff,smul_eq_mul]

lemma corrector_ker {w : ℕ → R} (hb : 0 < b) (hw : w 0 = 1) :
    LinearMap.ker (corrector b w) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have hz := corrector_coeff b w p p.natDegree
  rw [hp,coeff_zero,Finset.sum_eq_single_of_mem 0 (mem_range.mpr hb)] at hz
  · apply leadingCoeff_eq_zero.mp
    simpa [hw] using hz.symm
  · intro l _ hl
    simp [coeff_eq_zero_of_natDegree_lt (n:=p.natDegree+l) (p:=p) (by omega)]

lemma corrector_degree (b : ℕ) (w : ℕ → R) {p : R[X]} {d : ℕ} (h : p.degree < d) :
    (corrector b w p).degree < d := by
  rw [degree_lt_iff_coeff_zero] at h ⊢
  intro k hk
  rw [corrector_coeff]
  exact Finset.sum_eq_zero fun l _ => by simp [h (k+l) (by omega)]

lemma corrected_det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (z : K) {w : ℕ → K} (hb : 0 < b) (hw : w 0 = 1) :
    (corrected (m:=m) (ν:=ν) b w z).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  have hv := det_ne_zero (ν:=ν) hinj (0:K)
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff] at hv ⊢
  change LinearIndependent K (sampleLT 0 ∘ v) at hv
  have hv' : LinearIndependent K v := LinearIndependent.of_comp _ hv
  let T : degreeLT K (m*ν) →ₗ[K] degreeLT K (m*ν) := (corrector b w).restrict
    (fun _ hp => mem_degreeLT.mpr (corrector_degree b w (mem_degreeLT.mp hp)))
  have hk : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    have a := congrArg (fun x : degreeLT K (m*ν) => x.val) hp
    change corrector b w p.val = 0 at a
    exact LinearMap.ker_eq_bot'.mp (corrector_ker hb hw) p.val a
  change LinearIndependent K (sampleLT z ∘ T ∘ v)
  exact (hv'.map' T hk).map' (sampleLT z) (ker_sampleLT hinj z)

lemma corrected_map (f : R →+* S) (b : ℕ) (w : ℕ → R) (z : R) :
    (corrected (m:=m) (ν:=ν) b w z).map f = corrected b (f ∘ w) (f z) := by
  ext i j
  simp only [corrected,Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor,corrector_apply,Polynomial.map_sum,Polynomial.map_smul, ← hasseDeriv_map,
    fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, outerBase_map_add, map_natCast f, map_C,Function.comp_apply]

lemma corrected_det_of_map (f : R →+* K)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (z : R) {w : ℕ → R} (hb : 0 < b) (hw : w 0 = 1) :
    (corrected (m:=m) (ν:=ν) b w z).det ≠ 0 := by
  intro hz
  apply corrected_det_ne_zero (ν:=ν) hinj (f z) (w:=f ∘ w) hb (by simp [hw])
  rw [← corrected_map]
  change (f.mapMatrix _).det = 0
  rw [← f.map_det,hz,map_zero]

lemma eval_trunc {δ : R} (hδ : δ ^ b = 0) (p : R[X]) :
    eval δ p = ∑ l ∈ range b, p.coeff l * δ^l := by
  rw [eval_eq_sum_range]
  rcases le_total (p.natDegree+1) b with h|h
  · refine Finset.sum_subset (range_mono h) fun l _ hl => ?_
    rw [mem_range] at hl
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  · symm
    refine Finset.sum_subset (range_mono h) fun l _ hl => ?_
    rw [mem_range] at hl
    rw [pow_eq_zero_of_le (le_of_not_gt hl) hδ, mul_zero]

lemma corrector_eq_taylor {δ : R} (hδ : δ^b = 0) {w : ℕ → R}
    (hw : ∀ l < b, w l = δ^l) (p : R[X]) :
    corrector b w p = taylor δ p := by
  ext k
  rw [corrector_coeff,taylor_coeff,eval_trunc hδ]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hw l (mem_range.mp hl),hasseDeriv_coeff,Nat.add_comm l k,
    Nat.choose_symm_add,mul_comm]

lemma corrected_eq_matrix {z z' : R} (h : (z'-z)^b = 0) {w : ℕ → R}
    (hw : ∀ l < b, w l = (z'-z)^l) :
    corrected (m:=m) (ν:=ν) b w z = matrix z' := by
  ext i j
  simp only [corrected,Matrix.of_apply,matrix,sample_apply,
    corrector_eq_taylor h hw,taylor_taylor]
  rw [show z + i.1.val + (z'-z) = z' + i.1.val by ring]

lemma corrected_simulate (f : R →+* S) {z z' : R} (h : (f (z'-z))^b = 0)
    {w : ℕ → R} (hw : ∀ l < b, f (w l) = f (z'-z)^l) :
    (corrected (m:=m) (ν:=ν) b w z).map f = (matrix z').map f := by
  rw [corrected_map,matrix_map]
  apply corrected_eq_matrix
  · rwa [← outerBase_map_sub]
  · simpa [Function.comp_def, outerBase_map_sub] using hw

lemma taylor_hasse_coeff (p : R[X]) (z : R) (r l : ℕ) :
    (taylor z (hasseDeriv l p)).coeff r =
      ((r+l).choose l : R) * (taylor z p).coeff (r+l) := by
  rw [taylor_coeff,taylor_coeff]
  have h := LinearMap.congr_fun (hasseDeriv_comp (R:=R) r l) p
  rw [LinearMap.comp_apply,LinearMap.smul_apply] at h
  rw [h,eval_smul,nsmul_eq_mul,Nat.choose_symm_add]

lemma corrected_apply (b : ℕ) (w : ℕ → R) (z : R) (i j : Slot m ν) :
    corrected b w z i j =
      ∑ l ∈ range b, (w l * ((i.2.val+l).choose l:R)) *
        (taylor (z+i.1.val) (fundamental R j)).coeff (i.2.val+l) := by
  simp only [corrected, Matrix.of_apply, sample_apply, corrector_apply, outerBase_map_sum,
    outerBase_map_smul, finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    taylor_hasse_coeff, mul_assoc]

end Singmaster.Transport.Axis
end

end Src002

section Src003

noncomputable section
namespace Singmaster.Transport.Axis

open Polynomial Finset Matrix
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] {m ν b : ℕ}

def mix [DecidableEq V] (b : ℕ) (w : ℕ → K) :
    Matrix (Slot m ν × V) (Slot m ν × V) K :=
  .of fun i i' => ∑ l ∈ range b,
    if h : i.1.2.val + l < ν then
      if ((i.1.1, ⟨i.1.2.val+l,h⟩),i.2) = i' then w l * ((i.1.2.val+l).choose l:K) else 0
    else 0

omit [Fintype B] in
lemma mix_apply [DecidableEq V] (b : ℕ) (w : ℕ → K)
    (A : Matrix (Slot m ν × V) (Slot m ν × B) K)
    (i : Slot m ν × V) (j : Slot m ν × B)
    (h : i.1.2.val+b ≤ ν) :
    (mix (m:=m) (ν:=ν) (V:=V) b w * A) i j = ∑ l ∈ range b,
      if hl : i.1.2.val + l < ν then
        w l * ((i.1.2.val+l).choose l:K) * A ((i.1.1, ⟨i.1.2.val+l,hl⟩),i.2) j else 0 := by
  rw [Matrix.mul_apply]
  simp only [mix,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h' : i.1.2.val+l < ν := (Nat.add_lt_add_left (mem_range.mp hl) _).trans_le h
  simp only [dite_eq_left h',ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]

omit [Fintype B] in
lemma mix_exact [DecidableEq V] (x : Slot m ν → Matrix V B K)
    (y : Fin m → Matrix V B K) (b : ℕ) (w : ℕ → K) (z : K)
    (i : Slot m ν × V) (j : Slot m ν × B) (h : i.1.2.val+b ≤ ν) :
    discrepancy x (fun j => y j.1) (corrected b w z) i j =
    (mix (m:=m) (ν:=ν) (V:=V) b w * discrepancy x (fun j => y j.1) (matrix z)) i j := by
  rw [mix_apply b w _ i j h,discrepancy_apply,corrected_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h' : i.1.2.val+l < ν := (Nat.add_lt_add_left (mem_range.mp hl) _).trans_le h
  rw [dite_eq_left h',discrepancy_apply,mul_assoc (w l * _)]
  rfl

lemma affected_rows (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : Slot m ν × V // ν ≤ i.1.2.val + b} ≤ m*b*Fintype.card V := by
  let f : {i : Slot m ν × V // ν ≤ i.1.2.val + b} → (Fin m × Fin b) × V :=
    fun i => ((i.1.1.1, ⟨i.1.1.2.val + b - ν, by have := i.1.1.2.isLt; omega⟩),i.1.2)
  have hi : Function.Injective f := by
    rintro ⟨⟨⟨i,r⟩,v⟩,hi⟩ ⟨⟨⟨j,s⟩,w⟩,hj⟩ e
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at e
    obtain ⟨⟨rfl,e⟩,rfl⟩ := e
    have he : r = s := Fin.ext (by simp only at hi hj; omega)
    subst s
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem corrected_leak {x : Slot m ν → Matrix V B K} {y : Fin m → Matrix V B K}
    (b : ℕ) (w : ℕ → K) {z : K} {r : ℝ}
    (h : LowRank r (discrepancy x (fun j => y j.1) (matrix z))) :
    LowRank (r + m * b * (Fintype.card V:ℝ))
      (discrepancy x (fun j => y j.1) (corrected b w z)) := by
  classical
  let Q := mix (m:=m) (ν:=ν) (V:=V) b w * discrepancy x (fun j => y j.1) (matrix z)
  let Z := discrepancy x (fun j => y j.1) (corrected b w z)
  have he : LowRank (m*b*(Fintype.card V:ℝ)) (Z-Q) := by
    refine (LowRank.of_rows (fun i : Slot m ν × V => ν ≤ i.1.2.val+b) ?_).mono ?_
    · intro i j hi
      rw [Matrix.sub_apply,sub_eq_zero]
      exact mix_exact x y b w z i j (lt_of_not_ge hi).le
    · exact_mod_cast affected_rows m ν b V
  have hQ : LowRank r Q := h.mul_left _
  simpa only [add_sub_cancel] using hQ.add he

theorem corrected_leak_rate {x : Slot m ν → Matrix V B K} {y : Fin m → Matrix V B K}
    (w : ℕ → K) {z : K} {r ω c : ℝ}
    (h : LowRank (r*(m*ν)*Fintype.card B) (discrepancy x (fun j => y j.1) (matrix z)))
    (hb : b ≤ ω*ν) (hc : Fintype.card V ≤ c * (Fintype.card B:ℝ)) :
    LowRank ((r+c*ω)*(m*ν)*Fintype.card B)
      (discrepancy x (fun j => y j.1) (corrected b w z)) := by
  apply (corrected_leak b w h).mono
  calc
    _ ≤ r * (m * ν) * Fintype.card B + m*(ω*ν)*(c*Fintype.card B) := add_le_add_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) hc
          (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hb))) _
    _ = _ := by ring

end Singmaster.Transport.Axis
end

end Src003

section Src004

noncomputable section
namespace Singmaster.Transport.Axis

open Polynomial Finset
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m ν b : ℕ}

def factor (a d : R) (i j : ℕ) : R[X] :=
  C d * X + C (a + d*i - d*j)

def chart (a d : R) (i : Fin m) (j : Slot m ν) : R[X] :=
  C d ^ (m*ν - (j.2.val + (m-1)*ν)) * (factor a d i.val j.1.val ^ j.2.val *
    ∏ k ∈ univ.erase j.1, factor a d i.val k.val ^ ν)

def clear (b : ℕ) (w : ℕ → R) (a d : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => ∑ l ∈ range b, (w l * ((i.2.val+l).choose l:R)) *
    (chart a d i.1 j).coeff (i.2.val+l)

theorem map_clear (f : R →+* S) (b : ℕ) (w : ℕ → R) (a d : R) :
    (clear (m:=m) (ν:=ν) b w a d).map f = clear b (f ∘ w) (f a) (f d) := by
  ext i j
  simp only [clear, Matrix.map_apply, Matrix.of_apply, Function.comp_apply,
    outerBase_map_sum, outerBase_map_mul, map_natCast, ← coeff_map, chart, factor,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_natCast,
    map_C, map_X, outerBase_map_add, outerBase_map_sub]

theorem factor_eq (z d : R) (i j : ℕ) :
    factor (d*z) d i j = C d * taylor (z+i) (X-C (j:R)) := by
  simp only [factor, outerBase_map_sub, outerBase_map_add,
    outerBase_map_mul, taylor_X, taylor_C]
  ring

theorem chart_eq (z d : R) (i : Fin m) (j : Slot m ν) :
    chart (d*z) d i j = C (d^(m*ν)) * taylor (z+i.val) (fundamental R j) := by
  rw [chart,fundamental, taylor_mul, taylor_pow]
  have tp :
      taylor (z+i.val) (∏ k ∈ univ.erase j.1, (X - C (k.val:R)) ^ ν) =
      ∏ k ∈ univ.erase j.1, taylor (z+i.val) (X - C (k.val:R)) ^ ν := by
    change taylorAlgHom (z+i.val) _ = _
    rw [outerBase_map_prod]
    exact Finset.prod_congr rfl fun k _ => taylor_pow _ _ _
  rw [tp]
  simp only [factor_eq,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,← pow_mul, outerBase_map_pow]
  rw [Nat.mul_comm ν (m-1),mul_mul_mul_comm (C d ^ j.2.val),← pow_add,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel (slot_bound j).le]

theorem clear_eq (b : ℕ) (w : ℕ → R) (z d : R) :
    clear (m:=m) (ν:=ν) b w (d*z) d = d^(m*ν) • corrected b w z := by
  ext i j
  rw [clear,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,corrected_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [chart_eq,coeff_C_mul,mul_left_comm]

theorem map_clear_eq (f : R →+* S) (b : ℕ) (w : ℕ → R)
    {a d : R} {z : S} (hz : f a = f d * z) :
    (clear (m:=m) (ν:=ν) b w a d).map f = (f d)^(m*ν) • corrected b (f ∘ w) z := by
  rw [map_clear,hz,clear_eq]

theorem clear_det (f : R →+* K)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    {a d : R} (hd : f d ≠ 0) {w : ℕ → R} (hb : 0 < b) (hw : w 0 = 1) :
    (clear (m:=m) (ν:=ν) b w a d).det ≠ 0 := by
  intro hz
  have e : ((clear (m:=m) (ν:=ν) b w a d).map f).det = 0 := by
    change (f.mapMatrix _).det = 0
    rw [← f.map_det,hz,map_zero]
  rw [map_clear_eq f b w (z:=f a/f d) (mul_div_cancel₀ _ hd).symm,Matrix.det_smul] at e
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd))
    (corrected_det_ne_zero hinj _ hb (by simp [hw])) e

theorem clear_simulate (f : R →+* S) {a d : R} {z z' : S} (hz : f a = f d * z)
    (h : (z'-z)^b = 0) {w : ℕ → R} (hw : ∀ l < b, f (w l) = (z'-z)^l) :
    (clear (m:=m) (ν:=ν) b w a d).map f = (f d)^(m*ν) • matrix z' := by
  rw [map_clear_eq f b w hz,corrected_eq_matrix h (w:=f ∘ w) hw]

theorem clear_leak {V B : Type} [Fintype V] [Fintype B] (f : R →+* K)
    {a d : R} {z : K} (hz : f a = f d * z) (b : ℕ) (w : ℕ → R)
    {x : Slot m ν → Matrix V B K} {y : Fin m → Matrix V B K} {r : ℝ}
    (h : LowRank r (discrepancy x (fun j => y j.1) (matrix z))) :
    LowRank (r + m * b * (Fintype.card V:ℝ))
      (discrepancy x (fun j => y j.1) ((clear b w a d).map f)) := by
  rw [map_clear_eq f b w hz]
  have e : discrepancy x (fun j => y j.1) ((f d)^(m*ν) • corrected b (f ∘ w) z) =
      (f d)^(m*ν) • discrepancy x (fun j => y j.1) (corrected b (f ∘ w) z) := by
    ext i j
    rw [discrepancy_apply, Matrix.smul_apply, Matrix.smul_apply, discrepancy_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [e]
  exact (corrected_leak b _ h).smul _

end Singmaster.Transport.Axis
end

end Src004

section Src005

noncomputable section
namespace Singmaster.Transport

open OAI.NumberTheory.ABC.Transport.Hermite
open Real (exp exp_pos exp_add exp_nat_mul exp_monotone)
open Polynomial

variable {R I J D : Type} [CommRing R] {m ν b : ℕ}

def Cost [Fintype J] (t : ℝ) (A : Matrix I J R) : Prop :=
  ∀ (f : R →+* ℂ) (i : I), ∑ j, ‖f (A i j)‖ ≤ exp t

namespace Cost
variable [Fintype J] {r t : ℝ} {A : Matrix I J R}

theorem mono (h : Cost r A) (hrt : r ≤ t) : Cost t A :=
  fun f i => (h f i).trans (exp_monotone hrt)

theorem entry (h : Cost r A) (f : R →+* ℂ) (i : I) (j : J) :
    ‖f (A i j)‖ ≤ exp r :=
  (Finset.single_le_sum (fun j _ => norm_nonneg (f (A i j))) (Finset.mem_univ j)).trans (h f i)

theorem one [DecidableEq J] : Cost 0 (1 : Matrix J J R) := by
  intro f i
  simp [Matrix.one_apply,apply_ite]

theorem submatrix [Fintype D] {H : Type} (h : Cost r A) (e : H → I) (e' : D ≃ J) :
    Cost r (A.submatrix e e') := by
  intro f i
  exact (e'.sum_comp (fun j => ‖f (A (e i) j)‖)).le.trans (h f _)

theorem block [Fintype D] [DecidableEq D] {Q : D → Matrix I J R}
    (h : ∀ d, Cost t (Q d)) : Cost t (Matrix.blockDiagonal Q) := by
  rintro f ⟨i,d⟩
  simpa [Fintype.sum_prod_type, Matrix.blockDiagonal_apply,apply_ite] using h d f i

theorem mul [Fintype D] {B : Matrix J D R} (h : Cost r A) (h' : Cost t B) :
    Cost (r+t) (A * B) := by
  intro f i
  calc
    _ ≤ ∑ d, ∑ j, ‖f (A i j)‖ * ‖f (B j d)‖ := by
      simp only [Matrix.mul_apply, outerBase_map_sum, outerBase_map_mul, ← norm_mul]
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ j, ‖f (A i j)‖ * exp t := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h' f j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, exp_add]
      exact mul_le_mul_of_nonneg_right (h f i) (exp_pos _).le

end Cost

namespace Axis
private def Bound (p : ℂ[X]) (B : ℝ) : Prop := ∀ k : ℕ, ‖p.coeff k‖ ≤ B

private lemma bound_step {p : ℂ[X]} {A B : ℝ} {a d : ℂ} {i j : ℕ}
    (hp : Bound p B) (h : ‖d‖ + ‖a+d*i-d*j‖ ≤ A) :
    Bound (factor a d i j * p) (A*B) := by
  have hB := (norm_nonneg _).trans (hp 0)
  intro k
  rw [factor,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  refine (norm_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul,norm_mul,norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _))
  cases k with
  | zero => simpa using hB
  | succ k => simpa only [coeff_X_mul] using hp k

private lemma bound_power {p : ℂ[X]} {A : ℝ} {a d : ℂ} {i j c : ℕ}
    (hp : Bound p (A^c)) (h : ‖d‖ + ‖a+d*i-d*j‖ ≤ A) (r : ℕ) :
    Bound (factor a d i j ^ r * p) (A^(r+c)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add,pow_succ']
    exact bound_step ih h

private lemma bound_chart {a d : ℂ} {A : ℝ} (i : Fin m) (j : Slot m ν)
    (h : ∀ k : Fin m, ‖d‖ + ‖a+d*i.val-d*k.val‖ ≤ A) :
    Bound (chart a d i j) (A^(m*ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound (∏ k ∈ s, factor a d i.val k.val ^ ν) (A^(s.card*ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.card_empty,zero_mul,pow_zero]
      intro k
      simp only [coeff_one]
      split <;> simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk,Finset.card_insert_of_notMem hk,add_mul,one_mul,add_comm]
      exact bound_power ih (h k) ν
  have h₀ : ‖d‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg _)).trans (h j.1)
  intro k
  have hp := bound_power (prod (Finset.univ.erase j.1)) (h j.1) j.2.val k
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hp
  rw [chart,← outerBase_map_pow,coeff_C_mul,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₀ _) hp
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans h₀) _)).trans ?_
  rw [← pow_add,Nat.sub_add_cancel (slot_bound j).le]

private lemma factor_estimate {a d : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hm : m ≤ exp T) (ha : ‖a‖ ≤ exp T) (hd : ‖d‖ ≤ exp T)
    (i k : Fin m) :
    ‖d‖ + ‖a+d*i.val-d*k.val‖ ≤ exp (T+1)^2 := by
  have step (j : Fin m) : ‖d*j.val‖ ≤ exp T ^ 2 := by
    rw [norm_mul,Complex.norm_natCast,pow_two]
    exact mul_le_mul hd ((Nat.cast_le.mpr j.isLt.le).trans hm)
      (Nat.cast_nonneg _) (exp_pos _).le
  have h' : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have e := Real.one_le_exp hT
  calc
    _ ≤ 4 * exp T ^ 2 := by
      linarith only [step i,step k,hd,ha, norm_sub_le (a+d*i.val) (d*k.val),
        norm_add_le a (d*i.val), mul_le_mul_of_nonneg_right e (exp_pos T).le]
    _ ≤ _ := by
      rw [exp_add,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h']) (sq_nonneg _)

private lemma card_bound (D : ℕ) {H : ℝ} (h : 2 ≤ H) : (D:ℝ) ≤ H^D := by
  have h' := Nat.lt_two_pow_self (n:=D)
  exact le_trans (by exact_mod_cast h'.le : (D:ℝ) ≤ (2:ℝ)^D)
    (pow_le_pow_left₀ (by norm_num) h _)

private lemma clear_entry {a d : ℂ} {w : ℕ → ℂ} {T W : ℝ} (hT : 0 ≤ T)
    (hm : m ≤ exp T) (ha : ‖a‖ ≤ exp T) (hd : ‖d‖ ≤ exp T)
    (hw : ∀ l < b, ‖w l‖ ≤ exp W) (hb : b ≤ ν)
    (i j : Slot m ν) :
    ‖clear b w a d i j‖ ≤ exp W * exp (T+1)^(5*(m*ν)) := by
  have hH : 2 ≤ exp (T+1) := by linarith only [Real.add_one_le_exp (T+1),hT]
  have hn : ν ≤ m*ν := Nat.le_mul_of_pos_left ν i.1.pos
  have ht := hb.trans hn
  rw [clear,Matrix.of_apply]
  refine (norm_sum_le ..).trans ?_
  let D := m*ν
  let H := exp (T+1)
  calc
    _ ≤ ∑ _l ∈ Finset.range b, (exp W * H^(2*D)) * (H^2)^D := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      have hl' := Finset.mem_range.mp hl
      have hc : ((i.2.val+l).choose l:ℝ) ≤ H^(2*D) := by
        have hle : i.2.val+l ≤ 2*D := by dsimp [D]; omega
        exact le_trans (by exact_mod_cast Nat.choose_le_two_pow (i.2.val+l) l :
            ((i.2.val+l).choose l:ℝ) ≤ (2:ℝ)^(i.2.val+l))
          ((pow_le_pow_left₀ (by norm_num) hH _).trans
            (pow_le_pow_right₀ (by linarith only [hH]) hle))
      exact mul_le_mul (mul_le_mul (hw l hl') hc (Nat.cast_nonneg _) (exp_pos _).le)
        (bound_chart i.1 j (factor_estimate hT hm ha hd _) _) (norm_nonneg _) (by positivity)
    _ ≤ H^D * ((exp W * H^(2*D)) * (H^2)^D) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ht).trans (card_bound D hH)) (by positivity)
    _ = exp W * H^(5*D) := by
      rw [← pow_mul]
      ring

theorem clear_cost {a d : R} {w : ℕ → R} {T W : ℝ} (hT : 0 ≤ T)
    (hm : m ≤ exp T) (ha : ∀ f : R →+* ℂ, ‖f a‖ ≤ exp T)
    (hd : ∀ f : R →+* ℂ, ‖f d‖ ≤ exp T)
    (hw : ∀ (f : R →+* ℂ) (l : ℕ), l < b → ‖f (w l)‖ ≤ exp W) (hb : b ≤ ν) :
    Cost (W+6*m*ν*(T+1)) (clear (m:=m) (ν:=ν) b w a d) := by
  intro f i
  have hH : 2 ≤ exp (T+1) := by linarith only [Real.add_one_le_exp (T+1),hT]
  calc
    _ ≤ ∑ _j : Slot m ν, exp W * exp (T+1)^(5*(m*ν)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change ‖((clear b w a d).map f) i j‖ ≤ _
      rw [map_clear]
      exact clear_entry hT hm (ha f) (hd f) (hw f) hb i j
    _ ≤ exp (T+1)^(m*ν) * (exp W * exp (T+1)^(5*(m*ν))) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_bound _ hH) (by positivity)
    _ = exp (W + 6*m*ν*(T+1)) := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
      congr 1
      push_cast
      ring

end Axis
end Singmaster.Transport
end

end Src005

section Src006

noncomputable section
namespace Singmaster.Transport
open Matrix
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.Transcendence.MatrixApprox

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {D E V B : Type} [Fintype D] [Fintype E] [Fintype V] [Fintype B]
variable {r t : ℝ}

structure Design (A : Matrix D D R) (h : ℝ) : Prop where
  det_ne [DecidableEq D] : A.det ≠ 0
  cost : Cost h A

namespace Design
variable {A C : Matrix D D R}

theorem mk' [d : DecidableEq D] (ha : A.det ≠ 0) (h : Cost r A) : Design A r := by
  refine ⟨?_, h⟩
  intro d'
  obtain rfl : d' = d := Subsingleton.elim _ _
  exact ha

theorem mono (h : Design A r) (hr : r ≤ t) : Design A t :=
  ⟨h.det_ne,h.cost.mono hr⟩

theorem one [Nontrivial R] [DecidableEq D] : Design (1 : Matrix D D R) 0 :=
  mk' (by rw [det_one]; exact one_ne_zero) Cost.one

theorem trans [IsDomain R] (h : Design A r) (h' : Design C t) :
    Design (C*A) (r+t) := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero h'.det_ne h.det_ne
  · rw [add_comm]; exact h'.cost.mul h.cost

theorem reindex [IsDomain R] (h : Design A r) (e f : E ≃ D) :
    Design (A.submatrix f e) r := by
  classical
  apply mk' _ (h.cost.submatrix _ e)
  change (Matrix.reindex f.symm e.symm A).det ≠ 0
  rw [Matrix.det_reindex]
  refine mul_ne_zero ?_ h.det_ne
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans f)) with h|h <;> simp [h]

theorem block [IsDomain R] [DecidableEq E] {Q : E → Matrix D D R}
    (h : ∀ e, Design (Q e) t) : Design (blockDiagonal Q) t := by
  classical
  exact mk' (by rw [det_blockDiagonal]; exact Finset.prod_ne_zero_iff.mpr fun e _ => (h e).det_ne)
    (Cost.block (fun e => (h e).cost))

theorem map {F : Type} [CommRing F] (f : R →+* F) (hf : Function.Injective f)
    (h : Design A r) : Design (A.map f) r := by
  constructor
  · intro _
    change (f.mapMatrix _).det ≠ 0
    rw [← f.map_det,← outerBase_map_zero f]
    exact hf.ne h.det_ne
  · exact fun g i => h.cost (g.comp f) i

end Design

def Sends (f : R →+* K) (x y : D → Matrix V B K) (A : Matrix D D R) (r : ℝ) : Prop :=
  LowRank (r * Fintype.card D * Fintype.card B) (discrepancy x y (A.map f))

namespace Sends
variable {A C : Matrix D D R} {x y z : D → Matrix V B K} {f : R →+* K}

omit [Fintype V] in
theorem mono (h : Sends f x y A r) (hr : r ≤ t) : Sends f x y A t :=
  LowRank.mono h (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

theorem trans (h : Sends f x y A r) (h' : Sends f y z C t) :
    Sends f x z (C*A) (r+t) := by
  unfold Sends
  rw [Matrix.map_mul,add_mul,add_mul]
  exact chain_leak h h'

omit [Fintype V] in
theorem reindex (h : Sends f x y A r) (e e' : E ≃ D) :
    Sends f (x ∘ e) (y ∘ e') (A.submatrix e' e) r := by
  unfold Sends
  rw [Fintype.card_congr e]
  exact LowRank.submatrix h (fun i : E × V => (e' i.1,i.2)) (fun j : E × B => (e j.1,j.2))

theorem block_average [DecidableEq E] {Q : E → Matrix D D R}
    {x y : D × E → Matrix V B K} {u : E → ℝ}
    (h : ∀ e, Sends f (fun i => x (i,e)) (fun i => y (i,e)) (Q e) (u e))
    (ha : ∑ e, u e ≤ r * Fintype.card E) : Sends f x y (blockDiagonal Q) r := by
  unfold Sends at *
  rw [blockDiagonal_map _ _ (map_zero f), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal h).submatrix _ _).mono ?_
  rw [Fintype.card_prod,Nat.cast_mul,← Finset.sum_mul,← Finset.sum_mul]
  calc
    _ ≤ r * Fintype.card E * Fintype.card D * Fintype.card B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem block [DecidableEq E] {Q : E → Matrix D D R}
    {x y : D × E → Matrix V B K}
    (h : ∀ e, Sends f (fun i => x (i,e)) (fun i => y (i,e)) (Q e) r) :
    Sends f x y (blockDiagonal Q) r :=
  block_average (u:=fun _ => r) h (by simp [mul_comm])

omit [Fintype V] in
theorem sparse (f : R →+* K) (A : Matrix D D R)
    (h : ∀ i j, A i j ≠ 0 → x j = y i) : Sends f x y A 0 := by
  have he : discrepancy x y (A.map f) = 0 := by
    ext ⟨i,v⟩ ⟨j,b⟩
    rw [discrepancy_apply,Matrix.map_apply,Matrix.zero_apply]
    by_cases hz : A i j = 0
    · simp [hz]
    · simp [h i j hz]
  unfold Sends
  rw [he,zero_mul,zero_mul]
  exact LowRank.zero

omit [Fintype V] in
theorem except [DecidableEq D] (f : R →+* K) (P : D → Prop)
    (he : ∀ i, ¬ P i → x i = y i)
    (h : (Nat.card {i // P i}:ℝ) ≤ r * Fintype.card D) :
    Sends f x y 1 r := by
  classical
  unfold Sends
  rw [Matrix.map_one _ (map_zero f) (map_one f)]
  refine (LowRank.of_cols (fun j => P j.1) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,b⟩ hj
    by_cases hij : i = j
    · subst j; simp [discrepancy_apply, he i hj]
    · simp [discrepancy_apply,one_apply_ne hij]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p:=P)),
        Fintype.card_prod, Nat.cast_mul,← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Sends

def Models (f : R →+* S) (A C : Matrix D D R) : Prop :=
  ∃ u : S, IsUnit u ∧ A.map f = u • C.map f

namespace Models
variable {A A' C C' : Matrix D D R} {f : R →+* S}

omit [Fintype D] in
theorem exact' (h : A.map f = C.map f) : Models f A C :=
  ⟨1,isUnit_one,by rw [one_smul,h]⟩

theorem trans (h : Models f A C) (h' : Models f A' C') : Models f (A'*A) (C'*C) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,e'⟩ := h'
  exact ⟨v*u,hv.mul hu,by rw [Matrix.map_mul,Matrix.map_mul,e,e',
    Matrix.smul_mul, Matrix.mul_smul, mul_smul]⟩

omit [Fintype D] [Fintype E] in
theorem reindex (h : Models f A C) (e e' : E → D) :
    Models f (A.submatrix e' e) (C.submatrix e' e) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,congrArg (fun M => M.submatrix e' e) h⟩

omit [Fintype D] [Fintype E] in
theorem copies [DecidableEq E] (h : Models f A C) :
    Models f (blockDiagonal (fun _ : E => A)) (blockDiagonal (fun _ : E => C)) := by
  obtain ⟨u,hu,h⟩ := h
  refine ⟨u,hu,?_⟩
  rw [blockDiagonal_map _ _ (map_zero f),blockDiagonal_map _ _ (map_zero f),h,
    ← blockDiagonal_smul]
  rfl

end Models

end Singmaster.Transport
end

end Src006

section Src007

noncomputable section
namespace Singmaster.Transport

open Matrix
open OAI.NumberTheory.ABC.Transport

abbrev Grid {σ : Type} (m : σ → ℕ) (ν : ℕ) := (i : σ) → Hermite.Slot (m i) ν
abbrev Nodes {σ : Type} (m : σ → ℕ) := (i : σ) → Fin (m i)

namespace Grid
variable {σ : Type} [DecidableEq σ] [Fintype σ] {m : σ → ℕ} {ν : ℕ}
variable {R S K V B : Type} [CommRing R] [CommRing S] [Field K] [Fintype V] [Fintype B]

def node (j : Grid m ν) : Nodes m := fun i => (j i).1

abbrev Other (m : σ → ℕ) (ν : ℕ) (i : σ) :=
  (j : {j : σ // j ≠ i}) → Hermite.Slot (m j.val) ν

def cut (m : σ → ℕ) (ν : ℕ) (i : σ) :
    Grid m ν ≃ Hermite.Slot (m i) ν × Other m ν i :=
  Equiv.piSplitAt i (fun j => Hermite.Slot (m j) ν)

def liftAxis (m : σ → ℕ) (ν : ℕ) (i : σ)
    (A : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R) :
    Matrix (Grid m ν) (Grid m ν) R :=
  (blockDiagonal (fun _ : Other m ν i => A)).submatrix (cut m ν i) (cut m ν i)

theorem lift_design [IsDomain R] (i : σ)
    {A : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R} {t : ℝ}
    (h : Design A t) : Design (liftAxis m ν i A) t :=
  (Design.block (fun _ : Other m ν i => h)).reindex (cut m ν i) (cut m ν i)

theorem lift_models {f : R →+* S} (i : σ)
    {A C : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R}
    (h : Models f A C) : Models f (liftAxis m ν i A) (liftAxis m ν i C) :=
  (h.copies (E:=Other m ν i)).reindex (cut m ν i) (cut m ν i)

theorem lift_sends {f : R →+* K} (i : σ)
    {A : Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R} {t : ℝ}
    {x y : Grid m ν → Matrix V B K}
    (h : ∀ o : Other m ν i, Sends f
      (fun j => x ((cut m ν i).symm (j,o))) (fun j => y ((cut m ν i).symm (j,o))) A t) :
    Sends f x y (liftAxis m ν i A) t := by
  have h' := Sends.block (x:=x ∘ (cut m ν i).symm) (y:=y ∘ (cut m ν i).symm)
    (Q:=fun _ => A) h
  simpa only [Function.comp_assoc,Equiv.symm_comp_self, Function.comp_id, liftAxis]
    using h'.reindex (cut m ν i) (cut m ν i)

abbrev Matrices (m : σ → ℕ) (ν : ℕ) (R : Type) :=
  (i : σ) → Matrix (Hermite.Slot (m i) ν) (Hermite.Slot (m i) ν) R

def stack (A : Matrices m ν R) : List σ → Matrix (Grid m ν) (Grid m ν) R
  | [] => 1
  | i :: l => liftAxis m ν i (A i) * stack A l

def full (A : Matrices m ν R) := stack A Finset.univ.toList

theorem stack_design [IsDomain R] {A : Matrices m ν R} {t : σ → ℝ}
    (h : ∀ i, Design (A i) (t i)) (l : List σ) :
    Design (stack A l) (l.map t).sum := by
  induction l with
  | nil => simpa [stack] using (Design.one (R:=R) (D:=Grid m ν))
  | cons i l ih =>
    rw [stack,List.map_cons,List.sum_cons,add_comm]
    exact ih.trans (lift_design i (h i))

theorem full_design [IsDomain R] {A : Matrices m ν R} {t : σ → ℝ}
    (h : ∀ i, Design (A i) (t i)) :
    Design (full A) (∑ i, t i) := by
  simpa only [← List.sum_toFinset t (Finset.nodup_toList _),
    Finset.toList_toFinset,full] using stack_design h Finset.univ.toList

theorem stack_models {f : R →+* S} {A C : Matrices m ν R}
    (h : ∀ i, Models f (A i) (C i)) (l : List σ) :
    Models f (stack A l) (stack C l) := by
  induction l with
  | nil => exact Models.exact' rfl
  | cons i l ih => exact ih.trans (lift_models i (h i))

theorem full_models {f : R →+* S} {A C : Matrices m ν R}
    (h : ∀ i, Models f (A i) (C i)) : Models f (full A) (full C) :=
  stack_models h _

variable {U : Type}
def pos (x y : σ → U) (l : List σ) (i : σ) := if i ∈ l then y i else x i

omit [Fintype σ] in
theorem pos_cons (x y : σ → U) (i : σ) (l : List σ) :
    pos x y (i::l) = Function.update (pos x y l) i (y i) := by
  ext j
  by_cases h : j = i
  · subst j; simp [pos]
  · simp [pos,h]

theorem stack_sends {f : R →+* K} {A : Matrices m ν R} {t : σ → ℝ}
    (F : (σ → U) → Grid m ν → Matrix V B K) (x y : σ → U)
    (h : ∀ (i : σ) (u : σ → U), u i = x i → ∀ o : Other m ν i,
      Sends f (fun j => F u ((cut m ν i).symm (j,o)))
        (fun j => F (Function.update u i (y i)) ((cut m ν i).symm (j,o))) (A i) (t i))
    (l : List σ) (hl : l.Nodup) :
    Sends f (F x) (F (pos x y l)) (stack A l) (l.map t).sum := by
  induction l with
  | nil =>
    have he : pos x y [] = x := by ext; simp [pos]
    rw [he,stack,List.map_nil,List.sum_nil]
    apply Sends.sparse
    intro i j hij
    by_cases h : i = j
    · rw [h]
    · exact (hij (one_apply_ne h)).elim
  | cons i l ih =>
    have hi := List.nodup_cons.mp hl
    rw [stack,List.map_cons,List.sum_cons,add_comm,pos_cons]
    exact (ih hi.2).trans (lift_sends i (h i _ (by simp [pos,hi.1])))

theorem full_sends {f : R →+* K} {A : Matrices m ν R} {t : σ → ℝ}
    (F : (σ → U) → Grid m ν → Matrix V B K) (x y : σ → U)
    (h : ∀ (i : σ) (u : σ → U), u i = x i → ∀ o : Other m ν i,
      Sends f (fun j => F u ((cut m ν i).symm (j,o)))
        (fun j => F (Function.update u i (y i)) ((cut m ν i).symm (j,o))) (A i) (t i)) :
    Sends f (F x) (F y) (full A) (∑ i, t i) := by
  have he : pos x y Finset.univ.toList = y := by ext; simp [pos]
  simpa only [← List.sum_toFinset t (Finset.nodup_toList _),Finset.toList_toFinset,full,he]
    using stack_sends F x y h Finset.univ.toList (Finset.nodup_toList _)

end Grid
end Singmaster.Transport
end

end Src007

section Src008

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt

def V (p s : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (n : ℕ) : Ideal (W p s R) :=
  W.ideal n

variable {p s : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

theorem mem_V {n : ℕ} {w : W p s R} :
    w ∈ V p s R n ↔ ∀ j : Fin s, j.val < n → w.slot j = 0 :=
  W.mem_ideal

theorem V_antitone : Antitone (V p s R) := by
  intro i j hij w hw
  exact mem_V.mpr (fun l hl => mem_V.mp hw l (hl.trans_le hij))

theorem V_mul_le [CharP R p] (i j : ℕ) :
    V p s R i * V p s R j ≤ V p s R (i+j) :=
  W.ideal_mul i j

theorem V_pow_le [CharP R p] (n : ℕ) :
    (V p s R 1)^n ≤ V p s R n := by
  induction n with
  | zero =>
    intro w _
    exact mem_V.mpr (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono_left ih).trans (V_mul_le n 1)

omit [Fact p.Prime] in

def lo (n : ℕ) (w : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then w.slot j else 0

omit [Fact p.Prime] in

def hi (n : ℕ) (w : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else w.slot j

omit [Fact p.Prime] in
@[simp] theorem slot_lo (n : ℕ) (w : W p s R) (j : Fin s) :
    (lo n w).slot j = if j.val < n then w.slot j else 0 := rfl

omit [Fact p.Prime] in
@[simp] theorem slot_hi (n : ℕ) (w : W p s R) (j : Fin s) :
    (hi n w).slot j = if j.val < n then 0 else w.slot j := rfl

theorem lo_add_hi (n : ℕ) (w : W p s R) : lo n w + hi n w = w := by
  apply W.ext
  intro j
  rw [W.slot_add_of_disjoint,slot_lo,slot_hi]
  · split
    · exact add_zero _
    · exact zero_add _
  · intro j
    rw [slot_lo,slot_hi]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem lo_add_of_mem_V {n : ℕ} (x : W p s R) {y : W p s R} (hy : y ∈ V p s R n) :
    lo n (x+y) = lo n x := by
  apply W.ext
  intro j
  by_cases hj : j.val < n
  · have hj₀ : W.Starts j.val y := fun k hk => mem_V.mp hy k (hk.trans hj)
    rw [slot_lo,slot_lo,ite_eq_left hj,ite_eq_left hj,W.slot_add_of_starts _ _ hj₀,
      mem_V.mp hy j hj,add_zero]
  · simp [hj]

omit [Fact p.Prime] in
@[simp] theorem lo_lo (n : ℕ) (w : W p s R) : lo n (lo n w) = lo n w := by
  apply W.ext
  intro j
  by_cases hj : j.val < n <;> simp [hj]

omit [Fact p.Prime] in
@[simp] theorem hi_hi (n : ℕ) (w : W p s R) : hi n (hi n w) = hi n w := by
  apply W.ext
  intro j
  by_cases hj : j.val < n <;> simp [hj]

theorem hi_mem_V (n : ℕ) (w : W p s R) : hi n w ∈ V p s R n := by
  exact mem_V.mpr (fun _ hj => ite_eq_left hj)

omit [Fact p.Prime] in
theorem lo_eq_self {n : ℕ} {w : W p s R} (h : ∀ j : Fin s, n ≤ j.val → w.slot j = 0) :
    lo n w = w := by
  apply W.ext
  intro j
  by_cases hj : j.val < n
  · simp [hj]
  · simp [hj,h j (Nat.le_of_not_gt hj)]

theorem lo_eq_zero_of_mem_V {n : ℕ} {w : W p s R} (hw : w ∈ V p s R n) :
    lo n w = 0 := by
  apply W.ext
  intro j
  by_cases hj : j.val < n
  · simp [hj,mem_V.mp hw j hj]
  · simp [hj]

theorem hi_eq_self_of_mem_V {n : ℕ} {w : W p s R} (hw : w ∈ V p s R n) :
    hi n w = w := by
  simpa only [lo_eq_zero_of_mem_V hw,zero_add] using lo_add_hi n w

theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0) (hy : y ∈ V p s R n) :
    lo n (x+y) = x ∧ hi n (x+y) = y := by
  have hl := (lo_add_of_mem_V x hy).trans (lo_eq_self hx)
  have h := lo_add_hi n (x+y)
  rw [hl] at h
  exact ⟨hl,add_left_cancel h⟩

theorem lo_eq_of_sub_mem_V {n : ℕ} {x y : W p s R} (h : x-y ∈ V p s R n) :
    lo n x = lo n y := by
  have he := lo_add_of_mem_V y h
  rwa [add_sub_cancel] at he

theorem lo_map (f : R →+* S) (n : ℕ) (w : W p s R) :
    lo n (W.map f w) = W.map f (lo n w) := by
  apply W.ext
  intro j
  simp only [slot_lo,W.slot_map]
  split <;> simp

theorem hi_map (f : R →+* S) (n : ℕ) (w : W p s R) :
    hi n (W.map f w) = W.map f (hi n w) := by
  apply W.ext
  intro j
  simp only [slot_hi,W.slot_map]
  split <;> simp

theorem map_mem_V (f : R →+* S) {n : ℕ} {w : W p s R} (hw : w ∈ V p s R n) :
    W.map f w ∈ V p s S n := by
  apply mem_V.mpr
  intro j hj
  simp only [W.slot_map, mem_V.mp hw j hj, map_zero]

end Singmaster.Graph
end

end Src008

section Src009

noncomputable section
namespace Singmaster.Graph
open MvPolynomial OAI.NumberTheory.ABC.Witt

structure G (σ : Type*) (s : ℕ) (R : Type*) [CommRing R] where
  u : σ → R
  poly : MvPolynomial σ R
  degree_lt : poly.totalDegree < s

variable {σ R S : Type*} {s : ℕ} [CommRing R] [CommRing S]

theorem G.ext {g h : G σ s R} (hu : g.u = h.u) (hp : g.poly = h.poly) : g = h := by
  cases g
  cases h
  simp only at hu hp
  cases hu
  cases hp
  rfl

instance : Mul (G σ s R) :=
  ⟨fun g h => ⟨g.u+h.u, translate h.u g.poly+h.poly,
    (totalDegree_add _ _).trans_lt <|
      max_lt ((totalDegree_translate_le _ _).trans_lt g.degree_lt) h.degree_lt⟩⟩

instance [NeZero s] : One (G σ s R) :=
  ⟨⟨0, 0, by simpa using Nat.pos_of_ne_zero (NeZero.ne s)⟩⟩

instance : Inv (G σ s R) :=
  ⟨fun g => ⟨-g.u, -translate (-g.u) g.poly, by
    rw [totalDegree_neg]
    exact (totalDegree_translate_le _ _).trans_lt g.degree_lt⟩⟩

@[simp] theorem mul_u (g h : G σ s R) : (g*h).u = g.u+h.u := rfl
@[simp] theorem mul_poly (g h : G σ s R) : (g*h).poly = translate h.u g.poly+h.poly := rfl
@[simp] theorem one_u [NeZero s] : (1 : G σ s R).u = 0 := rfl
@[simp] theorem one_poly [NeZero s] : (1 : G σ s R).poly = 0 := rfl
@[simp] theorem inv_u (g : G σ s R) : g⁻¹.u = -g.u := rfl
@[simp] theorem inv_poly (g : G σ s R) : g⁻¹.poly = -translate (-g.u) g.poly := rfl

instance [NeZero s] : Group (G σ s R) where
  mul_assoc g h k := by
    apply G.ext
    · simp [add_assoc]
    · simp only [mul_u, mul_poly, map_add, translate_translate, add_assoc]
      rw [add_comm k.u h.u]
  one_mul g := by apply G.ext <;> simp
  mul_one g := by apply G.ext <;> simp
  inv_mul_cancel g := by
    apply G.ext
    · simp
    · simp [translate_translate]

def tau [NeZero s] (a : R) : G σ s R :=
  ⟨0, C a, totalDegree_C a ▸ Nat.pos_of_ne_zero (NeZero.ne s)⟩

@[simp] theorem tau_u [NeZero s] (a : R) : (tau (σ:=σ) (s:=s) a).u = 0 := rfl
@[simp] theorem tau_poly [NeZero s] (a : R) : (tau (σ:=σ) (s:=s) a).poly = C a := rfl

@[simp] theorem tau_zero [NeZero s] : tau (σ:=σ) (s:=s) (0:R) = 1 := by
  apply G.ext <;> simp

theorem tau_add [NeZero s] (a b : R) :
    tau (σ:=σ) (s:=s) (a+b) = tau a * tau b := by
  apply G.ext <;> simp

theorem tau_commute [NeZero s] (a : R) (g : G σ s R) : Commute (tau a) g := by
  apply G.ext
  · simp
  · simp [add_comm]

theorem tau_injective [NeZero s] : Function.Injective (tau (σ:=σ) (s:=s) (R:=R)) := by
  intro a b h
  exact C_injective σ R (congrArg G.poly h)

def map [NeZero s] (f : R →+* S) : G σ s R →* G σ s S where
  toFun g := ⟨f ∘ g.u, MvPolynomial.map f g.poly,
    (Finset.sup_mono (support_map_subset f g.poly)).trans_lt g.degree_lt⟩
  map_one' := by
    apply G.ext
    · funext i; simp
    · exact map_zero (MvPolynomial.map f)
  map_mul' g h := by
    apply G.ext
    · funext i; exact f.map_add _ _
    · change MvPolynomial.map f (translate h.u g.poly + h.poly) =
        translate (f ∘ h.u) (MvPolynomial.map f g.poly) + MvPolynomial.map f h.poly
      rw [map_add, map_translate]

@[simp] theorem map_u [NeZero s] (f : R →+* S) (g : G σ s R) :
    (map f g).u = f ∘ g.u := rfl
@[simp] theorem map_poly [NeZero s] (f : R →+* S) (g : G σ s R) :
    (map f g).poly = MvPolynomial.map f g.poly := rfl

@[simp] theorem map_tau [NeZero s] (f : R →+* S) (a : R) :
    map (σ:=σ) (s:=s) f (tau a) = tau (f a) := by
  apply G.ext
  · funext i; simp
  · simp

def trunc (s : ℕ) (D : MvPolynomial σ R) : MvPolynomial σ R :=
  keep (fun m => m.degree < s) D

theorem coeff_trunc (s : ℕ) (D : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (trunc s D).coeff m = if m.degree < s then D.coeff m else 0 := coeff_keep _ _ _

theorem totalDegree_trunc_lt [NeZero s] (D : MvPolynomial σ R) :
    (trunc s D).totalDegree < s := by
  classical
  unfold totalDegree
  apply Finset.sup_lt_iff (Nat.pos_of_ne_zero (NeZero.ne s)) |>.mpr
  intro m hm
  exact (mem_support_keep.mp hm).2

theorem map_trunc (f : R →+* S) (s : ℕ) (D : MvPolynomial σ R) :
    MvPolynomial.map f (trunc s D) = trunc s (MvPolynomial.map f D) := by
  ext m
  simp only [coeff_map, coeff_trunc]
  split <;> simp

def graph (s : ℕ) [NeZero s] (D : MvPolynomial σ R) (u : σ → R) : G σ s R :=
  ⟨u, trunc s (translate u D), totalDegree_trunc_lt _⟩

@[simp] theorem graph_u [NeZero s] (D : MvPolynomial σ R) (u : σ → R) :
    (graph s D u).u = u := rfl
@[simp] theorem graph_poly [NeZero s] (D : MvPolynomial σ R) (u : σ → R) :
    (graph s D u).poly = trunc s (translate u D) := rfl

@[simp] theorem map_graph [NeZero s] (f : R →+* S) (D : MvPolynomial σ R) (u : σ → R) :
    map f (graph s D u) = graph s (MvPolynomial.map f D) (f ∘ u) := by
  apply G.ext
  · rfl
  · simp [map_trunc, map_translate]

end Singmaster.Graph
end

end Src009
