import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SignedSurface
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Auxiliary
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Witness
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PhaseLift
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace FullMoment.Affine

open Finset

variable {I : Type}

lemma gCoeff_succ (π : K) (k : ℕ) :
    gCoeff π (k+1) * ((k+1:ℕ):K) = gCoeff π k * π := by
  have hn : ((k+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [gCoeff,expCoeff_succ,neg_neg,div_mul_cancel₀ _ hn,gCoeff,mul_comm]

lemma sum_step {A : Type} [AddCommMonoid A] (n : ℕ) (L R : ℕ → A)
    (hl : L 0 = 0) (hr : R n = 0) (hs : ∀ k, k < n → L (k+1) = R k) :
    (∑ a ∈ range (n+1), L a) = ∑ a ∈ range (n+1), R a := by
  rw [sum_range_succ',hl,add_zero,sum_range_succ,hr,add_zero]
  exact sum_congr rfl (fun k hk => hs k (mem_range.mp hk))

def rowMap (L : Tag I → SeqEnd) (f : Line (Tag I)) : Line (Tag I) :=
  fun z => L z.1 (getS f z.1) z.2

def perturb (π : K) (M : ℕ) (C : SeqEnd) (f : Line (Tag I)) : Line (Tag I) :=
  fun z => (if z.1.1.2 = 0 then (0:Seq) else π • C (getS f (slide M 1 z.1))) z.2

lemma getS_add (f g : Line (Tag I)) (p : Tag I) :
    getS (f+g) p = getS f p + getS g p := rfl

lemma getS_rowMap (L : Tag I → SeqEnd) (f : Line (Tag I)) (p : Tag I) :
    getS (rowMap L f) p = L p (getS f p) := rfl

lemma getS_perturb (π : K) (M : ℕ) (C : SeqEnd) (f : Line (Tag I)) (p : Tag I) :
    getS (perturb π M C f) p =
      if p.1.2 = 0 then (0:Seq) else π • C (getS f (slide M 1 p)) := rfl

lemma expTwist_add_apply (π : K) (M : ℕ) (f g : Line (Tag I)) :
    expTwist π M (f+g) = expTwist π M f + expTwist π M g := by
  funext z
  simp only [expTwist,expTerm,getS_add,map_add,smul_add,Finset.sum_add_distrib,Pi.add_apply]

def HasCommutator (L : Tag I → SeqEnd) (M : ℕ) (C : SeqEnd) : Prop :=
  ∀ p k x, k ≤ p.1.2 → L p ((B M ^ k) x) =
    (B M ^ k) (L (slide M k p) x) + (k:K) • (B M ^ (k-1)) (C x)

theorem expTwist_comm {L : Tag I → SeqEnd} {M : ℕ} {C : SeqEnd}
    (h : HasCommutator L M C) (π : K) (f : Line (Tag I)) :
    rowMap L (expTwist π M f) = expTwist π M (rowMap L f + perturb π M C f) := by
  funext z
  obtain ⟨p,n⟩ := z
  refine congrArg (fun x : Seq => x n) (show getS (rowMap L (expTwist π M f)) p =
    getS (expTwist π M (rowMap L f + perturb π M C f)) p from ?_)
  rw [expTwist_add_apply,getS_add,getS_rowMap,getS_twist,getS_twist,getS_twist,map_sum]
  have hs (a : ℕ) (ha : a ∈ range (p.1.2+1)) :
      L p (expTerm π M f p a) =
        gCoeff π a • (B M^a) (L (slide M a p) (getS f (slide M a p))) +
        gCoeff π a • ((a:K) • (B M^(a-1)) (C (getS f (slide M a p)))) := by
    rw [expTerm,map_smul,h p a _ (Nat.le_of_lt_succ (mem_range.mp ha)),smul_add]
  rw [sum_congr rfl hs,Finset.sum_add_distrib]
  simp only [expTerm,getS_rowMap]
  apply congrArg (fun y : Seq => (∑ a ∈ range (p.1.2+1), gCoeff π a • (B M^a) (L (slide M a p) (getS f (slide M a p)))) + y)
  refine sum_step p.1.2 _ _ ?_ ?_ ?_
  · simp
  · rw [getS_perturb,ite_eq_left (by simp [slide] : (slide M p.1.2 p).1.2 = 0),
      map_zero,smul_zero]
  intro k hk
  rw [getS_perturb,ite_eq_right (by simp [slide]; omega : (slide M k p).1.2 ≠ 0),
    slide_add,Nat.add_sub_cancel,map_smul,smul_smul,smul_smul,gCoeff_succ]

lemma negDer_comm (M : ℕ) : HasCommutator (fun _ : Tag I => negDer) M (Cstep M) :=
  fun _ k x _ => negDer_B_pow M k x

lemma ppDer_expTwist (π : K) (M : ℕ) (f : Line (Tag I)) :
    ppDer (expTwist π M f) =
      expTwist π M (ppDer f + perturb π M (Cstep M) f) :=
  expTwist_comm (negDer_comm M) π f

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Finset

variable {I : Type}

def eulerWeight (w : Tag I → K) (p : Tag I) : SeqEnd := w p • (1:SeqEnd)

lemma weight_comm (M : ℕ) (w : Tag I → K) (a : K)
    (hw : ∀ p k, k ≤ p.1.2 → w p = w (slide M k p) + (k:K)*a) :
    HasCommutator (eulerWeight w) M (a • B M) := by
  intro p k x hk
  simp only [eulerWeight,LinearMap.smul_apply,one_apply_eq_self,map_smul]
  rw [hw p k hk,add_smul,smul_smul]
  congr 1
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ,mul_apply_eq_comp]

lemma hWeight_comm (M : ℕ) :
    HasCommutator (eulerWeight (fun p : Tag I => p.1.2)) M (B M) := by
  rw [← one_smul K (B M)]
  refine weight_comm M _ _ (fun p k hk => ?_)
  simp only [slide,Nat.cast_sub hk,mul_one,sub_add_cancel]

lemma uWeight_comm (M : ℕ) :
    HasCommutator (eulerWeight (fun p : Tag I => p.2)) M ((-(M:K)) • B M) := by
  refine weight_comm M _ _ (fun p k hk => ?_)
  simp only [slide]
  push_cast
  ring

lemma perturb_add (π : K) (M : ℕ) (A C : SeqEnd) (f : Line (Tag I)) :
    perturb π M (A+C) f = perturb π M A f + perturb π M C f := by
  funext z
  by_cases h : z.1.1.2 = 0 <;> simp [perturb,h,mul_add]

lemma perturb_const (π : K) (M : ℕ) (a : K) (C : SeqEnd) (f : Line (Tag I)) :
    perturb π M (a • C) f = a • perturb π M C f := by
  funext z
  by_cases h : z.1.1.2 = 0 <;> simp [perturb,h,mul_left_comm]

lemma perturb_twist (π : K) (M : ℕ) (a : K) (f : Line (Tag I)) :
    perturb π M (a • (1:SeqEnd)) (expTwist π M f) =
      expTwist π M (perturb π M (a • (1:SeqEnd)) f) := by
  funext z
  obtain ⟨p,n⟩ := z
  refine congrArg (fun x : Seq => x n)
    (show getS (perturb π M (a • (1:SeqEnd)) (expTwist π M f)) p =
      getS (expTwist π M (perturb π M (a • (1:SeqEnd)) f)) p from ?_)
  rw [getS_twist,sum_range_succ,getS_perturb]
  have hz : expTerm π M (perturb π M (a • (1:SeqEnd)) f) p p.1.2 = 0 := by
    rw [expTerm,getS_perturb,ite_eq_left (by simp [slide] : (slide M p.1.2 p).1.2 = 0),
      map_zero,smul_zero]
  rw [hz,add_zero]
  by_cases hp : p.1.2 = 0
  · simp [hp]
  rw [ite_eq_right hp,getS_twist,map_sum,Finset.smul_sum,
    show (slide M 1 p).1.2 + 1 = p.1.2 by simp only [slide]; omega]
  refine sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [expTerm,expTerm,getS_perturb,ite_eq_right
    (by simp only [slide]; omega : (slide M k p).1.2 ≠ 0),
    slide_add,slide_add,Nat.add_comm 1 k,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self,map_smul,map_smul]
  simp only [smul_smul]
  congr 1
  ring

lemma twist_log (π : K) (M : ℕ) (w : Tag I → K) (a : K)
    (h : HasCommutator (eulerWeight w) M (a • B M)) (f : Line (Tag I)) :
    rowMap (eulerWeight w) (expTwist π M f) +
        perturb π M (a • (1:SeqEnd)) (expTwist π M f) =
      expTwist π M (rowMap (eulerWeight w) f + perturb π M (a • (U^M)) f) := by
  rw [expTwist_comm h,perturb_twist,← expTwist_add_apply,add_assoc,← perturb_add,
    ← smul_add,B,sub_add_cancel]

theorem twist_h (π : K) (M : ℕ) (f : Line (Tag I)) :
    rowMap (eulerWeight (fun p : Tag I => p.1.2)) (expTwist π M f) +
        perturb π M 1 (expTwist π M f) =
      expTwist π M (rowMap (eulerWeight (fun p : Tag I => p.1.2)) f +
        perturb π M (U^M) f) := by
  simpa using twist_log π M (fun p : Tag I => p.1.2) 1
    (by simpa using (hWeight_comm (I := I) M)) f

theorem twist_u (π : K) (M : ℕ) (f : Line (Tag I)) :
    rowMap (eulerWeight (fun p : Tag I => p.2)) (expTwist π M f) +
        perturb π M ((-(M:K)) • (1:SeqEnd)) (expTwist π M f) =
      expTwist π M (rowMap (eulerWeight (fun p : Tag I => p.2)) f +
        perturb π M ((-(M:K)) • (U^M)) f) :=
  twist_log π M _ _ (uWeight_comm M) f

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {f g : Src I → K} {D : Polynomial K} {π : K}

def factor (k : ℤ) (z : I × ℤ) := (-(z.2+k)).toNat

def normal (π : K) (D : Polynomial K) (k : ℤ) (f : Src I → K) : Line (UVCore I D) :=
  fiberIter plus (factor k) (vProj π (forward D k f))

lemma normal_apply (π : K) (D : Polynomial K) (k : ℤ) (f : Src I → K) (p : UVCore I D) :
    (fun n => normal π D k f (p,n)) =
      (U^(factor k p)) (fun n => vProj π (forward D k f) (p,n)) := by
  rw [U_pow]
  rfl

lemma OC.normal (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    (hf : OC (srcDeg d 1) f) :
    OC (lineDeg (uvDeg d D)) (normal π D k f) :=
  plus_bound.lift (factor k) ((hf.forward hd k).vProj hπ)

lemma normal_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    (hf : OC (srcDeg d 1) f) (hg : OC (srcDeg d 1) g) :
    normal π D k (f+g) = normal π D k f + normal π D k g := by
  funext z
  obtain ⟨p,n⟩ := z
  unfold normal fiberIter
  rw [forward_add hd k hf hg,vProj_add hπ (hf.forward hd k) (hg.forward hd k)]
  exact congrFun (iter_plus_add _ (fun n => vProj π (forward D k f) (p,n))
    (fun n => vProj π (forward D k g) (p,n))) n

lemma forward_const (D : Polynomial K) (k : ℤ) (a : K) (f : Src I → K) :
    forward D k (a • f) = a • forward D k f := by
  have hu : toU D (a • f) = a • toU D f := by
    funext z
    let w := ungroupT z
    exact actN_mul _ (tRow f w.1 w.2.2) a w.2.1
  unfold forward
  rw [hu]
  funext z
  obtain ⟨⟨i,ℓ⟩,m,b⟩ := z
  exact trans1_const (ray (toU D f) i b (ℓ+k)) a m

lemma vProj_const (π a : K) (f : Row I) :
    vProj π (a • f) = a • vProj π f := by
  funext z
  simp only [vProj,tailD,Scale,Pi.smul_apply,smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun k => mul_left_comm _ _ _

lemma normal_const (π : K) (D : Polynomial K) (k : ℤ) (a : K) (f : Src I → K) :
    normal π D k (a • f) = a • normal π D k f := by
  funext z
  obtain ⟨p,n⟩ := z
  refine congrFun (show (fun n => normal π D k (a • f) (p,n)) =
    a • (fun n => normal π D k f (p,n)) from ?_) n
  rw [normal_apply,normal_apply,forward_const,vProj_const,← map_smul]
  rfl

theorem normal_surj (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    {q : Line (UVCore I D)} (hq : OC (lineDeg (uvDeg d D)) q) :
    ∃ f, OC (srcDeg d 1) f ∧ normal π D k f = q := by
  obtain ⟨w,hw,he⟩ := vProj_surj hπ (minus_bound.lift (factor k) hq)
  exact ⟨_,hw.backward hd k,by rw [normal,forward_back hd k hw,he,ppUnit_right _ hq]⟩

lemma fiber_plus_zero (m : I → ℕ) : fiberIter plus m (0 : Line I) = 0 := by
  funext z
  unfold fiberIter
  rw [← U_pow]
  exact congrFun (show (U^(m z.1)) (0:Seq) = 0 from map_zero _) z.2

theorem normal_exact (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (k : ℤ)
    (hf : OC (srcDeg d 1) f) :
    (∃ a, OC (srcDeg d 1) a ∧ sourceV π D a = f) ↔ normal π D k f = 0 := by
  have hs : normal π D k f = 0 ↔ vProj π (forward D k f) = 0 := by
    constructor
    · intro hh
      have hv := (hf.forward hd k).vProj hπ
      have hz : OC (lineDeg (uvDeg d D)) (0 : Line (UVCore I D)) := OC.zero _
      have he : fiberIter plus (factor k) (vProj π (forward D k f)) =
          fiberIter plus (factor k) 0 := by
        rw [fiber_plus_zero]
        exact hh
      rw [← ppUnit_left (factor k) hv,← ppUnit_left (factor k) hz,he]
    intro h
    rw [normal,h]
    exact fiber_plus_zero _
  rw [hs,← vProj_exact hπ (hf.forward hd k)]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,ha.forward hd k,(forward_sourceV hd π k ha).symm⟩
  rintro ⟨a,ha,h⟩
  have hs := ha.backward hd k
  exact ⟨_,hs,forward_inj hd k (hs.sourceV hd π) hf (by
    rw [forward_sourceV hd π k hs,forward_back hd k ha,h])⟩

lemma normal_W (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (hf : OC (srcDeg d 1) f) :
    normal π D 1 (sourceW π D f) = ppDer (normal π D 0 f) := by
  have h₁ : factor 1 = (fun p : UVCore I D => negPart p - 1) := by
    funext p
    simp only [factor,negPart]
    omega
  have h₀ : factor 0 = (negPart : UVCore I D → ℕ) := by
    funext p
    simp [factor,negPart]
  unfold normal
  rw [forward_sourceW hd π hf,vProj_w hπ negPart (hf.forward hd 0),h₁,h₀,ppW_conj]

end FullMoment.Affine
end

namespace FullMoment.Forms.Koszul
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

def oc {X : Type} (w : X → ℕ) : Submodule K (X → K) where
  carrier := {f | Affine.OC w f}; add_mem' := fun {_ _} hf hg => Affine.OC.add hf hg
  zero_mem' := Affine.OC.zero w
  smul_mem' c f hf := by
    obtain ⟨ρ,C,h0,h1,hC,h⟩ := hf
    refine ⟨ρ,‖c‖*C,h0,h1,by positivity,fun i => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

abbrev OCV (I : Type) [Fintype I] := ↥(oc (total (I := I)))

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

def direction (T R : Finset I) (b : J → K) (W : J → Index I) (i : I) :
    Module.End K (OCV I) :=
  (rawMixed T R b W i).restrict (fun _ hf => rawMixed_oc T R b W i hf)

def cut (d : ℕ) : Sheet I (OCV I) →ₗ[K] Raw I d where
  toFun x s := (x s.val).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cut_oc (d : ℕ) (x : Sheet I (OCV I)) : OCForms I d (cut d x) :=
  fun s => (x s.val).property

def fill {x : Raw I d} (hx : OCForms I d x) : Sheet I (OCV I) :=
  fun s => if h : s.card = d then ⟨x ⟨s,h⟩,hx ⟨s,h⟩⟩ else 0

lemma cut_fill {x : Raw I d} (hx : OCForms I d x) : cut d (fill hx) = x := by
  funext s
  change (fill hx s.val).val = _
  rw [fill,dite_eq_left s.property]

variable (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I)

lemma cut_delta (d : ℕ) (x : Sheet I (OCV I)) :
    rawDiff T R b W e d (cut d x) = cut (d+1) (delta e (direction T R b W) x) := by
  funext s
  rw [rawDiff,matrixD_apply]
  change _ = (oc total).subtype (delta e (direction T R b W) x s.val)
  rw [delta_apply,map_sum]
  simp only [rawCoeff,LinearMap.sum_apply]
  rw [sum_comm]
  refine Eq.trans (sum_subset (subset_univ s.val) ?_).symm ?_
  · intro i _ hi
    refine sum_eq_zero fun t _ => ?_
    have hn : ¬(i ∉ t.val ∧ s.val = insert i t.val) := fun h =>
      hi (h.2.symm ▸ mem_insert_self i t.val)
    rw [ite_eq_right hn,LinearMap.zero_apply]
  · refine sum_congr rfl fun i hi => ?_
    let t : Level I d := ⟨s.val.erase i,by rw [card_erase_of_mem hi,s.property,Nat.add_sub_cancel]⟩
    rw [sum_eq_single_of_mem t (mem_univ t)]
    · rw [ite_eq_left (show i ∉ t.val ∧ s.val = insert i t.val from
        ⟨notMem_erase i s.val,(insert_erase hi).symm⟩)]
      rfl
    · intro u _ hu
      have hn : ¬(i ∉ u.val ∧ s.val = insert i u.val) := by
        rintro ⟨h1,h2⟩
        apply hu
        apply Subtype.ext
        change u.val = s.val.erase i
        rw [h2,erase_insert h1]
      rw [ite_eq_right hn,LinearMap.zero_apply]

theorem direction_flat : Flat e univ (direction T R b W) := by
  intro x s _
  obtain hd|⟨d,hd⟩ := Nat.lt_or_ge s.card 2 |>.imp_right Nat.exists_eq_add_of_le'
  · rw [delta_apply]
    refine sum_eq_zero fun i hi => ?_
    have h0 : s.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi];omega)
    rw [h0,delta_apply,sum_empty,map_zero,smul_zero]
  · have h := rawDiff_squared (T := T) (R := R) (b := b) (W := W) (e := e) (cut_oc d x)
    rw [cut_delta,cut_delta] at h
    exact Subtype.ext (congrFun h ⟨s,hd⟩)

variable {T R b W e}

theorem cut_boundary {x : Sheet I (OCV I)} (hx : Boundary e univ (direction T R b W) d x) :
    cut d x ∈ daggerBoundaries T R b W e d := by
  obtain ⟨y,hy⟩ := hx
  cases d with
  | zero =>
    rw [daggerBoundaries_zero,Submodule.mem_bot]
    funext s
    change (x s.val).val = 0
    rw [← hy s.val (subset_univ s.val) s.property,delta_apply,card_eq_zero.mp s.property,sum_empty]
    rfl
  | succ d =>
    refine (daggerBoundaries_succ_iff _).mpr ⟨cut d y,cut_oc d y,?_⟩
    rw [cut_delta]
    exact funext fun s => congrArg Subtype.val (hy s.val (subset_univ s.val) s.property)

theorem fill_closed {x : Raw I d} (hx : OCForms I d x) (hc : rawDiff T R b W e d x = 0) :
    Closed e univ (direction T R b W) d (fill hx) := by
  intro s _ hs
  have hh := cut_delta T R b W e d (fill hx)
  rw [cut_fill,hc] at hh
  exact Subtype.ext (congrFun hh.symm ⟨s,hs⟩)

theorem Clear.below {m : ℕ} (h : Clear e univ (direction T R b W) m) :
    ClearBelow T R b W e m := by
  intro d hd x hx
  obtain ⟨hoc,hx⟩ := (daggerCycles_iff x).mp hx
  have ht := cut_boundary (h d hd _ (fill_closed hoc hx))
  rwa [cut_fill] at ht

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms
open Finset Dwork FullMoment.Germ TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype J]

def polyTest (F : Index I → K) : MvPolynomial I K →ₗ[K] K :=
  (Finsupp.linearCombination K (fun m : I →₀ ℕ => F m)).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

omit [Fintype I] in
lemma polyTest_monomial (F : Index I → K) (m : I →₀ ℕ) (a : K) :
    polyTest F (MvPolynomial.monomial m a) = a * F m := by
  change Finsupp.linearCombination K (fun t : I →₀ ℕ => F t) (Finsupp.single m a) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

lemma phase_test (F : Index I → K) (b : J → K) (W : J → Index I) (i : I) :
    (∑ j, b j * ((W j i : K) * F (W j))) =
      polyTest F (MvPolynomial.X i * MvPolynomial.pderiv i (phaseForm b W)) := by
  rw [phaseForm, map_sum, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.X_mul_pderiv_monomial, map_nsmul, nsmul_eq_mul, polyTest_monomial]
  change _ = (W j i : K) * (b j * F (W j))
  rw [mul_left_comm]

open MvPolynomial

variable (e : Grouping I L)

def biForm (e : Grouping I L) : Affine.BiPoly →+* MvPolynomial I K :=
  Polynomial.eval₂RingHom (Polynomial.aeval (X (base e) : MvPolynomial I K)).toRingHom
    (X (minor e))

omit [Fintype I] in
lemma biForm_sum (P : Affine.BiPoly) :
    biForm e P = ∑ x ∈ P.support,
      Polynomial.aeval (X (base e) : MvPolynomial I K) (P.coeff x) * X (minor e) ^ x := by
  change Polynomial.eval₂ _ _ P = _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

omit [Fintype I] in
lemma uniForm_sum (i : I) (P : Polynomial K) :
    Polynomial.aeval (X i : MvPolynomial I K) P =
      ∑ t ∈ P.support, C (P.coeff t) * X i ^ t := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

omit [Fintype I] in
lemma srcMono_exp (t x : ℕ) : ⇑(Finsupp.single (major e) 1 +
    (Finsupp.single (base e) t + Finsupp.single (minor e) x) : I →₀ ℕ) = srcExponent e 1 t x := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with _ | (_ | (_ | j)) <;>
    simp [major,base,minor,srcExponent,srcIndex,srcCoord]

omit [Fintype I] in
lemma srcMono_test (F : Index I → K) (a : K) (t x : ℕ) :
    polyTest F (X (major e) * ((C a * X (base e)^t) * X (minor e)^x)) =
      a * F (srcExponent e 1 t x) := by
  rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, X,
    monomial_mul_monomial, one_mul, mul_one, polyTest_monomial, srcMono_exp]

omit [Fintype I] in
lemma biForm_test (F : Index I → K) (P : Affine.BiPoly) :
    polyTest F (X (major e) * biForm e P) =
    ∑ x ∈ P.support, ∑ t ∈ (P.coeff x).support,
      (P.coeff x).coeff t * F (srcExponent e 1 t x) := by
  rw [biForm_sum, mul_sum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [uniForm_sum, sum_mul, mul_sum, map_sum]
  exact sum_congr rfl fun t _ => srcMono_test e F _ t x

lemma YData_of_phase {b : J → K} {W : J → Index I} {P : Affine.BiPoly}
    (he : pderiv (major e) (phaseForm b W) = biForm e P) : YData e b W P := by
  intro F
  rw [phase_test, he, biForm_test]

omit [Fintype I] in
lemma uniForm_test (F : Index I → K) (D : Polynomial K) :
    polyTest F (X (major e) * (X (minor e) * Polynomial.aeval (X (base e)) D)) =
    ∑ t ∈ D.support, D.coeff t * F (srcExponent e 1 t 1) := by
  rw [uniForm_sum, mul_sum, mul_sum, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm (X (minor e))]
  simpa only [pow_one] using srcMono_test e F (D.coeff t) t 1

omit [Fintype I] in
lemma major_test (F : Index I → K) : polyTest F (X (major e)) = F (srcExponent e 1 0 0) := by
  simpa using srcMono_test e F 1 0 0

lemma VData_of_phase {b : J → K} {W : J → Index I} {D : Polynomial K}
    (he : pderiv (major e) (phaseForm b W) =
      X (minor e) * Polynomial.aeval (X (base e)) D - 1) : VData e b W D := by
  intro F
  rw [phase_test, he, mul_sub, mul_one, map_sub, uniForm_test, major_test]

lemma WData_of_phase {b : J → K} {W : J → Index I} {D : Polynomial K}
    (he : pderiv (minor e) (phaseForm b W) =
      X (major e) * Polynomial.aeval (X (base e)) D) : WData e b W D := by
  intro F
  rw [phase_test, he, mul_left_comm, uniForm_test]

omit [Fintype I] in
lemma polyTest_power (F : Index I → K) (h i : I) (M : ℕ) :
    polyTest F (X h * X i^M) = F (coord h + M • coord i) := by
  rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul, polyTest_monomial, one_mul]
  congr 1
  funext j
  by_cases hj : j = h <;> by_cases hi : j = i <;>
    simp [coord, Finsupp.single_apply, hj, hi, eq_comm]

omit [Fintype I] in
lemma X_mul_pderiv_power (i : I) (M : ℕ) :
    X i * pderiv i (X i ^ M : MvPolynomial I K) = M • (X i ^ M : MvPolynomial I K) := by
  rw [X_pow_eq_monomial, X_mul_pderiv_monomial, Finsupp.single_eq_same]

lemma WDataChain_of_phase {b : J → K} {W : J → Index I} {D : Polynomial K}
    (h : I) (M : ℕ) (a : K) (he : pderiv (minor e) (phaseForm b W) =
      X (major e) * Polynomial.aeval (X (base e)) D +
      X h * (a • pderiv (minor e) (X (minor e)^M : MvPolynomial I K))) :
    ∀ F : Index I → K, (∑ j, b j * ((W j (minor e) : K) * F (W j))) =
    (∑ t ∈ D.support, D.coeff t * F (srcExponent e 1 t 1)) +
      a * ((M:K) * F (coord h + M • coord (minor e))) := by
  intro F
  rw [phase_test, he, mul_add, map_add, mul_left_comm (X (minor e)) (X (major e)), uniForm_test,
    mul_left_comm (X (minor e)) (X h), mul_smul_comm, X_mul_pderiv_power, mul_smul_comm,
    mul_smul_comm, map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul, polyTest_power]


end
end FullMoment.Forms

namespace FullMoment.Forms
open Finset Dwork FullMoment.Germ TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section
variable {I J L ι : Type} [Fintype ι] {k : ℕ}

lemma grouping_exists (y t x : I) (ht : t ≠ y) (hx : x ≠ y) (hxt : x ≠ t) :
    ∃ (L : Type) (e : Grouping I L), major e = y ∧ base e = t ∧ minor e = x := by
  let t' : {a : I // a ≠ y} := ⟨t,ht⟩
  let x' : {a : I // a ≠ y} := ⟨x,hx⟩
  let x'' : {a : {b : I // b ≠ y} // a ≠ t'} :=
    ⟨x',fun ha => hxt (congrArg Subtype.val ha)⟩
  let u := (Equiv.optionCongr (Equiv.optionSubtypeNe x'')).trans (Equiv.optionSubtypeNe t')
  let e := (Equiv.optionCongr u).trans (Equiv.optionSubtypeNe y)
  exact ⟨_,e,rfl,rfl,rfl⟩

open MvPolynomial

def biRoots (B : ι → Polynomial K) : Affine.BiPoly :=
  ∏ i, (Polynomial.X + Polynomial.C (B i))

def rootsAt (t x : I) (B : ι → Polynomial K) : MvPolynomial I K :=
  ∏ i, (X x + Polynomial.aeval (X t) (B i))

lemma biForm_roots (e : Grouping I L) (B : ι → Polynomial K) :
    biForm e (biRoots B) = rootsAt (base e) (minor e) B := by
  rw [biRoots, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_add]
  change Polynomial.eval₂ _ _ Polynomial.X + Polynomial.eval₂ _ _ (Polynomial.C (B i)) = _
  rw [Polynomial.eval₂_X, Polynomial.eval₂_C]
  rfl

lemma rootsAt_rename (t x : I) (B : ι → Polynomial K) (f : I → J) :
    rename f (rootsAt t x B) = rootsAt (f t) (f x) B := by
  simp only [rootsAt, map_prod, map_add, rename_X, ← Polynomial.aeval_algHom_apply]

lemma pderiv_uni_zero {t i : I} (h : t ≠ i) (D : Polynomial K) :
    pderiv i (Polynomial.aeval (X t : MvPolynomial I K) D) = 0 := by
  rw [uniForm_sum, map_sum]
  exact sum_eq_zero fun _ _ => by
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne h, mul_zero, mul_zero]

lemma pderiv_prod_zero (i : I) (P : ι → MvPolynomial I K)
    (h : ∀ j, pderiv i (P j) = 0) :
    pderiv i (∏ j, P j) = 0 := by
  suffices hh : ∀ s : Finset ι, pderiv i (∏ j ∈ s, P j) = 0 from hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,pderiv_one]
  | @insert j s hj ih => rw [prod_insert hj, pderiv_mul, h, ih, zero_mul, mul_zero, zero_add]

lemma pderiv_roots_zero {t x i : I} (ht : t ≠ i) (hx : x ≠ i) (B : ι → Polynomial K) :
    pderiv i (rootsAt t x B) = 0 := by
  refine pderiv_prod_zero i _ fun j => ?_
  rw [map_add, pderiv_X_of_ne hx, pderiv_uni_zero ht, zero_add]

lemma sixOver_expr (B : ι → Polynomial K) (D : Polynomial K) :
    sixOver B D = X 2 * rootsAt 0 1 B - X 3 +
      X 5 * (X 4 * Polynomial.aeval (X 0) D - 1) := rfl

lemma sixOver_y (B : ι → Polynomial K) (D : Polynomial K) :
    pderiv 2 (sixOver B D) = rootsAt 0 1 B := by
  have ht : (0 : Fin 6) ≠ 2 := by decide
  have hx : (1 : Fin 6) ≠ 2 := by decide
  simp only [sixOver_expr, map_add, map_sub, pderiv_mul, pderiv_roots_zero ht hx,
    pderiv_uni_zero ht, pderiv_one]
  simp [pderiv_X]

lemma sixOver_z (B : ι → Polynomial K) (D : Polynomial K) :
    pderiv 3 (sixOver B D) = -1 := by
  have ht : (0 : Fin 6) ≠ 3 := by decide
  have hx : (1 : Fin 6) ≠ 3 := by decide
  simp only [sixOver_expr, map_add, map_sub, pderiv_mul, pderiv_roots_zero ht hx,
    pderiv_uni_zero ht, pderiv_one]
  simp [pderiv_X]

lemma sixOver_w (B : ι → Polynomial K) (D : Polynomial K) :
    pderiv 4 (sixOver B D) = X 5 * Polynomial.aeval (X 0) D := by
  have ht : (0 : Fin 6) ≠ 4 := by decide
  have hx : (1 : Fin 6) ≠ 4 := by decide
  simp only [sixOver_expr, map_add, map_sub, pderiv_mul, pderiv_roots_zero ht hx,
    pderiv_uni_zero ht, pderiv_one]
  simp [pderiv_X]

lemma sixOver_v (B : ι → Polynomial K) (D : Polynomial K) :
    pderiv 5 (sixOver B D) = X 4 * Polynomial.aeval (X 0) D - 1 := by
  have ht : (0 : Fin 6) ≠ 5 := by decide
  have hx : (1 : Fin 6) ≠ 5 := by decide
  simp only [sixOver_expr, map_add, map_sub, pderiv_mul, pderiv_roots_zero ht hx,
    pderiv_uni_zero ht, pderiv_one]
  simp [pderiv_X]

lemma pderiv_rename_zero (j : J) (f : I → J) (h : ∀ i, f i ≠ j) (P : MvPolynomial I K) :
    pderiv j (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [rename_C,pderiv_C]
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,zero_add]
  | mul_X P x hP => rw [map_mul,rename_X,pderiv_mul,hP,pderiv_X_of_ne (h x),
      zero_mul,mul_zero,zero_add]

lemma fullChain_deriv (P : MvPolynomial (Fin 6) K) (E : MvPolynomial (ChainBlock k) K)
    (z : K) (i : Fin k) (l : Fin 6) :
    pderiv (blockLoc i l) (fullChainForm k P E z) =
      rename (blockLoc i) (pderiv l P) + X none * rename some (pderiv (i,l) E) := by
  have hn : none ≠ blockLoc i l := by simp [blockLoc]
  rw [fullChainForm, map_add, map_sum, sum_eq_single_of_mem i (mem_univ _),
    pderiv_rename (blockLoc_inj i), pderiv_mul, pderiv_X_of_ne hn, zero_mul, zero_add,
    map_add, pderiv_C, zero_add]
  · exact congrArg (fun z => rename (blockLoc i) (pderiv l P) + X none * z)
      (pderiv_rename (Option.some_injective _) (i,l) E)
  intro j _ hj
  exact pderiv_rename_zero _ _ (fun x => by simp [blockLoc,hj]) _

lemma adjacent_deriv (i : Fin k) (l : Fin 6) (hl : l ≠ 0) :
    pderiv (i,l) (chainAdjacent (fun j : Fin k => (X (j,0) : MvPolynomial (ChainBlock k) K))) =
      0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [chainAdjacent, map_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [pderiv_mul, pderiv_X_of_ne (by simp [Ne.symm hl] : (j.castSucc,0) ≠ (i,l)),
      pderiv_X_of_ne (by simp [Ne.symm hl] : (j.succ,0) ≠ (i,l)), zero_mul, mul_zero, zero_add]

lemma edgeOver_deriv (i : Fin k) (l : Fin 6) (hl : l ≠ 0) (M : ℕ) :
    pderiv (i,l) (edgeOver K k M) =
      if l = 4 then pderiv (i,l) (X (i,l) ^ M : MvPolynomial (ChainBlock k) K) else 0 := by
  rw [edgeOver, map_add, adjacent_deriv i l hl, add_zero, map_sum,
    sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_add, pderiv_pow, pderiv_X_of_ne (by simp [Ne.symm hl] : (i,0) ≠ (i,l)),
      mul_zero, zero_add]
    by_cases h4 : l = 4
    · subst l
      exact (ite_eq_left rfl).symm
    rw [ite_eq_right h4, pderiv_pow, pderiv_X_of_ne (by simp [Ne.symm h4] : (i,4) ≠ (i,l)),
      mul_zero]
  intro j _ hj
  rw [map_add, pderiv_pow, pderiv_pow, pderiv_X_of_ne (by simp [hj] : (j,0) ≠ (i,l)),
    pderiv_X_of_ne (by simp [hj] : (j,4) ≠ (i,l)), mul_zero, mul_zero, zero_add]

structure BlockEqs (f : Fin 6 → I) (B : ι → Polynomial K) (D : Polynomial K)
    (P Q : MvPolynomial I K) : Prop where
  y : pderiv (f 2) P = rootsAt (f 0) (f 1) B
  z : pderiv (f 3) P = -1
  v : pderiv (f 5) P = X (f 4) * Polynomial.aeval (X (f 0)) D - 1
  w : pderiv (f 4) P = X (f 5) * Polynomial.aeval (X (f 0)) D + Q

theorem sixOver_block (B : ι → Polynomial K) (D : Polynomial K) :
    BlockEqs id B D (sixOver B D) 0 :=
  ⟨sixOver_y B D, sixOver_z B D, sixOver_v B D, by simpa using sixOver_w B D⟩

lemma fullChain_deriv_of_ne (P : MvPolynomial (Fin 6) K) (a z : K) (M : ℕ)
    (i : Fin k) (l : Fin 6) (hl : l ≠ 0) (h4 : l ≠ 4) :
    pderiv (blockLoc i l) (fullChainForm k P (a • edgeOver K k M) z) =
      rename (blockLoc i) (pderiv l P) := by
  rw [fullChain_deriv, Derivation.map_smul, edgeOver_deriv i l hl, ite_eq_right h4,
    smul_zero, map_zero, mul_zero, add_zero]

lemma fullChain_deriv_w (P : MvPolynomial (Fin 6) K) (a z : K) (M : ℕ) (i : Fin k) :
    pderiv (blockLoc i 4) (fullChainForm k P (a • edgeOver K k M) z) =
      rename (blockLoc i) (pderiv 4 P) + X none *
        (a • pderiv (blockLoc i 4) (X (blockLoc i 4) ^ M : MvPolynomial (Option (ChainBlock k)) K)) := by
  rw [fullChain_deriv, Derivation.map_smul, edgeOver_deriv i 4 (by decide),
    ite_eq_left rfl, map_smul, ← pderiv_rename (Option.some_injective _),
    map_pow, rename_X]
  rfl

theorem fullChain_block (B : ι → Polynomial K) (D : Polynomial K)
    (a z : K) (M : ℕ) (i : Fin k) :
    BlockEqs (blockLoc i) B D (fullChainForm k (sixOver B D) (a • edgeOver K k M) z)
      (X none * (a • pderiv (blockLoc i 4) (X (blockLoc i 4)^M : MvPolynomial (Option (ChainBlock k)) K))) := by
  constructor
  · rw [fullChain_deriv_of_ne _ _ _ M i 2 (by decide) (by decide), sixOver_y, rootsAt_rename]
  · rw [fullChain_deriv_of_ne _ _ _ M i 3 (by decide) (by decide), sixOver_z, map_neg, map_one]
  · rw [fullChain_deriv_of_ne _ _ _ M i 5 (by decide) (by decide), sixOver_v, map_sub, map_mul,
      ← Polynomial.aeval_algHom_apply, rename_X, rename_X, map_one]
  · rw [fullChain_deriv_w, sixOver_w, map_mul, ← Polynomial.aeval_algHom_apply, rename_X, rename_X]

def liftUni (A : Poly) : Polynomial K := (intRepresentative A).map (Int.castRingHom K)

lemma fullSixForm_eq (b : ι → Poly) (Δ : Poly) :
    fullSixForm b Δ = sixOver (fun j => liftUni (b j)) (liftUni Δ) := by
  rw [fullSixForm, intPoly, sixOver_map]
  rfl

theorem fullSix_block (b : ι → Poly) (Δ : Poly) :
    BlockEqs id (fun j => liftUni (b j)) (liftUni Δ) (fullSixForm b Δ) 0 := by
  rw [fullSixForm_eq]
  exact sixOver_block _ _

theorem fullChain_block_integer (b : ι → Poly) (Δ : Poly) (a z : K) (M : ℕ) (i : Fin k) :
    BlockEqs (blockLoc i) (fun j => liftUni (b j)) (liftUni Δ)
      (fullChainForm k (fullSixForm b Δ) (a • edgeOver K k M) z)
      (X none * (a • pderiv (blockLoc i 4)
        (X (blockLoc i 4)^M : MvPolynomial (Option (ChainBlock k)) K))) := by
  rw [fullSixForm_eq]
  exact fullChain_block _ _ a z M i

namespace BlockEqs

variable [Fintype I] [Fintype J] {f : Fin 6 → I} {B : ι → Polynomial K} {D : Polynomial K}
    {P Q : MvPolynomial I K} {b : J → K} {W : J → Index I}

theorem yData (h : BlockEqs f B D P Q) (he : phaseForm b W = P)
    (e : Grouping I L) (hm : major e = f 2) (ht : base e = f 0) (hx : minor e = f 1) :
    YData e b W (biRoots B) := by
  apply YData_of_phase
  rw [he,hm,h.y,biForm_roots,ht,hx]

theorem vData (h : BlockEqs f B D P Q) (he : phaseForm b W = P)
    (e : Grouping I L) (hm : major e = f 5) (ht : base e = f 0) (hw : minor e = f 4) :
    VData e b W D := by
  apply VData_of_phase
  rw [he,hm,h.v,ht,hw]

theorem wData (h : BlockEqs f B D P 0) (he : phaseForm b W = P)
    (e : Grouping I L) (hm : major e = f 5) (ht : base e = f 0) (hw : minor e = f 4) :
    WData e b W D := by
  apply WData_of_phase
  rw [he,hm,ht,hw,h.w,add_zero]

theorem wDataChain (a : K) (m : ℕ) (j : I)
    (h : BlockEqs f B D P (X j * (a • pderiv (f 4) (X (f 4)^m : MvPolynomial I K))))
    (he : phaseForm b W = P) (e : Grouping I L) (hm : major e = f 5)
    (ht : base e = f 0) (hw : minor e = f 4) :
    WDataChain e b W D j m a := by
  apply WDataChain_of_phase
  rw [he,hm,ht,hw,h.w]

theorem zData (h : BlockEqs f B D P Q) (he : phaseForm b W = P) (F : Index I → K) :
    (∑ l, b l * ((W l (f 3) : K) * F (W l))) = -F (coord (f 3)) := by
  rw [phase_test,he,h.z,mul_neg_one,map_neg,X,polyTest_monomial,one_mul]
  congr 2
  funext i
  by_cases hi : i = f 3 <;> simp [coord,hi]

end BlockEqs

end
end FullMoment.Forms
