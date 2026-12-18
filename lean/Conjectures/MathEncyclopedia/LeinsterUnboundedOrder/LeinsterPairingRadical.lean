import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamily
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [Fintype γ] (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

set_option maxHeartbeats 0 in
def familyNaturalPart (v : FamilyModule d l) : FamilyModule d l := fun s => ((v s).1,0)
set_option maxHeartbeats 0 in
def familyDualPart (v : FamilyModule d l) : FamilyModule d l := fun s => (0,(v s).2)

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_natural_right (v w : FamilyModule d l) :
    familyBilinear d l M v (familyNaturalPart d l w)=0 := by
  funext e
  simp [familyBilinear,pairedBilinear,familyNaturalPart,Finset.sum_apply]

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_natural_left (v w : FamilyModule d l) :
    familyBilinear d l M (familyNaturalPart d l v) w=familyBilinear d l M v w := rfl

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_dual_left (v w : FamilyModule d l) :
    familyBilinear d l M (familyDualPart d l v) w=0 := by
  funext e
  simp [familyBilinear,pairedBilinear,familyDualPart,Finset.sum_apply]

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_dual_right (v w : FamilyModule d l) :
    familyBilinear d l M v (familyDualPart d l w)=familyBilinear d l M v w := rfl

 
set_option maxHeartbeats 0 in
theorem family_commutator_radical_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : FamilyModule d l) :
    (∀ w, familyBilinear d l M v w-familyBilinear d l M w v ∈ Z) ↔
      (∀ w, familyBilinear d l M v w ∈ Z) ∧
      (∀ w, familyBilinear d l M w v ∈ Z) := by
  constructor
  · intro hv
    constructor
    · intro w
      simpa only [familyBilinear_dual_left,familyBilinear_dual_right,sub_zero] using
        hv (familyDualPart d l w)
    · intro w
      have h := hv (familyNaturalPart d l w)
      simp only [familyBilinear_natural_right,familyBilinear_natural_left,zero_sub] at h
      simpa only [neg_neg] using Z.neg_mem h
  · rintro ⟨hl,hr⟩ w
    exact Z.sub_mem (hl w) (hr w)

end SelectionLeinster

namespace SelectionLeinster

variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype γ]
    (M : γ → Matrix κ κ (ZMod 2))

set_option maxHeartbeats 0 in
noncomputable def matrixCombination (y : γ → ZMod 2) : Matrix κ κ (ZMod 2) := ∑ e, y e • M e

set_option maxHeartbeats 0 in
def matrixColumn (a b : κ) : γ → ZMod 2 := fun e => M e a b

set_option maxHeartbeats 0 in
@[simp] theorem pairedBilinear_column [DecidableEq κ] (i : ι) (a b : κ) :
    pairedBilinear M (naturalRow i (Pi.single b 1)) (dualRow i (Pi.single a 1))=
      matrixColumn M a b := by
  funext e
  change (∑ x, ∑ y, M e x y *
    (dualRow i (Pi.single a 1)).2 x ((naturalRow i (Pi.single b 1)).1 y))=M e a b
  simp [Pi.single_apply]

set_option maxHeartbeats 0 in
@[simp] theorem pairedBilinear_reverse_column [DecidableEq κ] (i : ι) (a b : κ) :
    pairedBilinear M (dualRow i (Pi.single a 1)) (naturalRow i (Pi.single b 1))=0 := by
  funext e
  simp [pairedBilinear,naturalRow,dualRow]

set_option maxHeartbeats 0 in
noncomputable def pairedCommutatorSpan : Submodule (ZMod 2) (γ → ZMod 2) :=
  Submodule.span (ZMod 2) {z | ∃ v w : PairedModule ι κ,
    z=pairedBilinear M v w-pairedBilinear M w v}

 
set_option maxHeartbeats 0 in
theorem pairedCommutatorSpan_eq_top [DecidableEq κ] [Nonempty ι]
    (hM : Function.Injective (matrixCombination M)) :
    pairedCommutatorSpan (ι := ι) M=⊤ := by
  classical
  let W := pairedCommutatorSpan (ι := ι) M
  have hcolumn : ∀ a b : κ, matrixColumn M a b ∈ W := by
    intro a b
    let i : ι := Classical.choice inferInstance
    apply Submodule.subset_span
    refine ⟨naturalRow i (Pi.single b 1),dualRow i (Pi.single a 1),?_⟩
    simp only [pairedBilinear_column,pairedBilinear_reverse_column,sub_zero]
  have hann : W.dualAnnihilator=⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    change f=0
    have hfc : ∀ a b : κ, f (matrixColumn M a b)=0 := fun a b => (Submodule.mem_dualAnnihilator _).mp hf _ (hcolumn a b)
    let y : γ → ZMod 2 := fun e => f (Pi.single e 1)
    have hMy : matrixCombination M y=0 := by
      ext a b
      have he := dual_evaluation_sum f (matrixColumn M a b)
      rw [hfc] at he
      simpa [matrixCombination,matrixColumn,y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he.symm
    have hM0 : matrixCombination M 0=0 := by simp [matrixCombination]
    have hy : y=0 := hM (hMy.trans hM0.symm)
    have hf0 : f=0 := by
      apply LinearMap.ext
      intro x
      rw [dual_evaluation_sum]
      change (∑ e, x e*y e)=0
      simp [hy]
    exact hf0
  exact Submodule.dualAnnihilator_eq_bot_iff.mp hann

end SelectionLeinster


namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ] (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

set_option maxHeartbeats 0 in
def familySingle (s : S) (v : PairedModule (Fin (d s)) (Fin (l s))) : FamilyModule d l :=
  Pi.single s v

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_single (s : S)
    (v w : PairedModule (Fin (d s)) (Fin (l s))) :
    familyBilinear d l M (familySingle d l s v) (familySingle d l s w)=
      pairedBilinear (M s) v w := by
  change (∑ t : S, pairedBilinear (M t)
    ((familySingle d l s v) t) ((familySingle d l s w) t))=pairedBilinear (M s) v w
  rw [Finset.sum_eq_single s]
  · simp [familySingle]
  · intro t ht hts
    simp [familySingle,Pi.single_eq_of_ne hts]
  · simp

set_option maxHeartbeats 0 in
noncomputable def familySingleCommutatorSpan (s : S) : Submodule (ZMod 2) (γ → ZMod 2) :=
  Submodule.span (ZMod 2) {z | ∃ v w : PairedModule (Fin (d s)) (Fin (l s)),
    z=familyBilinear d l M (familySingle d l s v) (familySingle d l s w)-
      familyBilinear d l M (familySingle d l s w) (familySingle d l s v)}

set_option maxHeartbeats 0 in
theorem familySingleCommutatorSpan_eq_paired (s : S) :
    familySingleCommutatorSpan d l M s=pairedCommutatorSpan (ι := Fin (d s)) (M s) := by
  simp only [familySingleCommutatorSpan,pairedCommutatorSpan,familyBilinear_single]

set_option maxHeartbeats 0 in
theorem familySingleCommutatorSpan_eq_top (s : S) (hd : 1 ≤ d s)
    (hM : Function.Injective (matrixCombination (M s))) :
    familySingleCommutatorSpan d l M s=⊤ := by
  letI : Nonempty (Fin (d s)) := ⟨⟨0,by omega⟩⟩
  rw [familySingleCommutatorSpan_eq_paired]
  exact pairedCommutatorSpan_eq_top (M s) hM

 
set_option maxHeartbeats 0 in
theorem family_single_commutators_force_top (s : S) (hd : 1 ≤ d s)
    (hM : Function.Injective (matrixCombination (M s)))
    (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (hZ : ∀ v w : PairedModule (Fin (d s)) (Fin (l s)),
      familyBilinear d l M (familySingle d l s v) (familySingle d l s w)-
      familyBilinear d l M (familySingle d l s w) (familySingle d l s v) ∈ Z) : Z=⊤ := by
  have hle : familySingleCommutatorSpan d l M s ≤ Z := by
    apply Submodule.span_le.mpr
    rintro z ⟨v,w,rfl⟩
    exact hZ v w
  rw [familySingleCommutatorSpan_eq_top d l M s hd hM] at hle
  exact top_unique hle

end SelectionLeinster


namespace SelectionLeinster

variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] (M : γ → Matrix κ κ (ZMod 2))

set_option maxHeartbeats 0 in
def naturalKernelTest (v : PairedModule ι κ) (i : ι) (a : κ) : γ → ZMod 2 :=
  fun e => ∑ b, M e a b*v.1 b i

set_option maxHeartbeats 0 in
def dualKernelTest (v : PairedModule ι κ) (i : ι) (b : κ) : γ → ZMod 2 :=
  fun e => ∑ a, M e a b*v.2 a (Pi.single i 1)

set_option maxHeartbeats 0 in
@[simp] theorem pairedBilinear_natural_test (v : PairedModule ι κ) (i : ι) (a : κ) :
    pairedBilinear M v (dualRow i (Pi.single a 1))=naturalKernelTest M v i a := by
  funext e
  change (∑ x, ∑ y, M e x y*(dualRow i (Pi.single a 1)).2 x (v.1 y))=
    ∑ b, M e a b*v.1 b i
  simp [Pi.single_apply]

set_option maxHeartbeats 0 in
@[simp] theorem pairedBilinear_dual_test (v : PairedModule ι κ) (i : ι) (b : κ) :
    pairedBilinear M (naturalRow i (Pi.single b 1)) v=dualKernelTest M v i b := by
  funext e
  change (∑ x, ∑ y, M e x y*v.2 x ((naturalRow i (Pi.single b 1)).1 y))=
    ∑ a, M e a b*v.2 a (Pi.single i 1)
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single b]
  · simp
  · intro k hk hkb
    simp [Pi.single_apply,hkb]
  · simp

set_option maxHeartbeats 0 in
theorem pairedBilinear_expand_right (v w : PairedModule ι κ) :
    pairedBilinear M v w=∑ i, ∑ a, w.2 a (Pi.single i 1) • naturalKernelTest M v i a := by
  funext e
  change (∑ a, ∑ b, M e a b*w.2 a (v.1 b))=_
  simp only [Finset.sum_apply,Pi.smul_apply,naturalKernelTest,smul_eq_mul,Finset.mul_sum]
  have hE : ∀ a b, w.2 a (v.1 b)=∑ i, v.1 b i*w.2 a (Pi.single i 1) :=
    fun a b => dual_evaluation_sum (w.2 a) (v.1 b)
  simp_rw [hE,Finset.mul_sum]
  calc
    (∑ a, ∑ b, ∑ i, M e a b*(v.1 b i*w.2 a (Pi.single i 1))) =
        ∑ a, ∑ i, ∑ b, M e a b*(v.1 b i*w.2 a (Pi.single i 1)) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, M e a b*(v.1 b i*w.2 a (Pi.single i 1)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring

set_option maxHeartbeats 0 in
theorem pairedBilinear_expand_left (v w : PairedModule ι κ) :
    pairedBilinear M w v=∑ i, ∑ b, w.1 b i • dualKernelTest M v i b := by
  funext e
  change (∑ a, ∑ b, M e a b*v.2 a (w.1 b))=_
  simp only [Finset.sum_apply,Pi.smul_apply,dualKernelTest,smul_eq_mul,Finset.mul_sum]
  have hE : ∀ a b, v.2 a (w.1 b)=∑ i, w.1 b i*v.2 a (Pi.single i 1) :=
    fun a b => dual_evaluation_sum (v.2 a) (w.1 b)
  simp_rw [hE,Finset.mul_sum]
  calc
    (∑ a, ∑ b, ∑ i, M e a b*(w.1 b i*v.2 a (Pi.single i 1))) =
        ∑ b, ∑ a, ∑ i, M e a b*(w.1 b i*v.2 a (Pi.single i 1)) := Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ a, M e a b*(w.1 b i*v.2 a (Pi.single i 1)) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_comm
    _ = ∑ i, ∑ b, ∑ a, M e a b*(w.1 b i*v.2 a (Pi.single i 1)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro a ha
      ring

set_option maxHeartbeats 0 in
theorem paired_right_radical_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : PairedModule ι κ) :
    (∀ w, pairedBilinear M v w ∈ Z) ↔ ∀ i a, naturalKernelTest M v i a ∈ Z := by
  constructor
  · intro hv i a
    simpa only [pairedBilinear_natural_test] using hv (dualRow i (Pi.single a 1))
  · intro hv w
    rw [pairedBilinear_expand_right]
    apply Z.sum_mem
    intro i hi
    apply Z.sum_mem
    intro a ha
    exact Z.smul_mem _ (hv i a)

set_option maxHeartbeats 0 in
theorem paired_left_radical_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : PairedModule ι κ) :
    (∀ w, pairedBilinear M w v ∈ Z) ↔ ∀ i b, dualKernelTest M v i b ∈ Z := by
  constructor
  · intro hv i b
    simpa only [pairedBilinear_dual_test] using hv (naturalRow i (Pi.single b 1))
  · intro hv w
    rw [pairedBilinear_expand_left]
    apply Z.sum_mem
    intro i hi
    apply Z.sum_mem
    intro b hb
    exact Z.smul_mem _ (hv i b)

end SelectionLeinster


namespace SelectionLeinster

variable {κ γ : Type*} [Fintype κ] [Fintype γ] (M : γ → Matrix κ κ (ZMod 2))

set_option maxHeartbeats 0 in
def functionalMatrix (f : Module.Dual (ZMod 2) (γ → ZMod 2)) : Matrix κ κ (ZMod 2) :=
  fun a b => f (matrixColumn M a b)

set_option maxHeartbeats 0 in
def commonRightKernel (Z : Submodule (ZMod 2) (γ → ZMod 2)) :
    Submodule (ZMod 2) (κ → ZMod 2)  := {
  carrier := {r | ∀ f : Module.Dual (ZMod 2) (γ → ZMod 2), f ∈ Z.dualAnnihilator →
    ∀ a, ∑ b, functionalMatrix M f a b*r b=0}
  zero_mem' := by intro f hf a; simp, add_mem' {r t} hr ht := by
    intro f hf a
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hr f hf a,ht f hf a,add_zero]
  smul_mem' c r hr := by
    intro f hf a
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (functionalMatrix M f a _) c,
      ← Finset.mul_sum,hr f hf a,mul_zero]

  }

set_option maxHeartbeats 0 in
def commonLeftKernel (Z : Submodule (ZMod 2) (γ → ZMod 2)) :
    Submodule (ZMod 2) (κ → ZMod 2)  := {
  carrier := {r | ∀ f : Module.Dual (ZMod 2) (γ → ZMod 2), f ∈ Z.dualAnnihilator →
    ∀ b, ∑ a, functionalMatrix M f a b*r a=0}
  zero_mem' := by intro f hf b; simp, add_mem' {r t} hr ht := by
    intro f hf b
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hr f hf b,ht f hf b,add_zero]
  smul_mem' c r hr := by
    intro f hf b
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (functionalMatrix M f _ b) c,
      ← Finset.mul_sum,hr f hf b,mul_zero]

  }

end SelectionLeinster

namespace SelectionLeinster

variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] (M : γ → Matrix κ κ (ZMod 2))

set_option maxHeartbeats 0 in
theorem naturalKernelTest_column_sum (v : PairedModule ι κ) (i : ι) (a : κ) :
    naturalKernelTest M v i a=∑ b, v.1 b i • matrixColumn M a b := by
  funext e
  simp only [naturalKernelTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,matrixColumn]
  apply Finset.sum_congr rfl
  intro b hb
  ring

set_option maxHeartbeats 0 in
theorem dualKernelTest_column_sum (v : PairedModule ι κ) (i : ι) (b : κ) :
    dualKernelTest M v i b=∑ a, v.2 a (Pi.single i 1) • matrixColumn M a b := by
  funext e
  simp only [dualKernelTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,matrixColumn]
  apply Finset.sum_congr rfl
  intro a ha
  ring

set_option maxHeartbeats 0 in
@[simp] theorem functional_naturalKernelTest (v : PairedModule ι κ) (i : ι) (a : κ)
    (f : Module.Dual (ZMod 2) (γ → ZMod 2)) :
    f (naturalKernelTest M v i a)=∑ b, functionalMatrix M f a b*v.1 b i := by
  rw [naturalKernelTest_column_sum,map_sum]
  simp [map_smul,functionalMatrix,smul_eq_mul,mul_comm]

set_option maxHeartbeats 0 in
@[simp] theorem functional_dualKernelTest (v : PairedModule ι κ) (i : ι) (b : κ)
    (f : Module.Dual (ZMod 2) (γ → ZMod 2)) :
    f (dualKernelTest M v i b)=∑ a, functionalMatrix M f a b*v.2 a (Pi.single i 1) := by
  rw [dualKernelTest_column_sum,map_sum]
  simp [map_smul,functionalMatrix,smul_eq_mul,mul_comm]

set_option maxHeartbeats 0 in
theorem naturalKernelTest_mem_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : PairedModule ι κ) (i : ι) :
    (∀ a, naturalKernelTest M v i a ∈ Z) ↔
      (fun b => v.1 b i) ∈ commonRightKernel M Z := by
  constructor
  · intro hv f hf a
    have h := (Submodule.mem_dualAnnihilator f).mp hf _ (hv a)
    simpa only [functional_naturalKernelTest] using h
  · intro hv a
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Z _).mp
    intro f hf
    simpa only [functional_naturalKernelTest] using hv f hf a

set_option maxHeartbeats 0 in
theorem dualKernelTest_mem_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : PairedModule ι κ) (i : ι) :
    (∀ b, dualKernelTest M v i b ∈ Z) ↔
      (fun a => v.2 a (Pi.single i 1)) ∈ commonLeftKernel M Z := by
  constructor
  · intro hv f hf b
    have h := (Submodule.mem_dualAnnihilator f).mp hf _ (hv b)
    simpa only [functional_dualKernelTest] using h
  · intro hv b
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Z _).mp
    intro f hf
    simpa only [functional_dualKernelTest] using hv f hf b

set_option maxHeartbeats 0 in
theorem paired_radical_eq_common_kernels (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : PairedModule ι κ) :
    ((∀ w, pairedBilinear M v w ∈ Z) ∧ (∀ w, pairedBilinear M w v ∈ Z)) ↔
      ((∀ i, (fun b => v.1 b i) ∈ commonRightKernel M Z) ∧
       (∀ i, (fun a => v.2 a (Pi.single i 1)) ∈ commonLeftKernel M Z)) := by
  rw [paired_right_radical_iff,paired_left_radical_iff]
  constructor
  · rintro ⟨hn,hd⟩
    exact ⟨fun i => (naturalKernelTest_mem_iff M Z v i).mp (hn i),
      fun i => (dualKernelTest_mem_iff M Z v i).mp (hd i)⟩
  · rintro ⟨hn,hd⟩
    exact ⟨fun i => (naturalKernelTest_mem_iff M Z v i).mpr (hn i),
      fun i => (dualKernelTest_mem_iff M Z v i).mpr (hd i)⟩

end SelectionLeinster


namespace SelectionLeinster

variable {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq γ]
    (M : γ → Matrix κ κ (ZMod 2))

set_option maxHeartbeats 0 in
theorem functionalMatrix_eq_combination (f : Module.Dual (ZMod 2) (γ → ZMod 2)) :
    functionalMatrix M f=matrixCombination M (fun e => f (Pi.single e 1)) := by
  ext a b
  have h := dual_evaluation_sum f (matrixColumn M a b)
  simpa [functionalMatrix,matrixCombination,matrixColumn,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using h

end SelectionLeinster

namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ] (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_single_right (v : FamilyModule d l) (s : S)
    (w : PairedModule (Fin (d s)) (Fin (l s))) :
    familyBilinear d l M v (familySingle d l s w)=pairedBilinear (M s) (v s) w := by
  change (∑ t : S, pairedBilinear (M t) (v t) ((familySingle d l s w) t))=_
  rw [Finset.sum_eq_single s]
  · simp [familySingle]
  · intro t ht hts
    simp [familySingle,Pi.single_eq_of_ne hts]
  · simp

set_option maxHeartbeats 0 in
@[simp] theorem familyBilinear_single_left (v : FamilyModule d l) (s : S)
    (w : PairedModule (Fin (d s)) (Fin (l s))) :
    familyBilinear d l M (familySingle d l s w) v=pairedBilinear (M s) w (v s) := by
  change (∑ t : S, pairedBilinear (M t) ((familySingle d l s w) t) (v t))=_
  rw [Finset.sum_eq_single s]
  · simp [familySingle]
  · intro t ht hts
    simp [familySingle,Pi.single_eq_of_ne hts]
  · simp

set_option maxHeartbeats 0 in
theorem family_right_radical_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : FamilyModule d l) :
    (∀ w, familyBilinear d l M v w ∈ Z) ↔
      ∀ s w, pairedBilinear (M s) (v s) w ∈ Z := by
  constructor
  · intro hv s w
    simpa only [familyBilinear_single_right] using hv (familySingle d l s w)
  · intro hv w
    change (∑ s, pairedBilinear (M s) (v s) (w s)) ∈ Z
    exact Z.sum_mem (fun s _ => hv s (w s))

set_option maxHeartbeats 0 in
theorem family_left_radical_iff (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (v : FamilyModule d l) :
    (∀ w, familyBilinear d l M w v ∈ Z) ↔
      ∀ s w, pairedBilinear (M s) w (v s) ∈ Z := by
  constructor
  · intro hv s w
    simpa only [familyBilinear_single_left] using hv (familySingle d l s w)
  · intro hv w
    change (∑ s, pairedBilinear (M s) (w s) (v s)) ∈ Z
    exact Z.sum_mem (fun s _ => hv s (w s))

 
set_option maxHeartbeats 0 in
theorem family_commutator_radical_eq_common_kernels
    (Z : Submodule (ZMod 2) (γ → ZMod 2)) (v : FamilyModule d l) :
    (∀ w, familyBilinear d l M v w-familyBilinear d l M w v ∈ Z) ↔
      ∀ s, v s ∈ pairedSubmodule (commonRightKernel (M s) Z) (commonLeftKernel (M s) Z) := by
  rw [family_commutator_radical_iff,family_right_radical_iff,family_left_radical_iff]
  constructor
  · rintro ⟨hn,hd⟩ s
    exact (paired_radical_eq_common_kernels (M s) Z (v s)).mp ⟨hn s,hd s⟩
  · intro hv
    have h := fun s => (paired_radical_eq_common_kernels (M s) Z (v s)).mpr (hv s)
    exact ⟨fun s => (h s).1,fun s => (h s).2⟩

end SelectionLeinster


namespace SelectionLeinster
end SelectionLeinster
