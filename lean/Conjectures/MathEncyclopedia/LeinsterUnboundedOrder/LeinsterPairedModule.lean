import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace SelectionLeinster

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

abbrev PairedModule (ι κ : Type*) :=
  (κ → ι → ZMod 2) × (κ → Module.Dual (ZMod 2) (ι → ZMod 2))

def pairedLinearEquiv (g : Matrix.SpecialLinearGroup ι (ZMod 2)) :
    PairedModule ι κ ≃ₗ[ZMod 2] PairedModule ι κ :=
  LinearEquiv.prodCongr (LinearEquiv.piCongrRight fun _ => g.toLin')
    (LinearEquiv.piCongrRight fun _ => g.toLin'.symm.dualMap)

@[simp] lemma pairedLinearEquiv_natural (g : Matrix.SpecialLinearGroup ι (ZMod 2))
    (v : PairedModule ι κ) (a : κ) :
    (pairedLinearEquiv g v).1 a = g.toLin' (v.1 a) := rfl

@[simp] lemma pairedLinearEquiv_dual (g : Matrix.SpecialLinearGroup ι (ZMod 2))
    (v : PairedModule ι κ) (a : κ) (x : ι → ZMod 2) :
    (pairedLinearEquiv g v).2 a x = v.2 a (g.toLin'.symm x) := rfl

def pairedAction : Matrix.SpecialLinearGroup ι (ZMod 2) →*
    (PairedModule ι κ ≃ₗ[ZMod 2] PairedModule ι κ) where
  toFun := pairedLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Prod.ext
    · funext a
      simp
    · funext a
      apply LinearMap.ext
      intro x
      simp
      rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    apply Prod.ext
    · funext a
      simp [LinearEquiv.mul_apply]
    · funext a
      apply LinearMap.ext
      intro x
      simp only [pairedLinearEquiv_dual, LinearEquiv.mul_apply, map_mul]
      change (v.2 a) ((g.toLin' * h.toLin')⁻¹ x) =
        (v.2 a) ((h.toLin')⁻¹ ((g.toLin')⁻¹ x))
      rw [mul_inv_rev, mul_apply_eq_comp]

lemma paired_transvection_natural {i j : ι} (hij : i ≠ j)
    (v : PairedModule ι κ) (a : κ) :
    (pairedLinearEquiv (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2)) v).1 a =
      v.1 a + Pi.single i (v.1 a j) := by
  simp [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.add_mulVec,
    Matrix.single_mulVec_eq]
  funext u
  by_cases hu : u = i <;> simp [Pi.single_apply, hu, smul_eq_mul]

lemma paired_transvection_dual {i j : ι} (hij : i ≠ j)
    (v : PairedModule ι κ) (a : κ) (x : ι → ZMod 2) :
    (pairedLinearEquiv (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2)) v).2 a x =
      v.2 a x + x j * v.2 a (Pi.single i 1) := by
  simp [Matrix.SpecialLinearGroup.toLin'_symm_apply, Matrix.SpecialLinearGroup.transvection_inv,
    Matrix.toLin'_apply, Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection,
    Matrix.add_mulVec, Matrix.single_mulVec_eq, ← Pi.single_smul, map_add, map_smul,
    smul_eq_mul]
  have hs : Pi.single i (x j) = x j • (Pi.single i (1 : ZMod 2) : ι → ZMod 2) := by
    funext u
    by_cases hu : u = i <;> simp [Pi.single_apply, hu, smul_eq_mul]
  rw [hs, map_smul, smul_eq_mul]

def transvectionDifference {i j : ι} (hij : i ≠ j) :
    PairedModule ι κ →ₗ[ZMod 2] PairedModule ι κ :=
  (pairedLinearEquiv (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2))).toLinearMap -
    LinearMap.id

@[simp] lemma transvectionDifference_natural {i j : ι} (hij : i ≠ j)
    (v : PairedModule ι κ) (a : κ) :
    (transvectionDifference hij v).1 a = Pi.single i (v.1 a j) := by
  change (pairedLinearEquiv (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2)) v).1 a -
    v.1 a = _
  rw [paired_transvection_natural, add_sub_cancel_left]

@[simp] lemma transvectionDifference_dual {i j : ι} (hij : i ≠ j)
    (v : PairedModule ι κ) (a : κ) (x : ι → ZMod 2) :
    (transvectionDifference hij v).2 a x = x j * v.2 a (Pi.single i 1) := by
  change (pairedLinearEquiv (Matrix.SpecialLinearGroup.transvection hij (1 : ZMod 2)) v).2 a x -
    v.2 a x = _
  rw [paired_transvection_dual, add_sub_cancel_left]

lemma two_differences_natural {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (v : PairedModule ι κ) (a : κ) :
    (transvectionDifference hij (transvectionDifference hjk v)).1 a =
      Pi.single i (v.1 a k) := by
  simp

lemma two_differences_dual_zero {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (v : PairedModule ι κ) :
    (transvectionDifference hij (transvectionDifference hjk v)).2 = 0 := by
  funext a
  apply LinearMap.ext
  intro x
  simp [Pi.single_apply, hik.symm]

lemma reversed_differences_natural_zero {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (v : PairedModule ι κ) :
    (transvectionDifference hjk (transvectionDifference hij v)).1 = 0 := by
  funext a u
  simp [Pi.single_apply, hik.symm]

lemma reversed_differences_dual {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (v : PairedModule ι κ) (a : κ) (x : ι → ZMod 2) :
    (transvectionDifference hjk (transvectionDifference hij v)).2 a x =
      x k * v.2 a (Pi.single i 1) := by
  simp

lemma transvectionDifference_mem {i j : ι} (hij : i ≠ j)
    (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    {v : PairedModule ι κ} (hv : v ∈ W) : transvectionDifference hij v ∈ W := by
  exact W.sub_mem (hW _ _ hv) hv

lemma two_differences_mem {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    {v : PairedModule ι κ} (hv : v ∈ W) :
    transvectionDifference hij (transvectionDifference hjk v) ∈ W :=
  transvectionDifference_mem hij W hW (transvectionDifference_mem hjk W hW hv)

def pairedBilinear {γ : Type*} [Fintype κ] (M : γ → Matrix κ κ (ZMod 2)) :
    PairedModule ι κ →ₗ[ZMod 2] PairedModule ι κ →ₗ[ZMod 2] (γ → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2)
    (fun v w e => ∑ a, ∑ b, M e a b * w.2 a (v.1 b))
    (by
      intro v v' w
      funext e
      simp [map_add, mul_add, Finset.sum_add_distrib])
    (by
      intro c v w
      funext e
      simp [map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])
    (by
      intro v w w'
      funext e
      simp [LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c v w
      funext e
      simp [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])

lemma pairedBilinear_invariant {γ : Type*} [Fintype κ] (M : γ → Matrix κ κ (ZMod 2))
    (g : Matrix.SpecialLinearGroup ι (ZMod 2)) (v w : PairedModule ι κ) :
    pairedBilinear M (pairedLinearEquiv g v) (pairedLinearEquiv g w) =
      pairedBilinear M v w := by
  funext e
  simp [pairedBilinear]

def naturalRow (i : ι) : (κ → ZMod 2) →ₗ[ZMod 2] PairedModule ι κ where
  toFun r := (fun a => Pi.single i (r a), 0)
  map_add' r s := by
    apply Prod.ext
    · funext a u
      by_cases hu : u = i <;> simp [Pi.single_apply, hu]
    · simp
  map_smul' c r := by
    apply Prod.ext
    · funext a u
      by_cases hu : u = i <;> simp [Pi.single_apply, hu, smul_eq_mul]
    · simp

def dualRow (i : ι) : (κ → ZMod 2) →ₗ[ZMod 2] PairedModule ι κ where
  toFun r := (0, fun a => r a • (LinearMap.proj i : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2))
  map_add' r s := by
    apply Prod.ext
    · simp
    · funext a
      simp [add_smul]
  map_smul' c r := by
    apply Prod.ext
    · simp
    · funext a
      simp [smul_smul]

@[simp] lemma naturalRow_natural (i : ι) (r : κ → ZMod 2) (a : κ) :
    (naturalRow i r).1 a = Pi.single i (r a) := rfl
@[simp] lemma naturalRow_dual (i : ι) (r : κ → ZMod 2) : (naturalRow i r).2 = 0 := rfl
@[simp] lemma dualRow_natural (i : ι) (r : κ → ZMod 2) : (dualRow i r).1 = 0 := rfl
@[simp] lemma dualRow_dual (i : ι) (r : κ → ZMod 2) (a : κ) (x : ι → ZMod 2) :
    (dualRow i r).2 a x = r a * x i := rfl

lemma extract_natural_offdiag {i k : ι} (hik : i ≠ k) (hcard : 3 ≤ Fintype.card ι)
    (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    {v : PairedModule ι κ} (hv : v ∈ W) : naturalRow i (fun a => v.1 a k) ∈ W := by
  classical
  have hsmall : ({i,k} : Finset ι).card < (Finset.univ : Finset ι).card := by
    have hle : ({i,k} : Finset ι).card ≤ 2 := by simp [hik]
    simp only [Finset.card_univ]
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hjpair : j ≠ i ∧ j ≠ k := by simpa using hj
  have hji : j ≠ i := hjpair.1
  have hjk : j ≠ k := hjpair.2
  have heq : transvectionDifference hji.symm (transvectionDifference hjk v) =
      naturalRow i (fun a => v.1 a k) := by
    apply Prod.ext
    · funext a
      exact two_differences_natural hji.symm hjk v a
    · exact two_differences_dual_zero hji.symm hjk hik v
  rw [← heq]
  exact two_differences_mem hji.symm hjk W hW hv

lemma extract_natural [Nontrivial ι] (i k : ι) (hcard : 3 ≤ Fintype.card ι)
    (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    {v : PairedModule ι κ} (hv : v ∈ W) : naturalRow i (fun a => v.1 a k) ∈ W := by
  by_cases hik : i ≠ k
  · exact extract_natural_offdiag hik hcard W hW hv
  · have hik : i = k := not_ne_iff.mp hik
    obtain ⟨j, hji⟩ := exists_ne i
    have hrow := extract_natural_offdiag hji hcard W hW hv
    have hdiff := transvectionDifference_mem hji.symm W hW hrow
    have heq : transvectionDifference hji.symm (naturalRow j (fun a => v.1 a i)) =
        naturalRow i (fun a => v.1 a i) := by
      apply Prod.ext
      · funext a
        simp
      · funext a
        apply LinearMap.ext
        intro x
        simp
    subst k
    simpa [heq] using hdiff

lemma extract_dual_offdiag {i k : ι} (hik : i ≠ k) (hcard : 3 ≤ Fintype.card ι)
    (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    {v : PairedModule ι κ} (hv : v ∈ W) :
    dualRow i (fun a => v.2 a (Pi.single k 1)) ∈ W := by
  classical
  have hsmall : ({k,i} : Finset ι).card < (Finset.univ : Finset ι).card := by
    have hle : ({k,i} : Finset ι).card ≤ 2 := by simp [hik.symm]
    simp only [Finset.card_univ]
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hjpair : j ≠ k ∧ j ≠ i := by simpa using hj
  have hjk : j ≠ k := hjpair.1
  have hji : j ≠ i := hjpair.2
  have heq : transvectionDifference hji (transvectionDifference hjk.symm v) =
      dualRow i (fun a => v.2 a (Pi.single k 1)) := by
    apply Prod.ext
    · exact reversed_differences_natural_zero hjk.symm hji hik.symm v
    · funext a
      apply LinearMap.ext
      intro x
      simpa [mul_comm] using reversed_differences_dual hjk.symm hji v a x
  rw [← heq]
  exact transvectionDifference_mem hji W hW (transvectionDifference_mem hjk.symm W hW hv)

lemma extract_dual [Nontrivial ι] (i k : ι) (hcard : 3 ≤ Fintype.card ι)
    (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    {v : PairedModule ι κ} (hv : v ∈ W) :
    dualRow i (fun a => v.2 a (Pi.single k 1)) ∈ W := by
  by_cases hik : i ≠ k
  · exact extract_dual_offdiag hik hcard W hW hv
  · have hik : i = k := not_ne_iff.mp hik
    obtain ⟨j, hji⟩ := exists_ne i
    have hrow := extract_dual_offdiag hji hcard W hW hv
    have hdiff := transvectionDifference_mem hji W hW hrow
    have heq : transvectionDifference hji (dualRow j (fun a => v.2 a (Pi.single i 1))) =
        dualRow i (fun a => v.2 a (Pi.single i 1)) := by
      apply Prod.ext
      · funext a u
        simp
      · funext a
        apply LinearMap.ext
        intro x
        simp [mul_comm]
    subst k
    simpa [heq] using hdiff

lemma dual_evaluation_sum (w : Module.Dual (ZMod 2) (ι → ZMod 2)) (x : ι → ZMod 2) :
    w x = ∑ k, x k * w (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum, map_smul, smul_eq_mul]

lemma pairedModule_row_decomposition (v : PairedModule ι κ) :
    (∑ k, naturalRow k (fun a => v.1 a k)) +
      (∑ k, dualRow k (fun a => v.2 a (Pi.single k 1))) = v := by
  apply Prod.ext
  · funext a u
    simp [Finset.sum_apply, naturalRow, dualRow, Pi.single_apply, Prod.fst_sum]
  · funext a
    apply LinearMap.ext
    intro x
    simpa [naturalRow, dualRow, Finset.sum_apply, mul_comm, Prod.snd_sum] using
      (dual_evaluation_sum (v.2 a) x).symm

def naturalMultiplicity (W : Submodule (ZMod 2) (PairedModule ι κ)) (i : ι) :=
  W.comap (naturalRow i)

def dualMultiplicity (W : Submodule (ZMod 2) (PairedModule ι κ)) (i : ι) :=
  W.comap (dualRow i)

theorem stable_submodule_classification [Nontrivial ι] (i₀ : ι)
    (hcard : 3 ≤ Fintype.card ι) (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    (v : PairedModule ι κ) :
    v ∈ W ↔
      (∀ k, (fun a => v.1 a k) ∈ naturalMultiplicity W i₀) ∧
      (∀ k, (fun a => v.2 a (Pi.single k 1)) ∈ dualMultiplicity W i₀) := by
  constructor
  · intro hv
    constructor
    · intro k
      exact extract_natural i₀ k hcard W hW hv
    · intro k
      exact extract_dual i₀ k hcard W hW hv
  · rintro ⟨hx, hw⟩
    rw [← pairedModule_row_decomposition v]
    apply W.add_mem
    · apply W.sum_mem
      intro k _
      have h := extract_natural k i₀ hcard W hW (hx k)
      simpa using h
    · apply W.sum_mem
      intro k _
      have h := extract_dual k i₀ hcard W hW (hw k)
      simpa using h

def pairedSubmodule (R R' : Submodule (ZMod 2) (κ → ZMod 2)) :
    Submodule (ZMod 2) (PairedModule ι κ)  := {
  carrier := {v | (∀ k, (fun a => v.1 a k) ∈ R) ∧
      (∀ k, (fun a => v.2 a (Pi.single k 1)) ∈ R')}
  zero_mem' := by
    constructor
    · intro k
      exact R.zero_mem
    · intro k
      exact R'.zero_mem, add_mem' {v w} hv hw := by
    constructor
    · intro k
      exact R.add_mem (hv.1 k) (hw.1 k)
    · intro k
      exact R'.add_mem (hv.2 k) (hw.2 k)
  smul_mem' c v hv := by
    constructor
    · intro k
      exact R.smul_mem c (hv.1 k)
    · intro k
      exact R'.smul_mem c (hv.2 k)

  }

theorem pairedSubmodule_stable (R R' : Submodule (ZMod 2) (κ → ZMod 2))
    (g : Matrix.SpecialLinearGroup ι (ZMod 2)) (v : PairedModule ι κ)
    (hv : v ∈ pairedSubmodule R R') : pairedLinearEquiv g v ∈ pairedSubmodule R R' := by
  rcases hv with ⟨hx, hw⟩
  constructor
  · intro i
    have hsum : (∑ j, (g : Matrix ι ι (ZMod 2)) i j • (fun a => v.1 a j)) ∈ R := by
      apply R.sum_mem
      intro j _
      exact R.smul_mem _ (hx j)
    convert hsum using 1
    funext a
    change (g.toLin' (v.1 a)) i = _
    simp [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_apply, smul_eq_mul]
  · intro i
    let x : ι → ZMod 2 := g.toLin'.symm (Pi.single i 1)
    have hsum : (∑ j, x j • (fun a => v.2 a (Pi.single j 1))) ∈ R' := by
      apply R'.sum_mem
      intro j _
      exact R'.smul_mem _ (hw j)
    convert hsum using 1
    funext a
    simpa only [pairedLinearEquiv_dual, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      dual_evaluation_sum (v.2 a) x

theorem stable_submodule_eq_pairedSubmodule [Nontrivial ι] (i₀ : ι)
    (hcard : 3 ≤ Fintype.card ι) (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W) :
    W = pairedSubmodule (naturalMultiplicity W i₀) (dualMultiplicity W i₀) := by
  ext v
  exact stable_submodule_classification i₀ hcard W hW v

@[simp] lemma naturalMultiplicity_pairedSubmodule (i₀ : ι)
    (R R' : Submodule (ZMod 2) (κ → ZMod 2)) :
    naturalMultiplicity (pairedSubmodule R R') i₀ = R := by
  ext r
  change naturalRow i₀ r ∈ pairedSubmodule R R' ↔ r ∈ R
  constructor
  · intro h
    simpa using h.1 i₀
  · intro hr
    constructor
    · intro k
      by_cases hk : k = i₀
      · simpa [hk] using hr
      · change (fun a => (Pi.single i₀ (r a) : ι → ZMod 2) k) ∈ R
        have heq : (fun a : κ => (Pi.single i₀ (r a) : ι → ZMod 2) k) = (0 : κ → ZMod 2) := by
          funext a
          simp only [Pi.single_apply, if_neg hk]
          rfl
        rw [heq]
        exact R.zero_mem
    · intro k
      exact R'.zero_mem

@[simp] lemma dualMultiplicity_pairedSubmodule (i₀ : ι)
    (R R' : Submodule (ZMod 2) (κ → ZMod 2)) :
    dualMultiplicity (pairedSubmodule R R') i₀ = R' := by
  ext r
  change dualRow i₀ r ∈ pairedSubmodule R R' ↔ r ∈ R'
  constructor
  · intro h
    simpa using h.2 i₀
  · intro hr
    constructor
    · intro k
      exact R.zero_mem
    · intro k
      by_cases hk : k = i₀
      · simpa [hk] using hr
      · change (fun a => r a * (Pi.single k (1 : ZMod 2) : ι → ZMod 2) i₀) ∈ R'
        have heq : (fun a : κ => r a * (Pi.single k (1 : ZMod 2) : ι → ZMod 2) i₀) = (0 : κ → ZMod 2) := by
          funext a
          simp [Pi.single_apply, hk, Ne.symm hk]
        rw [heq]
        exact R'.zero_mem

theorem paired_no_fixed_quotient [Nontrivial ι] (i₀ : ι)
    (hcard : 3 ≤ Fintype.card ι) (W : Submodule (ZMod 2) (PairedModule ι κ))
    (hW : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W)
    (v : PairedModule ι κ)
    (hv : ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), pairedLinearEquiv g v - v ∈ W) :
    v ∈ W := by
  apply (stable_submodule_classification i₀ hcard W hW v).mpr
  constructor
  · intro k
    obtain ⟨j, hjk⟩ := exists_ne k
    have hd : transvectionDifference hjk v ∈ W := hv _
    have hr := ((stable_submodule_classification i₀ hcard W hW
      (transvectionDifference hjk v)).mp hd).1 j
    simpa using hr
  · intro k
    obtain ⟨j, hjk⟩ := exists_ne k
    have hd : transvectionDifference hjk.symm v ∈ W := hv _
    have hr := ((stable_submodule_classification i₀ hcard W hW
      (transvectionDifference hjk.symm v)).mp hd).2 j
    simpa using hr

end SelectionLeinster
