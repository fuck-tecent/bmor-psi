import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Conjectures.QuantumProblems.SicAllDimensions.P055
import Conjectures.QuantumProblems.SicAllDimensions.P058

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC.Representation
variable {k G ι : Type*} [CommRing k] [Group G] [Fintype G]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
private def quotientPiEquiv {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (p : ∀ i, Submodule k (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ p) ≃ₗ[k] (∀ i, M i ⧸ p i) := by
  let f := Submodule.quotientPiLift p (fun i => (p i).mkQ) (fun i => by simp)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        apply (Submodule.Quotient.eq (Submodule.pi Set.univ p)).2
        apply (Submodule.mem_pi).2
        intro i _
        exact (Submodule.Quotient.eq (p i)).1 (congrFun h i)
  · intro y
    choose x hx using (fun i => (p i).mkQ_surjective (y i))
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    ext i
    exact hx i
private def submodulePiEquiv {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (P : Submodule k (∀ i, M i))
    (p : ∀ i, Submodule k (M i))
    (hP : ∀ x, x ∈ P ↔ ∀ i, x i ∈ p i) : P ≃ₗ[k] (∀ i, p i) where
  toFun x i := ⟨x.1 i, (hP x.1).1 x.2 i⟩
  invFun x := ⟨fun i => (x i).1, (hP _).2 fun i => (x i).2⟩
  left_inv x := by ext i; rfl
  right_inv x := by ext i; rfl
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
private def submoduleQuotientPiEquiv {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] (P : Submodule k (∀ i, M i))
    (p : ∀ i, Submodule k (M i)) (e : P ≃ₗ[k] ∀ i, p i)
    (Q : Submodule k P) (q : ∀ i, Submodule k (p i))
    (hQ : ∀ x : P, x ∈ Q ↔ ∀ i, e x i ∈ q i) :
    (P ⧸ Q) ≃ₗ[k] (∀ i, p i ⧸ q i) := by
  have he : Q.map (e : P →ₗ[k] ∀ i, p i) = Submodule.pi Set.univ q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Submodule.mem_pi).2 fun i _ => (hQ y).1 hy i
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      apply (hQ _).2
      intro i
      simpa using (Submodule.mem_pi).1 hx i (Set.mem_univ i)
  exact (Submodule.Quotient.equiv Q (Submodule.pi Set.univ q) e he).trans
    (quotientPiEquiv q)
@[simp] theorem norm_pi_apply (ρ : ∀ i, Representation k G (V i))
    (x : ∀ i, V i) (i : ι) : ((pi ρ).norm x) i = (ρ i).norm (x i) := by
  simp [Representation.norm, pi_apply]
omit [Fintype G] in
private theorem mem_invariants_pi_iff (ρ : ∀ i, Representation k G (V i))
    (x : ∀ i, V i) :
    x ∈ (pi ρ).invariants ↔ ∀ i, x i ∈ (ρ i).invariants := by
  constructor
  · intro hx i
    apply ((ρ i).mem_invariants (x i)).2
    intro g
    exact congrFun (((pi ρ).mem_invariants x).1 hx g) i
  · intro hx
    apply ((pi ρ).mem_invariants x).2
    intro g
    funext i
    exact ((ρ i).mem_invariants (x i)).1 (hx i) g
private theorem mem_ker_norm_pi_iff (ρ : ∀ i, Representation k G (V i))
    (x : ∀ i, V i) :
    x ∈ LinearMap.ker (pi ρ).norm ↔ ∀ i, x i ∈ LinearMap.ker (ρ i).norm := by
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, norm_pi_apply]
private theorem mem_range_norm_pi_iff (ρ : ∀ i, Representation k G (V i))
    (x : ∀ i, V i) :
    x ∈ LinearMap.range (pi ρ).norm ↔ ∀ i, x i ∈ LinearMap.range (ρ i).norm := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, by simp⟩
  · intro hx
    choose y hy using hx
    refine ⟨y, ?_⟩
    funext i
    simpa using hy i
omit [Fintype G] in
private theorem mem_coinvariantsKer_pi_iff [Finite G]
    (ρ : ∀ i, Representation k G (V i))
    (x : ∀ i, V i) :
    x ∈ Representation.Coinvariants.ker (pi ρ) ↔
      ∀ i, x i ∈ Representation.Coinvariants.ker (ρ i) := by
  have : Fintype G := Fintype.ofFinite G
  constructor
  · intro hx i
    obtain ⟨y, hy⟩ := (mem_coinvariantsKer_iff_exists_sum (pi ρ) x).1 hx
    apply (mem_coinvariantsKer_iff_exists_sum (ρ i) (x i)).2
    refine ⟨fun g => y g i, ?_⟩
    simpa [pi_apply] using congrFun hy i
  · intro hx
    have h : ∀ i, ∃ y : G → V i, ∑ g, (ρ i g (y g) - y g) = x i :=
      fun i => (mem_coinvariantsKer_iff_exists_sum (ρ i) (x i)).1 (hx i)
    choose y hy using h
    apply (mem_coinvariantsKer_iff_exists_sum (pi ρ) x).2
    refine ⟨fun g i => y i g, ?_⟩
    funext i
    simpa [pi_apply] using hy i
def tateZeroPiEquiv (ρ : ∀ i, Representation k G (V i)) :
    TateZero (pi ρ) ≃ₗ[k] (∀ i, TateZero (ρ i)) := by
  let e := submodulePiEquiv ((pi ρ).invariants) (fun i => (ρ i).invariants)
    (mem_invariants_pi_iff ρ)
  refine submoduleQuotientPiEquiv _ _ e _ _ ?_
  intro x
  change (x : ∀ i, V i) ∈ LinearMap.range (pi ρ).norm ↔
    ∀ i, (x : ∀ i, V i) i ∈ LinearMap.range (ρ i).norm
  exact mem_range_norm_pi_iff ρ x.1
def tateNegOnePiEquiv (ρ : ∀ i, Representation k G (V i)) :
    TateNegOne (pi ρ) ≃ₗ[k] (∀ i, TateNegOne (ρ i)) := by
  let e := submodulePiEquiv (LinearMap.ker (pi ρ).norm)
    (fun i => LinearMap.ker (ρ i).norm) (mem_ker_norm_pi_iff ρ)
  refine submoduleQuotientPiEquiv _ _ e _ _ ?_
  intro x
  change (x : ∀ i, V i) ∈ Representation.Coinvariants.ker (pi ρ) ↔
    ∀ i, (x : ∀ i, V i) i ∈ Representation.Coinvariants.ker (ρ i)
  exact mem_coinvariantsKer_pi_iff ρ x.1
private def piSubtypeEquivOfSubsingleton {M : ι → Type*} [∀ i, Inhabited (M i)]
    (s : Finset ι) (h : ∀ i, i ∉ s → Subsingleton (M i)) :
    (∀ i, M i) ≃ (∀ i : s, M i) := by
  classical
  let f : (∀ i, M i) → (∀ i : s, M i) := fun x i => x i
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    funext i
    by_cases hi : i ∈ s
    · exact congrFun hxy ⟨i, hi⟩
    · exact @Subsingleton.elim _ (h i hi) (x i) (y i)
  · intro y
    refine ⟨(fun i => if hi : i ∈ s then y ⟨i, hi⟩ else default), ?_⟩
    funext i
    simp [f, i.2]
private theorem card_pi_of_subsingleton_outside {M : ι → Type*} [∀ i, Inhabited (M i)]
    (s : Finset ι) (h : ∀ i, i ∉ s → Subsingleton (M i)) :
    Nat.card (∀ i, M i) = ∏ i ∈ s, Nat.card (M i) := by
  classical
  rw [Nat.card_congr (piSubtypeEquivOfSubsingleton s h), Nat.card_pi]
  exact (Finset.prod_subtype s (fun _ => Iff.rfl) (fun i => Nat.card (M i))).symm
theorem herbrandQuotient_pi_of_subsingleton_outside
    (ρ : ∀ i, Representation k G (V i)) (s : Finset ι)
    (hZero : ∀ i, i ∉ s → Subsingleton (TateZero (ρ i)))
    (hNegOne : ∀ i, i ∉ s → Subsingleton (TateNegOne (ρ i))) :
    herbrandQuotient (pi ρ) = ∏ i ∈ s, herbrandQuotient (ρ i) := by
  unfold herbrandQuotient
  rw [Nat.card_congr (tateZeroPiEquiv ρ).toEquiv,
    Nat.card_congr (tateNegOnePiEquiv ρ).toEquiv,
    card_pi_of_subsingleton_outside s hZero,
    card_pi_of_subsingleton_outside s hNegOne]
  simp only [Nat.cast_prod, ← Finset.prod_div_distrib]
theorem herbrandQuotient_pi [Fintype ι]
    (ρ : ∀ i, Representation k G (V i)) :
    herbrandQuotient (pi ρ) = ∏ i, herbrandQuotient (ρ i) := by
  simpa using (herbrandQuotient_pi_of_subsingleton_outside ρ Finset.univ
    (by simp) (by simp))
universe u v
section BinaryProducts
variable {C : Type u} {D : Type v} [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D]
@[simp] theorem norm_prod_apply (ρ : Representation k G C)
    (σ : Representation k G D) (x : C × D) :
    (ρ.prod σ).norm x = (ρ.norm x.1, σ.norm x.2) := by
  apply Prod.ext
  · simp [Representation.norm, Representation.prod_apply_apply,
      Prod.fst_sum]
  · simp [Representation.norm, Representation.prod_apply_apply,
      Prod.snd_sum]
private theorem norm_prod (ρ : Representation k G C)
    (σ : Representation k G D) :
    (ρ.prod σ).norm = ρ.norm.prodMap σ.norm := by
  apply LinearMap.ext
  intro x
  exact norm_prod_apply ρ σ x
omit [Fintype G] in
private theorem invariants_prod (ρ : Representation k G C)
    (σ : Representation k G D) :
    (ρ.prod σ).invariants = ρ.invariants.prod σ.invariants := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_prod, Representation.mem_invariants]
  constructor
  · intro h
    constructor
    · intro g
      exact congrArg Prod.fst (h g)
    · intro g
      exact congrArg Prod.snd (h g)
  · rintro ⟨hx, hy⟩ g
    exact Prod.ext (hx g) (hy g)
private theorem range_norm_prod (ρ : Representation k G C)
    (σ : Representation k G D) :
    LinearMap.range (ρ.prod σ).norm =
      (LinearMap.range ρ.norm).prod (LinearMap.range σ.norm) := by
  rw [norm_prod, LinearMap.range_prodMap]
private theorem ker_norm_prod (ρ : Representation k G C)
    (σ : Representation k G D) :
    LinearMap.ker (ρ.prod σ).norm =
      (LinearMap.ker ρ.norm).prod (LinearMap.ker σ.norm) := by
  rw [norm_prod, LinearMap.ker_prodMap]
omit [Fintype G] in
private theorem coinvariantsKer_prod [Finite G] (ρ : Representation k G C)
    (σ : Representation k G D) :
    Representation.Coinvariants.ker (ρ.prod σ) =
      (Representation.Coinvariants.ker ρ).prod
        (Representation.Coinvariants.ker σ) := by
  have : Fintype G := Fintype.ofFinite G
  ext ⟨x, y⟩
  simp only [Submodule.mem_prod]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (mem_coinvariantsKer_iff_exists_sum (ρ.prod σ) (x, y)).1 h
    constructor
    · apply (mem_coinvariantsKer_iff_exists_sum ρ x).2
      refine ⟨fun g => (z g).1, ?_⟩
      simpa [Representation.prod_apply_apply, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_sub_distrib] using congrArg Prod.fst hz
    · apply (mem_coinvariantsKer_iff_exists_sum σ y).2
      refine ⟨fun g => (z g).2, ?_⟩
      simpa [Representation.prod_apply_apply, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_sub_distrib] using congrArg Prod.snd hz
  · rintro ⟨hx, hy⟩
    obtain ⟨a, ha⟩ := (mem_coinvariantsKer_iff_exists_sum ρ x).1 hx
    obtain ⟨b, hb⟩ := (mem_coinvariantsKer_iff_exists_sum σ y).1 hy
    apply (mem_coinvariantsKer_iff_exists_sum (ρ.prod σ) (x, y)).2
    refine ⟨fun g => (a g, b g), ?_⟩
    apply Prod.ext
    · simpa [Representation.prod_apply_apply, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_sub_distrib] using ha
    · simpa [Representation.prod_apply_apply, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_sub_distrib] using hb
private def quotientProdEquiv {M : Type*} {N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (p : Submodule k M) (q : Submodule k N) :
    ((M × N) ⧸ p.prod q) ≃ₗ[k] (M ⧸ p) × (N ⧸ q) := by
  let f := p.mkQ.prodMap q.mkQ
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := p.mkQ_surjective x
    obtain ⟨b, rfl⟩ := q.mkQ_surjective y
    exact ⟨(a, b), rfl⟩
  have hker : LinearMap.ker f = p.prod q := by simp [f]
  exact (Submodule.Quotient.equiv (p.prod q) (LinearMap.ker f)
    (LinearEquiv.refl k _) (by simp [hker])).trans
      (f.quotKerEquivOfSurjective hf)
private def submoduleQuotientProdEquiv {M : Type*} {N : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N]
    (P : Submodule k (M × N)) (p : Submodule k M) (q : Submodule k N)
    (e : P ≃ₗ[k] p × q) (Q : Submodule k P)
    (r : Submodule k p) (s : Submodule k q)
    (hQ : ∀ x : P, x ∈ Q ↔ e x ∈ r.prod s) :
    (P ⧸ Q) ≃ₗ[k] (p ⧸ r) × (q ⧸ s) := by
  have he : Q.map (e : P →ₗ[k] p × q) = r.prod s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hQ y).1 hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      exact (hQ _).2 (by simpa using hx)
  exact (Submodule.Quotient.equiv Q (r.prod s) e he).trans
    (quotientProdEquiv r s)
end BinaryProducts
def tateZeroProdEquiv {C : Type u} {D : Type v}
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (ρ : Representation k G C)
    (σ : Representation k G D) :
    TateZero (ρ.prod σ) ≃ₗ[k] TateZero ρ × TateZero σ := by
  let e := (LinearEquiv.ofEq (ρ.prod σ).invariants
    (ρ.invariants.prod σ.invariants) (invariants_prod ρ σ)).trans
      (Submodule.prodEquiv ρ.invariants σ.invariants)
  refine submoduleQuotientProdEquiv _ _ _ e _ _ _ ?_
  intro x
  change (x : C × D) ∈ LinearMap.range (ρ.prod σ).norm ↔
    ((e x).1 : C) ∈ LinearMap.range ρ.norm ∧
      ((e x).2 : D) ∈ LinearMap.range σ.norm
  rw [range_norm_prod]
  rfl
def tateNegOneProdEquiv {C : Type u} {D : Type v}
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (ρ : Representation k G C)
    (σ : Representation k G D) :
    TateNegOne (ρ.prod σ) ≃ₗ[k] TateNegOne ρ × TateNegOne σ := by
  let e := (LinearEquiv.ofEq (LinearMap.ker (ρ.prod σ).norm)
    ((LinearMap.ker ρ.norm).prod (LinearMap.ker σ.norm)) (ker_norm_prod ρ σ)).trans
      (Submodule.prodEquiv (LinearMap.ker ρ.norm) (LinearMap.ker σ.norm))
  refine submoduleQuotientProdEquiv _ _ _ e _ _ _ ?_
  intro x
  change (x : C × D) ∈ Representation.Coinvariants.ker (ρ.prod σ) ↔
    ((e x).1 : C) ∈ Representation.Coinvariants.ker ρ ∧
      ((e x).2 : D) ∈ Representation.Coinvariants.ker σ
  rw [coinvariantsKer_prod]
  rfl
theorem herbrandQuotient_prod {C : Type u} {D : Type v}
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (ρ : Representation k G C)
    (σ : Representation k G D) :
    herbrandQuotient (ρ.prod σ) = herbrandQuotient ρ * herbrandQuotient σ := by
  unfold herbrandQuotient
  rw [Nat.card_congr (tateZeroProdEquiv ρ σ).toEquiv,
    Nat.card_congr (tateNegOneProdEquiv ρ σ).toEquiv, Nat.card_prod, Nat.card_prod]
  push_cast
  exact mul_div_mul_comm _ _ _ _
end SIC.Representation
end
end

section
noncomputable section
namespace SIC.Representation
variable {k G X : Type*} [CommRing k] [Group G] [MulAction G X]
def permutationFamily : PermutedFamily k G X (fun _ => k) where
  map := fun _ _ _ _ => LinearEquiv.refl k k
  map_one := by intro; rfl
  map_mul := by intros; rfl
@[simp] theorem permutationFamily_map (g : G) (x y : X) (h : g • x = y) (a : k) :
    (permutationFamily (k := k) (G := G) (X := X)).map g x y h a = a := rfl
def permutation : Representation k G (X → k) :=
  (permutationFamily (k := k) (G := G) (X := X)).sections
@[simp] theorem permutation_apply (g : G) (f : X → k) (x : X) :
    permutation (k := k) (G := G) (X := X) g f x = f (g⁻¹ • x) := by
  simp [permutation, PermutedFamily.sections_apply]
theorem herbrandQuotient_permutation [Fintype G]
    (x : X) (htrans : ∀ y, ∃ g : G, g • x = y) :
    herbrandQuotient (permutation (k := ℤ) (G := G) (X := X)) =
      Nat.card (MulAction.stabilizer G x) := by
  let S := MulAction.stabilizer G x
  let _ : Fintype S := Fintype.ofFinite S
  calc
    herbrandQuotient (permutation (k := ℤ) (G := G) (X := X)) =
        herbrandQuotient (Representation.trivial ℤ S ℤ) :=
      (permutationFamily (k := ℤ) (G := G) (X := X)).herbrandQuotient_sections
        x htrans (Representation.trivial ℤ S ℤ) (MulEquiv.refl S) (by rfl)
    _ = Nat.card S := by
      rw [herbrandQuotient_trivial, Nat.card_eq_fintype_card]
private abbrev fiberAction {B : Type*} (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x) (b : B) :
    MulAction G {x : X // p x = b} where
  smul g x := ⟨g • x.1, (hp g x.1).trans x.2⟩
  one_smul x := by apply Subtype.ext; exact one_smul G x.1
  mul_smul g h x := by apply Subtype.ext; exact mul_smul g h x.1
def fiberPermutation {B : Type*} (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x) (b : B) :
    Representation k G ({x : X // p x = b} → k) := by
  letI : MulAction G {x : X // p x = b} := fiberAction p hp b
  exact permutation (k := k) (G := G) (X := {x : X // p x = b})
@[simp] theorem fiberPermutation_apply {B : Type*} (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x) (b : B)
    (g : G) (f : {x : X // p x = b} → k) (y : {x : X // p x = b}) :
    fiberPermutation (k := k) p hp b g f y =
      f ⟨g⁻¹ • y.1, (hp g⁻¹ y.1).trans y.2⟩ := by
  simp only [fiberPermutation, permutation_apply]
  congr 1
def permutationGroupedEquiv {B : Type*} (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x) :
    (permutation (k := k) (G := G) (X := X)).Equiv
      (pi (fun b => fiberPermutation (k := k) p hp b)) := by
  let L : (X → k) ≃ₗ[k] (∀ b, {x : X // p x = b} → k) :=
    (LinearEquiv.piCongrLeft' k (fun _ : X => k) (Equiv.sigmaFiberEquiv p).symm).trans
      (LinearEquiv.piCurry k (fun _ _ => k))
  refine Representation.Equiv.mk L ?_
  intro g
  ext f b y
  simp only [LinearMap.comp_apply, pi_apply, fiberPermutation_apply]
  rfl
private theorem fiber_stabilizer {B : Type*} (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x) (b : B)
    (y : {x : X // p x = b}) :
    @MulAction.stabilizer G {x : X // p x = b} _ (fiberAction p hp b) y =
      MulAction.stabilizer G y.1 := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h
theorem herbrandQuotient_permutation_grouped [Fintype G]
    {B : Type*} [Fintype B] (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x)
    (x₀ : ∀ b, {x : X // p x = b})
    (htrans : ∀ b (y : X), p y = b → ∃ g : G, g • (x₀ b).1 = y) :
    herbrandQuotient (permutation (k := ℤ) (G := G) (X := X)) =
      ∏ b, (Nat.card (MulAction.stabilizer G (x₀ b).1) : ℚ) := by
  calc
    _ = herbrandQuotient (pi (fun b => fiberPermutation (k := ℤ) p hp b)) :=
      herbrandQuotient_equiv (permutationGroupedEquiv (k := ℤ) p hp)
    _ = ∏ b, herbrandQuotient (fiberPermutation (k := ℤ) p hp b) :=
      herbrandQuotient_pi _
    _ = ∏ b, (Nat.card (MulAction.stabilizer G (x₀ b).1) : ℚ) := by
      apply Finset.prod_congr rfl
      intro b _
      let _ : MulAction G {x : X // p x = b} := fiberAction p hp b
      change herbrandQuotient (permutation (k := ℤ) (G := G)
        (X := {x : X // p x = b})) = _
      have ht : ∀ y : {x : X // p x = b}, ∃ g : G, g • (x₀ b) = y := by
        intro y
        obtain ⟨g, hg⟩ := htrans b y.1 y.2
        exact ⟨g, Subtype.ext hg⟩
      rw [herbrandQuotient_permutation (x₀ b) ht,
        fiber_stabilizer p hp b (x₀ b)]
theorem hasHerbrandQuotient_permutation_grouped [Fintype G]
    {B : Type*} [Finite B] (p : X → B)
    (hp : ∀ (g : G) (x : X), p (g • x) = p x)
    (x₀ : ∀ b, {x : X // p x = b})
    (htrans : ∀ b (y : X), p y = b → ∃ g : G, g • (x₀ b).1 = y) :
    HasHerbrandQuotient (permutation (k := ℤ) (G := G) (X := X)) := by
  let _ : Fintype B := Fintype.ofFinite B
  rw [hasHerbrandQuotient_iff_ne_zero,
    herbrandQuotient_permutation_grouped p hp x₀ htrans]
  apply ne_of_gt
  apply Finset.prod_pos
  intro b _
  exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G (x₀ b).1))
end SIC.Representation
end
end

section
noncomputable section
open IsDedekindDomain NumberField NumberField.Units
open scoped NumberField
namespace SIC.IdeleGroup
section
variable {K : Type*} {L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
private abbrev OrdinaryUnits :=
  (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toSubmodule
abbrev ordinaryUnitsRep : Representation ℤ (L ≃ₐ[K] L)
    (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toSubmodule :=
  (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toRepresentation
def ordinaryUnitsEquiv :
    (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toSubmodule ≃ₗ[ℤ]
    Additive ((𝓞 L)ˣ) := by
  change Additive (sUnits (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))) ≃ₗ[ℤ]
    Additive ((𝓞 L)ˣ)
  exact (sUnitsEmptyEquiv (K := K) (L := L)).toAdditive.toIntLinearEquiv
private def fullLog : Additive ((𝓞 L)ˣ) →+ (InfinitePlace L → ℝ) where
  toFun x w := (w.mult : ℝ) * Real.log (w (x.toMul : L))
  map_zero' := by ext w; simp
  map_add' x y := by ext w; simp [Real.log_mul, mul_add]
private def logUnitsLinear : OrdinaryUnits (K := K) (L := L) →ₗ[ℤ]
    (InfinitePlace L → ℝ) :=
  (fullLog (L := L)).toIntLinearMap.comp
    (ordinaryUnitsEquiv (K := K) (L := L)).toLinearMap
omit [NumberField K] in
private theorem logUnitsLinear_apply (x : OrdinaryUnits (K := K) (L := L))
    (w : InfinitePlace L) :
    logUnitsLinear (K := K) (L := L) x w =
      (w.mult : ℝ) * Real.log (w (x.1.toMul : L)) := by
  change (w.mult : ℝ) * Real.log (w
    ((sUnitsEmptyEquiv (K := K) (L := L) ⟨x.1.toMul, x.2⟩ : (𝓞 L)ˣ) : L)) = _
  rw [sUnitsEmptyEquiv_coe]
def logUnits : (ordinaryUnitsRep (K := K) (L := L)).IntertwiningMap
    (SIC.Representation.integral
      (SIC.Representation.permutation (k := ℝ) (G := L ≃ₐ[K] L) (X := InfinitePlace L))) where
  toLinearMap := logUnitsLinear (K := K) (L := L)
  isIntertwining' := by
    intro σ
    ext x w
    simp only [LinearMap.comp_apply, SIC.Representation.integral_apply,
      SIC.Representation.permutation_apply, logUnitsLinear_apply]
    have hsmul : ((ordinaryUnitsRep (K := K) (L := L) σ x).1.toMul : Lˣ) =
        σ • x.1.toMul := by
      exact sUnitsSubrep_smul (∅ : Finset (HeightOneSpectrum (𝓞 K))) σ x
    rw [hsmul, InfinitePlace.mult_smul, InfinitePlace.smul_apply]
    change (w.mult : ℝ) * Real.log (w (σ (x.1.toMul : L))) =
      (w.mult : ℝ) * Real.log (w (σ⁻¹.symm (x.1.toMul : L)))
    rfl
omit [NumberField K] in
theorem logUnits_apply
    (x : (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toSubmodule)
    (w : InfinitePlace L) :
    logUnits (K := K) (L := L) x w =
      (w.mult : ℝ) * Real.log (w (x.1.toMul : L)) := by
  exact logUnitsLinear_apply x w
open NumberField.Units.dirichletUnitTheorem in
private def logCompletionLinear : (logSpace L × ℝ) →ₗ[ℝ] (InfinitePlace L → ℝ) := by
  classical
  exact {
    toFun := fun p w => if h : w = w₀ then p.2 - ∑ v, p.1 v else p.1 ⟨w, h⟩ + p.2
    map_add' := by
      intro p q
      ext w
      by_cases h : w = w₀ <;> simp [h, Finset.sum_add_distrib] <;> ring
    map_smul' := by
      intro c p
      ext w
      by_cases h : w = w₀
      · simp [h, mul_sub, Finset.mul_sum]
      · simp [h, mul_add] }
open NumberField.Units.dirichletUnitTheorem in
private theorem sum_logCompletionLinear (p : logSpace L × ℝ) :
    ∑ w, logCompletionLinear (L := L) p w =
      (Fintype.card (InfinitePlace L) : ℝ) * p.2 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  simp only [logCompletionLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ i : {w : InfinitePlace L // w ≠ w₀},
      if h : (i : InfinitePlace L) = w₀ then p.2 - ∑ v, p.1 v
      else p.1 ⟨i, h⟩ + p.2) = ∑ i, (p.1 i + p.2) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [i.property]
  rw [hsum]
  simp only [dite_eq_left, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc : Fintype.card (InfinitePlace L) =
      1 + Fintype.card {w : InfinitePlace L // w ≠ w₀} := by
    have h := Fintype.sum_eq_add_sum_subtype_ne
      (fun _ : InfinitePlace L => (1 : ℕ)) w₀
    simpa using h
  rw [hc]
  push_cast
  simp only [Finset.card_univ]
  ring
open NumberField.Units.dirichletUnitTheorem in
private def logCompletion : (logSpace L × ℝ) ≃ₗ[ℝ] (InfinitePlace L → ℝ) := by
  classical
  let F := logCompletionLinear (L := L)
  have hc : (Fintype.card (InfinitePlace L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply LinearEquiv.ofBijective F
  constructor
  · intro p q hp
    have hs := congrArg (fun f : InfinitePlace L → ℝ => ∑ w, f w) hp
    change (∑ w, F p w) = ∑ w, F q w at hs
    rw [sum_logCompletionLinear, sum_logCompletionLinear] at hs
    have h2 : p.2 = q.2 := (mul_left_cancel₀ hc) hs
    apply Prod.ext
    · funext w
      have hw := congrFun hp w.1
      change F p w.1 = F q w.1 at hw
      simp only [F, logCompletionLinear, LinearMap.coe_mk, AddHom.coe_mk,
        dite_eq_right w.2] at hw
      simpa [h2] using hw
    · exact h2
  · intro f
    let t : ℝ := (∑ w, f w) / (Fintype.card (InfinitePlace L) : ℝ)
    let p : logSpace L × ℝ := (fun w => f w.1 - t, t)
    have hp : ∀ w : InfinitePlace L, w ≠ w₀ → F p w = f w := by
      intro w hw
      simp [F, logCompletionLinear, p, hw]
    have hs : (∑ w, F p w) = ∑ w, f w := by
      rw [sum_logCompletionLinear]
      exact mul_div_cancel₀ _ hc
    refine ⟨p, funext fun w => ?_⟩
    by_cases hw : w = w₀
    · subst w
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun w => F p w) w₀,
        Fintype.sum_eq_add_sum_subtype_ne f w₀] at hs
      have hsub : (∑ v : {w : InfinitePlace L // w ≠ w₀}, F p v.1) =
          ∑ v : {w : InfinitePlace L // w ≠ w₀}, f v.1 := by
        apply Finset.sum_congr rfl
        intro v _
        exact hp v.1 v.2
      rw [hsub] at hs
      exact add_right_cancel hs
    · exact hp w hw
open NumberField.Units.dirichletUnitTheorem in
private theorem logCompletion_unit (u : (𝓞 L)ˣ) :
    logCompletion (L := L) ((logEmbedding L) (Additive.ofMul u), (0 : ℝ)) =
      fullLog (L := L) (Additive.ofMul u) := by
  classical
  funext w
  change logCompletion (L := L) ((logEmbedding L) (Additive.ofMul u), (0 : ℝ)) w =
    (w.mult : ℝ) * Real.log (w (u : L))
  by_cases hw : w = w₀
  · subst w
    have hs := sum_logEmbedding_component u
    simp only [logCompletion, LinearEquiv.ofBijective_apply, logCompletionLinear,
      LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left]
    rw [hs]
    ring
  · simp [logCompletion, logCompletionLinear, hw, logEmbedding_component]
open NumberField.Units.dirichletUnitTheorem in
private theorem logCompletion_add_const (g : logSpace L) (t : ℝ) (w : InfinitePlace L) :
    logCompletion (L := L) (g, t) w = logCompletion (L := L) (g, 0) w + t := by
  by_cases hw : w = w₀
  · simp [logCompletion, logCompletionLinear, hw]
    ring
  · simp [logCompletion, logCompletionLinear, hw]
private def constIntHom : ℤ →+ (InfinitePlace L → ℝ) where
  toFun n _ := n
  map_zero' := by ext; simp
  map_add' n m := by ext; simp
def augmentedLog : ((ordinaryUnitsRep (K := K) (L := L)).prod
    (Representation.trivial ℤ (L ≃ₐ[K] L) ℤ)).IntertwiningMap
      (SIC.Representation.integral
        (SIC.Representation.permutation (k := ℝ) (G := L ≃ₐ[K] L)
          (X := InfinitePlace L))) where
  toLinearMap := LinearMap.coprod (logUnits (K := K) (L := L)).toLinearMap
    (constIntHom (L := L)).toIntLinearMap
  isIntertwining' := by
    intro σ
    apply LinearMap.ext
    intro p
    funext w
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, SIC.Representation.integral_apply,
      SIC.Representation.permutation_apply, Pi.add_apply]
    change logUnits (K := K) (L := L) (ordinaryUnitsRep σ p.1) w + (p.2 : ℝ) =
      logUnits (K := K) (L := L) p.1 (σ⁻¹ • w) + (p.2 : ℝ)
    congr 1
    have h := Representation.IntertwiningMap.isIntertwining
      (ordinaryUnitsRep (K := K) (L := L))
      (SIC.Representation.integral
        (SIC.Representation.permutation (k := ℝ) (G := L ≃ₐ[K] L)
          (X := InfinitePlace L)))
      (logUnits (K := K) (L := L)) σ p.1
    exact congrFun h w
omit [NumberField K] in
theorem augmentedLog_apply
    (p : (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toSubmodule × ℤ)
    (w : InfinitePlace L) :
    augmentedLog (K := K) (L := L) p w =
      logUnits (K := K) (L := L) p.1 w + (p.2 : ℝ) := rfl
omit [NumberField K] in
private theorem logUnits_eq_fullLog (x : OrdinaryUnits (K := K) (L := L)) :
    logUnits (K := K) (L := L) x =
      fullLog (L := L) (ordinaryUnitsEquiv (K := K) (L := L) x) := by
  funext w
  rw [logUnits_apply]
  change (w.mult : ℝ) * Real.log (w (x.1.toMul : L)) =
    (w.mult : ℝ) * Real.log (w
      ((sUnitsEmptyEquiv (K := K) (L := L) ⟨x.1.toMul, x.2⟩ : (𝓞 L)ˣ) : L))
  rw [sUnitsEmptyEquiv_coe]
omit [NumberField K] in
private theorem logCompletion_augmented
    (p : OrdinaryUnits (K := K) (L := L) × ℤ) :
    logCompletion (L := L)
      ((logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) p.1), (p.2 : ℝ)) =
      augmentedLog (K := K) (L := L) p := by
  funext w
  rw [logCompletion_add_const]
  have h := logCompletion_unit
    (L := L) (ordinaryUnitsEquiv (K := K) (L := L) p.1).toMul
  change logCompletion (L := L)
    ((logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) p.1), (0 : ℝ)) =
      fullLog (L := L) (ordinaryUnitsEquiv (K := K) (L := L) p.1) at h
  rw [congrFun h w, ← logUnits_eq_fullLog, augmentedLog_apply]
private def integerLattice : Submodule ℤ ℝ := ℤ ∙ (1 : ℝ)
private theorem integerLattice_eq_basisSpan : integerLattice =
    Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ)) := by
  simp [integerLattice, Set.range_unique]
private theorem mem_integerLattice (t : ℝ) :
    t ∈ integerLattice ↔ ∃ n : ℤ, (n : ℝ) = t := by
  simp only [integerLattice, Submodule.mem_span_singleton]
  simp
local instance integerLattice_discrete : DiscreteTopology integerLattice := by
  rw [integerLattice_eq_basisSpan]
  infer_instance
local instance integerLattice_isZLattice : IsZLattice ℝ integerLattice := by
  constructor
  change Submodule.span ℝ (integerLattice : Set ℝ) = ⊤
  rw [integerLattice_eq_basisSpan]
  exact ZSpan.span_top (Module.Basis.singleton Unit ℝ)
open NumberField.Units.dirichletUnitTheorem in
private def productUnitLattice : Submodule ℤ (logSpace L × ℝ) :=
  (unitLattice L).prod integerLattice
local instance productUnitLattice_discrete : DiscreteTopology (productUnitLattice (L := L)) := by
  classical
  have : DiscreteTopology (unitLattice L) := inferInstance
  have : DiscreteTopology integerLattice := inferInstance
  change DiscreteTopology
    ↥((unitLattice L : Set (NumberField.Units.dirichletUnitTheorem.logSpace L)) ×ˢ
      (integerLattice : Set ℝ))
  exact (Homeomorph.Set.prod
    (unitLattice L : Set (NumberField.Units.dirichletUnitTheorem.logSpace L))
    (integerLattice : Set ℝ)).symm.discreteTopology
open scoped Classical in
local instance productUnitLattice_isZLattice : IsZLattice ℝ (productUnitLattice (L := L)) := by
  constructor
  change Submodule.span ℝ
    ((unitLattice L : Set (NumberField.Units.dirichletUnitTheorem.logSpace L)) ×ˢ
      (integerLattice : Set ℝ)) = ⊤
  rw [Submodule.span_prod_eq ℝ (unitLattice L).zero_mem integerLattice.zero_mem]
  rw [IsZLattice.span_top, IsZLattice.span_top, Submodule.prod_top]
open scoped Classical in
omit [NumberField K] in
private theorem augmentedLog_range_eq :
    LinearMap.range (augmentedLog (K := K) (L := L)).toLinearMap =
      ZLattice.comap ℝ (productUnitLattice (L := L))
        (logCompletion (L := L)).symm.toLinearMap := by
  ext f
  change (∃ p, augmentedLog (K := K) (L := L) p = f) ↔
    (logCompletion (L := L)).symm f ∈ productUnitLattice (L := L)
  constructor
  · rintro ⟨p, rfl⟩
    rw [← logCompletion_augmented, LinearEquiv.symm_apply_apply]
    change (logEmbedding L (ordinaryUnitsEquiv (K := K) (L := L) p.1)) ∈
      unitLattice L ∧ (p.2 : ℝ) ∈ integerLattice
    constructor
    · change _ ∈ Submodule.map (logEmbedding L).toIntLinearMap ⊤
      exact Submodule.mem_map.mpr ⟨_, Submodule.mem_top, rfl⟩
    · exact (mem_integerLattice _).mpr ⟨p.2, rfl⟩
  · intro hf
    change ((logCompletion (L := L)).symm f).1 ∈ unitLattice L ∧
      ((logCompletion (L := L)).symm f).2 ∈ integerLattice at hf
    obtain ⟨hg, ht⟩ := hf
    change ((logCompletion (L := L)).symm f).1 ∈
      Submodule.map (logEmbedding L).toIntLinearMap ⊤ at hg
    obtain ⟨a, _, ha⟩ := Submodule.mem_map.mp hg
    obtain ⟨n, hn⟩ := (mem_integerLattice _).mp ht
    let x : OrdinaryUnits (K := K) (L := L) :=
      (ordinaryUnitsEquiv (K := K) (L := L)).symm a
    refine ⟨(x, n), ?_⟩
    have hp : (logCompletion (L := L)).symm f =
        ((logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) x), (n : ℝ)) := by
      apply Prod.ext
      · simpa [x] using ha.symm
      · exact hn.symm
    calc
      augmentedLog (K := K) (L := L) (x, n) =
          logCompletion (L := L)
            ((logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) x), (n : ℝ)) :=
        (logCompletion_augmented (x, n)).symm
      _ = logCompletion (L := L) ((logCompletion (L := L)).symm f) :=
        congrArg (logCompletion (L := L)) hp.symm
      _ = f := LinearEquiv.apply_symm_apply _ f
instance instDiscrete_augmentedLog_range :
    DiscreteTopology (LinearMap.range (augmentedLog (K := K) (L := L)).toLinearMap) := by
  classical
  rw [augmentedLog_range_eq]
  let e := (logCompletion (L := L)).symm.toContinuousLinearEquiv
  change DiscreteTopology
    (ZLattice.comap ℝ (productUnitLattice (L := L)) e.toLinearMap)
  infer_instance
instance instZLattice_augmentedLog_range :
    IsZLattice ℝ (LinearMap.range (augmentedLog (K := K) (L := L)).toLinearMap) := by
  classical
  constructor
  rw [augmentedLog_range_eq]
  let e := (logCompletion (L := L)).symm.toContinuousLinearEquiv
  change Submodule.span ℝ
    (ZLattice.comap ℝ (productUnitLattice (L := L)) e.toLinearMap :
      Set (InfinitePlace L → ℝ)) = ⊤
  exact IsZLattice.span_top
omit [NumberField K] in
theorem augmentedLog_eq_zero_iff
    (p : (sUnitsSubrep (L := L) (∅ : Finset (HeightOneSpectrum (𝓞 K)))).toSubmodule × ℤ) :
    augmentedLog (K := K) (L := L) p = 0 ↔
      (ordinaryUnitsEquiv (K := K) (L := L) p.1).toMul ∈ torsion L ∧ p.2 = 0 := by
  constructor
  · intro h
    have hp : ((logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) p.1),
        (p.2 : ℝ)) = 0 := by
      apply (logCompletion (L := L)).injective
      rw [map_zero, logCompletion_augmented]
      exact h
    have hlog : (logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) p.1) = 0 :=
      congrArg Prod.fst hp
    have hn : (p.2 : ℝ) = 0 := congrArg Prod.snd hp
    exact ⟨dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp hlog,
      Int.cast_eq_zero.mp hn⟩
  · rintro ⟨ht, hn⟩
    have hlog : (logEmbedding L) (ordinaryUnitsEquiv (K := K) (L := L) p.1) = 0 :=
      dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr ht
    rw [← logCompletion_augmented, hlog, hn]
    simp
instance instFinite_augmentedLog_ker :
    Finite (LinearMap.ker (augmentedLog (K := K) (L := L)).toLinearMap) := by
  let f : LinearMap.ker (augmentedLog (K := K) (L := L)).toLinearMap →
      torsion L := fun x =>
    ⟨(ordinaryUnitsEquiv (K := K) (L := L) x.1.1).toMul,
      (augmentedLog_eq_zero_iff x.1).mp x.2 |>.1⟩
  apply Finite.of_injective f
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext
  · apply (ordinaryUnitsEquiv (K := K) (L := L)).injective
    exact congrArg (fun z : torsion L => Additive.ofMul z.1) hxy
  · have hx := ((augmentedLog_eq_zero_iff x.1).mp x.2).2
    have hy := ((augmentedLog_eq_zero_iff y.1).mp y.2).2
    exact hx.trans hy.symm
end
end SIC.IdeleGroup
end
end

section
noncomputable section
namespace SIC.Representation
variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
private theorem exists_nonzero_smul_mem (N : Submodule ℤ V) (x : V)
    (hx : x ∈ Submodule.span ℚ (N : Set V)) :
    ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ N := by
  obtain ⟨d, hd⟩ :=
    multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (N : Set V) x hx
  exact ⟨d, (mem_nonZeroDivisors_iff_ne_zero.mp d.property),
    by simpa only [Submodule.span_eq, Submonoid.smul_def] using hd⟩
private theorem commonDenominator (M N : Submodule ℤ V) (hM : M.FG)
    (hN : Submodule.span ℚ (N : Set V) = ⊤) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ M, d • x ∈ N := by
  classical
  obtain ⟨s, hsfin, hs⟩ := Submodule.fg_def.mp hM
  let _ : Fintype s := hsfin.fintype
  have hsingle (x : s) : ∃ d : nonZeroDivisors ℤ, (d : ℤ) • (x : V) ∈ N := by
    obtain ⟨d, hd, hdx⟩ := exists_nonzero_smul_mem N x (by rw [hN]; trivial)
    exact ⟨⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩, hdx⟩
  choose t ht using hsingle
  let d : nonZeroDivisors ℤ := ∏ x : s, t x
  have hgen : ∀ x ∈ s, (d : ℤ) • x ∈ N := by
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ (⟨x, hx⟩ : s))
    change d = t ⟨x, hx⟩ * c at hc
    rw [hc, mul_comm (t ⟨x, hx⟩) c, Submonoid.coe_mul, mul_smul]
    exact N.smul_mem _ (ht ⟨x, hx⟩)
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
  intro x hx
  have hle : Submodule.span ℤ s ≤ N.comap ((LinearMap.lsmul ℤ V) (d : ℤ)) :=
    Submodule.span_le.mpr (by intro y hy; exact hgen y hy)
  exact hle (hs.symm ▸ hx)
private def scaledMap (ρ : Representation ℚ G V)
    (M N : Subrepresentation (integral ρ)) (d : ℤ)
    (h : ∀ x ∈ M.toSubmodule, d • x ∈ N.toSubmodule) :
    M.toRepresentation.IntertwiningMap N.toRepresentation where
  toLinearMap :=
    ((LinearMap.lsmul ℤ V d).comp M.toSubmodule.subtype).codRestrict N.toSubmodule
      (by intro x; exact h x x.property)
  isIntertwining' g := by
    ext x
    change d • ρ g (x : V) = ρ g (d • (x : V))
    exact (map_zsmul (ρ g) d (x : V)).symm
private theorem scaledMap_injective (ρ : Representation ℚ G V)
    (M N : Subrepresentation (integral ρ)) (d : ℤ) (hd : d ≠ 0)
    (h : ∀ x ∈ M.toSubmodule, d • x ∈ N.toSubmodule) :
    Function.Injective (scaledMap ρ M N d h) := by
  let _ : HasUniqueDiv V := .of_module_rat V
  intro x y hxy
  apply Subtype.ext
  apply LinearMap.lsmul_injective hd
  exact congrArg Subtype.val hxy
private theorem scaledMap_finite_coker (ρ : Representation ℚ G V)
    (M N : Subrepresentation (integral ρ)) (d : ℤ) (hd : d ≠ 0)
    (h : ∀ x ∈ M.toSubmodule, d • x ∈ N.toSubmodule)
    (hN : N.toSubmodule.FG) (hMspan : Submodule.span ℚ (M : Set V) = ⊤) :
    Finite (N.toSubmodule ⧸ LinearMap.range (scaledMap ρ M N d h).toLinearMap) := by
  let f := scaledMap ρ M N d h
  let _ : Module.Finite ℤ N.toSubmodule := Module.Finite.of_fg hN
  let _ : Module.Finite ℤ (N.toSubmodule ⧸ LinearMap.range f.toLinearMap) :=
    Module.Finite.quotient ℤ _
  apply Module.finite_of_fg_torsion
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H y =>
    have hspan : Submodule.span ℚ (M.toSubmodule : Set V) = ⊤ := hMspan
    obtain ⟨t, ht, hty⟩ := exists_nonzero_smul_mem M.toSubmodule y (by rw [hspan]; trivial)
    let a : nonZeroDivisors ℤ := ⟨d * t, mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hd ht)⟩
    refine ⟨a, ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨⟨t • (y : V), hty⟩, ?_⟩
    apply Subtype.ext
    exact (mul_smul d t (y : V)).symm
theorem exists_comparisonMap (ρ : Representation ℚ G V)
    (M N : Subrepresentation (integral ρ)) (hM : M.toSubmodule.FG)
    (hN : N.toSubmodule.FG) (hMspan : Submodule.span ℚ (M : Set V) = ⊤)
    (hNspan : Submodule.span ℚ (N : Set V) = ⊤) :
    ∃ f : M.toRepresentation.IntertwiningMap N.toRepresentation,
      Function.Injective f ∧
        Finite (N.toSubmodule ⧸ LinearMap.range f.toLinearMap) := by
  obtain ⟨d, hd, h⟩ := commonDenominator M.toSubmodule N.toSubmodule hM hNspan
  let f := scaledMap ρ M N d h
  have hf : Function.Injective f := scaledMap_injective ρ M N d hd h
  exact ⟨f, hf, scaledMap_finite_coker ρ M N d hd h hN hMspan⟩
theorem herbrandQuotient_eq_of_rational_lattices [Fintype G] [IsCyclic G]
    (ρ : Representation ℚ G V)
    (M N : Subrepresentation (integral ρ)) (hM : M.toSubmodule.FG)
    (hN : N.toSubmodule.FG) (hMspan : Submodule.span ℚ (M : Set V) = ⊤)
    (hNspan : Submodule.span ℚ (N : Set V) = ⊤) :
    herbrandQuotient M.toRepresentation = herbrandQuotient N.toRepresentation := by
  obtain ⟨f, hf, hc⟩ := exists_comparisonMap ρ M N hM hN hMspan hNspan
  exact herbrandQuotient_eq_of_injective_of_finite_coker f hf hc
private def pullbackLattice {ρ : Representation ℚ G V}
    {σ : Representation ℚ G W} (e : ρ.Equiv σ)
    (N : Subrepresentation (integral σ)) : Subrepresentation (integral ρ) where
  toSubmodule := N.toSubmodule.map (e.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap
  apply_mem_toSubmodule g := by
    rintro v ⟨w, hw, rfl⟩
    refine ⟨σ g w, N.apply_mem_toSubmodule g hw, ?_⟩
    exact Representation.IntertwiningMap.isIntertwining σ ρ
      e.symm.toIntertwiningMap g w
private theorem pullbackLattice_fg {ρ : Representation ℚ G V}
    {σ : Representation ℚ G W} (e : ρ.Equiv σ)
    (N : Subrepresentation (integral σ)) (hN : N.toSubmodule.FG) :
    (pullbackLattice e N).toSubmodule.FG :=
  hN.map (e.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap
private theorem pullbackLattice_span {ρ : Representation ℚ G V}
    {σ : Representation ℚ G W} (e : ρ.Equiv σ)
    (N : Subrepresentation (integral σ)) (hN : Submodule.span ℚ (N : Set W) = ⊤) :
    Submodule.span ℚ (pullbackLattice e N : Set V) = ⊤ := by
  change Submodule.span ℚ
    ((N.toSubmodule.map (e.symm.toLinearEquiv.restrictScalars ℤ).toLinearMap :
      Submodule ℤ V) : Set V) = ⊤
  rw [Submodule.map_coe]
  change Submodule.span ℚ (e.symm.toLinearEquiv.toLinearMap '' (N : Set W)) = ⊤
  rw [Submodule.span_image]
  rw [hN, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.toLinearEquiv.surjective]
private def pullbackLattice_equiv {ρ : Representation ℚ G V}
    {σ : Representation ℚ G W} (e : ρ.Equiv σ)
    (N : Subrepresentation (integral σ)) :
    (pullbackLattice e N).toRepresentation.Equiv N.toRepresentation := by
  let E := (e.symm.toLinearEquiv.restrictScalars ℤ).submoduleMap N.toSubmodule
  apply Representation.Equiv.mk E.symm
  intro g
  ext x
  change e.toLinearEquiv (ρ g (x : V)) = σ g (e.toLinearEquiv (x : V))
  exact Representation.IntertwiningMap.isIntertwining ρ σ
    e.toIntertwiningMap g (x : V)
theorem herbrandQuotient_eq_of_rational_equiv [Fintype G] [IsCyclic G]
    {ρ : Representation ℚ G V} {σ : Representation ℚ G W}
    (e : ρ.Equiv σ) (M : Subrepresentation (integral ρ))
    (N : Subrepresentation (integral σ)) (hM : M.toSubmodule.FG)
    (hN : N.toSubmodule.FG) (hMspan : Submodule.span ℚ (M : Set V) = ⊤)
    (hNspan : Submodule.span ℚ (N : Set W) = ⊤) :
    herbrandQuotient M.toRepresentation = herbrandQuotient N.toRepresentation := by
  calc
    herbrandQuotient M.toRepresentation =
        herbrandQuotient (pullbackLattice e N).toRepresentation :=
      herbrandQuotient_eq_of_rational_lattices ρ M (pullbackLattice e N) hM
        (pullbackLattice_fg e N hN) hMspan (pullbackLattice_span e N hNspan)
    _ = herbrandQuotient N.toRepresentation :=
      herbrandQuotient_equiv (pullbackLattice_equiv e N)
end SIC.Representation
end
end

section
noncomputable section
namespace SIC.Representation
open Matrix TensorProduct
open scoped MatrixGroups
private theorem mem_span_ker_of_baseChange
    {k Ω V W V' W' : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [Module Ω V'] [IsScalarTower k Ω V']
    [AddCommGroup W'] [Module k W'] [Module Ω W'] [IsScalarTower k Ω W']
    (jV : V →ₗ[k] V') (jW : W →ₗ[k] W')
    (bcV : IsBaseChange Ω jV) (bcW : IsBaseChange Ω jW)
    (f : V →ₗ[k] W) (f' : V' →ₗ[Ω] W')
    (hcomm : ∀ v, f' (jV v) = jW (f v))
    (x : V') (hx : f' x = 0) :
    x ∈ Submodule.span Ω (jV '' (f.ker : Set V)) := by
  let T := TensorProduct.AlgebraTensorModule.lTensor Ω Ω f
  have hT : ∀ y : Ω ⊗[k] V, f' (bcV.equiv y) = bcW.equiv (T y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp [hy, hz]
    | tmul a v => simp [T, IsBaseChange.equiv_tmul, hcomm]
  have hy : bcV.equiv.symm x ∈ T.ker := by
    rw [LinearMap.mem_ker]
    apply bcW.equiv.injective
    rw [← hT, bcV.equiv.apply_symm_apply, hx, map_zero]
  rw [show T.ker = (TensorProduct.AlgebraTensorModule.lTensor Ω Ω f.ker.subtype).range from
    Module.Flat.ker_lTensor_eq Ω Ω f] at hy
  obtain ⟨z, hz⟩ := hy
  have hzspan : ∀ z : Ω ⊗[k] f.ker,
      bcV.equiv ((TensorProduct.AlgebraTensorModule.lTensor Ω Ω f.ker.subtype) z) ∈
        Submodule.span Ω (jV '' (f.ker : Set V)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simpa using (Submodule.add_mem _ ha hb)
    | tmul a v =>
      simpa [IsBaseChange.equiv_tmul] using
        (Submodule.smul_mem (Submodule.span Ω (jV '' (f.ker : Set V))) a
          (Submodule.subset_span ⟨v.1, v.2, rfl⟩))
  have hx' : x = bcV.equiv ((TensorProduct.AlgebraTensorModule.lTensor Ω Ω f.ker.subtype) z) := by
    rw [hz, bcV.equiv.apply_symm_apply]
  rw [hx']
  exact hzspan z
private def detCombinationPolynomial {k ι n : Type*} [CommRing k] [Fintype ι]
    [Fintype n] [DecidableEq n] (X : ι → Matrix n n k) : MvPolynomial ι k :=
  (∑ i, (MvPolynomial.X i : MvPolynomial ι k) •
    (X i).map (MvPolynomial.C : k →+* MvPolynomial ι k)).det
private theorem eval_detCombinationPolynomial
    {k K ι n : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype ι] [Fintype n] [DecidableEq n]
    (X : ι → Matrix n n k) (a : ι → K) :
    MvPolynomial.eval₂ (algebraMap k K) a (detCombinationPolynomial X) =
      (∑ i, a i • (X i).map (algebraMap k K)).det := by
  classical
  change (MvPolynomial.eval₂Hom (algebraMap k K) a)
    (∑ i, (MvPolynomial.X i : MvPolynomial ι k) •
      (X i).map (MvPolynomial.C : k →+* MvPolynomial ι k)).det = _
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp [Matrix.map_apply, Matrix.sum_apply]
private theorem exists_unit_det_combination
    {k Ω ι n : Type*} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]
    [Fintype ι] [Fintype n] [DecidableEq n] (X : ι → Matrix n n k)
    (h : ∃ a : ι → Ω, IsUnit (∑ i, a i • (X i).map (algebraMap k Ω)).det) :
    ∃ a : ι → k, IsUnit (∑ i, a i • X i).det := by
  classical
  obtain ⟨a, ha⟩ := h
  have hP : detCombinationPolynomial X ≠ 0 := by
    intro hz
    have hz' := congrArg (MvPolynomial.eval₂ (algebraMap k Ω) a) hz
    rw [MvPolynomial.eval₂_zero, eval_detCombinationPolynomial] at hz'
    exact ha.ne_zero hz'
  have hb : ∃ b : ι → k, MvPolynomial.eval b (detCombinationPolynomial X) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hP (MvPolynomial.funext (q := 0) (by simpa using hn))
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, ?_⟩
  have he := eval_detCombinationPolynomial X b
  have he' : MvPolynomial.eval b (detCombinationPolynomial X) =
      (∑ i, b i • X i).det := by simpa using he
  rw [he'] at hb
  exact isUnit_iff_ne_zero.mpr hb
private theorem exists_unit_det_in_submodule
    {k Ω n : Type*} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]
    [Fintype n] [DecidableEq n]
    (p : Submodule k (Matrix n n k))
    (j : Matrix n n k →ₗ[k] Matrix n n Ω)
    (hj : ∀ D, j D = D.map (algebraMap k Ω))
    (C : Matrix n n Ω)
    (hspan : C ∈ Submodule.span Ω (j '' (p : Set (Matrix n n k))))
    (hC : IsUnit C.det) :
    ∃ D : Matrix n n k, D ∈ p ∧ IsUnit D.det := by
  classical
  let b := Module.finBasis k p
  let q : Submodule Ω (Matrix n n Ω) :=
    Submodule.span Ω (Set.range (fun i => j (b i : Matrix n n k)))
  have hspanb : C ∈ q := by
    apply Submodule.span_le.mpr ?_ hspan
    intro D hD
    obtain ⟨E, hE, rfl⟩ := hD
    let e : p := ⟨E, hE⟩
    have he : e = ∑ i, (b.repr e i) • b i := (b.sum_repr e).symm
    have he' : E = ∑ i, (b.repr e i) • (b i : Matrix n n k) :=
      by simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val he
    rw [he']
    simp only [map_sum, map_smul]
    exact Submodule.sum_mem q (fun i hi => by
      have hbi : j (b i : Matrix n n k) ∈ q :=
        Submodule.subset_span (Set.mem_range_self i)
      simpa only [IsScalarTower.algebraMap_smul] using
        (q.smul_mem (algebraMap k Ω (b.repr e i)) hbi))
  change C ∈ Submodule.span Ω (Set.range (fun i => j (b i : Matrix n n k))) at hspanb
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hspanb
  have ha' : IsUnit (∑ i, a i • (j (b i : Matrix n n k))).det := by
    rw [ha]
    exact hC
  obtain ⟨d, hd⟩ := exists_unit_det_combination
    (fun i => (b i : Matrix n n k)) ⟨a, by simpa only [hj] using ha'⟩
  refine ⟨∑ i, d i • (b i : Matrix n n k), ?_, hd⟩
  exact Submodule.sum_mem p (fun i hi => p.smul_mem _ (b i).property)
private def intertwinerEquations {k G n : Type*} [Field k]
    [Fintype n] [DecidableEq n] (A B : G → Matrix n n k) :
    Matrix n n k →ₗ[k] (G → Matrix n n k) where
  toFun D g := D * A g - B g * D
  map_add' D E := by
    ext g i j
    simp [add_mul, mul_add, sub_eq_add_neg]
    abel
  map_smul' a D := by
    change (fun g => (a • D) * A g - B g * (a • D)) =
      (RingHom.id k) a • (fun g => D * A g - B g * D)
    funext g
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
private theorem matrixIntertwinerDescends
    {k Ω G n : Type*} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]
    [Finite G] [Fintype n] [DecidableEq n]
    (A B : G → Matrix n n k)
    (h : ∃ C : Matrix n n Ω, IsUnit C.det ∧
      ∀ g, C * (A g).map (algebraMap k Ω) = (B g).map (algebraMap k Ω) * C) :
    ∃ D : Matrix n n k, IsUnit D.det ∧ ∀ g, D * A g = B g * D := by
  classical
  let j : Matrix n n k →ₗ[k] Matrix n n Ω :=
    ((Algebra.linearMap k Ω).compLeft n).compLeft n
  let jG : (G → Matrix n n k) →ₗ[k] (G → Matrix n n Ω) := j.compLeft G
  have bcj : IsBaseChange Ω j :=
    (IsBaseChange.linearMap k Ω).finitePow n |>.finitePow n
  have bcjG : IsBaseChange Ω jG := bcj.finitePow G
  let f := intertwinerEquations A B
  let f' := intertwinerEquations
    (fun g => (A g).map (algebraMap k Ω))
    (fun g => (B g).map (algebraMap k Ω))
  have hj (D : Matrix n n k) : j D = D.map (algebraMap k Ω) := by
    ext i j'
    rfl
  have hcomm (D : Matrix n n k) : f' (j D) = jG (f D) := by
    ext g i j'
    simp [f, f', jG, intertwinerEquations, hj, Matrix.map_apply,
      Matrix.mul_apply]
  obtain ⟨C, hC, hCA⟩ := h
  have hker : f' C = 0 := by
    ext g i j'
    simp [f', intertwinerEquations, hCA g]
  have hspan := mem_span_ker_of_baseChange j jG bcj bcjG f f' hcomm C hker
  obtain ⟨D, hDker, hDunit⟩ := exists_unit_det_in_submodule f.ker j hj C hspan hC
  refine ⟨D, hDunit, ?_⟩
  intro g
  have hg := congrArg (fun F : G → Matrix n n k => F g) (LinearMap.mem_ker.mp hDker)
  simpa [f, intertwinerEquations, sub_eq_zero] using hg
private theorem action_toMatrix_baseChange
    {k Ω G V VΩ ι : Type*} [Field k] [Field Ω] [Algebra k Ω] [Monoid G]
    [AddCommGroup V] [Module k V]
    [AddCommGroup VΩ] [Module k VΩ] [Module Ω VΩ] [IsScalarTower k Ω VΩ]
    [Fintype ι] [DecidableEq ι]
    (ρ : Representation k G V) (ρΩ : Representation Ω G VΩ)
    (j : V →ₗ[k] VΩ) (bc : IsBaseChange Ω j)
    (hρ : ∀ g v, ρΩ g (j v) = j (ρ g v)) (b : Module.Basis ι k V) (g : G) :
    LinearMap.toMatrix (bc.basis b) (bc.basis b) (ρΩ g) =
      (LinearMap.toMatrix b b (ρ g)).map (algebraMap k Ω) := by
  ext i l
  simp only [LinearMap.toMatrix_apply, Matrix.map_apply]
  change ((bc.basis b).repr (ρΩ g ((bc.basis b) l))) i =
    (algebraMap k Ω) ((b.repr (ρ g (b l))) i)
  rw [IsBaseChange.basis_apply b bc l, hρ]
  exact IsBaseChange.basis_repr_comp_apply b bc _ _
private theorem equiv_of_matrix_intertwiner
    {k G V W n : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype n] [DecidableEq n]
    (ρ : Representation k G V) (σ : Representation k G W)
    (bV : Module.Basis n k V) (bW : Module.Basis n k W)
    (D : Matrix n n k) (hD : IsUnit D.det)
    (hDA : ∀ g, D * LinearMap.toMatrix bV bV (ρ g) =
      LinearMap.toMatrix bW bW (σ g) * D) : Nonempty (ρ.Equiv σ) := by
  let F : V →ₗ[k] W := Matrix.toLin bV bW D
  have hF (g : G) : F ∘ₗ ρ g = σ g ∘ₗ F := by
    apply (LinearMap.toMatrix bV bW).injective
    rw [LinearMap.toMatrix_comp bV bV bW,
      LinearMap.toMatrix_comp bV bW bW,
      LinearMap.toMatrix_toLin]
    change D * LinearMap.toMatrix bV bV (ρ g) =
      LinearMap.toMatrix bW bW (σ g) * D
    exact hDA g
  have hdet : IsUnit ((LinearMap.toMatrix bV bW) F).det := by
    simpa [F] using hD
  let e := LinearEquiv.ofIsUnitDet hdet
  exact ⟨Representation.Equiv.mk e (by
    intro g
    simpa [e] using hF g)⟩
theorem nonempty_equiv_of_baseChange
    {k Ω G V W VΩ WΩ : Type*} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]
    [Monoid G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup VΩ] [Module k VΩ] [Module Ω VΩ] [IsScalarTower k Ω VΩ]
    [AddCommGroup WΩ] [Module k WΩ] [Module Ω WΩ] [IsScalarTower k Ω WΩ]
    (ρ : Representation k G V) (σ : Representation k G W)
    (ρΩ : Representation Ω G VΩ) (σΩ : Representation Ω G WΩ)
    (jV : V →ₗ[k] VΩ) (jW : W →ₗ[k] WΩ)
    (bcV : IsBaseChange Ω jV) (bcW : IsBaseChange Ω jW)
    (hρ : ∀ g v, ρΩ g (jV v) = jV (ρ g v))
    (hσ : ∀ g w, σΩ g (jW w) = jW (σ g w))
    (eΩ : ρΩ.Equiv σΩ) : Nonempty (ρ.Equiv σ) := by
  classical
  have hdim : Module.finrank k W = Module.finrank k V := by
    rw [← bcW.finrank_eq, ← bcV.finrank_eq]
    exact eΩ.toLinearEquiv.finrank_eq.symm
  let bV := Module.finBasis k V
  let bW := Module.finBasisOfFinrankEq k W hdim
  let bVΩ := bcV.basis bV
  let bWΩ := bcW.basis bW
  let A : G → (Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k) :=
    fun g => LinearMap.toMatrix bV bV (ρ g)
  let B : G → (Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k) :=
    fun g => LinearMap.toMatrix bW bW (σ g)
  have hA (g : G) : LinearMap.toMatrix bVΩ bVΩ (ρΩ g) =
      (A g).map (algebraMap k Ω) :=
    action_toMatrix_baseChange ρ ρΩ jV bcV hρ bV g
  have hB (g : G) : LinearMap.toMatrix bWΩ bWΩ (σΩ g) =
      (B g).map (algebraMap k Ω) :=
    action_toMatrix_baseChange σ σΩ jW bcW hσ bW g
  let C := LinearMap.toMatrix bVΩ bWΩ eΩ.toLinearEquiv.toLinearMap
  have hC : IsUnit C.det := eΩ.toLinearEquiv.isUnit_det bVΩ bWΩ
  have hCA (g : G) : C * (A g).map (algebraMap k Ω) =
      (B g).map (algebraMap k Ω) * C := by
    have heq := eΩ.toIntertwiningMap.isIntertwining' g
    have heq' := congrArg (LinearMap.toMatrix bVΩ bWΩ) heq
    rw [LinearMap.toMatrix_comp bVΩ bVΩ bWΩ,
      LinearMap.toMatrix_comp bVΩ bWΩ bWΩ] at heq'
    rw [hA, hB] at heq'
    exact heq'
  obtain ⟨D, hD, hDA⟩ := matrixIntertwinerDescends A B ⟨C, hC, hCA⟩
  exact equiv_of_matrix_intertwiner ρ σ bV bW D hD hDA
end SIC.Representation
end
end

section
noncomputable section
namespace SIC.Representation
variable {G V : Type*} [Group G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local instance : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
private def latticeRealBasis (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ V := by
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  exact (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
private def rationalSpan (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    Submodule ℚ V := Submodule.span ℚ (Set.range (latticeRealBasis L))
private def rationalBasis (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ L) ℚ (rationalSpan L) :=
  (latticeRealBasis L).restrictScalars ℚ
private theorem lattice_le_rationalSpan (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    L ≤ (rationalSpan L).restrictScalars ℤ := by
  have hL : Submodule.span ℤ (Set.range (latticeRealBasis L)) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
  calc
    L = Submodule.span ℤ (Set.range (latticeRealBasis L)) := hL.symm
    _ ≤ (rationalSpan L).restrictScalars ℤ := Submodule.span_le_restrictScalars ℤ ℚ _
private theorem rationalSpan_baseChange (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsBaseChange ℝ (rationalSpan L).subtype := by
  let bR := latticeRealBasis L
  let bQ := rationalBasis L
  have he : IsBaseChange ℝ (Finsupp.linearCombination ℚ bR) :=
    IsBaseChange.of_basis ℚ bR
  let e : (Module.Free.ChooseBasisIndex ℤ L →₀ ℚ) ≃ₗ[ℚ] rationalSpan L := bQ.repr.symm
  have hcomm : (rationalSpan L).subtype.comp e.toLinearMap =
      Finsupp.linearCombination ℚ bR := by
    ext i
    change ((rationalSpan L).subtype) (bQ.repr.symm (Finsupp.single i 1)) =
      (Finsupp.linearCombination ℚ bR) (Finsupp.single i 1)
    simp only [bQ.repr_symm_single, one_smul, Finsupp.linearCombination_single]
    change ((bR.restrictScalars ℚ i : Submodule.span ℚ (Set.range bR)) : V) = bR i
    exact bR.restrictScalars_apply ℚ i
  exact (IsBaseChange.iff_of_equiv_comm e (LinearEquiv.refl ℝ V) hcomm).mp he
private theorem rationalSpan_eq (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    rationalSpan L = Submodule.span ℚ (L : Set V) := by
  have hL : Submodule.span ℤ (Set.range (latticeRealBasis L)) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
  calc
    rationalSpan L = Submodule.span ℚ (Set.range (latticeRealBasis L)) := rfl
    _ = Submodule.span ℚ (Submodule.span ℤ (Set.range (latticeRealBasis L)) : Set V) :=
      (Submodule.span_span_of_tower ℤ ℚ _).symm
    _ = Submodule.span ℚ (L : Set V) := congrArg (fun P : Submodule ℤ V =>
      Submodule.span ℚ (P : Set V)) hL
private def rationalRepresentation (ρ : Representation ℝ G V)
    (M : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule] :
    Representation ℚ G (rationalSpan M.toSubmodule) where
  toFun g := ((ρ g).restrictScalars ℚ).restrict (by
    intro x hx
    rw [rationalSpan_eq] at hx ⊢
    have hle : Submodule.span ℚ (M : Set V) ≤
        (Submodule.span ℚ (M : Set V)).comap ((ρ g).restrictScalars ℚ) :=
      Submodule.span_le.mpr (by
        intro y hy
        exact Submodule.subset_span (M.apply_mem_toSubmodule g hy))
    exact hle hx)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp
private def rationalLattice (ρ : Representation ℝ G V)
    (M : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule] :
    Subrepresentation (integral (rationalRepresentation ρ M)) where
  toSubmodule := M.toSubmodule.comap ((rationalSpan M.toSubmodule).subtype.restrictScalars ℤ)
  apply_mem_toSubmodule g := by
    intro x hx
    exact M.apply_mem_toSubmodule g hx
private def rationalLattice_equiv (ρ : Representation ℝ G V)
    (M : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule] :
    (rationalLattice ρ M).toRepresentation.Equiv M.toRepresentation := by
  let E : (rationalLattice ρ M).toSubmodule ≃ₗ[ℤ] M.toSubmodule :=
    Submodule.comapSubtypeEquivOfLe (lattice_le_rationalSpan M.toSubmodule)
  apply Representation.Equiv.mk E
  intro g
  ext x
  rfl
private theorem rationalLattice_fg (ρ : Representation ℝ G V)
    (M : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule] :
    (rationalLattice ρ M).toSubmodule.FG := by
  let _ : Module.Finite ℤ M.toSubmodule := ZLattice.module_finite ℝ M.toSubmodule
  have : Module.Finite ℤ (rationalLattice ρ M).toSubmodule :=
    Module.Finite.equiv (rationalLattice_equiv ρ M).toLinearEquiv.symm
  exact (Submodule.fg_top _).mp Module.Finite.fg_top
private theorem rationalLattice_full (ρ : Representation ℝ G V)
    (M : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule] :
    Submodule.span ℚ (rationalLattice ρ M : Set (rationalSpan M.toSubmodule)) = ⊤ := by
  let bQ := rationalBasis M.toSubmodule
  apply top_unique
  rw [← bQ.span_eq]
  apply Submodule.span_mono
  intro x hx
  obtain ⟨i, rfl⟩ := hx
  change (bQ i : V) ∈ M.toSubmodule
  change ((latticeRealBasis M.toSubmodule).restrictScalars ℚ i : V) ∈ M.toSubmodule
  rw [Module.Basis.restrictScalars_apply]
  change (((Module.Free.chooseBasis ℤ M.toSubmodule).ofZLatticeBasis ℝ M.toSubmodule) i) ∈
    M.toSubmodule
  rw [Module.Basis.ofZLatticeBasis_apply]
  exact (Module.Free.chooseBasis ℤ M.toSubmodule i).property
private theorem rationalSpan_finite (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    FiniteDimensional ℚ (rationalSpan L) := by
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let _ : Finite (Module.Free.ChooseBasisIndex ℤ L) :=
    Module.Finite.finite_basis (Module.Free.chooseBasis ℤ L)
  exact (rationalBasis L).finiteDimensional_of_finite
private theorem rational_equiv [Finite G] (ρ : Representation ℝ G V)
    (M N : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule]
    [DiscreteTopology N.toSubmodule] [IsZLattice ℝ N.toSubmodule] :
    Nonempty ((rationalRepresentation ρ M).Equiv (rationalRepresentation ρ N)) := by
  let _ : FiniteDimensional ℚ (rationalSpan M.toSubmodule) :=
    rationalSpan_finite M.toSubmodule
  let _ : FiniteDimensional ℚ (rationalSpan N.toSubmodule) :=
    rationalSpan_finite N.toSubmodule
  apply nonempty_equiv_of_baseChange (rationalRepresentation ρ M) (rationalRepresentation ρ N)
    ρ ρ (rationalSpan M.toSubmodule).subtype (rationalSpan N.toSubmodule).subtype
    (rationalSpan_baseChange M.toSubmodule) (rationalSpan_baseChange N.toSubmodule)
  · intro g v
    rfl
  · intro g v
    rfl
  · exact Representation.Equiv.refl ρ
theorem herbrandQuotient_eq_of_real_lattices [Fintype G] [IsCyclic G]
    (ρ : Representation ℝ G V)
    (M N : Subrepresentation (integral ρ))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule]
    [DiscreteTopology N.toSubmodule] [IsZLattice ℝ N.toSubmodule] :
    herbrandQuotient M.toRepresentation = herbrandQuotient N.toRepresentation := by
  obtain ⟨e⟩ := rational_equiv ρ M N
  calc
    herbrandQuotient M.toRepresentation =
        herbrandQuotient (rationalLattice ρ M).toRepresentation :=
      (herbrandQuotient_equiv (rationalLattice_equiv ρ M)).symm
    _ = herbrandQuotient (rationalLattice ρ N).toRepresentation :=
      herbrandQuotient_eq_of_rational_equiv e
        (rationalLattice ρ M) (rationalLattice ρ N)
        (rationalLattice_fg ρ M) (rationalLattice_fg ρ N)
        (rationalLattice_full ρ M) (rationalLattice_full ρ N)
    _ = herbrandQuotient N.toRepresentation :=
      herbrandQuotient_equiv (rationalLattice_equiv ρ N)
end SIC.Representation
end
end

section
noncomputable section
namespace SIC.Representation
variable {G X : Type*} [Group G] [MulAction G X]
def permutationIntToReal :
    (permutation (k := ℤ) (G := G) (X := X)).IntertwiningMap
      (integral (permutation (k := ℝ) (G := G) (X := X))) where
  toLinearMap := {
    toFun := fun f x => (f x : ℝ)
    map_add' := by intro f h; ext x; simp
    map_smul' := by intro z f; ext x; simp }
  isIntertwining' g := by
    ext f x
    simp [permutation_apply]
theorem permutationIntToReal_injective :
    Function.Injective (permutationIntToReal (G := G) (X := X)) := by
  intro f h he
  funext x
  exact Int.cast_injective (congrFun he x)
def permutationLattice :
    Subrepresentation (integral (permutation (k := ℝ) (G := G) (X := X))) :=
  (permutationIntToReal (G := G) (X := X)).range
theorem mem_permutationLattice (v : X → ℝ) :
    v ∈ permutationLattice (G := G) (X := X) ↔
      ∃ f : X → ℤ, ∀ x, (f x : ℝ) = v x := by
  simp only [permutationLattice, Representation.IntertwiningMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, fun x => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, funext fun x => hf x⟩
def permutationLatticeEquiv :
    (permutation (k := ℤ) (G := G) (X := X)).Equiv
      (permutationLattice (G := G) (X := X)).toRepresentation := by
  let f := permutationIntToReal (G := G) (X := X)
  let e : (X → ℤ) ≃ₗ[ℤ] f.toLinearMap.range :=
    LinearEquiv.ofInjective f.toLinearMap permutationIntToReal_injective
  refine Representation.Equiv.mk e ?_
  intro g
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change f ((permutation (k := ℤ) (G := G) (X := X)) g v) =
    (integral (permutation (k := ℝ) (G := G) (X := X))) g (f v)
  exact Representation.IntertwiningMap.isIntertwining _ _ f g v
section Finite
variable [Finite X]
theorem permutationLattice_toSubmodule :
    (permutationLattice (G := G) (X := X)).toSubmodule =
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ X)) := by
  classical
  cases nonempty_fintype X
  apply le_antisymm
  · intro v hv
    obtain ⟨f, hf⟩ := (mem_permutationLattice (G := G) v).mp hv
    apply ((Pi.basisFun ℝ X).mem_span_iff_repr_mem ℤ v).mpr
    intro x
    exact ⟨f x, by simpa [Pi.basisFun_repr] using hf x⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨x, rfl⟩
    apply (mem_permutationLattice (G := G) _).mpr
    refine ⟨Pi.basisFun ℤ X x, ?_⟩
    intro y
    simp [Pi.basisFun_apply, Pi.single_apply]
instance permutationLattice_discreteTopology :
    DiscreteTopology (permutationLattice (G := G) (X := X)).toSubmodule := by
  rw [permutationLattice_toSubmodule]
  exact ZSpan.discreteTopology_pi_basisFun
end Finite
variable [Fintype X]
instance permutationLattice_isZLattice :
    IsZLattice ℝ (permutationLattice (G := G) (X := X)).toSubmodule := by
  refine ⟨?_⟩
  rw [permutationLattice_toSubmodule]
  exact ZSpan.span_top (Pi.basisFun ℝ X)
theorem herbrandQuotient_eq_permutation_of_isZLattice [Fintype G] [IsCyclic G]
    (M : Subrepresentation (integral (permutation (k := ℝ) (G := G) (X := X))))
    [DiscreteTopology M.toSubmodule] [IsZLattice ℝ M.toSubmodule] :
    herbrandQuotient M.toRepresentation =
      herbrandQuotient (permutation (k := ℤ) (G := G) (X := X)) := by
  calc
    _ = herbrandQuotient (permutationLattice (G := G) (X := X)).toRepresentation :=
      herbrandQuotient_eq_of_real_lattices
        (permutation (k := ℝ) (G := G) (X := X)) M permutationLattice
    _ = _ := (herbrandQuotient_equiv
      (permutationLatticeEquiv (G := G) (X := X))).symm
end SIC.Representation
end
end
