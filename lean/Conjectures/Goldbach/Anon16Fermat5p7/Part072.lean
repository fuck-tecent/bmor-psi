import Conjectures.Goldbach.Anon16Fermat5p7.Part071
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

namespace F57Lattice
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {a b : R[X]}

abbrev Quad (a b : R[X]) := QuadraticAlgebra R[X] a b

def restrictIdeal (I : Ideal (Quad a b)) : Submodule R (Quad a b) :=
  (I : Submodule (Quad a b) (Quad a b)).restrictScalars R

def sectionMap (a b : R[X]) (m n : ℕ) :
    (degreeLT R m × degreeLT R n) →ₗ[R] Quad a b where
  toFun p := ⟨p.1.val, p.2.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotientFiniteOfMonic [Nontrivial R] {I : Ideal (Quad a b)} {p : R[X]} (hp : p.Monic)
    (h : algebraMap R[X] (Quad a b) p ∈ I) :
    Module.Finite R ((Quad a b) ⧸ (restrictIdeal I)) := by
  let d := p.natDegree
  let J := (restrictIdeal I)
  let f := J.mkQ.comp (sectionMap a b d d)
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨z,rfl⟩ := J.mkQ_surjective w
    let x : degreeLT R d := ⟨z.re %ₘ p, mem_degreeLT.mpr
      (by simpa [d,degree_eq_natDegree hp.ne_zero] using degree_modByMonic_lt z.re hp)⟩
    let y : degreeLT R d := ⟨z.im %ₘ p, mem_degreeLT.mpr
      (by simpa [d,degree_eq_natDegree hp.ne_zero] using degree_modByMonic_lt z.im hp)⟩
    refine ⟨(x,y),?_⟩
    change (Submodule.Quotient.mk (⟨x.val,y.val⟩ : Quad a b) :
      Quad a b ⧸ J)=Submodule.Quotient.mk z
    apply (Submodule.Quotient.eq J).mpr
    change (⟨x.val,y.val⟩ : Quad a b)-z ∈ I
    have he : (⟨x.val,y.val⟩ : Quad a b)-z =
        algebraMap R[X] (Quad a b) p *
          (- (⟨z.re /ₘ p,z.im /ₘ p⟩ : Quad a b)) := by
      apply QuadraticAlgebra.ext
      · simp [x,modByMonic_eq_sub_mul_div]
      · simp [y,modByMonic_eq_sub_mul_div]
    rw [he,mul_comm]
    exact I.mul_mem_left _ h
  have : Module.Finite R (degreeLT R d) := Module.Finite.of_surjective (degreeLTEquiv R d).symm.toLinearMap (degreeLTEquiv R d).symm.surjective
  exact Module.Finite.of_surjective f hs

theorem uniform_of_finite {ι : Type*} [Fintype ι] (P : ℕ → ι → Prop)
    (mono : ∀ {i n m}, n ≤ m → P m i → P n i)
    (h : ∀ n : ℕ, ∃ i : ι, P n i) : ∃ i : ι, ∀ n : ℕ, P n i := by
  classical
  by_contra! hh
  choose N hN using hh
  let n := Finset.univ.sup N
  obtain ⟨i,hi⟩ := h n
  exact hN i (mono (Finset.le_sup (Finset.mem_univ i)) hi)

variable [IsLocalRing R] [IsNoetherianRing R]

theorem exactSection {I : Ideal (Quad a b)} {p : R[X]} (hp : p.Monic)
    (hmonic : algebraMap R[X] (Quad a b) p ∈ I)
    {m n : ℕ} (t : R) (ht : Ideal.span {t} ≠ ⊤)
    (ℓ : (degreeLT R m × degreeLT R n) →ₗ[R] R)
    (h : ∀ q : ℕ, ∃ k : degreeLT R m × degreeLT R n,
      ℓ k=1 ∧ ∃ u ∈ I, ∃ e : Quad a b, sectionMap a b m n k = u+t^q • e) :
    ∃ k : degreeLT R m × degreeLT R n, ℓ k=1 ∧ sectionMap a b m n k ∈ I := by
  let J := (restrictIdeal I)
  have : Module.Finite R (Quad a b ⧸ J) := quotientFiniteOfMonic hp hmonic
  let A := (J.mkQ.comp (sectionMap a b m n)).prod ℓ
  obtain ⟨k,hk⟩ := exactOfScalarApprox A t ht (0,1) (by
    intro q
    obtain ⟨k,hl,u,hu,e,he⟩ := h q
    refine ⟨k,(-J.mkQ e,0),Prod.ext ?_ ?_⟩
    · change 0 = J.mkQ (sectionMap a b m n k) + t^q • (-J.mkQ e)
      have huz : J.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero J).2 hu
      rw [he,map_add,map_smul,huz,zero_add,smul_neg,add_neg_cancel]
    · change 1=ℓ k+t^q • (0:R)
      rw [hl,smul_zero,add_zero])
  have hleft : J.mkQ (sectionMap a b m n k)=0 := congrArg Prod.fst hk
  exact ⟨k,congrArg Prod.snd hk,(Submodule.Quotient.mk_eq_zero J).1 hleft⟩

end
end F57Lattice
