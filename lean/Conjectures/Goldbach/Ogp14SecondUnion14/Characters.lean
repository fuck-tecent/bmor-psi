import Conjectures.Goldbach.Ogp14SecondUnion14.Generation

open OAI.NumberTheory.Transcendence Arith Local ArtinTwo Matrix
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [hp : Fact ell.Prime]

def ActsOn (vec : Vec ell) (character : GQ →* (ZMod ell)ˣ) : Prop :=
  ∀ elem : GQ, (linearRep ell elem).val.mulVec vec = (character elem).val • vec

theorem line_character {vec : Vec ell} (nz : vec ≠ 0) (stable : StableVector vec) :
    ∃ character : GQ →* (ZMod ell)ˣ, IsLocallyConstant character ∧ ActsOn vec character := by
  choose coeff spec using stable
  have ne (elem : GQ) : coeff elem ≠ 0 := by
    intro zero
    have eq := spec elem
    rw [zero,zero_smul] at eq
    exact nz (by rw [← matCancel (linearRep ell elem) vec,eq,mulVec_zero])
  let character : GQ →* (ZMod ell)ˣ := {
    toFun := fun elem => Units.mk0 _ (ne elem)
    map_one' := by
      apply Units.ext
      change coeff 1 = 1
      apply smul_left_injective (ZMod ell) nz
      simpa using (spec 1).symm
    map_mul' := by
      intro left right
      apply Units.ext
      change coeff (left * right) = coeff left * coeff right
      apply smul_left_injective (ZMod ell) nz
      dsimp only
      rw [← spec,map_mul,Units.val_mul,← mulVec_mulVec,spec,mulVec_smul,spec,smul_smul,mul_comm]
  }
  refine ⟨character,?_,spec⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro elem
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (linear_lc ell) elem] with other same
  apply Units.ext
  change coeff other = coeff elem
  apply smul_left_injective (ZMod ell) nz
  exact (spec other).symm.trans (same.symm ▸ spec elem : (linearRep ell other).val.mulVec vec = coeff elem • vec)

lemma eigen_equation {mat : GLQ ell} {vec : Vec ell} {scalar : ZMod ell}
    (nz : vec ≠ 0) (act : mat.val.mulVec vec = scalar • vec) :
    mat.val.det - scalar * (mat.val 0 0 + mat.val 1 1) + scalar ^ 2 = 0 := by
  have zero : (mat.val - scalar • (1 : Mat ell)).det = 0 := by
    refine exists_mulVec_eq_zero_iff.mp ⟨vec,nz,?_⟩
    rw [sub_mulVec,smul_mulVec,one_mulVec,act,sub_self]
  simp only [det_fin_two] at zero ⊢
  norm_num at zero
  linear_combination zero

lemma fixed_of_det_eigen {mat : GLQ ell} {vec : Vec ell} (nz : vec ≠ 0)
    (act : mat.val.mulVec vec = mat.val.det • vec) :
    ∃ fixed : Vec ell, fixed ≠ 0 ∧ mat.val.mulVec fixed = fixed := by
  have det_ne : mat.val.det ≠ 0 := (GeneralLinearGroup.det mat).ne_zero
  have zero : (mat.val - 1).det = 0 := by
    have eq := eigen_equation nz act
    rw [det_fin_two]
    norm_num
    apply mul_left_cancel₀ det_ne
    rw [mul_zero,det_fin_two]
    rw [det_fin_two] at eq
    linear_combination eq
  obtain ⟨fixed,ne,eq⟩ := exists_mulVec_eq_zero_iff.mpr zero
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at eq
  exact ⟨fixed,ne,eq⟩

lemma eigen_one_of_fixed {mat : GLQ ell} {vec fixed : Vec ell} {scalar : ZMod ell}
    (nz : vec ≠ 0) (act : mat.val.mulVec vec = scalar • vec) (unit : GeneralLinearGroup.det mat = 1)
    (ne : fixed ≠ 0) (fix : mat.val.mulVec fixed = fixed) : scalar = 1 := by
  have one : mat.val.det = 1 := congrArg Units.val unit
  have eq := eigen_equation nz act
  have trace := eigen_equation (mat := mat) (scalar := 1) ne (by rwa [one_smul])
  rw [one] at eq trace
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination eq - scalar * trace

def InertiaVector (ell : ℕ) [Fact ell.Prime] (prime : Nat.Primes) : Prop :=
  ∀ emb : qbar →+* Qpbar prime.val, ∀ elem ∈ inertia prime.val, ∃ vec : Vec ell, vec ≠ 0 ∧
    (linearRep ell (resQ emb elem)).val.mulVec vec = vec

def AtLevel (ell : ℕ) [hp : Fact ell.Prime] : Prop :=
  ∀ vec : Vec ell, vec ≠ 0 → ∀ character, ActsOn vec character →
    CleanAt character ⟨ell,hp.out⟩ ∨
      CleanAt ((GeneralLinearGroup.det.comp (linearRep ell)) / character) ⟨ell,hp.out⟩

theorem irreducible_of_local (away : ∀ prime : Nat.Primes, prime.val ≠ ell → InertiaVector ell prime)
    (level : AtLevel ell) : ∀ vec : Vec ell, vec ≠ 0 → ¬ StableVector vec := by
  intro vec nz stable
  obtain ⟨character,lc,act⟩ := line_character nz stable
  let det := GeneralLinearGroup.det.comp (linearRep ell)
  have clean (prime : Nat.Primes) (diff : prime.val ≠ ell) :
      CleanAt character prime ∧ CleanAt (det / character) prime := by
    have det_one : CleanAt det prime := by
      intro emb elem mem
      rw [show det = GeneralLinearGroup.det.comp (linearRep ell) from rfl,MonoidHom.comp_apply,det_linear]
      exact modCyc_inertia emb mem (fun dvd => diff ((Nat.prime_dvd_prime_iff_eq prime.property hp.out).mp dvd))
    have trivialChar : CleanAt character prime := by
      intro emb elem mem
      obtain ⟨fixed,ne,fix⟩ := away prime diff emb elem mem
      exact Units.ext (eigen_one_of_fixed nz (act _) (det_one emb elem mem) ne fix)
    refine ⟨trivialChar,fun emb elem mem => ?_⟩
    rw [MonoidHom.div_apply,det_one emb elem mem,trivialChar emb elem mem,div_one]
  obtain ⟨elem,noFix⟩ := no_universal_eigenvalue ell
  rcases level vec nz character act with localOne | localOther
  · have globalOne : ∀ prime, CleanAt character prime := by
      intro prime
      by_cases same : prime.val = ell
      · rwa [show prime = ⟨ell,hp.out⟩ from Subtype.ext same]
      exact (clean prime same).1
    have eq := act elem
    rw [unramified_trivial character lc globalOne elem,Units.val_one,one_smul] at eq
    exact nz (noFix vec eq)
  · have globalOther : ∀ prime, CleanAt (det / character) prime := by
      intro prime
      by_cases same : prime.val = ell
      · rw [show prime = ⟨ell,hp.out⟩ from Subtype.ext same]
        exact localOther
      exact (clean prime same).2
    have cont : IsLocallyConstant det := (linear_lc ell).comp GeneralLinearGroup.det
    have eq := unramified_trivial (det / character) (cont.div lc) globalOther elem
    rw [MonoidHom.div_apply,div_eq_one] at eq
    have eigen := act elem
    rw [← eq] at eigen
    obtain ⟨fixed,ne,fix⟩ := fixed_of_det_eigen (mat := linearRep ell elem) nz eigen
    exact ne (noFix fixed fix)

theorem clean_vector {prime : Nat.Primes} (good : prime.val ∉ badSet ell) : InertiaVector ell prime := by
  intro emb elem mem
  obtain ⟨vec,nz⟩ := exists_ne (0 : Vec ell)
  refine ⟨vec,nz,?_⟩
  apply torsion_inj
  rw [linear_spec]
  apply inertia_fixes emb good elem mem
  rw [torsion_zero,map_zero]

def BadInertia (ell : ℕ) [Fact ell.Prime] : Prop :=
  ∀ prime : Nat.Primes, prime.val ≠ ell → prime.val ∈ model.Δ.natAbs.primeFactors →
    InertiaVector ell prime ∧ ∃ emb : qbar →+* Qpbar prime.val,
      ∃ elem ∈ inertia prime.val, linearRep ell (resQ emb elem) ≠ 1

theorem bad_prime_witness (ell : ℕ) : ∃ prime : Nat.Primes,
    prime.val ≠ ell ∧ prime.val ∈ model.Δ.natAbs.primeFactors := by
  obtain ⟨first,hf,df⟩ := Nat.exists_prime_and_dvd (n := 3527) (by decide)
  obtain ⟨second,hs,ds⟩ := Nat.exists_prime_and_dvd (n := 518717629) (by decide)
  have coprime : Nat.Coprime 3527 518717629 := by decide
  by_cases eq : first = ell
  · subst ell
    have diff : second ≠ first := by
      intro same
      subst second
      exact hf.not_dvd_one (coprime.gcd_eq_one ▸ Nat.dvd_gcd df ds)
    refine ⟨⟨second,hs⟩,diff,?_⟩
    rw [Nat.mem_primeFactors,discriminant]
    exact ⟨hs,dvd_mul_of_dvd_right ds 3527,by decide⟩
  · refine ⟨⟨first,hf⟩,eq,?_⟩
    rw [Nat.mem_primeFactors,discriminant]
    exact ⟨hf,dvd_mul_of_dvd_left df 518717629,by decide⟩

theorem full_at_of_local (bad : BadInertia ell) (level : AtLevel ell) :
    Function.Surjective (linearRep ell) := by
  obtain ⟨prime,diff,divides⟩ := bad_prime_witness ell
  obtain ⟨fixed,emb,elem,mem,ne⟩ := bad prime diff divides
  apply full_of_special
  · refine ⟨linearRep ell (resQ emb elem),⟨_,rfl⟩,ne,?_,fixed emb elem mem⟩
    rw [det_linear]
    exact modCyc_inertia emb mem (fun dvd => diff ((Nat.prime_dvd_prime_iff_eq prime.property hp.out).mp dvd))
  · refine irreducible_of_local ?_ level
    intro place away
    by_cases inside : place.val ∈ model.Δ.natAbs.primeFactors
    · exact (bad place away inside).1
    · exact clean_vector (fun hit => (Finset.mem_insert.mp hit).elim away inside)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
