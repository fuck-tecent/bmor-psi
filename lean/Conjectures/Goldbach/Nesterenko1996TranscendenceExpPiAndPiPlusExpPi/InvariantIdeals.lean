import Mathlib
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Eisenstein
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.FuncIndep
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.InvariantIdealsAux

/-!
# Classification of `DRam`-invariant and `D̃`-invariant prime ideals

Proves:
1. `DRam_invariant_prime_contains_delta`: Every nonzero `DRam`-invariant prime ideal
   `𝔮 ⊂ ℂ[x₁, x₂, x₃]` contains `Δ = X 1 ^ 3 - X 2 ^ 2`.
2. `Dtilde_invariant_homog_prime_contains_delta`: Every nonzero `D̃`-invariant homogeneous
   prime ideal `𝔭 ⊂ ℂ[z][X₀, X₁, X₂, X₃]` with `𝔭 ∩ ℂ[z] = ⊥` and `X₀ ∉ 𝔭` contains
   `Δ̃ = X 2 ^ 3 - X 0 * X 3 ^ 2`.
-/

namespace Nesterenko1996

noncomputable section

open Complex Real Filter Topology BigOperators
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries

/-- If a nonzero `p ∈ ℂ[X]` annihilates `x` in a `ℂ`-algebra domain `B`, then `x ∈ ℂ`. -/
private lemma exists_algebraMap_eq_of_aeval_eq_zero {B : Type*} [CommRing B] [IsDomain B]
    [Algebra ℂ B] {x : B} {p : Polynomial ℂ} (hp : p ≠ 0) (heval : Polynomial.aeval x p = 0) :
    ∃ c : ℂ, x = algebraMap ℂ B c := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hdeg : p.natDegree = 0
    · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc0 : p.coeff 0 ≠ 0 := fun h0 => hp (by rw [hpC, h0, map_zero])
      rw [hpC, Polynomial.aeval_C] at heval
      exact False.elim (hc0 ((algebraMap ℂ B).injective (by simpa using heval)))
    · have hdeg_ne : p.degree ≠ 0 := by
        intro h0
        exact hdeg (Polynomial.natDegree_eq_of_degree_eq_some h0)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hdeg_ne
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hq0 : q ≠ 0 := fun h0 => hp (by rw [hq, h0, mul_zero])
      have hlin_ne : Polynomial.X - Polynomial.C c ≠ 0 := Polynomial.X_sub_C_ne_zero c
      have hqdeg : q.natDegree < n := by
        rw [← hn, hq, Polynomial.natDegree_mul hlin_ne hq0, Polynomial.natDegree_X_sub_C]
        omega
      rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at heval
      rcases mul_eq_zero.mp heval with hxc | hqe
      · exact ⟨c, sub_eq_zero.mp hxc⟩
      · exact ih q.natDegree hqdeg hq0 hqe rfl

/-- Universal pseudo-division over any integral domain `A`. -/
private lemma poly_pseudodiv {A : Type*} [CommRing A] [IsDomain A]
    (g h : Polynomial A) (_hh : h ≠ 0) :
    ∃ (k : ℕ) (q r : Polynomial A),
      Polynomial.C (h.leadingCoeff ^ k) * g = q * h + r ∧
      (r = 0 ∨ r.natDegree < h.natDegree) := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hg0 : g = 0
    · exact ⟨0, 0, 0, by simp [hg0], Or.inl rfl⟩
    · by_cases hlt : g.natDegree < h.natDegree
      · exact ⟨0, 0, g, by simp, Or.inr hlt⟩
      · have hle : h.natDegree ≤ g.natDegree := Nat.le_of_not_lt hlt
        let d : ℕ := g.natDegree - h.natDegree
        let g' : Polynomial A :=
          Polynomial.C h.leadingCoeff * g -
            Polynomial.C g.leadingCoeff * Polynomial.X ^ d * h
        have hrel : Polynomial.C h.leadingCoeff * g =
            (Polynomial.C g.leadingCoeff * Polynomial.X ^ d) * h + g' := by
          dsimp [g']; ring
        by_cases hg'0 : g' = 0
        · exact ⟨1, Polynomial.C g.leadingCoeff * Polynomial.X ^ d, 0,
            by simpa [hg'0] using hrel, Or.inl rfl⟩
        · have hg'_deg : g'.natDegree < n := by
            rw [← hn]
            have hcoeff : ∀ m ≥ g.natDegree, g'.coeff m = 0 := by
              intro m hm
              dsimp [g']
              rw [Polynomial.coeff_C_mul]
              have hterm : (Polynomial.C g.leadingCoeff * Polynomial.X ^ d * h).coeff m =
                  g.leadingCoeff * h.coeff (m - d) := by
                rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
                have hdm : d ≤ m := by omega
                rw [ite_eq_left_iff.mpr (fun h => False.elim (h hdm))]
              rw [hterm]
              rcases eq_or_lt_of_le hm with rfl | hgt
              · have hsub : g.natDegree - d = h.natDegree := by omega
                rw [hsub, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree, mul_comm, sub_self]
              · have h1 : g.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
                have h2 : h.coeff (m - d) = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                rw [h1, h2, mul_zero, mul_zero, sub_self]
            by_contra hge
            have hge' : g.natDegree ≤ g'.natDegree := Nat.le_of_not_lt hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hg'0 (hcoeff g'.natDegree hge')
          obtain ⟨k, q, r, hEq, hr⟩ := ih g'.natDegree hg'_deg g' rfl
          refine ⟨k + 1, q + Polynomial.C (h.leadingCoeff ^ k * g.leadingCoeff) * Polynomial.X ^ d, r, ?_, hr⟩
          calc Polynomial.C (h.leadingCoeff ^ (k + 1)) * g
              = Polynomial.C (h.leadingCoeff ^ k) * (Polynomial.C h.leadingCoeff * g) := by
                rw [pow_succ, map_mul, mul_assoc]
            _ = Polynomial.C (h.leadingCoeff ^ k) *
                  ((Polynomial.C g.leadingCoeff * Polynomial.X ^ d) * h + g') := by rw [hrel]
            _ = Polynomial.C (h.leadingCoeff ^ k) *
                  (Polynomial.C g.leadingCoeff * Polynomial.X ^ d) * h +
                  Polynomial.C (h.leadingCoeff ^ k) * g' := by ring
            _ = (q + Polynomial.C (h.leadingCoeff ^ k * g.leadingCoeff) * Polynomial.X ^ d) * h + r := by
                rw [hEq, map_mul]; ring

/-- Pseudo-division in a prime ideal `K` by a minimal-degree nonzero element `m ∈ K`. -/
private lemma exists_pseudodiv_of_mem_ker {A : Type*} [CommRing A] [IsDomain A]
    {K : Ideal (Polynomial A)} {m : Polynomial A} (hmK : m ∈ K) (hm0 : m ≠ 0)
    (hmin : ∀ g ∈ K, g ≠ 0 → m.natDegree ≤ g.natDegree) {g : Polynomial A} (hgK : g ∈ K) :
    ∃ (k : ℕ) (q : Polynomial A), Polynomial.C (m.leadingCoeff ^ k) * g = q * m := by
  obtain ⟨k, q, r, hEq, hr⟩ := poly_pseudodiv g m hm0
  have hrK : r ∈ K := by
    have : r = Polynomial.C (m.leadingCoeff ^ k) * g - q * m := by linear_combination -hEq
    rw [this]
    exact K.sub_mem (K.mul_mem_left _ hgK) (K.mul_mem_left _ hmK)
  have hr0 : r = 0 := by
    rcases hr with rfl | hlt
    · rfl
    · by_contra hne
      exact Nat.not_lt_of_ge (hmin r hrK hne) hlt
  exact ⟨k, q, by simpa [hr0] using hEq⟩

/-- Elementary Bezout relation: if `f ∉ K` and `m ∈ K \ {0}` has minimal degree in a prime ideal `K`
with `K ∩ A = ⊥`, then `∃ u v, ∃ t ≠ 0, u * f + v * m = C t`. -/
private lemma exists_bezout_of_not_mem_ker {A : Type*} [CommRing A] [IsDomain A]
    {K : Ideal (Polynomial A)} (hK : K.IsPrime)
    (hK_const : ∀ a : A, Polynomial.C a ∈ K → a = 0)
    {m : Polynomial A} (hmK : m ∈ K) (hm0 : m ≠ 0)
    (hmin : ∀ g ∈ K, g ≠ 0 → m.natDegree ≤ g.natDegree)
    {f : Polynomial A} (hfK : f ∉ K) :
    ∃ (u v : Polynomial A) (t : A), t ≠ 0 ∧ u * f + v * m = Polynomial.C t := by
  classical
  let I : Ideal (Polynomial A) := Ideal.span ({f, m} : Set (Polynomial A))
  let S : Set ℕ := {n | ∃ h ∈ I, h ≠ 0 ∧ h.natDegree = n}
  have hSne : S.Nonempty := ⟨m.natDegree, m, Ideal.subset_span (by simp), hm0, rfl⟩
  obtain ⟨h, hhI, hh0, hhdeg⟩ := Nat.find_spec hSne
  have hhmin : ∀ g ∈ I, g ≠ 0 → h.natDegree ≤ g.natDegree := by
    intro g hgI hg0
    rw [hhdeg]
    exact Nat.find_min' hSne ⟨g, hgI, hg0, rfl⟩
  have hdeg0 : h.natDegree = 0 := by
    by_contra hpos
    have hpos' : 0 < h.natDegree := Nat.pos_of_ne_zero hpos
    obtain ⟨k1, q1, r1, hEq1, hr1⟩ := poly_pseudodiv m h hh0
    have hr1I : r1 ∈ I := by
      have : r1 = Polynomial.C (h.leadingCoeff ^ k1) * m - q1 * h := by linear_combination -hEq1
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ (Ideal.subset_span (by simp))) (I.mul_mem_left _ hhI)
    have hr1_0 : r1 = 0 := by
      rcases hr1 with rfl | hlt
      · rfl
      · by_contra hne; exact Nat.not_lt_of_ge (hhmin r1 hr1I hne) hlt
    rw [hr1_0, add_zero] at hEq1
    have hq1hK : q1 * h ∈ K := by rw [← hEq1]; exact K.mul_mem_left _ hmK
    rcases hK.mem_or_mem hq1hK with hq1K | hhK
    · have hq1_ne : q1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hEq1
        have hlc : h.leadingCoeff ^ k1 ≠ 0 := pow_ne_zero k1 (Polynomial.leadingCoeff_ne_zero.mpr hh0)
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hlc) hm0 hEq1
      have hq1_ge : m.natDegree ≤ q1.natDegree := hmin q1 hq1K hq1_ne
      have hdeg_eq : m.natDegree = q1.natDegree + h.natDegree := by
        have hlc : h.leadingCoeff ^ k1 ≠ 0 := pow_ne_zero k1 (Polynomial.leadingCoeff_ne_zero.mpr hh0)
        have h1 : (Polynomial.C (h.leadingCoeff ^ k1) * m).natDegree = m.natDegree := by
          rw [Polynomial.natDegree_C_mul hlc]
        rw [← h1, hEq1, Polynomial.natDegree_mul hq1_ne hh0]
      omega
    · obtain ⟨k2, q2, r2, hEq2, hr2⟩ := poly_pseudodiv f h hh0
      have hr2I : r2 ∈ I := by
        have : r2 = Polynomial.C (h.leadingCoeff ^ k2) * f - q2 * h := by linear_combination -hEq2
        rw [this]
        exact I.sub_mem (I.mul_mem_left _ (Ideal.subset_span (by simp))) (I.mul_mem_left _ hhI)
      have hr2_0 : r2 = 0 := by
        rcases hr2 with rfl | hlt
        · rfl
        · by_contra hne; exact Nat.not_lt_of_ge (hhmin r2 hr2I hne) hlt
      rw [hr2_0, add_zero] at hEq2
      have hcfK : Polynomial.C (h.leadingCoeff ^ k2) * f ∈ K := by
        rw [hEq2]; exact K.mul_mem_left _ hhK
      rcases hK.mem_or_mem hcfK with hcK | hfK'
      · exact pow_ne_zero k2 (Polynomial.leadingCoeff_ne_zero.mpr hh0) (hK_const _ hcK)
      · exact hfK hfK'
  have hhC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have ht0 : h.coeff 0 ≠ 0 := fun h0 => hh0 (by rw [hhC, h0, map_zero])
  have hhmem : h ∈ Ideal.span ({f, m} : Set (Polynomial A)) := hhI
  rw [Ideal.mem_span_pair] at hhmem
  obtain ⟨u, v, huv⟩ := hhmem
  exact ⟨u, v, h.coeff 0, ht0, by rw [← hhC]; simpa [smul_eq_mul] using huv⟩

/-- `R`-algebra hom `Polynomial A →ₐ[R] B` extending `f : A →ₐ[R] B` and sending `X ↦ y`. -/
private def polyEvalAlgHom {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (y : B) : Polynomial A →ₐ[R] B :=
  { Polynomial.eval₂RingHom f.toRingHom y with
    commutes' := fun r => by
      change Polynomial.eval₂ f.toRingHom y (Polynomial.C (algebraMap R A r)) = algebraMap R B r
      rw [Polynomial.eval₂_C]
      exact f.commutes r }

private lemma polyEvalAlgHom_C {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (y : B) (a : A) :
    polyEvalAlgHom f y (Polynomial.C a) = f a :=
  Polynomial.eval₂_C _ _

private lemma polyEvalAlgHom_X {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (y : B) :
    polyEvalAlgHom f y Polynomial.X = y :=
  Polynomial.eval₂_X _ _

/-- Constructible-image specialization: for any finitely generated `ℂ`-subalgebra
`A = ℂ[ι(X), S]` inside a domain `B` (with `ι : ℂ[T] ↪ B`) and any nonzero `a ∈ A`,
there is a nonzero `P ∈ ℂ[T]` such that every `c ∈ ℂ` with `P(c) ≠ 0` lifts to a `ℂ`-algebra
hom `ψ : A →ₐ[ℂ] ℂ` sending `ι(X) ↦ c` and `a ↦ nonzero`. -/
private lemma exists_algHom_subalgebra_adjoin {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (ι : Polynomial ℂ →ₐ[ℂ] B) (hι : Function.Injective ι) :
    ∀ (S : Finset B) (a : Algebra.adjoin ℂ (insert (ι Polynomial.X) (S : Set B))),
      a ≠ 0 →
      ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ c : ℂ, P.eval c ≠ 0 →
        ∃ ψ : Algebra.adjoin ℂ (insert (ι Polynomial.X) (S : Set B)) →ₐ[ℂ] ℂ,
          ψ ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = c ∧ ψ a ≠ 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    let A := Algebra.adjoin ℂ (insert (ι Polynomial.X) ((∅ : Finset B) : Set B))
    have hι_mem : ∀ p : Polynomial ℂ, ι p ∈ A := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hC : ι (Polynomial.C r) = algebraMap ℂ B r := by
          simpa [Polynomial.algebraMap_eq] using ι.commutes r
        rw [hC]
        exact A.mul_mem (A.algebraMap_mem r) (A.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)
    let ι' : Polynomial ℂ →ₐ[ℂ] A := ι.codRestrict A hι_mem
    have hι'_inj : Function.Injective ι' := fun p q hpq =>
      hι (congrArg Subtype.val hpq)
    have hι'_surj : Function.Surjective ι' := by
      intro x
      have hle : A ≤ ι'.range.map A.val := by
        refine Algebra.adjoin_le ?_
        rintro z hz
        simp only [Finset.coe_empty, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hz
        subst hz
        exact ⟨⟨ι Polynomial.X, hι_mem Polynomial.X⟩, ⟨Polynomial.X, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hle x.2
      obtain ⟨p, rfl⟩ := hy
      exact ⟨p, Subtype.ext hyx⟩
    let e : Polynomial ℂ ≃ₐ[ℂ] A := AlgEquiv.ofBijective ι' ⟨hι'_inj, hι'_surj⟩
    let Q : Polynomial ℂ := e.symm a
    have hQ0 : Q ≠ 0 := fun h0 => ha (by
      have := congrArg e h0; simpa [Q] using this)
    refine ⟨Q, hQ0, fun c hc => ?_⟩
    refine ⟨(Polynomial.aeval c).comp e.symm.toAlgHom, ?_, ?_⟩
    · have hX : e Polynomial.X = ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ := rfl
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hX, e.symm_apply_apply,
        Polynomial.aeval_X]
    · simpa [Q, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hc
  | insert y S' hy ih =>
    intro a ha
    let A' := Algebra.adjoin ℂ (insert (ι Polynomial.X) (S' : Set B))
    let A := Algebra.adjoin ℂ (insert (ι Polynomial.X) ((insert y S' : Finset B) : Set B))
    have hle : A' ≤ A := Algebra.adjoin_mono (by
      intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz ⊢
      tauto)
    let inc : A' →ₐ[ℂ] A := Subalgebra.inclusion hle
    have hinc_inj : Function.Injective inc := fun u v huv =>
      Subtype.ext (congrArg (Subtype.val : A → B) huv)
    let yA : A := ⟨y, Algebra.subset_adjoin (by simp)⟩
    let ev : Polynomial A' →ₐ[ℂ] A := polyEvalAlgHom inc yA
    have hev_surj : Function.Surjective ev := by
      intro x
      have hA_le : A ≤ ev.range.map A.val := by
        refine Algebra.adjoin_le ?_
        rintro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
        rcases hz with rfl | rfl | hzS'
        · refine ⟨inc ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩,
            ⟨Polynomial.C _, polyEvalAlgHom_C _ _ _⟩, rfl⟩
        · exact ⟨yA, ⟨Polynomial.X, polyEvalAlgHom_X _ _⟩, rfl⟩
        · refine ⟨inc ⟨z, Algebra.subset_adjoin (Set.mem_insert_of_mem _ hzS')⟩,
            ⟨Polynomial.C _, polyEvalAlgHom_C _ _ _⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hA_le x.2
      obtain ⟨p, rfl⟩ := hz
      exact ⟨p, Subtype.ext hzx⟩
    let K : Ideal (Polynomial A') := RingHom.ker ev.toRingHom
    have hK_prime : K.IsPrime := RingHom.ker_isPrime ev.toRingHom
    have hK_const : ∀ u : A', Polynomial.C u ∈ K → u = 0 := fun u hu => by
      have h0 : ev (Polynomial.C u) = 0 := hu
      rw [polyEvalAlgHom_C] at h0
      exact hinc_inj (by rwa [map_zero])
    by_cases hKbot : K = ⊥
    · have hev_inj : Function.Injective ev :=
        (RingHom.injective_iff_ker_eq_bot (f := ev.toRingHom)).mpr hKbot
      let e : Polynomial A' ≃ₐ[ℂ] A := AlgEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩
      let f : Polynomial A' := e.symm a
      have hf0 : f ≠ 0 := fun h0 => ha (by have := congrArg e h0; simpa [f] using this)
      let b : A' := f.leadingCoeff
      have hb0 : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      obtain ⟨P, hP0, hP⟩ := ih b hb0
      refine ⟨P, hP0, fun c hc => ?_⟩
      obtain ⟨ψ', hψ'X, hψ'b⟩ := hP c hc
      let fc : Polynomial ℂ := f.map ψ'.toRingHom
      have hfc0 : fc ≠ 0 := by
        intro h0
        have hcdeg := congrArg (fun p : Polynomial ℂ => p.coeff f.natDegree) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hcdeg
        exact hψ'b hcdeg
      obtain ⟨w, hw⟩ : ∃ w : ℂ, fc.eval w ≠ 0 := by
        by_contra hall
        push Not at hall
        have hfin : (fc.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
        have huniv : (Set.univ : Set ℂ) ⊆ (fc.roots.toFinset : Set ℂ) := fun z _ => by
          simp [Polynomial.mem_roots hfc0, hall z]
        exact Set.infinite_univ (hfin.subset huniv)
      let ψ : A →ₐ[ℂ] ℂ := (polyEvalAlgHom ψ' w).comp e.symm.toAlgHom
      refine ⟨ψ, ?_, ?_⟩
      · have hX : e (Polynomial.C ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) =
            ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :=
          polyEvalAlgHom_C inc yA _
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hX, e.symm_apply_apply,
          polyEvalAlgHom_C, hψ'X]
      · have hfa : ψ a = fc.eval w := by
          change Polynomial.eval₂ ψ'.toRingHom w f = (f.map ψ'.toRingHom).eval w
          rw [Polynomial.eval₂_eq_eval_map]
        rw [hfa]; exact hw
    · obtain ⟨g0, hg0K, hg0_ne⟩ : ∃ g0 ∈ K, g0 ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hKbot (eq_bot_iff.mpr fun g hg => by simpa using hnone g hg)
      let Sdeg : Set ℕ := {n | ∃ g ∈ K, g ≠ 0 ∧ g.natDegree = n}
      have hSdeg_ne : Sdeg.Nonempty := ⟨g0.natDegree, g0, hg0K, hg0_ne, rfl⟩
      obtain ⟨m, hmK, hm0, hmdeg⟩ := Nat.find_spec hSdeg_ne
      have hmin : ∀ g ∈ K, g ≠ 0 → m.natDegree ≤ g.natDegree := fun g hgK hg0 => by
        rw [hmdeg]; exact Nat.find_min' hSdeg_ne ⟨g, hgK, hg0, rfl⟩
      have hm_pos : 0 < m.natDegree := by
        by_contra h0
        have hm0' : m.natDegree = 0 := by omega
        have hmC : m = Polynomial.C (m.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0'
        have hc0 := hK_const (m.coeff 0) (hmC ▸ hmK)
        exact hm0 (by rw [hmC, hc0, map_zero])
      obtain ⟨f, hf⟩ := hev_surj a
      have hfK : f ∉ K := fun hfmem => ha (by rw [← hf]; exact hfmem)
      obtain ⟨u, v, t, ht0, huv⟩ := exists_bezout_of_not_mem_ker hK_prime hK_const hmK hm0 hmin hfK
      let b : A' := m.leadingCoeff * t
      have hb0 : b ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hm0) ht0
      obtain ⟨P, hP0, hP⟩ := ih b hb0
      refine ⟨P, hP0, fun c hc => ?_⟩
      obtain ⟨ψ', hψ'X, hψ'b⟩ := hP c hc
      have hψ'lc : ψ' m.leadingCoeff ≠ 0 := fun h0 => hψ'b (by dsimp [b]; rw [map_mul, h0, zero_mul])
      have hψ't : ψ' t ≠ 0 := fun h0 => hψ'b (by dsimp [b]; rw [map_mul, h0, mul_zero])
      let mc : Polynomial ℂ := m.map ψ'.toRingHom
      have hmc_deg : m.natDegree ≤ mc.natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
        exact hψ'lc
      have hmc_deg_ne : mc.degree ≠ 0 := by
        intro h0
        have h0' : mc.degree = ((0 : ℕ) : WithBot ℕ) := h0
        have := Polynomial.natDegree_eq_of_degree_eq_some h0'
        omega
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root mc hmc_deg_ne
      let ψtilde : Polynomial A' →ₐ[ℂ] ℂ := polyEvalAlgHom ψ' w
      have hψtilde_m : ψtilde m = 0 := by
        change Polynomial.eval₂ ψ'.toRingHom w m = 0
        rw [Polynomial.eval₂_eq_eval_map]
        exact hw
      have hker_le : K ≤ RingHom.ker ψtilde.toRingHom := by
        intro g hgK
        obtain ⟨k, q, hEq⟩ := exists_pseudodiv_of_mem_ker hmK hm0 hmin hgK
        have h1 := congrArg ψtilde hEq
        rw [map_mul, map_mul, polyEvalAlgHom_C, map_pow, hψtilde_m, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero k hψ'lc)
      let eQ : (Polynomial A' ⧸ K) ≃ₐ[ℂ] A := Ideal.quotientKerAlgEquivOfSurjective hev_surj
      let ψQ : (Polynomial A' ⧸ K) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ K ψtilde hker_le
      let ψ : A →ₐ[ℂ] ℂ := ψQ.comp eQ.symm.toAlgHom
      have hψ_ev : ∀ g : Polynomial A', ψ (ev g) = ψtilde g := fun g => by
        have heq : eQ (Ideal.Quotient.mk K g) = ev g := rfl
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← heq, eQ.symm_apply_apply]
        rfl
      refine ⟨ψ, ?_, ?_⟩
      · have hX : ev (Polynomial.C ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) =
            ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :=
          polyEvalAlgHom_C inc yA _
        rw [← hX, hψ_ev, polyEvalAlgHom_C, hψ'X]
      · intro hψa0
        have h1 := congrArg ψtilde huv
        rw [map_add, map_mul, map_mul, hψtilde_m, mul_zero, add_zero, polyEvalAlgHom_C] at h1
        have h2 : ψtilde f = 0 := by rw [← hψ_ev f, hf]; exact hψa0
        rw [h2, mul_zero] at h1
        exact hψ't h1.symm

/-- Every nonzero `DRam`-invariant prime ideal `𝔮 ⊂ ℂ[x₁, x₂, x₃]` contains
`Δ = X 1 ^ 3 - X 2 ^ 2`. -/
theorem DRam_invariant_prime_contains_delta (𝔮 : Ideal (MvPolynomial (Fin 3) ℂ))
    (hprime : 𝔮.IsPrime) (hne : 𝔮 ≠ ⊥)
    (hinv : ∀ f ∈ 𝔮, DRam f ∈ 𝔮) :
    MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 2 ∈ 𝔮 := by
  classical
  by_contra hDelta
  let Δ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 2
  have hDRam_X1_3 : DRam (MvPolynomial.X 1 ^ 3) =
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 3 =
        MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 1) by ring]
    simp only [Derivation.leibniz, smul_eq_mul, DRam_X1]
    have h3 : (MvPolynomial.C ((3 : ℂ)⁻¹) : MvPolynomial (Fin 3) ℂ) * 3 = 1 := by
      rw [show (3 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (3 : ℂ) from (map_ofNat _ 3).symm,
        ← map_mul]; norm_num
    linear_combination (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) * h3
  have hDRam_X2_2 : DRam (MvPolynomial.X 2 ^ 2) =
      MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    rw [pow_two, Derivation.leibniz, smul_eq_mul, DRam_X2]
    have h2 : (MvPolynomial.C ((2 : ℂ)⁻¹) : MvPolynomial (Fin 3) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (2 : ℂ) from (map_ofNat _ 2).symm,
        ← map_mul]; norm_num
    linear_combination (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) * h2
  have hDRam_Delta : DRam Δ = MvPolynomial.X 0 * Δ := by
    dsimp [Δ]; rw [map_sub, hDRam_X1_3, hDRam_X2_2]; ring
  -- Rule out any constant `j`-value `X 1 ^ 3 - C c * Δ ∈ 𝔮`.
  have hno_const : ∀ c : ℂ, MvPolynomial.X 1 ^ 3 - MvPolynomial.C c * Δ ∉ 𝔮 := by
    intro c hc
    have hD := hinv _ hc
    have hcalc : DRam (MvPolynomial.X 1 ^ 3 - MvPolynomial.C c * Δ) -
        MvPolynomial.X 0 * (MvPolynomial.X 1 ^ 3 - MvPolynomial.C c * Δ) =
        -(MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) := by
      rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show DRam (MvPolynomial.C c) = 0 from Derivation.map_algebraMap DRam c,
        mul_zero, add_zero, hDRam_X1_3, hDRam_Delta]
      ring
    have hprod : MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ∈ 𝔮 := by
      have hneg := 𝔮.sub_mem hD (𝔮.mul_mem_left (MvPolynomial.X 0) hc)
      rw [hcalc] at hneg
      simpa using 𝔮.neg_mem hneg
    have h12 : MvPolynomial.X 1 ∈ 𝔮 ∨ MvPolynomial.X 2 ∈ 𝔮 := by
      rcases hprime.mem_or_mem hprod with h1 | h2
      · exact Or.inl (hprime.mem_of_pow_mem 2 h1)
      · exact Or.inr h2
    have hboth : MvPolynomial.X 1 ∈ 𝔮 ∧ MvPolynomial.X 2 ∈ 𝔮 := by
      rcases h12 with h1 | h2
      · refine ⟨h1, ?_⟩
        have hD1 := hinv _ h1
        rw [DRam_X1] at hD1
        have h3 : (MvPolynomial.C (3 : ℂ) : MvPolynomial (Fin 3) ℂ) *
            ((MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2) *
              MvPolynomial.C ((3 : ℂ)⁻¹)) =
            MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 := by
          rw [mul_comm _ (MvPolynomial.C ((3 : ℂ)⁻¹)), ← mul_assoc, ← map_mul]; norm_num
        have hsub : MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ∈ 𝔮 := by
          rw [← h3]; exact 𝔮.mul_mem_left _ hD1
        have hneg : -(MvPolynomial.X 2) ∈ 𝔮 := by
          have := 𝔮.sub_mem hsub (𝔮.mul_mem_left (MvPolynomial.X 0) h1)
          simpa using this
        simpa using 𝔮.neg_mem hneg
      · refine ⟨?_, h2⟩
        have hD2 := hinv _ h2
        rw [DRam_X2] at hD2
        have h2c : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) *
            ((MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) *
              MvPolynomial.C ((2 : ℂ)⁻¹)) =
            MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by
          rw [mul_comm _ (MvPolynomial.C ((2 : ℂ)⁻¹)), ← mul_assoc, ← map_mul]; norm_num
        have hsub : MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 ∈ 𝔮 := by
          rw [← h2c]; exact 𝔮.mul_mem_left _ hD2
        have hneg : -(MvPolynomial.X 1 ^ 2) ∈ 𝔮 := by
          have := 𝔮.sub_mem hsub (𝔮.mul_mem_left (MvPolynomial.X 0) h2)
          simpa using this
        exact hprime.mem_of_pow_mem 2 (by simpa using 𝔮.neg_mem hneg)
    exact hDelta (𝔮.sub_mem (𝔮.pow_mem_of_mem hboth.1 3 (by decide))
      (𝔮.pow_mem_of_mem hboth.2 2 (by decide)))
  -- Localize `R ⧸ 𝔮` at `Δ̄`.
  have : 𝔮.IsPrime := hprime
  let Qring := MvPolynomial (Fin 3) ℂ ⧸ 𝔮
  let qmk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Qring := Ideal.Quotient.mkₐ ℂ 𝔮
  let Δbar : Qring := qmk Δ
  have hΔbar_ne : Δbar ≠ 0 := fun h0 =>
    hDelta ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  let B := Localization.Away Δbar
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hΔbar_ne))
  let toB : Qring →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ Qring B
  let mkB : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] B := toB.comp qmk
  have htoB_inj : Function.Injective toB :=
    IsLocalization.injective B (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hΔbar_ne))
  let invΔ : B := IsLocalization.Away.invSelf Δbar
  have hΔinv : mkB Δ * invΔ = 1 := by
    change algebraMap Qring B Δbar * IsLocalization.Away.invSelf Δbar = 1
    exact IsLocalization.Away.mul_invSelf Δbar
  let J : B := mkB (MvPolynomial.X 1 ^ 3) * invΔ
  let ι : Polynomial ℂ →ₐ[ℂ] B := Polynomial.aeval J
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_aeval_eq_zero hp0 hp
    have hmul : mkB (MvPolynomial.X 1 ^ 3 - MvPolynomial.C c * Δ) = 0 := by
      have h1 : mkB (MvPolynomial.X 1 ^ 3) = J * mkB Δ := by
        dsimp [J]; rw [mul_assoc, mul_comm invΔ, hΔinv, mul_one]
      rw [map_sub, map_mul, h1, hc]
      have hC : mkB (MvPolynomial.C c) = algebraMap ℂ B c := by
        change mkB (algebraMap ℂ (MvPolynomial (Fin 3) ℂ) c) = _
        exact mkB.commutes c
      rw [hC, sub_self]
    have hq0 : qmk (MvPolynomial.X 1 ^ 3 - MvPolynomial.C c * Δ) = 0 :=
      htoB_inj (by simpa [mkB] using hmul)
    exact hno_const c ((Ideal.Quotient.eq_zero_iff_mem).mp hq0)
  let S : Finset B := {mkB (MvPolynomial.X 0), mkB (MvPolynomial.X 1), mkB (MvPolynomial.X 2), invΔ}
  let Asub : Subalgebra ℂ B := Algebra.adjoin ℂ (insert (ι Polynomial.X) (S : Set B))
  have hAtop : Asub = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨r, ⟨s0, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers Δbar) x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hmkB_mem : ∀ g : MvPolynomial (Fin 3) ℂ, mkB g ∈ Asub := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        have hC : mkB (MvPolynomial.C a) = algebraMap ℂ B a := mkB.commutes a
        rw [hC]; exact Asub.algebraMap_mem a
      | add p q hp hq => rw [map_add]; exact Asub.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        refine Asub.mul_mem hp (Algebra.subset_adjoin ?_)
        match i with
        | 0 => simp [S]
        | 1 => simp [S]
        | 2 => simp [S]
    have hinv_mem : invΔ ∈ Asub := Algebra.subset_adjoin (by simp [S])
    have hx_eq : x = mkB f * invΔ ^ k := by
      have hx' : x * mkB Δ ^ k = mkB f := by
        change x * algebraMap Qring B (qmk Δ) ^ k = algebraMap Qring B (Ideal.Quotient.mk 𝔮 f)
        simpa [Δbar, map_pow] using hx
      calc x = x * (mkB Δ * invΔ) ^ k := by rw [hΔinv, one_pow, mul_one]
        _ = (x * mkB Δ ^ k) * invΔ ^ k := by rw [mul_pow]; ring
        _ = mkB f * invΔ ^ k := by rw [hx']
    rw [hx_eq]
    exact Asub.mul_mem (hmkB_mem f) (Asub.pow_mem hinv_mem k)
  obtain ⟨P, hP0, hP⟩ := exists_algHom_subalgebra_adjoin ι hι_inj S 1 one_ne_zero
  obtain ⟨τ, hE4, hE6, hD0, hPτ⟩ := exists_tau_j_avoids_poly P hP0
  obtain ⟨ψA, hψJ, _⟩ := hP (E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2)) hPτ
  let topEq : B ≃ₐ[ℂ] Asub := (Subalgebra.topEquiv (R := ℂ) (A := B)).symm.trans
    (Subalgebra.equivOfEq ⊤ Asub hAtop.symm)
  let ψ : B →ₐ[ℂ] ℂ := ψA.comp topEq.toAlgHom
  have hψ_J : ψ J = E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
    have h1 : topEq J = ⟨ι Polynomial.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ := by
      apply Subtype.ext
      simp [topEq, ι]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1, hψJ]
  let a1 : ℂ := ψ (mkB (MvPolynomial.X 0))
  let a2 : ℂ := ψ (mkB (MvPolynomial.X 1))
  let a3 : ℂ := ψ (mkB (MvPolynomial.X 2))
  have heval_eq : ∀ f : MvPolynomial (Fin 3) ℂ,
      MvPolynomial.eval ![a1, a2, a3] f = ψ (mkB f) := by
    intro f
    change MvPolynomial.aeval ![a1, a2, a3] f = (ψ.comp mkB) f
    congr 1
    ext i
    match i with
    | 0 => simp [a1]
    | 1 => simp [a2]
    | 2 => simp [a3]
  have hDa : a2 ^ 3 - a3 ^ 2 ≠ 0 := by
    have h1 : ψ (mkB Δ) * ψ invΔ = 1 := by rw [← map_mul, hΔinv, map_one]
    have h2 : ψ (mkB Δ) = a2 ^ 3 - a3 ^ 2 := by
      rw [← heval_eq Δ]; simp [Δ]
    rw [h2] at h1
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hj_eq : a2 ^ 3 / (a2 ^ 3 - a3 ^ 2) = E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
    have h1 : ψ (mkB Δ) * ψ invΔ = 1 := by rw [← map_mul, hΔinv, map_one]
    have h2 : ψ (mkB Δ) = a2 ^ 3 - a3 ^ 2 := by rw [← heval_eq Δ]; simp [Δ]
    have h3 : ψ (mkB (MvPolynomial.X 1 ^ 3)) = a2 ^ 3 := by
      rw [← heval_eq]; simp
    have hinv_eq : ψ invΔ = (a2 ^ 3 - a3 ^ 2)⁻¹ := by
      rw [h2] at h1; exact eq_inv_of_mul_eq_one_right h1
    rw [← hψ_J]
    dsimp [J]
    rw [map_mul, h3, hinv_eq, div_eq_mul_inv]
  obtain ⟨d, c, hd, ha1, ha2, ha3⟩ := exists_scaling_params hE4 hE6 hD0 hDa hj_eq
  obtain ⟨F, hFmem, hF0⟩ : ∃ F ∈ 𝔮, F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (eq_bot_iff.mpr fun F hF => by simpa using hall F hF)
  have hF_iter : ∀ n : ℕ, (DRam^[n]) F ∈ 𝔮 := by
    intro n
    induction n with
    | zero => simpa using hFmem
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have hzero : ∀ n : ℕ, MvPolynomial.eval
      ![d⁻¹ ^ 2 * E2 τ - 12 * c * d⁻¹, d⁻¹ ^ 4 * E₄ τ, d⁻¹ ^ 6 * E₆ τ] ((DRam^[n]) F) = 0 := by
    intro n
    rw [ha1, ha2, ha3, heval_eq]
    have hq0 : qmk ((DRam^[n]) F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hF_iter n)
    change ψ (toB (qmk ((DRam^[n]) F))) = 0
    rw [hq0, map_zero, map_zero]
  exact hF0 (eval_DRam_iter_zero_imp_eq_zero hd hzero)

/-- The projective Ramanujan derivation `Dtilde` on `ℂ[z][X₀, X₁, X₂, X₃]`,
defined by transferring `mkDerivation ℂ` across `optionEquivRight ℂ (Fin 4)`. -/
def Dtilde : Derivation ℂ (MvPolynomial (Fin 4) (Polynomial ℂ)) (MvPolynomial (Fin 4) (Polynomial ℂ)) :=
  let e := MvPolynomial.optionEquivRight ℂ (Fin 4)
  let D0 : Derivation ℂ (MvPolynomial (Option (Fin 4)) ℂ) (MvPolynomial (Option (Fin 4)) ℂ) :=
    MvPolynomial.mkDerivation ℂ fun o =>
      e.symm (match o with
        | none => MvPolynomial.X 0 * MvPolynomial.C Polynomial.X
        | some 0 => 0
        | some 1 => MvPolynomial.C (Polynomial.C ((12 : ℂ)⁻¹)) *
            (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2)
        | some 2 => MvPolynomial.C (Polynomial.C ((3 : ℂ)⁻¹)) *
            (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 3)
        | some 3 => MvPolynomial.C (Polynomial.C ((2 : ℂ)⁻¹)) *
            (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2))
  { toLinearMap := e.toLinearMap.comp (D0.toLinearMap.comp e.symm.toLinearMap)
    map_one_eq_zero' := by simp
    leibniz' := fun a b => by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
        map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply] }

lemma Dtilde_C_X : Dtilde (MvPolynomial.C Polynomial.X) = MvPolynomial.X 0 * MvPolynomial.C Polynomial.X := by
  change (MvPolynomial.optionEquivRight ℂ (Fin 4)) _ = _
  have hnone : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.C Polynomial.X) =
      MvPolynomial.X none := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective
    simp
  simp [hnone]

lemma Dtilde_X0 : Dtilde (MvPolynomial.X 0) = 0 := by
  change (MvPolynomial.optionEquivRight ℂ (Fin 4)) _ = _
  have h0 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 0) =
      MvPolynomial.X (some 0) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective
    simp
  simp [h0]

lemma Dtilde_X1 : Dtilde (MvPolynomial.X 1) =
    MvPolynomial.C (Polynomial.C ((12 : ℂ)⁻¹)) *
      (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2) := by
  change (MvPolynomial.optionEquivRight ℂ (Fin 4)) _ = _
  have h1 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 1) =
      MvPolynomial.X (some 1) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective
    simp
  simp [h1]

lemma Dtilde_X2 : Dtilde (MvPolynomial.X 2) =
    MvPolynomial.C (Polynomial.C ((3 : ℂ)⁻¹)) *
      (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 3) := by
  change (MvPolynomial.optionEquivRight ℂ (Fin 4)) _ = _
  have h2 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 2) =
      MvPolynomial.X (some 2) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective
    simp
  simp [h2]

lemma Dtilde_X3 : Dtilde (MvPolynomial.X 3) =
    MvPolynomial.C (Polynomial.C ((2 : ℂ)⁻¹)) *
      (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2) := by
  change (MvPolynomial.optionEquivRight ℂ (Fin 4)) _ = _
  have h3 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 3) =
      MvPolynomial.X (some 3) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective
    simp
  simp [h3]

/-- Dehomogenization `ℂ[z][X₀, X₁, X₂, X₃] →ₐ[ℂ] (ℂ[x₁, x₂, x₃])[z]` setting `X₀ = 1`. -/
def dehomog : MvPolynomial (Fin 4) (Polynomial ℂ) →ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
  (MvPolynomial.aeval fun o : Option (Fin 4) =>
    match o with
    | none => Polynomial.X
    | some 0 => 1
    | some 1 => Polynomial.C (MvPolynomial.X 0)
    | some 2 => Polynomial.C (MvPolynomial.X 1)
    | some 3 => Polynomial.C (MvPolynomial.X 2)).comp
      (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm.toAlgHom

lemma dehomog_C (p : Polynomial ℂ) : dehomog (MvPolynomial.C p) = p.map MvPolynomial.C := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, Polynomial.map_add, hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    have hX : dehomog (MvPolynomial.C Polynomial.X) = Polynomial.X := by
      have hnone : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.C Polynomial.X) =
          MvPolynomial.X none := by
        apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective; simp
      simp [dehomog, hnone]
    have hCa : dehomog (MvPolynomial.C (Polynomial.C a)) = Polynomial.C (MvPolynomial.C a) := by
      change dehomog (algebraMap ℂ _ a) = algebraMap ℂ _ a
      exact dehomog.commutes a
    rw [hX, hCa]

lemma dehomog_X0 : dehomog (MvPolynomial.X 0) = 1 := by
  have h0 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 0) =
      MvPolynomial.X (some 0) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective; simp
  simp [dehomog, h0]

lemma dehomog_X1 : dehomog (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
  have h1 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 1) =
      MvPolynomial.X (some 1) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective; simp
  simp [dehomog, h1]

lemma dehomog_X2 : dehomog (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
  have h2 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 2) =
      MvPolynomial.X (some 2) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective; simp
  simp [dehomog, h2]

lemma dehomog_X3 : dehomog (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) := by
  have h3 : (MvPolynomial.optionEquivRight ℂ (Fin 4)).symm (MvPolynomial.X 3) =
      MvPolynomial.X (some 3) := by
    apply (MvPolynomial.optionEquivRight ℂ (Fin 4)).injective; simp
  simp [dehomog, h3]

lemma dehomog_surjective : Function.Surjective dehomog := by
  intro P
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨F, rfl⟩ := hf; obtain ⟨G, rfl⟩ := hg
    exact ⟨F + G, map_add _ _ _⟩
  | monomial n q =>
    have hq : ∃ G : MvPolynomial (Fin 4) (Polynomial ℂ), dehomog G = Polynomial.C q := by
      induction q using MvPolynomial.induction_on with
      | C a =>
        refine ⟨MvPolynomial.C (Polynomial.C a), ?_⟩
        rw [dehomog_C, Polynomial.map_C]
      | add u v hu hv =>
        obtain ⟨U, hU⟩ := hu; obtain ⟨V, hV⟩ := hv
        exact ⟨U + V, by rw [map_add, hU, hV, map_add]⟩
      | mul_X u i hu =>
        obtain ⟨U, hU⟩ := hu
        match i with
        | 0 => exact ⟨U * MvPolynomial.X 1, by rw [map_mul, hU, dehomog_X1, map_mul]⟩
        | 1 => exact ⟨U * MvPolynomial.X 2, by rw [map_mul, hU, dehomog_X2, map_mul]⟩
        | 2 => exact ⟨U * MvPolynomial.X 3, by rw [map_mul, hU, dehomog_X3, map_mul]⟩
    obtain ⟨G, hG⟩ := hq
    refine ⟨G * MvPolynomial.C (Polynomial.X ^ n), ?_⟩
    rw [map_mul, hG, dehomog_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma DPoly_add (P Q : Polynomial (MvPolynomial (Fin 3) ℂ)) :
    DPoly (P + Q) = DPoly P + DPoly Q := by
  ext j
  simp [DPoly_coeff, map_add, smul_add]
  ring

private lemma DPoly_mul (P Q : Polynomial (MvPolynomial (Fin 3) ℂ)) :
    DPoly (P * Q) = DPoly P * Q + P * DPoly Q := by
  refine Polynomial.ext_iff.mpr fun n => ?_
  rw [DPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul]
  have h1 : DRam (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P.coeff p.1 * Q.coeff p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, DRam (P.coeff p.1 * Q.coeff p.2) :=
    map_sum DRam _ _
  rw [h1, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [DPoly_coeff, DPoly_coeff, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hp]
  push_cast
  rw [add_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  ring

lemma dehomog_Dtilde (F : MvPolynomial (Fin 4) (Polynomial ℂ)) :
    dehomog (Dtilde F) = DPoly (dehomog F) := by
  let e := MvPolynomial.optionEquivRight ℂ (Fin 4)
  suffices h : ∀ G : MvPolynomial (Option (Fin 4)) ℂ,
      dehomog (Dtilde (e G)) = DPoly (dehomog (e G)) by
    have hF := h (e.symm F)
    rwa [AlgEquiv.apply_symm_apply] at hF
  intro G
  induction G using MvPolynomial.induction_on with
  | C a =>
    have h1 : e (MvPolynomial.C a) = algebraMap ℂ _ a := e.commutes a
    rw [h1, Derivation.map_algebraMap, map_zero, dehomog.commutes a]
    ext j
    rw [DPoly_coeff, Polynomial.coeff_zero]
    rcases j with _ | j
    · simp
    · simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, DPoly_add, hf, hg]
  | mul_X f o hf =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, DPoly_mul, hf]
    have ho : dehomog (Dtilde (e (MvPolynomial.X o))) = DPoly (dehomog (e (MvPolynomial.X o))) := by
      cases o with
      | none =>
        have hX : e (MvPolynomial.X none) = MvPolynomial.C Polynomial.X := by simp [e]
        rw [hX, Dtilde_C_X, map_mul, dehomog_X0, one_mul, dehomog_C, Polynomial.map_X]
        ext j
        rw [DPoly_coeff]
        rcases j with _ | j
        · simp
        · rcases j with _ | j <;> simp [Polynomial.coeff_X]
      | some i =>
        have hXi : e (MvPolynomial.X (some i)) = MvPolynomial.X i := by simp [e]
        rw [hXi]
        match i with
        | 0 =>
          rw [Dtilde_X0, map_zero, dehomog_X0]
          ext j; rw [DPoly_coeff, Polynomial.coeff_zero]
          rcases j with _ | j <;> simp [Polynomial.coeff_one]
        | 1 =>
          rw [Dtilde_X1, map_mul, dehomog_C, Polynomial.map_C, map_sub, map_pow, map_mul,
            dehomog_X0, dehomog_X1, dehomog_X2, one_mul,
            ← Polynomial.C_pow, ← Polynomial.C_sub, ← Polynomial.C_mul]
          refine Polynomial.ext_iff.mpr fun j => ?_; rw [DPoly_coeff]
          rcases j with _ | j
          · simp only [Polynomial.coeff_C_zero, Nat.cast_zero, zero_smul, add_zero, DRam_X0, mul_comm]
          · simp only [Polynomial.coeff_C_succ, map_zero, smul_zero, add_zero]
        | 2 =>
          rw [Dtilde_X2, map_mul, dehomog_C, Polynomial.map_C, map_sub, map_mul, map_mul,
            dehomog_X0, dehomog_X1, dehomog_X2, dehomog_X3, one_mul,
            ← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_mul]
          refine Polynomial.ext_iff.mpr fun j => ?_; rw [DPoly_coeff]
          rcases j with _ | j
          · simp only [Polynomial.coeff_C_zero, Nat.cast_zero, zero_smul, add_zero, DRam_X1, mul_comm]
          · simp only [Polynomial.coeff_C_succ, map_zero, smul_zero, add_zero]
        | 3 =>
          rw [Dtilde_X3, map_mul, dehomog_C, Polynomial.map_C, map_sub, map_mul, map_pow,
            dehomog_X1, dehomog_X2, dehomog_X3,
            ← Polynomial.C_mul, ← Polynomial.C_pow, ← Polynomial.C_sub, ← Polynomial.C_mul]
          refine Polynomial.ext_iff.mpr fun j => ?_; rw [DPoly_coeff]
          rcases j with _ | j
          · simp only [Polynomial.coeff_C_zero, Nat.cast_zero, zero_smul, add_zero, DRam_X2, mul_comm]
          · simp only [Polynomial.coeff_C_succ, map_zero, smul_zero, add_zero]
    rw [ho]; ring

/-- If a homogeneous polynomial `G ∈ ℂ[z][X₀, X₁, X₂, X₃]` satisfies `dehomog G = 0`, then `G = 0`. -/
lemma eq_zero_of_isHomogeneous_of_dehomog_eq_zero {G : MvPolynomial (Fin 4) (Polynomial ℂ)} {d : ℕ}
    (hG : G.IsHomogeneous d) (h0 : dehomog G = 0) : G = 0 := by
  ext e k
  have h0e : ((0 : MvPolynomial (Fin 4) (Polynomial ℂ)).coeff e).coeff k = 0 := by simp
  change (G.coeff e).coeff k = ((0 : MvPolynomial (Fin 4) (Polynomial ℂ)).coeff e).coeff k
  rw [h0e]
  by_cases he : e ∈ G.support
  · have hdeg : ∑ i : Fin 4, e i = d := by
      have := hG (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_eq_sum] using this
    let e3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3]
    have hcoeff_eq : ((dehomog G).coeff k).coeff e3 = (G.coeff e).coeff k := by
      conv_lhs => rw [G.as_sum, map_sum]
      change (Polynomial.lcoeff _ k (∑ u ∈ G.support, dehomog (MvPolynomial.monomial u (G.coeff u)))).coeff e3 = _
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · simp only [Polynomial.lcoeff_apply]
        have hmon : dehomog (MvPolynomial.monomial e (G.coeff e)) =
            (G.coeff e).map MvPolynomial.C *
              Polynomial.C (MvPolynomial.monomial e3 1) := by
          have hm : MvPolynomial.monomial e (G.coeff e) =
              MvPolynomial.C (G.coeff e) * MvPolynomial.X 0 ^ e 0 *
                MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four]
            ring
          rw [hm, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            dehomog_C, dehomog_X0, dehomog_X1, dehomog_X2, dehomog_X3, one_pow, mul_one,
            ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
            mul_assoc, mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
          congr 2
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three]
          simp [e3, mul_assoc]
        rw [hmon, Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), mul_one]
      · intro u hu hne
        simp only [Polynomial.lcoeff_apply]
        let u3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![u 1, u 2, u 3]
        have hu_deg : ∑ i : Fin 4, u i = d := by
          have := hG (MvPolynomial.mem_support_iff.mp hu)
          simpa [Finsupp.weight_eq_sum] using this
        have hu3_ne : u3 ≠ e3 := by
          intro hEq
          apply hne
          ext i
          have h1 : u 1 = e 1 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hEq; simpa [u3, e3] using this
          have h2 : u 2 = e 2 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hEq; simpa [u3, e3] using this
          have h3 : u 3 = e 3 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hEq; simpa [u3, e3] using this
          rw [Fin.sum_univ_four] at hdeg hu_deg
          match i with
          | 0 => omega
          | 1 => exact h1
          | 2 => exact h2
          | 3 => exact h3
        have hmon : dehomog (MvPolynomial.monomial u (G.coeff u)) =
            (G.coeff u).map MvPolynomial.C *
              Polynomial.C (MvPolynomial.monomial u3 1) := by
          have hm : MvPolynomial.monomial u (G.coeff u) =
              MvPolynomial.C (G.coeff u) * MvPolynomial.X 0 ^ u 0 *
                MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 * MvPolynomial.X 3 ^ u 3 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four]
            ring
          rw [hm, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
            dehomog_C, dehomog_X0, dehomog_X1, dehomog_X2, dehomog_X3, one_pow, mul_one,
            ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
            mul_assoc, mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
          congr 2
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three]
          simp [u3, mul_assoc]
        rw [hmon, Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => False.elim (hu3_ne h)), mul_zero]
      · intro hnot; exact False.elim (hnot he)
    rw [← hcoeff_eq, h0, Polynomial.coeff_zero]
    simp
  · rw [MvPolynomial.mem_support_iff, not_not] at he
    rw [he, Polynomial.coeff_zero]

/-- Main projective invariant ideal theorem: every nonzero `Dtilde`-invariant homogeneous prime
ideal `𝔭 ⊂ ℂ[z][X₀, X₁, X₂, X₃]` with `𝔭 ∩ ℂ[z] = ⊥` and `X₀ ∉ 𝔭` contains
`Δ̃ = X 2 ^ 3 - X 0 * X 3 ^ 2`. -/
theorem Dtilde_invariant_homog_prime_contains_delta
    (𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)))
    (hprime : 𝔭.IsPrime)
    (hhom : ∀ F ∈ 𝔭, ∀ d : ℕ, MvPolynomial.homogeneousComponent d F ∈ 𝔭)
    (hne : 𝔭 ≠ ⊥)
    (hinv : ∀ F ∈ 𝔭, Dtilde F ∈ 𝔭)
    (hX0 : MvPolynomial.X 0 ∉ 𝔭)
    (hbase : ∀ p : Polynomial ℂ, MvPolynomial.C p ∈ 𝔭 → p = 0) :
    MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 ∈ 𝔭 := by
  classical
  let 𝔭_aff : Ideal (Polynomial (MvPolynomial (Fin 3) ℂ)) := Ideal.map dehomog.toRingHom 𝔭
  have hmem_aff_iff : ∀ H : Polynomial (MvPolynomial (Fin 3) ℂ),
      H ∈ 𝔭_aff ↔ ∃ F ∈ 𝔭, dehomog F = H := by
    intro H
    constructor
    · intro hH
      have hmap : 𝔭_aff = Ideal.span (dehomog '' (𝔭 : Set _)) := rfl
      refine Submodule.span_induction (p := fun x _ => ∃ F ∈ 𝔭, dehomog F = x)
        (fun x hx => by rcases hx with ⟨F, hF, rfl⟩; exact ⟨F, hF, rfl⟩)
        ⟨0, 𝔭.zero_mem, map_zero _⟩
        (fun x y _ _ ⟨F, hF, hFx⟩ ⟨G, hG, hGy⟩ =>
          ⟨F + G, 𝔭.add_mem hF hG, by rw [map_add, hFx, hGy]⟩)
        (fun a x _ ⟨F, hF, hFx⟩ => by
          obtain ⟨A, hA⟩ := dehomog_surjective a
          exact ⟨A * F, 𝔭.mul_mem_left A hF, by rw [map_mul, hA, hFx]; rfl⟩)
        hH
    · rintro ⟨F, hF, rfl⟩
      exact Ideal.mem_map_of_mem dehomog.toRingHom hF
  -- Key lifting property: any homogeneous `G` whose dehomogenization lies in `𝔭_aff` lies in `𝔭`.
  have hhom_mem_of_dehomog : ∀ (G : MvPolynomial (Fin 4) (Polynomial ℂ)) (d : ℕ),
      G.IsHomogeneous d → dehomog G ∈ 𝔭_aff → G ∈ 𝔭 := by
    intro G d hGd hGaff
    obtain ⟨F, hFp, hFG⟩ := (hmem_aff_iff _).mp hGaff
    let M : ℕ := max d F.totalDegree
    let Fhom : MvPolynomial (Fin 4) (Polynomial ℂ) :=
      ∑ j ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.X 0 ^ (M - j) * MvPolynomial.homogeneousComponent j F
    have hFhom_mem : Fhom ∈ 𝔭 :=
      𝔭.sum_mem fun j _ => 𝔭.mul_mem_left _ (hhom F hFp j)
    have hFhom_hom : Fhom.IsHomogeneous M := by
      refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Polynomial ℂ) M).sum_mem fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (M - j)).IsHomogeneous (M - j) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).pow (M - j)
      have h2 := MvPolynomial.homogeneousComponent_isHomogeneous j F
      have hmul := h1.mul h2
      have hsum : M - j + j = M := Nat.sub_add_cancel (by omega)
      rwa [hsum] at hmul
    have hFhom_dehom : dehomog Fhom = dehomog F := by
      dsimp [Fhom]
      rw [map_sum]
      have hFsum : F = ∑ j ∈ Finset.range (F.totalDegree + 1), MvPolynomial.homogeneousComponent j F :=
        (MvPolynomial.sum_homogeneousComponent F).symm
      conv_rhs => rw [hFsum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, dehomog_X0, one_pow, one_mul]
    have hXG_hom : (MvPolynomial.X 0 ^ (M - d) * G).IsHomogeneous M := by
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (M - d)).IsHomogeneous (M - d) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).pow (M - d)
      have hmul := h1.mul hGd
      have hsum : M - d + d = M := Nat.sub_add_cancel (le_max_left d F.totalDegree)
      rwa [hsum] at hmul
    have hdiff_dehom : dehomog (MvPolynomial.X 0 ^ (M - d) * G - Fhom) = 0 := by
      rw [map_sub, map_mul, map_pow, dehomog_X0, one_pow, one_mul, hFhom_dehom, hFG, sub_self]
    have hdiff0 : MvPolynomial.X 0 ^ (M - d) * G - Fhom = 0 :=
      eq_zero_of_isHomogeneous_of_dehomog_eq_zero (hXG_hom.sub hFhom_hom) hdiff_dehom
    have hXG_mem : MvPolynomial.X 0 ^ (M - d) * G ∈ 𝔭 := by
      have : MvPolynomial.X 0 ^ (M - d) * G = Fhom := sub_eq_zero.mp hdiff0
      rwa [this]
    rcases hprime.mem_or_mem hXG_mem with hpow | hGm
    · exact False.elim (hX0 (hprime.mem_of_pow_mem _ hpow))
    · exact hGm
  -- Every `H` has a homogeneous lift.
  have hexists_hom_lift : ∀ H : Polynomial (MvPolynomial (Fin 3) ℂ),
      ∃ (d : ℕ) (G : MvPolynomial (Fin 4) (Polynomial ℂ)), G.IsHomogeneous d ∧ dehomog G = H := by
    intro H
    obtain ⟨F, rfl⟩ := dehomog_surjective H
    let M := F.totalDegree
    refine ⟨M, ∑ j ∈ Finset.range (M + 1),
      MvPolynomial.X 0 ^ (M - j) * MvPolynomial.homogeneousComponent j F, ?_, ?_⟩
    · refine (MvPolynomial.homogeneousSubmodule (Fin 4) (Polynomial ℂ) M).sum_mem fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) ^ (M - j)).IsHomogeneous (M - j) := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).pow (M - j)
      have hmul := h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous j F)
      rwa [Nat.sub_add_cancel (by omega)] at hmul
    · rw [map_sum]
      conv_rhs => rw [(MvPolynomial.sum_homogeneousComponent F).symm, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, dehomog_X0, one_pow, one_mul]
  have haff_prime : 𝔭_aff.IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : Polynomial (MvPolynomial (Fin 3) ℂ)) ∈ 𝔭_aff := by rw [htop]; trivial
      have h1p : (1 : MvPolynomial (Fin 4) (Polynomial ℂ)) ∈ 𝔭 :=
        hhom_mem_of_dehomog 1 0 (MvPolynomial.isHomogeneous_one _ _) (by simpa using h1)
      exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1p isUnit_one)
    · intro a b hab
      obtain ⟨da, Ga, hGa, rfl⟩ := hexists_hom_lift a
      obtain ⟨db, Gb, hGb, rfl⟩ := hexists_hom_lift b
      have hmul_mem : Ga * Gb ∈ 𝔭 :=
        hhom_mem_of_dehomog (Ga * Gb) (da + db) (hGa.mul hGb) (by rwa [map_mul])
      rcases hprime.mem_or_mem hmul_mem with h1 | h2
      · exact Or.inl ((hmem_aff_iff _).mpr ⟨Ga, h1, rfl⟩)
      · exact Or.inr ((hmem_aff_iff _).mpr ⟨Gb, h2, rfl⟩)
  have haff_ne : 𝔭_aff ≠ ⊥ := by
    intro hbot
    apply hne
    rw [eq_bot_iff]
    intro F hFp
    have hFsum := MvPolynomial.sum_homogeneousComponent F
    rw [← hFsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj_mem : MvPolynomial.homogeneousComponent j F ∈ 𝔭 := hhom F hFp j
    have hdej : dehomog (MvPolynomial.homogeneousComponent j F) = 0 := by
      have : dehomog (MvPolynomial.homogeneousComponent j F) ∈ 𝔭_aff :=
        (hmem_aff_iff _).mpr ⟨_, hj_mem, rfl⟩
      rwa [hbot, Ideal.mem_bot] at this
    exact eq_zero_of_isHomogeneous_of_dehomog_eq_zero
      (MvPolynomial.homogeneousComponent_isHomogeneous j F) hdej
  have haff_inv : ∀ H ∈ 𝔭_aff, DPoly H ∈ 𝔭_aff := by
    intro H hH
    obtain ⟨F, hFp, rfl⟩ := (hmem_aff_iff H).mp hH
    exact (hmem_aff_iff _).mpr ⟨Dtilde F, hinv F hFp, dehomog_Dtilde F⟩
  have hX_not_mem : (Polynomial.X : Polynomial (MvPolynomial (Fin 3) ℂ)) ∉ 𝔭_aff := by
    intro hX
    have hCX : MvPolynomial.C Polynomial.X ∈ 𝔭 :=
      hhom_mem_of_dehomog (MvPolynomial.C Polynomial.X) 0 (MvPolynomial.isHomogeneous_C _ _)
        (by rw [dehomog_C, Polynomial.map_X]; exact hX)
    exact Polynomial.X_ne_zero (hbase Polynomial.X hCX)
  let 𝔮 : Ideal (MvPolynomial (Fin 3) ℂ) := 𝔭_aff.comap Polynomial.C
  have hq_prime : 𝔮.IsPrime := Ideal.IsPrime.comap Polynomial.C
  have hq_inv : ∀ f ∈ 𝔮, DRam f ∈ 𝔮 := by
    intro f hf
    have hD := haff_inv (Polynomial.C f) hf
    have hDC : DPoly (Polynomial.C f) = Polynomial.C (DRam f) := by
      ext j; rw [DPoly_coeff]
      rcases j with _ | j <;> simp [Polynomial.coeff_C]
    rwa [hDC] at hD
  by_cases hqbot : 𝔮 = ⊥
  · -- Contradiction via minimal `z`-degree element of `𝔭_aff` and `nat_smul_mul_ne_sub_DRam`!
    obtain ⟨P0, hP0mem, hP0ne⟩ : ∃ P0 ∈ 𝔭_aff, P0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact haff_ne (eq_bot_iff.mpr fun x hx => by simpa using hall x hx)
    let S : Set ℕ := {d | ∃ Q ∈ 𝔭_aff, Q ≠ 0 ∧ Q.natDegree = d}
    have hSne : S.Nonempty := ⟨P0.natDegree, P0, hP0mem, hP0ne, rfl⟩
    set d := Nat.find hSne
    obtain ⟨Q, hQmem, hQ0, hQdeg⟩ := Nat.find_spec hSne
    have hQdeg' : Q.natDegree = d := hQdeg
    have hmin : ∀ R ∈ 𝔭_aff, R.natDegree < d → R = 0 := fun R hR hlt => by
      by_contra hR0; exact Nat.find_min hSne hlt ⟨R, hR, hR0, rfl⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      rw [hd_eq] at hQdeg'
      have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg'
      have hc0 : Q.coeff 0 ∈ 𝔮 := by change Polynomial.C (Q.coeff 0) ∈ 𝔭_aff; rwa [← hQc]
      rw [hqbot, Ideal.mem_bot] at hc0
      exact hQ0 (by rw [hQc, hc0, map_zero])
    have hf0_ne : Q.coeff 0 ≠ 0 := by
      intro hc0
      have hQ' : Q = Polynomial.X * Polynomial.divX Q := by
        simpa [hc0] using (Polynomial.X_mul_divX_add Q).symm
      have hdiv_ne : Polynomial.divX Q ≠ 0 := fun h0 => hQ0 (by rw [hQ', h0, mul_zero])
      have hdiv_mem : Polynomial.divX Q ∈ 𝔭_aff :=
        (haff_prime.mem_or_mem (hQ' ▸ hQmem)).resolve_left hX_not_mem
      have hdiv_deg : (Polynomial.divX Q).natDegree < d := by
        have hdeg_eq : d = (Polynomial.X * Polynomial.divX Q).natDegree := by rw [← hQ', hQdeg']
        rw [Polynomial.natDegree_X_mul hdiv_ne] at hdeg_eq
        omega
      exact hdiv_ne (hmin _ hdiv_mem hdiv_deg)
    have hfd_ne : Q.coeff d ≠ 0 := by
      rw [← hQdeg']; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
    let fd := Q.coeff d
    let H : Polynomial (MvPolynomial (Fin 3) ℂ) :=
      Polynomial.C fd * DPoly Q - Polynomial.C (DRam fd + (d : ℂ) • fd) * Q
    have hHmem : H ∈ 𝔭_aff :=
      𝔭_aff.sub_mem (𝔭_aff.mul_mem_left _ (haff_inv Q hQmem)) (𝔭_aff.mul_mem_left _ hQmem)
    have hHdeg : H.natDegree < d := by
      have hcoeff_ge : ∀ k ≥ d, H.coeff k = 0 := fun k hk => by
        simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, DPoly_coeff]
        rcases eq_or_lt_of_le hk with rfl | hgt
        · ring
        · have h0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h0, map_zero, smul_zero, add_zero, mul_zero, mul_zero, sub_self]
      by_cases hH0 : H = 0
      · rw [hH0, Polynomial.natDegree_zero]; exact hd_pos
      · by_contra hge
        have hge' : d ≤ H.natDegree := Nat.le_of_not_lt hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hH0 (hcoeff_ge H.natDegree hge')
    have hH0 : H = 0 := hmin H hHmem hHdeg
    have hHc0 := congrArg (fun R => R.coeff 0) hH0
    simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, DPoly_coeff, Nat.cast_zero,
      zero_smul, add_zero, Polynomial.coeff_zero] at hHc0
    have heq : (d : ℂ) • (Q.coeff 0 * fd) = fd * DRam (Q.coeff 0) - Q.coeff 0 * DRam fd := by
      rw [add_mul, smul_mul_assoc, mul_comm fd (Q.coeff 0)] at hHc0
      linear_combination -hHc0
    exact False.elim (nat_smul_mul_ne_sub_DRam hf0_ne hfd_ne hd_pos heq)
  · have hDelta_q : MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 2 ∈ 𝔮 :=
      DRam_invariant_prime_contains_delta 𝔮 hq_prime hqbot hq_inv
    have hDelta_hom : (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 :
        MvPolynomial (Fin 4) (Polynomial ℂ)).IsHomogeneous 3 := by
      have h1 : (MvPolynomial.X (R := Polynomial ℂ) (2 : Fin 4) ^ 3).IsHomogeneous 3 := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (2 : Fin 4)).pow 3
      have h2 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) *
          MvPolynomial.X (R := Polynomial ℂ) (3 : Fin 4) ^ 2).IsHomogeneous 3 := by
        have := (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).mul
          ((MvPolynomial.isHomogeneous_X (Polynomial ℂ) (3 : Fin 4)).pow 2)
        simpa using this
      exact h1.sub h2
    have hDelta_dehom : dehomog (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2) =
        Polynomial.C (MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 2) := by
      rw [map_sub, map_pow, map_mul, map_pow, dehomog_X0, dehomog_X2, dehomog_X3, one_mul,
        ← map_pow, ← map_pow, ← map_sub]
    exact hhom_mem_of_dehomog _ 3 hDelta_hom (by rw [hDelta_dehom]; exact hDelta_q)

end
end Nesterenko1996
