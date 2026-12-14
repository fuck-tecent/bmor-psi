import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ThetaL
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.Quad23
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PeriodRelationsFrobenius

/-!
# Hilbert class field `L23`, Class Field Theory match, ERH for `Lambda`, and `-logDeriv LFun`

We construct the Hilbert class field `L23 = F23(α)` (`α³ - α - 1 = 0`) of `F23 = ℚ(√-23)`,
build the order-3 Galois character `χ : GalChar F23` with kernel `GKrel F23 L23` and its
matching Hecke character `ψ = χ.hecke`, prove `ψ` is everywhere unramified (at `p ≠ 23` via
discriminant `-23`, at `p = 23` via Hensel's lemma in `ℤ_[23]`), identify `ψ.L ∅ = LFun`,
prove `dedekindZeta L23 = dedekindZeta F23 * LFun^2`, and apply ERH on `L23` plus
nonvanishing on `Re(s) ≥ 1` to obtain:
- `Lambda_zero_re`: every zero of `Lambda` in `ℂ` has `Re(s) = 1/2`;
- `LFun_ne_zero_of_one_le_re`: `LFun s ≠ 0` for `1 ≤ s.re`;
- `analyticOrderNatAt_LFun_zero`: simple zero of `LFun` at `s = 0`;
- `neg_logDeriv_LFun_eq_LSeries`: Dirichlet series `-logDeriv LFun s = LSeries cCoeff s`
  with `|cCoeff n| ≤ 2 Λ(n)` and `cCoeff p = w p * log p` for all primes `p ≥ 24`.
-/

noncomputable section

open scoped Classical ComplexConjugate nonZeroDivisors
open NumberField Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Artin

namespace TraceLogTail

/-! ## Section 1: Cubic polynomial `X³ - X - 1` and Hilbert class field `L23 = F23(α)` -/

/-- The cubic polynomial `X³ - X - 1` over `ℚ`. -/
def fCub : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.X - 1

lemma fCub_natDegree : fCub.natDegree = 3 := by
  unfold fCub; compute_degree!

lemma fCub_monic : fCub.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, fCub_natDegree]
  unfold fCub; simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- `X³ - X - 1` is irreducible over `ℚ` (monic degree 3 with no rational root). -/
lemma fCub_irreducible : Irreducible fCub := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [fCub_natDegree]; norm_num) (by rw [fCub_natDegree])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have heval : fCub.eval r = 0 := (Polynomial.mem_roots fCub_monic.ne_zero).mp hr
  simp only [fCub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at heval
  have hint : IsIntegral ℤ r := by
    let P : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.X - 1
    have hdeg : P.natDegree = 3 := by unfold P; compute_degree!
    refine ⟨P, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      unfold P; simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]; exact heval
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hz3 : z ^ 3 - z - 1 = 0 := by
    have : ((z ^ 3 - z - 1 : ℤ) : ℚ) = 0 := by push_cast; rw [← hz] at heval; simpa using heval
    exact_mod_cast this
  have hmod : ((z ^ 3 - z - 1 : ℤ) : ZMod 2) = 0 := by rw [hz3, Int.cast_zero]
  push_cast at hmod
  generalize (z : ZMod 2) = a at hmod
  fin_cases a <;> (revert hmod; decide)

/-- A fixed complex root `αC ∈ ℂ` of `X³ - X - 1 = 0`. -/
def αC : ℂ :=
  (IsAlgClosed.exists_root (Polynomial.map (algebraMap ℚ ℂ) fCub) (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.degree_eq_natDegree fCub_monic.ne_zero, fCub_natDegree]; norm_num)).choose

lemma αC_cube : αC ^ 3 = αC + 1 := by
  have h := (IsAlgClosed.exists_root (Polynomial.map (algebraMap ℚ ℂ) fCub) (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      Polynomial.degree_eq_natDegree fCub_monic.ne_zero, fCub_natDegree]; norm_num)).choose_spec
  change Polynomial.IsRoot (Polynomial.map (algebraMap ℚ ℂ) fCub) αC at h
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at h
  simp only [fCub, map_sub, map_pow, Polynomial.aeval_X, map_one] at h
  linear_combination h

lemma fCub_aeval_αC : Polynomial.aeval αC fCub = 0 := by
  simp only [fCub, map_sub, map_pow, Polynomial.aeval_X, map_one]
  linear_combination αC_cube

lemma isIntegral_αC : IsIntegral ℚ αC := ⟨fCub, fCub_monic, fCub_aeval_αC⟩

lemma minpoly_αC : minpoly ℚ αC = fCub :=
  (minpoly.eq_of_irreducible_of_monic fCub_irreducible fCub_aeval_αC fCub_monic).symm

/-- Key algebraic identity: `(3 x² - 1)² (4 - 3 x²) + 23 = -27 (x³ - x - 1)(x³ - x + 1)`. -/
lemma cubic_disc_identity {R : Type*} [CommRing R] (x : R) :
    (3 * x ^ 2 - 1) ^ 2 * (4 - 3 * x ^ 2) + 23 = -27 * (x ^ 3 - x - 1) * (x ^ 3 - x + 1) := by
  ring

/-- The Hilbert class field `L23 = ℚ(ωC, αC) ⊂ ℂ`. -/
def L23 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ωC, αC}

lemma F23_le_L23 : F23 ≤ L23 := by
  rw [F23, L23, IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact IntermediateField.subset_adjoin ℚ {ωC, αC} (by simp)

instance : FiniteDimensional ℚ L23 := by
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  rcases hx with rfl | rfl
  · exact isIntegral_ωC
  · exact isIntegral_αC

instance : NumberField L23 where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

/-- `αL` is `αC` viewed in `L23`, and `ωL` is `ωC` viewed in `L23`. -/
def αL : L23 := ⟨αC, IntermediateField.subset_adjoin ℚ {ωC, αC} (by simp)⟩
def ωL : L23 := ⟨ωC, IntermediateField.subset_adjoin ℚ {ωC, αC} (by simp)⟩

lemma αL_cube : αL ^ 3 = αL + 1 := Subtype.ext αC_cube
lemma ωL_sq : ωL ^ 2 = ωL - 6 := Subtype.ext ωC_sq

lemma three_αL_sq_sub_one_ne_zero : (3 * αL ^ 2 - 1 : L23) ≠ 0 := by
  intro h
  have hid := cubic_disc_identity αL
  rw [h, zero_pow (by norm_num), zero_mul, zero_add] at hid
  have h0 : αL ^ 3 - αL - 1 = 0 := by linear_combination αL_cube
  rw [h0, mul_zero, zero_mul] at hid
  have : ((23 : ℚ) : L23) = 0 := by
    have h23 : (23 : L23) = 0 := by simp at hid
    exact_mod_cast h23
  exact absurd (by exact_mod_cast this : (23 : ℚ) = 0) (by norm_num)

/-- Discriminant square root `δL = (2 ωL - 1) / (3 αL² - 1) ∈ L23` with `δL² = 4 - 3 αL²`. -/
def δL : L23 := (2 * ωL - 1) / (3 * αL ^ 2 - 1)

lemma δL_sq : δL ^ 2 = 4 - 3 * αL ^ 2 := by
  unfold δL
  have hne := three_αL_sq_sub_one_ne_zero
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hne)]
  have hid := cubic_disc_identity αL
  have h0 : αL ^ 3 - αL - 1 = 0 := by linear_combination αL_cube
  have hw : (2 * ωL - 1) ^ 2 = -23 := by linear_combination 4 * ωL_sq
  rw [hw]
  linear_combination hid + 27 * (αL ^ 3 - αL + 1) * h0

/-- The three roots of `X³ - X - 1` inside `L23`. -/
def rootL : Fin 3 → L23
  | 0 => αL
  | 1 => (-αL + δL) / 2
  | 2 => (-αL - δL) / 2

lemma poly_factor_in_ring {R : Type*} [Field R] [CharZero R] {x d : R}
    (hx : x ^ 3 = x + 1) (hd : d ^ 2 = 4 - 3 * x ^ 2) :
    (Polynomial.X - Polynomial.C x) *
      (Polynomial.X - Polynomial.C ((-x + d) / 2)) *
      (Polynomial.X - Polynomial.C ((-x - d) / 2)) =
    Polynomial.X ^ 3 - Polynomial.X - 1 := by
  have hquad : (Polynomial.X - Polynomial.C ((-x + d) / 2)) *
      (Polynomial.X - Polynomial.C ((-x - d) / 2)) =
      Polynomial.X ^ 2 + Polynomial.C x * Polynomial.X + Polynomial.C (x ^ 2 - 1) := by
    have hprod : ((-x + d) / 2) * ((-x - d) / 2) = x ^ 2 - 1 := by
      linear_combination -hd / 4
    have hsum : (-x + d) / 2 + (-x - d) / 2 = -x := by ring
    calc (Polynomial.X - Polynomial.C ((-x + d) / 2)) * (Polynomial.X - Polynomial.C ((-x - d) / 2))
        = Polynomial.X ^ 2 - Polynomial.C ((-x + d) / 2 + (-x - d) / 2) * Polynomial.X +
            Polynomial.C (((-x + d) / 2) * ((-x - d) / 2)) := by
          simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 + Polynomial.C x * Polynomial.X + Polynomial.C (x ^ 2 - 1) := by
          rw [hsum, hprod, map_neg]; ring
  have hfull : (Polynomial.X - Polynomial.C x) *
      ((Polynomial.X - Polynomial.C ((-x + d) / 2)) *
       (Polynomial.X - Polynomial.C ((-x - d) / 2))) =
      Polynomial.X ^ 3 - Polynomial.X - 1 := by
    rw [hquad]
    have h1 : Polynomial.C (x ^ 3 - x) = (1 : Polynomial R) := by
      rw [show x ^ 3 - x = 1 by linear_combination hx, map_one]
    calc (Polynomial.X - Polynomial.C x) *
          (Polynomial.X ^ 2 + Polynomial.C x * Polynomial.X + Polynomial.C (x ^ 2 - 1))
        = Polynomial.X ^ 3 - Polynomial.X - Polynomial.C (x ^ 3 - x) := by
          simp only [map_sub, map_pow, map_one]; ring
      _ = Polynomial.X ^ 3 - Polynomial.X - 1 := by rw [h1]
  rw [mul_assoc, hfull]

/-- Vieta identities for any three roots of `X³ - X - 1` in a commutative ring. -/
lemma cubic_vieta {R : Type*} [CommRing R] {r₁ r₂ r₃ : R}
    (hfac : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) = Polynomial.X ^ 3 - Polynomial.X - 1) :
    r₁ + r₂ + r₃ = 0 ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -1 ∧ r₁ * r₂ * r₃ = 1 := by
  have hexp : Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
      Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
      Polynomial.C (r₁ * r₂ * r₃) = Polynomial.X ^ 3 - Polynomial.X - 1 := by
    rw [← hfac]; simp only [map_add, map_mul]; ring
  have hc2 := congrArg (fun q => q.coeff 2) hexp
  have hc1 := congrArg (fun q => q.coeff 1) hexp
  have hc0 := congrArg (fun q => q.coeff 0) hexp
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨by linear_combination -hc2, by linear_combination hc1, by linear_combination hc0⟩

/-- Every element of `L23` lies in `F23(αL)`. -/
private lemma mem_adjoin_αL (x : L23) :
    let _ := incAlg F23_le_L23
    x ∈ IntermediateField.adjoin F23 ({αL} : Set L23) := by
  let _ := incAlg F23_le_L23
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ L23, (⟨z, hz⟩ : L23) ∈ IntermediateField.adjoin F23 ({αL} : Set L23)}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨L23.mul_mem ha hb, IntermediateField.mul_mem _ ha' hb'⟩
      one_mem' := ⟨L23.one_mem, IntermediateField.one_mem _⟩, add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨L23.add_mem ha hb, IntermediateField.add_mem _ ha' hb'⟩
      zero_mem' := ⟨L23.zero_mem, IntermediateField.zero_mem _⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨L23.inv_mem ha, IntermediateField.inv_mem _ ha'⟩
      algebraMap_mem' := fun q => ⟨L23.algebraMap_mem q, by
        have : (⟨algebraMap ℚ ℂ q, L23.algebraMap_mem q⟩ : L23) =
            algebraMap F23 L23 (algebraMap ℚ F23 q) := rfl
        rw [this]; exact IntermediateField.algebraMap_mem _ _⟩ }
  have hLS : L23 ≤ S := by
    rw [L23, IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · refine ⟨ωL.2, ?_⟩
      change algebraMap F23 L23 ωF ∈ IntermediateField.adjoin F23 ({αL} : Set L23)
      exact IntermediateField.algebraMap_mem _ ωF
    · exact ⟨αL.2, IntermediateField.subset_adjoin F23 {αL} rfl⟩
  obtain ⟨_, hx⟩ := hLS x.2
  exact hx

/-- Degree `[L23 : F23] = 3` and `[L23 : ℚ] = 6`. -/
lemma finrank_L23_over_F23 :
    letI := incAlg F23_le_L23
    Module.finrank F23 L23 = 3 := by
  let _ := incAlg F23_le_L23
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {αC}
  have hKL : K ≤ L23 := by
    dsimp only [K]; rw [L23, IntermediateField.adjoin_le_iff]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.subset_adjoin ℚ {ωC, αC} (by simp)
  let _ : Algebra K L23 := incAlg hKL
  have _ : IsScalarTower ℚ K L23 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower ℚ F23 L23 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK3 : Module.finrank ℚ K = 3 := by
    have h := IntermediateField.adjoin.finrank isIntegral_αC
    rw [minpoly_αC, fCub_natDegree] at h
    exact h
  have hmul1 : Module.finrank ℚ K * Module.finrank K L23 = Module.finrank ℚ L23 :=
    Module.finrank_mul_finrank ℚ K L23
  have hmul2 : Module.finrank ℚ F23 * Module.finrank F23 L23 = Module.finrank ℚ L23 :=
    Module.finrank_mul_finrank ℚ F23 L23
  have h3dvd : 3 ∣ Module.finrank F23 L23 := by
    have hdvd : 3 ∣ 2 * Module.finrank F23 L23 := by
      rw [← finrank_F23, hmul2, ← hmul1, hK3]; exact dvd_mul_right 3 _
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2)) hdvd
  have hle3 : Module.finrank F23 L23 ≤ 3 := by
    have htop : IntermediateField.adjoin F23 ({αL} : Set L23) = ⊤ :=
      eq_top_iff.mpr fun x _ => mem_adjoin_αL x
    have hintF : IsIntegral F23 αL := IsIntegral.tower_top (R := ℚ) (A := F23)
      (by
        refine ⟨fCub, fCub_monic, ?_⟩
        apply Subtype.ext
        simpa [fCub, αL] using fCub_aeval_αC)
    have hfin := IntermediateField.adjoin.finrank hintF
    rw [htop] at hfin
    have htop_rank : Module.finrank F23 (⊤ : IntermediateField F23 L23) = Module.finrank F23 L23 :=
      LinearEquiv.finrank_eq (IntermediateField.topEquiv.toLinearEquiv)
    rw [htop_rank] at hfin
    rw [hfin]
    have hdvd : minpoly F23 αL ∣ Polynomial.map (algebraMap ℚ F23) fCub := by
      refine minpoly.dvd F23 αL ?_
      rw [Polynomial.aeval_map_algebraMap]
      apply Subtype.ext
      simpa [fCub, αL] using fCub_aeval_αC
    have hne : Polynomial.map (algebraMap ℚ F23) fCub ≠ 0 :=
      (fCub_monic.map (algebraMap ℚ F23)).ne_zero
    calc (minpoly F23 αL).natDegree
        ≤ (Polynomial.map (algebraMap ℚ F23) fCub).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hne
      _ = fCub.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ F23).injective _
      _ = 3 := fCub_natDegree
  have hpos : 0 < Module.finrank F23 L23 := Module.finrank_pos
  have hge3 : 3 ≤ Module.finrank F23 L23 := Nat.le_of_dvd hpos h3dvd
  omega

/-- `L23 / F23` is Galois (splitting field of `X³ - X - 1` over `F23`). -/
lemma isGalois_F23_L23 :
    letI := incAlg F23_le_L23
    IsGalois F23 L23 := by
  let _ := incAlg F23_le_L23
  have hnorm : Normal F23 L23 := by
    have _ : Polynomial.IsSplittingField F23 L23 (Polynomial.map (algebraMap ℚ F23) fCub) := by
      constructor
      · rw [Polynomial.splits_iff_exists_multiset]
        refine ⟨Multiset.ofList [rootL 0, rootL 1, rootL 2], ?_⟩
        rw [Polynomial.map_map, (fCub_monic.map _).leadingCoeff, map_one, one_mul]
        have hprod : (Multiset.map (fun a => Polynomial.X - Polynomial.C a)
            (Multiset.ofList [rootL 0, rootL 1, rootL 2])).prod =
            (Polynomial.X - Polynomial.C (rootL 0)) *
            (Polynomial.X - Polynomial.C (rootL 1)) *
            (Polynomial.X - Polynomial.C (rootL 2)) := by
          simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
            List.prod_cons, List.prod_nil, mul_one]; ring
        rw [hprod]
        have hf := poly_factor_in_ring αL_cube δL_sq
        have hmap : Polynomial.map (algebraMap ℚ L23) fCub = Polynomial.X ^ 3 - Polynomial.X - 1 := by
          simp only [fCub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
        change Polynomial.map (algebraMap ℚ L23) fCub = _
        rw [hmap]
        exact hf.symm
      · rw [eq_top_iff]
        intro x _
        have hα_mem : αL ∈ Algebra.adjoin F23
            ((Polynomial.map (algebraMap ℚ F23) fCub).rootSet L23) := by
          refine Algebra.subset_adjoin ?_
          rw [Polynomial.mem_rootSet_of_ne ((fCub_monic.map _).ne_zero)]
          rw [Polynomial.aeval_map_algebraMap]
          apply Subtype.ext
          simpa [fCub, αL] using fCub_aeval_αC
        have hintF : IsIntegral F23 αL := IsIntegral.tower_top (R := ℚ) (A := F23)
          (by refine ⟨fCub, fCub_monic, ?_⟩; apply Subtype.ext; simpa [fCub, αL] using fCub_aeval_αC)
        have hle_alg : (IntermediateField.adjoin F23 ({αL} : Set L23)).toSubalgebra ≤
            Algebra.adjoin F23 ((Polynomial.map (algebraMap ℚ F23) fCub).rootSet L23) := by
          rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hintF.isAlgebraic)]
          exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hα_mem)
        exact hle_alg (mem_adjoin_αL x)
    exact Normal.of_isSplittingField (Polynomial.map (algebraMap ℚ F23) fCub)
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

instance : (GKrel F23 L23).Normal :=
  (normal_GKrel_iff F23_le_L23).mpr isGalois_F23_L23

/-! ## Section 2: Order-3 Galois character `χ23` and matching Hecke character `ψ23` -/

/-- A primitive cube root of unity `ζ3 ∈ qbar`. -/
def ζ3 : qbar :=
  (IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial qbar) (by
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial qbar).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h; have := congrArg Polynomial.natDegree h; simp [hdeg] at this), hdeg]
    norm_num)).choose

lemma ζ3_sq_add_add_one : ζ3 ^ 2 + ζ3 + 1 = 0 := by
  have h := (IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial qbar) (by
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial qbar).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h; have := congrArg Polynomial.natDegree h; simp [hdeg] at this), hdeg]
    norm_num)).choose_spec
  change Polynomial.IsRoot (Polynomial.X ^ 2 + Polynomial.X + 1) ζ3 at h
  simpa [Polynomial.IsRoot] using h

lemma ζ3_cube : ζ3 ^ 3 = 1 := by
  linear_combination (ζ3 - 1) * ζ3_sq_add_add_one

lemma ζ3_ne_one : ζ3 ≠ 1 := by
  intro h
  have h0 := ζ3_sq_add_add_one
  rw [h] at h0
  norm_num at h0

lemma card_gal_L23_F23 :
    letI := incAlg F23_le_L23
    Fintype.card Gal(L23/F23) = 3 := by
  let _ := incAlg F23_le_L23
  have _ : IsGalois F23 L23 := isGalois_F23_L23
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_L23_over_F23]

/-- Equivalence `Multiplicative (ZMod 3) ≃* Gal(L23/F23)`. -/
private def galEquiv :
    letI := incAlg F23_le_L23
    Multiplicative (ZMod 3) ≃* Gal(L23/F23) := by
  letI := incAlg F23_le_L23
  have hcard : Fintype.card Gal(L23/F23) = 3 := card_gal_L23_F23
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : IsCyclic Gal(L23/F23) :=
    isCyclic_of_prime_card (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hcard)
  let g0 : Gal(L23/F23) := (IsCyclic.exists_generator (α := Gal(L23/F23))).choose
  have hg0 : ∀ x : Gal(L23/F23), x ∈ Subgroup.zpowers g0 :=
    (IsCyclic.exists_generator (α := Gal(L23/F23))).choose_spec
  have hord : orderOf g0 = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card, hcard]
  let eHom : Multiplicative (ZMod 3) →* Gal(L23/F23) :=
    { toFun := fun n => g0 ^ (ZMod.val (Multiplicative.toAdd n))
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]
        have hm := pow_mod_orderOf g0 ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
        rw [hord] at hm
        exact hm }
  exact MulEquiv.ofBijective eHom
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b hab
      have h1 : g0 ^ (ZMod.val (Multiplicative.toAdd a)) =
          g0 ^ (ZMod.val (Multiplicative.toAdd b)) := hab
      have hlt_a : ZMod.val (Multiplicative.toAdd a) < orderOf g0 := by rw [hord]; exact ZMod.val_lt _
      have hlt_b : ZMod.val (Multiplicative.toAdd b) < orderOf g0 := by rw [hord]; exact ZMod.val_lt _
      have hval := pow_injOn_Iio_orderOf hlt_a hlt_b h1
      exact Multiplicative.toAdd.injective (ZMod.val_injective 3 hval), by
      rw [Fintype.card_multiplicative, ZMod.card, hcard]⟩)

/-- Canonical order-3 character `Multiplicative (ZMod 3) →* qbar`. -/
private def zmod3Char : Multiplicative (ZMod 3) →* qbar where
  toFun n := ζ3 ^ (ZMod.val (Multiplicative.toAdd n))
  map_one' := by simp
  map_mul' a b := by
    have hord_ζ : orderOf ζ3 = 3 := orderOf_eq_prime ζ3_cube ζ3_ne_one
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_add]
    have hm := pow_mod_orderOf ζ3 ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
    rw [hord_ζ] at hm
    exact hm

/-- An injective character `Gal(L23/F23) →* qbar` of order 3. -/
private def galCharHom :
    letI := incAlg F23_le_L23
    Gal(L23/F23) →* qbar :=
  letI := incAlg F23_le_L23
  zmod3Char.comp galEquiv.symm.toMonoidHom

private lemma galCharHom_inj :
    letI := incAlg F23_le_L23
    Function.Injective galCharHom := by
  let _ := incAlg F23_le_L23
  have hord_ζ : orderOf ζ3 = 3 := orderOf_eq_prime ζ3_cube ζ3_ne_one
  change Function.Injective (zmod3Char ∘ galEquiv.symm)
  refine Function.Injective.comp ?_ galEquiv.symm.injective
  intro a b hab
  change ζ3 ^ (ZMod.val (Multiplicative.toAdd a)) = ζ3 ^ (ZMod.val (Multiplicative.toAdd b)) at hab
  have hlt_a : ZMod.val (Multiplicative.toAdd a) < orderOf ζ3 := by rw [hord_ζ]; exact ZMod.val_lt _
  have hlt_b : ZMod.val (Multiplicative.toAdd b) < orderOf ζ3 := by rw [hord_ζ]; exact ZMod.val_lt _
  have hval := pow_injOn_Iio_orderOf hlt_a hlt_b hab
  exact Multiplicative.toAdd.injective (ZMod.val_injective 3 hval)

/-- The order-3 Galois character `χ23 : GalChar F23` with kernel `GKrel F23 L23`. -/
def χ23 : GalChar F23 where
  toMonoidHom :=
    letI := incAlg F23_le_L23
    galCharHom.comp (restrictRel F23_le_L23)
  isOpen_ker := by
    let _ := incAlg F23_le_L23
    have hker : (galCharHom.comp (restrictRel F23_le_L23)).ker = GKrel F23 L23 := by
      ext g
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
      rw [← map_one galCharHom, galCharHom_inj.eq_iff, ← MonoidHom.mem_ker, ker_restrictRel]
    change IsOpen ((galCharHom.comp (restrictRel F23_le_L23)).ker : Set (GK F23))
    rw [hker]
    have h := (continuous_restrictRel F23_le_L23).isOpen_preimage ({1} : Set Gal(L23/F23))
      (isOpen_discrete _)
    convert h using 1
    ext g
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    rw [← MonoidHom.mem_ker, ker_restrictRel]

lemma χ23_ker : χ23.ker = GKrel F23 L23 := by
  let _ := incAlg F23_le_L23
  ext g
  change galCharHom (restrictRel F23_le_L23 g) = 1 ↔ g ∈ GKrel F23 L23
  rw [← map_one galCharHom, galCharHom_inj.eq_iff, ← MonoidHom.mem_ker, ker_restrictRel]

lemma χ23_pow_three : χ23 ^ 3 = 1 := by
  let _ := incAlg F23_le_L23
  have hcard : Fintype.card Gal(L23/F23) = 3 := card_gal_L23_F23
  apply DFunLike.ext
  intro g
  change (galCharHom (restrictRel F23_le_L23 g)) ^ 3 = 1
  rw [← map_pow, ← hcard, pow_card_eq_one, map_one]

lemma χ23_ne_one : χ23 ≠ 1 := by
  let _ := incAlg F23_le_L23
  intro h
  have hcard : Fintype.card Gal(L23/F23) = 3 := card_gal_L23_F23
  have hnt : Nontrivial Gal(L23/F23) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(L23/F23))
  obtain ⟨g, rfl⟩ := restrictRel_surjective F23_le_L23 σ
  have h1 : χ23 g = 1 := by rw [h]; rfl
  have hmem : g ∈ χ23.ker := h1
  rw [χ23_ker, ← ker_restrictRel F23_le_L23, MonoidHom.mem_ker] at hmem
  exact hσ hmem

/-- Global Class Field Theory and L-function theory instances from ERH library. -/
lemma cftFull : CFT.Full := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
lemma lTheory : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory

/-- The Hecke character `ψ23 = χ23.hecke : Hecke F23` matching `χ23`. -/
def ψ23 : Hecke F23 := χ23.hecke

lemma match_χ23_ψ23 : Match χ23 ψ23 := by
  have _ : CFT.Reciprocity := cftFull.toReciprocity
  exact χ23.match_hecke

lemma ψ23_pow_three : ψ23 ^ 3 = 1 := by
  have _ : CFT.Reciprocity := cftFull.toReciprocity
  rw [ψ23, ← GalChar.hecke_pow, χ23_pow_three, GalChar.hecke_one]

lemma ψ23_ne_one : ψ23 ≠ 1 := by
  have _ : CFT.Reciprocity := cftFull.toReciprocity
  intro h
  exact χ23_ne_one (GalChar.injective_hecke (h.trans GalChar.hecke_one.symm))

/-! ## Section 3: Everywhere unramifiedness of `ψ23` (both `p ≠ 23` and `p = 23`) -/

/-- Any root of `X³ - X - 1` in `Qpbar p` has norm `≤ 1`. -/
lemma norm_le_one_of_cubic_root {p : ℕ} [Fact p.Prime] {r : Qpbar p}
    (hr : r ^ 3 = r + 1) : ‖r‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h1 : ‖r + 1‖ ≤ max ‖r‖ ‖(1 : Qpbar p)‖ := IsUltrametricDist.norm_add_le_max r 1
  rw [norm_one, max_eq_left hgt.le] at h1
  have h3 : ‖r‖ ^ 3 ≤ ‖r‖ := by rw [← norm_pow, hr]; exact h1
  nlinarith [sq_nonneg (‖r‖ - 1)]

/-- For `p ≠ 23`, any two distinct roots of `X³ - X - 1` in `Qpbar p` have distance `1`. -/
lemma norm_sub_eq_one_of_cubic_roots {p : ℕ} [Fact p.Prime] (hp23 : p ≠ 23)
    {r₁ r₂ r₃ : Qpbar p}
    (hfac : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) = Polynomial.X ^ 3 - Polynomial.X - 1)
    (_h12 : r₁ ≠ r₂) : ‖r₁ - r₂‖ = 1 := by
  have hroot1 : r₁ ^ 3 = r₁ + 1 := by
    have h0 := congrArg (Polynomial.eval r₁) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, sub_self, zero_mul] at h0
    linear_combination -h0
  have hroot2 : r₂ ^ 3 = r₂ + 1 := by
    have h0 := congrArg (Polynomial.eval r₂) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, sub_self, mul_zero, zero_mul] at h0
    linear_combination -h0
  have hroot3 : r₃ ^ 3 = r₃ + 1 := by
    have h0 := congrArg (Polynomial.eval r₃) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, sub_self, mul_zero] at h0
    linear_combination -h0
  have hn1 : ‖r₁‖ ≤ 1 := norm_le_one_of_cubic_root hroot1
  have hn2 : ‖r₂‖ ≤ 1 := norm_le_one_of_cubic_root hroot2
  have hn3 : ‖r₃‖ ≤ 1 := norm_le_one_of_cubic_root hroot3
  have hd12 : ‖r₁ - r₂‖ ≤ 1 :=
    (by simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max r₁ (-r₂) :
      ‖r₁ - r₂‖ ≤ max ‖r₁‖ ‖r₂‖).trans (max_le hn1 hn2)
  have hd13 : ‖r₁ - r₃‖ ≤ 1 :=
    (by simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max r₁ (-r₃) :
      ‖r₁ - r₃‖ ≤ max ‖r₁‖ ‖r₃‖).trans (max_le hn1 hn3)
  have hd23 : ‖r₂ - r₃‖ ≤ 1 :=
    (by simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max r₂ (-r₃) :
      ‖r₂ - r₃‖ ≤ max ‖r₂‖ ‖r₃‖).trans (max_le hn2 hn3)
  obtain ⟨hs1, hs2, _⟩ := cubic_vieta hfac
  have hdisc : ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 = -23 := by
    have h1 : (r₁ - r₂) * (r₁ - r₃) = 3 * r₁ ^ 2 - 1 := by
      have h23 : r₂ + r₃ = -r₁ := by linear_combination hs1
      have hp23' : r₂ * r₃ = r₁ ^ 2 - 1 := by linear_combination hs2 - r₁ * h23
      linear_combination -r₁ * h23 + hp23'
    have h2 : (r₂ - r₃) ^ 2 = 4 - 3 * r₁ ^ 2 := by
      have h23 : r₂ + r₃ = -r₁ := by linear_combination hs1
      have hp23' : r₂ * r₃ = r₁ ^ 2 - 1 := by linear_combination hs2 - r₁ * h23
      linear_combination (r₂ + r₃ - r₁) * h23 - 4 * hp23'
    have h3 : r₁ ^ 3 - r₁ - 1 = 0 := by linear_combination hroot1
    have hid := cubic_disc_identity r₁
    rw [h3, mul_zero, zero_mul] at hid
    calc ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2
        = ((r₁ - r₂) * (r₁ - r₃)) ^ 2 * (r₂ - r₃) ^ 2 := by ring
      _ = (3 * r₁ ^ 2 - 1) ^ 2 * (4 - 3 * r₁ ^ 2) := by rw [h1, h2]
      _ = -23 := by linear_combination hid
  have hnorm23 : ‖(-23 : Qpbar p)‖ = 1 := by
    rw [norm_neg]
    have hcast : (23 : Qpbar p) = algebraMap ℚ_[p] (Qpbar p) (23 : ℚ_[p]) := by
      exact (map_natCast (algebraMap ℚ_[p] (Qpbar p)) 23).symm
    rw [hcast, norm_algebraMap']
    have h23_ne : ¬ p ∣ 23 := by
      intro hdvd
      have hp' : Nat.Prime p := Fact.out
      have h23p : Nat.Prime 23 := by decide
      exact hp23 ((Nat.prime_dvd_prime_iff_eq hp' h23p).mp hdvd)
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr h23_ne)
  have hprod_norm : (‖r₁ - r₂‖ * ‖r₁ - r₃‖ * ‖r₂ - r₃‖) ^ 2 = 1 := by
    rw [← norm_mul, ← norm_mul, ← norm_pow, hdisc, hnorm23]
  have hnonneg : 0 ≤ ‖r₁ - r₂‖ * ‖r₁ - r₃‖ * ‖r₂ - r₃‖ := by positivity
  have hprod1 : ‖r₁ - r₂‖ * ‖r₁ - r₃‖ * ‖r₂ - r₃‖ = 1 := by
    nlinarith [sq_nonneg (‖r₁ - r₂‖ * ‖r₁ - r₃‖ * ‖r₂ - r₃‖ - 1)]
  have hle1 : ‖r₁ - r₃‖ * ‖r₂ - r₃‖ ≤ 1 := by
    nlinarith [norm_nonneg (r₁ - r₃), norm_nonneg (r₂ - r₃)]
  nlinarith [norm_nonneg (r₁ - r₂), norm_nonneg (r₁ - r₃), norm_nonneg (r₂ - r₃)]

/-- For `p = 23`, Hensel's lemma gives a root `z ∈ ℤ_[23]` of `X³ - X - 1` with `3 z² - 1 ≠ 0`. -/
private lemma exists_padic23_cubic_root :
    haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
    ∃ z : ℤ_[23], z ^ 3 = z + 1 ∧ 3 * z ^ 2 - 1 ≠ 0 := by
  have _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  let F : Polynomial ℤ := Polynomial.X ^ 3 - Polynomial.X - 1
  have hF3 : Polynomial.aeval (3 : ℤ_[23]) F = (23 : ℤ_[23]) := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, map_one]; norm_num
  have hdF : Polynomial.derivative F = 3 * Polynomial.X ^ 2 - 1 := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]
  have hdF3 : Polynomial.aeval (3 : ℤ_[23]) (Polynomial.derivative F) = (26 : ℤ_[23]) := by
    rw [hdF]; simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one]; norm_num
  have hnF : ‖Polynomial.aeval (3 : ℤ_[23]) F‖ < 1 := by
    rw [hF3, PadicInt.norm_def]
    have hcoe : ((23 : ℤ_[23]) : ℚ_[23]) = (23 : ℚ_[23]) :=
      map_natCast (algebraMap ℤ_[23] ℚ_[23]) 23
    rw [hcoe]
    have h23 : ‖(23 : ℚ_[23])‖ = (23 : ℝ)⁻¹ := Padic.norm_p (p := 23)
    rw [h23]
    norm_num
  have hndF : ‖Polynomial.aeval (3 : ℤ_[23]) (Polynomial.derivative F)‖ = 1 := by
    rw [hdF3, PadicInt.norm_def]
    have hcoe : ((26 : ℤ_[23]) : ℚ_[23]) = (26 : ℚ_[23]) := by
      exact map_natCast (algebraMap ℤ_[23] ℚ_[23]) 26
    rw [hcoe]
    exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
  obtain ⟨z, hz, _, hdz, _⟩ := hensels_lemma (p := 23) (F := F) (a := (3 : ℤ_[23])) (by
    rw [hndF, one_pow]; exact hnF)
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_sub, map_pow, Polynomial.aeval_X, map_one] at hz
    linear_combination hz
  · intro h0
    rw [hndF, hdF, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, map_one, h0, norm_zero] at hdz
    norm_num at hdz

/-- Helper: `g ∈ localGal L23 ι` iff `g` fixes `ι (inclAlg L23 ωL)` and `ι (inclAlg L23 αL)`. -/
lemma mem_localGal_L23_iff {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : GQp p) :
    g ∈ localGal L23 ι ↔
      g (ι (inclAlg L23 ωL)) = ι (inclAlg L23 ωL) ∧ g (ι (inclAlg L23 αL)) = ι (inclAlg L23 αL) := by
  rw [mem_localGal, mem_GK_iff_alg]
  constructor
  · intro h
    exact ⟨by rw [← resQ_apply, h ωL], by rw [← resQ_apply, h αL]⟩
  · rintro ⟨hω, hα⟩ x
    have hsub : L23 ≤ IntermediateField.adjoin ℚ {ωC, αC} := le_rfl
    have hfix : ∀ z : ℂ, z ∈ L23 →
        ∀ (hz : z ∈ L23), resQ ι g (inclAlg L23 ⟨z, hz⟩) = inclAlg L23 ⟨z, hz⟩ := by
      -- The set of `z ∈ L23` fixed by `resQ ι g` is an `IntermediateField ℚ ℂ` containing `{ωC, αC}`.
      let S : IntermediateField ℚ ℂ :=
        { carrier := {z : ℂ | ∃ hz : z ∈ L23, resQ ι g (inclAlg L23 ⟨z, hz⟩) = inclAlg L23 ⟨z, hz⟩}
          mul_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            refine ⟨L23.mul_mem ha hb, ?_⟩
            have : inclAlg L23 ⟨a * b, L23.mul_mem ha hb⟩ =
                inclAlg L23 ⟨a, ha⟩ * inclAlg L23 ⟨b, hb⟩ := rfl
            rw [this, map_mul, ha', hb']
          one_mem' := ⟨L23.one_mem, map_one _⟩, add_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            refine ⟨L23.add_mem ha hb, ?_⟩
            have : inclAlg L23 ⟨a + b, L23.add_mem ha hb⟩ =
                inclAlg L23 ⟨a, ha⟩ + inclAlg L23 ⟨b, hb⟩ := rfl
            rw [this, map_add, ha', hb']
          zero_mem' := ⟨L23.zero_mem, map_zero _⟩
          inv_mem' := by
            rintro a ⟨ha, ha'⟩
            refine ⟨L23.inv_mem ha, ?_⟩
            have : inclAlg L23 ⟨a⁻¹, L23.inv_mem ha⟩ = (inclAlg L23 ⟨a, ha⟩)⁻¹ := rfl
            rw [this, map_inv₀, ha']
          algebraMap_mem' := fun q => ⟨L23.algebraMap_mem q, by
            have : inclAlg L23 ⟨algebraMap ℚ ℂ q, L23.algebraMap_mem q⟩ = algebraMap ℚ qbar q := rfl
            rw [this, AlgEquiv.commutes]⟩ }
      have hLS : L23 ≤ S := by
        rw [L23, IntermediateField.adjoin_le_iff]
        rintro z (rfl | rfl)
        · exact ⟨ωL.2, ι.injective (by rw [resQ_apply]; exact hω)⟩
        · exact ⟨αL.2, ι.injective (by rw [resQ_apply]; exact hα)⟩
      intro z hz hz'
      obtain ⟨_, hfix_z⟩ := hLS hz
      exact hfix_z
    exact hfix x.1 x.2 x.2

/-- Helper: `g ∈ localGal F23 ι` iff `g` fixes `ι (inclAlg F23 ωF)`. -/
lemma mem_localGal_F23_iff {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : GQp p) :
    g ∈ localGal F23 ι ↔ g (ι (inclAlg F23 ωF)) = ι (inclAlg F23 ωF) := by
  rw [mem_localGal, mem_GK_iff_alg]
  constructor
  · intro h; rw [← resQ_apply, h ωF]
  · intro hω x
    let S : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ F23, resQ ι g (inclAlg F23 ⟨z, hz⟩) = inclAlg F23 ⟨z, hz⟩}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨F23.mul_mem ha hb, ?_⟩
          have : inclAlg F23 ⟨a * b, F23.mul_mem ha hb⟩ =
              inclAlg F23 ⟨a, ha⟩ * inclAlg F23 ⟨b, hb⟩ := rfl
          rw [this, map_mul, ha', hb']
        one_mem' := ⟨F23.one_mem, map_one _⟩, add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨F23.add_mem ha hb, ?_⟩
          have : inclAlg F23 ⟨a + b, F23.add_mem ha hb⟩ =
              inclAlg F23 ⟨a, ha⟩ + inclAlg F23 ⟨b, hb⟩ := rfl
          rw [this, map_add, ha', hb']
        zero_mem' := ⟨F23.zero_mem, map_zero _⟩
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          refine ⟨F23.inv_mem ha, ?_⟩
          have : inclAlg F23 ⟨a⁻¹, F23.inv_mem ha⟩ = (inclAlg F23 ⟨a, ha⟩)⁻¹ := rfl
          rw [this, map_inv₀, ha']
        algebraMap_mem' := fun q => ⟨F23.algebraMap_mem q, by
          have : inclAlg F23 ⟨algebraMap ℚ ℂ q, F23.algebraMap_mem q⟩ = algebraMap ℚ qbar q := rfl
          rw [this, AlgEquiv.commutes]⟩ }
    have hFS : F23 ≤ S := by
      rw [F23, IntermediateField.adjoin_le_iff]
      intro z hz; rw [Set.mem_singleton_iff.mp hz]
      exact ⟨ωF.2, ι.injective (by rw [resQ_apply]; exact hω)⟩
    obtain ⟨_, hfix_x⟩ := hFS x.2
    exact hfix_x

lemma inclAlg_ωL_eq : inclAlg L23 ωL = inclAlg F23 ωF := Subtype.ext rfl

/-- Helper: for any prime `p`, embedding `ι`, and `g ∈ localGal F23 ι ∩ inertia p`, `g` fixes `ι αL`. -/
private lemma inertia_fixes_αL (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localGal F23 ι)
    (hg_inertia : (g : GQp p) ∈ inertia p) :
    (g : GQp p) (ι (inclAlg L23 αL)) = ι (inclAlg L23 αL) := by
  have hgF : (g : GQp p) ∈ localGal F23 ι := g.2
  have hfix_ω : (g : GQp p) (ι (inclAlg L23 ωL)) = ι (inclAlg L23 ωL) := by
    rw [inclAlg_ωL_eq]; exact (mem_localGal_F23_iff ι g).mp hgF
  by_cases hp23 : p = 23
  · subst hp23
    obtain ⟨z, hz3, hdz⟩ := exists_padic23_cubic_root
    let z0 : Qpbar 23 := algebraMap ℚ_[23] (Qpbar 23) (z : ℚ_[23])
    have hz0_cube : z0 ^ 3 = z0 + 1 := by
      have h1 : ((z : ℚ_[23]) : ℚ_[23]) ^ 3 = (z : ℚ_[23]) + 1 := by
        simpa [map_pow, map_add, map_one] using congrArg (algebraMap ℤ_[23] ℚ_[23]) hz3
      simpa [z0, map_pow, map_add, map_one] using congrArg (algebraMap ℚ_[23] (Qpbar 23)) h1
    have hdz0 : 3 * z0 ^ 2 - 1 ≠ 0 := by
      have h1 : (3 : ℚ_[23]) * (z : ℚ_[23]) ^ 2 - 1 ≠ 0 := by
        intro h
        apply hdz
        apply Subtype.ext
        change (algebraMap ℤ_[23] ℚ_[23]) (3 * z ^ 2 - 1) = 0
        simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
        exact h
      have h2 := (map_ne_zero (algebraMap ℚ_[23] (Qpbar 23))).mpr h1
      simpa only [z0, map_sub, map_mul, map_pow, map_ofNat, map_one] using h2
    let w0 : Qpbar 23 := 2 * ι (inclAlg L23 ωL) - 1
    have hw0_sq : w0 ^ 2 = -23 := by
      have hwL : (2 * ωL - 1) ^ 2 = -23 := by linear_combination 4 * ωL_sq
      have := congrArg (fun x => ι (inclAlg L23 x)) hwL
      simpa only [w0, map_pow, map_sub, map_mul, map_neg, map_ofNat, map_one] using this
    let d0 : Qpbar 23 := w0 / (3 * z0 ^ 2 - 1)
    have hd0_sq : d0 ^ 2 = 4 - 3 * z0 ^ 2 := by
      dsimp [d0]; rw [div_pow, div_eq_iff (pow_ne_zero 2 hdz0), hw0_sq]
      have hid := cubic_disc_identity z0
      have h0 : z0 ^ 3 - z0 - 1 = 0 := by linear_combination hz0_cube
      linear_combination hid + 27 * (z0 ^ 3 - z0 + 1) * h0
    have hfac := poly_factor_in_ring hz0_cube hd0_sq
    have hα_cube : (ι (inclAlg L23 αL)) ^ 3 = ι (inclAlg L23 αL) + 1 := by
      simpa using congrArg (fun x => ι (inclAlg L23 x)) αL_cube
    have heval0 : Polynomial.eval (ι (inclAlg L23 αL))
        ((Polynomial.X - Polynomial.C z0) *
          (Polynomial.X - Polynomial.C ((-z0 + d0) / 2)) *
          (Polynomial.X - Polynomial.C ((-z0 - d0) / 2))) = 0 := by
      rw [hfac]; simp; linear_combination hα_cube
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at heval0
    have hgz0 : (g : GQp 23) z0 = z0 := AlgEquiv.commutes (g : GQp 23) (z : ℚ_[23])
    have hgw0 : (g : GQp 23) w0 = w0 := by
      change (g : GQp 23) (2 * ι (inclAlg L23 ωL) - 1) = 2 * ι (inclAlg L23 ωL) - 1
      rw [map_sub, map_mul, map_ofNat, map_one, hfix_ω]
    have hgd0 : (g : GQp 23) d0 = d0 := by
      dsimp [d0]; rw [map_div₀, hgw0, map_sub, map_mul, map_pow, map_ofNat, map_one, hgz0]
    rcases heval0 with (h | h) | h
    · rw [h, hgz0]
    · rw [h, map_div₀, map_add, map_neg, map_ofNat, hgz0, hgd0]
    · rw [h, map_div₀, map_sub, map_neg, map_ofNat, hgz0, hgd0]
  · let r1 : Qpbar p := ι (inclAlg L23 (rootL 0))
    let r2 : Qpbar p := ι (inclAlg L23 (rootL 1))
    let r3 : Qpbar p := ι (inclAlg L23 (rootL 2))
    have hfac : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
        (Polynomial.X - Polynomial.C r3) = Polynomial.X ^ 3 - Polynomial.X - 1 := by
      have hf := congrArg (Polynomial.map (ι.comp (inclAlg L23))) (poly_factor_in_ring αL_cube δL_sq)
      simpa [r1, r2, r3, rootL, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow] using hf
    have hr1_norm : ‖r1‖ ≤ 1 := norm_le_one_of_cubic_root (by
      simpa [r1, rootL] using congrArg (fun x => ι (inclAlg L23 x)) αL_cube)
    have hclose : ‖(g : GQp p) r1 - r1‖ < 1 :=
      (mem_inertia_iff_norm.mp hg_inertia) r1 hr1_norm
    have hg_root : (g : GQp p) r1 = r1 ∨ (g : GQp p) r1 = r2 ∨ (g : GQp p) r1 = r3 := by
      have hg3 : ((g : GQp p) r1) ^ 3 = (g : GQp p) r1 + 1 := by
        have h1 : r1 ^ 3 = r1 + 1 := by
          simpa [r1, rootL] using congrArg (fun x => ι (inclAlg L23 x)) αL_cube
        simpa using congrArg (g : GQp p) h1
      have heval : Polynomial.eval ((g : GQp p) r1)
          ((Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
            (Polynomial.X - Polynomial.C r3)) = 0 := by
        rw [hfac]; simp; linear_combination hg3
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at heval
      tauto
    change (g : GQp p) r1 = r1
    rcases hg_root with h | h | h
    · exact h
    · by_cases h12 : r1 = r2
      · rw [h, ← h12]
      · exfalso
        have hd : ‖r1 - r2‖ = 1 := norm_sub_eq_one_of_cubic_roots hp23 hfac h12
        rw [h, norm_sub_rev, hd] at hclose
        exact lt_irrefl 1 hclose
    · by_cases h13 : r1 = r3
      · rw [h, ← h13]
      · exfalso
        have hfac' : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r3) *
            (Polynomial.X - Polynomial.C r2) = Polynomial.X ^ 3 - Polynomial.X - 1 := by
          rw [← hfac]; ring
        have hd : ‖r1 - r3‖ = 1 := norm_sub_eq_one_of_cubic_roots hp23 hfac' h13
        rw [h, norm_sub_rev, hd] at hclose
        exact lt_irrefl 1 hclose

/-- `ψ23` is unramified at EVERY finite place `v : FinPlace F23`. -/
theorem ψ23_unramified (v : FinPlace F23) : ψ23.Unramified v := by
  have _ : CFT.Reciprocity := cftFull.toReciprocity
  let p := v.resPrime.val
  have _ : Fact p.Prime := ⟨v.resPrime.prop⟩
  let ι : qbar →+* Qpbar p := pointAt v
  have hv : finPlace F23 ι = v := finPlace_pointAt v
  rw [← hv, match_χ23_ψ23.unramified_iff ι]
  intro g hg_inertia
  have hfix_ω : (g : GQp p) (ι (inclAlg L23 ωL)) = ι (inclAlg L23 ωL) := by
    rw [inclAlg_ωL_eq]; exact (mem_localGal_F23_iff ι g).mp g.2
  have hfix_α : (g : GQp p) (ι (inclAlg L23 αL)) = ι (inclAlg L23 αL) :=
    inertia_fixes_αL p ι g hg_inertia
  have hgL : (g : GQp p) ∈ localGal L23 ι := (mem_localGal_L23_iff ι g).mpr ⟨hfix_ω, hfix_α⟩
  have hmem : resK F23 ι g ∈ GKrel F23 L23 := hgL
  rw [← χ23_ker] at hmem
  exact hmem

/-! ## Section 4: Induced class-group character `Φ23` and `ψ23.L ∅ s = LFun s` -/

lemma ψ23_euler_ne_zero (v : FinPlace F23) : (ψ23.euler v : ℂ) ≠ 0 := by
  have h : ψ23.euler v ≠ 0 := (ψ23.euler_ne_zero (v := v)).mpr (ψ23_unramified v)
  exact_mod_cast h

/-- Multiplicative lift of `ψ23` to invertible fractional ideals of `F23`. -/
private def Φ23Frac : (FractionalIdeal (𝓞 F23)⁰ F23)ˣ →* ℂˣ where
  toFun I := ∏ᶠ v : FinPlace F23,
    (Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^ (FractionalIdeal.count F23 v I.val)
  map_one' := by
    have : ∀ v : FinPlace F23, FractionalIdeal.count F23 v (1 : FractionalIdeal (𝓞 F23)⁰ F23) = 0 :=
      fun v => FractionalIdeal.count_one F23 v
    simp [this]
  map_mul' I J := by
    have hI0 : (I.val : FractionalIdeal (𝓞 F23)⁰ F23) ≠ 0 := Units.ne_zero I
    have hJ0 : (J.val : FractionalIdeal (𝓞 F23)⁰ F23) ≠ 0 := Units.ne_zero J
    have hfinI : Function.HasFiniteMulSupport (fun v : FinPlace F23 =>
        (Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^ (FractionalIdeal.count F23 v I.val)) := by
      refine (FractionalIdeal.finite_factors I.val).subset fun v hv => ?_
      simp only [Function.mem_mulSupport, ne_eq] at hv
      intro h0; exact hv (by rw [h0, zpow_zero])
    have hfinJ : Function.HasFiniteMulSupport (fun v : FinPlace F23 =>
        (Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^ (FractionalIdeal.count F23 v J.val)) := by
      refine (FractionalIdeal.finite_factors J.val).subset fun v hv => ?_
      simp only [Function.mem_mulSupport, ne_eq] at hv
      intro h0; exact hv (by rw [h0, zpow_zero])
    rw [← finprod_mul_distrib hfinI hfinJ]
    refine finprod_congr fun v => ?_
    rw [Units.val_mul, FractionalIdeal.count_mul F23 v hI0 hJ0, zpow_add]

private lemma Φ23Frac_principal (x : F23ˣ) :
    Φ23Frac (toPrincipalIdeal (𝓞 F23) F23 x) = 1 := by
  apply Units.ext
  change ((∏ᶠ v : FinPlace F23,
    (Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^
      (FractionalIdeal.count F23 v (FractionalIdeal.spanSingleton (𝓞 F23)⁰ x.val)) : ℂˣ) : ℂ) = 1
  have hfin : Function.HasFiniteMulSupport (fun v : FinPlace F23 =>
      (Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^
        (FractionalIdeal.count F23 v (FractionalIdeal.spanSingleton (𝓞 F23)⁰ x.val))) := by
    refine (FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 F23)⁰ x.val)).subset
      fun v hv => ?_
    simp only [Function.mem_mulSupport, ne_eq] at hv
    intro h0; exact hv (by rw [h0, zpow_zero])
  change (Units.coeHom ℂ) (∏ᶠ v : FinPlace F23,
    (Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^
      (FractionalIdeal.count F23 v (FractionalIdeal.spanSingleton (𝓞 F23)⁰ x.val))) = 1
  rw [map_finprod (Units.coeHom ℂ) hfin]
  have hcomp : ∀ v : FinPlace F23,
      ((Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^
        (FractionalIdeal.count F23 v (FractionalIdeal.spanSingleton (𝓞 F23)⁰ x.val)) : ℂ) =
      (ψ23.component (.fin v) ((Idele.diag x) (.fin v)) : ℂ) := fun v => by
    have hu := ψ23_unramified v
    rw [hu.component_eq, ← FinPlace.ord_algebraUnits (K := F23) (v := v) x, Units.val_mk0]
    change (algebraMap qbar ℂ (ψ23.euler v)) ^ v.ord ((Place.fin v).algebraUnits x) =
      algebraMap qbar ℂ (ψ23.euler v ^ v.ord ((Idele.diag x) (Place.fin v)))
    rw [← map_zpow₀ (algebraMap qbar ℂ)]
    rfl
  have hstep1 : (∏ᶠ v : FinPlace F23, (Units.coeHom ℂ)
      ((Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v)) ^
        (FractionalIdeal.count F23 v (FractionalIdeal.spanSingleton (𝓞 F23)⁰ x.val)))) =
      ∏ᶠ v : FinPlace F23, (algebraMap qbar ℂ) (ψ23.component (.fin v) ((Idele.diag x) (.fin v))) :=
    finprod_congr fun v => by
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
      exact hcomp v
  rw [hstep1]
  have hdiag : ψ23 (Idele.diag x) = 1 := ψ23.principal x
  have hprod := ψ23.finprod_component (Idele.diag x)
  rw [hdiag] at hprod
  -- Split `∏ᶠ w : Place F23` into finite places and infinite places (where component is 1 by `F23_isComplex`).
  have hinf : ∀ w : InfinitePlace F23, ψ23.component (.inf w) (Idele.diag x (.inf w)) = 1 := fun w => by
    rw [Hecke.component_inf, ite_eq_left (Place.Infinity.sign_complex (F23_isComplex w) _)]
  have hfin_qbar : Function.HasFiniteMulSupport
      (fun v : FinPlace F23 => ψ23.component (.fin v) (Idele.diag x (.fin v))) :=
    (ψ23.component_finsupp (Idele.diag x)).preimage (fun _ _ _ _ h => Place.fin.inj h)
  have hfin_eq : (∏ᶠ v : FinPlace F23, ψ23.component (.fin v) (Idele.diag x (.fin v))) =
      ∏ᶠ w : Place F23, ψ23.component w (Idele.diag x w) := by
    have hfin_all := ψ23.component_finsupp (Idele.diag x)
    rw [finprod_eq_prod _ hfin_qbar, finprod_eq_prod _ hfin_all]
    refine Finset.prod_bij (fun v _ => Place.fin v) ?_ ?_ ?_ ?_
    · intro v hv
      exact hfin_all.mem_toFinset.mpr (hfin_qbar.mem_toFinset.mp hv)
    · intro v₁ _ v₂ _ h; exact Place.fin.inj h
    · intro w hw
      have hw' : ψ23.component w (Idele.diag x w) ≠ 1 := hfin_all.mem_toFinset.mp hw
      cases w with
      | inf u => exact absurd (hinf u) hw'
      | fin v => exact ⟨v, hfin_qbar.mem_toFinset.mpr hw', rfl⟩
    · intro _ _; rfl
  rw [← map_finprod (algebraMap qbar ℂ) hfin_qbar, hfin_eq, hprod, map_one]

/-- The nontrivial order-3 class-group character `Φ23 : ClassGroup (𝓞 F23) →* ℂˣ` induced by `ψ23`. -/
def Φ23 : ClassGroup (𝓞 F23) →* ℂˣ :=
  (QuotientGroup.lift (toPrincipalIdeal (𝓞 F23) F23).range Φ23Frac (by
    rintro _ ⟨x, rfl⟩; exact Φ23Frac_principal x)).comp (ClassGroup.equiv F23).toMonoidHom

lemma Φ23_classOf_finPlace (v : FinPlace F23) :
    (Φ23 (classOf v.ne_bot) : ℂ) = (ψ23.euler v : ℂ) := by
  have heq : Φ23 (classOf v.ne_bot) =
      Φ23Frac (FractionalIdeal.mk0 F23 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) := by
    unfold Φ23 classOf
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ClassGroup.equiv_mk0]
    exact QuotientGroup.lift_mk' _ _ _
  rw [heq]
  unfold Φ23Frac
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, FractionalIdeal.coe_mk0]
  have hterm : ∀ w : FinPlace F23,
      (Units.mk0 (ψ23.euler w : ℂ) (ψ23_euler_ne_zero w)) ^
        (FractionalIdeal.count F23 w (v.asIdeal : FractionalIdeal (𝓞 F23)⁰ F23)) =
      if w = v then Units.mk0 (ψ23.euler v : ℂ) (ψ23_euler_ne_zero v) else 1 := fun w => by
    rw [FractionalIdeal.count_maximal F23 w v]
    by_cases hwv : w = v
    · subst hwv; simp
    · have hvw : v ≠ w := Ne.symm hwv
      simp [hwv, hvw]
  simp_rw [hterm]
  rw [finprod_eq_single _ v (fun w hw => ite_eq_right hw), ite_eq_left rfl]
  rfl

lemma Φ23_c2_ne_one : Φ23 c2 ≠ 1 := by
  intro h1
  have hall : ∀ c : ClassGroup (𝓞 F23), Φ23 c = 1 := fun c => by
    rcases classGroup_eq_three c with rfl | rfl | rfl
    · exact map_one Φ23
    · exact h1
    · rw [map_pow, h1, one_pow]
  have heul : ∀ v : FinPlace F23, ψ23.euler v = 1 := fun v => by
    have h := Φ23_classOf_finPlace v
    rw [hall, Units.val_one] at h
    exact_mod_cast h.symm
  exact ψ23_ne_one (Hecke.ext_euler (Eventually.of_forall fun v => by simp [heul v]))

lemma ψ23_L_eq_LFun {s : ℂ} (hs : 1 < s.re) :
    let _ : Thesis.LTheory.{0} := lTheory
    ψ23.L ∅ s = LFun s :=
  heckeL_eq_LFun ψ23 Φ23 Φ23_c2_ne_one (fun v => (Φ23_classOf_finPlace v).symm) hs

lemma ψ23_inv_L_eq_LFun {s : ℂ} (hs : 1 < s.re) :
    let _ : Thesis.LTheory.{0} := lTheory
    ψ23⁻¹.L ∅ s = LFun s := by
  let _ : Thesis.LTheory.{0} := lTheory
  let Φinv : ClassGroup (𝓞 F23) →* ℂˣ := Φ23⁻¹
  have hne : Φinv c2 ≠ 1 := by
    intro h; exact Φ23_c2_ne_one (inv_eq_one.mp h)
  refine heckeL_eq_LFun ψ23⁻¹ Φinv hne (fun v => ?_) hs
  simp only [Hecke.euler_inv, Φinv, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  rw [Φ23_classOf_finPlace v]
  exact (map_inv₀ (algebraMap qbar ℂ) (ψ23.euler v)).symm

/-! ## Section 5: `dedekindZeta L23 = dedekindZeta F23 * LFun^2`, ERH, and nonvanishing -/

/-- `ψ23.euler v = 1` iff `χ23.Split v` (i.e. `v` splits completely in `L23 / F23`). -/
private lemma ψ23_euler_eq_one_iff_split (v : FinPlace F23) :
    ψ23.euler v = 1 ↔ χ23.Split v := by
  have _ : CFT.Reciprocity := cftFull.toReciprocity
  let p := v.resPrime.val
  have _ : Fact p.Prime := ⟨v.resPrime.prop⟩
  let ι : qbar →+* Qpbar p := pointAt v
  have hv : finPlace F23 ι = v := finPlace_pointAt v
  obtain ⟨g, hg⟩ := exists_geoFrobAt F23 ι
  have hσ : IsGeoFrobK F23 ι (resK F23 ι ⟨g, hg.1⟩) := ⟨g, hg, rfl⟩
  have heul : ψ23.euler v = χ23 (resK F23 ι ⟨g, hg.1⟩)⁻¹ := by
    rw [← hv]
    have h := match_χ23_ψ23.euler ι (hv.symm ▸ ψ23_unramified v) (g := (resK F23 ι ⟨g, hg.1⟩)⁻¹)
      (by simpa using hσ)
    exact h
  have hu : localInertia F23 ι ≤ localGal L23 ι := by
    intro x hx
    have h1 := (match_χ23_ψ23.unramified_iff ι).mp (hv.symm ▸ ψ23_unramified v) ⟨x, hx.2⟩ hx.1
    have hmem : resK F23 ι ⟨x, hx.2⟩ ∈ GKrel F23 L23 := by rw [← χ23_ker]; exact h1
    exact hmem
  constructor
  · intro h1
    rw [heul, map_inv, inv_eq_one] at h1
    have hgL : g ∈ localGal L23 ι := by
      have hmem : resK F23 ι ⟨g, hg.1⟩ ∈ GKrel F23 L23 := by rw [← χ23_ker]; exact h1
      exact hmem
    have hle : localGal F23 ι ≤ localGal L23 ι := by
      intro x hx
      have hsub : {h : GQp p | ∃ n : ℕ, ∃ i ∈ localInertia F23 ι, g ^ n * i = h} ⊆
          (localGal L23 ι : Set (GQp p)) := by
        rintro _ ⟨n, i, hi, rfl⟩
        exact (localGal L23 ι).mul_mem ((localGal L23 ι).pow_mem hgL n) (hu hi)
      exact closure_minimal hsub (isClosed_localGal L23 ι) (hg.mem_closure hx)
    rw [CFT.Char.Split, χ23_ker]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact hle hx
  · intro hsp
    rw [heul, map_inv, inv_eq_one]
    have hmem : resK F23 ι ⟨g, hg.1⟩ ∈ decompGroup v := by
      exact ⟨⟨g, hg.1⟩, rfl⟩
    exact hsp hmem

/-- Dedekind zeta factorization `dedekindZeta L23 s = dedekindZeta F23 s * (LFun s)^2` for `1 < s.re`. -/
theorem dedekindZeta_L23_eq {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L23 s = NumberField.dedekindZeta F23 s * (LFun s) ^ 2 := by
  let _ : Thesis.LTheory.{0} := lTheory
  let _ := incAlg F23_le_L23
  have _ : IsGalois F23 L23 := isGalois_F23_L23
  have hL := Dedekind.euler L23 hs
  have hF := Dedekind.euler F23 hs
  have hψ := ψ23.L_empty_hasProd hs
  have hψi := ψ23⁻¹.L_empty_hasProd hs
  rw [ψ23_L_eq_LFun hs] at hψ
  rw [ψ23_inv_L_eq_LFun hs] at hψi
  -- Multiply the 3 Euler products over `FinPlace F23`: `dedekindZeta F23 * LFun * LFun`.
  have hRHS : HasProd (fun v : FinPlace F23 =>
      (1 - Dedekind.weight F23 s v.asIdeal)⁻¹ * (ψ23.eulerDen v s)⁻¹ * (ψ23⁻¹.eulerDen v s)⁻¹)
      (NumberField.dedekindZeta F23 s * (LFun s) ^ 2) := by
    rw [sq, ← mul_assoc]
    exact (hF.mul hψ).mul hψi
  -- Group `hL` by fibers `FinPlace.Above (algebraMap F23 L23) v`.
  let e : (Σ v : FinPlace F23, FinPlace.Above (algebraMap F23 L23) v) ≃ FinPlace L23 :=
    { toFun := fun x => x.2.val
      invFun := fun w => ⟨w.comap (algebraMap F23 L23), ⟨w, rfl⟩⟩
      left_inv := fun ⟨v, ⟨w, hw⟩⟩ => by subst hw; rfl
      right_inv := fun _ => rfl }
  have hL_sig : HasProd (fun x : Σ v : FinPlace F23, FinPlace.Above (algebraMap F23 L23) v =>
      (1 - Dedekind.weight L23 s x.2.val.asIdeal)⁻¹) (NumberField.dedekindZeta L23 s) :=
    e.hasProd_iff.mpr hL
  -- Compare fiber product over `w` above `v` to the 3-factor product at `v`.
  have hfiber (v : FinPlace F23) :
      (∏ w : FinPlace.Above (algebraMap F23 L23) v, (1 - Dedekind.weight L23 s w.val.asIdeal)⁻¹) =
      (1 - Dedekind.weight F23 s v.asIdeal)⁻¹ * (ψ23.eulerDen v s)⁻¹ * (ψ23⁻¹.eulerDen v s)⁻¹ := by
    let w0 : FinPlace.Above (algebraMap F23 L23) v := Classical.arbitrary _
    -- Every `w` above `v` has `relE = 1` since `ψ23` is unramified at `v`.
    have hE : ∀ w : FinPlace.Above (algebraMap F23 L23) v, w.val.relE (algebraMap F23 L23) = 1 := by
      intro w
      have hu : χ23.IsUnramified v := by
        have _ : CFT.Reciprocity := cftFull.toReciprocity
        let ι := pointAt v
        have hv := finPlace_pointAt v
        rw [CFT.Char.IsUnramified]
        rintro _ ⟨g, hg_in, rfl⟩
        exact (match_χ23_ψ23.unramified_iff ι).mp (hv.symm ▸ ψ23_unramified v) g hg_in
      rw [CFT.Char.IsUnramified, χ23_ker] at hu
      exact (inertiaGroup_le_GKrel_iff F23_le_L23 w.prop).mp hu
    have hcard_mul := FinPlace.card_above_mul_relDeg (K := F23) (L := L23) w0.prop
    rw [finrank_L23_over_F23, FinPlace.relDeg_fin, hE w0, one_mul] at hcard_mul
    have hN : ∀ w : FinPlace.Above (algebraMap F23 L23) v,
        w.val.asIdeal.absNorm = v.asIdeal.absNorm ^ w.val.relF (algebraMap F23 L23) := fun w => by
      rw [FinPlace.absNorm_eq, FinPlace.absNorm_eq, FinPlace.f_eq w.prop, pow_mul]
      have hres : w.val.resPrime = v.resPrime := by
        have := congrArg FinPlace.resPrime w.prop
        simpa [FinPlace.resPrime_comap] using this
      rw [hres]
    by_cases hsp : ψ23.euler v = 1
    · have hSplit : χ23.Split v := (ψ23_euler_eq_one_iff_split v).mp hsp
      have hF1 : ∀ w : FinPlace.Above (algebraMap F23 L23) v, w.val.relF (algebraMap F23 L23) = 1 := fun w => by
        rw [CFT.Char.Split, χ23_ker] at hSplit
        have hd := (decompGroup_le_GKrel_iff F23_le_L23 w.prop).mp hSplit
        rw [FinPlace.relDeg_fin] at hd
        change w.val.relE (algebraMap F23 L23) * w.val.relF (algebraMap F23 L23) = 1 at hd
        rw [hE w, one_mul] at hd
        exact hd
      have hcard3 : Fintype.card (FinPlace.Above (algebraMap F23 L23) v) = 3 := by
        rw [hF1 w0, mul_one] at hcard_mul; exact hcard_mul
      have hprod : (∏ w : FinPlace.Above (algebraMap F23 L23) v, (1 - Dedekind.weight L23 s w.val.asIdeal)⁻¹) =
          (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ ^ 3 := by
        have hterm : ∀ w : FinPlace.Above (algebraMap F23 L23) v,
            (1 - Dedekind.weight L23 s w.val.asIdeal)⁻¹ = (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := fun w => by
          simp only [Dedekind.weight, hN w, hF1 w, pow_one]
        simp_rw [hterm, Finset.prod_const, Finset.card_univ, hcard3]
      rw [hprod]
      simp only [Hecke.eulerDen, Hecke.euler_inv, hsp, inv_one, Dedekind.weight]
      have h1c : ((1 : qbar) : ℂ) = 1 := map_one (algebraMap qbar ℂ)
      rw [h1c, one_mul]
      ring
    · have hNotSplit : ¬ χ23.Split v := mt (ψ23_euler_eq_one_iff_split v).mpr hsp
      have hF_ne1 : w0.val.relF (algebraMap F23 L23) ≠ 1 := by
        intro h1
        apply hNotSplit
        rw [CFT.Char.Split, χ23_ker]
        exact (decompGroup_le_GKrel_iff F23_le_L23 w0.prop).mpr (by
          rw [FinPlace.relDeg_fin]
          change w0.val.relE (algebraMap F23 L23) * w0.val.relF (algebraMap F23 L23) = 1
          rw [hE w0, h1, mul_one])
      have hF3 : w0.val.relF (algebraMap F23 L23) = 3 := by
        have hdvd : w0.val.relF (algebraMap F23 L23) ∣ 3 :=
          ⟨Fintype.card (FinPlace.Above (algebraMap F23 L23) v), by linarith⟩
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h
        · exact absurd h hF_ne1
        · exact h
      have hcard1 : Fintype.card (FinPlace.Above (algebraMap F23 L23) v) = 1 := by
        rw [hF3] at hcard_mul; omega
      have huniq : Finset.univ = ({w0} : Finset (FinPlace.Above (algebraMap F23 L23) v)) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        have := Fintype.card_le_one_iff.mp (le_of_eq hcard1)
        exact this w w0
      rw [huniq, Finset.prod_singleton]
      simp only [Dedekind.weight, hN w0, hF3, Hecke.eulerDen, Hecke.euler_inv]
      have hω3 : (ψ23.euler v : ℂ) ^ 3 = 1 := by
        have hu := ψ23_unramified v
        have h3 : (ψ23 ^ 3).euler v = 1 := by rw [ψ23_pow_three]; simp
        rw [hu.euler_pow] at h3
        exact_mod_cast h3
      have hω_ne : (ψ23.euler v : ℂ) ≠ 1 := fun h => hsp (by exact_mod_cast h)
      have hω_inv : (ψ23.euler v : ℂ)⁻¹ = (ψ23.euler v : ℂ) ^ 2 := by
        have hne0 : (ψ23.euler v : ℂ) ≠ 0 := ψ23_euler_ne_zero v
        field_simp [hne0]; exact hω3.symm
      have hsum_ω : (ψ23.euler v : ℂ) + (ψ23.euler v : ℂ) ^ 2 = -1 := by
        have hfac : ((ψ23.euler v : ℂ) - 1) * ((ψ23.euler v : ℂ) ^ 2 + (ψ23.euler v : ℂ) + 1) = 0 := by
          linear_combination hω3
        have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
        linear_combination h0
      have hpow : ((v.asIdeal.absNorm ^ 3 : ℕ) : ℂ) ^ (-s) = ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ 3 := by
        have hN_nonneg : (0 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := Nat.cast_nonneg _
        have hN_sq : (0 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) :=
          mul_nonneg hN_nonneg hN_nonneg
        have hcast : ((v.asIdeal.absNorm ^ 3 : ℕ) : ℂ) =
            ((((v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ)) : ℝ) : ℂ) * ((v.asIdeal.absNorm : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.mul_cpow_ofReal_nonneg hN_sq hN_nonneg,
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hN_nonneg hN_nonneg,
          Complex.ofReal_natCast]
        ring
      have hinv_coe : ((ψ23.euler v)⁻¹ : ℂ) = (ψ23.euler v : ℂ)⁻¹ :=
        map_inv₀ (algebraMap qbar ℂ) (ψ23.euler v)
      rw [hpow]
      change (1 - ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ 3)⁻¹ =
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ *
        (1 - (ψ23.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ *
        (1 - ((ψ23.euler v)⁻¹ : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹
      rw [hinv_coe, hω_inv, ← mul_inv, ← mul_inv]
      congr 1
      let X : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
      linear_combination X * hsum_ω - X ^ 2 * hsum_ω - X ^ 2 * hω3 + X ^ 3 * hω3
  have hL_grp : HasProd (fun v : FinPlace F23 =>
      ∏ w : FinPlace.Above (algebraMap F23 L23) v, (1 - Dedekind.weight L23 s w.val.asIdeal)⁻¹)
      (NumberField.dedekindZeta L23 s) := by
    have hprod_fib := hL_sig.sigma (fun _ => hasProd_fintype _)
    exact hprod_fib.congr_fun fun v => by simp
  simp_rw [hfiber] at hL_grp
  exact hL_grp.unique hRHS

/-- Global identity `ψ23.L ∅ = LFun` on all of `ℂ`. -/
lemma ψ23_L_eq_LFun_all (s : ℂ) :
    let _ : Thesis.LTheory.{0} := lTheory
    ψ23.L ∅ s = LFun s := by
  let _ : Thesis.LTheory.{0} := lTheory
  have h1 : AnalyticOnNhd ℂ (ψ23.L ∅) Set.univ := fun z _ =>
    ψ23.L_analyticAt ∅ (fun h => absurd h ψ23_ne_one)
  have h2 : AnalyticOnNhd ℂ LFun Set.univ := fun z _ => LFun_differentiable.analyticAt z
  have heq : ψ23.L ∅ = LFun := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) h1 h2 (z₀ := 2) ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))]
      with z hz
    exact ψ23_L_eq_LFun hz
  exact congrFun heq s

/-- Nonvanishing of `LFun s` on the closed half-plane `Re(s) ≥ 1`. -/
theorem LFun_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : LFun s ≠ 0 := by
  let _ : Thesis.LTheory.{0} := lTheory
  rw [← ψ23_L_eq_LFun_all s]
  by_cases hs1 : s = 1
  · subst hs1
    have hord := ψ23.L_order_one ∅
    rw [ite_eq_right ψ23_ne_one] at hord
    exact (ψ23.L_meromorphicNFAt ∅ 1).meromorphicOrderAt_eq_zero_iff.mp hord
  · exact OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.nonvanishing
      ψ23 hs hs1

/-- **ERH for `Lambda`**: every zero `s ∈ ℂ` of `Lambda` lies on the critical line `Re(s) = 1/2`. -/
theorem Lambda_zero_re {s : ℂ} (hs : Lambda s = 0) : s.re = 1 / 2 := by
  have hne_ge1 : ∀ z : ℂ, 1 ≤ z.re → Lambda z ≠ 0 := by
    intro z hz h0
    have hL0 : LFun z = 0 := (LFun_zero_iff (by linarith) (by
      intro h; subst h; simp at hz; linarith)).mpr h0
    exact LFun_ne_zero_of_one_le_re hz hL0
  have hgt0 : 0 < s.re := by
    by_contra hle; push Not at hle
    have h1 : 1 ≤ (1 - s).re := by simp; linarith
    have h0 : Lambda (1 - s) = 0 := by rw [Lambda_one_sub]; exact hs
    exact hne_ge1 (1 - s) h1 h0
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact hne_ge1 s hge hs
  -- Apply `OaiDec12B05ExtendedRiemannHypothesis` to `L23` with `ZL = meromorphicZeta gF * LFun^2`.
  let _ : Thesis.LTheory.{0} := lTheory
  obtain ⟨gF, hgF⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL F23
  let ZL : ℂ → ℂ := fun z =>
    OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphicZeta gF z * (LFun z) ^ 2
  have hZL_diff : DifferentiableOn ℂ ZL {1}ᶜ := by
    intro z hz
    have h1 : DifferentiableAt ℂ (OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphicZeta gF) z :=
      (hgF.analyticAt hz).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w => (LFun w) ^ 2) z :=
      (LFun_differentiable z).pow 2
    exact (h1.mul h2).differentiableWithinAt
  have hZL_eq : ∀ z : ℂ, 1 < z.re → ZL z = NumberField.dedekindZeta L23 z := fun z hz => by
    dsimp only [ZL]
    rw [hgF.meromorphicZeta_eq hz, dedekindZeta_L23_eq hz]
  have hLFun_zero : LFun s = 0 := (LFun_zero_iff (by linarith) (by
    intro h; subst h; simp at hgt0)).mpr hs
  have hZL_zero : ZL s = 0 := by simp [ZL, hLFun_zero]
  exact Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis L23 ZL ⟨hZL_diff, hZL_eq⟩
    s hgt0 hlt1 hZL_zero

/-- `Lambda 0 ≠ 0` (from `Lambda 0 = Lambda 1` and `LFun 1 ≠ 0`). -/
theorem Lambda_zero_ne_zero : Lambda 0 ≠ 0 := by
  intro h
  have := Lambda_zero_re h
  simp at this

/-- `LFun` has a simple zero at `s = 0` (`analyticOrderNatAt LFun 0 = 1`). -/
theorem analyticOrderNatAt_LFun_zero : analyticOrderNatAt LFun 0 = 1 := by
  let g : ℂ → ℂ := fun s => Lambda s * (c23 : ℂ) ^ s / Complex.Gamma (s + 1)
  have hg_an : AnalyticAt ℂ g 0 := by
    have h1 : AnalyticAt ℂ Lambda 0 := Lambda_differentiable.analyticAt 0
    have h2 : AnalyticAt ℂ (fun z : ℂ => (c23 : ℂ) ^ z) 0 := by
      have : (fun z : ℂ => (c23 : ℂ) ^ z) = fun z => Complex.exp (z * Complex.log (c23 : ℂ)) := by
        ext z; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr c23_pos.ne'), mul_comm]
      rw [this]; exact (analyticAt_id.mul analyticAt_const).cexp
    have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) 0 := by
      have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.Gamma (z + 1)) {z : ℂ | -1 < z.re} := by
        intro z hz
        have hre : 0 < (z + 1).re := by simp; linarith [Set.mem_ofPred.mp hz]
        have hG : DifferentiableAt ℂ Complex.Gamma (z + 1) :=
          Complex.differentiableAt_Gamma _ (fun m heq => by
            have : (z + 1).re = -(m : ℝ) := by rw [heq]; simp
            linarith [Nat.cast_nonneg (α := ℝ) m])
        exact (hG.comp z (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt
      exact (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) 0 (by simp)
    have hGne : Complex.Gamma (0 + 1) ≠ 0 := by simp [Complex.Gamma_one]
    exact (h1.mul h2).div h3 hGne
  have hg0 : g 0 ≠ 0 := by
    simp only [g, zero_add, Complex.cpow_zero, mul_one, Complex.Gamma_one, div_one]
    exact Lambda_zero_ne_zero
  have hev : LFun =ᶠ[𝓝 0] fun s => (s - 0) ^ 1 * g s := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (eventually_gt_nhds (by norm_num : (-1 : ℝ) < (0 : ℂ).re))] with s hs
    rw [LFun_eq_div_Gamma_add_one hs]
    dsimp only [g]; ring
  have hord : analyticOrderAt LFun 0 = (1 : ℕ) :=
    (LFun_differentiable.analyticAt 0).analyticOrderAt_eq_natCast.mpr
      ⟨g, hg_an, hg0, by filter_upwards [hev] with z hz; simpa only [smul_eq_mul] using hz⟩
  rw [analyticOrderNatAt, hord]
  rfl


end TraceLogTail
