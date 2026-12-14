import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Basic.SetLike.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T10

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck
-- Copyright (c) 2026 Chris Birkbeck. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.RingTheory.MvPowerSeries.Substitution
section
section
namespace MvPowerSeries
open WithPiTopology
variable {σ τ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [Algebra R S]
variable {T : Type*} [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T] [T2Space T] [CompleteSpace T]
    [Algebra R T] [ContinuousSMul R T]
theorem aeval_subst {a : σ → MvPowerSeries τ S} {ε : MvPowerSeries τ S →ₐ[R] T} (ha : HasSubst a)
    (hε : Continuous ε) (hb : HasEval (fun s ↦ ε (a s))) (f : MvPowerSeries σ R) :
    ε (subst a f) = aeval hb f := by
  have h2 : Continuous (aeval hb) := continuous_aeval (R := R) hb
  have hx : ∀ s, aeval hb (X s) = ε (a s) := fun s ↦ by
    rw [coe_aeval (R := R) hb, eval₂_X]
  have hRle : @instTopologicalSpace σ R (⊥ : UniformSpace R).toTopologicalSpace ≤
      @instTopologicalSpace σ R inferInstance :=
    instTopologicalSpace_mono σ (by rw [UniformSpace.toTopologicalSpace_bot]; exact bot_le)
  have hSle : @instTopologicalSpace τ S (⊥ : UniformSpace S).toTopologicalSpace ≤
      @instTopologicalSpace τ S inferInstance :=
    instTopologicalSpace_mono τ (by rw [UniformSpace.toTopologicalSpace_bot]; exact bot_le)
  let uR : UniformSpace R := ⊥
  let uS : UniformSpace S := ⊥
  have dR : DiscreteUniformity R := ⟨rfl⟩
  have dS : DiscreteUniformity S := ⟨rfl⟩
  have csm : ContinuousSMul R T := DiscreteTopology.instContinuousSMul R T
  have h1 : Continuous (⇑(ε.comp (substAlgHom ha)) : MvPowerSeries σ R → T) := by
    simpa only [AlgHom.coe_comp, coe_substAlgHom] using
      (continuous_le_dom hSle hε).comp (continuous_subst ha)
  have h2' := continuous_le_dom hRle h2
  have mid : (aeval (HasEval.X.map h1) : MvPowerSeries σ R →ₐ[R] T) =
      aeval (HasEval.X.map h2') := by
    apply DFunLike.ext'
    rw [coe_aeval, coe_aeval]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
      substAlgHom_X, hx]
  simpa only [AlgHom.coe_comp, Function.comp_apply, substAlgHom_apply] using DFunLike.congr_fun
    ((aeval_unique h1).symm.trans (mid.trans (aeval_unique h2'))) f
section HasSubstPair
variable {O : Type*} [CommRing O] {q₁ q₂ : MvPowerSeries σ O}
abbrev pairSubstitution (q₁ q₂ : MvPowerSeries σ O) : Unit ⊕ Unit → MvPowerSeries σ O :=
  Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)
theorem hasSubst_pair (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    HasSubst (pairSubstitution q₁ q₂) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simpa)
end HasSubstPair
section CoordSpecialize
variable {O : Type*} [CommRing O] {σ' : Type*}
noncomputable def coordSpecialize (i : σ') : σ' → MvPowerSeries Unit O :=
  letI := Classical.decEq σ'
  fun j ↦ if j = i then PowerSeries.X else 0
theorem hasSubst_coordSpecialize (i : σ') : HasSubst (coordSpecialize (O := O) i) where
  const_coeff j := by
    have h : constantCoeff (coordSpecialize (O := O) i j) = 0 := by
      unfold coordSpecialize
      split
      · exact PowerSeries.constantCoeff_X
      · exact map_zero _
    rw [h]
    exact IsNilpotent.zero
  coeff_zero d := Set.Finite.subset (Set.finite_singleton i) fun j hj ↦ by
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hj (by simp [coordSpecialize, hne])
@[simp]
theorem subst_coordSpecialize_X_self (i : σ') :
    subst (coordSpecialize (O := O) i) (X i : MvPowerSeries σ' O) = PowerSeries.X := by
  simp [subst_X (hasSubst_coordSpecialize i), coordSpecialize]
@[simp]
theorem subst_coordSpecialize_X_of_ne {i j : σ'} (h : j ≠ i) :
    subst (coordSpecialize (O := O) i) (X j : MvPowerSeries σ' O) = 0 := by
  simp [subst_X (hasSubst_coordSpecialize i), coordSpecialize, h]
end CoordSpecialize
theorem ne_of_subst_eq_X_of_subst_eq_zero {O : Type*} [CommRing O] [Nontrivial O] {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} {a b : MvPowerSeries σ' O}
    (ha : subst g a = PowerSeries.X) (hb : subst g b = 0) : a ≠ b := fun hab ↦
  PowerSeries.X_ne_zero (by rw [← ha, hab]; exact hb)
theorem subst_powerSeriesSubst {O : Type*} [CommRing O] {σ' τ' : Type*}
    {b : σ' → MvPowerSeries τ' O} (hb : HasSubst b) {g : MvPowerSeries σ' O}
    (hg : PowerSeries.HasSubst g) (f : PowerSeries O) :
    subst b (PowerSeries.subst g f) = PowerSeries.subst (subst b g) f := by
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply hg.const hb]
theorem constantCoeff_subst_of_constantCoeff_zero {O O' : Type*} [CommRing O] [CommRing O']
    [Algebra O O'] {σ' τ' : Type*} {a : σ' → MvPowerSeries τ' O'} (ha : HasSubst a)
    (ha' : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ' O) :
    constantCoeff (subst a f) = algebraMap O O' (constantCoeff f) := by
  rw [constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp [Algebra.algebraMap_eq_smul_one, coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hc
      exact hd <| Finsupp.ext hc
    have : constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by
        rw [map_pow, ha', zero_pow hi])
    rw [this, smul_zero]
section FinTwo
variable {O : Type*} [CommRing O]
theorem hasSubst_finTwo {x y : MvPowerSeries σ O} (hx : PowerSeries.HasSubst x)
    (hy : PowerSeries.HasSubst y) : HasSubst ![x, y] :=
  hasSubst_of_constantCoeff_nilpotent fun s ↦ by fin_cases s <;> simpa
theorem powerSeriesSubst_subst_finTwo_eq_add {G : MvPowerSeries (Fin 2) O}
    (hG : PowerSeries.HasSubst G) {g : PowerSeries O}
    (hg : PowerSeries.subst G g = PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g)
    {x y : MvPowerSeries σ O} (hx : PowerSeries.HasSubst x) (hy : PowerSeries.HasSubst y) :
    PowerSeries.subst (subst ![x, y] G) g = PowerSeries.subst x g + PowerSeries.subst y g := by
  have hxy : HasSubst ![x, y] := hasSubst_finTwo hx hy
  have := congrArg (subst ![x, y]) hg
  rwa [subst_add hxy, subst_powerSeriesSubst hxy hG,
    subst_powerSeriesSubst hxy (PowerSeries.HasSubst.X _),
    subst_powerSeriesSubst hxy (PowerSeries.HasSubst.X _), subst_X hxy, subst_X hxy] at this
theorem finTwo_X_eq_X {A : Type*} [Semiring A] : ![(X 0 : MvPowerSeries (Fin 2) A), X 1] = X := by
  funext s
  fin_cases s <;> rfl
theorem coeff_subst_X_zero (f : MvPowerSeries (Fin 2) O) (n : ℕ) :
    PowerSeries.coeff n (subst ![PowerSeries.X, 0] f) = coeff (Finsupp.single 0 n) f := by
  rw [PowerSeries.coeff, coeff_subst (a := ![PowerSeries.X, 0]) HasSubst.X_zero,
    finsum_eq_single _ (Finsupp.single 0 n)]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd
    by_cases hd₁ : d 1 = 0
    · have : n ≠ d 0 := fun h ↦ hd (by ext i; fin_cases i <;> simp_all)
      simp [Finsupp.prod_fintype, hd₁, PowerSeries.coeff_X_pow, this]
    · simp [Finsupp.prod_fintype, hd₁]
theorem coeff_subst_zero_X (f : MvPowerSeries (Fin 2) O) (n : ℕ) :
    PowerSeries.coeff n (subst ![0, PowerSeries.X] f) = coeff (Finsupp.single 1 n) f := by
  rw [PowerSeries.coeff, coeff_subst (a := ![0, PowerSeries.X]) HasSubst.zero_X,
    finsum_eq_single _ (Finsupp.single 1 n)]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd
    by_cases hd₀ : d 0 = 0
    · have : n ≠ d 1 := fun h ↦ hd (by ext i; fin_cases i <;> simp_all)
      simp [Finsupp.prod_fintype, hd₀, PowerSeries.coeff_X_pow, this]
    · simp [Finsupp.prod_fintype, hd₀]
theorem coeff_subst_X_one_X_zero (f : MvPowerSeries (Fin 2) O) (d : Fin 2 →₀ ℕ) :
    coeff d (f.subst ![X 1, X 0]) =
      coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) f := by
  have hX : ![(X 1 : MvPowerSeries (Fin 2) O), X 0] = X ∘ (Equiv.swap 0 1).toEmbedding := by
    funext s
    fin_cases s <;> simp
  have hd : (Finsupp.single (0 : Fin 2) (d 1) + Finsupp.single 1 (d 0)).embDomain
      (Equiv.swap (0 : Fin 2) 1).toEmbedding = d := by
    ext i
    fin_cases i <;> simp
  rw [hX, ← rename_eq_subst, ← coeff_embDomain_rename _ f, hd]
end FinTwo
section FinThree
open Finsupp
variable {O : Type*} [CommRing O]
theorem coeff_subst_coe_pair (g : MvPowerSeries (Fin 2) O) (u v : MvPolynomial τ O)
    (huv : HasSubst ![(u : MvPowerSeries τ O), v]) (e : τ →₀ ℕ) :
    coeff e (g.subst ![(u : MvPowerSeries τ O), v]) =
      ∑ᶠ d : Fin 2 →₀ ℕ, coeff d g * (u ^ d 0 * v ^ d 1).coeff e := by
  rw [coeff_subst huv]
  refine finsum_congr fun d ↦ ?_
  simp [Finsupp.prod_fintype, ← MvPolynomial.coe_pow, ← MvPolynomial.coe_mul,
    MvPolynomial.coeff_coe]
theorem coeff_subst_X_add_X_X_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (g : MvPowerSeries (Fin 2) O) (d : Fin 3 →₀ ℕ) :
    coeff d (g.subst ![X a + X b, X c]) =
      (d a + d b).choose (d a) * coeff (single 0 (d a + d b) + single 1 (d c)) g := by
  simp only [← MvPolynomial.coe_X, ← MvPolynomial.coe_add]
  rw [coeff_subst_coe_pair _ _ _ (hasSubst_of_constantCoeff_zero fun s ↦ by
    fin_cases s <;> simp), finsum_eq_single _ (single 0 (d a + d b) + single 1 (d c))]
  · rw [MvPolynomial.coeff_add_pow_mul_X_pow_fin_three hab hac hbc]
    simp [mul_comm]
  · intro e he
    rw [MvPolynomial.coeff_add_pow_mul_X_pow_fin_three hab hac hbc, ite_eq_right, mul_zero]
    rintro ⟨h₁, h₂⟩
    exact he (by ext i; fin_cases i <;> simp [h₁, h₂])
theorem coeff_subst_X_X_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : MvPowerSeries (Fin 2) O) (d : Fin 3 →₀ ℕ) :
    coeff d (g.subst ![(X a : MvPowerSeries (Fin 3) O), X c]) =
      if d b = 0 then coeff (single 0 (d a) + single 1 (d c)) g else 0 := by
  have he : Function.Injective ![a, c] := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  let e : Fin 2 ↪ Fin 3 := ⟨![a, c], he⟩
  have hX : ![(X a : MvPowerSeries (Fin 3) O), X c] = X ∘ e := by
    funext s
    fin_cases s <;> simp [e]
  have hb : b ∉ Set.range e := by
    rintro ⟨i, hi⟩
    fin_cases i
    exacts [hab hi, hbc hi.symm]
  rw [hX, ← rename_eq_subst]
  split_ifs with hd
  · have hd' : (single (0 : Fin 2) (d a) + single 1 (d c)).embDomain e = d := by
      ext i
      obtain rfl | rfl | rfl : i = a ∨ i = b ∨ i = c := by omega
      · exact (embDomain_apply_self e _ 0).trans (by simp)
      · rw [embDomain_of_notMem_range e _ _ hb, hd]
      · exact (embDomain_apply_self e _ 1).trans (by simp)
    rw [← coeff_embDomain_rename e g, hd']
  · exact coeff_rename_eq_zero e g fun ⟨x, hx⟩ ↦ hd (hx ▸ mapDomain_of_notMem_range x b hb)
theorem coeff_subst_X_add_X_X (g : MvPowerSeries (Fin 2) O) (d : Fin 3 →₀ ℕ) :
    coeff d (g.subst ![X 0 + X 1, X 2]) =
      (d 0 + d 1).choose (d 0) * coeff (single 0 (d 0 + d 1) + single 1 (d 2)) g :=
  coeff_subst_X_add_X_X_of_ne (by decide) (by decide) (by decide) g d
theorem coeff_subst_X_X_add_X (g : MvPowerSeries (Fin 2) O) (d : Fin 3 →₀ ℕ) :
    coeff d (g.subst ![X 0, X 1 + X 2]) =
      (d 1 + d 2).choose (d 1) * coeff (single 0 (d 0) + single 1 (d 1 + d 2)) g := by
  have hb : HasSubst ![(X 1 + X 2 : MvPowerSeries (Fin 3) O), X 0] :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  have h : g.subst ![(X 0 : MvPowerSeries (Fin 3) O), X 1 + X 2] =
      (g.subst ![(X 1 : MvPowerSeries (Fin 2) O), X 0]).subst ![X 1 + X 2, X 0] := by
    rw [subst_comp_subst_apply HasSubst.X_X hb]
    congr 1
    funext s
    fin_cases s <;> simp [subst_X hb]
  rw [h, coeff_subst_X_add_X_X_of_ne (by decide) (by decide) (by decide),
    coeff_subst_X_one_X_zero]
  simp
theorem coeff_subst_X_zero_X_one (g : MvPowerSeries (Fin 2) O) (d : Fin 3 →₀ ℕ) :
    coeff d (g.subst ![(X 0 : MvPowerSeries (Fin 3) O), X 1]) =
      if d 2 = 0 then coeff (single 0 (d 0) + single 1 (d 1)) g else 0 :=
  coeff_subst_X_X_of_ne (b := 2) (by decide) (by decide) (by decide) g d
theorem coeff_subst_X_one_X_two (g : MvPowerSeries (Fin 2) O) (d : Fin 3 →₀ ℕ) :
    coeff d (g.subst ![(X 1 : MvPowerSeries (Fin 3) O), X 2]) =
      if d 0 = 0 then coeff (single 0 (d 1) + single 1 (d 2)) g else 0 :=
  coeff_subst_X_X_of_ne (b := 0) (by decide) (by decide) (by decide) g d
end FinThree
section CoeffMem
variable {O : Type*} [CommRing O]
theorem subst_coe_eq_coe_aeval (p : MvPolynomial σ O) (q : σ → MvPolynomial τ O) :
    (p : MvPowerSeries σ O).subst (fun s ↦ (q s : MvPowerSeries τ O)) =
      ((MvPolynomial.aeval q p : MvPolynomial τ O) : MvPowerSeries τ O) := by
  rw [subst_coe]
  simpa using (DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := O) q (MvPolynomial.coeToMvPowerSeries.algHom O)) p).symm
theorem subst_coe_pair_eq_coe_aeval (p : MvPolynomial (Fin 2) O) (u v : MvPolynomial τ O) :
    (p : MvPowerSeries (Fin 2) O).subst ![(u : MvPowerSeries τ O), v] =
      ((MvPolynomial.aeval ![u, v] p : MvPolynomial τ O) : MvPowerSeries τ O) := by
  rw [← subst_coe_eq_coe_aeval]
  congr 1
  funext s
  fin_cases s <;> simp
theorem coeff_subst_mem_span {f : MvPowerSeries σ O} {a : σ → MvPowerSeries τ O}
    (ha : HasSubst a) (e : τ →₀ ℕ) :
    coeff e (f.subst a) ∈ Ideal.span (Set.range fun d ↦ coeff d f) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_subst ha]
  have : map (Ideal.Quotient.mk (Ideal.span (Set.range fun d ↦ coeff d f))) f = 0 :=
    ext fun d ↦ by simp
  rw [this, ← coe_substAlgHom (ha.map _), map_zero, map_zero]
theorem coeff_subst_sub_subst {H : MvPowerSeries σ O} {a b : σ → MvPowerSeries τ O}
    (ha : HasSubst a) (hb : HasSubst b) (e : τ →₀ ℕ) :
    coeff e (H.subst a - H.subst b) = ∑ᶠ d, coeff d H •
      coeff e ((d.prod fun i k ↦ a i ^ k) - d.prod fun i k ↦ b i ^ k) := by
  simp_rw [map_sub, smul_sub]
  rw [coeff_subst ha, coeff_subst hb,
    finsum_sub_distrib (coeff_subst_finite ha H e) (coeff_subst_finite hb H e)]
theorem subst_eq_subst_of_coeff_mem {a b : σ → MvPowerSeries τ O} (ha : HasSubst a)
    (hb : HasSubst b) {J : Ideal O} (hab : ∀ s e, coeff e (a s - b s) ∈ J)
    {f : MvPowerSeries σ O} (hf : ∀ d, ∀ x ∈ J, coeff d f * x = 0) :
    subst a f = subst b f := by
  ext e
  rw [coeff_subst ha, coeff_subst hb]
  refine finsum_congr fun d ↦ ?_
  have hmap : ∀ s, map (Ideal.Quotient.mk J) (a s) = map (Ideal.Quotient.mk J) (b s) :=
    fun s ↦ ext fun e ↦ by
      simpa [coeff_map, Ideal.Quotient.eq] using hab s e
  have hd : coeff e (d.prod fun s n ↦ a s ^ n) - coeff e (d.prod fun s n ↦ b s ^ n) ∈ J := by
    rw [← Ideal.Quotient.eq, ← coeff_map, ← coeff_map,
      map_finsuppProd (MvPowerSeries.map (Ideal.Quotient.mk J)),
      map_finsuppProd (MvPowerSeries.map (Ideal.Quotient.mk J))]
    simp only [map_pow, hmap]
  rw [smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← mul_sub]
  exact hf d _ hd
theorem subst_X_add_X_add_eq {G : MvPowerSeries (Fin 2) O}
    (hG : ∀ d e, coeff d G * coeff e G = 0) {u v u' v' : MvPowerSeries τ O}
    (h' : HasSubst ![u', v']) (h : HasSubst ![u, v])
    (hu : ∀ e, coeff e (u' - u) ∈ Ideal.span (Set.range fun d ↦ coeff d G))
    (hv : ∀ e, coeff e (v' - v) ∈ Ideal.span (Set.range fun d ↦ coeff d G)) :
    (X 0 + X 1 + G).subst ![u', v'] = u' + v' + G.subst ![u, v] := by
  rw [subst_add h', subst_add h', subst_X h', subst_X h', subst_eq_subst_of_coeff_mem
    (J := Ideal.span (Set.range fun d ↦ coeff d G)) h' h ?_ fun d ↦ Submodule.mem_annihilator.1
      ((Submodule.mem_annihilator_span _ _).2 fun ⟨_, e, rfl⟩ ↦ hG d e)]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · intro s e
    fin_cases s
    · simpa using hu e
    · simpa using hv e
end CoeffMem
section EvalFinTwo
variable {O : Type*} [CommRing O] [UniformSpace O] [DiscreteUniformity O]
variable {T : Type*} [CommRing T] [Algebra O T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T] [T2Space T] [CompleteSpace T]
theorem eval₂_subst_finTwo {x y : MvPowerSeries σ O} (hx : PowerSeries.HasSubst x)
    (hy : PowerSeries.HasSubst y) {b : σ → T} (hb : HasEval b) (G : MvPowerSeries (Fin 2) O) :
    eval₂ (algebraMap O T) b (subst ![x, y] G) =
      eval₂ (algebraMap O T) ![eval₂ (algebraMap O T) b x, eval₂ (algebraMap O T) b y] G := by
  rw [eval₂_subst (hasSubst_finTwo hx hy) hb]
  congr 1
  funext s
  fin_cases s <;> rfl
end EvalFinTwo
end MvPowerSeries
namespace PowerSeries
open MvPowerSeries.WithPiTopology
variable {τ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [Algebra R S]
variable {T : Type*} [CommRing T] [UniformSpace T] [IsUniformAddGroup T]
    [IsTopologicalRing T] [IsLinearTopology T T] [T2Space T] [CompleteSpace T]
    [Algebra R T] [ContinuousSMul R T]
theorem aeval_subst {a : MvPowerSeries τ S} {ε : MvPowerSeries τ S →ₐ[R] T} (ha : HasSubst a)
    (hε : Continuous ε) (hb : HasEval (ε a)) (f : PowerSeries R) :
    ε (subst a f) = aeval hb f :=
  MvPowerSeries.aeval_subst ha.const hε (hasEval hb) f
@[simp]
theorem eval₂_toMvPowerSeries {σ : Type*} {a : σ → T} (ha : MvPowerSeries.HasEval a) (i : σ)
    (f : PowerSeries R) :
    MvPowerSeries.eval₂ (algebraMap R T) a (toMvPowerSeries i f) =
      eval₂ (algebraMap R T) (a i) f := by
  have hX : MvPowerSeries.aeval ha (MvPowerSeries.X i) = a i :=
    (congrFun (MvPowerSeries.coe_aeval (R := R) ha) (MvPowerSeries.X i)).trans
      (MvPowerSeries.eval₂_X (algebraMap R T) a i)
  have h := aeval_subst (HasSubst.X i) (MvPowerSeries.continuous_aeval ha) (hX ▸ ha.hpow i) f
  rw [← toMvPowerSeries_eq_subst] at h
  rw [← congrFun (MvPowerSeries.coe_aeval (R := R) ha) (toMvPowerSeries i f), h,
    congrFun (coe_aeval (hX ▸ ha.hpow i)) f, hX]
section SelfEval
variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [T2Space R] [CompleteSpace R]
@[simp]
theorem eval₂_id_toMvPowerSeries {σ : Type*} {a : σ → R} (ha : MvPowerSeries.HasEval a) (i : σ)
    (f : PowerSeries R) :
    MvPowerSeries.eval₂ (RingHom.id R) a (toMvPowerSeries i f) =
      eval₂ (RingHom.id R) (a i) f := by
  simpa using eval₂_toMvPowerSeries (R := R) (T := R) ha i f
end SelfEval
end PowerSeries
end
end

-- TauCeti.RingTheory.MvPowerSeries.Rename
section
section
section
namespace MvPowerSeries
end MvPowerSeries
open MvPowerSeries
open Filter Finsupp TauCeti
variable {σ τ υ R : Type*}
section CommSemiring
variable [CommSemiring R]
@[simp]
theorem MvPowerSeries.coeff_single_rename (e : σ ↪ τ) (p : MvPowerSeries σ R) (i : σ) (n : ℕ) :
    coeff (single (e i) n) (rename e p) = coeff (single i n) p := by
  rw [← embDomain_single, coeff_embDomain_rename]
@[simp]
theorem PowerSeries.coeff_rename (e : σ ≃ Unit) (p : MvPowerSeries σ R) (n : ℕ) :
    PowerSeries.coeff n (rename e p) = MvPowerSeries.coeff (single (e.symm ()) n) p := by
  rw [← PowerSeries.coeff_coeToMvPowerSeries]
  exact coeff_single_rename e.toEmbedding p (e.symm ()) n
theorem MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero (e : σ ↪ τ) (p : MvPowerSeries σ R) {ν : τ →₀ ℕ}
    {j : τ} (hj : j ∉ Set.range e) (hν : ν j ≠ 0) : coeff ν (rename e p) = 0 :=
  coeff_rename_eq_zero _ _ fun ⟨s, hs⟩ ↦ hν (hs ▸ mapDomain_of_notMem_range s j hj)
@[simp]
theorem MvPowerSeries.coeff_equivMapDomain_rename (e : σ ≃ τ) (p : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff (t.equivMapDomain e) (rename e p) = coeff t p := by
  simpa [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain] using
    coeff_embDomain_rename e.toEmbedding p t
theorem MvPowerSeries.weightedCoeff_renameEquiv [Norm R] (e : σ ≃ τ) (c : τ → ℝ) (f : MvPowerSeries σ R) :
    (fun t : σ →₀ ℕ ↦ ‖coeff t f‖ * t.prod ((c ∘ e) · ^ ·)) =
      (fun u : τ →₀ ℕ ↦ ‖coeff u (renameEquiv R e f)‖ * u.prod (c · ^ ·)) ∘
        Finsupp.equivCongrLeft e := by
  funext t
  simp [Finsupp.prod_equivMapDomain]
section Disjoint
variable {σ₁ σ₂ : Type*} {e₁ : σ₁ ↪ τ} {e₂ : σ₂ ↪ τ} {a : MvPowerSeries σ₁ R}
  {b : MvPowerSeries σ₂ R}
theorem MvPowerSeries.eq_C_of_rename_eq_rename (hdisj : ∀ i j, e₁ i ≠ e₂ j) (h : rename e₁ a = rename e₂ b) :
    a = C (constantCoeff a) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [hs, coeff_zero_eq_constantCoeff_apply]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
  rw [← coeff_embDomain_rename e₁, h, coeff_rename_eq_zero_of_apply_ne_zero e₂ b
    (j := e₁ i) (fun ⟨j, hj⟩ ↦ hdisj i j hj.symm) (by simpa using hi)]
theorem MvPowerSeries.right_eq_C_of_rename_eq_rename (hdisj : ∀ i j, e₁ i ≠ e₂ j)
    (h : rename e₁ a = rename e₂ b) : b = C (constantCoeff a) := by
  have hconst : constantCoeff b = constantCoeff a := by
    rw [← constantCoeff_rename (f := e₂) b, ← h, constantCoeff_rename]
  rw [← hconst]
  exact eq_C_of_rename_eq_rename (fun i j ↦ (hdisj j i).symm) h.symm
end Disjoint
end CommSemiring
section CommRing
variable [CommRing R]
private theorem MvPowerSeries.rename_unitSumUnitEquivFinTwo_assoc_left_family
    (p : MvPowerSeries (Unit ⊕ Unit) R) :
    (![subst (![X 0, X 1] ∘ unitSumUnitEquivFinTwo) p, X 2] ∘
        unitSumUnitEquivFinTwo) =
      (fun s ↦ subst (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree)
        (pairSubstitution (subst
            (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
              (X (Sum.inr (Sum.inl ())))) p) (X (Sum.inr (Sum.inr ()))) s)) := by
  have h₀₁ : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) := hasSubst_pair (by simp) (by simp)
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  funext s
  rcases s with u | u <;> cases u
  · simp only [Function.comp_apply, unitSumUnitEquivFinTwo_inl, Matrix.cons_val_zero,
      Sum.elim_inl]
    rw [subst_comp_subst_apply h₀₁ hrename]
    congr 1
    funext t
    rcases t with v | v <;> cases v
    · simp [subst_X hrename]
    · simp [subst_X hrename]
  · simp [subst_X hrename]
private theorem MvPowerSeries.rename_unitSumUnitEquivFinTwo_assoc_right_family
    (p : MvPowerSeries (Unit ⊕ Unit) R) :
    (![X 0, subst (![X 1, X 2] ∘ unitSumUnitEquivFinTwo) p] ∘
        unitSumUnitEquivFinTwo) =
      (fun s ↦ subst (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree)
        (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (subst
            (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ())))) p) s)) := by
  have h₁₂ : HasSubst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) :=
    hasSubst_pair (by simp) (by simp)
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  funext s
  rcases s with u | u <;> cases u
  · simp [subst_X hrename]
  · simp only [Function.comp_apply, unitSumUnitEquivFinTwo_inr, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Sum.elim_inr]
    rw [subst_comp_subst_apply h₁₂ hrename]
    congr 1
    funext t
    rcases t with v | v <;> cases v
    · simp [subst_X hrename]
    · simp [subst_X hrename]
theorem MvPowerSeries.subst_rename (e : σ → τ) [TendstoCofinite e] (p : MvPowerSeries σ R)
    {g : τ → MvPowerSeries υ R} (hg : HasSubst g) :
    (rename e p).subst g = p.subst (g ∘ e) := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hg]
  simp [subst_X hg, Function.comp_def]
theorem MvPowerSeries.rename_unitSumUnitEquivFinTwo_assoc (p : MvPowerSeries (Unit ⊕ Unit) R)
    (hp : constantCoeff p = 0)
    (hassoc :
      subst (pairSubstitution
          (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
            (X (Sum.inr (Sum.inl ())))) p)
          (X (Sum.inr (Sum.inr ())))) p =
        subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
          (subst (pairSubstitution (X (Sum.inr (Sum.inl ())))
            (X (Sum.inr (Sum.inr ())))) p)) p) :
    subst ![subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1]
        (rename unitSumUnitEquivFinTwo p), X 2]
        (rename unitSumUnitEquivFinTwo p) =
      subst ![(X 0 : MvPowerSeries (Fin 3) R),
        subst ![X 1, X 2] (rename unitSumUnitEquivFinTwo p)]
        (rename unitSumUnitEquivFinTwo p) := by
  have hzero : constantCoeff (rename unitSumUnitEquivFinTwo p) = 0 := by simp [hp]
  obtain hleft := HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hzero
  obtain hright := HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hzero
  rw [subst_rename unitSumUnitEquivFinTwo _ hleft,
    subst_rename unitSumUnitEquivFinTwo _ hright]
  rw [subst_rename unitSumUnitEquivFinTwo _ HasSubst.X_X,
    subst_rename unitSumUnitEquivFinTwo _ HasSubst.X_X]
  have h₀₁ : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) := hasSubst_pair (by simp) (by simp)
  have h₁₂ : HasSubst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) :=
    hasSubst_pair (by simp) (by simp)
  have hz₀₁ : constantCoeff (subst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) p) = 0 :=
    constantCoeff_subst_eq_zero h₀₁ (by rintro (u | u) <;> simp) hp
  have hz₁₂ : constantCoeff (subst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) p) = 0 :=
    constantCoeff_subst_eq_zero h₁₂ (by rintro (u | u) <;> simp) hp
  have hsourceLeft : HasSubst
      (pairSubstitution (subst
          (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
            (X (Sum.inr (Sum.inl ())))) p) (X (Sum.inr (Sum.inr ())))) :=
              hasSubst_pair hz₀₁ (by simp)
  have hsourceRight : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (subst
          (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ())))) p)) :=
            hasSubst_pair (by simp) hz₁₂
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  have h := congrArg (rename unitSumUnitSumUnitEquivFinThree) hassoc
  simp only [rename_eq_subst] at h
  rw [subst_comp_subst_apply hsourceLeft hrename,
    subst_comp_subst_apply hsourceRight hrename] at h
  rw [rename_unitSumUnitEquivFinTwo_assoc_left_family p,
    rename_unitSumUnitEquivFinTwo_assoc_right_family p]
  exact h
end CommRing
section Eval
open WithPiTopology
variable [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [T2Space S] [CompleteSpace S] [Algebra R S] [ContinuousSMul R S]
theorem MvPowerSeries.aeval_rename (e : σ → τ) [TendstoCofinite e] {a : τ → S} {b : σ → S} (ha : HasEval a)
    (hab : ∀ s, b s = a (e s)) (p : MvPowerSeries σ R) :
    aeval ha (rename e p) = eval₂ (algebraMap R S) b p := by
  have hb : HasEval b := by
    rw [show b = a ∘ e from funext hab]
    exact ⟨fun s ↦ ha.hpow (e s), ha.tendsto_zero.comp (TendstoCofinite.tendsto_cofinite e)⟩
  have hfam : (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) = b := by
    funext s
    rw [coe_aeval, Function.comp_apply, eval₂_X, hab]
  have hb' : HasEval fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R) := by
    rw [hfam]; exact hb
  rw [rename_eq_subst, aeval_subst (HasSubst.X_comp e) (continuous_aeval ha) hb' p]
  calc (aeval hb') p
      = eval₂ (algebraMap R S) (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) p :=
        congrFun (coe_aeval hb') p
    _ = eval₂ (algebraMap R S) b p := by rw [hfam]
end Eval
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
section
section
namespace WeierstrassCurve
open MvPowerSeries
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
private theorem hasSubst_unitR :
    HasSubst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) :=
  hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp)
private theorem subst_unitR_toMvPowerSeries_inl :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      ((formalW W).toMvPowerSeries (Sum.inl ())) = formalW W := by
  rw [PowerSeries.subst_toMvPowerSeries hasSubst_unitR, Sum.elim_inl]
  exact PowerSeries.X_subst (formalW W)
private theorem subst_unitR_toMvPowerSeries_inr :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      ((formalW W).toMvPowerSeries (Sum.inr ())) = 0 := by
  rw [PowerSeries.subst_toMvPowerSeries hasSubst_unitR, Sum.elim_inr]
  exact PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_formalW W)
private theorem X_mul_subst_unitR_formalSlope :
    (PowerSeries.X : PowerSeries R) *
      subst (Sum.elim X (fun _ ↦ 0)) (formalSlope W) = formalW W := by
  have h := congrArg (subst
    (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)) (formalSlope_mul_X_add W)
  rw [← coe_substAlgHom hasSubst_unitR] at h
  simp only [map_mul, map_add] at h
  simp only [coe_substAlgHom hasSubst_unitR, subst_unitR_toMvPowerSeries_inl,
    subst_unitR_toMvPowerSeries_inr, subst_X hasSubst_unitR] at h
  have h1 : (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (Sum.inr ()) = 0 := rfl
  have h2 : (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (Sum.inl ()) =
      PowerSeries.X := rfl
  rw [h1, h2] at h
  linear_combination -h
private theorem subst_unitR_formalIntercept :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalIntercept W) = 0 := by
  rw [formalIntercept_def, ← coe_substAlgHom hasSubst_unitR, map_sub, map_mul]
  simp only [coe_substAlgHom hasSubst_unitR, subst_unitR_toMvPowerSeries_inl,
    subst_X hasSubst_unitR]
  have h2 : (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (Sum.inl ()) =
      PowerSeries.X := rfl
  rw [h2]
  linear_combination -X_mul_subst_unitR_formalSlope W
private theorem wEquation_of_X_mul {L : PowerSeries R}
    (hXL : PowerSeries.X * L = formalW W) :
    L = PowerSeries.X ^ 2 + PowerSeries.C W.a₁ * PowerSeries.X * L +
      PowerSeries.C W.a₂ * PowerSeries.X ^ 2 * L + PowerSeries.C W.a₃ * PowerSeries.X * L ^ 2 +
      PowerSeries.C W.a₄ * PowerSeries.X ^ 2 * L ^ 2 +
      PowerSeries.C W.a₆ * PowerSeries.X ^ 2 * L ^ 3 := by
  refine PowerSeries.X_mul_cancel ?_
  rw [hXL]
  conv_lhs => rw [formalW_wEquation W, wEquationRHS_powerSeries]
  rw [← hXL]
  ring
private theorem subst_unitR_formalThirdRoot_eq {L : PowerSeries R}
    (hL : subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalSlope W) = L)
    (hL0 : PowerSeries.constantCoeff L = 0) :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (formalThirdRoot W) =
      -PowerSeries.X - (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2) *
        invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
          PowerSeries.C W.a₆ * L ^ 3) 1 := by
  set D : MvPowerSeries (Unit ⊕ Unit) R := 1 + C W.a₂ * formalSlope W +
    C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3 with hD
  have hDsub : subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) D =
      1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3 := by
    rw [hD, ← coe_substAlgHom hasSubst_unitR]
    simp only [map_add, map_mul, map_pow, map_one]
    rw [coe_substAlgHom hasSubst_unitR]
    simp only [subst_C, ← PowerSeries.C_apply, hL]
  have hD1 : constantCoeff D = 1 := by simp [hD]
  have hD1' : PowerSeries.constantCoeff
      (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) = 1 := by
    simp [hL0]
  have hInv : subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (invOfUnit D 1) =
      invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) 1 := by
    have h := MvPowerSeries.map_invOfUnit (S := R) (u := 1) (v := 1)
      (substAlgHom hasSubst_unitR) hD1
      (by rw [coe_substAlgHom, hDsub]; exact hD1')
    rwa [coe_substAlgHom, hDsub] at h
  rw [formalThirdRoot_def, ← hD, ← coe_substAlgHom hasSubst_unitR]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat]
  rw [coe_substAlgHom hasSubst_unitR]
  simp only [subst_C, subst_X hasSubst_unitR, hInv, subst_unitR_formalIntercept, hL,
    ← PowerSeries.C_apply]
  have h1 : ((Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)) (Sum.inr ()) = 0 := rfl
  have h2 : ((Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R))
      (Sum.inl ()) = PowerSeries.X := rfl
  rw [h1, h2]
  ring
@[simp]
theorem subst_unitR_formalThirdRoot :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalThirdRoot W) = formalInverse W := by
  have hXL : PowerSeries.X *
      subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
        (formalSlope W) = formalW W :=
    X_mul_subst_unitR_formalSlope W
  have hLfix := wEquation_of_X_mul W hXL
  have hL0 : PowerSeries.constantCoeff
      (subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
        (formalSlope W)) = 0 := by
    have := congrArg PowerSeries.constantCoeff hLfix
    simpa [pow_two] using this
  rw [subst_unitR_formalThirdRoot_eq W rfl hL0]
  set L : PowerSeries R :=
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalSlope W) with hLset
  have hden : PowerSeries.constantCoeff (1 + PowerSeries.C W.a₂ * L +
      PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3) = 1 := by simp [hL0]
  set d : PowerSeries R := invOfUnit (1 + PowerSeries.C W.a₂ * L +
    PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3) 1 with hd
  have hUnit2 : (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * d = 1 := mul_invOfUnit _ 1 (by exact_mod_cast hden)
  have hUnit1 := mul_invOfUnit_formalInverseDenom W
  clear_value L d
  refine (isUnit_formalInverseDenom W |>.mul (IsUnit.of_mul_eq_one _ hUnit2)).mul_left_cancel ?_
  rw [formalInverse_def]
  simp only [formalInverseDenom_def] at hUnit1 ⊢
  rw [← hXL] at hUnit1 ⊢
  linear_combination ((1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * PowerSeries.X) * hUnit1 -
    ((1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * (PowerSeries.X * L)) *
      (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2)) * hUnit2 -
    (PowerSeries.C W.a₁ + PowerSeries.C W.a₃ * L) * hLfix
@[simp]
theorem subst_unitR_formalAdd :
    subst (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalAdd W) = PowerSeries.X := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) hasSubst_unitR]
  have h : (fun _ : Unit ↦ subst
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) (formalThirdRoot W)) =
      fun _ : Unit ↦ (formalInverse W : MvPowerSeries Unit R) := by
    funext _
    exact subst_unitR_formalThirdRoot W
  rw [h]
  exact subst_formalInverse_self W
private theorem hasSubst_unitL :
    HasSubst (Sum.elim (fun _ ↦ 0) X : Unit ⊕ Unit → MvPowerSeries Unit R) :=
  hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp)
@[simp]
theorem subst_unitL_formalAdd :
    subst (Sum.elim (fun _ ↦ 0) X : Unit ⊕ Unit → MvPowerSeries Unit R)
      (formalAdd W) = PowerSeries.X := by
  conv_lhs => rw [← rename_swap_formalAdd W]
  rw [subst_rename Sum.swap (formalAdd W) hasSubst_unitL]
  have h : (Sum.elim (fun _ ↦ 0) X : Unit ⊕ Unit → MvPowerSeries Unit R) ∘ Sum.swap =
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit R) := by
    funext s
    match s with
    | .inl () => rfl
    | .inr () => rfl
  rw [h]
  exact subst_unitR_formalAdd W
private theorem coeff_single_eq_one_of_subst_eq_X {f : MvPowerSeries (Unit ⊕ Unit) R}
    {s₀ : Unit ⊕ Unit} {fam : Unit ⊕ Unit → MvPowerSeries Unit R}
    (hfam₀ : fam s₀ = X ()) (hfam : ∀ s ≠ s₀, fam s = 0)
    (hsubst : subst fam f = PowerSeries.X) :
    coeff (Finsupp.single s₀ 1) f = 1 := by
  have hS : HasSubst fam := by
    refine hasSubst_of_constantCoeff_zero fun s ↦ ?_
    rcases eq_or_ne s s₀ with rfl | h
    · rw [hfam₀]
      exact constantCoeff_X ()
    · rw [hfam s h, map_zero]
  have h := congrArg (coeff (Finsupp.single () 1)) hsubst
  rw [coeff_subst hS, PowerSeries.X_apply, coeff_X, ite_eq_left rfl] at h
  rw [finsum_eq_single _ (Finsupp.single s₀ 1) (fun d hd ↦ ?_)] at h
  · rwa [Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀, pow_one,
      coeff_X, ite_eq_left rfl, smul_eq_mul, mul_one] at h
  · rcases Classical.em (∃ s ≠ s₀, d s ≠ 0) with ⟨s, hs, hds⟩ | hd0
    · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds)
        (by rw [hfam s hs, zero_pow hds]), map_zero, smul_zero]
    · push Not at hd0
      have hd' : d = Finsupp.single s₀ (d s₀) := Finsupp.ext fun u ↦ by
        rcases eq_or_ne u s₀ with rfl | hu
        · rw [Finsupp.single_eq_same]
        · simp [hd0 u hu, Ne.symm hu]
      have hne1 : d s₀ ≠ 1 := fun h1 ↦ hd (by rw [hd', h1])
      rw [hd', Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀,
        X_pow_eq () (d s₀), coeff_monomial,
        ite_eq_right (by simpa using fun h ↦ absurd h.symm hne1), smul_zero]
@[simp]
theorem coeff_single_inl_formalAdd :
    coeff (Finsupp.single (Sum.inl ()) 1) (formalAdd W) = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · exact absurd rfl h
      · rfl)
    (subst_unitR_formalAdd W)
@[simp]
theorem coeff_single_inr_formalAdd :
    coeff (Finsupp.single (Sum.inr ()) 1) (formalAdd W) = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · rfl
      · exact absurd rfl h)
    (subst_unitL_formalAdd W)
private theorem degree_two_var (d : Unit ⊕ Unit →₀ ℕ) :
    d.degree = d (Sum.inl ()) + d (Sum.inr ()) := by
  rw [Finsupp.degree_eq_sum]
  simp [Fintype.sum_sum_type]
theorem coeff_formalAdd_sub_eq_zero_of_degree_lt {d : Unit ⊕ Unit →₀ ℕ} (hd : d.degree < 2) :
    coeff d (formalAdd W - X (Sum.inl ()) - X (Sum.inr ())) = 0 := by
  rw [degree_two_var] at hd
  simp only [map_sub, coeff_X]
  have hcase : d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 1 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 1 := by omega
  have hext : ∀ a b, d (Sum.inl ()) = a → d (Sum.inr ()) = b →
      d = Finsupp.single (Sum.inl ()) a + Finsupp.single (Sum.inr ()) b := fun a b ha hb ↦
    Finsupp.ext fun s ↦ by rcases s with u | u <;> simp [← ha, ← hb]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [hext _ _ h1 h2] <;>
    simp [coeff_zero_eq_constantCoeff_apply,
      constantCoeff_formalAdd W, coeff_single_inl_formalAdd W, coeff_single_inr_formalAdd W,
      Finsupp.single_eq_single_iff,
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inl ()) 1),
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inr ()) 1)]
end WeierstrassCurve
end
end

-- TauCeti.Compat.A_IsConcreteLE
section
section
end
end

-- TauCeti.RingTheory.Ideal.Maps
section
section
namespace Ideal
@[simp]
theorem radical_map_radical {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (I : Ideal R) (f : F) :
    (I.radical.map f).radical = (I.map f).radical :=
  le_antisymm (radical_le_radical_iff.mpr (map_radical_le f))
    (radical_mono (map_mono le_radical))
@[simp]
theorem comap_pow_of_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (I : Ideal R) (e : S ≃+* R) (n : ℕ) : (I ^ n).comap e = I.comap e ^ n := by
  rw [← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]
theorem isPrime_map_iff_of_bijective {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Bijective f) {I : Ideal R} :
    (I.map f).IsPrime ↔ I.IsPrime :=
  ⟨fun _ => comap_map_of_bijective f hf (I := I) ▸ comap_isPrime f (I.map f),
    fun _ => map_isPrime_of_equiv (RingEquiv.ofBijective f hf)⟩
@[simp]
theorem map_map_algebraMap {R A B F : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [FunLike F A B] [AlgHomClass F R A B] (φ : F) (I : Ideal R) :
    (I.map (algebraMap R A)).map φ = I.map (algebraMap R B) := by
  rw [← (AlgHom.ofClass φ).comp_algebraMap, ← Ideal.map_map]
  rfl
end Ideal
namespace AlgEquiv
theorem map_eq_span_singleton_and_annihilator {A L L' : Type*} [CommSemiring A]
    [Semiring L] [Semiring L'] [Algebra A L] [Algebra A L'] (e : L ≃ₐ[A] L')
    {𝔞 𝔟 : Ideal A} {a' : L'} (h𝔞 : 𝔞.map (algebraMap A L') = Ideal.span {a'})
    (h𝔟 : 𝔟.map (algebraMap A L') = (Ideal.span {a'}).annihilator) :
    𝔞.map (algebraMap A L) = Ideal.span {e.symm a'} ∧
      𝔟.map (algebraMap A L) = (Ideal.span {e.symm a'}).annihilator := by
  have hmap (𝔠 : Ideal A) :
      𝔠.map (algebraMap A L) = (𝔠.map (algebraMap A L')).comap e.toRingEquiv := by
    rw [← e.symm.toAlgHom.comp_algebraMap, ← Ideal.map_map]
    exact Ideal.map_symm e.toRingEquiv
  have hspan : (Ideal.span {a'}).comap e.toRingEquiv = Ideal.span {e.symm a'} := by
    rw [← Ideal.map_symm, Ideal.map_span, Set.image_singleton]
    simp
  refine ⟨by rw [hmap, h𝔞, hspan], ?_⟩
  rw [hmap, h𝔟, ← hspan]
  ext x
  simp only [Ideal.mem_comap, Submodule.mem_annihilator, smul_eq_mul,
    AlgEquiv.coe_toRingEquiv]
  constructor
  · intro hx y hy
    exact e.injective (by simpa only [map_mul, map_zero] using hx (e y) hy)
  · intro hx y hy
    simpa only [map_mul, e.apply_symm_apply, map_zero] using
      congrArg e (hx (e.symm y) (by simpa only [e.apply_symm_apply] using hy))
end AlgEquiv
end
end

-- TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology
section
section
namespace IsAdic
variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}
theorem isOpen_pow (hI : IsAdic I) (n : ℕ) : IsOpen ((I ^ n : Ideal R) : Set R) :=
  letI := I.adicTopology
  hI ▸ (I.openAddSubgroup n).isOpen
theorem comap {S : Type*} [CommRing S] [TopologicalSpace S] (hI : IsAdic I)
    (e : S ≃+* R) (he : Topology.IsInducing e) : IsAdic (I.comap e) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := IsTopologicalSemiring.toIsTopologicalRing
    { toContinuousAdd := he.continuousAdd e, toContinuousMul := he.continuousMul e }
  have hset (n : ℕ) : ((I.comap e ^ n : Ideal S) : Set S) =
      e ⁻¹' ((I ^ n : Ideal R) : Set R) := by
    rw [← Ideal.comap_pow_of_ringEquiv, Ideal.coe_comap]
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hset]
    exact (hI.isOpen_pow n).preimage he.continuous
  · rw [he.nhds_eq_comap (0 : S), map_zero, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp ht
    exact ⟨n, by rw [hset]; exact fun b hb ↦ hts (hn hb)⟩
theorem isClosed_pow (hI : IsAdic I) (n : ℕ) : IsClosed ((I ^ n : Ideal R) : Set R) :=
  have : NonarchimedeanRing R := hI ▸ I.nonarchimedean
  AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup (hI.isOpen_pow n)
theorem isOpen_iff_le_of_isRadical (hI : IsAdic I) {P : Ideal R} (hP : P.IsRadical) :
    IsOpen (P : Set R) ↔ I ≤ P := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (h.mem_nhds P.zero_mem)
    exact fun x hx ↦ hP ⟨n, hn (Ideal.pow_mem_pow hx n)⟩
  · exact AddSubgroup.isOpen_mono (H₁ := I.toAddSubgroup) (H₂ := P.toAddSubgroup) h
      (by simpa using hI.isOpen_pow 1)
open Filter Topology in
theorem tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ} {g : γ → R} {e : γ → ℕ}
    (hg : ∀ᶠ i in l, g i ∈ I ^ e i) (he : Tendsto e l atTop) : Tendsto g l (𝓝 0) :=
  hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ ↦ by
    filter_upwards [hg, he.eventually_ge_atTop k] with i hi hik
    exact Ideal.pow_le_pow_right hik hi
theorem isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a :=
  hI.tendsto_zero_of_mem_pow (.of_forall (Ideal.pow_mem_pow ha)) Filter.tendsto_id
theorem isTopologicallyNilpotent_iff_mem_radical (hI : IsAdic I) {a : R} :
    IsTopologicallyNilpotent a ↔ a ∈ I.radical := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨n, hn⟩ := ha.exists_pow_mem_of_mem_nhds ((hI.isOpen_pow 1).mem_nhds (by simp))
    exact Ideal.mem_radical_iff.mpr ⟨n, by simpa using hn⟩
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
    refine hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ ↦
      Filter.eventually_atTop.2 ⟨n * k, fun m hm ↦ ?_⟩
    rw [← Nat.add_sub_of_le hm, pow_add, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hn k)
theorem radical_eq {J : Ideal R} (hI : IsAdic I) (hJ : IsAdic J) :
    I.radical = J.radical := by
  ext a
  exact hI.isTopologicallyNilpotent_iff_mem_radical.symm.trans
    hJ.isTopologicallyNilpotent_iff_mem_radical
theorem le_radical {J : Ideal R} (hI : IsAdic I) (hJ : IsAdic J) : I ≤ J.radical := by
  rw [← hI.radical_eq hJ]
  exact Ideal.le_radical
theorem isAdic_iff_isOpen_and_exists_pow_le {J : Ideal R} (hI : IsAdic I) :
    IsAdic J ↔ IsOpen (J : Set R) ∧ ∃ n : ℕ, J ^ n ≤ I := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  constructor
  · intro hJ
    refine ⟨by simpa using hJ.isOpen_pow 1, ?_⟩
    obtain ⟨n, -, hn⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp
      ((by simpa using hI.isOpen_pow 1 : IsOpen (I : Set R)).mem_nhds I.zero_mem)
    exact ⟨n, hn⟩
  · rintro ⟨hJ, k, hk⟩
    obtain ⟨m, -, hm⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (hJ.mem_nhds J.zero_mem)
    rw [isAdic_iff]
    constructor
    · intro n
      refine Submodule.isOpen_mono ?_ (hI.isOpen_pow (m * n))
      rw [pow_mul]
      exact Ideal.pow_right_mono hm n
    · intro s hs
      obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hs
      refine ⟨k * n, subset_trans ?_ hn⟩
      rw [pow_mul]
      exact Ideal.pow_right_mono hk n
theorem exists_pow_succ_le {J : Ideal R} (hI : IsAdic I) (hJ : IsOpen (J : Set R)) :
    ∃ n : ℕ, I ^ (n + 1) ≤ J := by
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (hJ.mem_nhds J.zero_mem)
  exact ⟨n, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩
theorem radical (hI : IsAdic I) (hfg : I.radical.FG) : IsAdic I.radical := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  apply hI.isAdic_iff_isOpen_and_exists_pow_le.mpr
  exact ⟨Submodule.isOpen_mono Ideal.le_radical (by simpa using hI.isOpen_pow 1),
    Ideal.exists_pow_le_of_le_radical_of_fg le_rfl hfg⟩
theorem isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  hI ▸ I.isLinearTopology
theorem continuous_of_map_le_radical {S : Type*} [CommRing S] [TopologicalSpace S] {J : Ideal S}
    (hI : IsAdic I) (hJ : IsAdic J) (hfg : I.FG) {f : R →+* S} (hf : I.map f ≤ J.radical) :
    Continuous f := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := hJ ▸ J.nonarchimedean.toIsTopologicalRing
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hf (hfg.map f)
  refine continuous_of_tendsto_nhds_zero f ?_
  rw [hI.hasBasis_nhds_zero.tendsto_iff hJ.hasBasis_nhds_zero]
  refine fun n _ ↦ ⟨k * n, trivial, fun x hx ↦ ?_⟩
  have hmem : f x ∈ (I ^ (k * n)).map f := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow, pow_mul] at hmem
  exact Ideal.pow_right_mono hk n hmem
theorem map_le_radical_of_continuous {S : Type*} [CommRing S] [TopologicalSpace S]
    {J : Ideal S} (hI : IsAdic I) (hJ : IsAdic J) {f : R →+* S} (hf : Continuous f) :
    I.map f ≤ J.radical := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact hJ.isTopologicallyNilpotent_iff_mem_radical.mp
    ((hI.isTopologicallyNilpotent_of_mem hx).map hf)
theorem continuous_iff_map_le_radical {S : Type*} [CommRing S] [TopologicalSpace S]
    {J : Ideal S} {K : Ideal R} (hI : IsAdic I) (hJ : IsAdic J) (hK : IsAdic K)
    (hKfg : K.FG) {f : R →+* S} : Continuous f ↔ I.map f ≤ J.radical := by
  refine ⟨hI.map_le_radical_of_continuous hJ, fun hf ↦ ?_⟩
  apply hK.continuous_of_map_le_radical hJ hKfg
  calc
    K.map f ≤ K.radical.map f := Ideal.map_mono Ideal.le_radical
    _ = I.radical.map f := congrArg (Ideal.map f) (hK.radical_eq hI)
    _ ≤ (I.map f).radical := Ideal.map_radical_le f
    _ ≤ J.radical := Ideal.radical_le_radical_iff.mpr hf
theorem continuous_iff_forall_isTopologicallyNilpotent {S : Type*} [CommRing S]
    [TopologicalSpace S] {J : Ideal S} {K : Ideal R} (hI : IsAdic I) (hJ : IsAdic J)
    (hK : IsAdic K) (hKfg : K.FG) {f : R →+* S} :
    Continuous f ↔ ∀ a ∈ I, IsTopologicallyNilpotent (f a) := by
  rw [hI.continuous_iff_map_le_radical hJ hK hKfg, Ideal.map_le_iff_le_comap]
  simp only [IsConcreteLE.le_iff, Ideal.mem_comap, hJ.isTopologicallyNilpotent_iff_mem_radical]
theorem of_radical_eq {J : Ideal R} (hI : IsAdic I) (hIfg : I.FG) (hJfg : J.FG)
    (h : I.radical = J.radical) : IsAdic J := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans h.le) hIfg
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans h.ge) hJfg
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  ·
    refine Submodule.isOpen_mono ?_ (hI.isOpen_pow (k * n))
    rw [pow_mul]
    exact Ideal.pow_right_mono hk n
  ·
    obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hs
    refine ⟨m * n, subset_trans ?_ hn⟩
    rw [pow_mul]
    exact Ideal.pow_right_mono hm n
theorem map_of_isOpenQuotientMap {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing S]
    {I : Ideal R} (hI : IsAdic I) (f : R →+* S) (hf : IsOpenQuotientMap f) :
    IsAdic (I.map f) := by
  have hmap (n : ℕ) : (((I.map f) ^ n : Ideal S) : Set S) =
      f '' ((I ^ n : Ideal R) : Set R) := by
    rw [← Ideal.map_pow, Ideal.map_eq_image_of_surjective f hf.surjective]
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hmap]
    exact hf.isOpenMap _ (hI.isOpen_pow n)
  · obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp
      (hf.continuous.continuousAt.preimage_mem_nhds (by simpa using hs))
    refine ⟨n, ?_⟩
    rw [hmap]
    exact Set.image_subset_iff.mpr hn
end IsAdic
theorem Ideal.adicTopology_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (h : I.radical = J.radical) :
    I.adicTopology = J.adicTopology :=
  letI := I.adicTopology
  IsAdic.of_radical_eq (I := I) rfl hIfg hJfg h
end
end

-- TauCeti.Data.Finsupp.Order
section
section
namespace Finsupp
variable {ι : Type*} [LinearOrder ι]
theorem filter_lt_add_single_add_filter_gt {M : Type*} [AddZeroClass M] (f : ι →₀ M) (i : ι) :
    f.filter (· < i) + single i (f i) + f.filter (i < ·) = f := by
  ext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [hj, hj.not_gt, single_eq_of_ne hj.ne]
  · simp
  · simp [hj, hj.not_gt, single_eq_of_ne hj.ne']
theorem exists_eq_single_add_of_not_forall_le (f : ι →₀ ℕ) {l : ι}
    (h : ¬ ∀ i ∈ f.support, l ≤ i) :
    ∃ (i : ι) (g : ι →₀ ℕ), i < l ∧ (∀ j ∈ g.support, i ≤ j) ∧ f = single i 1 + g := by
  simp only [not_forall, not_le] at h
  obtain ⟨j, hj, hjl⟩ := h
  have hne : f.support.Nonempty := ⟨j, hj⟩
  let i := f.support.min' hne
  have hi : i ∈ f.support := f.support.min'_mem hne
  refine ⟨i, f - single i 1, (f.support.min'_le j hj).trans_lt hjl, fun k hk ↦ ?_, ?_⟩
  · exact f.support.min'_le k (support_tsub hk)
  · simpa only [add_comm] using (sub_add_single_one_cancel (mem_support_iff.1 hi)).symm
end Finsupp
end
end

-- TauCeti.Data.Finsupp.Weight
section
section
namespace Finsupp
@[simp]
theorem weight_toFinsupp {σ M : Type*} [DecidableEq σ] [AddCommMonoid M]
    (w : σ → M) (s : Multiset σ) :
    weight w s.toFinsupp = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, map_add, weight_single]
    simpa using congrArg (w i + ·) ih
theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (t : σ →₀ ℕ) (a : M) :
    (t.prod fun _ n ↦ a ^ n) = a ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, degree_apply]
@[simp]
theorem degree_optionElim {σ R : Type*} [AddCommMonoid R] (f : σ →₀ R) (y : R) :
    (f.optionElim y).degree = y + f.degree := by
  have h (g : Option σ →₀ R) : g.degree = g.sum fun _ e ↦ e := degree_apply g
  rw [h, sum_option_index _ _ (fun _ ↦ rfl) fun _ _ _ ↦ rfl, optionElim_apply_none,
    some_optionElim, degree_apply, Finsupp.sum]
theorem prod_pow_optionElim {α N : Type*} [CommMonoid N] (c : Option α → N) (n : ℕ)
    (f : α →₀ ℕ) :
    (f.optionElim n).prod (c · ^ ·) = c none ^ n * f.prod (fun i k ↦ c (Option.some i) ^ k) := by
  rw [prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    optionElim_apply_none, some_optionElim]
theorem prod_pow_sumElim {α β N : Type*} [CommMonoid N] (a : α →₀ ℕ) (b : β →₀ ℕ)
    (c : α → N) (d : β → N) :
    (a.sumElim b).prod (Sum.elim c d · ^ ·) = a.prod (c · ^ ·) * b.prod (d · ^ ·) := by
  simp only [prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
theorem mul_prod_pow_sumElim {α β N : Type*} [CommMonoid N] (x : N)
    (a : α →₀ ℕ) (b : β →₀ ℕ) (c : α → N) (d : β → N) :
    x * (a.sumElim b).prod (Sum.elim c d · ^ ·) =
      x * b.prod (d · ^ ·) * a.prod (c · ^ ·) := by
  rw [prod_pow_sumElim, mul_comm (a.prod (c · ^ ·)) (b.prod (d · ^ ·)), ← mul_assoc]
theorem pow_degree_le_pow_degree_optionElim {σ R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) (f : σ →₀ ℕ) (m : ℕ) :
    a ^ f.degree ≤ b ^ (f.optionElim m).degree := by
  rw [degree_optionElim, pow_add]
  exact (pow_le_pow_left₀ ha hab _).trans (le_mul_of_one_le_left (pow_nonneg (ha.trans hab) _)
    (one_le_pow₀ hb))
end Finsupp
namespace Finsupp
variable {σ M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
theorem weight_le_degree_nsmul_of_mem_support (f : σ →₀ ℕ) {w : σ → M} {c : M}
    (hw : ∀ s ∈ f.support, w s ≤ c) : weight w f ≤ degree f • c := by
  rw [weight_apply, degree_apply, Finsupp.sum, ← Finset.sum_nsmul_assoc]
  gcongr with s hs
  exact hw s hs
theorem weight_le_degree_nsmul (f : σ →₀ ℕ) {w : σ → M} {c : M} (hw : ∀ s, w s ≤ c) :
    weight w f ≤ degree f • c :=
  weight_le_degree_nsmul_of_mem_support f fun s _ ↦ hw s
theorem weight_le_degree_nsmul_of_monotone [Preorder σ] (f : σ →₀ ℕ) {w : σ → M}
    (hw : Monotone w) {i : σ} (hf : ∀ s ∈ f.support, s ≤ i) : weight w f ≤ degree f • w i :=
  weight_le_degree_nsmul_of_mem_support f fun s hs ↦ hw (hf s hs)
end Finsupp
namespace Finsupp
variable {σ M : Type*}
theorem weight_filter_lt_add_smul_add_weight_filter_gt [LinearOrder σ] {R : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (c : σ → M) (w : σ →₀ R) (i : σ) :
    weight c (w.filter (· < i)) + w i • c i + weight c (w.filter (i < ·)) = weight c w := by
  conv_rhs => rw [← filter_lt_add_single_add_filter_gt w i]
  rw [map_add, map_add, weight_single]
theorem weight_smul_left {R S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DistribSMul S M] [SMulCommClass R S M] (s : S) (c : σ → M) (w : σ →₀ R) :
    weight (s • c) w = s • weight c w := by
  simp only [weight_apply, smul_sum, Pi.smul_apply]
  exact sum_congr fun _ _ ↦ smul_comm _ s _
theorem weight_comp_eq_apply_linearCombination {D : Type*} [AddCommMonoid M] [AddCommMonoid D]
    (f : M →+ D) (w : σ → M) (u : σ →₀ ℕ) :
    weight (f ∘ w) u = f (linearCombination ℕ w u) := by
  simp [weight_apply, linearCombination_apply, map_finsuppSum]
end Finsupp
namespace Finsupp
theorem weight_ite_fst_eq_sum {ι κ R : Type*} [Fintype κ] [DecidableEq ι] [Semiring R]
    (e : ι × κ →₀ R) (b : ι) :
    weight (fun p : ι × κ ↦ if p.1 = b then (1 : R) else 0) e = ∑ l, e (b, l) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, Finsupp.add_apply, Finset.sum_add_distrib]
  | single p n =>
    obtain ⟨h, l⟩ := p
    by_cases hb : h = b
    · subst hb
      classical
      simp [Finsupp.weight_single, Finsupp.single_apply]
    · simp [Finsupp.weight_single, hb]
end Finsupp
namespace Finsupp
theorem weight_ite_eq_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (e : σ →₀ R) (h : τ) :
    weight (fun j ↦ if b j = h then (1 : R) else 0) e = e.mapDomain b h := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, mapDomain_add, Finsupp.add_apply]
  | single j n => by_cases hj : b j = h <;> simp [weight_single, mapDomain_single, hj]
end Finsupp
namespace Finsupp
theorem weight_ite_sumElim_eq_add_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (a : τ →₀ R) (e : σ →₀ R) (h : τ) :
    weight (fun v ↦ if Sum.elim id b v = h then (1 : R) else 0) (a.sumElim e) =
      a h + e.mapDomain b h := by
  rw [weight_ite_eq_mapDomain_apply, sumElim_eq_add, mapDomain_add, ← mapDomain_comp,
    ← mapDomain_comp]
  simp
end Finsupp
namespace Finsupp
theorem natCast_weight_eq_of_support_subset {σ : Type*} [DecidableEq σ] {s : Finset σ}
    (μ : (s → ℤ) →+ ℤ) {w : σ → ℕ} (hμ : ∀ i : s, μ (Pi.single i 1) = w i) {a : σ →₀ ℕ}
    (ha : a.support ⊆ s) : (weight w a : ℤ) = μ fun i ↦ (a i : ℤ) := by
  rw [weight_apply, Finsupp.sum_of_support_subset a ha _ (by simp), Nat.cast_sum,
    ← Finset.sum_coe_sort s]
  conv_rhs => rw [← Finset.univ_sum_single fun i : s ↦ (a i : ℤ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (Pi.single i (a i : ℤ) : s → ℤ) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul', Nat.smul_one_eq_cast]
  rw [hc, map_nsmul, hμ]
  simp
end Finsupp
namespace Finsupp
instance finite_degree_eq {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree = n} :=
  (finite_of_degree_eq n).to_subtype
instance finite_degree_le {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree ≤ n} :=
  (finite_of_degree_le n).to_subtype
instance fintypeDegreeEq {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    Fintype {s : σ →₀ ℕ // s.degree = n} :=
  Fintype.ofFinset (p := {s : σ →₀ ℕ | s.degree = n}) ((Finset.univ : Finset σ).finsuppAntidiag n)
    fun s ↦ by simp [Finset.mem_finsuppAntidiag, degree_eq_sum]
end Finsupp
end
end

-- TauCeti.RingTheory.MvPowerSeries.Evaluation
section
section
namespace MvPowerSeries
open scoped WithPiTopology
@[simp]
theorem eval₂_zero {σ R S : Type*} [CommRing R] [UniformSpace R] [CommRing S] [UniformSpace S]
    (φ : R →+* S) (a : σ → S) : eval₂ φ a (0 : MvPowerSeries σ R) = 0 := by
  simpa using eval₂_coe φ a 0
section Eval
variable {σ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
variable {φ : R →+* S} {a : σ → S} {I : Ideal S}
theorem eval₂_sub_eval₂_mem (hφ : Continuous φ) (ha : HasEval a) {b : σ → S}
    (hb : HasEval b) (hI : IsClosed (I : Set S)) (hab : ∀ i, a i - b i ∈ I)
    (f : MvPowerSeries σ R) : eval₂ φ a f - eval₂ φ b f ∈ I := by
  classical
  have hs := (hasSum_eval₂ hφ ha f).sub (hasSum_eval₂ hφ hb f)
  rw [← hs.tsum_eq]
  apply tsum_mem hI
  intro d
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]
  simp only [map_mul, Finsupp.prod, map_prod, map_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Ideal.Quotient.eq.mpr (hab i)]
theorem continuous_eval₂_of_continuous [Finite σ] {X : Type*} [TopologicalSpace X]
    (hφ : Continuous φ) {a : X → σ → S} (ha : ∀ i, Continuous (fun x ↦ a x i))
    (heval : ∀ x, HasEval (a x)) (f : MvPowerSeries σ R) :
    Continuous (fun x ↦ eval₂ φ (a x) f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_sub_nhds_zero_iff.mp
  apply (IsLinearTopology.hasBasis_open_ideal (R := S)).tendsto_right_iff.mpr
  intro I hI
  have hargs : ∀ᶠ y in nhds x, ∀ i, a y i - a x i ∈ I := by
    apply Filter.eventually_all.mpr
    intro i
    have hzero : Filter.Tendsto (fun y ↦ a y i - a x i) (nhds x) (nhds 0) := by
      simpa only [sub_self] using ((ha i).continuousAt (x := x)).sub_const (a x i)
    exact hzero.eventually (hI.mem_nhds I.zero_mem)
  filter_upwards [hargs] with y hy
  exact eval₂_sub_eval₂_mem hφ (heval y) (heval x)
    (I.toAddSubgroup.isClosed_of_isOpen hI) hy f
theorem eval₂_mem_pow (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {k : ℕ}
    (hmem : ∀ i, a i ∈ I ^ k) (f : MvPowerSeries σ R)
    (hcc : φ (constantCoeff f) ∈ I ^ k) :
    eval₂ φ a f ∈ I ^ k := by
  classical
  have htot := hasSum_eval₂ hφ ha f
  have hval : ∀ d : σ →₀ ℕ, φ (coeff d f) * d.prod (fun s e ↦ a s ^ e) ∈ I ^ k := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using hcc
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (hmem i) _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))
  have hsum := tsum_mem (hI.isClosed_pow k) hval
  rwa [htot.tsum_eq] at hsum
theorem eval₂_mem_pow_add_mul (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {j c k : ℕ}
    (hmem : ∀ i, a i ∈ I ^ j) (f : MvPowerSeries σ R)
    (hcoeff : ∀ d : σ →₀ ℕ, φ (coeff d f) ∈ I ^ k)
    (hlow : ∀ d : σ →₀ ℕ, d.degree < c → φ (coeff d f) = 0) :
    eval₂ φ a f ∈ I ^ (k + c * j) := by
  classical
  have htot := hasSum_eval₂ hφ ha f
  have hval : ∀ d : σ →₀ ℕ, φ (coeff d f) * d.prod (fun s e ↦ a s ^ e) ∈ I ^ (k + c * j) := by
    intro d
    rcases lt_or_ge d.degree c with hlt | hge
    · rw [hlow d hlt, zero_mul]
      exact zero_mem _
    · rw [pow_add]
      apply Ideal.mul_mem_mul (hcoeff d)
      apply Ideal.pow_le_pow_right (Nat.mul_le_mul_right j hge)
      have h : d.prod (fun s e ↦ a s ^ e) ∈ (I ^ j) ^ d.degree := by
        rw [← Finsupp.prod_pow_eq_pow_degree]
        exact Ideal.prod_mem_prod fun s _ ↦ Ideal.pow_mem_pow (hmem s) (d s)
      rwa [← pow_mul, Nat.mul_comm] at h
  have hsum := tsum_mem (hI.isClosed_pow (k + c * j)) hval
  rwa [htot.tsum_eq] at hsum
theorem eval₂_mem_pow_mul (hφ : Continuous φ) (ha : HasEval a) (hI : IsAdic I) {j c : ℕ}
    (hmem : ∀ i, a i ∈ I ^ j) (f : MvPowerSeries σ R)
    (hcoeff : ∀ d : σ →₀ ℕ, d.degree < c → φ (coeff d f) = 0) :
    eval₂ φ a f ∈ I ^ (c * j) := by
  simpa using eval₂_mem_pow_add_mul (k := 0) hφ ha hI hmem f (fun _ ↦ by simp) hcoeff
theorem eval₂_sub_constantCoeff_mem (hφ : Continuous φ) (ha : HasEval a)
    (hI : IsAdic I) (hmem : ∀ i, a i ∈ I) (f : MvPowerSeries σ R) :
    eval₂ φ a f - φ (constantCoeff f) ∈ I := by
  have key := eval₂_mem_pow (k := 1) hφ ha hI (by simpa using hmem)
    (f - C (constantCoeff f)) (by simp)
  rw [pow_one] at key
  have hsplit : eval₂ φ a (f - C (constantCoeff f)) = eval₂ φ a f - φ (constantCoeff f) := by
    rw [← coe_eval₂Hom hφ ha, map_sub, coe_eval₂Hom hφ ha, eval₂_C]
  rwa [hsplit] at key
theorem isTopologicallyNilpotent_eval₂_iff (hφ : Continuous φ) (ha : HasEval a)
    (f : MvPowerSeries σ R) :
    IsTopologicallyNilpotent (eval₂ φ a f) ↔ IsTopologicallyNilpotent (φ (constantCoeff f)) := by
  have hg : IsTopologicallyNilpotent (eval₂ φ a (f - C (constantCoeff f))) := by
    rw [← coe_eval₂Hom hφ ha]
    exact IsTopologicallyNilpotent.map (by rw [coe_eval₂Hom]; exact continuous_eval₂ hφ ha)
      (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp))
  have hsplit : eval₂ φ a f = φ (constantCoeff f) + eval₂ φ a (f - C (constantCoeff f)) := by
    rw [← coe_eval₂Hom hφ ha, map_sub, coe_eval₂Hom hφ ha, eval₂_C, add_sub_cancel]
  simp_rw [← IsTopologicallyNilpotent.mem_topologicalNilradical_iff] at hg ⊢
  rw [hsplit, Ideal.add_mem_iff_left _ hg]
end Eval
section HasEval
variable {σ : Type*} {S : Type*} [CommRing S] [TopologicalSpace S] {a : σ → S} {I : Ideal S}
theorem hasEval_of_finite_of_isTopologicallyNilpotent [Finite σ]
    (h : ∀ i, IsTopologicallyNilpotent (a i)) : HasEval a where
  hpow := h
  tendsto_zero := by simp [Filter.cofinite_eq_bot]
theorem hasEval_finTwo {x y : S} (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : HasEval ![x, y] :=
  hasEval_of_finite_of_isTopologicallyNilpotent fun s ↦ by fin_cases s <;> assumption
theorem hasEval_of_mem [Finite σ] (hI : IsAdic I) (hmem : ∀ i, a i ∈ I) : HasEval a :=
  hasEval_of_finite_of_isTopologicallyNilpotent fun s ↦ hI.isTopologicallyNilpotent_of_mem (hmem s)
end HasEval
section Surjective
variable {σ : Type*}
variable {R : Type*} [CommRing R] [UniformSpace R] [IsTopologicalSemiring R] [IsUniformAddGroup R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [CompleteSpace S]
    [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
variable {φ : R →+* S} {a : σ → S} {I : Ideal S}
theorem eval₂_surjective [Finite σ] (hφ : Continuous φ) (hI : IsAdic I)
    (hspan : Ideal.span (Set.range a) = I)
    (hres : Function.Surjective ((Ideal.Quotient.mk I).comp φ)) :
    Function.Surjective (eval₂ φ a : MvPowerSeries σ R → S) := by
  have ha : HasEval a := hasEval_of_mem hI fun i ↦ hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hmap : (Ideal.span (Set.range X)).map (eval₂Hom hφ ha) = I := by
    rw [Ideal.map_span, ← Set.range_comp, ← hspan]
    congr 2
    ext i
    simp [coe_eval₂Hom, eval₂_X]
  have : IsHausdorff ((Ideal.span (Set.range X)).map (eval₂Hom hφ ha)) S :=
    hmap ▸ hI.isHausdorff_iff.mpr ‹_›
  rw [← coe_eval₂Hom hφ ha]
  refine surjective_of_mk_map_comp_surjective (I := Ideal.span (Set.range X)) (eval₂Hom hφ ha) ?_
  rw [hmap]
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := hres (Ideal.Quotient.mk I y)
  exact ⟨C r, by simpa [coe_eval₂Hom, eval₂_C] using hr⟩
end Surjective
theorem exists_surjective_ringHom_of_isAdicComplete {σ A R : Type*} [Finite σ] [CommRing A]
    [CommRing R] {I : Ideal R} [IsAdicComplete I R] (s : A →+* R)
    (hs : Function.Surjective ((Ideal.Quotient.mk I).comp s)) (x : σ → R)
    (hx : Ideal.span (Set.range x) = I) :
    ∃ φ : MvPowerSeries σ A →+* R, Function.Surjective φ ∧ φ.comp C = s ∧ ∀ i, φ (X i) = x i := by
  let : WithIdeal R := ⟨I⟩
  let : UniformSpace A := ⊥
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.mp ‹_›
  have hs' : Continuous s := continuous_of_discreteTopology
  have ha : HasEval x := hasEval_of_mem hI fun i ↦ hx ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨eval₂Hom hs' ha, ?_, ?_, fun i ↦ ?_⟩
  · rw [coe_eval₂Hom]
    exact eval₂_surjective hs' hI hx hs
  · ext a
    simp [coe_eval₂Hom, eval₂_C]
  · simp [coe_eval₂Hom, eval₂_X]
end MvPowerSeries
end
end

-- TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
section
section
namespace IsLinearTopology
theorem nonarchimedeanAddGroup (R : Type*) {M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [IsLinearTopology R M] :
    NonarchimedeanAddGroup M where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, hNU⟩ := (hasBasis_open_submodule R).mem_iff.1 hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, hNU⟩
theorem nonarchimedeanRing (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsLinearTopology R R] : NonarchimedeanRing R where
  is_nonarchimedean := (nonarchimedeanAddGroup R (M := R)).is_nonarchimedean
end IsLinearTopology
end
end

-- TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
section
open Filter Topology
section
variable {R : Type*} [MonoidWithZero R] [HasDistribNeg R] [TopologicalSpace R] [ContinuousNeg R]
theorem IsTopologicallyNilpotent.neg {a : R} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (-a) := by
  have ht : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := ha
  have hneg : Tendsto (fun n : ℕ ↦ -(a ^ n)) atTop (𝓝 0) := by simpa using ht.neg
  unfold IsTopologicallyNilpotent
  rw [tendsto_def] at ht hneg ⊢
  intro U hU
  filter_upwards [ht U hU, hneg U hU] with n h1 h2
  rcases Nat.even_or_odd n with he | ho
  · simpa [he.neg_pow] using h1
  · simpa [ho.neg_pow] using h2
@[simp]
theorem isTopologicallyNilpotent_neg {a : R} :
    IsTopologicallyNilpotent (-a) ↔ IsTopologicallyNilpotent a :=
  ⟨fun h ↦ by simpa using h.neg, IsTopologicallyNilpotent.neg⟩
section Pow
variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M]
theorem IsTopologicallyNilpotent.pow {a : M} (ha : IsTopologicallyNilpotent a) {n : ℕ}
    (hn : n ≠ 0) : IsTopologicallyNilpotent (a ^ n) := by
  have h := ha.comp
    (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn)) tendsto_id)
  simpa only [IsTopologicallyNilpotent, Function.comp_def, id, pow_mul] using h
end Pow
section Absorb
variable {A : Type*} [Ring A] [TopologicalSpace A] [SeparatelyContinuousMul A]
theorem eventually_mul_pow_mem_of_isTopologicallyNilpotent {s : A}
    (hs : IsTopologicallyNilpotent s) {B : Subring A} (hB : IsOpen (B : Set A)) (a : A) :
    ∀ᶠ n : ℕ in atTop, a * s ^ n ∈ B :=
  hs ((hB.preimage (continuous_const_mul a)).mem_nhds (by simp))
theorem exists_mul_pow_mem_of_isTopologicallyNilpotent {s : A}
    (hs : IsTopologicallyNilpotent s) {B : Subring A} (hB : IsOpen (B : Set A)) (a : A) :
    ∃ n : ℕ, a * s ^ n ∈ B :=
  (eventually_mul_pow_mem_of_isTopologicallyNilpotent hs hB a).exists
end Absorb
section Pow
variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M] [SeparatelyContinuousMul M]
theorem IsTopologicallyNilpotent.of_pow {a : M} {m : ℕ} (hm : m ≠ 0)
    (h : IsTopologicallyNilpotent (a ^ m)) : IsTopologicallyNilpotent a := by
  intro U hU
  have hr : ∀ᶠ q : ℕ in atTop, ∀ r ∈ Set.Iio m, a ^ r * (a ^ m) ^ q ∈ U :=
    (eventually_all_finite (Set.finite_Iio m)).mpr fun r _ ↦
      h ((continuous_const_mul (a ^ r)).tendsto' 0 0 (mul_zero _) hU)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  rw [Filter.mem_map, mem_atTop_sets]
  refine ⟨m * N, fun k hk ↦ ?_⟩
  have hq : N ≤ k / m := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)).mpr (by rwa [mul_comm])
  have hk' := hN (k / m) hq (k % m) (Nat.mod_lt k (Nat.pos_of_ne_zero hm))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div] at hk'
end Pow
section Prod
variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] [TopologicalSpace M]
  [TopologicalSpace N]
@[simp]
theorem Prod.isTopologicallyNilpotent_iff {x : M × N} :
    IsTopologicallyNilpotent x ↔ IsTopologicallyNilpotent x.1 ∧ IsTopologicallyNilpotent x.2 := by
  simp only [IsTopologicallyNilpotent, Prod.tendsto_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_zero,
    Prod.snd_zero]
end Prod
section Jacobson
variable {R : Type*} [CommRing R] [TopologicalSpace R]
theorem IsTopologicallyNilpotent.mem_jacobson_bot {I : Ideal R} (hI : IsOpen (I : Set R))
    (hIJ : I ≤ (⊥ : Ideal R).jacobson) {a : R} (ha : IsTopologicallyNilpotent a) :
    a ∈ (⊥ : Ideal R).jacobson :=
  (Ideal.isRadical_jacobson ⊥).radical_le_iff.mpr hIJ
    (ha.exists_pow_mem_of_mem_nhds (hI.mem_nhds I.zero_mem))
theorem topologicalNilradical_le_jacobson_bot [IsLinearTopology R R] {I : Ideal R}
    (hI : IsOpen (I : Set R)) (hIJ : I ≤ (⊥ : Ideal R).jacobson) :
    topologicalNilradical R ≤ (⊥ : Ideal R).jacobson := fun _ ha ↦
  (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.mp ha).mem_jacobson_bot hI hIJ
theorem IsTopologicallyNilpotent.isUnit_add_left [IsLinearTopology R R]
    (hR : topologicalNilradical R ≤ (⊥ : Ideal R).jacobson) {t u : R}
    (ht : IsTopologicallyNilpotent t) (hu : IsUnit u) : IsUnit (u + t) := by
  obtain ⟨u, rfl⟩ := hu
  have htj : t ∈ (⊥ : Ideal R).jacobson :=
    hR (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.mpr ht)
  rw [Ideal.jacobson_bot] at htj
  have h := Ring.mem_jacobson_iff.mp htj ↑u⁻¹
  have e : (u : R) * (t * ↑u⁻¹ + 1) = u + t := by
    calc (u : R) * (t * ↑u⁻¹ + 1) = t * (↑u * ↑u⁻¹) + u := by ring
      _ = u + t := by rw [u.mul_inv, mul_one, add_comm]
  rw [← e]; exact u.isUnit.mul h
end Jacobson
section MultisetProd
variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsLinearTopology S S] [ContinuousNeg S]
theorem IsTopologicallyNilpotent.prod_one_sub_sub_one {K : Type*} [CommRing K] [Algebra K S]
    {a : S} (ha : IsTopologicallyNilpotent a) (s : Multiset K) :
    IsTopologicallyNilpotent ((s.map fun μ ↦ 1 - algebraMap K S μ * a).prod - 1) := by
  induction s using Multiset.induction_on with
  | empty => simpa using IsTopologicallyNilpotent.zero
  | cons μ s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      show (1 - algebraMap K S μ * a) * (s.map fun μ ↦ 1 - algebraMap K S μ * a).prod - 1 =
        ((s.map fun μ ↦ 1 - algebraMap K S μ * a).prod - 1) +
          -(algebraMap K S μ * a * (s.map fun μ ↦ 1 - algebraMap K S μ * a).prod) by ring]
    exact ih.add ((ha.mul_left _).mul_right _).neg
end MultisetProd
end
end

-- TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
section
open Filter Topology
section
variable {A : Type*} [Ring A] [UniformSpace A] [T2Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [NonarchimedeanAddGroup A]
omit [T2Space A] [IsTopologicalRing A] in
theorem IsTopologicallyNilpotent.summable_pow {a : A} (ha : IsTopologicallyNilpotent a) :
    Summable (a ^ · : ℕ → A) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact ha
omit [T2Space A] [IsTopologicalRing A] [NonarchimedeanAddGroup A] in
theorem IsTopologicallyNilpotent.summable_mul_pow [IsLinearTopology A A] {a : A}
    (ha : IsTopologicallyNilpotent a) (c : ℕ → A) : Summable fun n ↦ c n * a ^ n := by
  have := IsLinearTopology.nonarchimedeanAddGroup A (M := A)
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact IsLinearTopology.tendsto_mul_zero_of_right c _ ha
theorem IsTopologicallyNilpotent.isUnit_one_sub {a : A} (ha : IsTopologicallyNilpotent a) :
    IsUnit (1 - a) :=
  ⟨⟨1 - a, ∑' i : ℕ, a ^ i, ha.summable_pow.one_sub_mul_tsum_pow,
    ha.summable_pow.tsum_pow_mul_one_sub⟩, rfl⟩
theorem IsTopologicallyNilpotent.isUnit_one_add {a : A} (ha : IsTopologicallyNilpotent a) :
    IsUnit (1 + a) := by
  rw [← sub_neg_eq_add]
  exact ha.neg.isUnit_one_sub
end
end
