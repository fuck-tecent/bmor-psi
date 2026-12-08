import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M571
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

open CoprimeTransitiveFactors ActiveOrbitCoordinates

theorem exists_nilpotent_factor_label_chart {T b : ℕ} (K : Subgroup (Perm (Fin b)))
    [Group.IsNilpotent K] (hK : HasOrbitCutoff T K) :
    ∃ (a d : ℕ) (h : a+d ≤ b) (B : BoundedBinaryFamily T a) (O : BoundedOddNilpotentFamily T d),
      Nonempty (FactorLabelChart K B.val O.val h) := by
  classical
  let P := primePart K 2
  let Q := primeComplPart K 2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let split : K ≃* P × Q := (primePartProdEquiv K 2).symm
  let : MulAction (P × Q) (Fin b) := MulAction.compHom (Fin b) split.symm.toMonoidHom
  let I := OrbitGridIndex P Q (Fin b)
  let : Fintype I := Fintype.ofFinite _
  let L (i : I) := OrbitGridLeft i
  let R (i : I) := OrbitGridRight i
  let (i : I) : Nonempty (L i) := ⟨QuotientGroup.mk (1:P)⟩
  let (i : I) : Nonempty (R i) := ⟨QuotientGroup.mk (1:Q)⟩
  have hcop : Nat.Coprime (Nat.card P) (Nat.card Q) :=
    coprime_card_primePart_card_primeComplPart K 2
  let grid : Fin b ≃ Σ i, L i × R i := orbitSigmaGrid hcop
  have hgrid (g : K) (x : Fin b) :
      grid (g.val x) =
        ⟨(grid x).1,((split g).1 • (grid x).2.1,(split g).2 • (grid x).2.2)⟩ := by
    have hsmul : (split g) • x = g.val x := by
      change (split.symm (split g)).val x = _
      rw [MulEquiv.symm_apply_apply]
    simpa only [hsmul] using orbitSigmaGrid_equivariant hcop (split g) x
  have hI : Nat.card I ≤ b := by
    let π : Fin b → I := fun x => (grid x).1
    have hπ : Function.Surjective π := by
      intro i
      let v : Σ j, L j × R j := ⟨i,⟨Classical.choice inferInstance,Classical.choice inferInstance⟩⟩
      exact ⟨grid.symm v,by simp only [π,Equiv.apply_symm_apply,v]⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective π hπ
  have hsum : (∑ i, Nat.card (L i)*Nat.card (R i)) = b := by
    have h := Nat.card_congr grid.symm
    simpa only [Nat.card_sigma,Nat.card_prod,Nat.card_fin] using h
  let a := Nat.card (ActiveOrbitCoordinates L)
  let d := Nat.card (ActiveOrbitCoordinates R)
  have h : a+d ≤ b := activeOrbitCoordinates_degree_add_le L R hsum
  have ha : a ≤ b := by omega
  have hd : d ≤ b := by omega
  let p := permHom L P
  let q := permHom R Q
  let C := factorLabelChartOfOrbitGrid L R split grid hI h hgrid
  have hBL (k : Fin a) : ∃ x, (C.labels x).2.1 = factorLabelEmbedding ha k := by
    obtain ⟨i,u,hu⟩ := label_covers L ha k
    let v : Σ j, L j × R j := ⟨i,⟨u,Classical.choice inferInstance⟩⟩
    refine ⟨grid.symm v,?_⟩
    change label L ha (grid (grid.symm v)).1 (grid (grid.symm v)).2.1 = _
    rw [grid.apply_symm_apply v]
    exact hu
  have hOR (k : Fin d) : ∃ x, (C.labels x).2.2 = factorLabelEmbedding hd k := by
    obtain ⟨i,u,hu⟩ := label_covers R hd k
    let v : Σ j, L j × R j := ⟨i,⟨Classical.choice inferInstance,u⟩⟩
    refine ⟨grid.symm v,?_⟩
    change label R hd (grid (grid.symm v)).1 (grid (grid.symm v)).2.2 = _
    rw [grid.apply_symm_apply v]
    exact hu
  obtain ⟨hCutB,hCutO⟩ := C.cutoff_factors hK hBL hOR
  have hBinary : IsPGroup 2 p.range :=
    (isPGroup_primePart K 2).of_surjective p.rangeRestrict p.rangeRestrict_surjective
  have hOdd : ¬ 2 ∣ Nat.card q.range := Nat.prime_two.coprime_iff_not_dvd.mp
    ((coprime_card_primeComplPart K 2).of_dvd_left (Subgroup.card_range_dvd q)).symm
  have hNil : Group.IsNilpotent q.range :=
    Group.nilpotent_of_surjective q.rangeRestrict q.rangeRestrict_surjective
  exact ⟨a,d,h,⟨p.range,hBinary,hCutB⟩,⟨q.range,hNil,hOdd,hCutO⟩,⟨C⟩⟩

theorem bounded_nilpotent_count_le_factor_labels (T b : ℕ) :
    Nat.card (BoundedNilpotentFamily T b) ≤ (b+1)^(3*b) *
      ∑ z ∈ (Finset.range (b+1) ×ˢ Finset.range (b+1)).filter (fun z => z.1+z.2 ≤ b),
        Nat.card (BoundedBinaryFamily T z.1)*Nat.card (BoundedOddNilpotentFamily T z.2) := by
  apply subgroup_count_le_factor_labels b (fun K => Group.IsNilpotent K ∧ HasOrbitCutoff T K)
    (fun _ K => IsPGroup 2 K ∧ HasOrbitCutoff T K)
    (fun _ K => Group.IsNilpotent K ∧ ¬ 2 ∣ Nat.card K ∧ HasOrbitCutoff T K)
  intro K hK
  let : Group.IsNilpotent K := hK.1
  obtain ⟨a,d,h,B,O,hchart⟩ := exists_nilpotent_factor_label_chart K hK.2
  exact ⟨a,d,h,B.val,O.val,B.property,O.property,hchart⟩

theorem bounded_nilpotent_card_of_binary_and_odd {T : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hBinary : ∀ b, (Nat.card (BoundedBinaryFamily T b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+A*b*Real.logb 2 (b+2)))
    (hOdd : ∀ b, (Nat.card (BoundedOddNilpotentFamily T b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+B*b*Real.logb 2 (b+2))) :
    ∀ b, (Nat.card (BoundedNilpotentFamily T b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+(A+B+5)*b*Real.logb 2 (b+2)) :=
  bounded_nilpotent_count_of_factor_counts hA hB hBinary hOdd
    (bounded_nilpotent_count_le_factor_labels T)

end Erdos1162
end M571

section M579
open scoped ArithmeticFunction.Omega

namespace Erdos1162

def HasAbelianSectionsWithAtMostPrimeFactors (G : Type*) [Group G] (M : ℕ) : Prop :=
  ∀ L : Subgroup G, Finite L → ∀ (N : Subgroup L) [N.Normal], IsMulCommutative (L ⧸ N) →
    Ω N.index ≤ M

namespace HasAbelianSectionsWithAtMostPrimeFactors

variable {G : Type*} [Group G] {M : ℕ}

theorem cardFactors_index_le [Finite G] (hG : HasAbelianSectionsWithAtMostPrimeFactors G M)
    (L : Subgroup G) (N : Subgroup L) [N.Normal] (hN : IsMulCommutative (L ⧸ N)) :
    Ω N.index ≤ M :=
  hG L inferInstance N hN

theorem cardFactors_card_le (hG : HasAbelianSectionsWithAtMostPrimeFactors G M) {S Q : Type*}
    [Group S] [Finite S] [Group Q] [IsMulCommutative Q] {ι : S →* G} (hι : Function.Injective ι)
    {π : S →* Q} (hπ : Function.Surjective π) : Ω (Nat.card Q) ≤ M := by
  let e : S ≃* ι.range := MonoidHom.ofInjective hι
  let φ : ι.range →* Q := π.comp e.symm.toMonoidHom
  have hφ : Function.Surjective φ := hπ.comp e.symm.surjective
  have hcomm : IsMulCommutative (ι.range ⧸ φ.ker) := by
    let f := QuotientGroup.quotientKerEquivOfSurjective φ hφ
    exact ⟨⟨fun a b => f.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have h := hG ι.range (Finite.of_equiv S e.toEquiv) φ.ker hcomm
  rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ, Subgroup.card_top] at h

theorem of_injective {K : Type*} [Group K] (hG : HasAbelianSectionsWithAtMostPrimeFactors G M)
    {e : K →* G} (he : Function.Injective e) : HasAbelianSectionsWithAtMostPrimeFactors K M := by
  intro L _ N _ hN
  rw [Subgroup.index_eq_card]
  exact hG.cardFactors_card_le (ι := e.comp L.subtype) (he.comp L.subtype_injective)
    (QuotientGroup.mk'_surjective N)

theorem of_surjective [Finite G] {K : Type*} [Group K]
    (hG : HasAbelianSectionsWithAtMostPrimeFactors G M) {q : G →* K}
    (hq : Function.Surjective q) : HasAbelianSectionsWithAtMostPrimeFactors K M := by
  intro L _ N _ hN
  rw [Subgroup.index_eq_card]
  exact hG.cardFactors_card_le (ι := (L.comap q).subtype) (L.comap q).subtype_injective
    (π := (QuotientGroup.mk' N).comp (q.subgroupComap L))
    ((QuotientGroup.mk'_surjective N).comp (q.subgroupComap_surjective L hq))

end HasAbelianSectionsWithAtMostPrimeFactors

section Cutoff

variable {n T : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}

theorem card_le_factorial_pow_of_hasOrbitCutoff (hT : HasOrbitCutoff T H) :
    Nat.card H ≤ T.factorial ^ n := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient H (Fin n))
  calc Nat.card H
      ≤ Nat.card (∀ O : MulAction.orbitRel.Quotient H (Fin n), transitiveConstituent H O) :=
        Nat.card_le_card_of_injective _ simultaneousRestriction_injective
    _ = ∏ O, Nat.card (transitiveConstituent H O) := Nat.card_pi
    _ ≤ T.factorial ^ Finset.univ.card :=
        Finset.prod_le_pow_card _ _ _ fun O _ => card_transitiveConstituent_le_factorial hT O
    _ ≤ T.factorial ^ n := by
        refine Nat.pow_le_pow_right T.factorial_pos ?_
        rw [Finset.card_univ, Fintype.card_eq_nat_card]
        exact card_orbitRel_quotient_le

theorem hasAbelianSectionsWithAtMostPrimeFactors_of_hasOrbitCutoff (hT : HasOrbitCutoff T H) :
    HasAbelianSectionsWithAtMostPrimeFactors H (T.factorial * n) := by
  intro L _ N _ _
  have hle : N.index ≤ T.factorial ^ n :=
    (Nat.le_of_dvd Nat.card_pos N.index_dvd_card).trans
      ((Subgroup.card_le_card_group L).trans (card_le_factorial_pow_of_hasOrbitCutoff hT))
  have htwo : T.factorial ^ n ≤ 2 ^ (T.factorial * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  calc Ω N.index = N.index.primeFactorsList.length := ArithmeticFunction.cardFactors_apply
    _ ≤ Nat.log 2 N.index := primeFactors_length_le_log Subgroup.index_ne_zero_of_finite
    _ ≤ Nat.log 2 (2 ^ (T.factorial * n)) := Nat.log_mono_right (hle.trans htwo)
    _ = T.factorial * n := Nat.log_pow (by norm_num) _

end Cutoff

theorem sqrt_factorial_mul_le (T n : ℕ) :
    Nat.sqrt (T.factorial * n) ≤ 2 * T.factorial * Nat.sqrt (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set r := Nat.sqrt (2 * n)
  have hr : 0 < r := Nat.sqrt_pos.mpr (by omega)
  have hsq : 2 * n < (r + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * n)
  have hf := T.factorial_pos
  have hn' : n ≤ 2 * r ^ 2 := by nlinarith
  have hle : T.factorial * n ≤ (2 * T.factorial * r) ^ 2 := by
    calc T.factorial * n ≤ T.factorial * (2 * r ^ 2) := Nat.mul_le_mul_left _ hn'
      _ ≤ (2 * T.factorial * r) ^ 2 := by nlinarith
  calc Nat.sqrt (T.factorial * n) ≤ Nat.sqrt ((2 * T.factorial * r) ^ 2) := Nat.sqrt_le_sqrt hle
    _ = 2 * T.factorial * r := Nat.sqrt_eq' _

end Erdos1162
end M579

section M581
universe u

namespace Erdos1162

variable {G : Type u} [Group G] {B : ℕ}

variable (G) in

def HasChiefSectionsBoundedBy (B : ℕ) : Prop :=
  ∀ (K : Subgroup G) [Finite K] (L : Subgroup K) [L.Normal] (M : Subgroup (K ⧸ L)),
    IsMinimalNormal M → Nat.card M ≤ B

theorem HasChiefSectionsBoundedBy.card_le (h : HasChiefSectionsBoundedBy G B) {K Q : Type*}
    [Group K] [Finite K] [Group Q] (e : K →* G) (he : Function.Injective e) (f : K →* Q)
    (hf : Function.Surjective f) {M : Subgroup Q} (hM : IsMinimalNormal M) : Nat.card M ≤ B := by
  let ι : K ≃* e.range := MonoidHom.ofInjective he
  have : Finite e.range := Finite.of_equiv K ι
  let ψ : e.range →* Q := f.comp (ι.symm : e.range →* K)
  let θ : e.range ⧸ ψ.ker ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective ψ (hf.comp ι.symm.surjective)
  have hM' := h e.range ψ.ker (M.map (θ.symm : Q →* e.range ⧸ ψ.ker)) (hM.map_mulEquiv θ.symm)
  rwa [Subgroup.card_map_of_injective θ.symm.injective] at hM'

theorem HasChiefSectionsBoundedBy.of_card_le
    (h : ∀ (K Q : Type u) [Group K] [Finite K] [Group Q] (e : K →* G),
      Function.Injective e → ∀ f : K →* Q, Function.Surjective f →
        ∀ M : Subgroup Q, IsMinimalNormal M → Nat.card M ≤ B) :
    HasChiefSectionsBoundedBy G B :=
  fun K _ L _ M hM => h K (K ⧸ L) K.subtype K.subtype_injective (QuotientGroup.mk' L)
    (QuotientGroup.mk'_surjective L) M hM

theorem HasChiefSectionsBoundedBy.card_le_of_finite [Finite G]
    (h : HasChiefSectionsBoundedBy G B) {M : Subgroup G} (hM : IsMinimalNormal M) :
    Nat.card M ≤ B :=
  h.card_le (MonoidHom.id G) Function.injective_id (MonoidHom.id G) Function.surjective_id hM

theorem HasChiefSectionsBoundedBy.of_injective {K : Type*} [Group K]
    (h : HasChiefSectionsBoundedBy G B) (e : K →* G) (he : Function.Injective e) :
    HasChiefSectionsBoundedBy K B :=
  fun K' _ L _ _ hM => h.card_le (e.comp K'.subtype) (he.comp K'.subtype_injective)
    (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L) hM

theorem HasChiefSectionsBoundedBy.of_surjective [Finite G] {Q : Type*} [Group Q]
    (h : HasChiefSectionsBoundedBy G B) (f : G →* Q) (hf : Function.Surjective f) :
    HasChiefSectionsBoundedBy Q B := by
  intro K _ L _ M hM
  let g : K.comap f →* K := (f.comp (K.comap f).subtype).codRestrict K fun p => p.2
  have hg : Function.Surjective g := fun k => by
    obtain ⟨x, hx⟩ := hf k
    exact ⟨⟨x, show f x ∈ K from hx ▸ k.2⟩, Subtype.ext hx⟩
  exact h.card_le (K.comap f).subtype (K.comap f).subtype_injective ((QuotientGroup.mk' L).comp g)
    ((QuotientGroup.mk'_surjective L).comp hg) hM

private theorem card_le_of_injective_pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (hB : ∀ i, Nat.card (F i) ≤ B) {K Q : Type*}
    [Group K] [Finite K] [Group Q] (ψ : K →* ∀ i, F i) (hψ : Function.Injective ψ) (π : K →* Q)
    (hπ : Function.Surjective π) {M : Subgroup Q} (hM : IsMinimalNormal M) : Nat.card M ≤ B := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Finite Q := Finite.of_surjective π hπ

  let A (s : Set ι) : Subgroup K := (Subgroup.pi s fun _ => ⊥).comap ψ
  have hA {s : Set ι} {k : K} : k ∈ A s ↔ ∀ i ∈ s, ψ k i = 1 := by
    simp [A, Subgroup.mem_pi]
  have hAn (s : Set ι) : (A s).Normal :=
    ⟨fun k hk g => hA.mpr fun j hj => by simp [hA.mp hk j hj]⟩

  have key (S : Finset ι) (hS : ¬M ≤ (A S).map π) :
      ∃ (s : Set ι) (i : ι), M ≤ (A s).map π ∧ ¬M ≤ (A (insert i s)).map π := by
    induction S using Finset.induction_on with
    | empty =>
      refine absurd (fun q _ => ?_) hS
      obtain ⟨k, rfl⟩ := hπ q
      exact ⟨k, hA.mpr (by simp), rfl⟩
    | insert i S _ ih =>
      by_cases hMS : M ≤ (A S).map π
      · exact ⟨S, i, hMS, by simpa using hS⟩
      · exact ih hMS
  have huniv : ¬M ≤ (A (Finset.univ : Finset ι)).map π := by
    refine fun hle => hM.ne_bot (eq_bot_iff.mpr (hle.trans ?_))
    rintro _ ⟨k, hk, rfl⟩
    have : k = 1 := hψ (funext fun i => by simpa using hA.mp hk i (by simp))
    subst this
    simp
  obtain ⟨s, i, hs, hns⟩ := key _ huniv
  have : M.Normal := hM.normal
  have : ((A (insert i s)).map π).Normal := (hAn _).map π hπ
  have hdisj : M ⊓ (A (insert i s)).map π = ⊥ := by
    by_contra hne
    exact hns (inf_eq_left.mp (hM.eq_of_le inferInstance hne inf_le_left))

  let χ : A s →* F i := (Pi.evalMonoidHom F i).comp (ψ.comp (A s).subtype)
  have hχ : χ.ker ≤ (A (insert i s)).subgroupOf (A s) := by
    intro x hx
    refine Subgroup.mem_subgroupOf.mpr (hA.mpr fun j hj => ?_)
    rcases hj with rfl | hj
    · exact MonoidHom.mem_ker.mp hx
    · exact hA.mp x.2 j hj
  have hmap : ((A (insert i s)).subgroupOf (A s)).map (π.subgroupMap (A s)) ≤
      ((A (insert i s)).map π).subgroupOf ((A s).map π) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_subgroupOf.mpr ⟨x, Subgroup.mem_subgroupOf.mp hx, rfl⟩
  calc Nat.card M = ((A (insert i s)).map π).relIndex M := by
        rw [← Subgroup.inf_relIndex_right, inf_comm, hdisj, Subgroup.relIndex_bot_left]
    _ ≤ ((A (insert i s)).map π).relIndex ((A s).map π) :=
        Subgroup.relIndex_le_of_le_right hs Subgroup.index_ne_zero_of_finite
    _ ≤ (A (insert i s)).relIndex (A s) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          ((Subgroup.index_dvd_of_le hmap).trans
            (Subgroup.index_map_dvd _ (π.subgroupMap_surjective (A s))))
    _ ≤ χ.ker.index :=
        Nat.le_of_dvd (by rw [Subgroup.index_ker]; exact Nat.card_pos) (Subgroup.index_dvd_of_le hχ)
    _ = Nat.card χ.range := Subgroup.index_ker χ
    _ ≤ Nat.card (F i) := Subgroup.card_le_card_group _
    _ ≤ B := hB i

theorem hasChiefSectionsBoundedBy_of_injective_pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (hB : ∀ i, Nat.card (F i) ≤ B) (φ : G →* ∀ i, F i)
    (hφ : Function.Injective φ) : HasChiefSectionsBoundedBy G B :=
  fun K _ L _ _ hM => card_le_of_injective_pi hB (φ.comp K.subtype) (hφ.comp K.subtype_injective)
    (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L) hM

theorem hasChiefSectionsBoundedBy_of_hasOrbitCutoff {n T : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} (hT : HasOrbitCutoff T H) :
    HasChiefSectionsBoundedBy H T.factorial :=
  hasChiefSectionsBoundedBy_of_injective_pi (card_transitiveConstituent_le_factorial hT)
    (simultaneousRestriction H (Fin n)) simultaneousRestriction_injective

end Erdos1162
end M581

section M587
namespace Erdos1162.BoundedOrbitCount

theorem bounded_orbit_socle_height {C b : ℕ} (G : Subgroup (Equiv.Perm (Fin b)))
    [Group.IsSolvable G] (hG : HasOrbitCutoff C G) : HasSocleLengthAtMost G C.factorial := by
  classical
  let (i : MulAction.orbitRel.Quotient G (Fin b)) : Group.IsSolvable (transitiveConstituent G i) :=
    Group.isSolvable_of_surjective (toTransitiveConstituent_surjective i)
  exact HasSocleLengthAtMost.of_subdirect (simultaneousRestriction G (Fin b))
    (simultaneousRestriction_injective (G := G)) toTransitiveConstituent_surjective
    (fun i => HasSocleLengthAtMost.of_finite.mono (card_transitiveConstituent_le_factorial hG i))

end Erdos1162.BoundedOrbitCount
end M587

section M598
open Equiv Filter
namespace Erdos1162.BoundedOrbitCount

theorem solubleGeneration_of_subdirect (C D : ℕ)
    (hs : ∀ {A I : Type} [Group A] [Finite A] [Fintype I] {F : I → Type}
      [∀ i, Group (F i)] [∀ i, Finite (F i)] (f : ∀ i, A →* F i),
      (∀ i, Function.Surjective (f i)) → Function.Injective (fun a i => f i a) →
      (∀ i, Nat.card (F i) ≤ C.factorial) →
      ∃ (K : Subgroup A) (S : Finset A), Group.IsSolvable K ∧
        S.card ≤ D*(Nat.log 2 (Nat.card I+2)+1) ∧ Subgroup.closure ((S : Set A) ∪ K) = ⊤) :
    SolubleGeneration C D := by
  classical
  intro n U hC
  let : Fintype (MulAction.orbitRel.Quotient U (Fin n)) := Fintype.ofFinite _
  obtain ⟨K,S,hK,hS,hgen⟩ := hs (toTransitiveConstituent U)
    (fun o => toTransitiveConstituent_surjective o) (simultaneousRestriction_injective (G := U))
    (fun o => card_transitiveConstituent_le_factorial hC o)
  have hI := Nat.add_le_add_right (card_orbitRel_quotient_le (G := U) (n := n)) 2
  have hlog := Nat.add_le_add_right (Nat.log_mono_right (b := 2) hI) 1
  exact ⟨K,S,hK,hS.trans (Nat.mul_le_mul_left D hlog),hgen⟩

end Erdos1162.BoundedOrbitCount
end M598

section M608
open scoped IsMulCommutative MonoidAlgebra

namespace Erdos1162

theorem generating_tuple_of_injective_intertwining
    {k G V W : Type} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) (n : ℕ)
    (hGen : ∀ T : Subrepresentation σ,
      ∃ v : Fin n → T.toRepresentation.asModule, Submodule.span k[G] (Set.range v) = ⊤) :
    ∃ v : Fin n → ρ.asModule, Submodule.span k[G] (Set.range v) = ⊤ := by
  let T := f.range
  let g : ρ.IntertwiningMap T.toRepresentation :=
    { toFun := fun v => ⟨f v, ⟨v,rfl⟩⟩
      map_add' := fun v w => Subtype.ext (f.map_add v w)
      map_smul' := fun r v => Subtype.ext (f.map_smul r v)
      isIntertwining' := by
        intro a
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining ρ σ f a v }
  let l := (Rep.toModuleMonoidAlgebraMap (Rep.ofHom g)).hom
  have hinj : Function.Injective l := fun _ _ h => hf (congrArg Subtype.val h)
  have hsurj : Function.Surjective l := by
    rintro ⟨y,⟨x,rfl⟩⟩
    exact ⟨x,rfl⟩
  obtain ⟨v,hv⟩ := hGen T
  choose u hu using fun i => hsurj (v i)
  refine ⟨u,Submodule.map_injective_of_injective hinj ?_⟩
  have hcomp : l ∘ u = v := funext hu
  rw [Submodule.map_span, ← Set.range_comp, hcomp, hv, Submodule.map_top]
  exact (LinearMap.range_eq_top.mpr hsurj).symm

theorem elementary_compression_normalGen_le_of_induced_generators
    {A D D' Q I : Type} [Group A] [Finite A] [Group D] [Group D'] [Group Q]
    [MulAction Q I] [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [NeZero p] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)
    (i : I) (n : ℕ)
    (hGen : letI := zmodModule hLocal
      ∀ T : Subrepresentation
        (Representation.ind (compressionCoordinateStabilizer ρ i).subtype
          (elementaryCompressionStabilizerRep ρ φ hLocal i)),
        ∃ v : Fin n → T.toRepresentation.asModule,
          Submodule.span (ZMod p)[A] (Set.range v) = ⊤) :
    normalGenerationNumber ((WreathProduct.map φ).comp ρ).ker ≤ n := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  obtain ⟨v,hv⟩ := generating_tuple_of_injective_intertwining
    (elementaryCompressionToInd ρ φ hLocal hKernel i).hom
    (elementaryCompressionToInd_injective ρ φ hLocal hKernel hρ hTop i) n hGen
  exact normalGen_le_of_elementary_group_algebra_span _ hKernel v hv

end Erdos1162
end M608

section M640
open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

namespace IsMinimalBlock

variable {A X : Type} [Group A] [Finite A] [Finite X] [MulAction A X]
    [IsPretransitive A X] [FaithfulSMul A X] {x : X}
    {B : Set X} (hB : IsMinimalBlock A x B)

include hB

theorem card_top_kernel_le :
    Nat.card (MulAction.toPermHom A (blockSystem A B)).ker ≤
      Nat.card (inducedGroup (stabilizer A B) B) ^ Nat.card (blockSystem A B) := by
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let code (g : (MulAction.toPermHom A (blockSystem A B)).ker) := (ρ g.val).left
  have hright (g : (MulAction.toPermHom A (blockSystem A B)).ker) : (ρ g.val).right = 1 := by
    apply Subtype.ext
    exact MonoidHom.mem_ker.mp g.property
  have hinj : Function.Injective code := by
    intro g h he
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    exact SemidirectProduct.ext he ((hright g).trans (hright h).symm)
  have hcard := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fun] at hcard
  exact hcard

theorem rank_le_top_of_component_order {k : ℕ}
    (h : Nat.card (inducedGroup (stabilizer A B) B) ≤ 2^k) :
    Group.rank A ≤ Group.rank (MulAction.toPermHom A (blockSystem A B)).range +
      k * Nat.card (blockSystem A B) := by
  let f := MulAction.toPermHom A (blockSystem A B)
  have ho : Nat.card f.ker ≤ 2^(k*Nat.card (blockSystem A B)) := by
    rw [pow_mul]
    exact hB.card_top_kernel_le.trans (Nat.pow_le_pow_left h _)
  have hlog := (rank_le_natLog_card f.ker).trans (Nat.log_mono_right ho)
  rw [Nat.log_pow (by decide : 1 < 2)] at hlog
  exact (rank_le_rank_ker_add_rank_range f).trans <| by rw [add_comm]; exact Nat.add_le_add_left hlog _

end IsMinimalBlock

theorem sparse_block_order_rank_increment (q : ℕ → ℕ)
    (hOrder : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, (q r:ℝ) ≤ ε*r)
    (hBounded : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop,
      ∀ (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) (x : Fin w),
        letI := ht
        ∀ B : Set (Fin w), IsMinimalBlock U x B → Nat.card B ≤ R →
          (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop,
      ∀ (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) (x : Fin w),
        letI := ht
        ∀ B : Set (Fin w), IsMinimalBlock U x B →
          Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B)) →
          (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hOrder ε hε)
  filter_upwards [hBounded R ε hε] with w hw
  intro U ht x
  let := ht
  intro B hB hD
  by_cases hsmall : Nat.card B ≤ R
  · exact hw U ht x B hB hsmall
  · have hf := hR (Nat.card B) (by omega)
    have hprod : Nat.card B * Nat.card (blockSystem U B) = w := by
      simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
    have hprod' : (Nat.card B:ℝ) * (Nat.card (blockSystem U B):ℝ) = w := by exact_mod_cast hprod
    have hcost : (q (Nat.card B):ℝ) * (Nat.card (blockSystem U B):ℝ) ≤ ε*w := by
      calc
        _ ≤ (ε * (Nat.card B:ℝ)) * (Nat.card (blockSystem U B):ℝ) :=
          mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)
        _ = ε*w := by rw [mul_assoc, hprod']
    have hRank : (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range +
        (q (Nat.card B):ℝ) * (Nat.card (blockSystem U B):ℝ) := by
      exact_mod_cast hB.rank_le_top_of_component_order hD
    exact hRank.trans (add_le_add le_rfl hcost)

private theorem kernel_exponent_le_half_degree_budget {w k r b : ℕ}
    (hk : k*4096 ≤ w) (hr : r ≤ w) : k*(b+2*k+r) ≤ w*(b+w)/1024 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  calc
    k*(b+2*k+r)*1024 = k*((b+2*k+r)*1024) := by rw [Nat.mul_assoc]
    _ ≤ k*((4*(b+w))*1024) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ (by omega))
    _ = (k*4096)*(b+w) := by ring
    _ ≤ w*(b+w) := Nat.mul_le_mul_right _ hk

theorem original_minimal_block_half_degree_order_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hD : Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(Nat.card B/4096))
    (hRank : Group.rank (MulAction.toPermHom U (blockSystem U B)).range ≤ w) :
    ∃ L : Subgroup (Perm (Fin (w/2))), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ 2^(w*(b+w)/1024) * Nat.card (OrbitQuotientMap J L) := by
  classical
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hsw : 2*s ≤ w := (Nat.mul_le_mul_right s hB.two_le_card).trans_eq hprod
  have hhalf : s ≤ w/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rwa [Nat.mul_comm])
  let i : blockSystem U B ↪ Fin (w/2) :=
    (Finite.equivFin (blockSystem U B)).toEmbedding.trans (Fin.castLEEmb hhalf)
  let top := MulAction.toPermHom U (blockSystem U B)
  let f := (Perm.viaEmbeddingHom i).comp top.range.subtype
  let π := f.rangeRestrict.comp top.rangeRestrict
  have hf : Function.Injective f :=
    (Perm.viaEmbeddingHom_injective i).comp top.range.subtype_injective
  have hπ : Function.Surjective π :=
    f.rangeRestrict_surjective.comp top.rangeRestrict_surjective
  have hker : π.ker = top.ker := by
    ext g
    change f.rangeRestrict (top.rangeRestrict g) = 1 ↔ top g = 1
    rw [← map_one f.rangeRestrict, (hf.of_comp (f := Subtype.val)).eq_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hk : Nat.card π.ker ≤ 2^(w/4096) := by
    rw [hker]
    refine hB.card_top_kernel_le.trans ((Nat.pow_le_pow_left hD s).trans ?_)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
    calc
      (r/4096)*s*4096 = ((r/4096)*4096)*s := by ring
      _ ≤ r*s := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = w := hprod
  have hr : Group.rank f.range ≤ w :=
    (Group.rank_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans hRank
  refine ⟨f.range,fun b J => (orbitQuotientMap_le_kernel_order J π hπ hk).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (kernel_exponent_le_half_degree_budget (Nat.div_mul_le_self w 4096) hr))

end Erdos1162
end M640

section M649
open scoped BigOperators MonoidAlgebra

namespace Erdos1162

private theorem uniformBound_of_injective_generated {k G C : Type} [Field k] [Group G]
    [AddCommGroup C] [Module k C] [Finite C] (σ : Representation k G C) (n : ℕ)
    (h : ∀ {U : Type} [AddCommGroup U] [Module k U] [Finite U]
      (τ : Representation k G U) (i : τ.IntertwiningMap σ), Function.Injective i →
      GeneratedByAtMost τ n) : SubrepresentationsGeneratedByAtMost σ n := by
  intro W
  exact h W.toRepresentation ⟨W.toSubmodule.subtype, fun _ => rfl⟩ Subtype.val_injective

private theorem uniformBound_coind_of_isPGroup {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Finite G] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hG : IsPGroup p G) (H : Subgroup G)
    (ρ : Representation (ZMod p) H V) (j : ℕ) (hindex : H.index = p ^ j) :
    SubrepresentationsGeneratedByAtMost (Representation.coind H.subtype ρ)
      (Module.finrank (ZMod p) V * Grid.middleLevelNumber p j) := by
  have : Finite V := Module.finite_of_finite (ZMod p)
  refine uniformBound_of_injective_generated _ _ fun τ i hi => ?_
  obtain ⟨v, hv⟩ := GeneratedByAtMost.of_isPGroup hG τ
  refine GeneratedByAtMost.of_card_le v ?_ hv
  rw [Fintype.card_fin]
  exact finrank_coinvariants_le_mul_middleLevelNumber hG hindex ρ τ i hi

theorem uniformBound_coind_of_mackey_widths {p : ℕ} [Fact p.Prime] {G : Type}
    [Group G] [Finite G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (P : Subgroup G) (hP : IsPGroup p P) (H : Subgroup G)
    (ρ : Representation (ZMod p) H V) [Fintype (DoubleCoset.Quotient (H : Set G) (P : Set G))]
    (j : DoubleCoset.Quotient (H : Set G) (P : Set G) → ℕ)
    (hj : ∀ q : DoubleCoset.Quotient (H : Set G) (P : Set G),
      (intersectionSubgroup H P q.out).index = p ^ (j q)) :
    SubrepresentationsGeneratedByAtMost (Representation.coind H.subtype ρ)
      (∑ q, Module.finrank (ZMod p) V * Grid.middleLevelNumber p (j q)) := by
  have : Finite V := Module.finite_of_finite (ZMod p)
  refine uniformBound_of_injective_generated _ _ fun τ i hi => ?_
  refine GeneratedByAtMost.of_precomp (ρ := τ) P.subtype ?_
  let iP : Representation.IntertwiningMap (τ.comp P.subtype)
      ((Representation.coind H.subtype ρ).comp P.subtype) :=
    ⟨i.toLinearMap, fun g => i.isIntertwining' g⟩
  have hinj : Function.Injective fun x (q : DoubleCoset.Quotient (H : Set G) (P : Set G)) =>
      ((mackeyCoordinate H P q.out ρ).comp iP) x := by
    intro x y hxy
    exact hi (mackeyCoordinate_injective H P ρ (x := fun q => q.out)
      (fun q => DoubleCoset.out_eq' q) hxy)
  exact GeneratedByAtMost.of_jointEmbedding
    (fun q : DoubleCoset.Quotient (H : Set G) (P : Set G) =>
      (mackeyCoordinate H P q.out ρ).comp iP)
    (fun v hv => hinj (funext fun q =>
      (hv q).trans (map_zero ((mackeyCoordinate H P q.out ρ).comp iP)).symm))
    (fun q => uniformBound_coind_of_isPGroup hP (intersectionSubgroup H P q.out)
      (ρ.comp (intersectionSubgroupConj H P q.out)) (j q) (hj q))

private theorem uniformBound_ind_of_coind {k G V : Type} [Field k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] (H : Subgroup G) (ρ : Representation k H V) {n : ℕ}
    (h : SubrepresentationsGeneratedByAtMost (Representation.coind H.subtype ρ) n) :
    SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) n := by
  classical
  exact h.of_surjective_intertwining (Rep.indCoindIso (Rep.of ρ)).inv.hom
    ((Rep.epi_iff_surjective _).mp inferInstance)

private theorem antitone_middle_binomial_div_two_pow :
    Antitone fun n : ℕ => (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hstep : (n + 1).choose ((n + 1) / 2) ≤ 2 * n.choose (n / 2) := by
    rcases Nat.eq_zero_or_eq_succ_pred ((n + 1) / 2) with hzero | hsucc
    · rw [hzero, Nat.choose_zero_right]
      have := Nat.choose_pos (Nat.div_le_self n 2)
      omega
    · rw [hsucc, Nat.choose_succ_succ]
      have h₁ := Nat.choose_le_middle ((n + 1) / 2).pred n
      have h₂ := Nat.choose_le_middle ((n + 1) / 2).pred.succ n
      omega
  have hcast : ((n + 1).choose ((n + 1) / 2) : ℝ) ≤ 2 * n.choose (n / 2) := by
    exact_mod_cast hstep
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

private theorem two_mul_add_one_mul_centralBinom_sq_le (m : ℕ) :
    (2 * m + 1) * m.centralBinom ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hquad : 4 * ((2 * m + 3) * (2 * m + 1)) ≤ 16 * (m + 1) ^ 2 := by nlinarith
    have hscaled : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (m + 1).centralBinom ^ 2) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) :=
      calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (m + 1).centralBinom ^ 2)
          = (2 * m + 3) * ((m + 1) * (m + 1).centralBinom) ^ 2 := by ring
        _ = 4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * m.centralBinom ^ 2) := by
            rw [hrec]
            ring
        _ ≤ 4 * ((2 * m + 3) * (2 * m + 1)) * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_right _ hquad
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hscaled (by positivity)

private theorem exists_middle_binomial_div_two_pow_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ n : ℕ, e ≤ n → (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ ^ 2)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have heven : ((2 * m).choose (2 * m / 2) : ℝ) / (2 : ℝ) ^ (2 * m) ≤ δ := by
    have hhalf : 2 * m / 2 = m := by omega
    rw [hhalf]
    have hbound : (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 ≤ (16 : ℝ) ^ m := by
      have h := two_mul_add_one_mul_centralBinom_sq_le m
      rw [Nat.centralBinom_eq_two_mul_choose] at h
      exact_mod_cast h
    set c : ℝ := ((2 * m).choose m : ℝ)
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have hpow : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    have h16 : (16 : ℝ) ^ m = (4 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : (0 : ℝ) < 4 ^ m := by positivity
    rw [hpow, div_le_iff₀ h4]
    have hlarge : 1 < δ ^ 2 * (2 * (m : ℝ) + 1) := by
      rw [div_lt_iff₀ hδ2] at hm
      nlinarith
    by_contra hbig
    have hlt : δ * 4 ^ m < c := lt_of_not_ge hbig
    have hsq : (δ * 4 ^ m) ^ 2 < c ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    have hm1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hchain : (2 * (m : ℝ) + 1) * (δ * 4 ^ m) ^ 2 < (16 : ℝ) ^ m :=
      (mul_lt_mul_of_pos_left hsq hm1).trans_le hbound
    rw [h16] at hchain
    have hpos : (0 : ℝ) < (4 ^ m) ^ 2 := by positivity
    nlinarith
  refine ⟨max 1 (2 * m), le_max_left _ _, fun n hn => ?_⟩
  exact (antitone_middle_binomial_div_two_pow ((le_max_right _ _).trans hn)).trans heven

private theorem exists_uniformBound_ind_le_of_width {p : ℕ} [Fact p.Prime] {G : Type}
    [Group G] [Finite G] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V)
    {e : ℕ} (he : e ≤ H.index.factorization p) (δ : ℝ)
    (hwidth : ∀ r : ℕ, e ≤ r → (Grid.middleLevelNumber p r : ℝ) ≤ (p : ℝ) ^ r * δ) :
    ∃ n : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) n ∧
      (n : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) * H.index * δ := by
  classical
  obtain ⟨S⟩ : Nonempty (Sylow p G) := Sylow.nonempty
  have := finite_doubleCoset_quotient H (S : Subgroup G)
  have : Fintype (DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G)) :=
    Fintype.ofFinite _
  choose j hj hjge using fun q : DoubleCoset.Quotient (H : Set G) ((S : Subgroup G) : Set G) =>
    exists_index_intersectionSubgroup_eq_pow S H q.out
  refine ⟨∑ q, Module.finrank (ZMod p) V * Grid.middleLevelNumber p (j q),
    uniformBound_ind_of_coind H ρ
      (uniformBound_coind_of_mackey_widths (S : Subgroup G) S.isPGroup' H ρ j hj), ?_⟩
  have hsum : ∑ q, ((p : ℝ) ^ j q) = (H.index : ℝ) := by
    rw [← sum_index_intersectionSubgroup H (S : Subgroup G) (x := fun q => q.out)
      (fun q => DoubleCoset.out_eq' q)]
    push_cast
    exact Finset.sum_congr rfl fun q _ => by rw [hj q]; push_cast; rfl
  push_cast
  calc ∑ q, (Module.finrank (ZMod p) V : ℝ) * (Grid.middleLevelNumber p (j q) : ℝ)
      ≤ ∑ q, (Module.finrank (ZMod p) V : ℝ) * ((p : ℝ) ^ j q * δ) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
          (hwidth (j q) (he.trans (hjge q))) (Nat.cast_nonneg _)
    _ = (Module.finrank (ZMod p) V : ℝ) * (∑ q, ((p : ℝ) ^ j q)) * δ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hsum]

theorem exists_uniformBound_ind_le_of_valuation (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [Finite G]
      [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (H : Subgroup G)
      (ρ : Representation (ZMod p) H V), e ≤ H.index.factorization p →
      ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
        (B : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) * H.index * δ := by
  obtain ⟨e, he, hsmall⟩ := exists_middle_binomial_div_two_pow_le δ hδ
  refine ⟨e, he, fun {p} _ {G V} _ _ _ _ _ H ρ hval =>
    exists_uniformBound_ind_le_of_width H ρ hval δ fun r hr => ?_⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set n := r * (p - 1)
  have hbin : (2 : ℝ) ^ n * Grid.middleLevelNumber p r ≤ (p : ℝ) ^ r * n.choose (n / 2) := by
    exact_mod_cast Grid.two_pow_mul_middleLevelNumber_le (p := p) (by omega) r
  have hmid : (n.choose (n / 2) : ℝ) ≤ δ * (2 : ℝ) ^ n := by
    have h := hsmall n (hr.trans (Nat.le_mul_of_pos_right r (by omega)))
    rwa [div_le_iff₀ (by positivity)] at h
  have hpr : (0 : ℝ) ≤ (p : ℝ) ^ r := by positivity
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine le_of_mul_le_mul_left ?_ h2n
  calc (2 : ℝ) ^ n * Grid.middleLevelNumber p r ≤ (p : ℝ) ^ r * n.choose (n / 2) := hbin
    _ ≤ (p : ℝ) ^ r * (δ * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hmid hpr
    _ = (2 : ℝ) ^ n * ((p : ℝ) ^ r * δ) := by ring

end Erdos1162
end M649

noncomputable section M693
open scoped BigOperators Classical

namespace Erdos1162

local instance {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

variable {G : Type*} [Group G] {R : ℕ} {ι : Type*}

theorem binaryQuadraticSquare_mem_ker (f : G →* Multiplicative (Fin R → ZMod 2))
    (g : G) : g ^ 2 ∈ f.ker := by
  change f (g ^ 2) = 1
  rw [map_pow, pow_two]
  change (f g).toAdd + (f g).toAdd = 0
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

def binaryQuadraticSquareCoordinate (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (g : G) : ι → ZMod 2 :=
  (κ.symm ⟨g ^ 2, binaryQuadraticSquare_mem_ker f g⟩).toAdd

@[simp] theorem binaryQuadraticSquareCoordinate_apply_chart
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (g : G) :
    (κ (Multiplicative.ofAdd (binaryQuadraticSquareCoordinate f κ g)) : G) = g ^ 2 := by
  exact congrArg Subtype.val (κ.apply_symm_apply _)

def binaryQuadraticKernelSubspace (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (H : Subgroup G) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  AddSubgroup.toZModSubmodule 2
    (AddSubgroup.toSubgroup.symm (H.comap (f.ker.subtype.comp κ.toMonoidHom)))

@[simp] theorem mem_binaryQuadraticKernelSubspace
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (H : Subgroup G) (v : ι → ZMod 2) :
    v ∈ binaryQuadraticKernelSubspace f κ H ↔
      (κ (Multiplicative.ofAdd v) : G) ∈ H := Iff.rfl

private theorem ker_le_of_binaryQuadraticKernelSubspace_eq_top
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (H : Subgroup G)
    (h : binaryQuadraticKernelSubspace f κ H = ⊤) : f.ker ≤ H := by
  intro g hg
  have hk : (κ.symm ⟨g, hg⟩).toAdd ∈ binaryQuadraticKernelSubspace f κ H := by
    rw [h]
    exact Submodule.mem_top
  rw [mem_binaryQuadraticKernelSubspace] at hk
  change (κ (κ.symm ⟨g,hg⟩)).val ∈ H at hk
  rwa [κ.apply_symm_apply] at hk

theorem inf_ker_eq_of_binaryQuadraticKernelSubspace_eq
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) {H J : Subgroup G}
    (h : binaryQuadraticKernelSubspace f κ H = binaryQuadraticKernelSubspace f κ J) :
    H ⊓ f.ker = J ⊓ f.ker := by
  ext g
  change (g ∈ H ∧ g ∈ f.ker) ↔ (g ∈ J ∧ g ∈ f.ker)
  by_cases hg : g ∈ f.ker
  · have hv : ∀ L : Subgroup G,
        (κ.symm ⟨g, hg⟩).toAdd ∈ binaryQuadraticKernelSubspace f κ L ↔ g ∈ L := by
      intro L
      rw [mem_binaryQuadraticKernelSubspace]
      change (κ (κ.symm ⟨g, hg⟩) : G) ∈ L ↔ g ∈ L
      rw [κ.apply_symm_apply]
    simp only [hg, and_true]
    rw [← hv H, ← hv J, h]
  · simp [hg]

variable [Fintype ι]

def dualDotCoordinates : Module.Dual (ZMod 2) (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
  (dotProductEquiv (ZMod 2) ι).symm

theorem apply_eq_sum_dualDotCoordinates (φ : Module.Dual (ZMod 2) (ι → ZMod 2))
    (v : ι → ZMod 2) : φ v = ∑ i, dualDotCoordinates φ i * v i := by
  conv_lhs => rw [← (dotProductEquiv (ZMod 2) ι).apply_symm_apply φ]
  rfl

def binaryQuadraticRelations (K : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  K.dualAnnihilator.map dualDotCoordinates.toLinearMap

theorem binaryQuadraticRelations_injective :
    Function.Injective (binaryQuadraticRelations (ι := ι)) := by
  intro K L h
  apply Subspace.dualAnnihilator_inj.mp
  exact (Submodule.map_injective_of_injective
    (dualDotCoordinates (ι := ι)).injective) h

private theorem binaryQuadraticRelations_ne_bot
    (K : Submodule (ZMod 2) (ι → ZMod 2)) (hK : K ≠ ⊤) :
    binaryQuadraticRelations K ≠ ⊥ := by
  intro h
  apply hK
  apply binaryQuadraticRelations_injective
  simpa [binaryQuadraticRelations] using h

private theorem finrank_binaryQuadraticRelations
    (K : Submodule (ZMod 2) (ι → ZMod 2)) :
    Fintype.card ι - Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) (binaryQuadraticRelations K) := by
  rw [binaryQuadraticRelations, LinearEquiv.finrank_map_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  rw [Module.finrank_pi] at h
  omega

theorem card_binaryQuadratic_fixed_image_le [Finite G]
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (H : Subgroup G) :
    Nat.card {J : Subgroup G // J.map f = U.toAddSubgroup.toSubgroup ∧
      J ⊓ f.ker = H ⊓ f.ker} ≤
    2 ^ (Module.finrank (ZMod 2) U *
      Module.finrank (ZMod 2) (binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H))) := by
  let t := Fintype.card ι
  let e : (Fin t → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin ι)
  let κ' : Multiplicative (Fin t → ZMod 2) ≃* f.ker :=
    (AddEquiv.toMultiplicative e.toAddEquiv).trans κ
  let K := binaryQuadraticKernelSubspace f κ H
  let L := K.map e.symm.toLinearMap
  let N := H ⊓ f.ker
  have hcomap : (N.comap f.ker.subtype).comap κ'.toMonoidHom =
      L.toAddSubgroup.toSubgroup := by
    ext v
    change ((κ (Multiplicative.ofAdd (e v.toAdd)) : G) ∈ H ∧
      (κ (Multiplicative.ofAdd (e v.toAdd)) : G) ∈ f.ker) ↔ v.toAdd ∈ L
    rw [show v.toAdd ∈ L ↔ e v.toAdd ∈ K by
      exact Submodule.mem_map_equiv K (e := e.symm)]
    rw [show e v.toAdd ∈ K ↔ (κ (Multiplicative.ofAdd (e v.toAdd)) : G) ∈ H from
      mem_binaryQuadraticKernelSubspace f κ H _]
    exact and_iff_left (κ (Multiplicative.ofAdd (e v.toAdd))).property
  have hN : N.comap f.ker.subtype = L.toAddSubgroup.toSubgroup.map κ'.toMonoidHom := by
    rw [← hcomap, Subgroup.map_comap_eq_self_of_surjective κ'.surjective]
  calc
    _ ≤ 2 ^ ((t - Module.finrank (ZMod 2) L) * Module.finrank (ZMod 2) U) :=
      card_binary_fixed_image_kernel_le f κ' U L N hN
    _ = _ := by
      rw [show Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) K from
        e.symm.finrank_map_eq K]
      rw [finrank_binaryQuadraticRelations K, Nat.mul_comm]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

def fullNoncanonicalSubgroups (f : G →* Multiplicative (Fin R → ZMod 2))
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i)) : Set (Subgroup G) :=
  {H | ¬f.ker ≤ H ∧ ∃ U : Submodule (ZMod 2) (Fin R → ZMod 2),
    H.map f = U.toAddSubgroup.toSubgroup ∧ ∀ i, Function.Surjective fun u : U => (e u).2 i}

private theorem binaryQuadraticRelations_vanish (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker)
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G,
      binaryQuadraticSquareCoordinate f κ g = fun i ↦ q i ((e (f g).toAdd).2 i))
    {H : Subgroup G} {U : Submodule (ZMod 2) (Fin R → ZMod 2)}
    (hU : H.map f = U.toAddSubgroup.toSubgroup) :
    ∀ r ∈ binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H), ∀ u ∈ U,
      ∑ i, r i * q i ((e u).2 i) = 0 := by
  let K := binaryQuadraticKernelSubspace f κ H
  let Q (u : Fin R → ZMod 2) (i : ι) := q i ((e u).2 i)
  have hUimage : (fun g : G ↦ (f g).toAdd) '' (H : Set G) = (U : Set _) := calc
    _ = Multiplicative.toAdd '' (H.map f : Set _) := by
      rw [Subgroup.coe_map]
      exact Set.image_comp _ _ _
    _ = _ := by
      rw [hU]
      exact Set.image_id _
  have hsqMap : Q ∘ (fun g : G ↦ (f g).toAdd) = binaryQuadraticSquareCoordinate f κ :=
    funext fun g ↦ (hsq g).symm
  have hQimage : Q '' (U : Set _) ⊆ (K : Set _) := by
    rw [← hUimage, ← Set.image_comp, hsqMap, Set.image_subset_iff]
    intro g hg
    change binaryQuadraticSquareCoordinate f κ g ∈ K
    rw [mem_binaryQuadraticKernelSubspace, binaryQuadraticSquareCoordinate_apply_chart]
    exact H.pow_mem hg 2
  have horth : K.dualAnnihilator ≤ (Submodule.span (ZMod 2) (Q '' (U : Set _))).dualAnnihilator :=
    Submodule.dualAnnihilator_anti (Submodule.span_le.mpr hQimage)
  intro r hr u hu
  have hr' : dotProductEquiv (ZMod 2) ι r ∈ K.dualAnnihilator :=
    (Submodule.mem_map_equiv _ (e := dualDotCoordinates)).mp hr
  exact (Submodule.mem_dualAnnihilator _).mp (horth hr') _
    (Submodule.subset_span (Set.mem_image_of_mem Q hu))

theorem card_fullNoncanonicalBinarySubgroup_le [Finite G]
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker)
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G,
      binaryQuadraticSquareCoordinate f κ g = fun i ↦ q i ((e (f g).toAdd).2 i)) :
    (Nat.card (fullNoncanonicalSubgroups f e) : ℝ) ≤ weightedIncidenceSum e q := by
  classical
  let A := fullNoncanonicalSubgroups f e
  let P := {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥}
  let Q := Submodule (ZMod 2) (Fin R → ZMod 2)
  have hsum : weightedIncidenceSum e q = ∑ b : P, ∑ u : Q,
      if IsIncident e q b.val u then
        (2 : ℝ) ^ (Module.finrank (ZMod 2) u * Module.finrank (ZMod 2) b.val)
      else 0 := by
    rw [weightedIncidenceSum_eq e q]
    exact Finset.sum_subtype _ (fun B => by simp) _
  rw [hsum]
  let B (H : A) : P := ⟨binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H.val),
    binaryQuadraticRelations_ne_bot _ (fun hK ↦
      H.property.1 (ker_le_of_binaryQuadraticKernelSubspace_eq_top f κ H.val hK))⟩
  let U (H : A) : Q := H.property.2.choose
  let F (b : P) (u : Q) := {H : A // B H = b ∧ U H = u}
  let encode : A → (Σ b : P, Σ u : Q, F b u) := fun H ↦ ⟨B H, U H, H, rfl, rfl⟩
  have hencode : Function.Injective encode := by
    intro H J h
    exact congrArg (fun x : Σ b : P, Σ u : Q, F b u ↦ x.2.2.val) h
  have hcard : Nat.card A ≤ ∑ b : P, ∑ u : Q, Nat.card (F b u) := by
    simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective encode hencode
  refine (by exact_mod_cast hcard : (Nat.card A : ℝ) ≤
    ((∑ b : P, ∑ u : Q, Nat.card (F b u) : ℕ) : ℝ)).trans ?_
  push_cast
  refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  by_cases h : Nonempty (F b u)
  · obtain ⟨H₀⟩ := h
    have hf (H : F b u) : H.val.val.map f = u.toAddSubgroup.toSubgroup := by
      have hmap : H.val.val.map f = (U H.val).toAddSubgroup.toSubgroup :=
        H.val.property.2.choose_spec.1
      simpa only [H.property.2] using hmap
    have hfull : ∀ i, Function.Surjective (fun x : u ↦ (e x.val).2 i) := by
      have hfull₀ : ∀ i, Function.Surjective (fun x : U H₀.val ↦ (e x.val).2 i) :=
        H₀.val.property.2.choose_spec.2
      exact Eq.mp (congrArg (fun S : Q => ∀ i, Function.Surjective (fun x : S => (e x.val).2 i))
        H₀.property.2) hfull₀
    have hb (H : F b u) : binaryQuadraticRelations
        (binaryQuadraticKernelSubspace f κ H.val.val) = b.val :=
      congrArg Subtype.val H.property.1
    have hi : ∀ r ∈ b.val, ∀ x ∈ u, ∑ i, r i * q i ((e x).2 i) = 0 := by
      rw [← hb H₀]
      exact binaryQuadraticRelations_vanish f κ e q hsq (hf H₀)
    rw [ite_eq_left (show IsIncident e q b.val u from ⟨hfull, hi⟩)]
    let countMap (H : F b u) : {J : Subgroup G // J.map f = u.toAddSubgroup.toSubgroup ∧
        J ⊓ f.ker = H₀.val.val ⊓ f.ker} :=
      ⟨H.val.val, hf H, inf_ker_eq_of_binaryQuadraticKernelSubspace_eq f κ
        (binaryQuadraticRelations_injective ((hb H).trans (hb H₀).symm))⟩
    have hc := (Nat.card_le_card_of_injective countMap (fun _ _ he ↦
      Subtype.ext (Subtype.ext (congrArg (fun v => v.val) he)))).trans
      (card_binaryQuadratic_fixed_image_le f κ u H₀.val.val)
    rw [hb H₀] at hc
    exact_mod_cast hc
  · have : IsEmpty (F b u) := ⟨fun x ↦ h ⟨x⟩⟩
    have hz : Nat.card (F b u) = 0 := Nat.card_of_isEmpty
    rw [hz, Nat.cast_zero]
    split <;> positivity

end Erdos1162
end M693

section M712
open Equiv

namespace Erdos1162

def HasDirectMixedPacketOrbits {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (b c t : ℕ) (e : b+(3*c+4*t)=n), 0<3*c+4*t ∧ (e ▸ HasMixedPacket b c t) H

end Erdos1162
end M712

section M749
open scoped BigOperators

namespace Erdos1162

section Spaces

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

def binaryProductPureLeft (L : Submodule (ZMod 2) (V × W)) :
    Submodule (ZMod 2) V :=
  L.comap (LinearMap.inl (ZMod 2) V W)

def binaryProductProjectRight (L : Submodule (ZMod 2) (V × W)) :
    Submodule (ZMod 2) W :=
  L.map (LinearMap.snd (ZMod 2) V W)

variable [Finite V] [Finite W]

theorem finrank_binaryProductRelation_eq (L : Submodule (ZMod 2) (V × W)) :
    Module.finrank (ZMod 2) L =
      Module.finrank (ZMod 2) (binaryProductPureLeft L) +
        Module.finrank (ZMod 2) (binaryProductProjectRight L) := by
  let p := (LinearMap.snd (ZMod 2) V W).domRestrict L
  have hp : p.range = binaryProductProjectRight L := LinearMap.range_domRestrict _ _
  let e : binaryProductPureLeft L ≃ₗ[ZMod 2] p.ker :=
    { toFun := fun x => ⟨⟨(x.val,0),x.property⟩, rfl⟩
      invFun := fun z => ⟨z.val.val.1, by
        have hz : z.val.val.2 = 0 := z.property
        have he : z.val.val = (z.val.val.1, 0) := Prod.ext rfl hz
        exact he ▸ z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl (show z.val.val.2 = 0 from z.property).symm
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp))) }
  have h := p.finrank_range_add_finrank_ker
  rw [hp, ← e.finrank_eq, add_comm] at h
  exact h.symm

theorem card_binaryProductRelationFibre_le (A : Submodule (ZMod 2) V)
    (B : Submodule (ZMod 2) W) :
    Nat.card {L : Submodule (ZMod 2) (V × W) //
      binaryProductPureLeft L = A ∧ binaryProductProjectRight L = B} ≤
        2 ^ (Module.finrank (ZMod 2) V * Module.finrank (ZMod 2) B) := by
  classical
  let X := {L : Submodule (ZMod 2) (V × W) //
    binaryProductPureLeft L = A ∧ binaryProductProjectRight L = B}
  let p (L : X) : L.val →ₗ[ZMod 2] B :=
    ((LinearMap.snd (ZMod 2) V W).domRestrict L.val).codRestrict B fun x =>
      by
        have hx : x.val.2 ∈ binaryProductProjectRight L.val :=
          Submodule.mem_map_of_mem (f := LinearMap.snd (ZMod 2) V W) x.property
        exact Eq.mp (congrArg (fun S : Submodule (ZMod 2) W => x.val.2 ∈ S) L.property.2) hx
  have hp (L : X) : Function.Surjective (p L) := by
    intro b
    have hb : b.val ∈ binaryProductProjectRight L.val := L.property.2.symm ▸ b.property
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hb
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hs (L : X) : ∃ s : B →ₗ[ZMod 2] L.val, (p L).comp s = LinearMap.id :=
    (p L).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hp L))
  choose s hs using hs
  let code (L : X) : B →ₗ[ZMod 2] V :=
    (LinearMap.fst (ZMod 2) V W).comp (L.val.subtype.comp (s L))
  have hsection (L : X) (y : B) : (code L y,y.val) ∈ L.val := by
    have hy := congrArg Subtype.val (LinearMap.congr_fun (hs L) y)
    have he : (s L y).val = (code L y,y.val) := Prod.ext rfl hy
    exact he ▸ (s L y).property
  have recover (L : X) (v : V) (w : W) :
      (v,w) ∈ L.val ↔ ∃ h : w ∈ B, v - code L ⟨w,h⟩ ∈ A := by
    constructor
    · intro h
      have hw : w ∈ B := by
        rw [← L.property.2]
        exact Submodule.mem_map_of_mem (f := LinearMap.snd (ZMod 2) V W) h
      refine ⟨hw,?_⟩
      have hsub := L.val.sub_mem h (hsection L ⟨w,hw⟩)
      rw [Prod.mk_sub_mk, sub_self] at hsub
      exact L.property.1 ▸
        (show v - code L ⟨w,hw⟩ ∈ binaryProductPureLeft L.val from hsub)
    · rintro ⟨hw,h⟩
      have hleft : (v - code L ⟨w,hw⟩,0) ∈ L.val :=
        (show v - code L ⟨w,hw⟩ ∈ binaryProductPureLeft L.val from L.property.1.symm ▸ h)
      simpa only [Prod.mk_add_mk,sub_add_cancel,zero_add] using
        L.val.add_mem hleft (hsection L ⟨w,hw⟩)
  have hinj : Function.Injective code := by
    intro L K h
    apply Subtype.ext
    ext z
    rcases z with ⟨v,w⟩
    rw [recover L v w,recover K v w,h]
  let : Finite (B →ₗ[ZMod 2] V) :=
    Finite.of_injective (fun f : B →ₗ[ZMod 2] V => (f : B → V)) DFunLike.coe_injective
  apply (Nat.card_le_card_of_injective code hinj).trans
  rw [natCard_linearMap, Nat.mul_comm]

end Spaces

private theorem card_binaryProductRelations_rank_le (a j : ℕ) (ι : Type*) [Fintype ι]
    (P : Submodule (ZMod 2) (Fin a → ZMod 2) → Prop) :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2)) //
      P (binaryProductPureLeft L) ∧ Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      Nat.card {A // P A} * binaryRankCount (Fintype.card ι) j * 2^(a*j) := by
  classical
  let V := Fin a → ZMod 2
  let W := ι → ZMod 2
  let X := {L : Submodule (ZMod 2) (V × W) //
    P (binaryProductPureLeft L) ∧ Module.finrank (ZMod 2) (binaryProductProjectRight L) = j}
  let A := {A : Submodule (ZMod 2) V // P A}
  let B := {B : Submodule (ZMod 2) W // Module.finrank (ZMod 2) B = j}
  let fibre (A : A) (B : B) := {L : Submodule (ZMod 2) (V × W) //
    binaryProductPureLeft L = A.val ∧ binaryProductProjectRight L = B.val}
  let code (L : X) : Σ A : A, Σ B : B, fibre A B :=
    ⟨⟨binaryProductPureLeft L.val,L.property.1⟩,
      ⟨binaryProductProjectRight L.val,L.property.2⟩,L.val,rfl,rfl⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ A : A, Σ B : B, fibre A B => x.2.2.val) h)
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have hf (A : A) (B : B) : Nat.card (fibre A B) ≤ 2^(a*j) := by
    have h := card_binaryProductRelationFibre_le A.val B.val
    rw [B.property,show Module.finrank (ZMod 2) V = a from Module.finrank_fin_fun (ZMod 2)] at h
    exact h
  apply (Nat.card_le_card_of_injective code hinj).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ A : A, ∑ B : B, (2^(a*j):ℕ) := by
      apply Finset.sum_le_sum
      intro A _
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun B _ => hf A B
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change Fintype.card A * (Fintype.card B * 2^(a*j)) =
        Nat.card A * binaryRankCount (Fintype.card ι) j * 2^(a*j)
      rw [← Nat.card_eq_fintype_card (α := A), ← Nat.card_eq_fintype_card (α := B),
        show Nat.card B = binaryRankCount (Fintype.card ι) j from
          natCard_finrank_eq_binaryRankCount (ι := ι) j,
        mul_assoc]

theorem card_binaryProductRelations_atRanks_le (a c t j : ℕ) :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (Fin c → ZMod 2)) //
      Module.finrank (ZMod 2) (binaryProductPureLeft L) = t ∧
        Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      binaryRankCount a t * binaryRankCount c j * 2^(a*j) := by
  have h := card_binaryProductRelations_rank_le a j (Fin c)
    (fun A => Module.finrank (ZMod 2) A = t)
  rw [Fintype.card_fin] at h
  change _ ≤ binaryRankCount a t * binaryRankCount c j * 2^(a*j) at h
  exact h

theorem card_binaryProductRelations_atRightRank_le_fintype (a j : ℕ) (ι : Type*) [Fintype ι] :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2)) //
      Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) * binaryRankCount (Fintype.card ι) j *
        2^(a*j) := by
  simpa only [true_and, Nat.card_subtype_true] using
    card_binaryProductRelations_rank_le a j ι (fun _ => True)

theorem card_binaryProductRelations_atRightRank_le (a c j : ℕ) :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (Fin c → ZMod 2)) //
      Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) * binaryRankCount c j * 2^(a*j) := by
  simpa only [Fintype.card_fin] using
    (card_binaryProductRelations_atRightRank_le_fintype a j (Fin c))

end Erdos1162
end M749

section M750
open scoped BigOperators

namespace Erdos1162

section MixedRelations

variable {a : ℕ} {E W ι : Type} [Fintype ι]
variable [AddCommGroup E] [Module (ZMod 2) E]
variable [FiniteDimensional (ZMod 2) E] [Finite E]
variable [AddCommGroup W] [Module (ZMod 2) W]
variable [FiniteDimensional (ZMod 2) W] [Finite W]
variable {V : ι → Type} [∀ i, AddCommGroup (V i)]
variable [∀ i, Module (ZMod 2) (V i)]
variable [∀ i, FiniteDimensional (ZMod 2) (V i)]
variable [∀ i, Finite (V i)]

abbrev MixedSquareRelationMaps
    (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2)))) (q : ∀ i, QuadraticForm (ZMod 2) (V i)) :=
  {φ : E →ₗ[(ZMod 2)] (W × ((Fin a → (ZMod 2)))) × ((i : ι) → V i) //
    (∀ i, Function.Surjective fun y => (φ y).2 i) ∧
      ∀ (r : L) (y : E),
        (∑ i, r.1.1 i * (φ y).1.2 i) + (∑ i, r.1.2 i * q i ((φ y).2 i)) = 0}

private noncomputable def liftRelation (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))))
    (c : L.map (LinearMap.snd (ZMod 2) ((Fin a → (ZMod 2))) (ι → (ZMod 2)))) : L :=
  ⟨(Submodule.mem_map.mp c.2).choose, (Submodule.mem_map.mp c.2).choose_spec.1⟩

omit [Fintype ι] in
private theorem liftRelation_snd (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))))
    (c : L.map (LinearMap.snd (ZMod 2) ((Fin a → (ZMod 2))) (ι → (ZMod 2)))) : (liftRelation L c).1.2 = c.1 :=
  (Submodule.mem_map.mp c.2).choose_spec.2

private noncomputable def linearCoordinates (g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2)))) (r : ((Fin a → (ZMod 2))) × (ι → (ZMod 2))) :
    E →ₗ[(ZMod 2)] (ZMod 2) :=
  ∑ i, r.1 i • (LinearMap.proj i ∘ₗ LinearMap.snd (ZMod 2) W ((Fin a → (ZMod 2))) ∘ₗ g)

omit [Fintype ι] [FiniteDimensional (ZMod 2) E] [Finite E] [FiniteDimensional (ZMod 2) W] [Finite W] in
private theorem linearCoordinates_apply (g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2)))) (r : ((Fin a → (ZMod 2))) × (ι → (ZMod 2))) (y : E) :
    linearCoordinates g r y = ∑ i, r.1 i * (g y).2 i := by
  simp [linearCoordinates]

private noncomputable def forcedForms (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2)))) (g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))))
    (c : L.map (LinearMap.snd (ZMod 2) ((Fin a → (ZMod 2))) (ι → (ZMod 2)))) : QuadraticForm (ZMod 2) E :=
  QuadraticMap.linMulLin (linearCoordinates g (liftRelation L c).1)
    (linearCoordinates g (liftRelation L c).1)

private noncomputable def splitMixedMap (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (φ : MixedSquareRelationMaps (E := E) (W := W) L q) :
    Σ g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))),
      ↥(surjectionTuples E (L.map (LinearMap.snd (ZMod 2) ((Fin a → (ZMod 2))) (ι → (ZMod 2)))) q (forcedForms L g)) :=
  ⟨LinearMap.fst (ZMod 2) (W × ((Fin a → (ZMod 2)))) ((i : ι) → V i) ∘ₗ φ.1,
    ⟨fun i => factorComponent φ.1 i, fun i => φ.2.1 i, fun c => by
      have hsquare : ∀ t : (ZMod 2), t * t = t := by decide
      have hchar : ∀ s t : (ZMod 2), s + t = 0 → t = s := by decide
      have hrel := φ.2.2 (liftRelation L c)
      ext y
      have hy := hrel y
      rw [liftRelation_snd] at hy
      have hlhs : (∑ i, c.1 i • (q i).comp (factorComponent φ.1 i)) y =
          ∑ i, c.1 i * q i ((φ.1 y).2 i) := by
        simp [factorComponent]
      rw [hlhs, forcedForms, QuadraticMap.linMulLin_apply, hsquare, linearCoordinates_apply]
      exact hchar _ _ hy⟩⟩

omit [FiniteDimensional (ZMod 2) E] [Finite E] [FiniteDimensional (ZMod 2) W] [Finite W]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)] in
private theorem splitMixedMap_injective (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) :
    Function.Injective (splitMixedMap (E := E) (W := W) L q) := by
  let assemble : (Σ g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))),
      ↥(surjectionTuples E (L.map (LinearMap.snd (ZMod 2) ((Fin a → (ZMod 2))) (ι → (ZMod 2)))) q (forcedForms L g))) →
      E →ₗ[(ZMod 2)] (W × ((Fin a → (ZMod 2)))) × ((i : ι) → V i) :=
    fun s => s.1.prod (LinearMap.pi s.2.1)
  have hassemble (φ : MixedSquareRelationMaps (E := E) (W := W) L q) :
      assemble (splitMixedMap L q φ) = φ.1 :=
    LinearMap.ext fun _ => rfl
  intro φ ψ h
  apply Subtype.ext
  calc
    φ.1 = assemble (splitMixedMap L q φ) := (hassemble φ).symm
    _ = assemble (splitMixedMap L q ψ) := congrArg assemble h
    _ = ψ.1 := hassemble ψ

theorem natCard_mixedSquareRelationMaps_le
    (L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2)))) (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (M : ℕ) (hpull : PullbackMultiplicityAtMost q M E)
    (hdim : ∀ i, 2 ≤ Module.finrank (ZMod 2) (V i)) :
    let B := L.map (LinearMap.snd (ZMod 2) ((Fin a → (ZMod 2))) (ι → (ZMod 2)))
    let j := Module.finrank (ZMod 2) B
    let d := Module.finrank (ZMod 2) W + a + ∑ i, Module.finrank (ZMod 2) (V i)
    Nat.card (MixedSquareRelationMaps (E := E) (W := W) L q) ≤
      M ^ j * 2 ^ (Module.finrank (ZMod 2) E * (d - 2 * j)) := by
  intro B j d
  have hfree : Finite (E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2)))) :=
    .of_injective (fun g => (g : E → W × ((Fin a → (ZMod 2))))) DFunLike.coe_injective
  have hblocks : ∀ i, Finite (E →ₗ[(ZMod 2)] V i) :=
    fun i => .of_injective (fun g => (g : E → V i)) DFunLike.coe_injective
  let := Fintype.ofFinite (E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))))
  let := fun g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))) => Fintype.ofFinite (surjectionTuples E B q (forcedForms L g))
  have hrel : 2 * j ≤ ∑ i, Module.finrank (ZMod 2) (V i) := two_mul_finrank_relation_le_sum_finrank B hdim
  refine (Nat.card_le_card_of_injective _ (splitMixedMap_injective L q)).trans ?_
  rw [Nat.card_sigma]
  calc ∑ g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))), Nat.card (surjectionTuples E B q (forcedForms L g))
      ≤ ∑ _g : E →ₗ[(ZMod 2)] W × ((Fin a → (ZMod 2))), M ^ j *
          2 ^ (Module.finrank (ZMod 2) E * (∑ i, Module.finrank (ZMod 2) (V i) - 2 * j)) :=
        Finset.sum_le_sum fun g _ => natCard_surjectionTuples_le hdim B q _ (M := M) hpull
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          natCard_linearMap, Module.finrank_prod, Module.finrank_fin_fun]
        change _ = M ^ j * 2 ^ (Module.finrank (ZMod 2) E *
          (Module.finrank (ZMod 2) W + a + ∑ i, Module.finrank (ZMod 2) (V i) - 2 * j))
        rw [Nat.add_sub_assoc hrel, Nat.mul_add, pow_add]
        ring

end MixedRelations

end Erdos1162
end M750

section M765
namespace Erdos1162

open scoped Finset

private theorem choose_succ_div_two_le (N : ℕ) :
    (N + 1).choose ((N + 1) / 2) ≤ 2 * N.choose (N / 2) := by
  rcases h : (N + 1) / 2 with _ | m
  · have := Nat.choose_pos (Nat.div_le_self N 2)
    rw [Nat.choose_zero_right]
    omega
  · rw [Nat.choose_succ_succ']
    have h₁ := Nat.choose_le_middle m N
    have h₂ := Nat.choose_le_middle (m + 1) N
    omega

private theorem antitone_choose_div_two_div_two_pow :
    Antitone fun N : ℕ => (N.choose (N / 2) : ℝ) / 2 ^ N := by
  refine antitone_nat_of_succ_le fun N => ?_
  have h : ((N + 1).choose ((N + 1) / 2) : ℝ) ≤ 2 * N.choose (N / 2) := by
    exact_mod_cast choose_succ_div_two_le N
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos, pow_succ]
  nlinarith

theorem Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow {p n e : ℕ} (hp : 1 ≤ p)
    (hen : e ≤ n) :
    (Grid.middleLevelNumber p n : ℝ) ≤
      p ^ n * (((e * (p - 1)).choose (e * (p - 1) / 2) : ℝ) / 2 ^ (e * (p - 1))) := by

  have hbound : (2 ^ (n * (p - 1)) * Grid.middleLevelNumber p n : ℝ) ≤
      p ^ n * (n * (p - 1)).choose (n * (p - 1) / 2) := by
    exact_mod_cast Grid.two_pow_mul_middleLevelNumber_le hp n
  have hM : (Grid.middleLevelNumber p n : ℝ) ≤
      p ^ n * (((n * (p - 1)).choose (n * (p - 1) / 2) : ℝ) / 2 ^ (n * (p - 1))) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith

  have hβ := antitone_choose_div_two_div_two_pow (Nat.mul_le_mul_right (p - 1) hen)
  exact hM.trans (mul_le_mul_of_nonneg_left hβ (by positivity))

theorem Grid.middleLevelNumber_two_le {n : ℕ} (hn : 3 ≤ n) :
    (Grid.middleLevelNumber 2 n : ℝ) ≤ 2 ^ n * (3 / 8) := by
  have h := Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow (p := 2) (by norm_num) hn
  rw [show Nat.choose (3 * (2 - 1)) (3 * (2 - 1) / 2) = 3 from rfl] at h
  norm_num at h
  linarith

theorem Grid.middleLevelNumber_three_le {n : ℕ} (hn : 2 ≤ n) :
    (Grid.middleLevelNumber 3 n : ℝ) ≤ 3 ^ n * (3 / 8) := by
  have h := Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow (p := 3) (by norm_num) hn
  rw [show Nat.choose (2 * (3 - 1)) (2 * (3 - 1) / 2) = 6 from rfl] at h
  norm_num at h
  linarith

private theorem Grid.middleLevelNumber_succ_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Grid.middleLevelNumber p (n + 1) ≤ p * Grid.middleLevelNumber p n := by
  classical
  rw [Grid.middleLevelNumber_def,
    Finset.card_eq_sum_card_fiberwise (f := fun w : Grid p (n + 1) => w 0) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]

  have hfiber (a : Fin p) :
      #{w ∈ {w : Grid p (n + 1) | Grid.digitSum w = (n + 1) * (p - 1) / 2} | w 0 = a} ≤
        Grid.middleLevelNumber p n := by
    refine le_trans (Finset.card_le_card_of_injOn Fin.tail
      (t := {u : Grid p n | Grid.digitSum u = (n + 1) * (p - 1) / 2 - a}) ?_ ?_)
      (Grid.card_filter_digitSum_le_half hp _)
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw ⊢
      rw [Grid.digitSum_eq_add_digitSum_tail, hw.2] at hw
      omega
    · intro w hw w' hw' h
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw hw'
      rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h, hw.2, hw'.2]
  calc ∑ a : Fin p, #{w ∈ {w : Grid p (n + 1) | Grid.digitSum w = (n + 1) * (p - 1) / 2} |
          w 0 = a}
      ≤ ∑ _a : Fin p, Grid.middleLevelNumber p n := Finset.sum_le_sum fun a _ => hfiber a
    _ = p * Grid.middleLevelNumber p n := by simp

theorem Grid.middleLevelNumber_add_le {p : ℕ} (hp : 1 ≤ p) (k d : ℕ) :
    Grid.middleLevelNumber p (k + d) ≤ p ^ d * Grid.middleLevelNumber p k := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc Grid.middleLevelNumber p (k + d + 1)
        ≤ p * Grid.middleLevelNumber p (k + d) := Grid.middleLevelNumber_succ_le hp _
      _ ≤ p * (p ^ d * Grid.middleLevelNumber p k) := Nat.mul_le_mul_left p ih
      _ = p ^ (d + 1) * Grid.middleLevelNumber p k := by rw [pow_succ', mul_assoc]

end Erdos1162
end M765

noncomputable section M777
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.BinaryColouringWeight

variable {n : ℕ} (P : Subgroup (Perm (Fin n)))

theorem mass_le_orbit_product [Fintype (orbitRel.Quotient P (Fin n))] :
    mass (fun g : P => g.val) ≤
      ∏ o : orbitRel.Quotient P (Fin n), mass (fun g : transitiveConstituent P o => g.val) := by
  let restrict (a : Σ g : P, Fixed (g.val : Perm (Fin n))) (o : orbitRel.Quotient P (Fin n)) :
      Σ g : transitiveConstituent P o, Fixed (g.val : Perm o.orbit) :=
    ⟨toTransitiveConstituent P o a.1, ⟨fun x => a.2.val x.val, fun x => a.2.property x.val⟩⟩
  have hi : Function.Injective restrict := by
    rintro ⟨g, c⟩ ⟨h, d⟩ he
    have hgh : g = h := simultaneousRestriction_injective (G := P) (funext fun o =>
      congrArg Sigma.fst (congrFun he o))
    subst h
    have hcd : c = d := by
      apply Subtype.ext
      funext x
      let o : orbitRel.Quotient P (Fin n) := Quotient.mk'' x
      let y : o.orbit := ⟨x, orbitRel.Quotient.mem_orbit.mpr rfl⟩
      exact congrArg (fun z : Σ z : transitiveConstituent P o, Fixed (z.val : Perm o.orbit) =>
        z.2.val y) (congrFun he o)
    exact congrArg (fun z => (⟨g, z⟩ : Σ g : P, Fixed (g.val : Perm (Fin n)))) hcd
  calc
    _ ≤ Nat.card (∀ o : orbitRel.Quotient P (Fin n),
          Σ g : transitiveConstituent P o, Fixed (g.val : Perm o.orbit)) :=
      Nat.card_le_card_of_injective restrict hi
    _ = _ := Nat.card_pi

private theorem mass_orbit_bound (hP : IsPGroup 2 P) (o : orbitRel.Quotient P (Fin n)) :
    3 * mass (fun g : transitiveConstituent P o => g.val) ≤ 2 * 3^(Nat.card o.orbit) := by
  obtain ⟨d, hd⟩ := hP.card_orbit o.out
  rw [← orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'] at hd
  rw [hd]
  exact mass_pow_two_le (transitiveConstituent P o)
    (hP.of_surjective _ (toTransitiveConstituent_surjective o)) d hd

private theorem orbit_total [Fintype (orbitRel.Quotient P (Fin n))] :
    (∑ o : orbitRel.Quotient P (Fin n), Nat.card o.orbit) = n := by
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (MulAction.selfEquivSigmaOrbits' P (Fin n)).symm).trans (Nat.card_fin n)

theorem mass_le_three_pow (hP : IsPGroup 2 P) :
    mass (fun g : P => g.val) ≤ 3^n := by
  classical
  let : Fintype (orbitRel.Quotient P (Fin n)) := Fintype.ofFinite _
  refine (mass_le_orbit_product P).trans ?_
  calc
    _ ≤ ∏ o : orbitRel.Quotient P (Fin n), 3^(Nat.card o.orbit) := by
      apply Finset.prod_le_prod
      intro o _
      have h := mass_orbit_bound P hP o
      omega
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, orbit_total P]

theorem three_mul_mass_le_two_mul_three_pow (hP : IsPGroup 2 P) (hn : 0 < n) :
    3 * mass (fun g : P => g.val) ≤ 2 * 3^n := by
  classical
  let : Fintype (orbitRel.Quotient P (Fin n)) := Fintype.ofFinite _
  let o : orbitRel.Quotient P (Fin n) := Quotient.mk'' (⟨0, hn⟩ : Fin n)
  let s := (Finset.univ : Finset (orbitRel.Quotient P (Fin n))).erase o
  let a (o : orbitRel.Quotient P (Fin n)) := mass (fun g : transitiveConstituent P o => g.val)
  let c (o : orbitRel.Quotient P (Fin n)) := 3^(Nat.card o.orbit)
  have hprod : (∏ j ∈ s, a j) ≤ ∏ j ∈ s, c j := by
    apply Finset.prod_le_prod
    intro j _
    have h := mass_orbit_bound P hP j
    change 3*a j ≤ 2*c j at h
    omega
  have ha : 3*a o ≤ 2*c o := mass_orbit_bound P hP o
  have ha' : a o * (∏ j ∈ s, a j) = ∏ j, a j :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ o)
  have hc' : c o * (∏ j ∈ s, c j) = 3^n := by
    rw [show c o * (∏ j ∈ s, c j) = ∏ j, c j from
      Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
    change (∏ j : orbitRel.Quotient P (Fin n), 3^(Nat.card j.orbit)) = _
    rw [Finset.prod_pow_eq_pow_sum, orbit_total P]
  calc
    _ ≤ 3 * ∏ j, a j := Nat.mul_le_mul_left 3 (mass_le_orbit_product P)
    _ = (3*a o) * ∏ j ∈ s, a j := by rw [← ha', mul_assoc]
    _ ≤ (2*c o) * ∏ j ∈ s, c j := Nat.mul_le_mul ha hprod
    _ = _ := by rw [mul_assoc, hc']

theorem mass_le_three_pow_of_finite {X : Type*} [Finite X] (Q : Subgroup (Perm X))
    (hQ : IsPGroup 2 Q) :
    mass (fun g : Q => g.val) ≤ 3^(Nat.card X) := by
  let e := Finite.equivFin X
  let r := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hr : Function.Injective r := e.permCongrHom.injective.comp Subtype.val_injective
  let q := MonoidHom.ofInjective hr
  have he (g : Q) (x : X) : e (g.val x) = (q g).val (e x) := by
    change e (g.val x) = e (g.val (e.symm (e x)))
    rw [e.symm_apply_apply]
  rw [mass_congr q.toEquiv e _ _ he]
  exact mass_le_three_pow r.range (hQ.of_equiv q)

end Erdos1162.BinaryColouringWeight
end M777

section M799
open Equiv MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

theorem binary_three_transitive_of_no_invariant_subspace
    {G V : Type} [Group G] [Finite V] [AddCommGroup V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V) (hdim : Module.finrank (ZMod 2) V = 3)
    (hirr : ∀ S : Submodule (ZMod 2) V, (∀ g : G, ∀ v : V, v ∈ S → ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ g : G, ρ g a = b := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let O (v : V) : Set V := Set.range fun g : G => ρ g v
  have hcomp (g h : G) (v : V) : ρ g (ρ h v) = ρ (g*h) v := by rw [map_mul,Module.End.mul_apply]
  have hcancel (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
    rw [hcomp,inv_mul_cancel,map_one,Module.End.one_apply]
  have hne (v : V) (hv : v ≠ 0) : (0:V) ∉ O v := by
    rintro ⟨g,hg⟩
    apply hv
    change ρ g v = 0 at hg
    have h := hcancel g v
    rwa [hg,map_zero,eq_comm] at h
  have hsize (v : V) (hv : v ≠ 0) : 4 ≤ (O v).ncard := by
    by_contra hsmall
    let W := Submodule.span (ZMod 2) (O v)
    have hstable (g : G) : W.map (ρ g) ≤ W := by
      change (Submodule.span (ZMod 2) (O v)).map (ρ g) ≤ W
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
      exact Submodule.subset_span ⟨g*h,(hcomp g h v).symm⟩
    have hvO : v ∈ O v := ⟨1,by change ρ 1 v = v; rw [map_one,Module.End.one_apply]⟩
    have hstable' (g : G) (y : V) (hy : y ∈ W) : ρ g y ∈ W :=
      hstable g (Submodule.mem_map.mpr ⟨y,hy,rfl⟩)
    have hW : W = ⊤ := (hirr W hstable').resolve_left (fun h => by
      have hvW : v ∈ W := Submodule.subset_span hvO
      rw [h,Submodule.mem_bot] at hvW
      exact hv hvW)
    let : Fintype (O v) := Fintype.ofFinite _
    let family (i : O v) : V := i.val
    have hrange : Set.range family = O v := by
      ext z
      exact ⟨fun ⟨i,h⟩ => h ▸ i.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩
    have hspan : Submodule.span (ZMod 2) (Set.range family) = ⊤ := by rwa [hrange]
    have hc := finrank_le_of_span_eq_top hspan
    rw [hdim,Fintype.card_eq_nat_card,Nat.card_coe_set_eq] at hc
    have hcard : Fintype.card (O v) = Module.finrank (ZMod 2) V := by
      rw [hdim,Fintype.card_eq_nat_card,Nat.card_coe_set_eq]
      omega
    have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
    let z : V := ∑ i : O v, family i
    have hz : z ≠ 0 := by
      intro h
      have hrel : ∑ i : O v, (1:ZMod 2) • family i = 0 := by simpa only [one_smul,z] using h
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hi _ hrel ⟨v,hvO⟩)
    have hfix (g : G) : ρ g z = z := by
      let perm (g : G) (i : O v) : O v :=
        ⟨ρ g i.val,by
          obtain ⟨h,hh⟩ := i.property
          change ρ h v = i.val at hh
          exact ⟨g*h,by change ρ (g*h) v = ρ g i.val; rw [← hcomp,hh]⟩⟩
      let e : O v ≃ O v := ⟨perm g,perm g⁻¹,
        fun i => Subtype.ext (hcancel g i.val),
        fun i => Subtype.ext (by
          change ρ g (ρ g⁻¹ i.val) = i.val
          rw [hcomp,mul_inv_cancel,map_one,Module.End.one_apply])⟩
      rw [show z = ∑ i : O v, family i by rfl,map_sum]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    let L := Submodule.span (ZMod 2) ({z} : Set V)
    have hL (g : G) (u : V) (hu : u ∈ L) : ρ g u ∈ L := by
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
      simpa only [map_smul,hfix] using Submodule.smul_mem L c (Submodule.mem_span_singleton_self z)
    rcases hirr L hL with h | h
    · exact hz ((Submodule.mem_bot (R := ZMod 2)).mp (h ▸ Submodule.mem_span_singleton_self z))
    · have hh : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hz
      rw [h,finrank_top,hdim] at hh
      omega
  have hcardV : Nat.card V = 8 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hdim]
    decide
  have hnonzero : (Set.univ \ ({0} : Set V)).ncard = 7 := by
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,hcardV]
  have hcontra : ¬ Disjoint (O a) (O b) := by
    intro h
    have hsub : O a ∪ O b ⊆ Set.univ \ ({0} : Set V) := by
      intro z hz
      refine ⟨Set.mem_univ _,?_⟩
      rintro (rfl : z=0)
      exact hz.elim (hne a ha) (hne b hb)
    have hle := Set.ncard_le_ncard hsub
    rw [hnonzero,Set.ncard_union_eq h] at hle
    have h1 := hsize a ha
    have h2 := hsize b hb
    omega
  obtain ⟨y,⟨g,hr⟩,⟨h,hh⟩⟩ := Set.not_disjoint_iff.mp hcontra
  change ρ g a = y at hr
  change ρ h b = y at hh
  exact ⟨h⁻¹*g,by rw [← hcomp,hr,← hh,hcancel]⟩

theorem affine_eight_translation_dimension
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 8) :
    ∃ hpow : ∀ x : N, x^2 = 1, letI := zmodModule hpow
      Module.finrank (ZMod 2) (Additive N) = 3 := by
  have hN : Nat.card N = 8 := (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hX
  obtain ⟨p,hp,hdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ y : N, y^p = 1 := fun y => Subtype.ext (by simpa using hpow y y.2)
  rw [hN,show (8:ℕ) = 2^3 by decide] at hdvd
  have h2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  subst p
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let : Module.Finite (ZMod 2) (Additive N) := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod 2) (Additive N) = 3 := by
    have h := primitive_affine_degree_eq_prime_pow_finrank hP x N hne hpow
    rw [hX] at h
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.ge)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.le)
  exact ⟨hpow,hdim⟩

theorem eq_bot_or_eq_top_of_stabilizer_invariant
    {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (S : Subgroup N)
    (hS : ∀ (g : stabilizer G x) (y : N), y ∈ S → primitive_affine_complement_action x N g y ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have hnormal : (S.map N.subtype).Normal := by
    refine ⟨fun t ht g => ?_⟩

    obtain ⟨⟨a,h⟩,rfl⟩ := (primitive_affine_isComplement_stabilizer hP x N hne).2 g
    obtain ⟨y,hy,rfl⟩ := ht
    let n := primitive_affine_complement_action x N ⟨h,h.2⟩ y
    have hn : (n : G) = h * y * (h : G)⁻¹ := rfl
    have hc : (a : G) * n = n * a := congrArg Subtype.val (mul_comm (⟨a,a.2⟩ : N) n)
    refine ⟨n,hS _ y hy,?_⟩
    change (n : G) = a * h * y * ((a : G) * h)⁻¹
    calc
      (n : G) = a * n * (a : G)⁻¹ := by rw [hc,mul_inv_cancel_right]
      _ = a * h * y * ((a : G) * h)⁻¹ := by rw [hn]; group
  rcases hmin _ hnormal (Subgroup.map_subtype_le S) with h | h
  · exact Or.inl ((Subgroup.map_eq_bot_iff_of_injective S N.subtype_injective).mp h)
  · refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
    obtain ⟨z,hz,hzy⟩ : (y : G) ∈ S.map N.subtype := by rw [h]; exact y.2
    exact Subtype.ext hzy ▸ hz

theorem affine_eight_complement_transitive_nonidentity
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 8) (a b : N) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ g : stabilizer G x, primitive_affine_complement_action x N g a = b := by
  obtain ⟨hpow,hdim⟩ := affine_eight_translation_dimension hP x N hne hmin hX
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let ρ := (conjRepresentation N 2).comp (stabilizer G x).subtype
  have hinv (W : Submodule (ZMod 2) (Additive N))
      (hW : ∀ (g : stabilizer G x) (v : Additive N), v ∈ W → ρ g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
    let S := W.toAddSubgroup.toSubgroup'
    rcases eq_bot_or_eq_top_of_stabilizer_invariant hP x N hne hmin S (fun g y hy =>
      hW g (Additive.ofMul y) hy) with h | h
    · left
      apply le_bot_iff.mp
      intro v hv
      have ht : v.toMul ∈ S := hv
      rw [h,Subgroup.mem_bot] at ht
      exact (Submodule.mem_bot (R := ZMod 2)).mpr (Additive.toMul.injective ht)
    · right
      apply top_unique
      intro v _
      change v.toMul ∈ S
      rw [h]
      exact Subgroup.mem_top _
  obtain ⟨g,hg⟩ := binary_three_transitive_of_no_invariant_subspace ρ hdim hinv
    (Additive.ofMul a) (Additive.ofMul b) (fun h => ha (Additive.ofMul.injective h))
    (fun h => hb (Additive.ofMul.injective h))
  exact ⟨g,Additive.ofMul.injective hg⟩

end Erdos1162
end M799

section M810
open MulAction
open scoped IsMulCommutative

namespace Erdos1162

private theorem binary_linear_three_complement_dichotomy {D V : Type} [Group D]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hdim : Module.finrank (ZMod 2) V = 3)
    (f : D →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective f)
    (htrans : ∀ a b : V, a ≠ 0 → b ≠ 0 → ∃ d : D, f d a = b) :
    (IsSimpleGroup D ∧ ¬ IsMulCommutative D) ∨
      ∃ P : Subgroup D, ∃ _ : P.Normal, Nat.card P = 7 ∧ Nat.card (D ⧸ P) ∣ 3 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := V ≃ₗ[ZMod 2] V
  let X := {v : V // v ≠ 0}
  let : Fintype V := Fintype.ofFinite _
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite L := Finite.of_injective (fun e : L => (e : V → V)) DFunLike.coe_injective
  let : Finite D := Finite.of_injective _ hf
  let : MulAction L X :=
    { smul := fun e v => ⟨e v.val,fun h => v.property ((e.map_eq_zero_iff).mp h)⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let : FaithfulSMul L X := ⟨fun {e g} h => by
    apply LinearEquiv.ext
    intro v
    by_cases hv : v = 0
    · rw [hv,map_zero,map_zero]
    · exact congrArg Subtype.val (h ⟨v,hv⟩)⟩
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hdim
  let eL := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).symm.trans
    (Units.mapEquiv (algEquivMatrix b).toMulEquiv)
  have hL : Nat.card L = 168 := by
    rw [Nat.card_congr eL.toEquiv]
    change Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168
    rw [Matrix.card_GL_field 3,ZMod.card]
    norm_num [Fin.prod_univ_succ]
  have hX : Nat.card X = 7 := by
    have hV : Nat.card V = 8 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hdim]
      decide
    rw [Nat.card_eq_fintype_card,show Fintype.card X = Fintype.card V - 1 from by
      simp only [X,Fintype.card_subtype_compl,Fintype.card_subtype_eq],
      ← Nat.card_eq_fintype_card,hV]
  let H := f.range
  let e : D ≃* H := MonoidHom.ofInjective hf
  let : IsPretransitive H X := ⟨fun a b => by
    obtain ⟨d,hd⟩ := htrans a.val b.val a.property b.property
    exact ⟨e d,Subtype.ext hd⟩⟩
  rcases seven_point_group_dichotomy hX hL H with ⟨hsimple,hnc⟩ | ⟨P,hP,hcard,hquot⟩
  · left
    refine ⟨e.isSimpleGroup_congr.mpr hsimple,fun hc => hnc (isMulCommutative_iff.mpr ?_)⟩
    intro a b
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    simpa only [map_mul] using congrArg e (isMulCommutative_iff.mp hc x y)
  · right
    let : P.Normal := hP
    let R := P.comap e.toMonoidHom
    have hR : Nat.card R = 7 := by
      rw [show R = P.map e.symm.toMonoidHom from Subgroup.comap_equiv_eq_map_symm e P,
        Subgroup.card_map_of_injective e.symm.injective,hcard]
    let : R.Normal := inferInstance
    have hD := R.card_eq_card_quotient_mul_card_subgroup
    have hH := P.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr e.toEquiv,hR] at hD
    rw [hcard] at hH
    have he : Nat.card (D ⧸ R) = Nat.card (H ⧸ P) :=
      Nat.mul_right_cancel (by decide : 0 < 7) (hD.symm.trans hH)
    exact ⟨R,inferInstance,hR,he.symm ▸ hquot⟩

theorem affine_eight_complement_dichotomy_of_transitivity {G X : Type} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hpow : ∀ y : N, y^2 = 1)
    (hdim : letI := zmodModule hpow; Module.finrank (ZMod 2) (Additive N) = 3)
    (htrans : ∀ a b : N, a ≠ 1 → b ≠ 1 →
      ∃ d : stabilizer G x, primitive_affine_complement_action x N d a = b) :
    (IsSimpleGroup (stabilizer G x) ∧ ¬ IsMulCommutative (stabilizer G x)) ∨
      ∃ P : Subgroup (stabilizer G x), ∃ _ : P.Normal,
        Nat.card P = 7 ∧ Nat.card (stabilizer G x ⧸ P) ∣ 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let A (u : MulAut N) : Additive N ≃ₗ[ZMod 2] Additive N :=
    { u.toAdditive with
      map_smul' := fun r v => (u.toMonoidHom.toAdditive.toZModLinearMap 2).map_smul r v }
  let F : MulAut N →* (Additive N ≃ₗ[ZMod 2] Additive N) :=
    { toFun := A
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  have hF : Function.Injective F := by
    intro u v h
    apply MulEquiv.ext
    intro n
    exact Additive.ofMul.injective (DFunLike.congr_fun h (Additive.ofMul n))
  let f := F.comp (primitive_affine_complement_action x N)
  have hf : Function.Injective f := hF.comp (primitive_affine_complement_action_injective hP x N hne)
  apply binary_linear_three_complement_dichotomy hdim f hf
  intro a b ha hb
  obtain ⟨d,hd⟩ := htrans a.toMul b.toMul ha hb
  exact ⟨d,congrArg Additive.ofMul hd⟩

end Erdos1162
end M810

section M823
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

noncomputable def quartetPairingWreath :=
  QuotientGroup.kerLift ((WreathProduct.map
    (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict).comp
      (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)))

theorem quartetPairingWreath_injective : Function.Injective (quartetPairingWreath U hB hsize) :=
  QuotientGroup.kerLift_injective _

theorem quartetPairingWreath_top_transitive (i j : blockSystem U B) :
    ∃ a, ((quartetPairingWreath U hB hsize) a).right • i = j := by
  obtain ⟨a,ha⟩ := exists_smul_eq U i j
  refine ⟨QuotientGroup.mk' _ a,?_⟩
  change a • i = j
  exact ha

theorem quartetPairingWreath_cubic_dual_orbit (i : blockSystem U B) :
    let ρ := quartetPairingWreath U hB hsize
    let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
    quartetCubicCore ρ f ≠ ⊥ →
      ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
        ∀ z : Module.Dual (ZMod 2) QuartetBinaryPlane, z ≠ 0 →
          ∃ a : quartetCubicCore ρ f,
            quartetPairingRepresentation.dual (f (quartetCubicCoordinate ρ f i a)) v = z :=
  fun hN => quartet_cubic_core_local_dual_orbit _ _ (quartetPairingWreath_injective U hB hsize)
    Subtype.val_injective (quartetPairingWreath_top_transitive U hB hsize) hN i

theorem quartet_original_kernel_coordinate_conj (a : U) (i : blockSystem U B) :
    letI : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
    let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
    let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
    let ψ := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
    ∀ k : ((WreathProduct.map φ).comp ρ).ker,
      (ψ (WreathProduct.kernelCoordinate ρ φ i (MulAut.conjNormal a k))).toAdd =
        quartetPairingRepresentation ((φ ((ρ a).left i)).val)
          (ψ (WreathProduct.kernelCoordinate ρ φ ((ρ a).right⁻¹ • i) k)).toAdd := by
  dsimp only
  intro k
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let c := WreathProduct.kernelCoordinate ρ φ
  have htop : (ρ k.val).right = 1 := (mem_ker_map_comp.mp k.property).1
  have hconj : c i (MulAut.conjNormal a k) =
      MulAut.conjNormal (H := φ.ker) ((ρ a).left i) (c ((ρ a).right⁻¹ • i) k) := by
    apply Subtype.ext
    change (ρ (a*k.val*a⁻¹)).left i =
      (ρ a).left i * (ρ k.val).left ((ρ a).right⁻¹ • i) * ((ρ a).left i)⁻¹
    simp only [map_mul, map_inv, mul_left_apply, SemidirectProduct.mul_right, inv_left_apply,
      htop, mul_one, smul_inv_smul]
  change (quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
      (c i (MulAut.conjNormal a k))).toAdd =
    quartetPairingRepresentation ((φ ((ρ a).left i)).val)
      (quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
        (c ((ρ a).right⁻¹ • i) k)).toAdd
  rw [hconj]
  exact quartetPairingKernelBinaryEquiv_conj (inducedGroup (stabilizer U B) B) hsize
    ((ρ a).left i) (c ((ρ a).right⁻¹ • i) k)

end Erdos1162
end M823

section M848
open Filter
open scoped Topology

namespace Erdos1162

theorem eventually_octet_profile_factorial_reserve (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2^(C*n) * n^(4*n/5) * (n/8).factorial ≤ n.factorial := by
  filter_upwards [eventually_ge_atTop (16 * 2^(16*(C+4)) + 40)] with n hn
  let k := n / 8
  let m := 4 * n / 5
  let r := n - k - m
  have hk : 2^(16*(C+4)) ≤ k := by dsimp [k]; omega
  have hnk : n ≤ 16*k := by dsimp [k]; omega
  have hm : m ≤ n := by dsimp [m]; omega
  have hr : n ≤ 16*r := by dsimp [r,k,m]; omega
  have he : C*n + 4*m ≤ 16*(C+4)*r := by
    nlinarith only [Nat.mul_le_mul_left (C+4) hr, hm]
  have hc : 2^(C*n+4*m) ≤ k^r := calc
    _ ≤ 2^(16*(C+4)*r) := Nat.pow_le_pow_right (by decide) he
    _ = _ := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hk _
  have hpow : 2^(C*n) * n^m ≤ k^(n-k) := calc
    _ ≤ 2^(C*n) * (16*k)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk _)
    _ = 2^(C*n+4*m) * k^m := by
      rw [pow_add (2 : ℕ) (C*n) (4*m), pow_mul (2 : ℕ) 4 m, mul_pow]
      norm_num only [show (2 : ℕ)^4 = 16 by decide]
      ring
    _ ≤ k^r * k^m := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_add]; congr 1; dsimp [r,k,m]; omega
  calc
    _ ≤ k^(n-k) * k.factorial := Nat.mul_le_mul_right k.factorial hpow
    _ ≤ (k+1).ascFactorial (n-k) * k.factorial := Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left (Nat.le_succ k) _).trans (Nat.pow_succ_le_ascFactorial ..))
    _ = _ := by rw [Nat.mul_comm, Nat.factorial_mul_ascFactorial]; congr 1; dsimp [k]; omega

theorem binary_square_le_card_subspaces (n : ℕ) :
    2^((n/4)^2) ≤ Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) := by
  let R := n/2
  have h : n/4 ≤ R := by dsimp [R]; omega
  calc
    _ ≤ 2^((R-n/4)*(n/4)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by dsimp [R]; omega)
    _ ≤ binaryRankCount R (n/4) := pow_le_binaryRankCount R _ h
    _ ≤ _ := Finite.card_subtype_le _

theorem subgroupCount_tendsto_of_octet_profile {count : ℕ → ℕ} (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, count n ≤ 2^(C*n) * n^(4*n/5) * 2^((n/4)^2)) :
    Tendsto (fun n => (count n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [h, eventually_octet_profile_factorial_reserve (C+11), eventually_ge_atTop 6] with n hc hfac hn
  let k := n/8
  let r := n/2 %4
  let D := 384^k*k.factorial*2^r*r.factorial
  let V := Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2))
  have hr : r ≤ 3 := by dsimp [r]; omega
  have hsmall : 2^r*r.factorial ≤ 2^6 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) (Nat.factorial_le hr)).trans (by decide)
  have hweight : 384^k*(2^r*r.factorial) ≤ 2^(10*n) := calc
    _ ≤ (2^9)^k*2^6 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hsmall
    _ = 2^(9*k+6) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hnum : D * (count n * 2^n) ≤ n.factorial * V := calc
    _ ≤ D * ((2^(C*n) * n^(4*n/5) * 2^((n/4)^2)) * 2^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = ((384^k*(2^r*r.factorial)) * (2^(C*n)*2^n)) * n^(4*n/5) * k.factorial * 2^((n/4)^2) := by dsimp [D]; ring
    _ ≤ (2^(10*n) * (2^(C*n)*2^n)) * n^(4*n/5) * k.factorial * V :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hweight)))
        (binary_square_le_card_subspaces _)
    _ = (2^((C+11)*n)*n^(4*n/5)*k.factorial)*V := by
      rw [← pow_add, ← pow_add]
      congr 4
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hfac
  have hreal : (D : ℝ) * (count n * 2^n : ℕ) ≤ (n.factorial : ℝ) * V := by exact_mod_cast hnum
  have hw : (n.factorial : ℝ) * V ≤ (D : ℝ) * subgroupCountBenchmark n := by
    simpa only [D, k, r, V, Nat.div_div_eq_div_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using octetProfile_benchmark_lower n
  have hpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hlast := (mul_le_mul_iff_right₀ hpos).mp (hreal.trans hw)
  rw [← card_configuration_eq_benchmark] at hlast
  exact_mod_cast hlast

end Erdos1162
end M848

section M852
open Filter
open scoped Topology

namespace Erdos1162

private abbrev SylowTuple (n d : ℕ) :=
  Σ p : {i : Fin (n+1) // (i : ℕ).Prime},
    Σ P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), Fin d → P

private theorem card_sylowTuple (n d : ℕ) :
    Nat.card (SylowTuple n d) ≤ (n+1) * (n.factorial * 2 ^ (n*d)) := by
  classical
  let I := {i : Fin (n+1) // (i : ℕ).Prime}
  have hprime (p : I) : Nat.card (Σ P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), Fin d → P) ≤
      n.factorial * 2 ^ (n*d) := by
    let : Fact (p.val : ℕ).Prime := ⟨p.property⟩
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), 2 ^ (n*d) := by
        apply Finset.sum_le_sum
        intro P _
        rw [Nat.card_fun, Nat.card_fin, pow_mul]
        exact Nat.pow_le_pow_left (card_permutation_sylow_le_two_pow n (p.val : ℕ) P) d
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        exact Nat.mul_le_mul_right _ (card_permutation_sylows_le_factorial n (p.val : ℕ))
  change Nat.card (Σ p : I, Σ P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), Fin d → P) ≤ _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : I, n.factorial * 2 ^ (n*d) := Finset.sum_le_sum fun p _ => hprime p
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hi : Nat.card I ≤ n+1 := (Nat.card_le_card_of_injective (fun i : I => i.val)
        Subtype.val_injective).trans_eq (Nat.card_fin _)
      simpa using Nat.mul_le_mul_right (n.factorial * 2 ^ (n*d)) hi

theorem card_subgroups_of_two_sylow_factors (n d : ℕ)
    (T : Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hT : ∀ H, T H → ∃ (p q : {i : Fin (n+1) // (i : ℕ).Prime})
      (P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)))
      (Q : Sylow (q.val : ℕ) (Equiv.Perm (Fin n))),
        ∀ h : H, ∃ x : P, ∃ y : Q, (x.val : Equiv.Perm (Fin n)) * y.val = h.val) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} ≤
      ((n+1) * (n.factorial * 2 ^ (n*d))) ^ 2 := by
  classical
  let C := SylowTuple n d
  let tuple (c : C) (i : Fin d) : Equiv.Perm (Fin n) := (c.2.2 i).val
  let decode (c : C × C) := Subgroup.closure (Set.range fun i => tuple c.1 i * tuple c.2 i)
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d}
  have hcode (u : A) : ∃ c : C × C, decode c = u.val := by
    obtain ⟨p, q, P, Q, hpq⟩ := hT u.val u.property.1
    obtain ⟨f, hf, hmem⟩ := exists_closure_range_eq_of_rank_le u.property.2
    choose x y hxy using fun i => hpq ⟨f i, hmem i⟩
    refine ⟨(⟨p, P, x⟩, ⟨q, Q, y⟩), ?_⟩
    change Subgroup.closure (Set.range fun i => (x i).val * (y i).val) = u.val
    simpa only [hxy] using hf
  let code (u : A) := (hcode u).choose
  have hinj : Function.Injective code := by
    intro x y h
    exact Subtype.ext ((hcode x).choose_spec.symm.trans ((congrArg decode h).trans (hcode y).choose_spec))
  calc
    _ ≤ Nat.card (C × C) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card C) ^ 2 := by rw [Nat.card_prod, pow_two]
    _ ≤ _ := Nat.pow_le_pow_left (card_sylowTuple n d) 2

theorem transitiveBiprimeBudget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((((n+1) * (n.factorial * 2^(n*transitiveGeneratorCeiling n)))^2 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (ε * (n : ℝ)^2) := by
  have hs (n : ℕ) (h : 3 ≤ n) : n+1 ≤ n.factorial := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.factorial_succ]
      exact le_trans (show n+1+1 ≤ (n+1)*(n+1) by nlinarith) (Nat.mul_le_mul_left _ ih)
  filter_upwards [transitiveSylowBudget_eventually (ε/4) (by positivity),
    eventually_ge_atTop (3 : ℕ)] with n h hn
  let d := transitiveGeneratorCeiling n
  let M := n.factorial * 2^(n*d)
  have hM : n+1 ≤ M := (hs n hn).trans <| Nat.le_mul_of_pos_right _ (by positivity)
  have hw : ((n+1) * M)^2 ≤ M^4 := by
    calc
      _ ≤ (M * M)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hM) 2
      _ = _ := by ring
  calc
    _ ≤ (((n.factorial * 2^(n*d) : ℕ) : ℝ))^4 := by exact_mod_cast hw
    _ ≤ ((2:ℝ) ^ (ε/4 * (n:ℝ)^2))^4 := pow_le_pow_left₀ (by positivity) h 4
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

def IsBoundedRankBiprime (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  (Nat.card H).primeFactors.card ≤ 2 ∧ Group.rank H ≤ transitiveGeneratorCeiling n

private theorem card_biprime_groups_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
      (Nat.card H).primeFactors.card ≤ 2 ∧ Group.rank H ≤ transitiveGeneratorCeiling n} : ℝ) ≤
      (2 : ℝ) ^ (ε * (n : ℝ)^2) := by
  filter_upwards [eventually_ge_atTop 2, transitiveBiprimeBudget_eventually ε hε] with n hn hbound
  let d := transitiveGeneratorCeiling n
  let T (H : Subgroup (Equiv.Perm (Fin n))) := (Nat.card H).primeFactors.card ≤ 2
  have hc := card_subgroups_of_two_sylow_factors n d T
    (fun H h => exists_sylow_factors_of_card_primeFactors_le_two H hn h)
  exact (show (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} : ℝ) ≤
    (((n+1) * (n.factorial * 2 ^ (n*d))) ^ 2 : ℕ) by exact_mod_cast hc).trans hbound

theorem biprime_groups_within_generator_ceiling_subquadratic :
    HasSubquadraticExponent (fun n => Nat.card {H // IsBoundedRankBiprime n H}) :=
  hasSubquadraticExponent_of_eventually_le card_biprime_groups_eventually

theorem transitive_biprime_count_of_generator_bound
    (hrank : ∀ n (H : transitiveSubgroups n), 2 ≤ n → (Nat.card H.val).primeFactors.card ≤ 2 →
      Group.rank H.val ≤ transitiveGeneratorCeiling n) :
    HasSubquadraticExponent (fun n => Nat.card {H : transitiveSubgroups n //
      (Nat.card H.val).primeFactors.card ≤ 2}) := by
  apply hasSubquadraticExponent_of_eventually_le
  intro ε hε
  filter_upwards [eventually_ge_atTop 2, card_biprime_groups_eventually ε hε] with n hn hbound
  let d := transitiveGeneratorCeiling n
  let T (H : Subgroup (Equiv.Perm (Fin n))) := (Nat.card H).primeFactors.card ≤ 2
  let f : {H : transitiveSubgroups n // T H.val} →
      {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} :=
    fun x => ⟨x.val.val, x.property, hrank n x.val hn x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg
      (fun H : {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} => H.val) h))
  exact le_trans (by exact_mod_cast Nat.card_le_card_of_injective f hf) hbound

theorem transitive_count_iff_high_rank_three_primes
    (hgen : TransitiveGroupGeneratorBound) :
    HasSubquadraticExponent (fun n => Nat.card (transitiveSubgroups n)) ↔
      HasSubquadraticExponent (fun n => Nat.card {H : transitiveSubgroups n //
        rankCutoff n < Group.rank H.val ∧ 2 < (Nat.card H.val).primeFactors.card}) := by
  constructor
  · intro h ε hε
    obtain ⟨B, hB, hb⟩ := h ε hε
    refine ⟨B, hB, fun n => le_trans ?_ (hb n)⟩
    exact_mod_cast Finite.card_subtype_le (fun H : transitiveSubgroups n =>
      rankCutoff n < Group.rank H.val ∧ 2 < (Nat.card H.val).primeFactors.card)
  · intro h
    apply hasSubquadraticExponent_card_transitiveSubgroups_iff.mpr
    intro ε hε
    obtain ⟨A, hA, hfew⟩ := transitive_biprime_count_of_generator_bound (fun n H hn _ => by
      obtain ⟨S, hS, hc⟩ := hgen n H.val hn H.property
      exact (Group.rank_le hS).trans hc) ε hε
    obtain ⟨B, hB, hrest⟩ := h ε hε
    refine ⟨A+B, add_nonneg hA hB, fun n => ?_⟩
    classical
    let high (H : transitiveSubgroups n) := rankCutoff n < Group.rank H.val
    let few (H : transitiveSubgroups n) := (Nat.card H.val).primeFactors.card ≤ 2
    have hsplit := (Nat.card_congr (Equiv.sumCompl (fun x : Subtype high => few x.val))).symm
    rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter high
        (fun x => ¬ few x))] at hsplit
    let f : {x : Subtype high // few x.val} → Subtype few := fun x => ⟨x.val.val, x.property⟩
    have hinj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Subtype few => z.val) eq))
    change (Nat.card (Subtype high) : ℝ) ≤ _
    rw [hsplit, Nat.cast_add, add_mul]
    apply add_le_add _ (by simpa only [high, few, not_le] using hrest n)
    exact le_trans (by exact_mod_cast Nat.card_le_card_of_injective f hinj) (hfew n)

theorem HasSubquadraticExponent.div_benchmark_tendsto {f : ℕ → ℕ}
    (h : HasSubquadraticExponent f) :
    Tendsto (fun n => (f n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  obtain ⟨B, hB, hf⟩ := h (1 / 64) (by norm_num)
  have hdec : Tendsto (fun n : ℕ => B / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa only [div_eq_mul_inv, mul_zero] using hpow.const_mul B
  apply squeeze_zero' _ _ hdec
  · filter_upwards with n
    rw [← card_configuration_eq_benchmark]
    positivity
  · filter_upwards [eventually_ge_atTop 64] with n hn
    have hk : n ≤ 5 * (n / 4) := by omega
    have hkr : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hk
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (n : ℝ)) (by positivity)).mpr hkr
    have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : (1 / 64 : ℝ) * (n : ℝ) ^ 2 + n ≤ ((n / 4 : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hsq, mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn')]
    have hcard : (2 : ℝ) ^ ((n / 4) ^ 2) ≤ subgroupCountBenchmark n := by
      rw [← card_configuration_eq_benchmark]
      exact_mod_cast (show 2 ^ ((n / 4) ^ 2) ≤
          Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) by
        simpa only [Nat.div_div_eq_div_mul] using
          pow_le_configuration_card (n / 2) (decide (n % 2 = 1)))
    have hbudget : (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ 2) * (2 : ℝ) ^ n ≤
        subgroupCountBenchmark n := calc
      _ = (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ 2 + n) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (((n / 4 : ℕ) : ℝ) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ ((n / 4) ^ 2) := by rw [← Nat.cast_pow, Real.rpow_natCast]
      _ ≤ subgroupCountBenchmark n := hcard
    have hpos : 0 < subgroupCountBenchmark n :=
      (by positivity : 0 < (2 : ℝ) ^ ((n / 4) ^ 2)).trans_le hcard
    rw [div_le_div_iff₀ hpos (by positivity)]
    calc
      (f n : ℝ) * (2 : ℝ) ^ n ≤ (B * (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ 2)) * 2 ^ n :=
        mul_le_mul_of_nonneg_right (hf n) (by positivity)
      _ ≤ B * subgroupCountBenchmark n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hbudget hB

theorem boundedRankBiprimeCount_div_benchmark_tendsto :
    Tendsto (fun n => (Nat.card {H // IsBoundedRankBiprime n H} : ℝ) / subgroupCountBenchmark n)
      atTop (𝓝 0) :=
  biprime_groups_within_generator_ceiling_subquadratic.div_benchmark_tendsto

end Erdos1162
end M852
