import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M37
open Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem subgroupCountBenchmark_eventually_ge_quadratic {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^((1/16-δ)*(n:ℝ)^2) ≤ subgroupCountBenchmark n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (1/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  let k := n/4
  have hk₁ : (4:ℝ)*k ≤ n := by
    exact_mod_cast (show 4*k ≤ n by dsimp [k]; omega)
  have hk₂ : (n:ℝ) ≤ 4*k+3 := by
    exact_mod_cast (show n ≤ 4*k+3 by dsimp [k]; omega)
  have hkn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hδn : 1 ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.trans hnR)
  have hdiff : (n:ℝ)/4-k ≤ 1 := by linarith
  have hsum : (n:ℝ)/4+k ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ (n:ℝ)/4+k)
  have hg := mul_le_mul_of_nonneg_right hδn (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ ≤ (2:ℝ)^((k:ℝ)^2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [hs,hsum,hg]
    _ ≤ subgroupCountBenchmark n := by
      have h := pow_le_configuration_card (n/2) (decide (n %2=1))
      rw [Nat.div_div_eq_div_mul] at h
      rw [← Nat.cast_pow,Real.rpow_natCast,← card_configuration_eq_benchmark]
      exact_mod_cast h

private theorem p37_benchmark_eq_profileWeight_sum (n : ℕ) :
    subgroupCountBenchmark n =
      (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) *
        ∑ p ∈ profileFiber (n/2) (decide (n %2=1)), profileWeight p := by
  have hp : (decide (n %2=1)).toNat = n %2 := by
    have h := degree_from_rank_parity n
    omega
  unfold subgroupCountBenchmark
  dsimp only
  conv_lhs => rw [← hp,coeff_profile_series]

private theorem p37_quadratic_le_card_binarySubspace (R : ℕ) :
    (2:ℝ)^((R:ℝ)^2/4-1/4) ≤
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := by
  let j := R/2
  have hj : j ≤ R := Nat.div_le_self ..
  have he : (R:ℝ)^2/4-1/4 ≤ (((R-j)*j:ℕ):ℝ) := by
    have h : R = 2*j ∨ R = 2*j+1 := by dsimp [j]; omega
    rw [Nat.cast_mul,Nat.cast_sub hj]
    rcases h with h | h <;> push_cast [h] <;> ring_nf <;> norm_num
  calc
    _ ≤ (2:ℝ)^((((R-j)*j:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ ≤ (binaryRankCount R j : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast pow_le_binaryRankCount R j hj
    _ ≤ _ := by exact_mod_cast (Finite.card_subtype_le _)

theorem benchmark_pointing_le_of_half_difference (b w k : ℕ) (hk : b/2+k ≤ (b+w)/2) :
    ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
      (4*(2:ℝ)^(((k:ℝ)+1)/4)) *
        (2*(((b+w:ℕ):ℝ)+1))^(w+2) * (2:ℝ)^(-((k:ℝ)/4)*b) := by
  let n := b+w
  let r := b/2
  let R := n/2
  let G (s : ℕ) : ℝ := Nat.card (Submodule (ZMod 2) (Fin s → ZMod 2))
  let A (m s : ℕ) : ℝ := ∑ p ∈ profileFiber s (decide (m %2=1)), profileWeight p
  let t : ℝ := 2*((n:ℝ)+1)
  let θ : ℝ := ((k:ℝ)+1)/4-((k:ℝ)/4)*b
  have hrR : r ≤ R := by dsimp [r,R,n]; omega
  have hd : R-r ≤ w := by dsimp [r,R,n]; omega
  have hRn : R ≤ n := Nat.div_le_self ..
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbR : b ≤ 2*r+1 := by dsimp [r]; omega
  have hkR : r+k ≤ R := hk
  have hθ : (r:ℝ)^2/4 ≤ θ + ((R:ℝ)^2/4-1/4) := by
    have hbR' : (b:ℝ) ≤ 2*r+1 := by exact_mod_cast hbR
    have hkR' : (r:ℝ)+(k:ℝ) ≤ R := by exact_mod_cast hkR
    have hs := pow_le_pow_left₀ (by positivity) hkR' 2
    have hb' := mul_le_mul_of_nonneg_left hbR' (Nat.cast_nonneg (α := ℝ) k)
    dsimp only [θ]
    nlinarith only [hs,hb',sq_nonneg (k:ℝ)]
  have hG : G r ≤ (4*((n:ℝ)+1))*(2:ℝ)^θ*G R := by
    calc
      _ ≤ (4*((r:ℝ)+1))*(2:ℝ)^((r:ℝ)^2/4) := card_binarySubspace_le_quadratic r
      _ ≤ (4*((n:ℝ)+1))*(2:ℝ)^(θ+((R:ℝ)^2/4-1/4)) := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ) (by positivity) (by positivity)
        gcongr
        exact hrR.trans hRn
      _ = (4*((n:ℝ)+1))*(2:ℝ)^θ*(2:ℝ)^((R:ℝ)^2/4-1/4) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (p37_quadratic_le_card_binarySubspace R) (by positivity)
  have hA : A b r ≤ (2*t^(w+1))*A n R := by
    have h := profileWeight_sum_le_shifted r (R-r) (decide (b %2=1)) (decide (n %2=1))
    rw [Nat.add_sub_of_le hrR] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (profileWeight_sum_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_left₀ (by positivity)
      (by dsimp [t]; linarith [show (R:ℝ) ≤ n by exact_mod_cast hRn]) _).trans
      (pow_le_pow_right₀ ht (Nat.succ_le_succ hd))
  have hdesc : (n.descFactorial w:ℝ) = (n.factorial:ℝ)/b.factorial := by
    apply (eq_div_iff (by positivity)).mpr
    have he := Nat.factorial_mul_descFactorial (n := n) (k := w) (by dsimp [n]; omega)
    have hnb : n-w = b := by dsimp [n]; omega
    rw [hnb,mul_comm] at he
    exact_mod_cast he
  have hApos : 0 < A n R := profileWeight_sum_pos _ _
  have hGpos : 0 < G R := by dsimp [G]; exact_mod_cast Nat.card_pos
  have hB : subgroupCountBenchmark b = (b.factorial:ℝ)*G r*A b r :=
    p37_benchmark_eq_profileWeight_sum b
  have hN : subgroupCountBenchmark n = (n.factorial:ℝ)*G R*A n R :=
    p37_benchmark_eq_profileWeight_sum n
  have hNpos : 0 < subgroupCountBenchmark n := by rw [hN]; positivity
  have hweight := mul_le_mul hG hA (profileWeight_sum_pos _ _).le
    (by positivity : 0 ≤ (4*((n:ℝ)+1))*(2:ℝ)^θ*G R)
  change (n.descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark n ≤ _
  apply (div_le_iff₀ hNpos).mpr
  rw [hdesc,hB,hN]
  calc
    _ = (n.factorial:ℝ)*(G r*A b r) := by field_simp
    _ ≤ (n.factorial:ℝ)*(((4*((n:ℝ)+1))*(2:ℝ)^θ*G R)*((2*t^(w+1))*A n R)) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by
      rw [show (2:ℝ)^θ = (2:ℝ)^((((k:ℝ)+1)/4))* (2:ℝ)^(-((k:ℝ)/4)*b) by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        dsimp [θ]
        ring]
      rw [show t^(w+2) = t^(w+1)*t from pow_succ ..]
      dsimp only [t,n]
      ring

theorem benchmark_pointing_le (b w : ℕ) :
    ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b / subgroupCountBenchmark (b+w) ≤
      (4*(2:ℝ)^((((w/2:ℕ):ℝ)+1)/4)) *
        (2*(((b+w:ℕ):ℝ)+1))^(w+2) * (2:ℝ)^(-(((w/2:ℕ):ℝ)/4)*b) :=
  benchmark_pointing_le_of_half_difference b w (w/2) (by omega)

end Erdos1162
end M37

section M48
namespace Erdos1162

variable (M : (i : Fin 6) → BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i)) {R : ℕ} {ε : Bool}

noncomputable def realizeProfileConfiguration (c : LabelledConfiguration R ε) :
    Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))) :=
  realizeBlockLift (fun i : ProfileBlock ε c.1.val => (M i.1).group)
    (profilePointLabel c.1 c.2.1) (fun i => (M i.1).quotient)
    (configurationQuotientSubgroup c.1 c.2.2)

theorem card_realizeProfileConfiguration (c : LabelledConfiguration R ε) :
    Nat.card (realizeProfileConfiguration M c) =
      2 ^ (Module.finrank (ZMod 2) c.2.2 + c.1.val.1.1.1.1 + c.1.val.1.2) *
        3 ^ c.1.val.2.toNat :=
  card_configurationBlockLift M c.1 (profilePointLabel c.1 c.2.1) c.2.2

theorem mem_orbit_realizeProfileConfiguration_iff (c : LabelledConfiguration R ε)
    (hc : ConfigurationFull c) (x y : Fin (2 * R + ε.toNat)) :
    y ∈ MulAction.orbit (realizeProfileConfiguration M c) x ↔
      ((profilePointLabel c.1 c.2.1).symm x).1 = ((profilePointLabel c.1 c.2.1).symm y).1 :=
  mem_orbit_realizeBlockLift_iff _ _ _ (fun i => (M i.1).quotient_surjective) _
    (fun i => (configurationQuotientSubgroup_full_iff c.1 c.2.2 i).mpr (hc i))
    (fun i => (M i.1).transitive) x y

theorem blockProjection_realizeProfileConfiguration (c : LabelledConfiguration R ε)
    (hc : ConfigurationFull c) (i : ProfileBlock ε c.1.val) :
    canonicalBlockProjection (profilePointLabel c.1 c.2.1) (realizeProfileConfiguration M c) i = (M i.1).group :=
  blockProjection_realizeBlockLift _ _ _ (fun j => (M j.1).quotient_surjective) _ i
    ((configurationQuotientSubgroup_full_iff c.1 c.2.2 i).mpr (hc i))

end Erdos1162
end M48

section M64
namespace Erdos1162

noncomputable def profileBlock : (i : Fin 6) →
    BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
      (profileOrbitKernelCard i) (profileOrbitNormalizer i)
  | 0 => ⟨dihedralBlock, dihedralBlockQuotient, dihedralBlockQuotient_surjective,
      dihedralBlockQuotient_card_ker, dihedralBlock_transitive, dihedralBlock_normalizer⟩
  | 1 => ⟨kleinBlock, kleinBlockQuotient, kleinBlockQuotient_surjective,
      card_ker_kleinBlockQuotient, kleinBlock_transitive, normalizer_kleinBlock⟩
  | 2 => ⟨symmetricBlock 2, symmetricBlockSign 2, symmetricBlockSign_surjective 2,
      cyclicBlockSign_card_ker, symmetricBlock_transitive 2, symmetricBlock_normalizer 2⟩
  | 3 => ⟨ExtraspecialBlock.finBlock, ExtraspecialBlock.finQuotient,
      ExtraspecialBlock.finQuotient_surjective, ExtraspecialBlock.card_finQuotient_ker,
      ExtraspecialBlock.finBlock_transitive, ExtraspecialBlock.normalizer_finBlock⟩
  | 4 => ⟨symmetricBlock 3, symmetricBlockSign 3, symmetricBlockSign_surjective 3,
      threeBlockSign_card_ker, symmetricBlock_transitive 3, symmetricBlock_normalizer 3⟩
  | 5 => ⟨symmetricBlock 1, fixedBlockQuotient, fixedBlockQuotient_surjective,
      fixedBlockQuotient_card_ker, symmetricBlock_transitive 1, symmetricBlock_normalizer 1⟩

end Erdos1162
end M64

section M97
open Equiv

namespace Erdos1162

local instance finiteJointCharacterMonoidHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private theorem card_hom_le_card_restriction_mul {G T : Type} [Group G] [Finite G]
    [Group T] [Finite T] (F : Subgroup G) :
    Nat.card (G →* T) ≤ Nat.card (F →* T) * Nat.card T ^ F.index := by
  classical
  let f (χ : G →* T) : (F →* T) × ((G ⧸ F) → T) :=
    (χ.comp F.subtype,fun c => χ (Quotient.out c))
  have hf : Function.Injective f := by
    intro χ ψ he
    ext g
    let c : G ⧸ F := Quotient.mk _ g
    have h := Quotient.exact (Quotient.out_eq c)
    let a : F := ⟨(Quotient.out c)⁻¹*g,QuotientGroup.leftRel_apply.mp h⟩
    have ha : Quotient.out c * a.val = g := by simp [a]
    calc
      χ g = χ (Quotient.out c) * χ a.val := by rw [← map_mul,ha]
      _ = ψ (Quotient.out c) * ψ a.val := congrArg₂ (· * ·)
        (congrFun (congrArg Prod.snd he) c) (DFunLike.congr_fun (congrArg Prod.fst he) a)
      _ = ψ g := by rw [← map_mul,ha]
  simpa only [Nat.card_prod,Nat.card_fun,Subgroup.index] using Nat.card_le_card_of_injective f hf

theorem card_hom_le_card_relative_restriction_mul {G T : Type} [Group G] [Finite G]
    [Group T] [Finite T] {F K : Subgroup G} (hle : F ≤ K) :
    Nat.card (K →* T) ≤ Nat.card (F →* T) * Nat.card T ^ F.relIndex K := by
  simpa only [Subgroup.relIndex,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).monoidHomCongrLeftEquiv]
    using card_hom_le_card_restriction_mul (F.subgroupOf K) (T := T)

theorem card_hom_to_cyclic_le {A T : Type} [CommGroup A] [Finite A]
    [Group T] [Finite T] [IsCyclic T] : Nat.card (A →* T) ≤ Nat.card A := by
  let : NeZero (Nat.card T) := ⟨Nat.card_pos.ne'⟩
  let e : T ≃* Multiplicative (ZMod (Nat.card T)) :=
    mulEquivOfCyclicCardEq (by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  let χ : Multiplicative (ZMod (Nat.card T)) →* ℂ :=
    (ZMod.stdAddChar (N := Nat.card T)).toMonoidHom
  let f (g : A →* T) : AddChar (Additive A) ℂ :=
    AddChar.toMonoidHomEquiv.symm (χ.comp (e.toMonoidHom.comp g))
  have hi : Function.Injective f := by
    intro g h he
    ext a
    apply e.injective
    apply Multiplicative.toAdd.injective
    apply ZMod.injective_stdAddChar
    exact DFunLike.congr_fun (AddChar.toMonoidHomEquiv.symm.injective he) (Multiplicative.ofAdd (Additive.ofMul a))
  apply (Nat.card_le_card_of_injective f hi).trans
  let : Fintype (Additive A) := Fintype.ofFinite _
  rw [Nat.card_congr (Additive.ofMul : A ≃ Additive A)]
  simpa only [Nat.card_eq_fintype_card] using AddChar.card_addChar_le (Additive A) ℂ

theorem joint_exterior_character_count_cube_le {b : ℕ} (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod 2)) * Nat.card (F →* Multiplicative (ZMod 3)))^3 ≤ 3^b := by
  let T := Multiplicative (ZMod 2) × Multiplicative (ZMod 3)
  let : IsCyclic T := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,
      Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    decide⟩
  let f : (F →* Multiplicative (ZMod 2)) × (F →* Multiplicative (ZMod 3)) → (F →* T) :=
    fun χ => χ.1.prod χ.2
  have hf : Function.Injective f := by
    intro χ ψ he
    exact Prod.ext
      (MonoidHom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun he x))
      (MonoidHom.ext fun x => congrArg Prod.snd (DFunLike.congr_fun he x))
  have hcount := (Nat.card_le_card_of_injective f hf).trans
    ((Nat.card_congr (Group.Abelianization.lift : (F →* T) ≃ (Group.Abelianization F →* T))).le.trans card_hom_to_cyclic_le)
  rw [Nat.card_prod] at hcount
  exact (Nat.pow_le_pow_left hcount 3).trans (by
    simpa only [Nat.card_fin] using
      card_abelianization_pow_three_le_three_pow (G := F) (Y := Fin b))

theorem exists_bounded_index_joint_character_budget {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ M₂ M₃ A₂ A₃ : ℕ,
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) ∧
      M₂ ≤ 2^d*A₂ ∧ M₃ ≤ 3^d*A₃ ∧ 0 < A₂ ∧ 0 < A₃ ∧ (A₂*A₃)^3 ≤ 3^b := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let j : P := ⟨J,le_rfl,by simpa using hd⟩
  have hne : (Finset.univ : Finset P).Nonempty := ⟨j,Finset.mem_univ j⟩
  let chars (p : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod p))
  obtain ⟨F₂,_,h₂⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 2 F.val) hne
  obtain ⟨F₃,_,h₃⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 3 F.val) hne
  let F := F₂.val ⊓ F₃.val
  have hi₂ : F.relIndex F₂.val ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right F₂.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans F₃.property.2
  have hi₃ : F.relIndex F₃.val ≤ d := by
    rw [Subgroup.inf_relIndex_right]
    exact (Subgroup.relIndex_le_of_le_right F₃.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans F₂.property.2
  have cap (p : ℕ) (hp : 0 < p) (S : P) (hle : F ≤ S.val)
      (hi : F.relIndex S.val ≤ d) : chars p S.val ≤ p^d*chars p F := by
    let : NeZero p := ⟨hp.ne'⟩
    apply (card_hom_le_card_relative_restriction_mul (T := Multiplicative (ZMod p)) hle).trans
    simp only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    rw [mul_comm (p^d)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hi)
  refine ⟨chars 2 F₂.val,chars 3 F₃.val,chars 2 F,chars 3 F,
    ?_,cap 2 (by decide) F₂ inf_le_left hi₂,cap 3 (by decide) F₃ inf_le_right hi₃,
    Nat.card_pos,Nat.card_pos,joint_exterior_character_count_cube_le F⟩
  intro K hle hindex
  let k : P := ⟨K,hle,hindex⟩
  exact ⟨h₂ k (Finset.mem_univ k),h₃ k (Finset.mem_univ k)⟩

theorem natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le {a b : ℕ} (h : a^3 ≤ 3^b) :
    (a : ℝ) ≤ (2 : ℝ)^((8/15 : ℝ)*b) := by
  have hnat : a^15 ≤ 2^(8*b) :=
    calc
      a^15 = (a^3)^5 := by rw [← pow_mul]
      _ ≤ (3^b)^5 := Nat.pow_le_pow_left h 5
      _ = 243^b := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      _ ≤ 256^b := Nat.pow_le_pow_left (by norm_num) b
      _ = 2^(8*b) := by rw [pow_mul]; norm_num
  have hpow : ((2 : ℝ)^((8/15 : ℝ)*b))^15 = (2 : ℝ)^(8*b) := by
    rw [← Real.rpow_natCast _ 15,← Real.rpow_mul (by norm_num),← Real.rpow_natCast _ (8*b)]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by norm_num : 15 ≠ 0)).mp ?_
  rw [hpow]
  exact_mod_cast hnat

end Erdos1162
end M97

section M105
namespace Erdos1162

open OrbitFibre

private theorem lift_kernel_conjugate {G U Q : Type} [Group G] [Group U] [Group Q]
    {J : Subgroup G} (π : U →* Q) {hπ : Function.Surjective π}
    {S : OrbitFibre J U} {T : OrbitFibre J Q} (he : quotientImage π hπ S = T)
    (z : G × U) (hz : z ∈ S.val) (a : G × π.ker) (ha : a ∈ (restrictKernel π S he).val) :
    ∃ a' ∈ (restrictKernel π S he).val,
      ((MonoidHom.id G).prodMap π.ker.subtype) a' =
        z * (((MonoidHom.id G).prodMap π.ker.subtype) a) * z⁻¹ := by
  let t := z*(a.1,a.2.val)*z⁻¹
  have ht : π t.2 = 1 := by
    change π (z.2*a.2.val*z.2⁻¹) = 1
    simp [show π a.2.val = 1 from a.2.property]
  exact ⟨(t.1,⟨t.2,ht⟩),S.val.mul_mem (S.val.mul_mem hz ha) (S.val.inv_mem hz),rfl⟩

theorem restrictKernel_injective_of_centerless_quotients
    {G U Q : Type} [Group G] [Group U] [Group Q]
    {J : Subgroup G} (π : U →* Q) (hπ : Function.Surjective π)
    (hcenter : ∀ (N : Subgroup π.ker) [N.Normal], IsCenterless (π.ker ⧸ N))
    (T : OrbitFibre J Q) :
    Function.Injective (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
      restrictKernel π x.val x.property) := by
  intro X Y he
  have eqSub {S S' : OrbitFibre J U} (hS : quotientImage π hπ S = T)
      (hS' : quotientImage π hπ S' = T)
      (hr : restrictKernel π S hS = restrictKernel π S' hS') : S.val ≤ S'.val := by
    let K := π.ker
    let R := restrictKernel π S hS
    let N := R.val.goursatSnd
    have hrange : Function.Surjective (Prod.snd ∘ R.val.subtype) := by
      intro y
      have hy : y ∈ R.val.map (MonoidHom.snd ..) := by rw [R.property.2]; exact Subgroup.mem_top _
      obtain ⟨a,ha,heq⟩ := hy
      exact ⟨⟨a,ha⟩,heq⟩
    let : N.Normal := Subgroup.normal_goursatSnd hrange
    let p := QuotientGroup.mk' N
    let j := (MonoidHom.id G).prodMap π.ker.subtype
    intro z hz
    have hpz : ((MonoidHom.id G).prodMap π) z ∈
        S'.val.map ((MonoidHom.id G).prodMap π) := by
      have hm := congrArg Subtype.val (hS.trans hS'.symm)
      change S.val.map ((MonoidHom.id G).prodMap π) = S'.val.map ((MonoidHom.id G).prodMap π) at hm
      rw [← hm]
      exact ⟨z,hz,rfl⟩
    obtain ⟨z',hz',heq⟩ := hpz
    have hleft : z'.1 = z.1 := congrArg (fun a : G × Q => a.1) heq
    have hright : π z'.2 = π z.2 := congrArg Prod.snd heq
    let k : K := ⟨z.2*z'.2⁻¹,by change π (z.2*z'.2⁻¹) = 1; simp [hright]⟩
    have hd : z*z'⁻¹ = (1,k.val) := by
      apply Prod.ext
      · change z.1*z'.1⁻¹ = 1
        simp [hleft]
      · rfl
    have hconj (a : G × K) (ha : a ∈ R.val) :
        ∃ a' ∈ R.val, j a' = (1,k.val)*j a*(1,k.val)⁻¹ := by
      have ha' : a ∈ (restrictKernel π S' hS').val := by rwa [← hr]
      obtain ⟨c,hc,hcj⟩ := lift_kernel_conjugate π hS' z'⁻¹ (S'.val.inv_mem hz') a ha'
      have hc' : c ∈ R.val := by
        change c ∈ (restrictKernel π S hS).val
        rwa [hr]
      obtain ⟨d,hdmem,hdj⟩ := lift_kernel_conjugate π hS z hz c hc'
      refine ⟨d,hdmem,?_⟩
      rw [← hd]
      calc
        _ = z*j c*z⁻¹ := hdj
        _ = z*(z'⁻¹*j a*(z'⁻¹)⁻¹)*z⁻¹ := by rw [hcj]
        _ = _ := by group
    have hcentral : ∀ v : K ⧸ N, p k*v = v*p k := by
      intro q
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨⟨⟨g,v⟩,hgv⟩,hy⟩ := hrange y
      change v = y at hy
      subst y
      obtain ⟨a,ha,he⟩ := hconj (g,v) hgv
      have he' : a = (g,k*v*k⁻¹) := by
        apply Prod.ext
        · simpa [j] using congrArg Prod.fst he
        · apply Subtype.ext
          exact congrArg Prod.snd he
      have hcomm : k*v*(v*k)⁻¹ ∈ N := by
        apply Subgroup.mem_goursatSnd.mpr
        have hm := R.val.mul_mem ha (R.val.inv_mem hgv)
        rw [he'] at hm
        have hp : (g,k*v*k⁻¹)*(g,v)⁻¹ = ((1:G),k*v*(v*k)⁻¹) := by
          apply Prod.ext
          · change g*g⁻¹ = 1
            simp
          · change k*v*k⁻¹*v⁻¹ = k*v*(v*k)⁻¹
            group
        exact hp ▸ hm
      have hq : p (k*v*(v*k)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
      simpa only [map_mul,map_inv,mul_inv_eq_one] using hq
    have hk : k ∈ N := (QuotientGroup.eq_one_iff _).mp (isCenterless_iff.mp (hcenter N) (p k) hcentral)
    have hk' : (1,k) ∈ (restrictKernel π S' hS').val := by
      rw [← hr]
      exact Subgroup.mem_goursatSnd.mp hk
    have hpair : (1,k.val) ∈ S'.val := hk'
    rw [← hd] at hpair
    simpa only [inv_mul_cancel_right] using S'.val.mul_mem hpair hz'
  exact Subtype.ext (Subtype.ext (le_antisymm (eqSub X.property Y.property he)
    (eqSub Y.property X.property he.symm)))

theorem orbitQuotientMap_le_centerless_kernel
    {G U Q : Type} [Group G] [Group U] [Group Q] [Finite G] [Finite U] [Finite Q]
    (J : Subgroup G) (π : U →* Q) (hπ : Function.Surjective π)
    (hcenter : ∀ (N : Subgroup π.ker) [N.Normal], IsCenterless (π.ker ⧸ N))
    (B : ℕ) (hB : ∀ F : Subgroup G, F ≤ J → Nat.card (OrbitQuotientMap F π.ker) ≤ B) :
    Nat.card (OrbitQuotientMap J U) ≤ B * Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have bound (T : OrbitFibre J Q) : Nat.card (OrbitFibre T.exteriorKernel π.ker) ≤ B := by
    rw [← card_orbitQuotientMap_eq_fibre]
    apply hB
    intro g hg
    rw [← T.property.1]
    exact ⟨(g,1),hg,rfl⟩
  have hf (T : OrbitFibre J Q) : Nat.card {S : OrbitFibre J U // f S = T} ≤ B :=
    (Nat.card_le_card_of_injective _ (restrictKernel_injective_of_centerless_quotients π hπ hcenter T)).trans
      (bound T)
  exact (Finset.sum_le_sum (fun T _ => hf T)).trans_eq (by
    simp [← Nat.card_eq_fintype_card,mul_comm])

end Erdos1162
end M105

section M109
open Equiv

namespace Erdos1162.OrbitFibre

variable {G K C : Type} [Group G] [Group K] [Group C] {F : Subgroup G}

private abbrev axis (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) := R.val.comap (MonoidHom.inr G K)

private theorem hasEntry (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (x : F) : ∃ k : K, (x.val,k) ∈ R.val := by
  have hx : x.val ∈ R.val.map (MonoidHom.fst ..) := by rw [R.property]; exact x.property
  obtain ⟨⟨_,k⟩,hk,he⟩ := hx
  exact ⟨k,he ▸ hk⟩

private theorem equal_character (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (χ : K →* C) (hχ : axis R ≤ χ.ker)
    {x : G} {a b : K} (ha : (x,a) ∈ R.val) (hb : (x,b) ∈ R.val) : χ a = χ b := by
  have h : a*b⁻¹ ∈ axis R := by
    change ((1:G),a*b⁻¹) ∈ R.val
    have hd : (x*x⁻¹,a*b⁻¹) ∈ R.val := R.val.mul_mem ha (R.val.inv_mem hb)
    simpa only [mul_inv_cancel] using hd
  exact mul_inv_eq_one.mp (by simpa only [MonoidHom.mem_ker,map_mul,map_inv] using hχ h)

private noncomputable def character (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (χ : K →* C) (hχ : axis R ≤ χ.ker) : F →* C where
  toFun x := χ (hasEntry R x).choose
  map_one' := (equal_character R χ hχ (hasEntry R 1).choose_spec R.val.one_mem).trans χ.map_one
  map_mul' x y := (equal_character R χ hχ (hasEntry R (x*y)).choose_spec
    (R.val.mul_mem (hasEntry R x).choose_spec (hasEntry R y).choose_spec)).trans (χ.map_mul ..)

private theorem character_entry (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (χ : K →* C) (hχ : axis R ≤ χ.ker)
    (x : F) (k : K) (h : (x.val,k) ∈ R.val) : character R χ hχ x = χ k :=
  equal_character R χ hχ (hasEntry R x).choose_spec h

variable {U Q : Type} [Group U] [Group Q] (π : U →* Q)

abbrev InvariantKernelSubgroups :=
  {I : Subgroup π.ker // ∀ (u : U) (a : π.ker), a ∈ I → MulAut.conjNormal u a ∈ I}

private theorem conjugate_eq [IsMulCommutative π.ker] {u v : U} (he : π u = π v) (k : π.ker) :
    MulAut.conjNormal u k = MulAut.conjNormal v k := by
  let a : π.ker := ⟨v⁻¹*u,by change π _ = 1; simp [he]⟩
  have ha : v*a.val = u := by simp [a]
  have hcomm : a.val*k.val = k.val*a.val := congrArg Subtype.val (IsMulCommutative.is_comm.comm a k)
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply,← ha,mul_inv_rev]
  calc
    _ = v*(a.val*k.val)*a.val⁻¹*v⁻¹ := by group
    _ = v*k.val*v⁻¹ := by rw [hcomm]; group

private theorem conjugate_entry [IsMulCommutative π.ker] {J : Subgroup G}
    {T : OrbitFibre J Q} (S : FibreAbove π T)
    {g x : G} {u : U} (hg : (g,π u) ∈ T.val) {k : π.ker}
    (hx : (x,k) ∈ (kernelRestriction π S).val) :
    (g*x*g⁻¹,MulAut.conjNormal u k) ∈ (kernelRestriction π S).val := by
  rw [← S.property] at hg
  obtain ⟨⟨y,v⟩,hy,hyv⟩ := hg
  have h₁ : y = g := congrArg Prod.fst hyv
  have h₂ : π v = π u := congrArg Prod.snd hyv
  subst y
  rw [← conjugate_eq π h₂ k]
  exact S.val.mul_mem (S.val.mul_mem hy hx) (S.val.inv_mem hy)

private theorem axis_invariant [IsMulCommutative π.ker] {J : Subgroup G}
    {T : OrbitFibre J Q} (S : FibreAbove π T)
    (u : U) (k : π.ker) (hk : k ∈ axis (kernelRestriction π S)) :
    MulAut.conjNormal u k ∈ axis (kernelRestriction π S) := by
  have hu : π u ∈ T.val.map (MonoidHom.snd ..) := by rw [T.property.2]; exact Subgroup.mem_top _
  obtain ⟨⟨g,q⟩,h,hq⟩ := hu
  change q = π u at hq
  subst q
  have hc := conjugate_entry π S (u := u) h hk
  change ((1:G),MulAut.conjNormal u k) ∈ (kernelRestriction π S).val
  simpa only [mul_one,mul_inv_cancel] using hc

def SeparatesKernelQuotients (C : Type) [Group C] (t : ℕ) : Prop :=
  ∀ I : InvariantKernelSubgroups π, ∃ χ : Fin t → (π.ker →* C),
    (∀ j, I.val ≤ (χ j).ker) ∧
    ∀ k : π.ker, (∀ (u : U) (j : Fin t), χ j (MulAut.conjNormal u k) = 1) → k ∈ I.val

theorem card_invariants_le_characters [Finite U] [Finite C] (t : ℕ)
    (hsep : SeparatesKernelQuotients π C t) :
    Nat.card (InvariantKernelSubgroups π) ≤ Nat.card (π.ker →* C)^t := by
  choose χ hkill hsep using hsep
  have hi : Function.Injective χ := by
    intro I J he
    have incl (I J : InvariantKernelSubgroups π) (he : χ I = χ J) : I.val ≤ J.val := by
      intro k hk
      apply hsep
      intro u j
      rw [← he]
      exact hkill I j (I.property u k hk)
    exact Subtype.ext (le_antisymm (incl I J he) (incl J I he.symm))
  let : Finite (π.ker →* C) := Finite.of_injective
    (fun f : π.ker →* C => (f : π.ker → C)) DFunLike.coe_injective
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective χ hi

theorem card_invariants_le_two (hmin : ∀ I : InvariantKernelSubgroups π, I.val = ⊥ ∨ I.val = ⊤) :
    Nat.card (InvariantKernelSubgroups π) ≤ 2 := by
  classical
  let f (I : InvariantKernelSubgroups π) : Bool := decide (I.val = ⊤)
  have hi : Function.Injective f := by
    intro I J h
    by_cases ht : I.val = ⊤
    · have hJ : J.val = ⊤ := of_decide_eq_true (h.symm.trans (decide_eq_true ht))
      exact Subtype.ext (ht.trans hJ.symm)
    · have hJ : J.val ≠ ⊤ := fun hJ => ht (of_decide_eq_true (h.trans (decide_eq_true hJ)))
      exact Subtype.ext (((hmin I).resolve_right ht).trans ((hmin J).resolve_right hJ).symm)
  simpa using Nat.card_le_card_of_injective f hi

theorem separates_of_minimal (hmin : ∀ I : InvariantKernelSubgroups π, I.val = ⊥ ∨ I.val = ⊤)
    (χ : π.ker →* C) (hχ : χ ≠ 1) : SeparatesKernelQuotients π C 1 := by
  let K : Subgroup π.ker :=
    { carrier := {k | ∀ u : U, χ (MulAut.conjNormal u k) = 1}
      one_mem' := fun u => by simp
      mul_mem' := fun ha hb u => by simp only [map_mul,ha u,hb u,mul_one]
      inv_mem' := fun ha u => by simp only [map_inv,ha u,inv_one] }
  have inv (u : U) (k : π.ker) (hk : k ∈ K) : MulAut.conjNormal u k ∈ K := by
    intro v
    simpa only [map_mul,MulAut.mul_apply] using hk (v*u)
  have proper : K ≠ ⊤ := by
    intro he
    apply hχ
    ext k
    have hk : k ∈ K := he ▸ Subgroup.mem_top k
    simpa using hk 1
  have hK : K = ⊥ := (hmin ⟨K,inv⟩).resolve_right proper
  intro I
  rcases hmin I with hI | hI
  · refine ⟨fun _ => χ, fun _ => hI ▸ bot_le, fun k h => ?_⟩
    rw [hI,← hK]
    exact fun u => h u 0
  · exact ⟨fun _ => 1, fun _ _ _ => rfl, fun k _ => hI ▸ Subgroup.mem_top k⟩

theorem card_partial_restrictions_le_characters [Finite G] [Finite U] [Finite Q] [Finite C]
    [IsMulCommutative π.ker] {J : Subgroup G} (T : OrbitFibre J Q)
    (t : ℕ) (hχ : SeparatesKernelQuotients π C t) :
    Nat.card (Set.range (kernelRestriction (T := T) π)) ≤ Nat.card (InvariantKernelSubgroups π) *
        Nat.card (T.exteriorKernel →* C)^t := by
  classical
  let r := kernelRestriction (T := T) π
  let I (R : Set.range r) : InvariantKernelSubgroups π := ⟨axis R.val,by
    obtain ⟨S,hS⟩ := R.property
    rw [← hS]
    exact axis_invariant π S⟩
  choose χ hkill hsep using hχ
  let enc (R : Set.range r) := (I R, fun j => character R.val (χ (I R) j) (hkill (I R) j))
  have hi : Function.Injective enc := by
    intro R S h
    have hI : I R = I S := congrArg Prod.fst h
    have htest := congrArg Prod.snd h
    have incl (R S : Set.range r) (hI : I R = I S)
        (htest : (enc R).2 = (enc S).2) : R.val.val ≤ S.val.val := by
      intro ⟨x,k⟩ hk
      obtain ⟨r',hr⟩ := R.property
      obtain ⟨s',hs⟩ := S.property
      have hx : x ∈ T.exteriorKernel := R.val.property ▸ ⟨(x,k),hk,rfl⟩
      obtain ⟨l,hl⟩ := hasEntry S.val ⟨x,hx⟩
      have hd : k*l⁻¹ ∈ (I S).val := by
        apply hsep
        intro u j
        have hu : π u ∈ T.val.map (MonoidHom.snd ..) := by rw [T.property.2]; exact Subgroup.mem_top _
        obtain ⟨⟨g,v⟩,hg,hev⟩ := hu
        change v = π u at hev
        subst v
        have hr' : (g*x*g⁻¹,MulAut.conjNormal u k) ∈ R.val.val := by
          rw [← hr] at hk ⊢
          exact conjugate_entry π r' hg hk
        have hs' : (g*x*g⁻¹,MulAut.conjNormal u l) ∈ S.val.val := by
          rw [← hs] at hl ⊢
          exact conjugate_entry π s' hg hl
        let y : T.exteriorKernel := ⟨g*x*g⁻¹,R.val.property ▸ ⟨_,hr',rfl⟩⟩
        have hR := character_entry R.val _ (hkill (I R) j) y _ hr'
        have hS := character_entry S.val _ (hkill (I S) j) y _ hs'
        have hj := congrArg (fun f : Fin t → (T.exteriorKernel →* C) => f j y) htest
        change character R.val _ (hkill (I R) j) y = character S.val _ (hkill (I S) j) y at hj
        have same := hR.symm.trans (hj.trans hS)
        rw [hI] at same
        simp only [map_mul,map_inv,same,mul_inv_cancel]
      have hd' : ((1:G),k*l⁻¹) ∈ S.val.val := hd
      have hm : ((1:G)*x,k*l⁻¹*l) ∈ S.val.val := S.val.val.mul_mem hd' hl
      simpa only [one_mul,inv_mul_cancel_right] using hm
    exact Subtype.ext (Subtype.ext (le_antisymm (incl R S hI htest) (incl S R hI.symm htest.symm)))
  let : Finite (T.exteriorKernel →* C) := Finite.of_injective
    (fun f : T.exteriorKernel →* C => (f : T.exteriorKernel → C)) DFunLike.coe_injective
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective enc hi

theorem card_restrictions_le_characters [Finite G] [Finite U] [Finite Q] [Finite C]
    [IsMulCommutative π.ker] {J : Subgroup G} (hπ : Function.Surjective π) (T : OrbitFibre J Q)
    (t : ℕ) (hχ : SeparatesKernelQuotients π C t) :
    Nat.card (Set.range (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
      restrictKernel π x.val x.property)) ≤ Nat.card (InvariantKernelSubgroups π) *
        Nat.card (T.exteriorKernel →* C)^t := by
  let f (R : Set.range (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
      restrictKernel π x.val x.property)) : Set.range (kernelRestriction (T := T) π) :=
    ⟨⟨R.val.val,R.val.property.1⟩,by
      obtain ⟨S,hS⟩ := R.property
      exact ⟨asFibreAbove π S,Subtype.ext
        (congrArg (fun R : OrbitFibre T.exteriorKernel π.ker => R.val) hS)⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : Set.range (kernelRestriction (T := T) π) => x.val.val) h))
  exact (Nat.card_le_card_of_injective f hf).trans
    (card_partial_restrictions_le_characters π T t hχ)

end Erdos1162.OrbitFibre
end M109

section M121
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

def intertwiningTranspose {k G V W : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ) : σ.dual.IntertwiningMap ρ.dual where
  toLinearMap := f.toLinearMap.dualMap
  isIntertwining' g := by
    ext l v
    change l (σ g⁻¹ (f v)) = l (f (ρ g⁻¹ v))
    rw [f.isIntertwining]

def elementaryCompressionCoindDualToKernelDual
    {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
      (elementaryCompressionStabilizerRep ρ φ hLocal i)).dual.IntertwiningMap
      (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual := by
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  exact intertwiningTranspose (elementaryCompressionToCoind ρ φ hLocal hKernel i)

theorem elementaryCompressionCoindDualToKernelDual_surjective
    {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) :
    Function.Surjective (elementaryCompressionCoindDualToKernelDual ρ φ hLocal hKernel i) := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  let f := elementaryCompressionToCoind ρ φ hLocal hKernel i
  have hf : Function.Injective f.toLinearMap :=
    elementaryCompressionToCoind_injective ρ φ hLocal hKernel hρ hTop i
  change Function.Surjective f.toLinearMap.dualMap
  exact LinearMap.dualMap_surjective_of_injective hf

theorem elementary_compression_dual_uniform_of_coinduced_dual
    {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) (n : ℕ)
    (hGen : letI := zmodModule hLocal
      SubrepresentationsGeneratedByAtMost
        (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
          (elementaryCompressionStabilizerRep ρ φ hLocal i)).dual n) :
    letI := zmodModule hKernel
    SubrepresentationsGeneratedByAtMost (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual n := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  exact hGen.of_surjective_intertwining (elementaryCompressionCoindDualToKernelDual ρ φ hLocal hKernel i)
    (elementaryCompressionCoindDualToKernelDual_surjective ρ φ hρ hTop hLocal hKernel i)

theorem elementary_compression_dual_uniform_of_induced_dual
    {A D D' Q I : Type} [Group A] [Finite A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    [MulAction.IsPretransitive Q I]
    (ρ : A →* WreathProduct D Q I) (φ : D →* D')
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right)
    [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (i : I) (n : ℕ)
    (hGen : letI := zmodModule hLocal
      SubrepresentationsGeneratedByAtMost
        (Representation.ind (compressionCoordinateStabilizer ρ i).subtype
          (elementaryCompressionStabilizerRep ρ φ hLocal i).dual) n) :
    letI := zmodModule hKernel
    SubrepresentationsGeneratedByAtMost (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual n := by
  let := zmodModule hLocal
  let H := compressionCoordinateStabilizer ρ i
  let σ := elementaryCompressionStabilizerRep ρ φ hLocal i
  exact elementary_compression_dual_uniform_of_coinduced_dual ρ φ hρ hTop hLocal hKernel i n
    (hGen.of_surjective_intertwining (inducedDualToCoinducedDual H σ) (inducedDualToCoinducedDual_surjective H σ))

end Erdos1162
end M121

section M133
open Equiv MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

theorem primitive_binary_affine_translation_dimension {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {d : ℕ} (hX : Nat.card X = 2^d) :
    ∃ hpow : ∀ y : N, y^2 = 1, letI := zmodModule hpow;
      Module.finrank (ZMod 2) (Additive N) = d := by
  obtain ⟨p,hp,hdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ y : N, y^p = 1 := fun y => Subtype.ext (by simpa using hpow y y.2)
  have hN : Nat.card N = 2^d :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hX
  rw [hN] at hdvd
  have h2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  subst p
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hpow,?_⟩
  let := zmodModule hpow
  have hdeg := primitive_affine_degree_eq_prime_pow_finrank hP x N hne hpow
  rw [hX] at hdeg
  exact Nat.pow_right_injective (by decide : 1 < 2) hdeg.symm

theorem primitive_affine_stabilizer_linear_chart {G X : Type} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    {p d : ℕ} [Fact p.Prime] (hpow : ∀ y : N, y^p = 1)
    (hdim : letI := zmodModule hpow; Module.finrank (ZMod p) (Additive N) = d) :
    ∃ f : stabilizer G x →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)), Function.Injective f := by
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  let c := (Module.finBasisOfFinrankEq (ZMod p) (Additive N) hdim).equivFun
  let A (u : MulAut N) : Additive N ≃ₗ[ZMod p] Additive N :=
    { u.toAdditive with
      map_smul' := fun r v => (u.toMonoidHom.toAdditive.toZModLinearMap p).map_smul r v }
  let B (u : MulAut N) : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    (c.symm.trans (A u)).trans c
  let f : MulAut N →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) :=
    { toFun := B
      map_one' := by
        apply LinearEquiv.ext
        intro v
        change c (c.symm v) = v
        exact c.apply_symm_apply v
      map_mul' := by
        intro u v
        apply LinearEquiv.ext
        intro z
        change c ((A u) ((A v) (c.symm z))) = c ((A u) (c.symm (c ((A v) (c.symm z)))))
        rw [c.symm_apply_apply] }
  have hf : Function.Injective f := by
    intro u v h
    apply MulEquiv.ext
    intro n
    have hn := DFunLike.congr_fun h (c (Additive.ofMul n))
    change c ((A u) (c.symm (c (Additive.ofMul n)))) = c ((A v) (c.symm (c (Additive.ofMul n)))) at hn
    rw [c.symm_apply_apply] at hn
    exact Additive.ofMul.injective (c.injective hn)
  exact ⟨f.comp (primitive_affine_complement_action x N),
    hf.comp (primitive_affine_complement_action_injective hP x N hne)⟩

theorem primitive_binary_affine_card_dvd_linear_order {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {d : ℕ} (hX : Nat.card X = 2^d) : Nat.card G ∣ 2^d * ∏ i : Fin d, (2^d - 2^(i:ℕ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hpow,hdim⟩ := primitive_binary_affine_translation_dimension hP x N hne hmin hX
  obtain ⟨f,hf⟩ := primitive_affine_stabilizer_linear_chart hP x N hne hpow hdim
  let e : Matrix.GeneralLinearGroup (Fin d) (ZMod 2) ≃* ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  have hdiv := Subgroup.card_dvd_of_injective (e.symm.toMonoidHom.comp f) (e.symm.injective.comp hf)
  have hlin : Nat.card (stabilizer G x) ∣ ∏ i : Fin d, (2^d - 2^(i:ℕ)) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 2) d,ZMod.card] at hdiv
    exact hdiv
  have hN : Nat.card N = 2^d :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hX
  have hG := (primitive_affine_isComplement_stabilizer hP x N hne).card_mul_card
  rw [hN] at hG
  rw [← hG]
  exact Nat.mul_dvd_mul_left _ hlin

theorem primitive_affine_thirty_two_card_dvd {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 32) : Nat.card G ∣ 2^15 * 3^2 * 5 * 7 * 31 := by
  have h := primitive_binary_affine_card_dvd_linear_order hP x N hne hmin (d := 5) hX
  norm_num [Fin.prod_univ_succ] at h ⊢
  exact h

theorem primitive_affine_sixty_four_card_dvd {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 64) : Nat.card G ∣ 2^21 * 3^4 * 5 * 7^2 * 31 := by
  have h := primitive_binary_affine_card_dvd_linear_order hP x N hne hmin (d := 6) hX
  norm_num [Fin.prod_univ_succ] at h ⊢
  exact h

end Erdos1162
end M133

section M144
open scoped commutatorElement

namespace Erdos1162.ExtraspecialBinaryModule

open TreeSylowEight

def carryGenerator (i : Fin 4) : Fin 128 := ![30,41,48,80] i

theorem carryGenerator_involution (i : Fin 4) (x : Fin 8) :
    bitAction (carryGenerator i) (bitAction (carryGenerator i) x) = x := by
  revert i x
  decide +kernel

theorem carryGenerator_square (i : Fin 4) : (action (word (carryGenerator i)))^2 = 1 := by
  apply Equiv.ext
  intro x
  rw [pow_two,Equiv.Perm.mul_apply,action_word_eq_bitAction,action_word_eq_bitAction,
    carryGenerator_involution]
  rfl

inductive CarryDerived where
  | comm (i j : Fin 4)
  | inv (u : CarryDerived)
  | mul (u v : CarryDerived)
  | conj (i : Fin 4) (u : CarryDerived)

def inverseLetters (l : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  l.reverse.map fun (i,s) => (i,!s)

def CarryDerived.letters : CarryDerived → List (Fin 4 × Bool)
  | .comm i j => [(i,true),(j,true),(i,false),(j,false)]
  | .inv u => inverseLetters u.letters
  | .mul u v => u.letters ++ v.letters
  | .conj i u => (i,true) :: u.letters ++ [(i,false)]

def extraspecialRelator : Fin 11 → CarryDerived := ![
  .mul (.conj 3 (.comm 2 1)) (.inv (.comm 2 1)),
  .mul (.conj 2 (.comm 2 1)) (.inv (.comm 2 1)),
  .mul (.conj 1 (.comm 2 1)) (.inv (.comm 2 1)),
  .mul (.conj 0 (.comm 2 1)) (.inv (.comm 2 1)),
  .mul (.comm 2 1) (.comm 2 1),
  .comm 3 2,
  .comm 3 1,
  .mul (.inv (.comm 2 1)) (.comm 2 1),
  .mul (.inv (.comm 2 1)) (.comm 3 0),
  .mul (.inv (.comm 2 1)) (.comm 2 0),
  .comm 1 0]

def carryRelator (r : Fin 11) : List (Fin 4 × Bool) := (extraspecialRelator r).letters

def squareLetters (i : Fin 4) : List (Fin 4 × Bool) := [(i,true),(i,true)]

def carryPoint : List (Fin 4 × Bool) → Fin 8 → Fin 8
  | [], i => i
  | (j,_) :: t, i => bitAction (carryGenerator j) (carryPoint t i)

theorem carryPoint_relator (r : Fin 11) (i : Fin 8) : carryPoint (carryRelator r) i = i := by
  revert r i
  decide +kernel

def carryLetterPoint (a : Fin 4 × Bool) (i : Fin 8) : Fin 8 :=
  if a.2 then i else bitAction (carryGenerator a.1) i

def carryOffsetAt : List (Fin 4 × Bool) → (Fin 4 → Fin 8 → ZMod 2) → Fin 8 → ZMod 2
  | [], _, _ => 0
  | a :: t, x, i => carryOffsetAt t x i + x a.1 (carryLetterPoint a (carryPoint t i))

def carryOffsets (l : List (Fin 4 × Bool)) :
    (Fin 4 → Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun x i := carryOffsetAt l x i
  map_add' x y := by
    funext i
    induction l with
    | nil => simp [carryOffsetAt]
    | cons a t ih =>
      change carryOffsetAt t (x + y) i + (x a.1 (carryLetterPoint a (carryPoint t i)) +
        y a.1 (carryLetterPoint a (carryPoint t i))) =
        (carryOffsetAt t x i + x a.1 (carryLetterPoint a (carryPoint t i))) +
        (carryOffsetAt t y i + y a.1 (carryLetterPoint a (carryPoint t i)))
      rw [ih]
      simp only [Pi.add_apply]
      ac_rfl
  map_smul' c x := by
    funext i
    induction l with
    | nil => change 0 = c * 0; simp
    | cons a t ih =>
      change carryOffsetAt t (c • x) i + c * x a.1 (carryLetterPoint a (carryPoint t i)) =
        c * (carryOffsetAt t x i + x a.1 (carryLetterPoint a (carryPoint t i)))
      rw [ih,mul_add]
      rfl

@[simp] theorem carryOffsets_apply (l : List (Fin 4 × Bool))
    (x : Fin 4 → Fin 8 → ZMod 2) (i : Fin 8) :
    carryOffsets l x i = carryOffsetAt l x i := rfl

def evalCarryLetters {G : Type*} [Group G] (u : Fin 4 → G) : List (Fin 4 × Bool) → G
  | [] => 1
  | a :: t => (if a.2 then u a.1 else (u a.1)⁻¹) * evalCarryLetters u t

private theorem evalCarryLetters_append {G : Type*} [Group G] (u : Fin 4 → G)
    (s t : List (Fin 4 × Bool)) :
    evalCarryLetters u (s ++ t) = evalCarryLetters u s * evalCarryLetters u t := by
  induction s with
  | nil => simp [evalCarryLetters]
  | cons a s ih => simp [evalCarryLetters,ih,mul_assoc]

private theorem evalCarryLetters_inverse {G : Type*} [Group G] (u : Fin 4 → G)
    (l : List (Fin 4 × Bool)) :
    evalCarryLetters u (inverseLetters l) = (evalCarryLetters u l)⁻¹ := by
  induction l with
  | nil => simp [inverseLetters,evalCarryLetters]
  | cons a t ih =>
    obtain ⟨i,s⟩ := a
    have he : inverseLetters ((i,s) :: t) = inverseLetters t ++ [(i,!s)] := by
      simp [inverseLetters]
    rw [he,evalCarryLetters_append,ih]
    cases s <;> simp [evalCarryLetters,mul_inv_rev]

theorem evalCarryLetters_derived_mem_commutator {G : Type*} [Group G] (u : Fin 4 → G)
    (d : CarryDerived) : evalCarryLetters u d.letters ∈ commutator G := by
  induction d with
  | comm i j =>
    change u i * (u j * ((u i)⁻¹ * ((u j)⁻¹ * 1))) ∈ ⁅(⊤ : Subgroup G),⊤⁆
    simpa only [mul_one,← mul_assoc,← commutatorElement_def] using
      Subgroup.commutator_mem_commutator (Subgroup.mem_top (u i)) (Subgroup.mem_top (u j))
  | inv d ih =>
    rw [CarryDerived.letters,evalCarryLetters_inverse]
    exact (commutator G).inv_mem ih
  | mul d e hd he =>
    rw [CarryDerived.letters,evalCarryLetters_append]
    exact (commutator G).mul_mem hd he
  | conj i d ih =>
    rw [CarryDerived.letters]
    change u i * evalCarryLetters u (d.letters ++ [(i,false)]) ∈ commutator G
    rw [evalCarryLetters_append]
    change u i * (evalCarryLetters u d.letters * ((u i)⁻¹ * 1)) ∈ commutator G
    rw [mul_one,← mul_assoc]
    exact (inferInstance : (commutator G).Normal).conj_mem _ ih (u i)

end Erdos1162.ExtraspecialBinaryModule
end M144

section M145
namespace Erdos1162.ExtraspecialBinaryModule

def headTwoMasks : List (BitVec 256 × BitVec 256) := [
  (57897811465722901857340597828782551627230612660980129322754812863859918929921, 57896044618658097711785492504343953926634992332820282019728792003956564819969),
  (65148951819573596840297220043180506291367780280461426260392528241360132673545, 57897811465722901857340597828782551627230612660980129322754812863859918929921),
  (68033174967769840440887906939858451149105560803546820641877549596291376780905, 65148951819573596840297220043180506291367780280461426260392528241360132673545)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in

theorem fixingWords_length_le_eight_of_headTwoMasks (a : BitVec 8)
    (row : BitVec 256 × BitVec 256) (hrow : row ∈ headTwoMasks)
    (ha : inMask row.1 a = false) : (fixingWords row.2 a).length ≤ 8 := by
  have check : ∀ i : Fin 256, (headTwoMasks.all fun row =>
      inMask row.1 (BitVec.ofFin i) || decide ((fixingWords row.2 (BitVec.ofFin i)).length ≤ 8)) =
      true := by decide +kernel
  have h := List.all_eq_true.mp (check a.toFin) row hrow
  simpa [ha] using h

end Erdos1162.ExtraspecialBinaryModule
end M145

section M146
namespace Erdos1162.ExtraspecialBinaryModule

set_option maxRecDepth 10000 in
def moduleBasis (i : Fin 15) : List (BitVec 8) :=
  (#[
    [],
    [255],
    [60, 195],
    [51, 204],
    [15, 240],
    [15, 51, 195],
    [15, 51, 86, 149],
    [15, 51, 85, 150],
    [3, 12, 48, 192],
    [3, 12, 48, 85, 149],
    [3, 12, 20, 36, 65, 129],
    [3, 12, 17, 33, 68, 132],
    [3, 5, 9, 48, 80, 144],
    [3, 5, 9, 17, 33, 65, 129],
    [1, 2, 4, 8, 16, 32, 64, 128]
  ])[i.val]'(by exact i.isLt)

set_option maxRecDepth 10000 in
def orbitBasis (i : Fin 256) : Fin 15 × List (Fin 128) :=
  (#[
    (0, []),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 24, 40, 41, 73]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 6, 7, 40, 41]),
    (12, [0, 1, 24, 40, 41, 73]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (4, [0, 1]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 6, 24, 30, 40, 78]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (10, [0, 1, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 6, 7, 24, 25]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 6, 24, 25, 40]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 1, 6, 7, 24, 30]),
    (11, [0, 1, 6, 24, 30, 40]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 1, 6, 7, 24, 30]),
    (11, [0, 6, 24, 30, 40, 78]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 6, 24, 25, 40]),
    (10, [0, 1, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 1, 6, 24, 30, 40]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (3, [0, 6]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 6, 7, 40, 41]),
    (12, [0, 1, 6, 24, 40, 41]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 6, 24, 40, 41]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (2, [0, 1]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 24, 25, 41, 72]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (11, [0, 6, 24, 30, 46, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 1, 6, 7, 24, 30]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 1, 6, 24, 30, 46]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 6, 7, 24, 25]),
    (10, [0, 1, 6, 24, 25, 41]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (12, [0, 1, 25, 40, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (7, [0, 24, 40, 72]),
    (6, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (6, [0, 1, 6, 7]),
    (7, [0, 1, 24, 40]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 25, 40, 41, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 25, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (6, [0, 1, 6, 7]),
    (7, [0, 6, 24, 40]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (7, [0, 1, 24, 40]),
    (6, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 25, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 6, 7, 24, 25]),
    (10, [0, 1, 6, 24, 25, 41]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 6, 24, 30, 46, 72]),
    (11, [0, 1, 6, 24, 30, 46]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 24, 25, 41, 72]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 6, 7, 24, 25]),
    (10, [0, 1, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 1, 6, 24, 30, 46]),
    (11, [0, 6, 24, 30, 46, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 6, 24, 25, 41]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 25, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (6, [0, 1, 6, 7]),
    (7, [0, 1, 24, 40]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (7, [0, 6, 24, 40]),
    (6, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 25, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (12, [0, 1, 25, 40, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (7, [0, 1, 24, 40]),
    (6, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (6, [0, 1, 6, 7]),
    (7, [0, 24, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (14, [0, 1, 6, 7, 24, 25, 40, 72]),
    (12, [0, 1, 25, 40, 41, 72]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 6, 24, 25, 41]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (11, [0, 1, 6, 24, 30, 46]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 1, 6, 7, 24, 30]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 24, 25, 41, 72]),
    (11, [0, 6, 24, 30, 46, 72]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (10, [0, 1, 6, 7, 24, 25]),
    (10, [0, 1, 24, 25, 41, 72]),
    (14, [0, 1, 6, 7, 25, 31, 46, 72]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (2, [0, 1]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 6, 7, 40, 41]),
    (12, [0, 1, 6, 24, 40, 41]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 6, 24, 40, 41]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (3, [0, 6]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 1, 6, 7, 24, 30]),
    (11, [0, 1, 6, 24, 30, 40]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 24, 25, 40, 73]),
    (10, [0, 1, 6, 24, 25, 40]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 6, 24, 30, 40, 78]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 1, 6, 24, 30, 40]),
    (11, [0, 1, 6, 7, 24, 30]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (10, [0, 1, 6, 24, 25, 40]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 6, 7, 24, 25]),
    (10, [0, 1, 6, 7, 24, 25]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 24, 25, 40, 73]),
    (10, [0, 1, 24, 25, 40, 73]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (11, [0, 1, 6, 7, 24, 30]),
    (11, [0, 6, 24, 30, 40, 78]),
    (14, [0, 1, 6, 7, 25, 31, 40, 78]),
    (4, [0, 1]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 24, 40, 41, 73]),
    (12, [0, 1, 6, 7, 40, 41]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (12, [0, 1, 6, 7, 40, 41]),
    (12, [0, 1, 24, 40, 41, 73]),
    (14, [0, 1, 6, 7, 24, 30, 47, 73]),
    (8, [0, 1, 6, 7]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (14, [0, 1, 6, 7, 24, 30, 41, 79]),
    (1, [0])
  ])[i.val]'(by exact i.isLt)

set_option maxRecDepth 10000 in
def joinBasis (i j : Fin 15) : Fin 15 × List (BitVec 8 × BitVec 8) :=
  (#[
    (0, []),
    (1, [(0, 255)]),
    (2, [(0, 60), (0, 195)]),
    (3, [(0, 51), (0, 204)]),
    (4, [(0, 15), (0, 240)]),
    (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (1, [(255, 0)]),
    (1, [(0, 255)]),
    (2, [(0, 60), (0, 195)]),
    (3, [(0, 51), (0, 204)]),
    (4, [(0, 15), (0, 240)]),
    (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (2, [(60, 0), (195, 0)]),
    (2, [(60, 0), (60, 255)]),
    (2, [(0, 60), (0, 195)]),
    (5, [(60, 51), (0, 51), (60, 255)]),
    (5, [(0, 15), (60, 15), (60, 255)]),
    (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (3, [(51, 0), (204, 0)]),
    (3, [(51, 0), (51, 255)]),
    (5, [(51, 60), (51, 0), (0, 195)]),
    (3, [(0, 51), (0, 204)]),
    (5, [(0, 15), (51, 0), (51, 240)]),
    (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (4, [(15, 0), (240, 0)]),
    (4, [(15, 0), (15, 255)]),
    (5, [(15, 0), (15, 60), (0, 195)]),
    (5, [(15, 0), (0, 51), (15, 204)]),
    (4, [(0, 15), (0, 240)]),
    (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (5, [(15, 0), (51, 0), (195, 0)]),
    (5, [(15, 0), (51, 0), (60, 255)]),
    (5, [(15, 0), (15, 60), (0, 195)]),
    (5, [(15, 0), (0, 51), (15, 204)]),
    (5, [(0, 15), (51, 0), (51, 240)]),
    (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (6, [(15, 0), (51, 0), (86, 0), (149, 0)]),
    (6, [(15, 0), (51, 0), (86, 0), (106, 255)]),
    (6, [(15, 0), (15, 60), (86, 0), (86, 195)]),
    (6, [(15, 0), (0, 51), (86, 0), (89, 204)]),
    (6, [(0, 15), (51, 0), (86, 0), (101, 240)]),
    (6, [(0, 15), (0, 51), (86, 0), (86, 195)]),
    (6, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (9, [(86, 85), (86, 90), (86, 102), (0, 85), (86, 195)]),
    (9, [(0, 3), (0, 12), (0, 48), (86, 3), (86, 195)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (7, [(15, 0), (51, 0), (85, 0), (150, 0)]),
    (7, [(15, 0), (51, 0), (85, 0), (105, 255)]),
    (7, [(15, 0), (15, 60), (85, 0), (85, 195)]),
    (7, [(15, 0), (0, 51), (85, 0), (90, 204)]),
    (7, [(0, 15), (51, 0), (85, 0), (102, 240)]),
    (7, [(0, 15), (0, 51), (85, 0), (85, 195)]),
    (9, [(85, 86), (85, 89), (85, 101), (85, 0), (0, 149)]),
    (7, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (9, [(0, 3), (0, 12), (0, 48), (85, 0), (85, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (8, [(3, 0), (12, 0), (48, 0), (192, 0)]),
    (8, [(3, 0), (12, 0), (48, 0), (63, 255)]),
    (8, [(3, 0), (12, 0), (12, 60), (3, 195)]),
    (8, [(3, 0), (12, 0), (3, 51), (12, 204)]),
    (8, [(3, 0), (3, 15), (48, 0), (48, 240)]),
    (8, [(3, 0), (3, 15), (3, 51), (3, 195)]),
    (9, [(3, 0), (3, 15), (3, 51), (3, 86), (0, 149)]),
    (9, [(3, 0), (3, 15), (3, 51), (0, 85), (3, 150)]),
    (8, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (9, [(3, 0), (12, 0), (48, 0), (85, 0), (149, 0)]),
    (9, [(3, 0), (12, 0), (48, 0), (85, 0), (106, 255)]),
    (9, [(3, 0), (12, 0), (12, 60), (85, 0), (86, 195)]),
    (9, [(3, 0), (12, 0), (3, 51), (85, 0), (89, 204)]),
    (9, [(3, 0), (3, 15), (48, 0), (85, 0), (101, 240)]),
    (9, [(3, 0), (3, 15), (3, 51), (85, 0), (86, 195)]),
    (9, [(3, 0), (3, 15), (3, 51), (3, 86), (0, 149)]),
    (9, [(3, 0), (3, 15), (3, 51), (0, 85), (3, 150)]),
    (9, [(0, 3), (0, 12), (0, 48), (85, 0), (85, 192)]),
    (9, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (10, [(3, 0), (12, 0), (20, 0), (36, 0), (65, 0), (129, 0)]),
    (10, [(3, 0), (12, 0), (20, 0), (36, 0), (65, 0), (126, 255)]),
    (10, [(3, 0), (12, 0), (20, 0), (24, 60), (65, 0), (66, 195)]),
    (10, [(3, 0), (12, 0), (20, 0), (23, 51), (65, 0), (77, 204)]),
    (10, [(3, 0), (3, 15), (20, 0), (36, 0), (65, 0), (113, 240)]),
    (10, [(3, 0), (3, 15), (20, 0), (23, 51), (65, 0), (66, 195)]),
    (10, [(3, 0), (3, 15), (20, 0), (23, 51), (23, 86), (20, 149)]),
    (10, [(3, 0), (3, 15), (20, 0), (23, 51), (20, 85), (23, 150)]),
    (10, [(0, 3), (0, 12), (20, 0), (20, 48), (65, 0), (65, 192)]),
    (10, [(0, 3), (0, 12), (20, 0), (20, 48), (20, 85), (20, 149)]),
    (10, [(0, 3), (0, 12), (0, 20), (0, 36), (0, 65), (0, 129)]),
    (13, [(0, 3), (20, 17), (20, 29), (0, 17), (0, 33), (20, 85), (20, 149)]),
    (13, [(0, 3), (0, 5), (0, 9), (20, 5), (20, 53), (20, 85), (20, 149)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (11, [(3, 0), (12, 0), (17, 0), (33, 0), (68, 0), (132, 0)]),
    (11, [(3, 0), (12, 0), (17, 0), (33, 0), (68, 0), (123, 255)]),
    (11, [(3, 0), (12, 0), (17, 0), (29, 60), (68, 0), (71, 195)]),
    (11, [(3, 0), (12, 0), (17, 0), (18, 51), (68, 0), (72, 204)]),
    (11, [(3, 0), (3, 15), (17, 0), (33, 0), (68, 0), (116, 240)]),
    (11, [(3, 0), (3, 15), (17, 0), (18, 51), (68, 0), (71, 195)]),
    (11, [(3, 0), (3, 15), (17, 0), (18, 51), (18, 86), (17, 149)]),
    (11, [(3, 0), (3, 15), (17, 0), (18, 51), (17, 85), (18, 150)]),
    (11, [(0, 3), (0, 12), (17, 0), (17, 48), (68, 0), (68, 192)]),
    (11, [(0, 3), (0, 12), (17, 0), (17, 48), (17, 85), (17, 149)]),
    (13, [(0, 3), (17, 20), (17, 24), (17, 0), (17, 48), (0, 65), (0, 129)]),
    (11, [(0, 3), (0, 12), (0, 17), (0, 33), (0, 68), (0, 132)]),
    (13, [(0, 3), (0, 5), (0, 9), (17, 0), (17, 48), (17, 80), (17, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (12, [(3, 0), (5, 0), (9, 0), (48, 0), (80, 0), (144, 0)]),
    (12, [(3, 0), (5, 0), (9, 0), (48, 0), (80, 0), (111, 255)]),
    (12, [(3, 0), (5, 0), (9, 0), (12, 60), (80, 0), (83, 195)]),
    (12, [(3, 0), (5, 0), (9, 0), (3, 51), (80, 0), (92, 204)]),
    (12, [(3, 0), (5, 0), (6, 15), (48, 0), (80, 0), (96, 240)]),
    (12, [(3, 0), (5, 0), (6, 15), (3, 51), (80, 0), (83, 195)]),
    (12, [(3, 0), (5, 0), (6, 15), (3, 51), (6, 86), (5, 149)]),
    (12, [(3, 0), (5, 0), (6, 15), (3, 51), (5, 85), (6, 150)]),
    (12, [(0, 3), (5, 0), (5, 12), (0, 48), (80, 0), (80, 192)]),
    (12, [(0, 3), (5, 0), (5, 12), (0, 48), (5, 85), (5, 149)]),
    (13, [(0, 3), (5, 0), (5, 12), (5, 20), (5, 36), (0, 65), (0, 129)]),
    (13, [(0, 3), (5, 0), (5, 12), (0, 17), (0, 33), (5, 68), (5, 132)]),
    (12, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (13, [(3, 0), (5, 0), (9, 0), (17, 0), (33, 0), (65, 0), (129, 0)]),
    (13, [(3, 0), (5, 0), (9, 0), (17, 0), (33, 0), (65, 0), (126, 255)]),
    (13, [(3, 0), (5, 0), (9, 0), (17, 0), (29, 60), (65, 0), (66, 195)]),
    (13, [(3, 0), (5, 0), (9, 0), (17, 0), (18, 51), (65, 0), (77, 204)]),
    (13, [(3, 0), (5, 0), (6, 15), (17, 0), (33, 0), (65, 0), (113, 240)]),
    (13, [(3, 0), (5, 0), (6, 15), (17, 0), (18, 51), (65, 0), (66, 195)]),
    (13, [(3, 0), (5, 0), (6, 15), (17, 0), (18, 51), (23, 86), (20, 149)]),
    (13, [(3, 0), (5, 0), (6, 15), (17, 0), (18, 51), (20, 85), (23, 150)]),
    (13, [(0, 3), (5, 0), (5, 12), (17, 0), (17, 48), (65, 0), (65, 192)]),
    (13, [(0, 3), (5, 0), (5, 12), (17, 0), (17, 48), (20, 85), (20, 149)]),
    (13, [(0, 3), (5, 0), (5, 12), (5, 20), (5, 36), (0, 65), (0, 129)]),
    (13, [(0, 3), (5, 0), (5, 12), (0, 17), (0, 33), (5, 68), (5, 132)]),
    (13, [(0, 3), (0, 5), (0, 9), (17, 0), (17, 48), (17, 80), (17, 144)]),
    (13, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (14, [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0)]),
    (14, [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (127, 255)]),
    (14, [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (28, 60), (64, 0), (67, 195)]),
    (14, [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (19, 51), (64, 0), (76, 204)]),
    (14, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (32, 0), (64, 0), (112, 240)]),
    (14, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (19, 51), (64, 0), (67, 195)]),
    (14, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (19, 51), (22, 86), (21, 149)]),
    (14, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (19, 51), (21, 85), (22, 150)]),
    (14, [(1, 0), (1, 3), (4, 0), (4, 12), (16, 0), (16, 48), (64, 0), (64, 192)]),
    (14, [(1, 0), (1, 3), (4, 0), (4, 12), (16, 0), (16, 48), (21, 85), (21, 149)]),
    (14, [(1, 0), (1, 3), (4, 0), (4, 12), (4, 20), (4, 36), (1, 65), (1, 129)]),
    (14, [(1, 0), (1, 3), (4, 0), (4, 12), (1, 17), (1, 33), (4, 68), (4, 132)]),
    (14, [(1, 0), (1, 3), (1, 5), (1, 9), (16, 0), (16, 48), (16, 80), (16, 144)]),
    (14, [(1, 0), (1, 3), (1, 5), (1, 9), (1, 17), (1, 33), (1, 65), (1, 129)]),
    (14, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)])
  ])[i.val * 15 + j.val]'(by
    change i.val * 15 + j.val < 225
    omega)

set_option maxRecDepth 10000 in
def radicalBasis (i : Fin 15) : List (Fin 128 × BitVec 8) :=
  (#[
    [],
    [],
    [(1, 60)],
    [(6, 51)],
    [(1, 15)],
    [(1, 15)],
    [(1, 15), (1, 86), (6, 86)],
    [(1, 15), (24, 85), (40, 85)],
    [(1, 3), (1, 12), (6, 3)],
    [(1, 3), (1, 12), (6, 3)],
    [(1, 3), (1, 12), (1, 20), (6, 3), (24, 20)],
    [(1, 3), (1, 12), (6, 3), (6, 17), (24, 17)],
    [(1, 3), (1, 5), (1, 9), (6, 3), (40, 5)],
    [(1, 3), (1, 5), (1, 9), (6, 3), (24, 17)],
    [(1, 1), (1, 2), (1, 4), (1, 8), (6, 1), (6, 2), (24, 1)]
  ])[i.val]'(by exact i.isLt)

end Erdos1162.ExtraspecialBinaryModule
end M146

section M147
namespace Erdos1162.ExtraspecialBinaryModule

def codedSpan : List (BitVec 8) → List (BitVec 8)
  | [] => [0]
  | a :: t => let s := codedSpan t; s ++ s.map (a ^^^ ·)

def maskOf : List (BitVec 8) → BitVec 256
  | [] => 0
  | a :: t => ((1 : BitVec 256) <<< a.toNat) ||| maskOf t

def spanMask (L : List (BitVec 8)) : BitVec 256 := maskOf (codedSpan L)

theorem inMask_ofList (a : BitVec 8) (L : List (BitVec 8)) :
    inMask (maskOf L) a = true ↔ a ∈ L := by
  induction L with
  | nil => simp [maskOf,inMask]
  | cons b t ih =>
    have ha : a.toNat < 256 := a.isLt
    have hb : b.toNat < 256 := b.isLt
    have hbit : (((1 : BitVec 256) <<< b.toNat).getLsbD a.toNat) = decide (a = b) := by
      rw [BitVec.getLsbD_shiftLeft]
      simp only [ha,decide_true]
      by_cases he : a = b
      · simp [he]
      · have hne : a.toNat ≠ b.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
        by_cases hl : a.toNat < b.toNat
        · simp [hl,he]
        · have hp : a.toNat - b.toNat ≠ 0 := by omega
          simp [hl,hp,he]
    change ((((1 : BitVec 256) <<< b.toNat) ||| maskOf t).getLsbD a.toNat = true) ↔ _
    rw [BitVec.getLsbD_or,hbit,Bool.or_eq_true_iff]
    change (decide (a = b) = true ∨ inMask (maskOf t) a = true) ↔ _
    rw [decide_eq_true_eq,ih,List.mem_cons]

theorem inMask_span (a : BitVec 8) (L : List (BitVec 8)) :
    inMask (spanMask L) a = true ↔ a ∈ codedSpan L := inMask_ofList a _

theorem mask_transfer {m n : BitVec 256} (h : m ||| n = n)
    {a : BitVec 8} (ha : inMask m a = true) : inMask n a = true := by
  have he := congrArg (·.getLsbD a.toNat) h
  change m.getLsbD a.toNat = true at ha
  rw [BitVec.getLsbD_or,ha,Bool.true_or] at he
  exact he.symm

theorem zero_mem_codedSpan (L : List (BitVec 8)) : (0 : BitVec 8) ∈ codedSpan L := by
  induction L with
  | nil => simp [codedSpan]
  | cons a t ih => exact List.mem_append_left _ ih

theorem basis_mem_codedSpan {a : BitVec 8} {L : List (BitVec 8)}
    (ha : a ∈ L) : a ∈ codedSpan L := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨0,zero_mem_codedSpan _,by simp⟩
    · exact List.mem_append_left _ (ih h)

theorem linearMap_codedSpan_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (T : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2)) (L : List (BitVec 8))
    (hL : ∀ a ∈ L, T (vector a) ∈ M) (a : BitVec 8) (ha : a ∈ codedSpan L) :
    T (vector a) ∈ M := by
  induction L generalizing a with
  | nil =>
    have h : a = 0 := by simpa [codedSpan] using ha
    rw [h,vector_zero,map_zero]
    exact M.zero_mem
  | cons b t ih =>
    have htail : ∀ a ∈ t, T (vector a) ∈ M := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    rcases List.mem_append.mp ha with ha | ha
    · exact ih htail a ha
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      rw [vector_xor,map_add]
      exact M.add_mem (hL b List.mem_cons_self) (ih htail x hx)

theorem codedSpan_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (L : List (BitVec 8)) (hL : ∀ a ∈ L, vector a ∈ M) (a : BitVec 8)
    (ha : a ∈ codedSpan L) : vector a ∈ M :=
  linearMap_codedSpan_mem M (LinearMap.id) L hL a ha

theorem card_of_codedSpan (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (L : List (BitVec 8)) (hL : (codedSpan L).Nodup)
    (hM : ∀ a : BitVec 8, vector a ∈ M ↔ a ∈ codedSpan L) :
    Nat.card M = (codedSpan L).length := by
  classical
  let e : {a : BitVec 8 // a ∈ codedSpan L} ≃ M :=
    Equiv.ofBijective (fun a => ⟨vector a.val,(hM _).mpr a.property⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (vector_injective (congrArg Subtype.val h))
      · intro v
        obtain ⟨a,ha⟩ := vector_surjective v.val
        exact ⟨⟨a,(hM _).mp (ha.symm ▸ v.property)⟩,Subtype.ext ha⟩)
  rw [← Nat.card_congr e]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup hL]

private theorem xor_mem_codedSpan {a b : BitVec 8} {L : List (BitVec 8)}
    (ha : a ∈ codedSpan L) (hb : b ∈ codedSpan L) : a ^^^ b ∈ codedSpan L := by
  induction L generalizing a b with
  | nil =>
    have ha' : a = 0 := by simpa [codedSpan] using ha
    have hb' : b = 0 := by simpa [codedSpan] using hb
    subst a b
    simp [codedSpan]
  | cons c t ih =>
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (ih ha hb)
    · obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨a ^^^ b,ih ha hb₀,?_⟩
      ac_rfl
    · obtain ⟨a,ha₀,rfl⟩ := List.mem_map.mp ha
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨a ^^^ b,ih ha₀ hb,?_⟩
      ac_rfl
    · obtain ⟨a,ha₀,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
      have he : (c ^^^ a) ^^^ (c ^^^ b) = a ^^^ b := by
        calc
          _ = (c ^^^ c) ^^^ (a ^^^ b) := by ac_rfl
          _ = _ := by simp
      exact List.mem_append_left _ (he.symm ▸ ih ha₀ hb₀)

def submoduleOfCodes (L : List (BitVec 8)) : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {v | ∃ a ∈ codedSpan L, vector a = v}
  zero_mem' := ⟨0,zero_mem_codedSpan L,vector_zero⟩
  toAddSubmonoid.add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a ^^^ b,xor_mem_codedSpan ha hb,vector_xor a b⟩
  smul_mem' := by
    intro r v hv
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide +kernel) r with he | he
    · rw [he,zero_smul]
      exact ⟨0,zero_mem_codedSpan L,vector_zero⟩
    · rwa [he,one_smul]

theorem mem_submoduleOfCodes (L : List (BitVec 8)) (a : BitVec 8) :
    vector a ∈ submoduleOfCodes L ↔ a ∈ codedSpan L := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact vector_injective he ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

end Erdos1162.ExtraspecialBinaryModule
end M147

section M158
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I)

theorem normalGenerationNumber_le_of_generated {N : Subgroup U} [N.Normal]
    (hN : N ≤ C.blockKernel) {k : ℕ} (h : Generated C.blockPerm.range (C.normalSpace N hN) k) :
    normalGenerationNumber N ≤ k := by
  obtain ⟨a, ha⟩ := h
  let : MulAction U I := MulAction.compHom I C.blockPerm

  have hshift (u : U) (v : I → ZMod 2) :
      shift (⟨C.blockPerm u, u, rfl⟩ : C.blockPerm.range) v = shift u v := by
    funext i
    change v ((C.blockPerm u)⁻¹ i) = v (C.blockPerm u⁻¹ i)
    rw [map_inv]
  have hrange : Set.range (fun gi : U × Fin k => shift gi.1 (a gi.2).val) =
      Set.range (fun gi : C.blockPerm.range × Fin k => shift gi.1 (a gi.2).val) := by
    ext v
    constructor
    · rintro ⟨⟨u, j⟩, rfl⟩
      exact ⟨(⟨C.blockPerm u, u, rfl⟩, j), hshift u _⟩
    · rintro ⟨⟨⟨_, u, rfl⟩, j⟩, rfl⟩
      exact ⟨(u, j), (hshift u _).symm⟩
  have hgen : Generated U (C.normalSpace N hN) k :=
    ⟨a, (congrArg (Submodule.span (ZMod 2)) hrange).trans ha⟩
  exact C.normalGen_le_of_binary_generated N hN k hgen

theorem normalGenerationNumber_le_card_div_four [Finite X] (hUp : IsPGroup 2 U)
    (hI : IsPretransitive C.blockPerm.range I) (hsq : ¬∀ u : U, C.blockPerm u ^ 2 = 1)
    {N : Subgroup U} [N.Normal] (hN : N ≤ C.blockKernel) :
    normalGenerationNumber N ≤ Nat.card I / 4 := by
  have := C.finite_index
  obtain ⟨u, hu⟩ := not_forall.mp hsq
  obtain ⟨i, hi⟩ : ∃ i, (C.blockPerm u ^ 2) i ≠ i := by
    by_contra! h
    exact hu (Equiv.ext h)

  let : MulAction U I := MulAction.compHom I C.blockPerm
  have : IsPretransitive U I := C.top_isPretransitive_of_range
  have hui : u ^ 2 • i ≠ i := by
    change C.blockPerm (u ^ 2) i ≠ i
    rwa [map_pow]
  exact C.normalGen_le_of_binary_generated N hN _
    (generated_le_quarter_of_isPGroup hUp hui _ (C.binary_normalSpace_stable N hN))

end Erdos1162.CyclicBlockCoordinates
end M158

section M166
open Equiv

namespace Erdos1162.TreeSylowEight

theorem elementPermutation_injective : Function.Injective elementPermutation :=
  action_injective.comp elementEquiv.injective

theorem transport_ambient (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] :
    ∃ (p : Perm (Fin 8)) (G : Subgroup Element) (e : K ≃* G),
      (∀ k : K, elementPermutation (e k).val = MulAut.conj p k.val) ∧ ReachesAllLeaves G := by
  obtain ⟨p,hp⟩ := conjugate_into K hK
  let c := ((MulAut.conj p).toMonoidHom.comp K.subtype).codRestrict action.range
    (fun k => hp ⟨k.val,k.property,rfl⟩)
  let r := MonoidHom.ofInjective action_injective
  let lift := elementEquiv.symm.toMonoidHom.comp (r.symm.toMonoidHom.comp c)
  have hLift (k : K) : elementPermutation (lift k) = MulAut.conj p k.val := by
    change action (elementEquiv (elementEquiv.symm (r.symm (c k)))) = MulAut.conj p k.val
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Subtype.val (r.apply_symm_apply (c k))
  have hi : Function.Injective lift := by
    intro k l e
    apply K.subtype_injective
    apply (MulAut.conj p).injective
    exact (hLift k).symm.trans ((congrArg elementPermutation e).trans (hLift l))
  let e := MonoidHom.ofInjective hi
  refine ⟨p,lift.range,e,hLift,?_⟩
  intro x
  obtain ⟨k,hkx⟩ := MulAction.exists_smul_eq K (p⁻¹ 0) (p⁻¹ x)
  refine ⟨lift k,⟨k,rfl⟩,?_⟩
  rw [← elementPermutation_apply,hLift,MulAut.conj_apply]
  change p (k.val (p⁻¹ 0)) = x
  change k.val (p⁻¹ 0) = p⁻¹ x at hkx
  rw [hkx]
  exact p.apply_symm_apply x

end Erdos1162.TreeSylowEight
end M166

section M171
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow0_0 : FastRow := ⟨1, [⟨0⟩], [(⟨1⟩, 3), (⟨2⟩, 5), (⟨4⟩, 17), (⟨6⟩, 65), (⟨7⟩, 129), (⟨8⟩, 257), (⟨12⟩, 4097), (⟨16⟩, 65537), (⟨20⟩, 1048577), (⟨24⟩, 16777217), (⟨26⟩, 67108865), (⟨28⟩, 268435457), (⟨30⟩, 1073741825), (⟨32⟩, 4294967297), (⟨34⟩, 17179869185), (⟨40⟩, 1099511627777), (⟨41⟩, 2199023255553), (⟨48⟩, 281474976710657), (⟨55⟩, 36028797018963969), (⟨56⟩, 72057594037927937), (⟨58⟩, 288230376151711745), (⟨64⟩, 18446744073709551617), (⟨66⟩, 73786976294838206465), (⟨72⟩, 4722366482869645213697), (⟨79⟩, 604462909807314587353089), (⟨80⟩, 1208925819614629174706177), (⟨81⟩, 2417851639229258349412353), (⟨88⟩, 309485009821345068724781057), (⟨90⟩, 1237940039285380274899124225), (⟨96⟩, 79228162514264337593543950337), (⟨98⟩, 316912650057057350374175801345), (⟨100⟩, 1267650600228229401496703205377), (⟨102⟩, 5070602400912917605986812821505), (⟨104⟩, 20282409603651670423947251286017), (⟨108⟩, 324518553658426726783156020576257), (⟨112⟩, 5192296858534827628530496329220097), (⟨116⟩, 83076749736557242056487941267521537), (⟨120⟩, 1329227995784915872903807060280344577), (⟨121⟩, 2658455991569831745807614120560689153), (⟨122⟩, 5316911983139663491615228241121378305), (⟨124⟩, 21267647932558653966460912964485513217), (⟨126⟩, 85070591730234615865843651857942052865), (⟨127⟩, 170141183460469231731687303715884105729)]⟩

set_option maxRecDepth 30000 in
theorem fastRow0_0_checked : fastRow0_0.checked ∧
    ∀ entry ∈ fastRow0_0.extensions, entry.2 ∈ fastMasks1 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRows0 : List FastRow := [
  fastRow0_0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastRows0_masks : fastRows0.map FastRow.mask = fastMasks0 := rfl

set_option maxRecDepth 30000 in
theorem fastRows0_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows0 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow0_0_checked.1, fun e he => fastMasks1_subset (fastRow0_0_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight
end M171

section M172
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_0 : FastRow := ⟨3, [⟨0⟩, ⟨1⟩], [(⟨6⟩, 195), (⟨40⟩, 3298534883331), (⟨80⟩, 3626777458843887524118531), (⟨120⟩, 3987683987354747618711421180841033731), (⟨126⟩, 255211775190703847597530955573826158595)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_1 : FastRow := ⟨5, [⟨0⟩, ⟨2⟩], [(⟨4⟩, 85), (⟨24⟩, 83886085), (⟨28⟩, 1342177285), (⟨32⟩, 21474836485), (⟨56⟩, 360287970189639685), (⟨64⟩, 92233720368547758085), (⟨88⟩, 1547425049106725343623905285), (⟨96⟩, 396140812571321687967719751685), (⟨100⟩, 6338253001141147007483516026885), (⟨120⟩, 6646139978924579364519035301401722885), (⟨124⟩, 106338239662793269832304564822427566085)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_2 : FastRow := ⟨17, [⟨0⟩, ⟨4⟩], [(⟨2⟩, 85), (⟨8⟩, 4369), (⟨16⟩, 1114129), (⟨24⟩, 285212689), (⟨26⟩, 1140850705), (⟨96⟩, 1346878762742493739090247155729), (⟨98⟩, 5387515050969974956360988622865), (⟨104⟩, 344800963262078397207103271862289), (⟨112⟩, 88269046595092069685018437596741649), (⟨120⟩, 22596875928343569839364720024765857809), (⟨122⟩, 90387503713374279357458880099063431185)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_3 : FastRow := ⟨65, [⟨0⟩, ⟨6⟩], [(⟨2⟩, 85), (⟨3⟩, 105), (⟨1⟩, 195), (⟨26⟩, 335544385), (⟨24⟩, 1090519105), (⟨98⟩, 1584563250285286751870879006785), (⟨96⟩, 5149830563427181943580356771905), (⟨122⟩, 26584559915698317458076141205606891585), (⟨123⟩, 53169119831396634916152282411213783105), (⟨120⟩, 86399819726019531738747458918222397505), (⟨121⟩, 172799639452039063477494917836444794945)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_4 : FastRow := ⟨129, [⟨0⟩, ⟨7⟩], [(⟨1⟩, 195), (⟨48⟩, 36310271995674753), (⟨72⟩, 609185276290184232566913), (⟨121⟩, 87729047721804447611651265978502742145), (⟨120⟩, 171470411456254147604591110776164450433)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_5 : FastRow := ⟨257, [⟨0⟩, ⟨8⟩], [(⟨4⟩, 4369), (⟨16⟩, 16843009), (⟨20⟩, 269484289), (⟨32⟩, 1103806595329), (⟨48⟩, 72339069014638849), (⟨64⟩, 4740813226943354765569), (⟨80⟩, 310693935640959697899487489), (⟨96⟩, 20361637766165934761540795236609), (⟨100⟩, 325786204258654956184652723781889), (⟨112⟩, 1334420292643450700532337556609564929), (⟨116⟩, 21350724682295211208517400905753035009)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_6 : FastRow := ⟨4097, [⟨0⟩, ⟨12⟩], [(⟨4⟩, 4369), (⟨20⟩, 17829889), (⟨16⟩, 268505089), (⟨100⟩, 21550060203879899825443954495489), (⟨96⟩, 324597781820940991120749564530689), (⟨116⟩, 1412304745521473114960295001547870209), (⟨112⟩, 21272840229417188794089443460814737409)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_7 : FastRow := ⟨65537, [⟨0⟩, ⟨16⟩], [(⟨4⟩, 1114129), (⟨8⟩, 16843009), (⟨12⟩, 268505089), (⟨32⟩, 281479271743489), (⟨40⟩, 72058693549621249), (⟨64⟩, 1208944266358702884323329), (⟨72⟩, 309489732187827938370060289), (⟨96⟩, 5192376086697341892868089873235969), (⟨100⟩, 83078017387157470285889437970792449), (⟨104⟩, 1329248278194519524574231007531696129), (⟨108⟩, 21267972451112312393187696120506155009)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b172_0 :
    (fastRow1_0.checked ∧ ∀ entry ∈ fastRow1_0.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_1.checked ∧ ∀ entry ∈ fastRow1_1.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_2.checked ∧ ∀ entry ∈ fastRow1_2.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_3.checked ∧ ∀ entry ∈ fastRow1_3.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_4.checked ∧ ∀ entry ∈ fastRow1_4.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_5.checked ∧ ∀ entry ∈ fastRow1_5.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_6.checked ∧ ∀ entry ∈ fastRow1_6.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_7.checked ∧ ∀ entry ∈ fastRow1_7.extensions, entry.2 ∈ fastMasks2) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow1_0 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_1 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_2 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_3 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_4 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_5 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_6 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_7 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow1_0_checked : fastRow1_0.checked ∧ ∀ entry ∈ fastRow1_0.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.1
abbrev fastRow1_1_checked : fastRow1_1.checked ∧ ∀ entry ∈ fastRow1_1.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.1
abbrev fastRow1_2_checked : fastRow1_2.checked ∧ ∀ entry ∈ fastRow1_2.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.2.1
abbrev fastRow1_3_checked : fastRow1_3.checked ∧ ∀ entry ∈ fastRow1_3.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.2.2.1
abbrev fastRow1_4_checked : fastRow1_4.checked ∧ ∀ entry ∈ fastRow1_4.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.2.2.2.1
abbrev fastRow1_5_checked : fastRow1_5.checked ∧ ∀ entry ∈ fastRow1_5.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.2.2.2.2.1
abbrev fastRow1_6_checked : fastRow1_6.checked ∧ ∀ entry ∈ fastRow1_6.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.2.2.2.2.2.1
abbrev fastRow1_7_checked : fastRow1_7.checked ∧ ∀ entry ∈ fastRow1_7.extensions, entry.2 ∈ fastMasks2 := dk_b172_0.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_8 : FastRow := ⟨1048577, [⟨0⟩, ⟨20⟩], [(⟨4⟩, 1114129), (⟨12⟩, 17829889), (⟨8⟩, 269484289), (⟨100⟩, 5193564509135055857931993033474049), (⟨96⟩, 83076828964719756320825534812520449), (⟨108⟩, 1329552514338574299630590216301969409), (⟨104⟩, 21267668214968257618131336911737847809)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_9 : FastRow := ⟨16777217, [⟨0⟩, ⟨24⟩], [(⟨8⟩, 16843009), (⟨10⟩, 17040385), (⟨12⟩, 17829889), (⟨14⟩, 20987905), (⟨2⟩, 83886085), (⟨4⟩, 285212689), (⟨6⟩, 1090519105), (⟨40⟩, 282574505115649), (⟨42⟩, 1130297970130945), (⟨32⟩, 72057598349672449), (⟨34⟩, 288230393348358145), (⟨72⟩, 1213648186097498836697089), (⟨74⟩, 4854592744389995296456705), (⟨64⟩, 309485028268089142451109889), (⟨66⟩, 1237940113072356569754107905), (⟨104⟩, 5212579268138479298954443597283329), (⟨106⟩, 20850317072553917195817774338801665), (⟨108⟩, 83401268290215668783271097304875009), (⟨110⟩, 333605073160862675133084389169168385), (⟨96⟩, 1329228075013078387168144653841072129), (⟨98⟩, 5316912300052313548672578615313956865), (⟨100⟩, 21267649200209254194690314461205495809), (⟨102⟩, 85070596800837016778761257844771651585)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_10 : FastRow := ⟨67108865, [⟨0⟩, ⟨26⟩], [(⟨2⟩, 83886085), (⟨6⟩, 335544385), (⟨4⟩, 1140850705), (⟨34⟩, 72057611284905985), (⟨32⟩, 288230380513787905), (⟨66⟩, 309485083608321363630096385), (⟨64⟩, 1237940057732124348675784705), (⟨98⟩, 1329228312697565929961157434523254785), (⟨96⟩, 5316912062367826005879565834732437505), (⟨102⟩, 21267653003161054879378518951365443585), (⟨100⟩, 85070592997885216094073053354712367105)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_11 : FastRow := ⟨268435457, [⟨0⟩, ⟨28⟩], [(⟨12⟩, 268505089), (⟨8⟩, 269484289), (⟨4⟩, 285212689), (⟨6⟩, 335544385), (⟨2⟩, 1342177285), (⟨108⟩, 5516815412193254355313652618231809), (⟨104⟩, 83097032146160893726911888787243009), (⟨100⟩, 1329229263435516101133208557251985409), (⟨102⟩, 5316917053742064404532834228202635265), (⟨96⟩, 21267648011786816480725250558297899009), (⟨98⟩, 85070592047147265922901002232386289665)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_12 : FastRow := ⟨1073741825, [⟨0⟩, ⟨30⟩], [(⟨6⟩, 1090519105), (⟨4⟩, 1140850705), (⟨2⟩, 1342177285), (⟨43⟩, 151115727460625813602305), (⟨41⟩, 604462909809514684350465), (⟨55⟩, 2417851675258056442118145), (⟨53⟩, 9671406565924233726132225), (⟨102⟩, 1329233066387316785821413048166907905), (⟨100⟩, 5316913250790263719844629738898325505), (⟨98⟩, 21267648249471304023518263339735056385), (⟨96⟩, 85070591809462778380107989452559745025)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_13 : FastRow := ⟨4294967297, [⟨0⟩, ⟨32⟩], [(⟨2⟩, 21474836485), (⟨8⟩, 1103806595329), (⟨16⟩, 281479271743489), (⟨24⟩, 72057598349672449), (⟨26⟩, 288230380513787905), (⟨64⟩, 79228162532711081671548469249), (⟨66⟩, 316912650130844326673308975105), (⟨72⟩, 20282409608374036906821191467009), (⟨80⟩, 5192296859743753448145129798893569), (⟨88⟩, 1329227996094400882725152133300092929), (⟨90⟩, 5316911984377603530900608520315469825)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_14 : FastRow := ⟨17179869185, [⟨0⟩, ⟨34⟩], [(⟨2⟩, 21474836485), (⟨26⟩, 72057611284905985), (⟨24⟩, 288230393348358145), (⟨66⟩, 79228162588051313905562025985), (⟨64⟩, 316912650075504094465065222145), (⟨90⟩, 1329227997022855912189187352359337985), (⟨88⟩, 5316911983449148501436573327026028545)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_15 : FastRow := ⟨1099511627777, [⟨0⟩, ⟨40⟩], [(⟨8⟩, 1103806595329), (⟨9⟩, 1108101562881), (⟨1⟩, 3298534883331), (⟨24⟩, 282574505115649), (⟨16⟩, 72058693549621249), (⟨72⟩, 79228167236630821562700791809), (⟨64⟩, 20282409603670117169120472465409), (⟨88⟩, 5192297168019837449876664565628929), (⟨89⟩, 10384594336039674899752229619630081), (⟨80⟩, 1329227995786124798723422788966678529), (⟨81⟩, 2658455991572249597446844478421729281)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b172_1 :
    (fastRow1_8.checked ∧ ∀ entry ∈ fastRow1_8.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_9.checked ∧ ∀ entry ∈ fastRow1_9.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_10.checked ∧ ∀ entry ∈ fastRow1_10.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_11.checked ∧ ∀ entry ∈ fastRow1_11.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_12.checked ∧ ∀ entry ∈ fastRow1_12.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_13.checked ∧ ∀ entry ∈ fastRow1_13.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_14.checked ∧ ∀ entry ∈ fastRow1_14.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_15.checked ∧ ∀ entry ∈ fastRow1_15.extensions, entry.2 ∈ fastMasks2) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow1_8 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_9 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_10 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_11 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_12 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_13 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_14 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_15 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow1_8_checked : fastRow1_8.checked ∧ ∀ entry ∈ fastRow1_8.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.1
abbrev fastRow1_9_checked : fastRow1_9.checked ∧ ∀ entry ∈ fastRow1_9.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.1
abbrev fastRow1_10_checked : fastRow1_10.checked ∧ ∀ entry ∈ fastRow1_10.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.2.1
abbrev fastRow1_11_checked : fastRow1_11.checked ∧ ∀ entry ∈ fastRow1_11.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.2.2.1
abbrev fastRow1_12_checked : fastRow1_12.checked ∧ ∀ entry ∈ fastRow1_12.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.2.2.2.1
abbrev fastRow1_13_checked : fastRow1_13.checked ∧ ∀ entry ∈ fastRow1_13.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.2.2.2.2.1
abbrev fastRow1_14_checked : fastRow1_14.checked ∧ ∀ entry ∈ fastRow1_14.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.2.2.2.2.2.1
abbrev fastRow1_15_checked : fastRow1_15.checked ∧ ∀ entry ∈ fastRow1_15.extensions, entry.2 ∈ fastMasks2 := dk_b172_1.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_16 : FastRow := ⟨2199023255553, [⟨0⟩, ⟨41⟩], [(⟨1⟩, 3298534883331), (⟨30⟩, 604462909809514684350465), (⟨55⟩, 5070602400912953636982855041025), (⟨81⟩, 1329227995787333724543038517653012481), (⟨80⟩, 2658455991571040671627230948758650881)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_17 : FastRow := ⟨281474976710657, [⟨0⟩, ⟨48⟩], [(⟨16⟩, 281479271743489), (⟨23⟩, 282024740913153), (⟨24⟩, 282574505115649), (⟨7⟩, 36310271995674753), (⟨8⟩, 72339069014638849), (⟨80⟩, 79229371440084233697695367169), (⟨88⟩, 20282719088661492050490952777729), (⟨95⟩, 2596188043348670946715519913295873), (⟨64⟩, 5192296858534846075556045015482369), (⟨72⟩, 1329227995784920595270571404902268929), (⟨79⟩, 170141183460469836194597392505448169473)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_18 : FastRow := ⟨36028797018963969, [⟨0⟩, ⟨55⟩], [(⟨7⟩, 36310271995674753), (⟨30⟩, 2417851675258056442118145), (⟨41⟩, 5070602400912953636982855041025), (⟨79⟩, 1329227995785520335849643171886661633), (⟨72⟩, 170141183460469236454089815382548283393)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_19 : FastRow := ⟨72057594037927937, [⟨0⟩, ⟨56⟩], [(⟨24⟩, 72057598349672449), (⟨26⟩, 72057611284905985), (⟨16⟩, 72058693549621249), (⟨8⟩, 72339069014638849), (⟨2⟩, 360287970189639685), (⟨88⟩, 79537647524157740256306659329), (⟨90⟩, 318150590096414788243112853505), (⟨80⟩, 20282410812577562096170463920129), (⟨72⟩, 5192296858539550067070960012361729), (⟨64⟩, 1329227995784915891422608728027824129), (⟨66⟩, 5316911983139663565474262129997512705)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_20 : FastRow := ⟨288230376151711745, [⟨0⟩, ⟨58⟩], [(⟨26⟩, 288230380513787905), (⟨24⟩, 288230393348358145), (⟨2⟩, 360287970189639685), (⟨90⟩, 80466102553837948244594786305), (⟨88⟩, 317222135067166925819052294145), (⟨66⟩, 1329227995784915946979013731270262785), (⟨64⟩, 5316911983139663510350202690982641665)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_21 : FastRow := ⟨18446744073709551617, [⟨0⟩, ⟨64⟩], [(⟨2⟩, 92233720368547758085), (⟨8⟩, 4740813226943354765569), (⟨16⟩, 1208944266358702884323329), (⟨24⟩, 309485028268089142451109889), (⟨26⟩, 1237940057732124348675784705), (⟨32⟩, 79228162532711081671548469249), (⟨34⟩, 316912650075504094465065222145), (⟨40⟩, 20282409603670117169120472465409), (⟨48⟩, 5192296858534846075556045015482369), (⟨56⟩, 1329227995784915891422608728027824129), (⟨58⟩, 5316911983139663510350202690982641665)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_22 : FastRow := ⟨73786976294838206465, [⟨0⟩, ⟨66⟩], [(⟨2⟩, 92233720368547758085), (⟨26⟩, 309485083608321363630096385), (⟨24⟩, 1237940113072356569754107905), (⟨34⟩, 79228162588051313905562025985), (⟨32⟩, 316912650130844326673308975105), (⟨58⟩, 1329227995784915946979013731270262785), (⟨56⟩, 5316911983139663565474262129997512705)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_23 : FastRow := ⟨4722366482869645213697, [⟨0⟩, ⟨72⟩], [(⟨8⟩, 4740813226943354765569), (⟨15⟩, 7083549724304467853313), (⟨7⟩, 609185276290184232566913), (⟨24⟩, 1213648186097498836697089), (⟨16⟩, 309489732187827938370060289), (⟨40⟩, 79228167236630821562700791809), (⟨32⟩, 20282409608374036906821191467009), (⟨56⟩, 5192296858539550067070960012361729), (⟨63⟩, 664613997892462668041758436640161793), (⟨48⟩, 1329227995784920595270571404902268929), (⟨55⟩, 170141183460469236454089815382548283393)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b172_2 :
    (fastRow1_16.checked ∧ ∀ entry ∈ fastRow1_16.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_17.checked ∧ ∀ entry ∈ fastRow1_17.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_18.checked ∧ ∀ entry ∈ fastRow1_18.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_19.checked ∧ ∀ entry ∈ fastRow1_19.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_20.checked ∧ ∀ entry ∈ fastRow1_20.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_21.checked ∧ ∀ entry ∈ fastRow1_21.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_22.checked ∧ ∀ entry ∈ fastRow1_22.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_23.checked ∧ ∀ entry ∈ fastRow1_23.extensions, entry.2 ∈ fastMasks2) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow1_16 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_17 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_18 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_19 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_20 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_21 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_22 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_23 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow1_16_checked : fastRow1_16.checked ∧ ∀ entry ∈ fastRow1_16.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.1
abbrev fastRow1_17_checked : fastRow1_17.checked ∧ ∀ entry ∈ fastRow1_17.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.1
abbrev fastRow1_18_checked : fastRow1_18.checked ∧ ∀ entry ∈ fastRow1_18.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.2.1
abbrev fastRow1_19_checked : fastRow1_19.checked ∧ ∀ entry ∈ fastRow1_19.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.2.2.1
abbrev fastRow1_20_checked : fastRow1_20.checked ∧ ∀ entry ∈ fastRow1_20.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.2.2.2.1
abbrev fastRow1_21_checked : fastRow1_21.checked ∧ ∀ entry ∈ fastRow1_21.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.2.2.2.2.1
abbrev fastRow1_22_checked : fastRow1_22.checked ∧ ∀ entry ∈ fastRow1_22.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.2.2.2.2.2.1
abbrev fastRow1_23_checked : fastRow1_23.checked ∧ ∀ entry ∈ fastRow1_23.extensions, entry.2 ∈ fastMasks2 := dk_b172_2.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_24 : FastRow := ⟨604462909807314587353089, [⟨0⟩, ⟨79⟩], [(⟨30⟩, 604462909809514684350465), (⟨7⟩, 609185276290184232566913), (⟨81⟩, 5070605423227466642559749586945), (⟨55⟩, 1329227995785520335849643171886661633), (⟨48⟩, 170141183460469836194597392505448169473)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_25 : FastRow := ⟨1208925819614629174706177, [⟨0⟩, ⟨80⟩], [(⟨16⟩, 1208944266358702884323329), (⟨17⟩, 1208962713102776593940481), (⟨24⟩, 1213648186097498836697089), (⟨1⟩, 3626777458843887524118531), (⟨8⟩, 310693935640959697899487489), (⟨48⟩, 79229371440084233697695367169), (⟨56⟩, 20282410812577562096170463920129), (⟨57⟩, 40564820416229304577711753134081), (⟨32⟩, 5192296859743753448145129798893569), (⟨40⟩, 1329227995786124798723422788966678529), (⟨41⟩, 2658455991571040671627230948758650881)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_26 : FastRow := ⟨2417851639229258349412353, [⟨0⟩, ⟨81⟩], [(⟨30⟩, 2417851675258056442118145), (⟨1⟩, 3626777458843887524118531), (⟨79⟩, 5070605423227466642559749586945), (⟨41⟩, 1329227995787333724543038517653012481), (⟨40⟩, 2658455991572249597446844478421729281)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_27 : FastRow := ⟨309485009821345068724781057, [⟨0⟩, ⟨88⟩], [(⟨24⟩, 309485028268089142451109889), (⟨26⟩, 309485083608321363630096385), (⟨16⟩, 309489732187827938370060289), (⟨8⟩, 310693935640959697899487489), (⟨2⟩, 1547425049106725343623905285), (⟨56⟩, 79537647524157740256306659329), (⟨58⟩, 317222135067166925819052294145), (⟨48⟩, 20282719088661492050490952777729), (⟨40⟩, 5192297168019837449876664565628929), (⟨32⟩, 1329227996094400882725152133300092929), (⟨34⟩, 5316911983449148501436573327026028545)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_28 : FastRow := ⟨1237940039285380274899124225, [⟨0⟩, ⟨90⟩], [(⟨26⟩, 1237940057732124348675784705), (⟨24⟩, 1237940113072356569754107905), (⟨2⟩, 1547425049106725343623905285), (⟨58⟩, 80466102553837948244594786305), (⟨56⟩, 318150590096414788243112853505), (⟨34⟩, 1329227997022855912189187352359337985), (⟨32⟩, 5316911984377603530900608520315469825)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_29 : FastRow := ⟨79228162514264337593543950337, [⟨0⟩, ⟨96⟩], [(⟨32⟩, 79228162532711081671548469249), (⟨34⟩, 79228162588051313905562025985), (⟨36⟩, 79228162809412242841616252929), (⟨38⟩, 79228163694855958585833160705), (⟨40⟩, 79228167236630821562700791809), (⟨44⟩, 79228238072128081100053413889), (⟨48⟩, 79229371440084233697695367169), (⟨52⟩, 79247505327382675259966619649), (⟨56⟩, 79537647524157740256306659329), (⟨58⟩, 80466102553837948244594786305), (⟨60⟩, 84179922672558780197747294209), (⟨62⟩, 99035203147442108010357325825), (⟨2⟩, 396140812571321687967719751685), (⟨4⟩, 1346878762742493739090247155729), (⟨6⟩, 5149830563427181943580356771905), (⟨8⟩, 20361637766165934761540795236609), (⟨12⟩, 324597781820940991120749564530689), (⟨16⟩, 5192376086697341892868089873235969), (⟨20⟩, 83076828964719756320825534812520449), (⟨24⟩, 1329228075013078387168144653841072129), (⟨26⟩, 5316912062367826005879565834732437505), (⟨28⟩, 21267648011786816480725250558297899009), (⟨30⟩, 85070591809462778380107989452559745025)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_30 : FastRow := ⟨316912650057057350374175801345, [⟨0⟩, ⟨98⟩], [(⟨34⟩, 316912650075504094465065222145), (⟨32⟩, 316912650130844326673308975105), (⟨58⟩, 317222135067166925819052294145), (⟨56⟩, 318150590096414788243112853505), (⟨2⟩, 396140812571321687967719751685), (⟨6⟩, 1584563250285286751870879006785), (⟨4⟩, 5387515050969974956360988622865), (⟨26⟩, 1329228312697565929961157434523254785), (⟨24⟩, 5316912300052313548672578615313956865), (⟨30⟩, 21267648249471304023518263339735056385), (⟨28⟩, 85070592047147265922901002232386289665)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_31 : FastRow := ⟨1267650600228229401496703205377, [⟨0⟩, ⟨100⟩], [(⟨4⟩, 1346878762742493739090247155729), (⟨6⟩, 1584563250285286751870879006785), (⟨2⟩, 6338253001141147007483516026885), (⟨12⟩, 21550060203879899825443954495489), (⟨8⟩, 325786204258654956184652723781889), (⟨20⟩, 5193564509135055857931993033474049), (⟨16⟩, 83078017387157470285889437970792449), (⟨28⟩, 1329229263435516101133208557251985409), (⟨30⟩, 5316913250790263719844629738898325505), (⟨24⟩, 21267649200209254194690314461205495809), (⟨26⟩, 85070592997885216094073053354712367105)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b172_3 :
    (fastRow1_24.checked ∧ ∀ entry ∈ fastRow1_24.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_25.checked ∧ ∀ entry ∈ fastRow1_25.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_26.checked ∧ ∀ entry ∈ fastRow1_26.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_27.checked ∧ ∀ entry ∈ fastRow1_27.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_28.checked ∧ ∀ entry ∈ fastRow1_28.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_29.checked ∧ ∀ entry ∈ fastRow1_29.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_30.checked ∧ ∀ entry ∈ fastRow1_30.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_31.checked ∧ ∀ entry ∈ fastRow1_31.extensions, entry.2 ∈ fastMasks2) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow1_24 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_25 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_26 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_27 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_28 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_29 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_30 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_31 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow1_24_checked : fastRow1_24.checked ∧ ∀ entry ∈ fastRow1_24.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.1
abbrev fastRow1_25_checked : fastRow1_25.checked ∧ ∀ entry ∈ fastRow1_25.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.1
abbrev fastRow1_26_checked : fastRow1_26.checked ∧ ∀ entry ∈ fastRow1_26.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.2.1
abbrev fastRow1_27_checked : fastRow1_27.checked ∧ ∀ entry ∈ fastRow1_27.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.2.2.1
abbrev fastRow1_28_checked : fastRow1_28.checked ∧ ∀ entry ∈ fastRow1_28.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.2.2.2.1
abbrev fastRow1_29_checked : fastRow1_29.checked ∧ ∀ entry ∈ fastRow1_29.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.2.2.2.2.1
abbrev fastRow1_30_checked : fastRow1_30.checked ∧ ∀ entry ∈ fastRow1_30.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.2.2.2.2.2.1
abbrev fastRow1_31_checked : fastRow1_31.checked ∧ ∀ entry ∈ fastRow1_31.extensions, entry.2 ∈ fastMasks2 := dk_b172_3.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_32 : FastRow := ⟨5070602400912917605986812821505, [⟨0⟩, ⟨102⟩], [(⟨45⟩, 5070602400912919892970998595585), (⟨41⟩, 5070602400912953636982855041025), (⟨79⟩, 5070605423227466642559749586945), (⟨75⟩, 5070641124318077137077565128705), (⟨6⟩, 5149830563427181943580356771905), (⟨4⟩, 5387515050969974956360988622865), (⟨2⟩, 6338253001141147007483516026885), (⟨30⟩, 1329233066387316785821413048166907905), (⟨28⟩, 5316917053742064404532834228202635265), (⟨26⟩, 21267653003161054879378518951365443585), (⟨24⟩, 85070596800837016778761257844771651585)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_33 : FastRow := ⟨20282409603651670423947251286017, [⟨0⟩, ⟨104⟩], [(⟨40⟩, 20282409603670117169120472465409), (⟨32⟩, 20282409608374036906821191467009), (⟨56⟩, 20282410812577562096170463920129), (⟨48⟩, 20282719088661492050490952777729), (⟨8⟩, 20361637766165934761540795236609), (⟨12⟩, 21550060203879899825443954495489), (⟨4⟩, 344800963262078397207103271862289), (⟨24⟩, 5212579268138479298954443597283329), (⟨28⟩, 83097032146160893726911888787243009), (⟨16⟩, 1329248278194519524574231007531696129), (⟨20⟩, 21267668214968257618131336911737847809)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_34 : FastRow := ⟨324518553658426726783156020576257, [⟨0⟩, ⟨108⟩], [(⟨12⟩, 324597781820940991120749564530689), (⟨8⟩, 325786204258654956184652723781889), (⟨4⟩, 344800963262078397207103271862289), (⟨28⟩, 5516815412193254355313652618231809), (⟨24⟩, 83401268290215668783271097304875009), (⟨20⟩, 1329552514338574299630590216301969409), (⟨16⟩, 21267972451112312393187696120506155009)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_35 : FastRow := ⟨5192296858534827628530496329220097, [⟨0⟩, ⟨112⟩], [(⟨48⟩, 5192296858534846075556045015482369), (⟨56⟩, 5192296858539550067070960012361729), (⟨32⟩, 5192296859743753448145129798893569), (⟨40⟩, 5192297168019837449876664565628929), (⟨16⟩, 5192376086697341892868089873235969), (⟨20⟩, 5193564509135055857931993033474049), (⟨24⟩, 5212579268138479298954443597283329), (⟨28⟩, 5516815412193254355313652618231809), (⟨4⟩, 88269046595092069685018437596741649), (⟨8⟩, 1334420292643450700532337556609564929), (⟨12⟩, 21272840229417188794089443460814737409)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_36 : FastRow := ⟨83076749736557242056487941267521537, [⟨0⟩, ⟨116⟩], [(⟨20⟩, 83076828964719756320825534812520449), (⟨16⟩, 83078017387157470285889437970792449), (⟨28⟩, 83097032146160893726911888787243009), (⟨24⟩, 83401268290215668783271097304875009), (⟨4⟩, 88269046595092069685018437596741649), (⟨12⟩, 1412304745521473114960295001547870209), (⟨8⟩, 21350724682295211208517400905753035009)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_37 : FastRow := ⟨1329227995784915872903807060280344577, [⟨0⟩, ⟨120⟩], [(⟨56⟩, 1329227995784915891422608728027824129), (⟨58⟩, 1329227995784915946979013731270262785), (⟨48⟩, 1329227995784920595270571404902268929), (⟨49⟩, 1329227995784925317637335749524193281), (⟨54⟩, 1329227995785218104376725116083503105), (⟨55⟩, 1329227995785520335849643171886661633), (⟨40⟩, 1329227995786124798723422788966678529), (⟨41⟩, 1329227995787333724543038517653012481), (⟨46⟩, 1329227995862287125359213696205717505), (⟨47⟩, 1329227995939658377814620332131090433), (⟨32⟩, 1329227996094400882725152133300092929), (⟨34⟩, 1329227997022855912189187352359337985), (⟨24⟩, 1329228075013078387168144653841072129), (⟨25⟩, 1329228154241240901432482247401799681), (⟨26⟩, 1329228312697565929961157434523254785), (⟨28⟩, 1329229263435516101133208557251985409), (⟨30⟩, 1329233066387316785821413048166907905), (⟨31⟩, 1329238136989717698739019036053471233), (⟨16⟩, 1329248278194519524574231007531696129), (⟨20⟩, 1329552514338574299630590216301969409), (⟨8⟩, 1334420292643450700532337556609564929), (⟨12⟩, 1412304745521473114960295001547870209), (⟨1⟩, 3987683987354747618711421180841033731), (⟨2⟩, 6646139978924579364519035301401722885), (⟨4⟩, 22596875928343569839364720024765857809), (⟨6⟩, 86399819726019531738747458918222397505), (⟨7⟩, 171470411456254147604591110776164450433)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_38 : FastRow := ⟨2658455991569831745807614120560689153, [⟨0⟩, ⟨121⟩], [(⟨41⟩, 2658455991571040671627230948758650881), (⟨40⟩, 2658455991572249597446844478421729281), (⟨1⟩, 3987683987354747618711421180841033731), (⟨7⟩, 87729047721804447611651265978502742145), (⟨6⟩, 172799639452039063477494917836444794945)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_39 : FastRow := ⟨5316911983139663491615228241121378305, [⟨0⟩, ⟨122⟩], [(⟨58⟩, 5316911983139663510350202690982641665), (⟨56⟩, 5316911983139663565474262129997512705), (⟨34⟩, 5316911983449148501436573327026028545), (⟨32⟩, 5316911984377603530900608520315469825), (⟨26⟩, 5316912062367826005879565834732437505), (⟨24⟩, 5316912300052313548672578615313956865), (⟨30⟩, 5316913250790263719844629738898325505), (⟨28⟩, 5316917053742064404532834228202635265), (⟨2⟩, 6646139978924579364519035301401722885), (⟨6⟩, 26584559915698317458076141205606891585), (⟨4⟩, 90387503713374279357458880099063431185)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b172_4 :
    (fastRow1_32.checked ∧ ∀ entry ∈ fastRow1_32.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_33.checked ∧ ∀ entry ∈ fastRow1_33.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_34.checked ∧ ∀ entry ∈ fastRow1_34.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_35.checked ∧ ∀ entry ∈ fastRow1_35.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_36.checked ∧ ∀ entry ∈ fastRow1_36.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_37.checked ∧ ∀ entry ∈ fastRow1_37.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_38.checked ∧ ∀ entry ∈ fastRow1_38.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_39.checked ∧ ∀ entry ∈ fastRow1_39.extensions, entry.2 ∈ fastMasks2) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow1_32 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_33 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_34 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_35 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_36 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_37 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_38 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_39 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow1_32_checked : fastRow1_32.checked ∧ ∀ entry ∈ fastRow1_32.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.1
abbrev fastRow1_33_checked : fastRow1_33.checked ∧ ∀ entry ∈ fastRow1_33.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.1
abbrev fastRow1_34_checked : fastRow1_34.checked ∧ ∀ entry ∈ fastRow1_34.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.2.1
abbrev fastRow1_35_checked : fastRow1_35.checked ∧ ∀ entry ∈ fastRow1_35.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.2.2.1
abbrev fastRow1_36_checked : fastRow1_36.checked ∧ ∀ entry ∈ fastRow1_36.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.2.2.2.1
abbrev fastRow1_37_checked : fastRow1_37.checked ∧ ∀ entry ∈ fastRow1_37.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.2.2.2.2.1
abbrev fastRow1_38_checked : fastRow1_38.checked ∧ ∀ entry ∈ fastRow1_38.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.2.2.2.2.2.1
abbrev fastRow1_39_checked : fastRow1_39.checked ∧ ∀ entry ∈ fastRow1_39.extensions, entry.2 ∈ fastMasks2 := dk_b172_4.2.2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_40 : FastRow := ⟨21267647932558653966460912964485513217, [⟨0⟩, ⟨124⟩], [(⟨28⟩, 21267648011786816480725250558297899009), (⟨30⟩, 21267648249471304023518263339735056385), (⟨24⟩, 21267649200209254194690314461205495809), (⟨26⟩, 21267653003161054879378518951365443585), (⟨20⟩, 21267668214968257618131336911737847809), (⟨16⟩, 21267972451112312393187696120506155009), (⟨12⟩, 21272840229417188794089443460814737409), (⟨8⟩, 21350724682295211208517400905753035009), (⟨4⟩, 22596875928343569839364720024765857809), (⟨6⟩, 26584559915698317458076141205606891585), (⟨2⟩, 106338239662793269832304564822427566085)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_41 : FastRow := ⟨85070591730234615865843651857942052865, [⟨0⟩, ⟨126⟩], [(⟨30⟩, 85070591809462778380107989452559745025), (⟨28⟩, 85070592047147265922901002232386289665), (⟨29⟩, 85070592364059915979958352606830526465), (⟨26⟩, 85070592997885216094073053354712367105), (⟨27⟩, 85070594265535816322302454851482681345), (⟨24⟩, 85070596800837016778761257844771651585), (⟨6⟩, 86399819726019531738747458918222397505), (⟨7⟩, 87729047721804447611651265978502742145), (⟨4⟩, 90387503713374279357458880099063431185), (⟨2⟩, 106338239662793269832304564822427566085), (⟨1⟩, 255211775190703847597530955573826158595)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow1_42 : FastRow := ⟨170141183460469231731687303715884105729, [⟨0⟩, ⟨127⟩], [(⟨55⟩, 170141183460469236454089815382548283393), (⟨48⟩, 170141183460469836194597392505448169473), (⟨7⟩, 171470411456254147604591110776164450433), (⟨6⟩, 172799639452039063477494917836444794945), (⟨1⟩, 255211775190703847597530955573826158595)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRows1 : List FastRow := [
  fastRow1_0,
  fastRow1_1,
  fastRow1_2,
  fastRow1_3,
  fastRow1_4,
  fastRow1_5,
  fastRow1_6,
  fastRow1_7,
  fastRow1_8,
  fastRow1_9,
  fastRow1_10,
  fastRow1_11,
  fastRow1_12,
  fastRow1_13,
  fastRow1_14,
  fastRow1_15,
  fastRow1_16,
  fastRow1_17,
  fastRow1_18,
  fastRow1_19,
  fastRow1_20,
  fastRow1_21,
  fastRow1_22,
  fastRow1_23,
  fastRow1_24,
  fastRow1_25,
  fastRow1_26,
  fastRow1_27,
  fastRow1_28,
  fastRow1_29,
  fastRow1_30,
  fastRow1_31,
  fastRow1_32,
  fastRow1_33,
  fastRow1_34,
  fastRow1_35,
  fastRow1_36,
  fastRow1_37,
  fastRow1_38,
  fastRow1_39,
  fastRow1_40,
  fastRow1_41,
  fastRow1_42]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastRows1_masks : fastRows1.map FastRow.mask = fastMasks1 := rfl

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b172_5 :
    (fastRow1_40.checked ∧ ∀ entry ∈ fastRow1_40.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_41.checked ∧ ∀ entry ∈ fastRow1_41.extensions, entry.2 ∈ fastMasks2) ∧
    (fastRow1_42.checked ∧ ∀ entry ∈ fastRow1_42.extensions, entry.2 ∈ fastMasks2) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow1_40 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_41 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow1_42 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow1_40_checked : fastRow1_40.checked ∧ ∀ entry ∈ fastRow1_40.extensions, entry.2 ∈ fastMasks2 := dk_b172_5.1
abbrev fastRow1_41_checked : fastRow1_41.checked ∧ ∀ entry ∈ fastRow1_41.extensions, entry.2 ∈ fastMasks2 := dk_b172_5.2.1
abbrev fastRow1_42_checked : fastRow1_42.checked ∧ ∀ entry ∈ fastRow1_42.extensions, entry.2 ∈ fastMasks2 := dk_b172_5.2.2

set_option maxRecDepth 30000 in
theorem fastRows1_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows1 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_0_checked.1, fun e he => fastMasks2_subset (fastRow1_0_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_1_checked.1, fun e he => fastMasks2_subset (fastRow1_1_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_2_checked.1, fun e he => fastMasks2_subset (fastRow1_2_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_3_checked.1, fun e he => fastMasks2_subset (fastRow1_3_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_4_checked.1, fun e he => fastMasks2_subset (fastRow1_4_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_5_checked.1, fun e he => fastMasks2_subset (fastRow1_5_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_6_checked.1, fun e he => fastMasks2_subset (fastRow1_6_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_7_checked.1, fun e he => fastMasks2_subset (fastRow1_7_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_8_checked.1, fun e he => fastMasks2_subset (fastRow1_8_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_9_checked.1, fun e he => fastMasks2_subset (fastRow1_9_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_10_checked.1, fun e he => fastMasks2_subset (fastRow1_10_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_11_checked.1, fun e he => fastMasks2_subset (fastRow1_11_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_12_checked.1, fun e he => fastMasks2_subset (fastRow1_12_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_13_checked.1, fun e he => fastMasks2_subset (fastRow1_13_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_14_checked.1, fun e he => fastMasks2_subset (fastRow1_14_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_15_checked.1, fun e he => fastMasks2_subset (fastRow1_15_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_16_checked.1, fun e he => fastMasks2_subset (fastRow1_16_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_17_checked.1, fun e he => fastMasks2_subset (fastRow1_17_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_18_checked.1, fun e he => fastMasks2_subset (fastRow1_18_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_19_checked.1, fun e he => fastMasks2_subset (fastRow1_19_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_20_checked.1, fun e he => fastMasks2_subset (fastRow1_20_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_21_checked.1, fun e he => fastMasks2_subset (fastRow1_21_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_22_checked.1, fun e he => fastMasks2_subset (fastRow1_22_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_23_checked.1, fun e he => fastMasks2_subset (fastRow1_23_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_24_checked.1, fun e he => fastMasks2_subset (fastRow1_24_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_25_checked.1, fun e he => fastMasks2_subset (fastRow1_25_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_26_checked.1, fun e he => fastMasks2_subset (fastRow1_26_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_27_checked.1, fun e he => fastMasks2_subset (fastRow1_27_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_28_checked.1, fun e he => fastMasks2_subset (fastRow1_28_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_29_checked.1, fun e he => fastMasks2_subset (fastRow1_29_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_30_checked.1, fun e he => fastMasks2_subset (fastRow1_30_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_31_checked.1, fun e he => fastMasks2_subset (fastRow1_31_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_32_checked.1, fun e he => fastMasks2_subset (fastRow1_32_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_33_checked.1, fun e he => fastMasks2_subset (fastRow1_33_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_34_checked.1, fun e he => fastMasks2_subset (fastRow1_34_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_35_checked.1, fun e he => fastMasks2_subset (fastRow1_35_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_36_checked.1, fun e he => fastMasks2_subset (fastRow1_36_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_37_checked.1, fun e he => fastMasks2_subset (fastRow1_37_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_38_checked.1, fun e he => fastMasks2_subset (fastRow1_38_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_39_checked.1, fun e he => fastMasks2_subset (fastRow1_39_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_40_checked.1, fun e he => fastMasks2_subset (fastRow1_40_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_41_checked.1, fun e he => fastMasks2_subset (fastRow1_41_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow1_42_checked.1, fun e he => fastMasks2_subset (fastRow1_42_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight
end M172
