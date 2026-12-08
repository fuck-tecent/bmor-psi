import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P32
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P35
import Mathlib.Data.ZMod.Aut
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M897
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem three_quartet_quotient_maps_le {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (hs : Nat.card (blockSystem U B) = 3) :
    ∃ V : Subgroup (Perm (Fin 6)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((8/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  obtain ⟨V,D,h⟩ := three_quartet_character_count U hB hsize hs
  let d := Nat.card U
  let C := 2^d*3^d
  refine ⟨V,D*C,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hc,h₂,h₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul h₂ h₃).trans_eq
    dsimp only [C]
    ring
  have hnat : Nat.card (OrbitQuotientMap J U) ≤
      (D*C)*(A₂*A₃)*Nat.card (OrbitQuotientMap J V) := by
    have hh := h b M₂ M₃ J hc
    rw [mul_assoc D M₂ M₃] at hh
    apply (hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hweight))).trans_eq
    ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hnat
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint)
      (by positivity)) (by positivity))

def ThreeQuartetLocalAction (U : Subgroup (Perm (Fin 12))) : Prop :=
  ∃ (h : IsPretransitive U (Fin 12)) (x : Fin 12),
    letI := h
    ∃ B : Set (Fin 12), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 3

def HasThreeQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, ThreeQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_three_quartet_row (U : Subgroup (Perm (Fin 12)))
    (hU : ThreeQuartetLocalAction U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨h,x,B,hB,hr,hs⟩ := hU
  let := h
  obtain ⟨V,D,hcomp⟩ := three_quartet_quotient_maps_le U hB hr hs
  obtain ⟨K,hK,hrow⟩ := three_quartet_marked_comparison U V D hcomp
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 12).eventually hrow, eventually_ge_atTop 24,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-12
  have hnb : b+12 = n := by dsimp [b]; omega
  have hbn : b+6 < n := by omega
  have hb : n ≤ 2*b := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+12) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  have hsimp : (Nat.card (Subgroup (Perm (Fin (b+6)))):ℝ)/subgroupCountBenchmark (b+6) =
      (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+6) := by simp [subgroupFamilyRatio]
  rw [hsimp] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

theorem three_quartet_recurrence :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasThreeQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := {U : Subgroup (Perm (Fin 12)) // ThreeQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => fixed_three_quartet_row t.val t.property
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasThreeQuartetOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M897

section M914
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

theorem quartet_cubic_core_card_eq_three_of_same_kernels {A D Q I : Type}
    [Group A] [Group D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (f : D →* Perm (Fin 3))
    (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (htrans : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hN : quartetCubicCore ρ f ≠ ⊥) (i₀ : I)
    (hsame : ∀ i : I, (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f i₀).ker) :
    Nat.card (quartetCubicCore ρ f) = 3 := by
  let c := quartetCubicCoordinate ρ f i₀
  have hc : Function.Injective c := by
    apply (injective_iff_map_eq_one c).mpr
    intro u hu
    apply WreathProduct.pi_kernelCoordinate_injective hρ (Perm.sign.comp f)
    funext i
    apply Subtype.ext
    change quartetCubicCoordinate ρ f i u = quartetCubicCoordinate ρ f i 1
    rw [map_one]
    have hm : u ∈ c.ker := hu
    exact show u ∈ (quartetCubicCoordinate ρ f i).ker from (hsame i).symm ▸ hm
  calc
    Nat.card (quartetCubicCore ρ f) = Nat.card c.range := Nat.card_congr (MonoidHom.ofInjective hc).toEquiv
    _ = 3 := quartet_cubic_coordinate_card ρ f hρ hf htrans hN i₀

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)

theorem four_quartet_character_count_of_trivial_cubic_core
    (hsize : Nat.card B = 4) (hs : Nat.card (blockSystem U B) = 4)
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype = ⊥) :
    ∃ V : Subgroup (Perm (Fin 4)), ∃ D : ℕ, ∀ (b M₂ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^4*Nat.card (OrbitQuotientMap J V) := by
  classical
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hsep := quartet_binary_separates U hB hsize
    (four_quartet_translation_dual_uniform_of_trivial_cubic_core U hB hsize hs hN)
  let f := fourQuartetTopPermutation U hB hsize hs
  have hf : Function.Injective f := fourQuartetTopPermutation_injective U hB hsize hs hN
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  refine ⟨f.range,D,fun b M₂ J hc => ?_⟩
  have h := quotient_maps_le_of_exterior_character_bound π (QuotientGroup.mk'_surjective K) J hsep
    (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact hc _ hle (hi.trans hR))
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  exact h

end Erdos1162
end M914

section M926
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem six_quartet_translation_dual_uniform (hs : Nat.card (blockSystem U B) = 6) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let P : Sylow 3 R := Classical.choice inferInstance
  have hd : 3^1 ∣ Nat.card (blockSystem U B) := hs ▸ (by decide : 3^1 ∣ 6)
  have hp (i : blockSystem U B) : Nat.card (orbit P i) ∣ Nat.card (blockSystem U B) := by
    rw [sylow_three_orbit_card_of_card_six P hs i,hs]
    decide
  have h := quartet_translation_dual_uniform_of_sylow_orbit_dvd U hB hsize hd P hp
  simpa only [hs,pow_one,Nat.reduceDiv] using h

theorem six_quartet_ternary_ambient_dual_uniform (hs : Nat.card (blockSystem U B) = 6) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let φ := quartetSignWreath U hB hsize
  let : MulAction T (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom φ)
  let : IsPretransitive T (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨QuotientGroup.mk' N a,ha⟩⟩

  exact (exists_two_ternary_cycle_seeds_of_card_six T (blockSystem U B) hs).elim fun g hg =>
    hg.elim fun seeds hcover =>
      SubrepresentationsGeneratedByAtMost.dual_wreathCoordinateRepresentation φ
        quartetTernaryRepresentation g ((isSeeds_toPerm_iff _ seeds).mpr fun i =>
          (hcover i).imp fun j => Exists.imp fun n hn => by
            change (wreathTopHom φ (g^n)) • seeds j = i at hn
            rw [map_pow] at hn
            exact hn)

include hB in

theorem six_quartet_quotient_maps_le (hsize : Nat.card B = 4) (hs : Nat.card (blockSystem U B) = 6) :
    ∃ V : Subgroup (Perm (Fin 12)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((16/15:ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  have hlabels : 2 * Nat.card (blockSystem U B) = 12 := by rw [hs]
  obtain ⟨V,D,h⟩ := quartet_character_count_of_dual_bounds U hB hsize hlabels
    (six_quartet_translation_dual_uniform U hB hsize hs)
    (six_quartet_ternary_ambient_dual_uniform U hB hsize hs)
  let d := Nat.card U
  let C := 2^d*3^d
  refine ⟨V,D*C^2,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hc,h₂,h₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul h₂ h₃).trans_eq
    dsimp only [C]
    ring
  have hnat : Nat.card (OrbitQuotientMap J U) ≤
      (D*C^2)*(A₂*A₃)^2*Nat.card (OrbitQuotientMap J V) := by
    calc
      _ ≤ D*M₂^2*M₃^2*Nat.card (OrbitQuotientMap J V) := h b M₂ M₃ J hc
      _ = D*(M₂*M₃)^2*Nat.card (OrbitQuotientMap J V) := by ring
      _ ≤ D*(C*(A₂*A₃))^2*Nat.card (OrbitQuotientMap J V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hweight 2))
      _ = _ := by ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C^2:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)^2*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hnat
  have hjoint' : ((A₂*A₃:ℕ):ℝ)^2 ≤ (2:ℝ)^((16/15:ℝ)*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^2 :=
        pow_le_pow_left₀ (by positivity)
          (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) 2
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        push_cast
        ring
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hjoint' (by positivity)) (by positivity))

theorem six_quartet_recurrence :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasSixQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  apply six_quartet_recurrence_of_comparison
  intro U hU
  obtain ⟨h,x,B,hB,hsize,hs⟩ := hU
  let := h
  exact six_quartet_quotient_maps_le U hB hsize hs

end Erdos1162
end M926

section M929
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem five_count_ratio_eq_total (n : ℕ) :
    ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

theorem five_power_floor_le (b : ℕ) :
    (5:ℝ)^(b/5) ≤ (2:ℝ)^((7/15:ℝ)*b) := by
  have h : (5:ℝ) ≤ (2:ℝ)^(7/3:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity)
      (by norm_num : (0:ℝ) < 3)).mp
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  apply (pow_le_pow_left₀ (by norm_num) h _).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdiv : ((b/5:ℕ):ℝ) ≤ (b:ℝ)/5 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 5)).mpr
    exact_mod_cast Nat.div_mul_le_self b 5
  linarith

private theorem five_affine_pointing_budget (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+5).descFactorial 5:ℝ)*((D:ℝ)*(5:ℝ)^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
          subgroupCountBenchmark (b+5) ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
  obtain ⟨K,hK,hbudget⟩ :=
    strict_width_cold_budget 5 D (7/15) (Nat.cast_nonneg D) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  calc
    _ ≤ ((b+5).descFactorial 5:ℝ)*((D:ℝ)*(2:ℝ)^((7/15:ℝ)*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+5) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (five_power_floor_le b) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ K*(2:ℝ)^(-(1/60:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b := by
      rw [← five_count_ratio_eq_total]
      norm_num at hb ⊢
      simpa only [mul_assoc] using hb
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg ..)
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem five_comparator_pointing_budget (v E : ℕ) (hv : v ≤ 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop, (b+v)/2+1 ≤ (b+5)/2 →
      ((b+5).descFactorial 5:ℝ)*((E:ℝ)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v)) /
          subgroupCountBenchmark (b+5) ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
  let d := 5-v
  let C : ℝ := 4*(2:ℝ)^(1/2:ℝ)*(2:ℝ)^(d+2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(E:ℝ)*C*(7:ℝ)^7,by positivity,?_⟩
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 6 7 (c := 1/4)
    (by norm_num)] with b hpoly hk
  have hn : b+v+d = b+5 := by dsimp [d]; omega
  have hdegree : d+2+v = 7 := by dsimp [d]; omega
  have hfactor : ((b+5).descFactorial 5:ℝ) =
      ((b+v).descFactorial v:ℝ)*((b+5).descFactorial d:ℝ) := by
    have h := (Nat.descFactorial_mul_descFactorial (n := b+5)
      (show d ≤ 5 by dsimp [d]; omega)).symm
    rw [show b+5-d = b+v by omega, show 5-d=v by dsimp [d]; omega] at h
    exact_mod_cast h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+6:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (by omega : b+v ≤ b+6) v)
  have hpoint : ((b+5).descFactorial d:ℝ)*subgroupCountBenchmark (b+v) /
      subgroupCountBenchmark (b+5) ≤ C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b) := by
    have hraw := benchmark_pointing_le_of_half_difference (b+v) d 1 (by rwa [hn])
    rw [hn] at hraw
    have hexp : (2:ℝ)^(-(1/4:ℝ)*((b+v:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/4:ℝ)*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) v]
    have hcast : (((b+5:ℕ):ℝ)+1) = ((b+6:ℕ):ℝ) := by push_cast; ring
    norm_num only [Nat.cast_one, show ((1:ℝ)+1)/4 = 1/2 by norm_num] at hraw
    rw [hcast,mul_pow] at hraw
    apply hraw.trans
    dsimp only [C]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcoeff : ((b+v).descFactorial v:ℝ)*
      (C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b)) ≤
      C*((7:ℝ)^7*(2:ℝ)^(-(1/64:ℝ)*b)) := by
    have hsmall : ((b+6:ℕ):ℝ)^7*(2:ℝ)^(-(1/4:ℝ)*b) ≤
        (7:ℝ)^7*(2:ℝ)^(-(1/8:ℝ)*b) := by
      have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/4:ℝ)*b))
      rw [mul_assoc,← Real.rpow_add (by norm_num),
        show (1/4:ℝ)*b/2+-(1/4:ℝ)*b = -(1/8:ℝ)*b by ring] at h
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using h
    calc
      _ ≤ ((b+6:ℕ):ℝ)^v*(C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b)) :=
        mul_le_mul_of_nonneg_right hdesc (by positivity)
      _ = C*(((b+6:ℕ):ℝ)^7*(2:ℝ)^(-(1/4:ℝ)*b)) := by
        rw [← hdegree,pow_add]
        ring
      _ ≤ C*((7:ℝ)^7*(2:ℝ)^(-(1/8:ℝ)*b)) := mul_le_mul_of_nonneg_left hsmall hC
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [Nat.cast_nonneg (α := ℝ) b]
  calc
    _ = ((E:ℝ)*(((b+v).descFactorial v:ℝ)*
        (((b+5).descFactorial d:ℝ)*subgroupCountBenchmark (b+v)/subgroupCountBenchmark (b+5))))*
        (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) := by
      rw [hfactor, ← five_count_ratio_eq_total]
      field_simp [(subgroupCountBenchmark_pos (b+v)).ne']
    _ ≤ ((E:ℝ)*(((b+v).descFactorial v:ℝ)*
        (C*((b+6:ℕ):ℝ)^(d+2)*(2:ℝ)^(-(1/4:ℝ)*b))))*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpoint (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (familyRatio_nonneg ..)
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _))
      (familyRatio_nonneg ..)).trans_eq (by ring)

private theorem five_additive_count_deletion
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) {v : ℕ} (hv : v ≤ 4) (D E : ℕ)
    (hcount : ∀ b : ℕ, Nat.card {H : Subgroup (Perm (Fin (b+5))) // P (b+5) H} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop, (b+v)/2+1 ≤ (b+5)/2 →
      subgroupFamilyRatio (b+5) (P (b+5)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*((fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v)) := by
  obtain ⟨A,hA,hleft⟩ := five_affine_pointing_budget D
  obtain ⟨B,hB,hright⟩ := five_comparator_pointing_budget v E hv
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hleft,hright] with b ha hb hk
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcount b))
    (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add, add_div]
  apply (add_le_add ha (hb hk)).trans
  rw [mul_add, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))

private theorem five_shifted_forward_rate :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-(1/64:ℝ)*((n-5:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
  filter_upwards [eventually_ge_atTop 10,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)]
    with n hnge hdecay
  have hdecay' : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128:ℝ)*n = -((1/128:ℝ)/2)*n by ring] at h
  have hexp : (2:ℝ)^(-(1/64:ℝ)*((n-5:ℕ):ℝ)) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*((n-5:ℕ):ℝ) by exact_mod_cast (show n ≤ 2*(n-5) by omega)]
  apply hexp.trans
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).mpr
  rw [mul_comm]
  norm_num at hdecay' ⊢
  exact hdecay'

theorem five_additive_count_forward_row
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) {v : ℕ} (hv : v ≤ 4) (D E : ℕ)
    (hcount : ∀ b : ℕ, Nat.card {H : Subgroup (Perm (Fin (b+5))) // P (b+5) H} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, (n-5+v)/2+1 ≤ n/2 →
      subgroupFamilyRatio n (P n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := five_additive_count_deletion P hv D E hcount
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 5).eventually hrow, eventually_ge_atTop 5,
    five_shifted_forward_rate] with n hn hnge hrate hk
  let b := n-5
  have hnb : b+5 = n := by dsimp [b]; omega
  have hsingle (m : ℕ) (hm : m < n) :
      (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m ≤ ∑ j ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr hm)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b+(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+v) ≤ 2*∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    (add_le_add (hsingle b (by omega)) (hsingle (b+v) (by omega))).trans_eq (by ring)
  have hn' := hn (show (b+v)/2+1 ≤ (b+5)/2 by rwa [hnb])
  change subgroupFamilyRatio (b+5) (P (b+5)) ≤ _ at hn'
  rw [hnb] at hn'
  exact hn'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hrate hK) hsum
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)).trans_eq (by ring))

private theorem card_five_additive_quotient_comparison_of_sum (b : ℕ) {v Z : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V))
    (hsum : ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) ≤ Z) :
    Nat.card {H : Subgroup (Perm (Fin (b+5))) // ∃ u, InducesLocalAction H u U} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + E*Z) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b 5 U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
  simp only [Nat.cast_id]
  rw [mul_comm ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) (D*5^(b/5))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left E hsum) _

private theorem card_five_additive_quotient_comparison (b : ℕ) {v : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    Nat.card {H : Subgroup (Perm (Fin (b+5))) // ∃ u, InducesLocalAction H u U} ≤
      (b+5).descFactorial 5 * (D*5^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b + E*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) (b+v)) := by
  apply card_five_additive_quotient_comparison_of_sum b U V D E hcomp
  have ht := orbitQuotientMap_tail_le b v 0 0 V
  rw [show b+(0+1)*v = b+v by omega] at ht
  simpa using ht

theorem five_additive_quotient_comparison_forward_row {v : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ) (hv : v ≤ 3)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := five_additive_count_forward_row (fun _ H => ∃ u, InducesLocalAction H u U)
    (hv.trans (by decide)) D E (fun b => card_five_additive_quotient_comparison b U V D E (hcomp b))
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow,eventually_ge_atTop 5] with n hn hsize
  exact hn (by omega)

theorem five_additive_quotient_comparison_even_forward_row {v : ℕ}
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin v))) (D E : ℕ) (hv : v ≤ 4)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨K,hK,hrow⟩ := five_additive_count_forward_row (fun _ H => ∃ u, InducesLocalAction H u U)
    hv D E (fun b => card_five_additive_quotient_comparison b U V D E (hcomp b))
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow,eventually_ge_atTop 5] with n hn hsize
  rintro ⟨m,hm⟩
  exact hn (by omega)

theorem five_additive_quotient_comparison_marked_predecessor
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin 4))) (D E : ℕ)
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hmark : ∀ n H, (∃ u, InducesLocalAction H u V) → P n H)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*5^(b/5)+E*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * (∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m) +
          (64*(E:ℝ))*((n+1:ℕ):ℝ)^8*(2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ))*
            subgroupFamilyRatio (n-1) (P (n-1)) := by
  obtain ⟨K,hK,hbudget⟩ := five_affine_pointing_budget D
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 5).eventually hbudget, eventually_ge_atTop 5,
    five_shifted_forward_rate] with n hb hn hrate
  let b := n-5
  let m := b+4
  have hnb : b+5 = n := by dsimp [b]; omega
  have hm : m = n-1 := by dsimp [m]; omega
  have hsucc : m+1 = n := by dsimp [m]; omega
  let u : Fin 4 ↪ Fin m := Fin.castLEEmb (by dsimp [m]; omega)
  have hsum : ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) ≤
      Nat.card {H : Subgroup (Perm (Fin m)) // P m H} := by
    rw [← card_inducesLocalAction u V]
    exact Nat.card_le_card_of_injective
      (fun H : {H // InducesLocalAction H u V} => (⟨H.val,hmark m H.val ⟨u,H.property⟩⟩ :
        {H : Subgroup (Perm (Fin m)) // P m H}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun Z : {H : Subgroup (Perm (Fin m)) // P m H} => Z.val) h))
  have hcount := card_five_additive_quotient_comparison_of_sum b U V D E (hcomp b) hsum
  rw [hnb] at hcount
  have hdirect : ((b+5).descFactorial 5:ℝ)*((D:ℝ)*(5:ℝ)^(b/5)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b) /
        subgroupCountBenchmark (b+5) ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ j ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j := by
    apply hb.trans
    rw [mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrate hK)
      (Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _)
        (Finset.mem_range.mpr (by omega : b < n)))
      (familyRatio_nonneg ..) (by positivity)
  have hcast : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by
    rw [← hsucc]
    push_cast
    ring
  have hbench : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*(m:ℝ)) := by
    simpa only [hsucc,hcast] using benchmark_predecessor_div_le_parity m
  have hdesc : ((b+5).descFactorial 5:ℝ) ≤ ((n+1:ℕ):ℝ)^5 := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+5) 5).trans
      (Nat.pow_le_pow_left (by omega : b+5 ≤ n+1) 5)
  have hcompare : ((b+5).descFactorial 5:ℝ)*
        ((E:ℝ)*Nat.card {H : Subgroup (Perm (Fin m)) // P m H}) /
          subgroupCountBenchmark (b+5) ≤
      (64*(E:ℝ))*((n+1:ℕ):ℝ)^8*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*(m:ℝ))*
        subgroupFamilyRatio m (P m) := by
    rw [hnb]
    calc
      _ = ((E:ℝ)*((n.descFactorial 5:ℝ)*
            (subgroupCountBenchmark m/subgroupCountBenchmark n)))*
            subgroupFamilyRatio m (P m) := by
        rw [subgroupFamilyRatio]
        field_simp [(subgroupCountBenchmark_pos m).ne']
      _ ≤ ((E:ℝ)*(((n+1:ℕ):ℝ)^5*
            (64*((n+1:ℕ):ℝ)^3*(2:ℝ)^(-((m %2:ℕ):ℝ)/4*(m:ℝ)))))*
            subgroupFamilyRatio m (P m) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (hnb ▸ hdesc) hbench
            (div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le)
            (by positivity))
          (Nat.cast_nonneg _)) (familyRatio_nonneg ..)
      _ = _ := by rw [show (8:ℕ)=5+3 by decide,pow_add]; ring
  rw [← hm,subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount)
    (subgroupCountBenchmark_pos _).le).trans
  push_cast
  rw [mul_add,add_div]
  exact add_le_add (hnb ▸ hdirect)
    (by simpa only [hnb,Nat.cast_add,Nat.cast_one] using hcompare)

end Erdos1162
end M929

section M983
open Equiv Filter

namespace Erdos1162

def FourPairCharacterComparison (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ (P : Subgroup (Perm (Fin 4))) (D : ℕ), ∀ (b M : ℕ) (J : Subgroup (Perm (Fin b))),
    (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
      Nat.card (F →* Multiplicative (ZMod 2)) ≤ M) →
    Nat.card (OrbitQuotientMap J U) ≤ D*M*Nat.card (OrbitQuotientMap J P)

private theorem four_pair_extra_placement_le (v : ℕ) (hv : v ≤ 8) (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ b : ℕ in atTop,
      ((b+8).descFactorial 8:ℝ)*(2:ℝ)^(η*b) ≤
        ((b+8).descFactorial (8-v):ℝ)*(9:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 8 v
    (c := 1/16) (by norm_num)] with b hpoly
  replace hpoly : ((b+8:ℕ):ℝ)^v*(2:ℝ)^(-(1/16:ℝ)*b) ≤
      ((8+1:ℕ):ℝ)^v*(2:ℝ)^(-((1/16:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/16:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/16:ℝ)*b/2+-(1/16)*b = -((1/16)/2)*b by ring] at h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+8:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left hv b) v)
  have hscale : (2:ℝ)^(-((1/16:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b) ≤ (9:ℝ)^v := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((8+1:ℕ):ℝ)) = 9 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (9:ℝ)^v)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+8) (Nat.sub_le 8 v)
  rw [show b+8-(8-v) = b+v by omega, show 8-(8-v) = v by omega] at hfactor
  have hshift : (2:ℝ)^((η+1/16)*b) ≤ (2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b v) (by positivity)
  have hsplit : (2:ℝ)^(η*b) = (2:ℝ)^(-(1/16:ℝ)*b)*(2:ℝ)^((η+1/16)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+8).descFactorial (8-v):ℝ)*
        (((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b))*(2:ℝ)^((η+1/16)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

theorem four_pair_cold_marked_comparison (U : Subgroup (Perm (Fin 8)))
    (hU : FourPairCharacterComparison U) :
    ∃ v : ℕ, v < 8 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+8) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*(fun n : ℕ => (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n) (b+v) := by
  classical
  obtain ⟨V,D,hcomp⟩ := hU
  let v : ℕ := 4
  let A : ℝ := D
  let η : ℝ := 51/200
  have hv : v < 8 := by decide
  have hη : 0 ≤ η := by norm_num [η]
  have hA : 0 ≤ A := Nat.cast_nonneg D
  have hgap : η+1/16+1/8 ≤ ((((8-v)/2:ℕ):ℝ)/4) := by norm_num [v,η]
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) (hJ : FourQuartetColdExterior (Nat.card U) J) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤ A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J V) := by
    let E : ℝ := (2:ℝ)^(η*b)
    have hchar (F : Subgroup (Perm (Fin b))) (hf : F ≤ J) (hi : F.relIndex J ≤ Nat.card U) :
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ ⌊E⌋₊ :=
      Nat.le_floor (hJ F hf hi)
    have h := hcomp b ⌊E⌋₊ J hchar
    have hr : (Nat.card (OrbitQuotientMap J U):ℝ) ≤ A*(⌊E⌋₊:ℝ)*Nat.card (OrbitQuotientMap J V) := by
      dsimp only [A]
      exact_mod_cast h
    apply hr.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le (by dsimp [E]; positivity)) hA)
      (Nat.cast_nonneg _)
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget (8-v) (A*(9:ℝ)^v) (η+1/16)
    (by positivity) (by linarith only [hgap])
  refine ⟨v,hv,K,hK,?_⟩
  filter_upwards [four_pair_extra_placement_le v hv.le η hη,
    (tendsto_add_atTop_nat v).eventually hbudget] with b hplacement hbudget
  let Cold := {J : Subgroup (Perm (Fin b)) // FourQuartetColdExterior (Nat.card U) J}
  let : Fintype Cold := Fintype.ofFinite _
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let e : Cold ↪ Subgroup (Perm (Fin b)) := ⟨Subtype.val,Subtype.val_injective⟩
    have hall : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
        Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          Nat.card (Subgroup (Perm (Fin (b+v)))) := by
        have hm := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+(0+1)*v = b+v by omega] at hm
        simpa only [pow_zero,zero_le,ite_true,one_mul] using hm
      exact_mod_cast h
    calc
      _ = ∑ J ∈ (Finset.univ : Finset Cold).map e, (Nat.card (OrbitQuotientMap J V):ℝ) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)).trans hall
  have htotal : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    calc
      _ ≤ ∑ J : Cold, A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J.val V) :=
        Finset.sum_le_sum (fun J _ => hweight b J.val J.property)
      _ = A*(2:ℝ)^(η*b)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+8))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+8).descFactorial 8:ℝ)*(A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+8))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+8).descFactorial 8:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b 8 U (FourQuartetColdExterior (Nat.card U))
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn := subgroupCountBenchmark_pos (b+8)
  have hexp : (2:ℝ)^(-(((((8-v)/2:ℕ):ℝ)/4-(η+1/16))/2)*((b+v:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (1/16:ℝ) ≤ (((((8-v)/2:ℕ):ℝ)/4-(η+1/16))/2) := by linarith only [hgap]
    have hb : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (b+v)),hb,Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+8).descFactorial 8:ℝ)*(2:ℝ)^(η*b))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+8) := by congr 1; ac_rfl
    _ ≤ ((((b+8).descFactorial (8-v):ℝ)*(9:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+8) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement hA) (by positivity)) hn.le
    _ = ((b+8).descFactorial (8-v):ℝ)*(A*(9:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+8) := by congr 1; ac_rfl
    _ ≤ _ := by
      rw [show b+v+(8-v) = b+8 by omega] at hbudget
      exact hbudget.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

end Erdos1162
end M983

section M995
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

set_option maxHeartbeats 600000 in

theorem quartet_character_count_of_two_separates {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4)
    (f : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v))
    (hf : Function.Injective f)
    (hbinary : OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) r₂)
    (hternary : OrbitFibre.SeparatesKernelQuotients
      (QuotientGroup.mk' ((WreathProduct.map
        (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
          (quartetPairingWreath U hB hsize)).ker) (Multiplicative (ZMod 3)) r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let σ := Perm.sign.comp L.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let q : R →* T := QuotientGroup.mk' N
  let hL : 3 ∣ Nat.card L := quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
  let e₂ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let e₃ := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).trans
    (elementaryWreathKernelEquiv ρ σ (quartetTernaryKernelEquiv L hL)
      quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
      (quartetPairingWreath_injective U hB hsize))
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e₂.injective ((map_mul e₂ a b).trans ((mul_comm _ _).trans (map_mul e₂ b a).symm))
  let : IsMulCommutative q.ker := isMulCommutative_iff.mpr fun a b =>
    e₃.injective ((map_mul e₃ a b).trans ((mul_comm _ _).trans (map_mul e₃ b a).symm))
  have h₂ := hbinary
  have h₃ := hternary
  let D₂ := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let D₃ := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank T
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  have hT : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hR
  refine ⟨f.range,D₂*D₃,fun b M₂ M₃ J hc => ?_⟩
  have hcount₂ : Nat.card (OrbitQuotientMap J U) ≤ D₂*M₂^r₂*Nat.card (OrbitQuotientMap J R) := by
    exact quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J h₂ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hR)).1)
  have hcount₃ : Nat.card (OrbitQuotientMap J R) ≤ D₃*M₃^r₃*Nat.card (OrbitQuotientMap J T) := by
    exact quotient_maps_le_of_exterior_character_bound q
      (QuotientGroup.mk'_surjective N) J h₃ (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        exact (hc _ hle (hi.trans hT)).2)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount₃
  apply (hcount₂.trans (Nat.mul_le_mul_left _ hcount₃)).trans_eq
  ac_rfl

set_option maxHeartbeats 600000 in

theorem quartet_character_count_of_translation_separates {v r₂ r₃ : ℕ}
    (hsize : Nat.card B = 4)
    (f : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸ ((WreathProduct.map
      (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
        (quartetPairingWreath U hB hsize)).ker) →* Perm (Fin v))
    (hf : Function.Injective f)
    (hbinary : OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) r₂)
    (hternary : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual r₃) :
    ∃ V : Subgroup (Perm (Fin v)), ∃ D : ℕ, ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧ Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let σ := Perm.sign.comp L.subtype
  have hL : 3 ∣ Nat.card L := quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := elementary_wreath_separates_of_ambient_dual (quartetPairingWreath U hB hsize) σ
    (quartetTernaryKernelEquiv L hL) quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L hL)
    (quartetPairingWreath_injective U hB hsize) hternary
  exact quartet_character_count_of_two_separates U hB hsize f hf hbinary h

end Erdos1162
end M995

section M996
open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

set_option maxHeartbeats 600000 in

theorem quartet_translation_separates_of_induced_bound
    {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4) {n : ℕ}
    (hGen : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      [FiniteDimensional (ZMod 2) V], ∀ (H : Subgroup U) (τ : Representation (ZMod 2) H V),
        H.index = Nat.card (blockSystem U B) → Module.finrank (ZMod 2) V = 2 →
        SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype τ) n) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' (quartetTranslationKernel U hB hsize))
      (Multiplicative (ZMod 2)) n := by
  classical
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup

  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let e := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
  let : IsMulCommutative φ.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hLocal (a : φ.ker) : a^2 = 1 := by
    apply e.injective
    rw [map_pow,map_one]
    change (2 : ℕ) • (e a).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hTop : Function.Surjective fun a : U => (ρ a).right := toInducedGroup_surjective
  let : Module (ZMod 2) (Additive φ.ker) := zmodModule hLocal
  let : FiniteDimensional (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hRank : Module.finrank (ZMod 2) (Additive φ.ker) = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive φ.ker)
    change Nat.card φ.ker = Nat.card (ZMod 2) ^ _ at h
    rw [quartet_pairing_kernel_card (inducedGroup (stabilizer U B) B) hsize, Nat.card_zmod] at h
    exact Nat.pow_right_injective (by decide : 1 < (2:ℕ)) (h.symm.trans (by decide : 4 = 2^2))
  obtain ⟨hComm,hPow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let := hComm
  let : Module (ZMod 2) (Additive ((WreathProduct.map φ).comp ρ).ker) := zmodModule hPow
  let i := blockSystem.baseBlock U B
  let H := compressionCoordinateStabilizer ρ i
  let σ := elementaryCompressionStabilizerRep ρ φ hLocal i
  have hIndex : H.index = Nat.card (blockSystem U B) := compressionCoordinateStabilizer_index ρ hTop i
  have hRankDual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (Additive φ.ker)) = 2 :=
    Subspace.dual_finrank_eq.trans hRank
  have hDual := elementary_compression_dual_uniform_of_induced_dual ρ φ hρ hTop hLocal hPow i n
    (hGen H σ.dual hIndex hRankDual)
  let K := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' K
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let e₁ : π.ker ≃* Multiplicative (Additive K) := e₀
  apply separates_of_dual_generators 2 π e₁ (conjRepresentation K 2) id _ hDual
  intro g k
  rw [conjRepresentation_apply_eq_ofMul]
  rfl

end Erdos1162
end M996

section M999
open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

set_option maxHeartbeats 600000 in

theorem quartet_ternary_separates_of_induced_bound
    {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4) {n : ℕ}
    (hGen : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
      [FiniteDimensional (ZMod 3) V], ∀ (H : Subgroup (U ⧸ quartetTranslationKernel U hB hsize))
        (τ : Representation (ZMod 3) H V), H.index = Nat.card (blockSystem U B) →
        Module.finrank (ZMod 3) V = 1 →
        SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype τ) n) :
    OrbitFibre.SeparatesKernelQuotients
      (QuotientGroup.mk' ((WreathProduct.map
        (Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype)).comp
          (quartetPairingWreath U hB hsize)).ker)
      (Multiplicative (ZMod 3)) n := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let φ := Perm.sign.comp L.subtype
  let e := quartetTernaryKernelEquiv L (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize)
  let : IsMulCommutative φ.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hLocal (a : φ.ker) : a^3 = 1 := by
    apply e.injective
    rw [map_pow,map_one]
    change (3 : ℕ) • (e a).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  have hρ := quartetPairingWreath_injective U hB hsize
  have hTop : Function.Surjective fun a : R => (ρ a).right := by
    intro a
    obtain ⟨g,hg⟩ := toInducedGroup_surjective a
    exact ⟨QuotientGroup.mk' _ g,hg⟩
  let : Module (ZMod 3) (Additive φ.ker) := zmodModule hLocal
  let : FiniteDimensional (ZMod 3) (Additive φ.ker) := Module.Finite.of_finite
  have hRank : Module.finrank (ZMod 3) (Additive φ.ker) = 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := Additive φ.ker)
    change Nat.card φ.ker = Nat.card (ZMod 3)^_ at h
    rw [show Nat.card φ.ker = 3 from quartet_pairing_sign_kernel_card_three L
      (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize),Nat.card_zmod] at h
    exact Nat.pow_right_injective (by decide : 1 < (3:ℕ)) (h.symm.trans (by decide : 3 = 3^1))
  obtain ⟨hComm,hPow⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let := hComm
  let : Module (ZMod 3) (Additive ((WreathProduct.map φ).comp ρ).ker) := zmodModule hPow
  let i := blockSystem.baseBlock U B
  let H := compressionCoordinateStabilizer ρ i
  let τ := elementaryCompressionStabilizerRep ρ φ hLocal i
  have hIndex : H.index = Nat.card (blockSystem U B) := compressionCoordinateStabilizer_index ρ hTop i
  have hRankDual : Module.finrank (ZMod 3) (Module.Dual (ZMod 3) (Additive φ.ker)) = 1 :=
    Subspace.dual_finrank_eq.trans hRank
  have hDual := elementary_compression_dual_uniform_of_induced_dual ρ φ hρ hTop hLocal hPow i n
    (hGen H τ.dual hIndex hRankDual)
  let N := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' N
  let e₀ := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)
  let e₁ : π.ker ≃* Multiplicative (Additive N) := e₀
  apply separates_of_dual_generators 3 π e₁ (conjRepresentation N 3) id _ hDual
  intro g k

  simp only [conjRepresentation_apply_eq_ofMul]
  rfl

end Erdos1162
end M999

section M1002
open Equiv MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

set_option maxHeartbeats 500000 in

theorem quartet_translation_dual_uniform_of_three_dvd (hthree : 3 ∣ Nat.card (blockSystem U B)) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual
      (Nat.card (blockSystem U B)/3) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let P : Sylow 3 R := Classical.choice inferInstance
  let S : Subgroup R := P
  let O := orbitRel.Quotient P (blockSystem U B)
  let : Fintype O := Fintype.ofFinite O
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp L.subtype
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  let basis : Module.Basis (Fin 2) (ZMod 2) D :=
    Module.finBasisOfFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun])
  let representative (o : O) : blockSystem U B := o.out
  let orbitSize (o : O) := Nat.card (orbit P (representative o))
  let t (o : O) := if orbitSize o = 3 then 1 else 2
  have hvector (i : blockSystem U B) (hi : Nat.card (orbit P i) = 3) :
      ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : S,
        (ρ a.val).right • i = i ∧ ℓ.dual ((ρ a.val).left i) v = z := by
    let H := stabilizer R i
    let K := S.subgroupOf H
    let φ : H →* L := blockCoordinate ρ i
    have hφ : Function.Surjective φ := quartetPairingWreath_fullComponent U hB hsize i
    let E := K.map φ
    have hn : ¬ 3 ∣ K.index := sylow_stabilizer_index_not_dvd_of_orbit_card_dvd_degree P i (by rwa [hi])
    have hnE : ¬ 3 ∣ E.index := fun h => hn (h.trans (K.index_map_dvd hφ))
    have hL : 3 ∣ Nat.card L :=
      quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
    rw [← E.card_mul_index] at hL
    have hE : 3 ∣ Nat.card E := ((Nat.Prime.dvd_mul Nat.prime_three).mp hL).resolve_right hnE
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 3 hE
    let C := Subgroup.zpowers a
    have hc : Nat.card C = 3 := (Nat.card_zpowers a).trans ha
    let f := L.subtype.comp (E.subtype.comp C.subtype)
    have hf : Function.Injective (quartetPairingRepresentation.comp f) :=
      quartetPairingRepresentation_injective.comp
        (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    obtain ⟨v,_,hv⟩ := quartet_binary_dual_orbit_of_card_three _ hc hf
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨a,ha⟩ := hv z hz
    obtain ⟨g,hg,hg'⟩ := a.val.property
    refine ⟨⟨g.val,hg⟩,g.property,?_⟩
    change ℓ.dual (φ g) v = z
    rw [hg']
    exact ha
  let seed (o : O) (j : Fin (t o)) : D :=
    if ho : orbitSize o = 3 then (hvector (representative o) ho).choose
    else basis ⟨j.val,by simpa only [t,ho,ite_false] using j.isLt⟩
  have hcover (i : blockSystem U B) : ∃ o : O, ∃ g : S, (ρ g.val).right • representative o = i := by
    let : Setoid (blockSystem U B) := orbitRel P (blockSystem U B)
    let o : O := Quotient.mk' i
    have he : (Quotient.mk' o.out : O) = Quotient.mk' i := Quotient.out_eq' o
    have hr : orbitRel P (blockSystem U B) i o.out := Quotient.exact he.symm
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hr)
    exact ⟨o,g,hg⟩
  have hspan (o : O) : Submodule.span (ZMod 2) (Set.range fun a :
      Fin (t o) × {g : S // (ρ g.val).right • representative o = representative o} =>
        ℓ.dual ((ρ a.2.val.val).left (representative o)) (seed o a.1)) = ⊤ := by
    by_cases ho : orbitSize o = 3
    · apply top_unique
      intro z _
      by_cases hz : z = 0
      · rw [hz]
        exact Submodule.zero_mem _
      obtain ⟨g,hg,hz⟩ := (hvector (representative o) ho).choose_spec z hz
      apply Submodule.subset_span
      refine ⟨(⟨0,by simp [t,ho]⟩,⟨g,hg⟩),?_⟩
      simpa only [seed,dite_eq_left ho] using hz
    · apply top_unique
      calc
        ⊤ = Submodule.span (ZMod 2) (Set.range basis) := basis.span_eq.symm
        _ ≤ Submodule.span (ZMod 2) _ := by
          apply Submodule.span_mono
          rintro _ ⟨j,rfl⟩
          refine ⟨(⟨j.val,by simpa only [t,ho,ite_false] using j.isLt⟩,⟨1,?_⟩),?_⟩
          · rw [Subgroup.coe_one,map_one]
            exact one_smul _ _
          · dsimp only
            rw [Subgroup.coe_one,map_one]
            simp [seed,ho]
            apply LinearMap.ext
            intro y
            rfl
  have hcount : ∑ o, t o ≤ Nat.card (blockSystem U B)/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ o : O, orbitSize o := by
        apply Finset.sum_le_sum
        intro o _
        have hd : 3^1 ∣ Nat.card (blockSystem U B) := by simpa only [pow_one] using hthree
        have hdiv : 3 ∣ orbitSize o := by
          simpa only [pow_one] using prime_pow_dvd_card_orbit_of_sylow P hd (representative o)
        obtain ⟨k,hk⟩ := hdiv
        let : Nonempty (orbit P (representative o)) := ⟨⟨_,mem_orbit_self _⟩⟩
        have hpos : 0 < orbitSize o := Nat.card_pos
        by_cases ho : orbitSize o = 3
        · simp [t,ho]
        · simp only [t,ho,ite_false]
          omega
      _ = Nat.card (blockSystem U B) := by
        dsimp only [orbitSize,representative]
        rw [← Nat.card_sigma]
        exact Nat.card_congr (selfEquivSigmaOrbits P (blockSystem U B)).symm
  have hgen : GeneratedByAtMost (A.comp S.subtype) (Nat.card (blockSystem U B)/3) :=
    wreath_coordinate_generatedBy_of_stabilizer_seeds (ρ.comp S.subtype) ℓ.dual representative t seed
      hcover hspan hcount
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 2) := ⟨by
    change (Nat.card P : ZMod 2) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((3:ℕ) : ZMod 2) ≠ 0)⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp S.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h
    (quartetTranslationDualProjection U hB hsize) (quartetTranslationDualProjection_surjective U hB hsize)

theorem quartet_ternary_dual_uniform_of_four_dvd (hfour : 4 ∣ Nat.card (blockSystem U B)) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual
      (Nat.card (blockSystem U B)/3) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let φ := quartetSignWreath U hB hsize
  let : MulAction T (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom φ)
  let : IsPretransitive T (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨QuotientGroup.mk' N a,ha⟩⟩
  let P : Sylow 2 T := Classical.choice inferInstance
  let S : Subgroup T := P
  let ℓ := quartetTernaryRepresentation
  let D := Module.Dual (ZMod 3) (ZMod 3)
  let θ : Representation (ZMod 3) T (blockSystem U B → D) := wreathCoordinateRepresentation φ ℓ.dual
  let basis : Module.Basis (Fin 1) (ZMod 3) D :=
    Module.finBasisOfFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,CommSemiring.finrank_self])
  have hdiv : 2^2 ∣ Nat.card (blockSystem U B) := by simpa only [Nat.reducePow] using hfour
  have hcount : Nat.card (orbitRel.Quotient P (blockSystem U B)) ≤ Nat.card (blockSystem U B)/4 := by
    simpa only [Nat.reducePow] using card_orbitRel_quotient_le_div_of_sylow P hdiv
  have hgen : GeneratedByAtMost (θ.comp S.subtype) (Nat.card (blockSystem U B)/3) :=
    wreath_coordinate_generatedBy_of_orbit_basis (φ.comp S.subtype) ℓ.dual basis (by
      change Nat.card (orbitRel.Quotient P (blockSystem U B)) * Fintype.card (Fin 1) ≤ _
      rw [Fintype.card_fin,mul_one]
      omega)
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 3) := ⟨by
    change (Nat.card P : ZMod 3) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((2:ℕ) : ZMod 3) ≠ 0)⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := θ) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (θ.comp S.subtype) hgen)
  let e := (wreathCoordinateDualEquiv φ ℓ).symm
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h e.toIntertwiningMap e.toLinearEquiv.surjective

include hB in
set_option maxHeartbeats 500000 in

theorem quartet_quotient_maps_le_of_twelve_dvd (hsize : Nat.card B = 4)
    (h : 12 ∣ Nat.card (blockSystem U B)) :
    ∃ V : Subgroup (Perm (Fin (2*Nat.card (blockSystem U B)))), ∃ D : ℕ,
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          D*(2:ℝ)^((8/45:ℝ)*(Nat.card (blockSystem U B):ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  let s := Nat.card (blockSystem U B)
  let r := s/3
  have hthree : 3 ∣ s := (by decide : 3 ∣ 12).trans h
  have hfour : 4 ∣ s := (by decide : 4 ∣ 12).trans h
  obtain ⟨V,D,hV⟩ := quartet_character_count_of_dual_bounds U hB hsize rfl
    (quartet_translation_dual_uniform_of_three_dvd U hB hsize hthree)
    (quartet_ternary_dual_uniform_of_four_dvd U hB hsize hfour)
  let d := Nat.card U
  let C := 2^d*3^d
  refine ⟨V,D*C^r,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hc,h₂,h₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul h₂ h₃).trans_eq
    dsimp only [C]
    ring
  have hnat : Nat.card (OrbitQuotientMap J U) ≤
      (D*C^r)*(A₂*A₃)^r*Nat.card (OrbitQuotientMap J V) := by
    calc
      _ ≤ D*M₂^r*M₃^r*Nat.card (OrbitQuotientMap J V) := hV b M₂ M₃ J hc
      _ = D*(M₂*M₃)^r*Nat.card (OrbitQuotientMap J V) := by rw [mul_pow]; ring
      _ ≤ D*(C*(A₂*A₃))^r*Nat.card (OrbitQuotientMap J V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hweight r))
      _ = _ := by rw [mul_pow]; ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C^r:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)^r*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hnat
  have hr : r*3 = s := Nat.div_mul_cancel hthree
  have hr' : (r:ℝ) = (s:ℝ)/3 := by
    have hh : (r:ℝ)*3 = (s:ℝ) := by exact_mod_cast hr
    linarith
  have hjoint' : ((A₂*A₃:ℕ):ℝ)^r ≤ (2:ℝ)^((8/45:ℝ)*(s:ℝ)*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^r :=
        pow_le_pow_left₀ (by positivity)
          (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) r
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        rw [hr']
        ring
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hjoint' (by positivity)) (by positivity))

end Erdos1162
end M1002

section M1008
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

noncomputable abbrev nineTripleTranslationKernel :=
  ((WreathProduct.map (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp
    (tripleBlockWreath U hB hsize)).ker

private theorem perm_three_sq_of_fixed : ∀ (g : Perm (Fin 3)) (i : Fin 3), g i = i → g^2 = 1 := by
  decide

private theorem perm_three_fourth_of_sign_one : ∀ g : Perm (Fin 3), Perm.sign g = 1 → g^4 = g := by
  decide

theorem nine_triple_translation_coordinate_surjective (i : blockSystem U B) :
    Function.Surjective (WreathProduct.kernelCoordinate (tripleBlockWreath U hB hsize)
      (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype) i) := by
  classical
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let T := inducedGroup U (blockSystem U B)
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  let e := Finite.equivFinOfCardEq hs
  let f := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  intro d
  obtain ⟨⟨a,ha⟩,hd⟩ := tripleBlockWreath_fullComponent U hB hsize i d.val
  change (ρ a).right • i = i at ha
  change (ρ a).left i = d.val at hd
  have hfix : f ((ρ a).right) (e i) = e i := by
    change e ((ρ a).right • e.symm (e i)) = e i
    rw [e.symm_apply_apply,ha]
  have htop : (ρ (a*a)).right = 1 := by
    apply hf
    rw [map_mul,SemidirectProduct.mul_right,map_mul,map_one,← pow_two]
    exact perm_three_sq_of_fixed _ _ hfix
  have hmem : (a*a)*(a*a) ∈ nineTripleTranslationKernel U hB hsize := by
    show ρ ((a*a)*(a*a)) ∈ (WreathProduct.map σ).ker
    apply mem_ker_map.mpr
    constructor
    · rw [map_mul,SemidirectProduct.mul_right,htop,mul_one]
    · intro j
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,mul_left_apply,htop,inv_one,one_smul,← pow_two,map_pow,Int.units_sq]
  have hinv : (ρ a).right⁻¹ • i = i := by
    calc
      _ = (ρ a).right⁻¹ • ((ρ a).right • i) := congrArg ((ρ a).right⁻¹ • ·) ha.symm
      _ = i := inv_smul_smul _ _
  have hlocal : (ρ (a*a)).left i = d.val*d.val := by
    rw [map_mul,mul_left_apply,hinv,hd]
  refine ⟨⟨(a*a)*(a*a),hmem⟩,?_⟩
  apply Subtype.ext
  change (ρ ((a*a)*(a*a))).left i = d.val
  rw [map_mul,mul_left_apply,htop,inv_one,one_smul,hlocal]
  apply L.subtype_injective
  simp only [← pow_two,← pow_mul]
  exact perm_three_fourth_of_sign_one _ d.property

theorem nine_triple_translation_kernel_ne_bot : nineTripleTranslationKernel U hB hsize ≠ ⊥ := by
  intro hbot
  let L := (tripleBlockComponentMap U hsize).range
  have hc : Nat.card (Perm.sign.comp L.subtype).ker ≤ Nat.card (nineTripleTranslationKernel U hB hsize) :=
    Nat.card_le_card_of_surjective _
      (nine_triple_translation_coordinate_surjective U hB hsize (blockSystem.baseBlock U B))
  rw [hbot,Subgroup.card_bot,quartet_pairing_sign_kernel_card_three L
    (tripleBlockComponent_three_dvd U hB hsize)] at hc
  omega

end Erdos1162
end M1008

section M1019
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

include hB in
private theorem nine_triple_block_count (hsize : Nat.card B = 3) : Nat.card (blockSystem U B) = 3 := by
  have h := hB.card_mul_card_blockSystem
  rw [hsize,Nat.card_fin] at h
  omega

include hB in
private noncomputable def nineTripleSignLabels (hsize : Nat.card B = 3) : ℤˣ × blockSystem U B ≃ Fin 6 :=
  Finite.equivFinOfCardEq (by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,
      nine_triple_block_count U hB hsize])

noncomputable def nineTripleSignPermutation :
    (U ⧸ ((WreathProduct.map (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp
      (tripleBlockWreath U hB hsize)).ker) →* Perm (Fin 6) :=
  (nineTripleSignLabels U hB hsize).permCongrHom.toMonoidHom.comp
    ((WreathProduct.toPerm ℤˣ (inducedGroup U (blockSystem U B)) (blockSystem U B) ℤˣ).comp
      (tripleBlockSignWreath U hB hsize))

theorem nineTripleSignPermutation_injective : Function.Injective (nineTripleSignPermutation U hB hsize) :=
  (nineTripleSignLabels U hB hsize).permCongrHom.injective.comp
    (WreathProduct.toPerm_injective.comp (QuotientGroup.kerLift_injective _))

include hB in

theorem nine_triple_block_isSolvable (hsize : Nat.card B = 3) : Group.IsSolvable U := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let K := ((WreathProduct.map σ).comp ρ).ker
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  let : IsMulCommutative K := isMulCommutative_iff.mpr fun a b => by
    apply WreathProduct.pi_kernelCoordinate_injective (tripleBlockWreath_injective U hB hsize) σ
    funext i
    let f := WreathProduct.kernelCoordinate ρ σ i
    calc
      f (a*b) = f a*f b := map_mul f a b
      _ = f b*f a := e.injective ((map_mul e (f a) (f b)).trans
        ((mul_comm _ _).trans (map_mul e (f b) (f a)).symm))
      _ = f (b*a) := (map_mul f b a).symm
  let T := inducedGroup U (blockSystem U B)
  let : Group.IsSolvable (Perm (blockSystem U B)) := Perm.isSolvable (by
    rw [nine_triple_block_count U hB hsize]
    decide)
  let : Group.IsSolvable (U ⧸ K) := by
    let φ := tripleBlockSignWreath U hB hsize
    let f : (U ⧸ K) →* T := wreathTopHom φ
    have hφ : Function.Injective φ := QuotientGroup.kerLift_injective _
    let : IsMulCommutative f.ker := isMulCommutative_iff.mpr fun a b => by
      have ha : (φ a.val).right = 1 := a.property
      have hb : (φ b.val).right = 1 := b.property
      apply Subtype.ext
      apply hφ
      change φ (a.val*b.val) = φ (b.val*a.val)
      rw [map_mul,map_mul]
      apply SemidirectProduct.ext
      · funext i
        simp only [mul_left_apply,ha,hb,inv_one,one_smul]
        exact mul_comm _ _
      · simp only [SemidirectProduct.mul_right,ha,hb]
    exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])
  exact Group.isSolvable_of_subgroup_quotient K

end Erdos1162
end M1019

section M1024
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

theorem nine_signless_quotient_maps_le
    (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
    {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hsign : (wreathTopHom (tripleBlockSignWreath U hB hsize)).ker = ⊥) :
    ∃ V : Subgroup (Perm (Fin 3)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let K := ((WreathProduct.map σ).comp ρ).ker
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let hL : 3 ∣ Nat.card L := tripleBlockComponent_three_dvd U hB hsize
  let e := quartetTernaryKernelEquiv L hL
  let hlocal := quartetTernaryKernelEquiv_conj L hL
  let hρ := tripleBlockWreath_injective U hB hsize
  let eK := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (elementaryWreathKernelEquiv ρ σ e quartetTernaryRepresentation hlocal hρ)
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    eK.injective ((map_mul eK a b).trans ((mul_comm _ _).trans (map_mul eK b a).symm))
  have hsep := elementary_wreath_separates_of_ambient_dual ρ σ e quartetTernaryRepresentation hlocal hρ
    (tripleBlock_ternary_ambient_dual_uniform U hB hsize hs)
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let T := inducedGroup U (blockSystem U B)
  let top : R →* T := wreathTopHom (tripleBlockSignWreath U hB hsize)
  let f := (Finite.equivFinOfCardEq hs).permCongrHom.toMonoidHom.comp (T.subtype.comp top)
  have hf : Function.Injective f := (Finite.equivFinOfCardEq hs).permCongrHom.injective.comp
    (T.subtype_injective.comp ((MonoidHom.ker_eq_bot_iff top).mp hsign))
  refine ⟨f.range,D,fun b J => ?_⟩
  have hcount : Nat.card (OrbitQuotientMap J U) ≤ D*3^(b/3)*Nat.card (OrbitQuotientMap J R) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J hsep
      (fun F => permutation_prime_character_card_le Nat.prime_three F.exteriorKernel)
  rwa [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount

end Erdos1162
end M1024

section M1049
open Equiv MulAction

namespace Erdos1162

open WreathProduct

private def autTransport {G : Type} [Group G] (e : G ≃* Multiplicative (ZMod 5)) :
    MulAut G →* Multiplicative (AddAut (ZMod 5)) where
  toFun a := (e.symm.trans (a.trans e)).toAdditive
  map_one' := by
    apply AddEquiv.ext
    intro x
    change (e (e.symm (.ofAdd x))).toAdd = x
    rw [e.apply_symm_apply]
    rfl
  map_mul' a b := by
    apply AddEquiv.ext
    intro x
    change (e (a (b (e.symm (.ofAdd x))))).toAdd =
      (e (a (e.symm (e (b (e.symm (.ofAdd x))))))).toAdd
    rw [e.symm_apply_apply]

private theorem autTransport_injective {G : Type} [Group G] (e : G ≃* Multiplicative (ZMod 5)) :
    Function.Injective (autTransport e) := by
  intro a b h
  apply MulEquiv.ext
  intro x
  have hx := congrArg (fun z : AddAut (ZMod 5) => z (e x).toAdd) h
  change (e (a (e.symm (e x)))).toAdd = (e (b (e.symm (e x)))).toAdd at hx
  rw [e.symm_apply_apply] at hx
  exact e.injective (Multiplicative.toAdd.injective hx)

variable [Fact (Nat.Prime 5)]

theorem five_cycle_scalar_chart (R : Subgroup (Perm (Fin 5)))
    (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5) :
    ∃ (e : P ≃* Multiplicative (ZMod 5)) (ψ : R →* (ZMod 5)ˣ),
      ψ.ker = P ∧ ∀ r k, (e (MulAut.conjNormal r k)).toAdd =
        affineFiveScalarRepresentation (ψ r) (e k).toAdd := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let e : P ≃* Multiplicative (ZMod 5) := mulEquivOfCyclicCardEq (by
    rw [hP,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
  let eu : Multiplicative (AddAut (ZMod 5)) ≃* (ZMod 5)ˣ := (ZMod.AddAutEquivUnits 5).toMultiplicative
  let j := eu.toMonoidHom.comp (autTransport e)
  have hj : Function.Injective j := eu.injective.comp (autTransport_injective e)
  let ψ := j.comp (MulAut.conjNormal (H := P))
  refine ⟨e,ψ,?_,?_⟩
  · ext g
    change j (MulAut.conjNormal g) = 1 ↔ g ∈ P
    rw [← map_one j,hj.eq_iff]
    have hcentral := centralizer_eq_self_of_card_eq_prime (by decide : Nat.Prime 5) P hP
    constructor
    · intro h
      apply hcentral ▸ Subgroup.mem_centralizer_iff.mpr
      intro a ha
      have hh := congrArg (fun f : MulAut P => (f ⟨a,ha⟩).val) h
      change g*a*g⁻¹ = a at hh
      have hh' := congrArg (fun y => y*g) hh
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using hh'.symm
    · intro h
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change g*a.val*g⁻¹ = a.val
      have h' : g ∈ Subgroup.centralizer (P : Set R) := hcentral.symm ▸ h
      rw [← Subgroup.mem_centralizer_iff.mp h' a.val a.property,mul_assoc,mul_inv_cancel,mul_one]
  · intro r k
    have h := congrArg (fun σ : AddAut (ZMod 5) => σ (e k).toAdd)
      ((ZMod.AddAutEquivUnits 5).symm_apply_apply (autTransport e (MulAut.conjNormal r)))
    change ((ψ r).val * (e k).toAdd) = (e (MulAut.conjNormal r (e.symm (e k)))).toAdd at h
    rw [e.symm_apply_apply] at h
    exact h.symm

theorem two_block_affine_character_comparison
    {U : Type} [Group U] [Finite U] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (ψ : R →* (ZMod 5)ˣ)
    (e : ψ.ker ≃* Multiplicative (ZMod 5))
    (hτ : ∀ r k, (e (MulAut.conjNormal r k)).toAdd =
      affineFiveScalarRepresentation (ψ r) (e k).toAdd) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        D*5^(b/5)*Nat.card (OrbitQuotientMap J (U ⧸ ((WreathProduct.map ψ).comp B.hom).ker)) := by
  let K := ((WreathProduct.map ψ).comp B.hom).ker
  let Q := U ⧸ K
  let π : U →* Q := QuotientGroup.mk' K
  let φ := QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)
  let τ := affineFiveScalarRepresentation
  obtain ⟨u,hu⟩ := B.top_surjective (Equiv.swap 0 1)
  have hswap : (φ (π u)).right = Equiv.swap 0 1 := hu
  have hcycle : ∀ i : Fin 2, ∃ n : ℕ, (φ (π u)).right^n • 0 = i := by
    intro i
    rw [hswap]
    fin_cases i
    · exact ⟨0,by decide⟩
    · exact ⟨1,by decide⟩
  have hgen := (cyclic_wreath_scalar_uniform φ τ (π u) 0 hcycle).2
  have hsep := elementary_wreath_separates_of_ambient_dual B.hom ψ e τ hτ B.injective hgen
  let eK₀ := elementaryWreathKernelEquiv B.hom ψ e τ hτ B.injective
  let j : π.ker ≃* K := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  let eK := j.trans eK₀
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr (fun x y =>
    eK.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q,?_⟩
  intro b J
  simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
    (QuotientGroup.mk'_surjective K) J hsep (fun F =>
      permutation_prime_character_card_le (by decide : Nat.Prime 5) F.exteriorKernel)

theorem two_block_translation_minimal_of_scalar_irreducible
    {U : Type} [Group U] (R : Subgroup (Perm (Fin 5))) (B : ActualTwoBlockWreathChart U R)
    (ψ : R →* (ZMod 5)ˣ) (e : ψ.ker ≃* Multiplicative (ZMod 5))
    (hτ : ∀ r k, (e (MulAut.conjNormal r k)).toAdd =
      affineFiveScalarRepresentation (ψ r) (e k).toAdd)
    (h : ∀ M : Subrepresentation (wreathCoordinateRepresentation
        (QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)) affineFiveScalarRepresentation),
      M.toSubmodule = ⊥ ∨ M.toSubmodule = ⊤)
    (N : Subgroup U) [N.Normal] (hN : N ≤ ((WreathProduct.map ψ).comp B.hom).ker) :
    N = ⊥ ∨ N = ((WreathProduct.map ψ).comp B.hom).ker := by
  let K := ((WreathProduct.map ψ).comp B.hom).ker
  let f := vectorKernelCoordinates B.hom ψ e
  have hf := vectorKernelCoordinates_injective B.hom ψ e B.injective
  let S₀ : AddSubgroup (Fin 2 → ZMod 5) := ((N.subgroupOf K).map f).toAddSubgroup
  let S := S₀.toZModSubmodule 5
  let M : Subrepresentation (wreathCoordinateRepresentation
      (QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom)) affineFiveScalarRepresentation) := by
    refine ⟨S,?_⟩
    intro g v hv
    change Multiplicative.ofAdd v ∈ (N.subgroupOf K).map f at hv
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp hv
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective K g
    have hm : MulAut.conjNormal a x ∈ N.subgroupOf K :=
      (inferInstance : N.Normal).conj_mem x.val hx a
    refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal a x,hm,?_⟩
    have hxv : (f x).toAdd = v := congrArg Multiplicative.toAdd he
    apply Multiplicative.toAdd.injective
    change (f (MulAut.conjNormal a x)).toAdd =
      wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map ψ).comp B.hom))
        affineFiveScalarRepresentation g v
    rw [← ha,← hxv]
    exact vectorKernelCoordinates_conj B.hom ψ e affineFiveScalarRepresentation hτ a x
  rcases h M with hbot | htop
  · left
    apply le_antisymm ?_ bot_le
    intro x hx
    let k : K := ⟨x,hN hx⟩
    have hm : (f k).toAdd ∈ M.toSubmodule :=
      Subgroup.mem_map_of_mem f (show k ∈ N.subgroupOf K from hx)
    rw [hbot,Submodule.mem_bot] at hm
    have hfk : f k = 1 := Multiplicative.toAdd.injective hm
    have hk : k = 1 := hf (hfk.trans f.map_one.symm)
    exact congrArg Subtype.val hk
  · right
    apply le_antisymm hN
    intro x hx
    let k : K := ⟨x,hx⟩
    have hm : (f k).toAdd ∈ M.toSubmodule := htop.symm ▸ Submodule.mem_top
    change f k ∈ (N.subgroupOf K).map f at hm
    obtain ⟨k',hk',hkk⟩ := Subgroup.mem_map.mp hm
    have he := hf hkk
    change k'.val ∈ N at hk'
    rwa [he] at hk'

end Erdos1162
end M1049

section M1058
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private def FiveQuotientHot (V : Subgroup (Perm (Fin 5))) {b : ℕ}
    (J : Subgroup (Perm (Fin b))) : Prop :=
  (2:ℝ)^((2/3:ℝ)*b) ≤ (Nat.card (OrbitQuotientMap J V):ℝ)

private theorem five_quotient_hot_card_le_moment (V : Subgroup (Perm (Fin 5))) (b : ℕ) :
    (Nat.card {J : Subgroup (Perm (Fin b)) // FiveQuotientHot V J}:ℝ) ≤
      ∑ J : Subgroup (Perm (Fin b)),
        if (2:ℝ)^((2/3:ℝ)*b) ≤ (Nat.card (OrbitQuotientMap J V):ℝ) then
          (Nat.card (OrbitQuotientMap J V):ℝ) else 0 := by
  classical
  let Exterior := Subgroup (Perm (Fin b))
  let Hot := {J : Exterior // FiveQuotientHot V J}
  let e : Hot ↪ Exterior := ⟨Subtype.val,Subtype.val_injective⟩
  let weight (J : Exterior) : ℝ := Nat.card (OrbitQuotientMap J V)
  let contribution (J : Exterior) : ℝ := if (2:ℝ)^((2/3:ℝ)*b) ≤ weight J then weight J else 0
  change (Nat.card Hot:ℝ) ≤ ∑ J : Exterior, contribution J
  calc
    _ = ∑ _J : Hot, (1:ℝ) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    _ ≤ ∑ J : Hot, contribution J.val := by
      apply Finset.sum_le_sum
      intro J _
      dsimp only [contribution]
      have hweight : (2:ℝ)^((2/3:ℝ)*b) ≤ weight J.val := J.property
      rw [ite_eq_left hweight]
      exact (Real.one_le_rpow (by norm_num) (by positivity)).trans hweight
    _ = ∑ J ∈ (Finset.univ : Finset Hot).map e, contribution J := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro J _ _
      dsimp only [contribution,weight]
      split_ifs <;> positivity)

private def EightWeightedHot (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 5)))
    {b : ℕ} (J : Subgroup (Perm (Fin b))) : Prop :=
  BinaryCharacterHotExterior (Nat.card U) J ∨ FiveQuotientHot V J

private theorem eight_weighted_hot_eventually
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 5)))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // EightWeightedHot U V J}:ℝ) ≤
        (2:ℝ)^((1/16-ε)*(b:ℝ)^2) := by
  classical
  obtain ⟨δ,hδ,hbinary⟩ := binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse
  obtain ⟨η,hη,hquotient⟩ := exists_eventually_sum_card_orbitQuotientMap_le hcoarse 5 V
    (σ := 2/3) (by norm_num)
  let ε := min δ η / 2
  have hε : 0 < ε := by dsimp only [ε]; exact half_pos (lt_min hδ hη)
  have hεδ : 2*ε ≤ δ := by dsimp only [ε]; linarith only [min_le_left δ η]
  have hεη : 2*ε ≤ η := by dsimp only [ε]; linarith only [min_le_right δ η]
  refine ⟨ε,hε,?_⟩
  filter_upwards [hbinary,hquotient,eventually_ge_atTop (max 1 ⌈1/ε⌉₊)] with b hbin hquo hb
  rw [Nat.cast_sum,Finset.sum_filter] at hquo
  let Exterior := Subgroup (Perm (Fin b))
  let Binary := {J : Exterior // BinaryCharacterHotExterior (Nat.card U) J}
  let Comparison := {J : Exterior // FiveQuotientHot V J}
  let Hot := {J : Exterior // EightWeightedHot U V J}
  let mark (J : Hot) : Binary ⊕ Comparison :=
    if h : BinaryCharacterHotExterior (Nat.card U) J.val then Sum.inl ⟨J.val,h⟩
    else Sum.inr ⟨J.val,J.property.resolve_left h⟩
  have hmark (J : Hot) : Sum.elim (Subtype.val : Binary → Exterior) (Subtype.val : Comparison → Exterior)
      (mark J) = J.val := by
    dsimp only [mark]
    split_ifs <;> rfl
  have hcard : (Nat.card Hot:ℝ) ≤ (Nat.card Binary:ℝ)+Nat.card Comparison := by
    have hinj : Function.Injective mark := by
      intro J K h
      apply Subtype.ext
      calc
        J.val = Sum.elim (Subtype.val : Binary → Exterior) (Subtype.val : Comparison → Exterior)
          (mark J) := (hmark J).symm
        _ = Sum.elim (Subtype.val : Binary → Exterior) (Subtype.val : Comparison → Exterior)
          (mark K) := by rw [h]
        _ = K.val := hmark K
    have h := Nat.card_le_card_of_injective mark hinj
    rw [Nat.card_sum] at h
    exact_mod_cast h
  have hbound (x : ℝ) (hx : 2*ε ≤ x) :
      (2:ℝ)^((1/16-x)*(b:ℝ)^2) ≤ (2:ℝ)^((1/16-2*ε)*(b:ℝ)^2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (le_max_left 1 ⌈1/ε⌉₊).trans hb
  have hbε : 1/ε ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈1/ε⌉₊).trans hb)
  have hlin : 1 ≤ (b:ℝ)*ε := (div_le_iff₀ hε).mp hbε
  have hsq : 1 ≤ ε*(b:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)
    nlinarith only [h,hb1]
  change (Nat.card Hot:ℝ) ≤ _
  calc
    _ ≤ (2:ℝ)^((1/16-2*ε)*(b:ℝ)^2)+(2:ℝ)^((1/16-2*ε)*(b:ℝ)^2) := by
      apply hcard.trans
      exact add_le_add (hbin.trans (hbound δ hεδ))
        ((five_quotient_hot_card_le_moment V b).trans (hquo.trans (hbound η hεη)))
    _ = (2:ℝ)^(1+(1/16-2*ε)*(b:ℝ)^2) := by
      rw [Real.rpow_add (by norm_num),Real.rpow_one]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hsq])

theorem eight_weighted_binary_cold_forward_row
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 5))) (D : ℝ) (hD : 0 ≤ D)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      ¬ BinaryCharacterHotExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((51/200:ℝ)*b)*Nat.card (OrbitQuotientMap J V))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  apply local_action_forward_row_of_cold_hot (w := 8) (v := 0) (by decide) U
    (fun _ => EightWeightedHot U V) (eight_weighted_hot_eventually U V hcoarse)
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 8 D (553/600) hD (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  let Exterior := Subgroup (Perm (Fin b))
  let Cold := {J : Exterior // ¬ EightWeightedHot U V J}
  let : Fintype Cold := Fintype.ofFinite _
  have hpointed :
      (Nat.card {H : Subgroup (Perm (Fin (b+8))) //
        MarkedLocalActionOver U (fun J => ¬ EightWeightedHot U V J) H}:ℝ) ≤
        ((b+8).descFactorial 8:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
    exact_mod_cast card_subgroups_with_local_action_over_le_sum b 8 U (fun J => ¬ EightWeightedHot U V J)
  have hfibre (J : Cold) : (Nat.card (OrbitQuotientMap J.val U):ℝ) ≤ D*(2:ℝ)^((553/600:ℝ)*b) := by
    have hbinary : ¬ BinaryCharacterHotExterior (Nat.card U) J.val := fun h => J.property (Or.inl h)
    have hquotient : ¬ FiveQuotientHot V J.val := fun h => J.property (Or.inr h)
    calc
      _ ≤ D*(2:ℝ)^((51/200:ℝ)*b)*Nat.card (OrbitQuotientMap J.val V) := hcomp b J.val hbinary
      _ ≤ D*(2:ℝ)^((51/200:ℝ)*b)*(2:ℝ)^((2/3:ℝ)*b) :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hquotient) (by positivity)
      _ = _ := by
        have h : (51/200:ℝ)*b+(2/3:ℝ)*b = (553/600:ℝ)*b := by ring
        rw [mul_assoc,← Real.rpow_add (by norm_num),h]
  have hsum : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      D*(2:ℝ)^((553/600:ℝ)*b)*(fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b := by
    calc
      _ ≤ ∑ _J : Cold, D*(2:ℝ)^((553/600:ℝ)*b) := Finset.sum_le_sum (fun J _ => hfibre J)
      _ = D*(2:ℝ)^((553/600:ℝ)*b)*Nat.card Cold := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : Cold → Exterior) Subtype.val_injective)
        (by positivity)
  rw [subgroupFamilyRatio]
  change _ ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*(((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b:ℝ)/subgroupCountBenchmark b)
  apply (div_le_div_of_nonneg_right
    (hpointed.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
    (subgroupCountBenchmark_pos _).le).trans
  have hrate : ((((8/2:ℕ):ℝ)/4-(553/600:ℝ))/2) = (47/1200:ℝ) := by norm_num
  apply (by simpa only [hrate,mul_assoc] using hb :
    _ ≤ K*(2:ℝ)^(-(47/1200:ℝ)*b)*(((fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))) b:ℝ)/subgroupCountBenchmark b)).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [Nat.cast_nonneg (α := ℝ) b]

end Erdos1162
end M1058

section M1059
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem two_quartet_common_type_cold_quotient_maps_le
    (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)] {x : Fin 8}
    {B : Set (Fin 8)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hN : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3)
    (f : (U ⧸ quartetTranslationKernel U hB hsize) →* Perm (Fin 5))
    (hf : Function.Injective f) :
    ∃ V : Subgroup (Perm (Fin 5)), ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      ¬ BinaryCharacterHotExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((51/200:ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := quartetTranslationKernel U hB hsize
  let R := U ⧸ K
  let π : U →* R := QuotientGroup.mk' K
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (quartetTranslationKernelEquiv U hB hsize)
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun a b =>
    e.injective ((map_mul e a b).trans ((mul_comm _ _).trans (map_mul e b a).symm))
  have hbinary := quartet_common_type_translation_dual_uniform U hB hsize (m := 1)
    (by decide) hblocks hN
  have hseparates := quartet_binary_separates U hB hsize hbinary
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  have hR : Nat.card R ≤ Nat.card U := Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)
  refine ⟨f.range,D,fun b J hc => ?_⟩
  let t := (2:ℝ)^((51/200:ℝ)*b)
  have hcount : Nat.card (OrbitQuotientMap J U) ≤ D*⌊t⌋₊*Nat.card (OrbitQuotientMap J R) := by
    simpa only [pow_one] using quotient_maps_le_of_exterior_character_bound π
      (QuotientGroup.mk'_surjective K) J hseparates (fun F => by
        obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
        apply Nat.le_floor
        exact not_lt.mp fun hh => hc ⟨F.exteriorKernel,hle,hi.trans hR,hh⟩)
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hcount
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(⌊t⌋₊:ℝ)*Nat.card (OrbitQuotientMap J f.range) := by exact_mod_cast hcount
  apply hreal.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ t)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Erdos1162
end M1059

section M1067
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def HasMinimalKleinTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4),
      Nat.card (blockSystem U B) = 2 ∧ Function.Surjective (quartetTranslationCoordinates U hB hsize) ∧
        let E := quartetTranslationKernel U hB hsize
        (∀ N : Subgroup U, N.Normal → N ≤ E → N = ⊥ ∨ N = E) ∧
          Subgroup.centralizer (E : Set U) ≤ E

def HasMinimalKleinTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasMinimalKleinTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

theorem minimal_klein_two_quartet_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasMinimalKleinTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply eight_point_additive_recurrence HasMinimalKleinTwoQuartetLocalAction
  intro U hU
  obtain ⟨ht,x,B,hB,hsize,hblocks,hfull,hmin,hself⟩ := hU
  let := ht
  obtain ⟨V,hV⟩ := two_quartet_independent_quotient_maps_le U hB hsize hblocks hfull hmin hself
  let A := Nat.card (U ≃* U)
  refine ⟨V,A,1,Nat.cast_nonneg A,zero_le_one,fun b J => ?_⟩
  have hpow : (2:ℝ)^(b/2:ℕ) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 2
    linarith
  calc
    _ ≤ (A:ℝ)*(2:ℝ)^(b/2:ℕ)+(Nat.card (OrbitQuotientMap J V):ℝ) := by
      exact_mod_cast hV b J
    _ ≤ _ := by
      rw [one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg A)) le_rfl

end Erdos1162
end M1067

section M1071
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem two_quartet_independent_klein_kernel_structure
    {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hfull : Function.Surjective (quartetTranslationCoordinates U hB hsize))
    (hind : TwoQuartetIndependentCubic U hB hsize) :
    let V := quartetTranslationKernel U hB hsize
    (∀ N : Subgroup U, N.Normal → N ≤ V → N = ⊥ ∨ N = V) ∧
    (∀ a : U, (∀ v ∈ V, a*v=v*a) → a ∈ V) :=
  ⟨two_quartet_independent_klein_kernel_minimal U hB hsize hblocks hind,
    full_quartet_klein_kernel_self_centralizing U hB hsize hfull⟩

end Erdos1162
end M1071

section M1081
open Equiv MulAction

namespace Erdos1162

local instance tripleBlockLineCapacitiesPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance tripleBlockLineCapacitiesPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem uniform_mono_rank {p : ℕ} [Fact p.Prime] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    {r t : ℕ} (h : SubrepresentationsGeneratedByAtMost ρ r) (ht : r ≤ t) :
    SubrepresentationsGeneratedByAtMost ρ t := by
  intro W
  obtain ⟨f,hf⟩ := h W
  exact GeneratedByAtMost.of_card_le (ρ := W.toRepresentation) f
    (by simpa only [Fintype.card_fin] using ht) hf

private theorem triple_block_line_capacity_of_coprime {p q v e : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hn : q ≠ p) (hd : q^e ∣ v) :
    TripleBlockLineCapacity p v (v/q^e) := by
  intro A V _ _ _ _ _ H σ hH hDim
  obtain ⟨r,h,hr⟩ := exists_subrepresentationsGeneratedByAtMost_ind (Ne.symm hn) H σ
    (hH.symm ▸ hd)
  rw [hH] at h
  have h' : r*q^e ≤ v := h.trans (by simpa only [one_mul] using Nat.mul_le_mul_right v hDim)
  apply uniform_mono_rank hr
  exact (Nat.le_div_iff_mul_le (pow_pos (Fact.out : q.Prime).pos _)).mpr h'

private theorem triple_block_line_capacity_of_primary {p v : ℕ}
    [Fact p.Prime] (hd : p ∣ v) : TripleBlockLineCapacity p v (v/p) := by
  intro A V _ _ _ _ _ H σ hH hDim
  obtain ⟨r,hr,h⟩ := induced_primary_sylow_uniform_of_dvd H σ (hH.symm ▸ hd)
  rw [hH,mul_comm p r] at h
  have h' : r*p ≤ v := h.trans (by simpa only [one_mul] using Nat.mul_le_mul_right v hDim)
  apply uniform_mono_rank hr
  exact (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mpr h'

private theorem triple_block_binary_line_capacity {v : ℕ} (hv : 8 ≤ v) :
    TripleBlockLineCapacity 2 v (3*v/8) := by
  intro A V _ _ _ _ _ H σ hH hDim
  have hs : 5 ≤ H.index := by omega
  obtain ⟨r,hr,hg⟩ := binary_induced_uniform_many_pairs H σ hs hDim
  rw [hH] at hr
  have hR : (r:ℝ)*8 ≤ 3*(v:ℝ) := by linarith only [hr]
  apply uniform_mono_rank hg
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by exact_mod_cast hR)

theorem triple_block_line_capacities_of_five_le (v : ℕ) (hv : 5 ≤ v) :
    ∃ t₂ t₃ : ℕ, t₃ ≤ t₂ ∧ TripleBlockLineCapacity 2 v t₂ ∧ TripleBlockLineCapacity 3 v t₃ ∧
      (1/2:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃+1/16 ≤ (v:ℝ)/4 := by
  by_cases h₃ : 3 ∣ v
  · refine ⟨v/3,v/3,le_rfl,?_,triple_block_line_capacity_of_primary h₃,?_⟩
    · exact triple_block_line_capacity_of_coprime (p := 2) (q := 3) (v := v) (e := 1)
        (by decide) (by simpa using h₃)
    · have h : 3*(v/3) ≤ v := by omega
      have hR : (3:ℝ)*((v/3:ℕ):ℝ) ≤ v := by exact_mod_cast h
      have hvR : (5:ℝ) ≤ v := by exact_mod_cast hv
      simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add]
      linarith only [hR,hvR]
  rcases v.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨r,hr⟩ | ⟨q,hq,hd,ho⟩
  · have hr₃ : 3 ≤ r := by
      by_contra! hn
      have hb : (2:ℕ)^r ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hv₈ : 8 ≤ v := by
      rw [hr]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hr₃
    have ht : 1 ≤ 3*v/8 := by omega
    refine ⟨3*v/8,1,ht,triple_block_binary_line_capacity hv₈,?_,?_⟩
    · intro A V _ _ _ _ _ H σ hH hDim
      have he : v/(2:ℕ)^r = 1 := by rw [hr,Nat.div_self (show 0 < (2:ℕ)^r by positivity)]
      have hc : TripleBlockLineCapacity 3 v (v/(2:ℕ)^r) :=
        triple_block_line_capacity_of_coprime (p := 3) (q := 2) (v := v) (e := r)
          (by decide) ⟨1,by simpa using hr⟩
      exact uniform_mono_rank (hc H σ hH hDim) he.le
    · have htR : ((3*v/8:ℕ):ℝ) ≤ 3*(v:ℝ)/8 := by
        have hN : (3*v/8)*8 ≤ 3*v := Nat.div_mul_le_self _ _
        have hR : ((3*v/8:ℕ):ℝ)*8 ≤ 3*(v:ℝ) := by exact_mod_cast hN
        linarith only [hR]
      have hvR : (8:ℝ) ≤ v := by exact_mod_cast hv₈
      rw [Nat.cast_sub ht]
      push_cast
      linarith only [htR,hvR]
  · have hq5 : 5 ≤ q := by
      have hnot : q ≠ 3 := fun h => h₃ (h ▸ hd)
      obtain ⟨k,hk⟩ := ho
      have := hq.two_le
      omega
    let : Fact q.Prime := ⟨hq⟩
    refine ⟨v/q,v/q,le_rfl,?_,?_,?_⟩
    · rw [← pow_one q]
      exact triple_block_line_capacity_of_coprime (p := 2) (q := q) (v := v) (e := 1)
        (by omega) (by simpa using hd)
    · rw [← pow_one q]
      exact triple_block_line_capacity_of_coprime (p := 3) (q := q) (v := v) (e := 1)
        (by omega) (by simpa using hd)
    · have h : 5*(v/q) ≤ v := (Nat.mul_le_mul_right (v/q) hq5).trans (Nat.mul_div_le _ _)
      have hR : (5:ℝ)*((v/q:ℕ):ℝ) ≤ v := by exact_mod_cast h
      have hvR : (5:ℝ) ≤ v := by exact_mod_cast hv
      simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add]
      linarith only [hR,hvR]

theorem triple_block_line_capacities_of_four :
    TripleBlockLineCapacity 2 4 2 ∧ TripleBlockLineCapacity 3 4 1 :=
  ⟨triple_block_line_capacity_of_primary (p := 2) (v := 4) (by decide),
    triple_block_line_capacity_of_coprime (p := 3) (q := 2) (v := 4) (e := 2)
      (by decide) (by decide)⟩

end Erdos1162
end M1081

section M70
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def HasStrictSemisimpleCover {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (M : Subgroup U) (_ : M.Normal), Nonempty (DirectPowerDecomposition M) ∧
    ∃ (v : ℕ), v < 2*(w/2) ∧ ∃ (C : Subgroup (Perm (Fin v))) (p : C →* U ⧸ M), Function.Surjective p

theorem HasStrictSemisimpleCover.of_quotient_cover {w v : ℕ} (U : Subgroup (Perm (Fin w)))
    (M : Subgroup U) [M.Normal] (D : DirectPowerDecomposition M)
    (hv : v < 2*(w/2)) (C : Subgroup (Perm (Fin v))) (p : C →* U ⧸ M)
    (hp : Function.Surjective p) : HasStrictSemisimpleCover U :=
  ⟨M,inferInstance,⟨D⟩,v,hv,C,p,hp⟩

theorem hasStrictSemisimpleCover_of_small_suborbit {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (hproper : ¬ alternatingGroup (Fin w) ≤ U) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (x : Fin w) (s : Set (Fin w))
    (hxs : x ∉ s) (hpos : 0 < s.ncard) (hsmall : s.ncard ≤ 3)
    (hstable : ∀ g : stabilizer U x, (g.val : U) • s = s) : HasStrictSemisimpleCover U := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨C,p,hp⟩ := quotient_has_small_suborbit_comparator U M hU hproper x s hxs hsmall hstable
  have hw : 2 ≤ w := by
    have h := Set.ncard_le_card (insert x s)
    rw [Set.ncard_insert_of_notMem hxs, Nat.card_fin] at h
    omega
  exact ⟨M,inferInstance,nonempty_directPowerDecomposition_of_minimal M hnc hmin,
    w-(s.ncard+1),by omega,C,p,hp⟩

def HasBoundedSemisimpleCoverAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasStrictSemisimpleCover U ∧ ∃ u, InducesLocalAction H u U

private theorem count_ratio_eq_totalRatio (n : ℕ) :
    (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) n := by
  simp [subgroupFamilyRatio]

theorem forward_row_of_strict_quotient_recurrence {w : ℕ} (hw : 0 < w)
    (U : Subgroup (Perm (Fin w))) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrow, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b < n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) b ≤ ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m :=
    Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb,count_ratio_eq_totalRatio] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

theorem strict_semisimple_cover_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : HasStrictSemisimpleCover U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨M,hM,⟨D⟩,v,hv,C,p,hp⟩ := hU
  let := hM
  have hw : 0 < w := by omega
  obtain ⟨K,hK,hrow⟩ := semisimple_cover_strict_recurrence U M D C p hp hv hcoarse
  exact ⟨K,hK,forward_row_of_strict_quotient_recurrence hw U hK hrow⟩

theorem bounded_semisimple_cover_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSemisimpleCoverAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasStrictSemisimpleCover U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => strict_semisimple_cover_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSemisimpleCoverAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := by
    intro H J he
    apply Subtype.ext
    exact congrArg (fun x : Σ t : T, Rows t => x.2.val) he
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162
end M70

section M103
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

def largeOrbitOrderCutoff (w : ℕ) : ℕ :=
  2^(w/(1024*(Nat.log 2 w+1)))

theorem large_small_order_orbit_deletion :
    ∀ᶠ w : ℕ in atTop, ∀ b : ℕ,
      subgroupFamilyRatio (b+w) (HasSmallLocalAction w (largeOrbitOrderCutoff w)) ≤
        (2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio b (fun _ => True) := by
  filter_upwards [large_width_marked_count_ratio] with w hrow
  intro b
  let l := Nat.log 2 w+1
  let k := w/(1024*l)
  let m := l*w*k+k*(b+2*k)
  have hl : w ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) w).le
  have hf : w.factorial^k ≤ 2^(l*w*k) := by
    rw [pow_mul 2 (l*w) k,pow_mul 2 l w]
    exact Nat.pow_le_pow_left (w.factorial_le_pow.trans (Nat.pow_le_pow_left hl w)) _
  have hk : k*(1024*l) ≤ w := Nat.div_mul_le_self ..
  have hlpos : 1 ≤ l := Nat.succ_pos _
  have hk' : 1024*k ≤ w := by
    nlinarith only [hk,Nat.mul_le_mul_right k hlpos]
  have hkw : 2*k ≤ w := by omega
  have hm : 512*m ≤ w*(b+w) := by
    dsimp [m]
    nlinarith only [Nat.mul_le_mul_right w hk,Nat.mul_le_mul_right b hk',
      Nat.mul_le_mul_right (2*k) hk',Nat.mul_le_mul_left w hkw,Nat.zero_le (w*b)]
  have hcost : (2:ℝ)^m ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<512)).mpr
    have hm' : (512:ℝ)*(m:ℝ) ≤ (w:ℝ)*(b+w) := by exact_mod_cast hm
    linarith only [hm']
  have hcompare : w.factorial^k*2^(k*(b+2*k)) ≤ 2^m := by
    rw [show m = l*w*k+k*(b+2*k) by rfl,pow_add]
    exact Nat.mul_le_mul_right _ hf
  let S := {H : Subgroup (Perm (Fin (b+w))) // HasSmallLocalAction w (largeOrbitOrderCutoff w) H}
  have hraw : Nat.card S ≤ (b+w).descFactorial w * 2^m * Nat.card (Subgroup (Perm (Fin b))) :=
    (card_small_local_actions_le b w k (largeOrbitOrderCutoff w) le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcompare))
  have h := hrow b 0 (2^m) S (by omega) (by exact_mod_cast hcost) (by simpa only [Nat.add_zero] using hraw)
  simpa only [Nat.add_zero,subgroupFamilyRatio,S] using h

theorem large_small_order_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
        HasSmallLocalAction w (largeOrbitOrderCutoff w) H) ≤
          (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  simpa only [one_mul] using large_width_recurrence (C := 1)
    (fun _ w => HasSmallLocalAction w (largeOrbitOrderCutoff w)) (fun _ => 0) (by norm_num) (by
      filter_upwards [large_small_order_orbit_deletion,eventually_ge_atTop 1] with w hrow hw
      refine ⟨by omega,?_⟩
      simpa only [Nat.add_zero,one_mul] using hrow)

end Erdos1162
end M103

section M138
open Equiv Filter
open scoped BigOperators IsMulCommutative

namespace Erdos1162

theorem elementary_binary_quotient_maps_le_cold {U : Type} [Group U] [Finite U]
    (K : Subgroup U) [K.Normal] [IsMulCommutative K] (hpow : ∀ x : K, x^2 = 1) (t : ℕ)
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation K 2).dual t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      FourQuartetColdExterior (Nat.card U) J →
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          D*(2:ℝ)^((51/200:ℝ)*t*b)*Nat.card (OrbitQuotientMap J (U ⧸ K)) := by
  let Q := U ⧸ K
  let π := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : IsMulCommutative π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  let e : π.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  have hsep := separates_of_dual_generators 2 π e (conjRepresentation K 2) id
    (fun g x => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q
  refine ⟨D,by positivity,?_⟩
  intro b J hJ
  let A : ℝ := (2:ℝ)^((51/200:ℝ)*b)
  have hchar (T : OrbitFibre J Q) : Nat.card (T.exteriorKernel →* Multiplicative (ZMod 2)) ≤ ⌊A⌋₊ := by
    obtain ⟨hle,hidx⟩ := exteriorKernel_index_le T
    exact Nat.le_floor (hJ _ hle (hidx.trans (Nat.card_le_card_of_surjective π hπ)))
  have hcount := quotient_maps_le_of_exterior_character_bound π hπ J hsep hchar
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤ (D:ℝ)*(⌊A⌋₊:ℝ)^t *
      Nat.card (OrbitQuotientMap J Q) := by exact_mod_cast hcount
  have hA : A^t = (2:ℝ)^((51/200:ℝ)*t*b) := by
    dsimp [A]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  apply hreal.trans
  rw [← hA]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by dsimp [A]; positivity)) t)
    (Nat.cast_nonneg D)) (Nat.cast_nonneg _)

theorem elementary_binary_short_comparator_forward_row {w v : ℕ}
    (U : Subgroup (Perm (Fin w))) (K : Subgroup U) [K.Normal] [IsMulCommutative K]
    (hpow : ∀ x : K, x^2 = 1) (t : ℕ)
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation K 2).dual t)
    (f : (U ⧸ K) →* Perm (Fin v)) (hf : Function.Injective f) (hv : v < w)
    (hgap : (51/200:ℝ)*t+1/32+1/8 ≤ (((w-v)/2:ℕ):ℝ)/4)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        D*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨D,hD,hcount⟩ := elementary_binary_quotient_maps_le_cold K hpow t hgen
  apply local_action_forward_row_of_cold_hot hv U (fun _ => BinaryCharacterHotExterior (Nat.card U))
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
  have hrow := binary_character_cold_marked_row U f.range hv D ((51/200:ℝ)*t) hD (by positivity) hgap (by
    intro b J hJ
    have h := hcount b J hJ
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
    exact h)
  obtain ⟨C,hC,hrow⟩ := hrow
  refine ⟨C,hC,hrow.mono fun b hb => (familyRatio_mono (b+w) ?_).trans hb⟩
  rintro H ⟨u,hu,hnot⟩
  exact ⟨u,hu,fun F hF hi => not_lt.mp fun hbad => hnot ⟨F,hF,hi,hbad⟩⟩

end Erdos1162
end M138
