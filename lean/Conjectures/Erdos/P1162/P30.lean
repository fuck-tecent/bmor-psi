import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P29
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Pi
import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M574
open Equiv MulAction

namespace Erdos1162

private theorem sum_le_logb_three_div_twentySeven_mul_sq_add {t : ℕ} (c ν r : Fin t → ℝ)
    (Z : Finset (Fin t)) {X : ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ Real.logb 2 3 / 2)
    (hc : Monotone c) (hcZ : ∀ k ∈ Z, c k = Real.logb 2 3 / 3) (hν : ∀ k, 0 ≤ ν k)
    (hr : ∀ k, r k ≤ 2 / 9 * ν k + 1 / 9 * ν k * if k ∈ Z then 1 else 0)
    (hX : ∑ k, c k * ν k * r k ≤ X) :
    ∑ k, (c k * ν k + ∑ j ∈ Finset.univ.filter (· < k), (c k - c j) * ν j) * r k ≤
      Real.logb 2 3 / 27 * (∑ k, ν k) ^ 2 + X := by
  have hl : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  have hκ : 0 < Real.logb 2 3 / 2 := by positivity

  have hcκ : ∀ k, Real.logb 2 3 / 2 * (c k / (Real.logb 2 3 / 2)) = c k :=
    fun k => mul_div_cancel₀ _ hκ.ne'
  have hY := tableauEnergy_le_two_div_twentySeven_mul_sq Z (c := fun k => c k / (Real.logb 2 3 / 2))
    (n := ν) (r := r) (fun k => div_nonneg (hc0 k) hκ.le) (fun k => (div_le_one hκ).mpr (hc1 k)) hν
    (fun _ _ h => div_le_div_of_nonneg_right (hc h) hκ.le)
    (fun k hk => by
      rw [hcZ k hk]
      field_simp) hr
  have h := sum_le_mul_add_of_tableauEnergy_le (C := Real.logb 2 3 / 2)
    (c := fun k => c k / (Real.logb 2 3 / 2)) (n := ν) (r := r) (X := X) hκ.le
    (by simpa only [hcκ] using hX) hY
  simp only [hcκ] at h
  linarith

theorem card_oddSubdirectFamily_le_of_isPretransitive {t : ℕ} {X : Fin t → Type*}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] (U : ∀ i, Subgroup (Perm (X i)))
    (htrans : ∀ i, IsPretransitive (U i) (X i)) (hnil : ∀ i, Group.IsNilpotent (U i))
    (hodd : ∀ i, Odd (Nat.card (U i))) {B : ℝ} {K : ℕ}
    (hB : ∀ i, Real.logb 2 (Nat.card (U i)) ≤ B) (hK : ∀ i, Nat.card (U i) ≤ K) :
    (Nat.card (OddSubdirectFamily fun i => U i) : ℝ) ≤
      t.factorial * (t + 1) ^ (2 ^ K * t) *
        2 ^ (Real.logb 2 3 / 27 * (∑ i, (Nat.card (X i) : ℝ)) ^ 2 + t * B ^ 2) := by
  classical
  have := htrans
  have := hnil

  obtain ⟨w, hw⟩ : ∃ w : Fin t → ℕ, ∀ i, w i = Nat.card (X i) := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ i, 0 < w i := fun i => (hw i).symm ▸ Nat.card_pos

  have hlog : ∀ i, Real.logb 2 (Nat.card (U i)) ≤ Real.logb 2 3 / 2 * w i := fun i => by
    rw [hw i]
    exact logb_card_le_logb_three_div_two_mul_card (G := U i) (Y := X i) (hodd i)
  refine card_oddSubdirectFamily_le_of_card_tableauFamily_le hK w (by positivity) fun H => ?_

  refine (card_tableauFamily_le_two_rpow (A := fun k => U ((signature H.1 w).1 k))
    (fun k => (signature H.1 w).2.chain ((signature H.1 w).1 k) k)
    (fun k j => (signature H.1 w).2.chain ((signature H.1 w).1 j) k)
    (densitySequence H.1 w (signature H.1 w).1) (fun j => (w ((signature H.1 w).1 j) : ℝ))
    (fun k j hjk => logb_card_signature_chain_le_densitySequence_mul H.1 hw0 hjk)
    (fun j => logb_card_signature_chain_eq_densitySequence_mul H.1 hw0 j)).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have hS : ∑ k, (w ((signature H.1 w).1 k) : ℝ) = ∑ i, (Nat.card (X i) : ℝ) := by
    rw [Equiv.sum_comp (signature H.1 w).1 (fun i => (w i : ℝ))]
    simp only [hw]
  rw [← hS]
  have hnormal (k : Fin t) :
      ((signature H.1 w).2.chain ((signature H.1 w).1 k) k).Normal :=
    signature_chain_normal H.2.1 w _ k

  let Z : Finset (Fin t) := Finset.univ.filter fun k =>
    Nat.card (X ((signature H.1 w).1 k)) = 3 ∧
      (signature H.1 w).2.chain ((signature H.1 w).1 k) k ≠ ⊥
  refine sum_le_logb_three_div_twentySeven_mul_sq_add _ _ _ Z
    (densitySequence_nonneg H.1 w _) (densitySequence_le H.1 hw0 hlog _)
    ((isDensityOrder_densityOrder H.1 w).monotone_densitySequence hw0) (fun k hk => ?_)
    (fun k => Nat.cast_nonneg _) (fun k => ?_) ?_
  · 
    obtain ⟨h3, hne⟩ := (Finset.mem_filter.mp hk).2
    have hL := logb_card_signature_chain_eq_densitySequence_mul H.1 hw0 k
    rw [card_subgroup_eq_three_of_odd (hodd _) h3 hne, hw, h3] at hL
    push_cast at hL
    linarith
  · 
    have h := normalGenerationNumber_le_two_mul_card_div_nine_add_of_odd
      (G := U ((signature H.1 w).1 k)) (Y := X ((signature H.1 w).1 k)) (hodd _)
      ((signature H.1 w).2.chain ((signature H.1 w).1 k) k)
    by_cases hk : k ∈ Z
    · rw [ite_eq_left (Finset.mem_filter.mp hk).2, ← hw] at h
      rw [ite_eq_left hk]
      linarith
    · rw [ite_eq_right fun h' => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩), ← hw] at h
      rw [ite_eq_right hk]
      linarith
  · 
    have hdiag := sum_logb_card_mul_normalGenerationNumber_le
      (V := fun k => U ((signature H.1 w).1 k))
      (fun k => (signature H.1 w).2.chain ((signature H.1 w).1 k) k) (B := B) fun k => hB _
    rw [Fintype.card_fin] at hdiag
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) hdiag
    rw [logb_card_signature_chain_eq_densitySequence_mul H.1 hw0 k]

theorem oddSubdirectCountBound : OddSubdirectCountBound := by
  intro t X _ _ U htrans hnil hodd B K hB hK
  have h := card_oddSubdirectFamily_le_of_isPretransitive U htrans hnil
    (fun i => Nat.not_even_iff_odd.mp fun he => hodd i (even_iff_two_dvd.mp he)) hB hK
  push_cast
  exact h

end Erdos1162
end M574

section M588
namespace Erdos1162.BoundedOrbitCount

theorem nilpotentGeneration_of_bounded_socle_induction
    (h : ∀ (L B M : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      HasSocleLengthAtMost G L → HasChiefSectionsBoundedBy G B → HasAbelianSectionsWithAtMostPrimeFactors G M →
      ∃ (K : Subgroup G) (S : Finset G), Group.IsNilpotent K ∧
        S.card ≤ L*(B.factorial+1)*M.sqrt ∧ Subgroup.closure ((S : Set G) ∪ K) = ⊤)
    (C : ℕ) :
    NilpotentGeneration C ((C.factorial*(C.factorial.factorial+1))*(2*C.factorial)) := by
  apply nilpotentGeneration_of_section_generation
  intro b G hs hG hB M hM
  let : Group.IsSolvable G := hs
  exact h _ _ _ G (bounded_orbit_socle_height G hG) hB hM

end Erdos1162.BoundedOrbitCount
end M588

section M644
open Equiv Filter MulAction

namespace Erdos1162

open WreathProduct

def BoundedCommutativeWreathNormalGeneration : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
    ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
        (∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → IsMulCommutative N →
        (normalGenerationNumber ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker:ℝ) ≤ ε*s

theorem bounded_commutative_wreath_rank_increment_of_normal_generation
    (h : BoundedCommutativeWreathNormalGeneration) : BoundedCommutativeWreathRankIncrement := by
  intro B ε hε
  filter_upwards [h B ε hε] with s hs
  intro A D _ _ _ _ Q ht hB ρ hρ hTop hFull N _ hN hMin hAbelian
  let φ := QuotientGroup.mk' N
  let f := (WreathProduct.map φ).comp ρ
  let : IsMulCommutative φ.ker := by
    rw [show φ.ker = N from QuotientGroup.ker_mk' N]
    exact hAbelian
  let : IsMulCommutative ((WreathProduct.map φ).comp ρ).ker := ⟨⟨fun a b => by
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    change WreathProduct.kernelCoordinate ρ φ i (a*b) =
      WreathProduct.kernelCoordinate ρ φ i (b*a)
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _⟩⟩
  have hr : (Group.rank A:ℝ) ≤ (Group.rank f.range:ℝ) + (normalGenerationNumber f.ker:ℝ) := by
    exact_mod_cast (rank_le_normalGen_ker_add_rank_range f).trans_eq (Nat.add_comm _ _)
  exact hr.trans (add_le_add le_rfl (hs A D Q ht hB ρ hρ hTop hFull N hN hMin hAbelian))

end Erdos1162
end M644

section M678
open Equiv

namespace Erdos1162

local instance finitePrimeJointHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem coprime_exterior_character_count_cube_le {b p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hcop : p.Coprime r)
    (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod p)) * Nat.card (F →* Multiplicative (ZMod r)))^3 ≤ 3^b := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let T := Multiplicative (ZMod p) × Multiplicative (ZMod r)
  let : IsCyclic T := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    simpa only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod] using hcop⟩
  let f : (F →* Multiplicative (ZMod p)) × (F →* Multiplicative (ZMod r)) → (F →* T) :=
    fun χ => χ.1.prod χ.2
  have hf : Function.Injective f := by
    intro χ ψ he
    exact Prod.ext
      (MonoidHom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun he x))
      (MonoidHom.ext fun x => congrArg Prod.snd (DFunLike.congr_fun he x))
  have h := (Nat.card_le_card_of_injective f hf).trans
    ((Nat.card_congr (Group.Abelianization.lift : (F →* T) ≃ (Group.Abelianization F →* T))).le.trans
      card_hom_to_cyclic_le)
  rw [Nat.card_prod] at h
  exact (Nat.pow_le_pow_left h 3).trans (by
    simpa only [Nat.card_fin] using
      card_abelianization_pow_three_le_three_pow (G := F) (Y := Fin b))

theorem exists_bounded_index_coprime_character_budget {b p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (hcop : p.Coprime r) (J : Subgroup (Perm (Fin b))) (d : ℕ) (hd : 1 ≤ d) :
    ∃ Mp Mr Ap Ar : ℕ,
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ Mp ∧
        Nat.card (F →* Multiplicative (ZMod r)) ≤ Mr) ∧
      Mp ≤ p^d*Ap ∧ Mr ≤ r^d*Ar ∧ (Ap*Ar)^3 ≤ 3^b := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let j : P := ⟨J,le_rfl,by simpa using hd⟩
  have hne : (Finset.univ : Finset P).Nonempty := ⟨j,Finset.mem_univ j⟩
  let chars (l : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod l))
  obtain ⟨Fp,_,hFp⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars p F.val) hne
  obtain ⟨Fr,_,hFr⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars r F.val) hne
  let F := Fp.val ⊓ Fr.val
  have hip : F.relIndex Fp.val ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right Fp.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans Fr.property.2
  have hir : F.relIndex Fr.val ≤ d := by
    rw [Subgroup.inf_relIndex_right]
    exact (Subgroup.relIndex_le_of_le_right Fr.property.1 (by
      exact Subgroup.index_ne_zero_of_finite)).trans Fp.property.2
  have cap (l : ℕ) (hl : 0 < l) (S : P) (hle : F ≤ S.val) (hi : F.relIndex S.val ≤ d) :
      chars l S.val ≤ l^d*chars l F := by
    let : NeZero l := ⟨hl.ne'⟩
    apply (card_hom_le_card_relative_restriction_mul (T := Multiplicative (ZMod l)) hle).trans
    simp only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    rw [mul_comm (l^d)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl hi)
  refine ⟨chars p Fp.val,chars r Fr.val,chars p F,chars r F,?_,
    cap p hp Fp inf_le_left hip,cap r hr Fr inf_le_right hir,
    coprime_exterior_character_count_cube_le hp hr hcop F⟩
  intro K hle hindex
  let k : P := ⟨K,hle,hindex⟩
  exact ⟨hFp k (Finset.mem_univ k),hFr k (Finset.mem_univ k)⟩

theorem OrbitFibre.SeparatesKernelQuotients.mono {U Q C : Type} [Group U] [Group Q] [Group C]
    {π : U →* Q} {t T : ℕ} (h : OrbitFibre.SeparatesKernelQuotients π C t) (ht : t ≤ T) :
    OrbitFibre.SeparatesKernelQuotients π C T := by
  classical
  intro I
  obtain ⟨χ,hχ,hsep⟩ := h I
  let e : Fin t ↪ Fin T := Fin.castLEEmb ht
  let ψ := Function.extend e χ (fun _ => 1)
  refine ⟨ψ,?_,?_⟩
  · intro j x hx
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := hj
      rw [show ψ (e k) = χ k from e.injective.extend_apply χ (fun _ => 1) k]
      exact hχ k hx
    · rw [show ψ j = 1 from Function.extend_apply' χ (fun _ => 1) j hj]
      exact MonoidHom.mem_ker.mpr rfl
  · intro x hx
    apply hsep x
    intro u j
    simpa only [ψ,e.injective.extend_apply] using hx u (e j)

theorem quotient_maps_le_of_joint_coprime_character_bounds {U R Q : Type}
    [Group U] [Group R] [Group Q] [Finite U] [Finite R] [Finite Q]
    (π : U →* R) (hπ : Function.Surjective π) [IsMulCommutative π.ker]
    (q : R →* Q) (hq : Function.Surjective q) [IsMulCommutative q.ker]
    {p r tp tr t : ℕ} (hp : 0 < p) (hr : 0 < r) (hcop : p.Coprime r)
    (hpsep : OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) tp)
    (hrsep : OrbitFibre.SeparatesKernelQuotients q (Multiplicative (ZMod r)) tr)
    (htp : tp ≤ t) (htr : tr ≤ t) :
    ∃ C : ℕ, ∀ b (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (C:ℝ)*(2:ℝ)^((8/15:ℝ)*t*b)*Nat.card (OrbitQuotientMap J Q) := by
  let : NeZero p := ⟨hp.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let d := Nat.card U
  let Dp := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  let Dr := Nat.card (OrbitFibre.InvariantKernelSubgroups q) * Nat.card q.ker ^ Group.rank Q
  let C := (Dp*Dr)*(p^d*r^d)^t
  have hd : 1 ≤ d := Nat.card_pos
  have hR : Nat.card R ≤ d := Nat.card_le_card_of_surjective π hπ
  have hQ : Nat.card Q ≤ d := (Nat.card_le_card_of_surjective q hq).trans hR
  refine ⟨C,fun b J => ?_⟩
  obtain ⟨Mp,Mr,Ap,Ar,hcaps,hMp,hMr,hjoint⟩ :=
    exists_bounded_index_coprime_character_budget hp hr hcop J d hd
  have hprime : Nat.card (OrbitQuotientMap J U) ≤
      Dp*Mp^t*Nat.card (OrbitQuotientMap J R) :=
    quotient_maps_le_of_exterior_character_bound π hπ J (hpsep.mono htp) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcaps _ hle (hi.trans hR)).1)
  have hsecond : Nat.card (OrbitQuotientMap J R) ≤
      Dr*Mr^t*Nat.card (OrbitQuotientMap J Q) :=
    quotient_maps_le_of_exterior_character_bound q hq J (hrsep.mono htr) (fun F => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le F
      exact (hcaps _ hle (hi.trans hQ)).2)
  have hM : Mp*Mr ≤ (p^d*r^d)*(Ap*Ar) := (Nat.mul_le_mul hMp hMr).trans_eq (by ring)
  have hn : Nat.card (OrbitQuotientMap J U) ≤ C*(Ap*Ar)^t*Nat.card (OrbitQuotientMap J Q) := by
    calc
      _ ≤ Dp*Mp^t*(Dr*Mr^t*Nat.card (OrbitQuotientMap J Q)) :=
        hprime.trans (Nat.mul_le_mul_left _ hsecond)
      _ = (Dp*Dr)*(Mp*Mr)^t*Nat.card (OrbitQuotientMap J Q) := by rw [mul_pow]; ring
      _ ≤ (Dp*Dr)*((p^d*r^d)*(Ap*Ar))^t*Nat.card (OrbitQuotientMap J Q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM t))
      _ = _ := by rw [mul_pow]; dsimp only [C]; ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (C:ℝ)*((Ap*Ar:ℕ):ℝ)^t*Nat.card (OrbitQuotientMap J Q) := by exact_mod_cast hn
  have hj : ((Ap*Ar:ℕ):ℝ)^t ≤ (2:ℝ)^((8/15:ℝ)*t*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^t :=
        pow_le_pow_left₀ (by positivity)
          (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) t
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring
  exact hreal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity))

end Erdos1162
end M678

section M726
open Equiv
open scoped BigOperators

namespace Erdos1162

noncomputable def cyclicFourPacketLabels (a : ℕ) : Fin a × MulZMod4 ≃ Fin (4*a) :=
  Finite.equivFinOfCardEq (by rw [Nat.card_prod,Nat.card_fin,natCard_mulZMod4,mul_comm])

noncomputable def cyclicFourPacketPerm (a : ℕ) : MulZMod4Pow a →* Perm (Fin (4*a)) := by
  let act : MulZMod4Pow a →* Perm (Fin a × MulZMod4) :=
    { toFun := fun x => Equiv.prodCongrRight fun i => MulAction.toPerm (Multiplicative.ofAdd (x.toAdd i))
      map_one' := by ext z <;> simp [MulAction.toPerm_apply]
      map_mul' x y := by ext z <;> simp [MulAction.toPerm_apply,mul_assoc] }
  exact (cyclicFourPacketLabels a).permCongrHom.toMonoidHom.comp act

theorem cyclicFourPacketPerm_apply (a : ℕ) (x : MulZMod4Pow a)
    (i : Fin a) (z : MulZMod4) :
    cyclicFourPacketPerm a x (cyclicFourPacketLabels a (i,z)) =
      cyclicFourPacketLabels a (i,Multiplicative.ofAdd (x.toAdd i)*z) := by
  change cyclicFourPacketLabels a ((Equiv.prodCongrRight fun j =>
    MulAction.toPerm (Multiplicative.ofAdd (x.toAdd j))) ((cyclicFourPacketLabels a).symm
      (cyclicFourPacketLabels a (i,z)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def placeCyclicFourPacket {b a : ℕ} (u : Fin (4*a) ↪ Fin (b+4*a)) :
    Perm (Fin b) × MulZMod4Pow a →* Perm (Fin (b+4*a)) :=
  (supportAction u (cyclicFourPacketPerm a).range).comp
    ((MonoidHom.id _).prodMap (cyclicFourPacketPerm a).rangeRestrict)

def HasCyclicFourPacket (b a : ℕ) (H : Subgroup (Perm (Fin (b+4*a)))) : Prop :=
  ∃ u : Fin (4*a) ↪ Fin (b+4*a), H ≤ (placeCyclicFourPacket u).range

theorem hasCyclicFourPacket_of_action {b a : ℕ} (H : Subgroup (Perm (Fin (b+4*a))))
    (u : Fin (4*a) ↪ Fin (b+4*a))
    (h : ∀ g ∈ H, ∃ x : MulZMod4Pow a, ∀ i, g (u i) = u (cyclicFourPacketPerm a x i)) :
    HasCyclicFourPacket b a H := by
  refine ⟨u,?_⟩
  intro g hg
  obtain ⟨x,hx⟩ := h g hg
  obtain ⟨k,hk⟩ := exists_supportAction u (cyclicFourPacketPerm a).range g
    ((cyclicFourPacketPerm a).rangeRestrict x) hx
  exact ⟨(k,x),hk⟩

private theorem cyclic_four_product_card_le (b a : ℕ) :
    Nat.card (Subgroup (Perm (Fin b) × MulZMod4Pow a)) ≤
      Nat.card (Subgroup (Perm (Fin b))) * Nat.card (Subgroup (MulZMod4Pow a)) *
        (2^(b/2))^a := by
  classical
  let T := MulZMod4Pow a
  let G := Perm (Fin b)
  let groupCode (H : Subgroup (G × T)) : Σ J : Subgroup G, AbelianHallFibre J T :=
    ⟨H.map (MonoidHom.fst G T),H,rfl⟩
  have hi : Function.Injective groupCode := fun _ _ h => congrArg (fun x => x.2.val) h
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let : Fintype (Subgroup T) := Fintype.ofFinite _
  let (J : Subgroup G) (N : Subgroup T) : Fintype (J →* T ⧸ N) := by
    let : Fintype J := Fintype.ofFinite _
    let : Fintype (T ⧸ N) := Fintype.ofFinite _
    exact Fintype.ofInjective (fun f : J →* T ⧸ N => (f : J → T ⧸ N)) DFunLike.coe_injective
  have hFibre (J : Subgroup G) : Nat.card (AbelianHallFibre J T) ≤
      Nat.card (Subgroup T) * (2^(b/2))^a := by
    apply (Nat.card_le_card_of_injective AbelianHallFibre.code AbelianHallFibre.code_injective).trans
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Subgroup T, (2^(b/2))^a :=
        Finset.sum_le_sum fun N _ => card_hom_mulZMod4Pow_quotient_le J N
      _ = _ := by simp [Nat.card_eq_fintype_card]
  apply (Nat.card_le_card_of_injective groupCode hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Subgroup G, Nat.card (Subgroup T) * (2^(b/2))^a :=
      Finset.sum_le_sum fun J _ => hFibre J
    _ = _ := by
      change (∑ _ : Subgroup G, Nat.card (Subgroup T) * (2^(b/2))^a) =
        Nat.card (Subgroup G) * Nat.card (Subgroup T) * (2^(b/2))^a
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_assoc]
      rfl

theorem card_cyclic_four_packet_le (b a : ℕ) :
    Nat.card {H // HasCyclicFourPacket b a H} ≤
      (b+4*a).descFactorial (4*a) * (Nat.card (Subgroup (Perm (Fin b))) *
        Nat.card (Subgroup (MulZMod4Pow a)) * (2^(b/2))^a) := by
  classical
  let X := {H // HasCyclicFourPacket b a H}
  let Code := (Fin (4*a) ↪ Fin (b+4*a)) × Subgroup (Perm (Fin b) × MulZMod4Pow a)
  let build (z : Code) := z.2.map (placeCyclicFourPacket z.1)
  let encode (H : X) : Code := ⟨H.property.choose,H.val.comap (placeCyclicFourPacket H.property.choose)⟩
  have recover (H : X) : build (encode H) = H.val :=
    Subgroup.map_comap_eq_self H.property.choose_spec
  have hinj : Function.Injective encode := fun H J h =>
    Subtype.ext ((recover H).symm.trans ((congrArg build h).trans (recover J)))
  have h := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _ ↪ Fin _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ (cyclic_four_product_card_le b a))

end Erdos1162
end M726

section M748
namespace Erdos1162

theorem cyclicFour_mixedRankExponent_le (r a c k t j : ℕ)
    (hc : 2*c ≤ r) (ht : t < a) :
    (k:ℝ)*((r:ℝ)+a-2*j+t+j-k) + (j:ℝ)*((a:ℝ)+c+16-j) ≤
      (((r:ℝ)+2*a)-1)^2/4 + 91 := by
  let R : ℝ := (r:ℝ)+2*a-1
  have hc' : (2:ℝ)*c ≤ r := by exact_mod_cast hc
  have ht' : (t:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt ht
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hleft : (r:ℝ)+a-2*j+t+j-k ≤ R-j-k := by
    dsimp only [R]
    linarith only [ht']
  have hright : (a:ℝ)+c+16-R/2 ≤ 33/2 := by
    dsimp only [R]
    linarith only [hc']
  have hprod := mul_le_mul_of_nonneg_left hright hj
  calc
    _ ≤ (k:ℝ)*(R-j-k) + (j:ℝ)*((a:ℝ)+c+16-j) := add_le_add (mul_le_mul_of_nonneg_left hleft hk) le_rfl
    _ = R^2/4 + ((a:ℝ)+c+16-R/2)*j - 3/4*(j:ℝ)^2 - ((k:ℝ)-(R-j)/2)^2 := by
      ring
    _ ≤ R^2/4 + 91 := by
      nlinarith only [hprod, sq_nonneg ((j:ℝ)-11), sq_nonneg ((k:ℝ)-(R-j)/2)]

theorem cyclicFour_mixedRankTerm_le (r a c k t j : ℕ)
    (hc : 2*c ≤ r) (ht : t < a) (hj : j ≤ c) :
    (binaryRankCount c j:ℝ) *
        (2:ℝ)^((k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+16)) ≤
      4*(2:ℝ)^(92-((r:ℝ)+2*a)/2)*
        Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → ZMod 2)) := by
  let R : ℝ := (r:ℝ)+2*a
  have hG : (2:ℝ)^(R^2/4-1/4) ≤
      Nat.card (Submodule (ZMod 2) (Fin (r+2*a) → ZMod 2)) := by
    simpa only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (quadratic_le_card_binarySubspace (r+2*a))
  have hB : (binaryRankCount c j:ℝ) ≤ 4*(2:ℝ)^((j:ℝ)*((c:ℝ)-j)) := by
    have hn : (binaryRankCount c j:ℝ) ≤ 4*(2:ℝ)^((c-j)*j) := by
      exact_mod_cast binaryRankCount_le_four_mul_pow c j
    rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hj, mul_comm ((c:ℝ)-j)] at hn
    exact hn
  have hE := cyclicFour_mixedRankExponent_le r a c k t j hc ht
  have hE' : (k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+c+16-j) ≤
      (92-R/2)+(R^2/4-1/4) := by
    change _ ≤ (92-((r:ℝ)+2*a)/2)+(((r:ℝ)+2*a)^2/4-1/4)
    nlinarith only [hE]
  calc
    _ ≤ (4*(2:ℝ)^((j:ℝ)*((c:ℝ)-j))) *
        (2:ℝ)^((k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+16)) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = 4*(2:ℝ)^((k:ℝ)*((r:ℝ)+a-2*j+t+j-k)+(j:ℝ)*((a:ℝ)+c+16-j)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
      ring
    _ ≤ 4*(2:ℝ)^((92-R/2)+(R^2/4-1/4)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE') (by norm_num)
    _ = 4*(2:ℝ)^(92-R/2)*(2:ℝ)^(R^2/4-1/4) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

end Erdos1162
end M748

noncomputable section M753
open scoped BigOperators Classical

namespace Erdos1162

local instance {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

variable {G : Type} [Group G] {d a : ℕ} {W ι : Type} [Fintype ι]
  [AddCommGroup W] [Module (ZMod 2) W]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

abbrev FullMixedCyclicFourSubgroup (f : G →* Multiplicative (Fin d → (ZMod 2)))
    (e : (Fin d → (ZMod 2)) ≃ₗ[(ZMod 2)] ((W × ((Fin a → (ZMod 2)))) × ∀ i, V i)) :=
  {H : Subgroup G //
    (∀ i, Function.Surjective (fun h : H => (e (f h.val).toAdd).1.2 i)) ∧
    (∀ i, Function.Surjective (fun h : H => (e (f h.val).toAdd).2 i))}

private def mixedCyclicFourRelationCoordinates :
    (Fin a ⊕ ι → (ZMod 2)) ≃ₗ[(ZMod 2)] (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) :=
  LinearEquiv.sumPiEquivProdPi (ZMod 2) (Fin a) ι (fun _ => (ZMod 2))

private theorem mixedCyclicFourRelations_incident
    (f : G →* Multiplicative (Fin d → (ZMod 2)))
    (κ : Multiplicative (Fin a ⊕ ι → (ZMod 2)) ≃* f.ker)
    (e : (Fin d → (ZMod 2)) ≃ₗ[(ZMod 2)] ((W × ((Fin a → (ZMod 2)))) × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G, binaryQuadraticSquareCoordinate f κ g =
      Sum.elim (fun i => (e (f g).toAdd).1.2 i) (fun i => q i ((e (f g).toAdd).2 i)))
    {H : Subgroup G} {U : Submodule (ZMod 2) (Fin d → (ZMod 2))}
    (hU : H.map f = U.toAddSubgroup.toSubgroup)
    (b : (binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H)).map
      mixedCyclicFourRelationCoordinates.toLinearMap) (u : U) :
    (∑ i, b.val.1 i * (e u.val).1.2 i) + (∑ i, b.val.2 i * q i ((e u.val).2 i)) = 0 := by
  have hu : Multiplicative.ofAdd u.val ∈ H.map f := by
    rw [hU]
    exact u.property
  obtain ⟨g,hg,hge⟩ := Subgroup.mem_map.mp hu
  have hs : binaryQuadraticSquareCoordinate f κ g ∈ binaryQuadraticKernelSubspace f κ H := by
    rw [mem_binaryQuadraticKernelSubspace, binaryQuadraticSquareCoordinate_apply_chart]
    exact H.pow_mem hg 2
  obtain ⟨c,hc,hcb⟩ := Submodule.mem_map.mp b.property
  obtain ⟨z,hz,hzc⟩ := Submodule.mem_map.mp hc
  have hz' := (Submodule.mem_dualAnnihilator z).mp hz _ hs
  change dualDotCoordinates z = c at hzc
  rw [apply_eq_sum_dualDotCoordinates, hzc, hsq, hge, Fintype.sum_sum_type] at hz'
  change ((fun i => c (Sum.inl i)),fun i => c (Sum.inr i)) = b.val at hcb
  rw [← hcb]
  exact hz'

theorem card_fullMixedCyclicFourSubgroup_le [Finite G]
    (f : G →* Multiplicative (Fin d → (ZMod 2)))
    (κ : Multiplicative (Fin a ⊕ ι → (ZMod 2)) ≃* f.ker)
    (e : (Fin d → (ZMod 2)) ≃ₗ[(ZMod 2)] ((W × ((Fin a → (ZMod 2)))) × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G, binaryQuadraticSquareCoordinate f κ g =
      Sum.elim (fun i => (e (f g).toAdd).1.2 i) (fun i => q i ((e (f g).toAdd).2 i))) :
    Nat.card (FullMixedCyclicFourSubgroup f e) ≤
      ∑ L : Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2))), ∑ U : Submodule (ZMod 2) (Fin d → (ZMod 2)),
        if IsFullMixedSubspace e q L U then
          2^(Module.finrank (ZMod 2) U * Module.finrank (ZMod 2) L) else 0 := by
  classical
  let S := FullMixedCyclicFourSubgroup f e
  let P := Submodule (ZMod 2) (((Fin a → (ZMod 2))) × (ι → (ZMod 2)))
  let Q := Submodule (ZMod 2) (Fin d → (ZMod 2))
  let split : (Fin a ⊕ ι → (ZMod 2)) ≃ₗ[(ZMod 2)] (((Fin a → (ZMod 2))) × (ι → (ZMod 2))) :=
    mixedCyclicFourRelationCoordinates
  let relation (H : S) : Submodule (ZMod 2) (Fin a ⊕ ι → (ZMod 2)) :=
    binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H.val)
  let L (H : S) : P := (relation H).map split.toLinearMap
  let U (H : S) : Q := AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm (H.val.map f))
  have hU (H : S) : H.val.map f = (U H).toAddSubgroup.toSubgroup := by
    dsimp only [U]
    rw [AddSubgroup.toZModSubmodule_toAddSubgroup, AddSubgroup.toSubgroup.apply_symm_apply]
  let F (l : P) (u : Q) := {H : S // L H = l ∧ U H = u}
  let encode : S → (Σ l : P, Σ u : Q, F l u) := fun H => ⟨L H,U H,H,rfl,rfl⟩
  have hencode : Function.Injective encode := by
    intro H J h
    exact congrArg (fun x : Σ l : P, Σ u : Q, F l u => x.2.2.val) h
  have hcard : Nat.card S ≤ ∑ l : P, ∑ u : Q, Nat.card (F l u) := by
    simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective encode hencode
  refine hcard.trans (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun u _ => ?_)
  by_cases h : Nonempty (F l u)
  · obtain ⟨H₀⟩ := h
    have hf (H : F l u) : H.val.val.map f = u.toAddSubgroup.toSubgroup := by
      simpa only [H.property.2] using hU H.val
    let toImage (h : H₀.val.val) : u := ⟨(f h.val).toAdd, by
      have hm : f h.val ∈ H₀.val.val.map f := Subgroup.mem_map.mpr ⟨h.val,h.property,rfl⟩
      rw [hf H₀] at hm
      exact hm⟩
    have hl : ∀ i, Function.Surjective (fun x : u => (e x.val).1.2 i) := by
      intro i y
      obtain ⟨h,hh⟩ := H₀.val.property.1 i y
      exact ⟨toImage h,hh⟩
    have hh : ∀ i, Function.Surjective (fun x : u => (e x.val).2 i) := by
      intro i y
      obtain ⟨h,hh⟩ := H₀.val.property.2 i y
      exact ⟨toImage h,hh⟩
    have hi : ∀ b : l, ∀ x : u,
        (∑ i, b.val.1 i * (e x.val).1.2 i) + (∑ i, b.val.2 i * q i ((e x.val).2 i)) = 0 := by
      rw [← H₀.property.1]
      exact mixedCyclicFourRelations_incident f κ e q hsq (hf H₀)
    rw [ite_eq_left (show IsFullMixedSubspace e q l u from
      ⟨hl,hh,fun r hr v hv => hi ⟨r,hr⟩ ⟨v,hv⟩⟩)]
    have hrel (H : F l u) : relation H.val = relation H₀.val :=
      (Submodule.orderIsoMapComap split).injective (H.property.1.trans H₀.property.1.symm)
    let countMap (H : F l u) : {J : Subgroup G // J.map f = u.toAddSubgroup.toSubgroup ∧
        J ⊓ f.ker = H₀.val.val ⊓ f.ker} :=
      ⟨H.val.val, hf H, inf_ker_eq_of_binaryQuadraticKernelSubspace_eq f κ
        (binaryQuadraticRelations_injective (hrel H))⟩
    have hc := (Nat.card_le_card_of_injective countMap (fun _ _ he =>
      Subtype.ext (Subtype.ext (congrArg (fun v => v.val) he)))).trans
      (card_binaryQuadratic_fixed_image_le f κ u H₀.val.val)
    have hr : Module.finrank (ZMod 2) l = Module.finrank (ZMod 2) (relation H₀.val) :=
      (congrArg (fun T : P => Module.finrank (ZMod 2) T) H₀.property.1.symm).trans
        (split.finrank_map_eq (relation H₀.val))
    rwa [hr]
  · have : IsEmpty (F l u) := ⟨fun x => h ⟨x⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end Erdos1162
end M753

section M767
namespace Erdos1162

theorem binary_induced_uniform_many_pairs {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (H : Subgroup G) (ρ : Representation (ZMod 2) H V)
    (hs : 5 ≤ H.index) (hDim : Module.finrank (ZMod 2) V ≤ 1) :
    ∃ t : ℕ, (t:ℝ) ≤ 3*(H.index:ℝ)/8 ∧
      SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) t := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases H.index.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨r,hr⟩ | ⟨q,hq,hdiv,hod⟩
  · have hr₃ : 3 ≤ r := by
      by_contra! hn
      have hb : (2:ℕ)^r ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdiv : (2:ℕ)^3 ∣ H.index := by
      rw [hr]
      exact Nat.pow_dvd_pow 2 hr₃
    obtain ⟨t,ht,hcost⟩ := exists_subrepresentationsGeneratedByAtMost_ind_of_pow_dvd_index H ρ hdiv
      (δ := 3/8) (fun j hj => by exact_mod_cast Grid.middleLevelNumber_two_le hj)
    refine ⟨t,hcost.trans ?_,ht⟩
    have hd : (Module.finrank (ZMod 2) V:ℝ) ≤ 1 := by exact_mod_cast hDim
    calc
      _ ≤ (1:ℝ)*(H.index:ℝ)*(3/8) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
      _ = _ := by ring
  · let : Fact q.Prime := ⟨hq⟩
    have hq3 : 3 ≤ q := by
      obtain ⟨m,hm⟩ := hod
      have := hq.two_le
      omega
    obtain ⟨t,ht,hcost⟩ := (exists_subrepresentationsGeneratedByAtMost_ind (by omega : q ≠ 2).symm
      H ρ (e := 1) (by simpa only [pow_one] using hdiv)).imp fun _ h => h.symm
    refine ⟨t,?_,ht⟩
    have hc : t*q ≤ H.index := by
      simpa only [pow_one,one_mul] using hcost.trans (Nat.mul_le_mul_right H.index hDim)
    have h3 : t*3 ≤ H.index := (Nat.mul_le_mul_left t hq3).trans hc
    have h3R : (t:ℝ)*3 ≤ H.index := by exact_mod_cast h3
    linarith [Nat.cast_nonneg (α := ℝ) H.index]

end Erdos1162
end M767

section M802
open Equiv

namespace Erdos1162

local instance finitePrimeTripleCharacterMonoidHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private theorem joint_character_cube_le {b : ℕ} (F : Subgroup (Perm (Fin b))) :
    (Nat.card (F →* Multiplicative (ZMod 2)) *
      Nat.card (F →* Multiplicative (ZMod 3)) *
      Nat.card (F →* Multiplicative (ZMod 7)))^3 ≤ 3^b := by
  let C₂ := Multiplicative (ZMod 2)
  let C₃ := Multiplicative (ZMod 3)
  let C₇ := Multiplicative (ZMod 7)
  let : IsCyclic (C₂ × C₃) := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    simp only [C₂,C₃,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    decide⟩
  let T := (C₂ × C₃) × C₇
  let : IsCyclic T := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,by
    simp only [C₂,C₃,C₇,Nat.card_prod,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    decide⟩
  let f : ((F →* C₂) × (F →* C₃)) × (F →* C₇) → (F →* T) :=
    fun χ => (χ.1.1.prod χ.1.2).prod χ.2
  have hf : Function.Injective f := by
    intro χ ψ he
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply MonoidHom.ext
      intro x
      exact congrArg (fun y : T => y.1.1) (DFunLike.congr_fun he x)
    · apply MonoidHom.ext
      intro x
      exact congrArg (fun y : T => y.1.2) (DFunLike.congr_fun he x)
    · apply MonoidHom.ext
      intro x
      exact congrArg (fun y : T => y.2) (DFunLike.congr_fun he x)
  have hcount := (Nat.card_le_card_of_injective f hf).trans
    ((Nat.card_congr (Group.Abelianization.lift : (F →* T) ≃ (Group.Abelianization F →* T))).le.trans card_hom_to_cyclic_le)
  simp only [Nat.card_prod] at hcount
  exact (Nat.pow_le_pow_left hcount 3).trans (by
    simpa only [Nat.card_fin] using card_abelianization_pow_three_le_three_pow (G := F) (Y := Fin b))

private theorem triple_intersection_index_le {G : Type} [Group G] [Finite G]
    {J A B C : Subgroup G} {d : ℕ} (hA : A ≤ J)
    (hB : B.relIndex J ≤ d) (hC : C.relIndex J ≤ d) :
    ((A ⊓ B) ⊓ C).relIndex A ≤ d*d := by
  have hAB : (A ⊓ B).relIndex A ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right hA Subgroup.index_ne_zero_of_finite).trans hB
  have hABC : ((A ⊓ B) ⊓ C).relIndex (A ⊓ B) ≤ d := by
    rw [Subgroup.inf_relIndex_left]
    exact (Subgroup.relIndex_le_of_le_right (inf_le_left.trans hA)
      Subgroup.index_ne_zero_of_finite).trans hC
  rw [← Subgroup.relIndex_mul_relIndex ((A ⊓ B) ⊓ C) (A ⊓ B) A inf_le_left inf_le_left]
  exact Nat.mul_le_mul hABC hAB

theorem exists_bounded_index_joint_character_budget_two_three_seven
    {b : ℕ} (J : Subgroup (Perm (Fin b))) (d : ℕ) (hd : 1 ≤ d) :
    ∃ M₂ M₃ M₇ A₂ A₃ A₇ : ℕ,
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃ ∧
        Nat.card (F →* Multiplicative (ZMod 7)) ≤ M₇) ∧
      M₂ ≤ 2^(d*d)*A₂ ∧ M₃ ≤ 3^(d*d)*A₃ ∧ M₇ ≤ 7^(d*d)*A₇ ∧
      0 < A₂ ∧ 0 < A₃ ∧ 0 < A₇ ∧ (A₂*A₃*A₇)^3 ≤ 3^b ∧ A₂ ≤ 2^(b/2) := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let j : P := ⟨J,le_rfl,by simpa using hd⟩
  have hne : (Finset.univ : Finset P).Nonempty := ⟨j,Finset.mem_univ j⟩
  let chars (p : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod p))
  obtain ⟨F₂,_,h₂⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 2 F.val) hne
  obtain ⟨F₃,_,h₃⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 3 F.val) hne
  obtain ⟨F₇,_,h₇⟩ := Finset.exists_max_image Finset.univ (fun F : P => chars 7 F.val) hne
  let F := (F₂.val ⊓ F₃.val) ⊓ F₇.val
  have hle₂ : F ≤ F₂.val := inf_le_left.trans inf_le_left
  have hle₃ : F ≤ F₃.val := inf_le_left.trans inf_le_right
  have hle₇ : F ≤ F₇.val := inf_le_right
  have hi₂ : F.relIndex F₂.val ≤ d*d :=
    triple_intersection_index_le F₂.property.1 F₃.property.2 F₇.property.2
  have hi₃ : F.relIndex F₃.val ≤ d*d := by
    simpa only [F,inf_comm F₃.val F₂.val] using
      (triple_intersection_index_le F₃.property.1 F₂.property.2 F₇.property.2)
  have hi₇ : F.relIndex F₇.val ≤ d*d := by
    simpa only [F,inf_assoc,inf_comm F₇.val (F₂.val ⊓ F₃.val)] using
      (triple_intersection_index_le F₇.property.1 F₂.property.2 F₃.property.2)
  have cap (p : ℕ) (hp : 0 < p) (S : P) (hle : F ≤ S.val)
      (hi : F.relIndex S.val ≤ d*d) : chars p S.val ≤ p^(d*d)*chars p F := by
    let : NeZero p := ⟨hp.ne'⟩
    apply (card_hom_le_card_relative_restriction_mul
      (T := Multiplicative (ZMod p)) hle).trans
    simp only [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    rw [mul_comm (p^(d*d))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hi)
  have hbinary : chars 2 F ≤ 2^(b/2) := permutation_prime_character_card_le Nat.prime_two F
  refine ⟨chars 2 F₂.val,chars 3 F₃.val,chars 7 F₇.val,chars 2 F,chars 3 F,chars 7 F,
    ?_,cap 2 (by decide) F₂ hle₂ hi₂,cap 3 (by decide) F₃ hle₃ hi₃,
    cap 7 (by decide) F₇ hle₇ hi₇,Nat.card_pos,Nat.card_pos,Nat.card_pos,
    joint_character_cube_le F,hbinary⟩
  intro K hle hindex
  let k : P := ⟨K,hle,hindex⟩
  exact ⟨h₂ k (Finset.mem_univ k),h₃ k (Finset.mem_univ k),h₇ k (Finset.mem_univ k)⟩

end Erdos1162
end M802

section M818
namespace Erdos1162

open WreathProduct

variable {A D Q I L V : Type} [Group A] [Group D] [Group Q] [MulAction Q I]
  [Group L] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
  (ρ : A →* WreathProduct D Q I) (φ : D →* L)
  (E : φ.ker ≃* Multiplicative V) (τ : Representation (ZMod p) L V)
  (hτ : ∀ d : D, ∀ k : φ.ker, (E (MulAut.conjNormal d k)).toAdd = τ (φ d) (E k).toAdd)

def vectorKernelCoordinates : ((WreathProduct.map φ).comp ρ).ker →* Multiplicative (I → V) where
  toFun k := Multiplicative.ofAdd fun i => (E (kernelCoordinate ρ φ i k)).toAdd
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [map_one, toAdd_ofAdd, toAdd_one, Pi.zero_apply]
  map_mul' k l := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [map_mul, toAdd_ofAdd, toAdd_mul, Pi.add_apply]

@[simp] theorem vectorKernelCoordinates_apply (k : ((WreathProduct.map φ).comp ρ).ker) (i : I) :
    (vectorKernelCoordinates ρ φ E k).toAdd i = (E (kernelCoordinate ρ φ i k)).toAdd := rfl

theorem vectorKernelCoordinates_injective (hρ : Function.Injective ρ) :
    Function.Injective (vectorKernelCoordinates ρ φ E) := by
  intro a b h
  apply pi_kernelCoordinate_injective hρ φ
  funext i
  rw [MonoidHom.pi_apply,MonoidHom.pi_apply]
  apply E.injective
  apply Multiplicative.toAdd.injective
  exact congrFun (congrArg Multiplicative.toAdd h) i

include hτ in

theorem vectorKernelCoordinates_conj (a : A) (k : ((WreathProduct.map φ).comp ρ).ker) :
    (vectorKernelCoordinates ρ φ E (MulAut.conjNormal a k)).toAdd =
      wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ
        (QuotientGroup.mk' _ a) (vectorKernelCoordinates ρ φ E k).toAdd := by
  funext i
  let c := WreathProduct.kernelCoordinate ρ φ
  have htop : (ρ k.val).right = 1 := (mem_ker_map_comp.mp k.property).1
  have hc : c i (MulAut.conjNormal a k) =
      MulAut.conjNormal ((ρ a).left i) (c ((ρ a).right⁻¹ • i) k) := by
    apply Subtype.ext
    change (ρ (a*k.val*a⁻¹)).left i =
      (ρ a).left i * (ρ k.val).left ((ρ a).right⁻¹ • i) * ((ρ a).left i)⁻¹
    simp only [map_mul, map_inv, mul_left_apply, SemidirectProduct.mul_right, inv_left_apply,
      htop, mul_one, smul_inv_smul]
  change (E (c i (MulAut.conjNormal a k))).toAdd =
    τ (φ ((ρ a).left i)) (E (c ((ρ a).right⁻¹ • i) k)).toAdd
  rw [hc]
  exact hτ _ _

noncomputable def elementaryWreathSubrepresentation :
    Subrepresentation (wreathCoordinateRepresentation
      (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ) := by
  let e := vectorKernelCoordinates ρ φ E
  let S : AddSubgroup (I → V) := e.range.toAddSubgroup
  refine ⟨AddSubgroup.toZModSubmodule p S,?_⟩
  intro g v hv
  change Multiplicative.ofAdd v ∈ e.range at hv
  obtain ⟨k,hk⟩ := hv
  have hkv : (e k).toAdd = v := congrArg Multiplicative.toAdd hk
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective _ g
  change Multiplicative.ofAdd (wreathCoordinateRepresentation
    (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ g v) ∈ e.range
  refine ⟨MulAut.conjNormal a k,?_⟩
  apply Multiplicative.toAdd.injective
  change (e (MulAut.conjNormal a k)).toAdd =
    wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ g v
  rw [← ha, ← hkv]
  exact vectorKernelCoordinates_conj ρ φ E τ hτ a k

noncomputable def elementaryWreathKernelEquiv (hρ : Function.Injective ρ) :
    ((WreathProduct.map φ).comp ρ).ker ≃*
      Multiplicative (elementaryWreathSubrepresentation ρ φ E τ hτ).toSubmodule := by
  let e := vectorKernelCoordinates ρ φ E
  let S := elementaryWreathSubrepresentation ρ φ E τ hτ
  let f : ((WreathProduct.map φ).comp ρ).ker →* Multiplicative S.toSubmodule := {
    toFun k := Multiplicative.ofAdd ⟨(e k).toAdd,⟨k,rfl⟩⟩
    map_one' := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_one e))
    map_mul' k l := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_mul e k l)) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    apply vectorKernelCoordinates_injective ρ φ E hρ
    apply Multiplicative.toAdd.injective
    exact congrArg Subtype.val (congrArg Multiplicative.toAdd h)
  · intro v
    have hmem := v.toAdd.property
    change Multiplicative.ofAdd v.toAdd.val ∈ e.range at hmem
    obtain ⟨k,hk⟩ := hmem
    refine ⟨k,?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (congrArg Multiplicative.toAdd hk)

include E hτ in

theorem elementary_wreath_separates_of_ambient_dual (hρ : Function.Injective ρ) {t : ℕ}
    (hgen : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation
        (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ).dual t) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' ((WreathProduct.map φ).comp ρ).ker)
      (Multiplicative (ZMod p)) t := by
  classical
  let R := A ⧸ ((WreathProduct.map φ).comp ρ).ker
  let π : A →* R := QuotientGroup.mk' _
  let σ := wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ
  let S := elementaryWreathSubrepresentation ρ φ E τ hτ
  let d : σ.dual.IntertwiningMap S.toRepresentation.dual := {
    toLinearMap := S.toSubmodule.subtype.dualMap
    isIntertwining' _ := rfl }
  have hd : Function.Surjective d := LinearMap.dualMap_surjective_of_injective Subtype.val_injective
  let e :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' ((WreathProduct.map φ).comp ρ).ker)).trans
    (elementaryWreathKernelEquiv ρ φ E τ hτ hρ)
  let lift (g : R) := (QuotientGroup.mk'_surjective ((WreathProduct.map φ).comp ρ).ker g).choose
  apply separates_of_dual_generators p π e S.toRepresentation lift _
    (SubrepresentationsGeneratedByAtMost.of_surjective_intertwining hgen d hd)
  intro g k
  apply Subtype.ext
  let k' : ((WreathProduct.map φ).comp ρ).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' ((WreathProduct.map φ).comp ρ).ker)) k
  have h := vectorKernelCoordinates_conj ρ φ E τ hτ (lift g) k'
  have he : π (lift g) = g :=
    (QuotientGroup.mk'_surjective ((WreathProduct.map φ).comp ρ).ker g).choose_spec
  change (vectorKernelCoordinates ρ φ E (MulAut.conjNormal (lift g) k')).toAdd =
    σ (π (lift g)) (vectorKernelCoordinates ρ φ E k').toAdd at h
  rw [he] at h
  exact h

end Erdos1162
end M818

section M835
open Filter
open scoped Topology

namespace Erdos1162

private theorem eventually_logb_placement_le :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (2 * ((n : ℝ) + 1)) ≤ (n : ℝ) / 38400 := by
  have hsmall : ∀ᶠ y : ℝ in atTop, Real.log y ≤ 1 / 307200 * y := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 307200 by norm_num),
      eventually_ge_atTop 1] with y hy hy1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1), id,
      abs_of_nonneg (by linarith)] at hy
  have hgrow : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hgrow.eventually hsmall, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hscale : (n : ℝ) / 38400 * (1 / 2) ≤ (n : ℝ) / 38400 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  rw [Real.logb, div_le_iff₀ (by linarith)]
  linarith

private theorem marker_square_le_pointing_gain {n t d k : ℕ} (hn : 3 * t ≤ n) (hd : d ≤ t)
    (hk : 2 * k + 2 * d = 3 * t) :
    (if 5 * d ≤ 4 * t then (2 / 5 : ℝ) else 2 / 125) * (t : ℝ) ^ 2 + (t : ℝ) * n / 1200 ≤
      (k : ℝ) * ((n : ℝ) - k) / 4 := by
  have hnR : 3 * (t : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (d : ℝ) ≤ t := by exact_mod_cast hd
  have hkR : 2 * (k : ℝ) + 2 * d = 3 * t := by exact_mod_cast hk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hslack : 0 ≤ (t : ℝ) * (n - 3 * t) := mul_nonneg ht0 (by linarith)
  split_ifs with hsplit
  · have h54 : 5 * (d : ℝ) ≤ 4 * t := by exact_mod_cast hsplit

    have hmono : 0 ≤ ((k : ℝ) - 7 * t / 10) * (n - k - 7 * t / 10) := by
      apply mul_nonneg <;> linarith
    nlinarith
  · 
    have hmono : 0 ≤ ((k : ℝ) - t / 2) * (n - k - t / 2) := by
      apply mul_nonneg <;> linarith
    nlinarith

theorem marker_comparison_eventually_le (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (b t d : ℕ) (q : ℝ), n = b + 3 * t → 2 ≤ t → Even t → d ≤ t →
      q ≤ (if 5 * d ≤ 4 * t then (2 / 5 : ℝ) else 2 / 125) * (t : ℝ) ^ 2 + C * t →
      ((n : ℝ) ^ (3 * t) * (t : ℝ) ^ t * (3 : ℝ) ^ t * (2 : ℝ) ^ q) *
          (subgroupCountBenchmark (b + 2 * d) / subgroupCountBenchmark n) ≤
        (2 : ℝ) ^ (-(t : ℝ) * n / 2400) := by
  filter_upwards [eventually_logb_placement_le, eventually_ge_atTop ⌈4800 * (4 + |C|)⌉₊]
    with n hlog hbig
  intro b t d q hdeg ht hev hd hq
  obtain ⟨r, hr⟩ := hev
  obtain ⟨k, hk⟩ : ∃ k, 2 * k + 2 * d = 3 * t := ⟨3 * r - d, by omega⟩
  set m := b + 2 * d with hm
  set w := 3 * t - 2 * d with hw
  have hmw : m + w = n := by omega
  have hpoint := benchmark_pointing_le_with_half_square m w k (by omega)
  rw [hmw] at hpoint

  have hdesc : (1 : ℝ) ≤ (n.descFactorial w : ℝ) := by
    have hne : n.descFactorial w ≠ 0 := fun h => by
      rw [Nat.descFactorial_eq_zero_iff_lt] at h
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hratio : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      4 * (2 : ℝ) ^ (((k : ℝ) + 1) / 4) * (2 * ((n : ℝ) + 1)) ^ (w + 2) *
        (2 : ℝ) ^ (-((k : ℝ) / 4) * m - (k : ℝ) ^ 2 / 4) := by
    refine le_trans ?_ hpoint
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left
      (div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le) hdesc

  set X := 2 * ((n : ℝ) + 1) with hX
  set L := Real.logb 2 X with hL
  have hX0 : 0 < X := by positivity
  have hXL : (2 : ℝ) ^ L = X := Real.rpow_logb (by norm_num) (by norm_num) hX0
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hXpow : ∀ j : ℕ, X ^ j = (2 : ℝ) ^ (L * j) := fun j => by
    rw [← hXL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hpowX : ∀ (y : ℝ) (j : ℕ), 0 ≤ y → y ≤ X → y ^ j ≤ (2 : ℝ) ^ (L * j) :=
    fun y j hy hyX => (pow_le_pow_left₀ hy hyX j).trans (hXpow j).le
  have htn : t ≤ n := by omega
  have hnR : (n : ℝ) ≤ X := by linarith
  have htX : (t : ℝ) ≤ X := by
    have : (t : ℝ) ≤ n := by exact_mod_cast htn
    linarith
  have hthree : (3 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hfour : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    norm_num
  have hratio' : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (((k : ℝ) + 1) / 4) * (2 : ℝ) ^ (L * ((w + 2 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-((k : ℝ) / 4) * m - (k : ℝ) ^ 2 / 4) := by
    rw [← hfour, ← hXpow (w + 2)]
    exact hratio
  have hfront : (n : ℝ) ^ (3 * t) * (t : ℝ) ^ t * (3 : ℝ) ^ t * (2 : ℝ) ^ q ≤
      (2 : ℝ) ^ (L * ((3 * t : ℕ) : ℝ)) * (2 : ℝ) ^ (L * (t : ℝ)) * (2 : ℝ) ^ (2 * (t : ℝ)) *
        (2 : ℝ) ^ q := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul ?_ hthree (by positivity) (by positivity)
    exact mul_le_mul (hpowX _ _ (Nat.cast_nonneg _) hnR) (hpowX _ _ (Nat.cast_nonneg _) htX)
      (by positivity) (Real.rpow_nonneg zero_le_two _)
  refine (mul_le_mul hfront hratio'
    (div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le)
    (by positivity)).trans ?_
  simp only [← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_

  have hwk : w = 2 * k := by omega
  have hwR : (w : ℝ) = 2 * k := by exact_mod_cast hwk
  have hmR : (m : ℝ) = n - 2 * k := by
    have : ((m + w : ℕ) : ℝ) = n := by exact_mod_cast hmw
    push_cast at this
    linarith
  have hmargin := marker_square_le_pointing_gain (n := n) (by omega) hd hk
  have htwo : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hkt : 2 * (k : ℝ) ≤ 3 * t := by
    have : 2 * k ≤ 3 * t := by omega
    exact_mod_cast this
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htL : (t : ℝ) * L ≤ t * ((n : ℝ) / 38400) := mul_le_mul_of_nonneg_left hlog ht0
  have hkL : 2 * (k : ℝ) * L ≤ 3 * t * L := mul_le_mul_of_nonneg_right hkt hL0
  have h2L : 2 * L ≤ t * L := mul_le_mul_of_nonneg_right htwo hL0
  have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht0
  have hbigR : (4 + |C|) * t ≤ t * n / 4800 := by
    have hceil : 4800 * (4 + |C|) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbig)
    nlinarith
  push_cast
  rw [hwR, hmR]
  linarith

end Erdos1162
end M835

section M860
open Filter
open scoped Topology

namespace Erdos1162

abbrev IsGeneratedOverLargePrime (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsGeneratedOverLargePrimeWith (primeExtensionCutoff n) H

theorem exists_generatedOverLargePrime_of_order (n : ℕ) (hn : 2 ≤ n)
    (hcut : 0 < primeExtensionCutoff n) :
    ∃ H : Subgroup (Equiv.Perm (Fin n)), IsGeneratedOverLargePrime n H ∧ Nat.card H = n := by
  let : Nonempty (Fin (primeExtensionCutoff n)) := ⟨⟨0, hcut⟩⟩
  refine ⟨Subgroup.zpowers (finRotate n), ?_, ?_⟩
  · refine ⟨⊥, ⟨5, by decide, le_rfl, IsPGroup.of_bot⟩, fun _ => finRotate n, ?_⟩
    rw [Set.range_const, bot_sup_eq, Subgroup.zpowers_eq_closure]
  · rw [Nat.card_zpowers, (isCycle_finRotate_of_le hn).orderOf,
      support_finRotate_of_le hn]
    simp

theorem generatedOverLargePrimeCount_mul_pow_le :
    ∀ᶠ n : ℕ in atTop, Nat.card {H // IsGeneratedOverLargePrime n H} * 2 ^ n ≤
      Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) := by
  filter_upwards [eventually_ge_atTop 5, eventually_primeSubgroup_extension_budget] with n hn hbudget
  obtain ⟨p, hp, hcount⟩ := largePrimeSubgroupCount_le_sylow_bound n hn
  calc
    _ ≤ (largePrimeSubgroupCount n * n.factorial ^ (primeExtensionCutoff n)) * 2 ^ n :=
      Nat.mul_le_mul_right _ (generatedOverLargePrimeCount_le n (primeExtensionCutoff n))
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcount)
    _ ≤ 2 ^ ((n / 4)^2) := hbudget p hp
    _ ≤ _ := by simpa only [Nat.div_div_eq_div_mul] using
                  pow_le_configuration_card (n / 2) (decide (n % 2 = 1))

theorem generatedOverLargePrimeCount_div_benchmark_tendsto :
    Tendsto (fun n => (Nat.card {H // IsGeneratedOverLargePrime n H} : ℝ) /
      subgroupCountBenchmark n) atTop (𝓝 0) :=
  subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le generatedOverLargePrimeCount_mul_pow_le

end Erdos1162
end M860

section M894
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_translation_dual_uniform_of_cubic_core {e : ℕ}
    (hdiv : 3^e ∣ Nat.card (blockSystem U B))
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype ≠ ⊥) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual
      (Nat.card (blockSystem U B) / 3^e) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let P := Classical.choice (inferInstance : Nonempty (Sylow 3 R))
  let S : Subgroup R := P
  have hNp : IsPGroup 3 N := quartet_cubic_core_isPGroup ρ f
    (quartetPairingWreath_injective U hB hsize) Subtype.val_injective
  have hNS : N ≤ S := by
    have h := (P.maximal_isPGroup.eq_of_le (P.isPGroup'.to_sup_of_normal_right hNp) le_sup_left).symm
    exact sup_eq_left.mp h
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp f
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  have hvector : ∀ i : blockSystem U B, ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : S,
      (ρ a.val).right • i = i ∧ ℓ.dual ((ρ a.val).left i) v = z := by
    intro i
    obtain ⟨v,_,hv⟩ := quartetPairingWreath_cubic_dual_orbit U hB hsize i hN
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨g,hg⟩ := hv z hz
    refine ⟨⟨g.val,hNS g.property⟩,?_,?_⟩
    · change (ρ g.val).right • i = i
      rw [quartet_cubic_core_top ρ f g, one_smul]
    · change ℓ.dual (quartetCubicCoordinate ρ f i g) v = z
      rw [Representation.dual_apply] at hg ⊢
      change (Module.Dual.transpose (quartetPairingRepresentation
        (f ((quartetCubicCoordinate ρ f i g)⁻¹)))) v = z
      rw [map_inv]
      exact hg
  have hcount := card_orbitRel_quotient_le_div_of_sylow P hdiv
  have hgen : GeneratedByAtMost (A.comp S.subtype) (Nat.card (blockSystem U B) / 3^e) :=
    wreath_coordinate_generatedBy_orbits (ρ.comp S.subtype) ℓ.dual hvector hcount
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 2) := ⟨by
    change (Nat.card P : ZMod 2) ≠ 0
    rw [ha, Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((3:ℕ) : ZMod 2) ≠ 0)⟩
  have hu := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp S.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining hu
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

theorem three_quartet_translation_dual_uniform (hs : Nat.card (blockSystem U B) = 3) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 1 := by
  have h := quartet_translation_dual_uniform_of_cubic_core U hB hsize (e := 1)
    (by rw [hs, pow_one]) (quartetPairingWreath_cubic_core_ne_bot_of_three U hB hsize hs)
  simpa only [hs, pow_one, Nat.reduceDiv] using h

end Erdos1162
end M894

section M910
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
private theorem ternary_commutator_square_detects_transposition :
    ∀ c a : Perm (Fin 3), c^3 = 1 → c ≠ 1 → a^2 = 1 →
      (c*a*c⁻¹*a⁻¹)^2 = 1 → a = 1 := by decide

theorem wreath_top_injective_of_trivial_cubic_core {A D Q I : Type}
    [Group A] [Group D] [Finite D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (f : D →* Perm (Fin 3))
    (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (hD : 3 ∣ Nat.card D)
    (hN : quartetCubicCore ρ f = ⊥) : Function.Injective (wreathTopHom ρ) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsquare (a : A) (ha : (ρ a).right = 1) : a^2 = 1 := by
    have ht : (ρ (a^2)).right = 1 := by
      rw [map_pow,pow_two,SemidirectProduct.mul_right,ha,one_mul]
    have hl (i : I) : (ρ (a^2)).left i = ((ρ a).left i)^2 := by
      simp only [pow_two,map_mul,mul_left_apply,ha,inv_one,one_smul]
    have hm : a^2 ∈ quartetCubicCore ρ f := by
      apply mem_ker_map_comp.mpr
      refine ⟨ht,fun i => ?_⟩
      change Perm.sign (f ((ρ (a^2)).left i)) = 1
      rw [hl,map_pow,map_pow,Int.units_sq]
    rw [hN] at hm
    exact hm
  have hlocalSquare (a : A) (ha : (ρ a).right = 1) (i : I) : ((ρ a).left i)^2 = 1 := by
    have h := congrArg (fun x => (ρ x).left i) (hsquare a ha)
    simpa only [pow_two,map_mul,mul_left_apply,ha,inv_one,one_smul,map_one,one_left_apply] using h
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 3 hD
  have hc₃ : (f c)^3 = 1 := by rw [← map_pow,(orderOf_eq_prime_iff.mp hc).1,map_one]
  have hcneq : f c ≠ 1 := fun h => (orderOf_eq_prime_iff.mp hc).2 (hf (h.trans (map_one f).symm))
  apply (injective_iff_map_eq_one (wreathTopHom ρ)).mpr
  intro a ha
  change (ρ a).right = 1 at ha
  apply hρ
  rw [map_one]
  apply SemidirectProduct.ext _ ha
  funext i
  obtain ⟨⟨g,hgi⟩,hgc : (ρ g).left i = c⟩ := hfull i c
  let h := g*a*g⁻¹
  have hh : (ρ h).right = 1 := by
    simp [h,SemidirectProduct.mul_right,SemidirectProduct.inv_right,ha]
  have hh' : (ρ h).left i = c*(ρ a).left i*c⁻¹ := by
    have he := conj_left_of_smul_eq (ρ g) ha (mem_blockStabilizer.mp hgi)
    simpa only [h,map_mul,map_inv,hgc] using he
  have hz : (ρ (h*a⁻¹)).right = 1 := by
    simp [map_mul,SemidirectProduct.mul_right,map_inv,SemidirectProduct.inv_right,ha,hh]
  have hz' : (ρ (h*a⁻¹)).left i = c*(ρ a).left i*c⁻¹*((ρ a).left i)⁻¹ := by
    simp only [map_mul,map_inv,mul_left_apply,inv_left_apply,hh,ha,inv_one,one_smul,hh']
  have hs : (f ((ρ a).left i))^2 = 1 := by rw [← map_pow,hlocalSquare a ha i,map_one]
  have hs' := congrArg f (hlocalSquare (h*a⁻¹) hz i)
  rw [hz',map_pow,map_mul,map_mul,map_mul,map_inv,map_inv,map_one] at hs'
  apply hf
  change f ((ρ a).left i) = f 1
  rw [map_one]
  exact ternary_commutator_square_detects_transposition (f c) (f ((ρ a).left i)) hc₃ hcneq hs hs'

theorem three_dvd_order_of_full_cubic_component {A D Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (i : I)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (hD : 3 ∣ Nat.card D) : 3 ∣ Nat.card A := by
  have hd : Nat.card D ∣ Nat.card (blockStabilizer ρ i) :=
    Subgroup.card_dvd_of_surjective (hfull i)
  exact hD.trans (hd.trans (blockStabilizer ρ i).card_subgroup_dvd_card)

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_pairing_top_injective_of_trivial_cubic_core
    (hN : quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype = ⊥) :
    Function.Injective (wreathTopHom (quartetPairingWreath U hB hsize)) := by
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  exact wreath_top_injective_of_trivial_cubic_core _ _ (quartetPairingWreath_injective U hB hsize)
    Subtype.val_injective (quartetPairingWreath_fullComponent U hB hsize)
    (quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize) hN

end Erdos1162
end M910

section M916
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_cubic_core_fixedFree_of_card_three
    (hcard : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3) :
    let ρ := quartetPairingWreath U hB hsize
    let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
    ∃ g : quartetCubicCore ρ f, ∀ z : blockSystem U B → Module.Dual (ZMod 2) QuartetBinaryPlane,
      wreathCoordinateRepresentation ρ (Representation.dual (quartetPairingRepresentation.comp f)) g.val z = z →
        z = 0 := by
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := quartetCubicCore ρ f
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let τ := Representation.dual (quartetPairingRepresentation.comp f)
  have hN : N ≠ ⊥ := by
    intro h
    change Nat.card N = 3 at hcard
    rw [h, Subgroup.card_bot] at hcard
    omega
  let : IsCyclic N := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
  change ∃ g : N, ∀ z : blockSystem U B → D, wreathCoordinateRepresentation ρ τ g.val z = z → z = 0
  refine ⟨g, fun z hz => ?_⟩
  funext i
  let σ : Representation (ZMod 2) N D := τ.comp (quartetCubicCoordinate ρ f i)
  have hfix : σ g (z i) = z i := by
    have h := congrFun hz i
    change τ ((ρ g.val).left i) (z ((ρ g.val).right⁻¹ • i)) = z i at h
    rw [quartet_cubic_core_top ρ f g, inv_one, one_smul] at h
    exact h
  have hall (a : N) : σ a (z i) = z i :=
    Representation.mem_stabilizer.mp (Subgroup.zpowers_le.mpr hfix (hg a))
  by_contra hzi
  obtain ⟨v, _, hv⟩ := quartetPairingWreath_cubic_dual_orbit U hB hsize i hN
  have horbit (t : D) (ht : t ≠ 0) : ∃ a : N, σ a v = t := hv t ht
  obtain ⟨a, ha⟩ := horbit (z i) hzi
  have hvz : v = z i :=
    (σ.inv_self_apply a v).symm.trans ((congrArg (σ a⁻¹) ha).trans (hall a⁻¹))
  have hone (t : D) (ht : t ≠ 0) : t = z i := by
    obtain ⟨b, hb⟩ := horbit t ht
    rw [← hb, hvz, hall]
  let l₀ : D := LinearMap.proj (0 : Fin 2)
  let l₁ : D := LinearMap.proj (1 : Fin 2)
  have h₀ : l₀ ≠ 0 := by
    intro he
    have h := LinearMap.congr_fun he (fun _ => 1)
    simp [l₀] at h
  have h₁ : l₁ ≠ 0 := by
    intro he
    have h := LinearMap.congr_fun he (fun _ => 1)
    simp [l₁] at h
  have h := LinearMap.congr_fun ((hone l₀ h₀).trans (hone l₁ h₁).symm)
    (fun j : Fin 2 => if j = 0 then 1 else 0)
  simp [l₀, l₁] at h

end Erdos1162
end M916

section M918
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

theorem fin_three_sign_of_commuting_even
    (p q : Perm (Fin 3)) (h : q ≠ 1 ∧ Perm.sign q = 1 ∧ p*q=q*p) :
    Perm.sign p = 1 :=
  (show ∀ a : Perm (Fin 3) × Perm (Fin 3),
    a.2 ≠ 1 ∧ Perm.sign a.2 = 1 ∧ a.1*a.2=a.2*a.1 → Perm.sign a.1 = 1 from by decide)
    (p,q) h

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

set_option maxHeartbeats 500000 in

theorem four_quartet_common_type_quotient_embedding
    (hs : Nat.card (blockSystem U B) = 4)
    (hN : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3) :
    ∃ F : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸
      quartetCubicCore (quartetPairingWreath U hB hsize)
        (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) →* Perm (Fin 6),
      Function.Injective F := by
  classical
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let Q := inducedGroup U (blockSystem U B)
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let top : R →* Q := wreathTopHom ρ
  let act : R →* MulAut N := MulAut.conjNormal
  let F := top.prod act
  change ∃ H : (R ⧸ N) →* Perm (Fin 6), Function.Injective H
  let : IsCyclic N := isCyclic_of_prime_card hN
  let : IsMulCommutative N := (inferInstance : IsCyclic N).isMulCommutative
  have hNne : N ≠ ⊥ := by
    intro h
    change Nat.card N = 3 at hN
    rw [h, Subgroup.card_bot] at hN
    omega
  have hker : N = F.ker := by
    apply le_antisymm
    · intro r hr
      apply MonoidHom.mem_ker.mpr
      apply Prod.ext
      · exact quartet_cubic_core_top ρ f ⟨r,hr⟩
      · apply MulEquiv.ext
        intro n
        change MulAut.conjNormal r n = n
        apply Subtype.ext
        have hrn : r * n.val = n.val * r := congrArg Subtype.val (mul_comm' (⟨r,hr⟩ : N) n)
        rw [MulAut.conjNormal_apply, hrn, mul_inv_cancel_right]
    · intro r hr
      have h := MonoidHom.mem_ker.mp hr
      have ht : (ρ r).right = 1 := congrArg Prod.fst h
      have ha : act r = 1 := congrArg Prod.snd h
      change ρ r ∈ (WreathProduct.map (Perm.sign.comp f)).ker
      apply mem_ker_map.mpr
      refine ⟨ht,fun i => ?_⟩
      let c := quartetCubicCoordinate ρ f i
      have hc := quartet_cubic_coordinate_card ρ f
        (quartetPairingWreath_injective U hB hsize) Subtype.val_injective
        (quartetPairingWreath_top_transitive U hB hsize) hNne i
      change Nat.card c.range = 3 at hc
      obtain ⟨n,hn⟩ : ∃ n : N, c n ≠ 1 := by
        by_contra! hh
        have hbot : c.range = ⊥ := by
          apply bot_unique
          rintro _ ⟨n,rfl⟩
          exact Subgroup.mem_bot.mpr (hh n)
        rw [hbot, Subgroup.card_bot] at hc
        omega
      have hq : f (c n) ≠ 1 := by
        intro hh
        apply hn
        exact Subtype.val_injective (hh.trans (map_one f).symm)
      have hsign : Perm.sign (f (c n)) = 1 :=
        MonoidHom.mem_ker.mp ((mem_ker_map_comp.mp n.property).2 i)
      have hcentral := quartetCubicCoordinate_conj ρ f r n i
      change quartetCubicCoordinate ρ f ((ρ r).right • i) (act r n) =
        (ρ r).left ((ρ r).right • i) * c n * ((ρ r).left ((ρ r).right • i))⁻¹ at hcentral
      simp only [ht, one_smul, ha, MulAut.one_apply] at hcentral
      change c n = (ρ r).left i * c n * ((ρ r).left i)⁻¹ at hcentral
      have hcomm : (ρ r).left i * c n = c n * (ρ r).left i := by
        have hm := congrArg (fun a : L => a * (ρ r).left i) hcentral
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
      apply MonoidHom.mem_ker.mpr
      change Perm.sign (f ((ρ r).left i)) = 1
      apply fin_three_sign_of_commuting_even _ (f (c n))
      exact ⟨hq,hsign,by simpa only [map_mul] using congrArg f hcomm⟩
  let H := QuotientGroup.lift N F hker.le
  have hH : Function.Injective H := (QuotientGroup.injective_lift_iff N F hker.le).mpr hker
  let actPerm := MulAction.toPermHom (MulAut N) (MulAut N)
  have hact : Function.Injective actPerm := by
    intro a b h
    have h' := Equiv.congr_fun h (1 : MulAut N)
    change a*1=b*1 at h'
    simpa only [mul_one] using h'
  let P := MonoidHom.prodMap Q.subtype actPerm
  have hP : Function.Injective P := by
    intro a b h
    exact Prod.ext (Subtype.val_injective (congrArg Prod.fst h)) (hact (congrArg Prod.snd h))
  have hc : Nat.card (MulAut N) = 2 := by
    rw [IsCyclic.card_mulAut, show Nat.card N = 3 from hN]
    decide
  let e : blockSystem U B ⊕ MulAut N ≃ Fin 6 := Finite.equivFinOfCardEq (by
    rw [Nat.card_sum, hs, hc])
  let J := e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom (blockSystem U B) (MulAut N)).comp (P.comp H))
  exact ⟨J,e.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp (hP.comp hH))⟩

end Erdos1162
end M918

section M922
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem distinct_kernels_cover_cubic_coordinate
    {O D : Type} [Group O] [Finite O] [Group D] [Finite D]
    (c d : O →* D) (hc : Nat.card c.range = 3) (hd : Nat.card d.range = 3)
    (hne : c.ker ≠ d.ker) (g : O) : ∃ a : c.ker, d a.val = d g := by
  have hindex (s : O →* D) (hs : Nat.card s.range = 3) : Nat.card O = 3 * Nat.card s.ker := by
    have h := s.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange s).toEquiv,hs] at h
    exact h
  have h1 := hindex c hc
  have h2 := hindex d hd
  have hle : ¬ c.ker ≤ d.ker := fun h => hne (Subgroup.eq_of_le_of_card_ge h (by omega))
  obtain ⟨a,ha,hna⟩ := Set.not_subset.mp hle
  let e := d.comp c.ker.subtype
  have he : e.range ≤ d.range := by
    rintro _ ⟨b,rfl⟩
    exact ⟨b.val,rfl⟩
  have hdvd := Subgroup.card_dvd_of_le he
  rw [hd] at hdvd
  have hpos : Nat.card e.range = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · have hz : e.range = ⊥ := e.range.eq_bot_of_card_eq h
      have hm : d a ∈ e.range := ⟨⟨a,ha⟩,rfl⟩
      exact False.elim (hna (Subgroup.mem_bot.mp (hz ▸ hm)))
    · exact h
  have heq : e.range = d.range := Subgroup.eq_of_le_of_card_ge he (by rw [hpos,hd])
  have hg : d g ∈ e.range := heq.symm ▸ (show d g ∈ d.range from ⟨g,rfl⟩)
  exact hg

private theorem quartet_dual_fixed_zero_of_local_orbit
    {O : Type} [Group O]
    (R : Representation (ZMod 2) O (Module.Dual (ZMod 2) QuartetBinaryPlane))
    (s : Module.Dual (ZMod 2) QuartetBinaryPlane)
    (hr : ∀ z, z ≠ 0 → ∃ n : O, R n s = z)
    (u : Module.Dual (ZMod 2) QuartetBinaryPlane) (hu : ∀ n : O, R n u = u) : u = 0 := by
  by_contra hne
  obtain ⟨a,ha⟩ := hr u hne
  have hsu : s = u := by
    have h := congrArg (R a⁻¹) ha
    rw [R.inv_self_apply,hu] at h
    exact h
  have hconst (z : Module.Dual (ZMod 2) QuartetBinaryPlane) (hz : z ≠ 0) : z = u := by
    obtain ⟨n,hn⟩ := hr z hz
    rw [hsu,hu] at hn
    exact hn.symm
  have hn (i : Fin 2) : (LinearMap.proj i : Module.Dual (ZMod 2) QuartetBinaryPlane) ≠ 0 := by
    intro h
    have hh := LinearMap.congr_fun h (fun _ => 1)
    exact one_ne_zero (show (1 : ZMod 2) = 0 from hh)
  have h := (hconst (LinearMap.proj 0) (hn 0)).trans (hconst (LinearMap.proj 1) (hn 1)).symm
  let v : QuartetBinaryPlane := Pi.single 0 1
  have hh := LinearMap.congr_fun h v
  change v 0 = v 1 at hh
  dsimp only [v] at hh
  rw [Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hh
  exact one_ne_zero hh

open WreathProduct

private theorem wreath_dual_uniform_of_multiple_cubic_types
    {O Q I : Type} [Group O] [Finite O] [Group Q] [MulAction Q I] [Fintype I]
    (L : Subgroup (Perm (Fin 3))) (ρ : O →* WreathProduct L Q I)
    (hi : Function.Injective ρ) (ht : ∀ i j : I, ∃ a, (ρ a).right • i = j)
    (hs : Nat.card I = 4)
    (htypes : ∃ i j : I,
      (quartetCubicCoordinate ρ L.subtype i).ker ≠ (quartetCubicCoordinate ρ L.subtype j).ker) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation ρ
        (Representation.dual (quartetPairingRepresentation.comp L.subtype))) 2 := by
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let c (i : I) := quartetCubicCoordinate ρ f i
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp f
  let A := wreathCoordinateRepresentation ρ ℓ.dual
  have hN : N ≠ ⊥ := by
    intro h
    obtain ⟨i,j,hij⟩ := htypes
    apply hij
    ext n
    have hn : n = 1 := Subtype.ext (Subgroup.mem_bot.mp (h ▸ n.property))
    rw [hn]
    simp
  have hcard (i : I) : Nat.card (c i).range = 3 :=
    quartet_cubic_coordinate_card ρ f hi Subtype.val_injective ht hN i
  obtain ⟨color,hcolor⟩ := exists_label_injOn_cubicKernelClass (ρ := ρ) (f := f) hs ht htypes
  have hvec (i : I) : ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane,
      ∀ z, z ≠ 0 → ∃ n : N, ℓ.dual (c i n) v = z := by
    obtain ⟨v,_,hv⟩ := quartet_cubic_core_local_dual_orbit ρ f hi Subtype.val_injective ht hN i
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨n,hn⟩ := hv z hz
    refine ⟨n,?_⟩
    rw [Representation.dual_apply] at hn ⊢
    change (Module.Dual.transpose (quartetPairingRepresentation (f ((c i n)⁻¹)))) v = z
    rw [map_inv]
    exact hn
  have hkill (i j : I) (hne : (c i).ker ≠ (c j).ker)
      (v : Module.Dual (ZMod 2) QuartetBinaryPlane)
      (hv : ∀ a : (c i).ker, ℓ.dual (c j a.val) v = v) : v = 0 := by
    obtain ⟨s,hs⟩ := hvec j
    apply quartet_dual_fixed_zero_of_local_orbit (ℓ.dual.comp (c j)) s hs v
    intro g
    obtain ⟨a,ha⟩ := distinct_kernels_cover_cubic_coordinate (c i) (c j) (hcard i) (hcard j) hne g
    change ℓ.dual (c j g) v = v
    rw [← ha]
    exact hv a
  have hcoord (g : N) (v : I → Module.Dual (ZMod 2) QuartetBinaryPlane) (i : I) :
      (A.comp N.subtype) g v i = ℓ.dual (c i g) (v i) := by
    change A g.val v i = _
    rw [wreathCoordinateRepresentation_apply,quartet_cubic_core_top ρ f g,inv_one,one_smul]
    rfl
  have hNp := quartet_cubic_core_isPGroup ρ f hi Subtype.val_injective
  have h := cubic_kernel_projectors_uniform_two (A.comp N.subtype) ℓ.dual c hcoord hNp hkill hvec
    color hcolor
  exact SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) N.subtype h

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem quartet_translation_dual_uniform_of_multiple_cubic_types
    (hs : Nat.card (blockSystem U B) = 4)
    (htypes : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∃ i j : blockSystem U B,
        (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 2 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  exact (wreath_dual_uniform_of_multiple_cubic_types _ (quartetPairingWreath U hB hsize)
    (quartetPairingWreath_injective U hB hsize) (quartetPairingWreath_top_transitive U hB hsize)
    hs htypes).of_surjective_intertwining
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

end Erdos1162
end M922

section M933
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

private theorem order_prime_subgroup_dichotomy {p : ℕ} (hp : p.Prime) {U : Type*} [Group U] [Finite U]
    (P : Subgroup U) (hP : Nat.card P = p) {N : Subgroup U} (hN : N ≤ P) : N = ⊥ ∨ N = P := by
  let : Fact (Nat.card P).Prime := ⟨by rwa [hP]⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card (N.subgroupOf P) with h | h
  · left
    rw [← Subgroup.map_subgroupOf_eq_of_le hN,h,Subgroup.map_bot]
  · right
    rw [← Subgroup.map_subgroupOf_eq_of_le hN,h,← MonoidHom.range_eq_map,P.range_subtype]

section LiteralAction

variable {p : ℕ} (hp : p.Prime) (U : Subgroup (Perm (Fin p)))
    (P : Subgroup U) [P.Normal] (hP : Nat.card P = p)

include hp hP in

theorem normal_prime_cycle_le_nontrivial_normal (N : Subgroup U)
    (hN : N.Normal) (hne : N ≠ ⊥) : P ≤ N := by
  let := hN
  rcases order_prime_subgroup_dichotomy hp P hP (N := N ⊓ P) inf_le_right with h | h
  · have hb : ⁅N,P⁆ = ⊥ := le_bot_iff.mp (h ▸ Subgroup.commutator_le_inf N P)
    have hc := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb
    rw [centralizer_eq_self_of_card_eq_prime hp P hP] at hc
    exact (hne ((inf_of_le_left hc).symm.trans h)).elim
  · exact h ▸ inf_le_left

include hp hP in
private theorem normal_prime_cycle_quotient_cyclic : IsCyclic (U ⧸ P) := by
  let : Fact p.Prime := ⟨hp⟩
  let N := Subgroup.normalizer (P : Set U)
  let e : U ≃* N := ((MulEquiv.subgroupCongr P.normalizer_eq_top).trans Subgroup.topEquiv).symm
  let f : U →* MulAut P := P.normalizerMonoidHom.comp e.toMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsCyclic (ZMod (Nat.card P))ˣ := by rw [hP]; exact ZMod.isCyclic_units_prime hp
  let : IsCyclic (MulAut P) := isCyclic_of_injective (IsCyclic.mulAutMulEquiv P).toMonoidHom
    (IsCyclic.mulAutMulEquiv P).injective
  have hf : f.ker = P := by
    ext x
    change e x ∈ P.normalizerMonoidHom.ker ↔ _
    rw [Subgroup.normalizerMonoidHom_ker]
    change x ∈ Subgroup.centralizer (P : Set U) ↔ _
    rw [centralizer_eq_self_of_card_eq_prime hp P hP]
  exact isCyclic_of_injective
    ((QuotientGroup.kerLift f).comp (QuotientGroup.quotientMulEquivOfEq hf.symm).toMonoidHom)
    ((QuotientGroup.kerLift_injective f).comp (QuotientGroup.quotientMulEquivOfEq hf.symm).injective)

omit [P.Normal] in
include hp hP in
private theorem prime_cycle_center_eq_bot (hnc : ¬ IsMulCommutative U) : Subgroup.center U = ⊥ := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hc := centralizer_eq_self_of_card_eq_prime hp P hP
  have hz : Subgroup.center U ≤ P := by
    rw [← hc]
    intro z hz
    exact Subgroup.mem_centralizer_iff.mpr (fun g _ => Subgroup.mem_center_iff.mp hz g)
  rcases order_prime_subgroup_dichotomy hp P hP hz with h | h
  · exact h
  · exfalso
    have htop : P = ⊤ := by
      apply top_unique
      rw [← hc]
      intro g _
      exact Subgroup.mem_centralizer_iff.mpr (fun z hz => (Subgroup.mem_center_iff.mp (h.symm ▸ hz) g).symm)
    apply hnc
    apply IsMulCommutative.of_comm
    intro x y
    have hx : x ∈ P := htop.symm ▸ Subgroup.mem_top x
    have hy : y ∈ P := htop.symm ▸ Subgroup.mem_top y
    exact congrArg (fun z : P => z.val) (mul_comm' (⟨x,hx⟩ : P) ⟨y,hy⟩)

include hp hP in

theorem normal_prime_cycle_quotient_card_le : Nat.card (U ⧸ P) ≤ p-1 := by
  have h := card_normalizer_le_of_card_eq_prime hp P hP
  rw [P.normalizer_eq_top,Subgroup.card_top, P.card_eq_card_quotient_mul_card_subgroup,hP] at h
  rw [mul_comm p (p-1)] at h
  exact Nat.le_of_mul_le_mul_right h hp.pos

include hp hP in

theorem normal_prime_cycle_epimorphisms_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ (Nat.card (U ≃* U)+1)*p^(b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hc : IsMulCommutative U
  · let := hc
    have htop : P = ⊤ := by
      apply top_unique
      rw [← centralizer_eq_self_of_card_eq_prime hp P hP]
      exact fun g _ => Subgroup.mem_centralizer_iff.mpr (fun x _ => mul_comm' x g)
    have hU : Nat.card U = p := by rwa [htop,Subgroup.card_top] at hP
    let : IsCyclic U := isCyclic_of_prime_card hU
    let e : U ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq
      (by rw [hU,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    let : Finite (J →* Multiplicative (ZMod p)) :=
      Finite.of_injective (fun f : J →* Multiplicative (ZMod p) =>
        (f : J → Multiplicative (ZMod p))) DFunLike.coe_injective
    let f (g : {f : J →* U // Function.Surjective f}) := e.toMonoidHom.comp g.val
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (MonoidHom.ext fun j => e.injective (DFunLike.congr_fun h j))
    exact (Nat.card_le_card_of_injective f hf).trans ((permutation_prime_character_card_le hp J).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  · let : IsCyclic P := isCyclic_of_prime_card hP
    let : IsCyclic (U ⧸ P) := normal_prime_cycle_quotient_cyclic hp U P hP
    have hcomm : commutator U ≤ P :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
    let χ : P ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq
      (by rw [hP,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    have hc' (g : U) (hg : ∀ h : U, Commute g h) : g = 1 := by
      have hz : g ∈ Subgroup.center U := Subgroup.mem_center_iff.mpr (fun h => (hg h).eq.symm)
      rw [prime_cycle_center_eq_bot hp U P hP hc] at hz
      exact hz
    have hh := card_epimorphisms_le_commutator_characters P hcomm χ hc' (G := J)
    let C := commutator J
    let F := C.map J.subtype
    let e := C.equivMapOfInjective J.subtype J.subtype_injective
    have hf : Nat.card (C →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
      rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
      exact permutation_prime_character_card_le hp F
    rw [mul_comm] at hh
    exact hh.trans (Nat.mul_le_mul (by omega) hf)

end LiteralAction

end Erdos1162
end M933

section M976
open Equiv

namespace Erdos1162

variable {G U : Type} [Group G] [Group U] {E : Subgroup U}

private def affineRestriction (F : Subgroup G)
    (hF : ∀ (f : G →* U), Function.Surjective f → F.map f = E)
    (f : G →* U) (hf : Function.Surjective f) : F →* E :=
  (f.comp F.subtype).codRestrict E (fun x => by
    rw [← hF f hf]
    exact Subgroup.mem_map_of_mem f x.property)

private theorem affine_character_normalCore_eq {C : Type*} [Group C]
    (F : Subgroup G) [F.Normal] (hF : ∀ (f : G →* U), Function.Surjective f → F.map f = E)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (f : G →* U) (hf : Function.Surjective f)
    (χ : E →* C) (hχ : ∃ z : E, χ z ≠ 1) :
    ((χ.comp (affineRestriction F hF f hf)).ker.map F.subtype).normalCore =
      f.ker ⊓ F := by
  let q := χ.comp (affineRestriction F hF f hf)
  let Q := q.ker.map F.subtype
  have hQD : Q ≤ F := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hcD := Q.normalCore_le.trans hQD
  have hCE : Q.normalCore.map f ≤ E :=
    (Subgroup.map_mono hcD).trans_eq (hF f hf)
  have hnormal : (Q.normalCore.map f).Normal :=
    (inferInstance : Q.normalCore.Normal).map f hf
  have hbot : Q.normalCore.map f = ⊥ := by
    apply (hmin _ hnormal hCE).resolve_right
    intro he
    obtain ⟨z,hz⟩ := hχ
    have hzm : z.val ∈ Q.normalCore.map f := he.symm ▸ z.property
    obtain ⟨a,ha,hea⟩ := hzm
    obtain ⟨y,hy,hey⟩ := Q.normalCore_le ha
    have hzy : affineRestriction F hF f hf y = z := Subtype.ext (by
      change f y.val = z.val
      rw [show y.val = a from hey,hea])
    apply hz
    have hy' := MonoidHom.mem_ker.mp hy
    change χ (affineRestriction F hF f hf y) = 1 at hy'
    simpa only [hzy] using hy'
  apply le_antisymm (le_inf ((Subgroup.map_eq_bot_iff _).mp hbot) hcD)
  apply Subgroup.normal_le_normalCore.mpr
  intro x hx
  refine ⟨⟨x,hx.2⟩,?_,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change χ (affineRestriction F hF f hf ⟨x,hx.2⟩) = 1
  rw [← map_one χ]
  exact congrArg χ (Subtype.ext (MonoidHom.mem_ker.mp hx.1))

theorem affine_fixed_source_epimorphisms_le_prime_characters {U : Type} [Group U] [Finite U]
    (V : Subgroup U) [V.Normal] (hV : V ≠ ⊥)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → V ≤ N)
    (hcent : Subgroup.centralizer (V : Set U) ≤ V)
    {p b : ℕ} (hp : p.Prime) (J : Subgroup (Perm (Fin b)))
    (χ : V →* Multiplicative (ZMod p)) (hχ : ∃ z : V, χ z ≠ 1) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*p^(b/p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let R := U ⧸ V
  let π := QuotientGroup.mk' V
  have hsmall : Nat.card R < Nat.card U := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup V]
    exact lt_mul_of_one_lt_right Nat.card_pos (V.one_lt_card_iff_ne_bot.mpr hV)
  let F := affineComparatorKernel J R
  let : F.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  have himg (f : J →* U) (hf : Function.Surjective f) : F.map f = V := by
    have htop : V ≤ (⊤ : Subgroup J).map f := by rw [Subgroup.map_top_of_surjective _ hf]; exact le_top
    simpa only [top_inf_eq] using affineComparatorKernel_map_inf V hV hmin hcent π
      (QuotientGroup.ker_mk' _) hsmall f hf ⊤ htop
  have hmin' (S : Subgroup U) (hS : S.Normal) (hSV : S ≤ V) : S = ⊥ ∨ S = V := by
    by_cases hs : S = ⊥
    · exact Or.inl hs
    · exact Or.inr (le_antisymm hSV (hmin S hS hs))
  let Src := {f : J →* U // Function.Surjective f}
  let label (f : Src) := χ.comp (affineRestriction F himg f.val f.property)
  have hle {f g : Src} (h : label f = label g) : f.val.ker ≤ g.val.ker := by
    have hinter : f.val.ker ⊓ F = g.val.ker ⊓ F := by
      rw [← affine_character_normalCore_eq F himg hmin' f.val f.property χ hχ,
        ← affine_character_normalCore_eq F himg hmin' g.val g.property χ hχ]
      exact congrArg (fun a : F →* Multiplicative (ZMod p) => (a.ker.map F.subtype).normalCore) h
    by_contra hnot
    have hne : f.val.ker.map g.val ≠ ⊥ := fun hb => hnot ((Subgroup.map_eq_bot_iff _).mp hb)
    have hmeet := affineComparatorKernel_map_inf V hV hmin hcent π (QuotientGroup.ker_mk' _)
      hsmall g.val g.property f.val.ker (hmin _ (f.val.normal_ker.map _ g.property) hne)
    apply hV
    rw [← hmeet]
    exact (Subgroup.map_eq_bot_iff _).mpr (hinter.le.trans inf_le_left)
  let : Finite (F →* Multiplicative (ZMod p)) := Finite.of_injective
    (fun f : F →* Multiplicative (ZMod p) => (f : F → Multiplicative (ZMod p))) DFunLike.coe_injective
  have hcount := card_surjective_le_card_mul_card_mulAut label
    (fun _ _ he => le_antisymm (hle he) (hle he.symm))
  let e := F.equivMapOfInjective J.subtype J.subtype_injective
  have hchar : Nat.card (F →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
    rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
    exact permutation_prime_character_card_le hp (F.map J.subtype)
  rw [mul_comm]
  exact hcount.trans (Nat.mul_le_mul_right _ hchar)

end Erdos1162
end M976

section M982
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private abbrev p982_C := Multiplicative (ZMod 2)

private theorem component_embeds_binary {X : Type} [Finite X] (hf : Nat.card X = 2)
    (G : Subgroup (Perm X)) : ∃ f : G →* p982_C, Function.Injective f := by
  have hd : Nat.card G ∣ 2 := by simpa only [Nat.card_perm,hf,Nat.factorial_two]
    using G.card_subgroup_dvd_card
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · let : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩
  · let : IsCyclic G := isCyclic_of_prime_card h
    let e : G ≃* p982_C := mulEquivOfCyclicCardEq
      (by rw [h,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    exact ⟨e.toMonoidHom,e.injective⟩

private theorem four_pair_flip_code (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
    {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B) (hf : Nat.card B = 2)
    (e : blockSystem U B ≃ Fin 4)
    (ha : alternatingGroup (Fin 4) ≤ numberedGroup (inducedGroup U (blockSystem U B)) e) :
    let π := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict
    ∃ r : π.ker →* FourPairSigns, Function.Injective r ∧
      ∀ p : Perm (Fin 4), p.sign = 1 → ∃ a : U, ∀ k : π.ker,
        r (MulAut.conjNormal a k) = r k ∘ p := by
  let π := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict
  obtain ⟨g⟩ : Nonempty (Transversal U hB.canonicalLabelling.baseLabel) := inferInstance
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding g
  obtain ⟨c,hc⟩ := component_embeds_binary (X := hB.canonicalLabelling.baseBlock) hf
    (inducedGroup (stabilizer U hB.canonicalLabelling.baseBlock) hB.canonicalLabelling.baseBlock)
  have htop (k : π.ker) : (ρ k.val).right = 1 := MonoidHom.mem_ker.mp k.property
  let r : π.ker →* FourPairSigns := {
    toFun := fun k i => c ((ρ k.val).left (e.symm i))
    map_one' := by funext i; change c ((ρ 1).left _) = 1; rw [map_one]; exact map_one c
    map_mul' := fun k l => by
      funext i
      change c ((ρ (k.val*l.val)).left _) = _
      rw [map_mul,mul_left_apply,htop,inv_one,one_smul]
      exact map_mul c _ _ }
  refine ⟨r,?_,?_⟩
  · intro a b hab
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective g
    apply SemidirectProduct.ext _ ((htop a).trans (htop b).symm)
    funext i
    apply hc
    have hh := congrFun hab (e i)
    change c ((ρ a.val).left (e.symm (e i))) = c ((ρ b.val).left (e.symm (e i))) at hh
    simpa only [e.symm_apply_apply] using hh
  · intro p hp
    obtain ⟨t,ht⟩ := MonoidHom.mem_range.mp
      (ha ((alternatingGroup (Fin 4)).inv_mem (Equiv.Perm.mem_alternatingGroup.mpr hp)))
    obtain ⟨a,hatop⟩ := toInducedGroup_surjective t
    change (ρ a).right = t at hatop
    refine ⟨a,fun k => ?_⟩
    funext i
    have hg : (ρ a).right⁻¹ • e.symm i = e.symm (p i) := by
      apply e.injective
      rw [hatop,e.apply_symm_apply]
      have h := congrArg (fun q : Perm (Fin 4) => q⁻¹) ht
      change (e.permCongrHom (t : Perm (blockSystem U B)))⁻¹ = (p⁻¹)⁻¹ at h
      rw [← map_inv,inv_inv] at h
      exact DFunLike.congr_fun h i
    change c ((ρ (a*k.val*a⁻¹)).left (e.symm i)) = c ((ρ k.val).left (e.symm (p i)))
    simp only [map_mul,map_inv,mul_left_apply,SemidirectProduct.mul_right,inv_left_apply,
      htop,mul_one,smul_inv_smul]
    rw [hg,mul_comm (c ((ρ a).left (e.symm i))),mul_inv_cancel_right]

theorem four_pair_kernel_character_comparison (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] {B : Set (Fin 8)} (hB : IsMinimalBlock U (0 : Fin 8) B)
    (hf : Nat.card B = 2) (e : blockSystem U B ≃ Fin 4)
    (ha : alternatingGroup (Fin 4) ≤ numberedGroup (inducedGroup U (blockSystem U B)) e) :
    ∃ (P : Subgroup (Perm (Fin 4))) (A : ℕ), ∀ (b M : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M) →
      Nat.card (OrbitQuotientMap J U) ≤ A*M*Nat.card (OrbitQuotientMap J P) := by
  let π := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict
  let T := (MulAction.toPermHom U (blockSystem U B)).range
  have hπ := (MulAction.toPermHom U (blockSystem U B)).rangeRestrict_surjective
  let f := numberedPermHom T e
  let E := MonoidHom.ofInjective (numberedPermHom_injective (G := T) (e := e))
  obtain ⟨r,hr,hact⟩ := four_pair_flip_code U hB hf e ha
  let : IsMulCommutative π.ker := IsMulCommutative.of_comm (fun a b =>
    hr (by rw [map_mul,map_mul,mul_comm]))
  have hsep : OrbitFibre.SeparatesKernelQuotients π p982_C 1 := by
    intro I
    let S := I.val.map r
    have hS (v : FourPairSigns) (hv : v ∈ S) (p : Perm (Fin 4)) (hp : p.sign = 1) :
        v ∘ p ∈ S := by
      obtain ⟨k,hk,rfl⟩ := hv
      obtain ⟨a,ha⟩ := hact p hp
      exact ha k ▸ Subgroup.mem_map_of_mem r (I.property a k hk)
    obtain ⟨χ,hχ,hsep⟩ := FourPairSigns.exists_character_cutting_out S hS
    refine ⟨fun _ => χ.comp r,fun _ k hk => hχ (Subgroup.mem_map_of_mem r hk),fun k hk => ?_⟩
    have hm := hsep (r k) (fun p hp => by
      obtain ⟨a,ha⟩ := hact p hp
      rw [← ha]
      exact hk a 0)
    obtain ⟨z,hz,he⟩ := hm
    exact hr he ▸ hz
  refine ⟨f.range,Nat.card (OrbitFibre.InvariantKernelSubgroups π)*Nat.card π.ker^Group.rank T,?_⟩
  intro b M J hM
  have hh := quotient_maps_le_of_exterior_character_bound π hπ J hsep (M := M) (fun t =>
    hM _ (exteriorKernel_index_le t).1 ((exteriorKernel_index_le t).2.trans
      (Nat.card_le_card_of_surjective _ hπ)))
  rw [orbit_quotient_maps_congr J E] at hh
  simpa only [pow_one] using hh

end Erdos1162
end M982

section M1006
namespace Erdos1162.CenterlessQuotientEpimorphisms

variable {J U Q C : Type*} [Group J] [Group U] [Group Q] [Group C]

def commutatorRestrictionToDerived (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    commutator ψ.ker →* commutator π.ker :=
  (commutatorRestriction π ψ f).codRestrict (commutator π.ker) (fun z => by
    rw [← map_commutator_of_surjective (kernelRestriction_surjective π ψ f)]
    exact ⟨z.val,z.property,rfl⟩)

theorem commutatorRestriction_eq_of_diagonal_signature_eq
    (π : U →* Q) (ψ : J →* Q) (χ : commutator π.ker →* C)
    {I : Type*} (a : I → J) (β : I → MulAut (commutator π.ker))
    (hmatch : ∀ (f : Lift π ψ) n (z : commutator π.ker),
      ((β n z).val.val : U) = f.val.val (a n)*z.val.val*(f.val.val (a n))⁻¹)
    (hsep : ∀ z : commutator π.ker, (∀ n, χ (β n z) = 1) → z = 1)
    {f g : Lift π ψ}
    (h : χ.comp (commutatorRestrictionToDerived π ψ f) =
        χ.comp (commutatorRestrictionToDerived π ψ g)) :
    commutatorRestriction π ψ f = commutatorRestriction π ψ g := by
  apply MonoidHom.ext
  intro x
  let F := commutatorRestrictionToDerived π ψ f
  let G := commutatorRestrictionToDerived π ψ g
  have hβ (n : I) : χ (β n (F x)) = χ (β n (G x)) := by
    let c : MulAut ψ.ker := MulAut.conjNormal (a n)
    let y : commutator ψ.ker := ⟨c x.val,
      (Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : (commutator ψ.ker).Characteristic) c) x.property⟩
    have hy (f' : Lift π ψ) : commutatorRestrictionToDerived π ψ f' y =
        β n (commutatorRestrictionToDerived π ψ f' x) := by
      apply Subtype.ext
      apply Subtype.ext
      let z := commutatorRestrictionToDerived π ψ f' x
      change f'.val.val (c x.val).val = (β n z).val.val
      rw [show (c x.val).val = a n*x.val.val*(a n)⁻¹ from MulAut.conjNormal_apply (a n) x.val,
        map_mul,map_mul,map_inv]
      exact (hmatch f' n z).symm
    have he := DFunLike.congr_fun h y
    change χ (commutatorRestrictionToDerived π ψ f y) =
      χ (commutatorRestrictionToDerived π ψ g y) at he
    rw [hy f,hy g] at he
    exact he
  have hz : F x * (G x)⁻¹ = 1 := hsep _ (fun n => by
    simp only [map_mul,map_inv,hβ n,mul_inv_cancel])
  exact congrArg (fun z : commutator π.ker => z.val) (mul_inv_eq_one.mp hz)

end Erdos1162.CenterlessQuotientEpimorphisms
end M1006

section M1018
open Equiv

namespace Erdos1162

theorem minimal_self_centralizing_le_nontrivial_normal {U : Type*} [Group U]
    (E : Subgroup U) [E.Normal]
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : E ≤ N := by
  let := hN
  obtain hbot | he := hmin (N ⊓ E) inferInstance inf_le_right
  · have hc : ⁅N,E⁆ = ⊥ := le_bot_iff.mp ((Subgroup.commutator_le_inf _ _).trans hbot.le)
    have hNE := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans hself
    exact (hne ((inf_of_le_left hNE).symm.trans hbot)).elim
  · exact he ▸ inf_le_left

theorem solvable_last_derived_eq_minimal_self_centralizing {U : Type*} [Group U] [Group.IsSolvable U]
    (E : Subgroup U) [E.Normal] (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E) :
    ∃ k : ℕ, Subgroup.derivedSeries U k = E := by
  classical
  have hsol : ∃ n : ℕ, Subgroup.derivedSeries U n = ⊥ := Group.IsSolvable.solvable
  have hz := Nat.find_spec hsol
  have hpos : Nat.find hsol ≠ 0 := by
    intro hz0
    rw [hz0,derivedSeries_zero] at hz
    exact hE (le_bot_iff.mp (le_top.trans hz.le))
  let k := Nat.find hsol-1
  have hk : k+1 = Nat.find hsol := by dsimp [k]; omega
  have hne : Subgroup.derivedSeries U k ≠ ⊥ := Nat.find_min hsol (by omega)
  have hab : ⁅Subgroup.derivedSeries U k,Subgroup.derivedSeries U k⁆ = ⊥ := by
    rw [← Subgroup.derivedSeries_succ,hk]
    exact hz
  have hED := minimal_self_centralizing_le_nontrivial_normal E hmin hself _ (derivedSeries_normal U k) hne
  exact ⟨k,le_antisymm ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hab).trans
    ((Subgroup.centralizer_le hED).trans hself)) hED⟩

section KernelRecovery

variable {G U : Type*} [Group G] [Group U]
  {E : Subgroup U} {k : ℕ}

private theorem epi_ker_le_of_inter_derivedSeries_le
    (hD : Subgroup.derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (f g : G →* U) (hg : Function.Surjective g)
    (h : f.ker ⊓ Subgroup.derivedSeries G k ≤ g.ker) : f.ker ≤ g.ker := by
  let S (i : ℕ) := f.ker ⊓ Subgroup.derivedSeries G i
  let T (i : ℕ) := (S i).map g
  have hzero : T k = ⊥ := (Subgroup.map_eq_bot_iff _).mpr h
  have hdown (i : ℕ) (hi : i < k) (hz : T (i+1) = ⊥) : T i = ⊥ := by
    have hle : ⁅S i,Subgroup.derivedSeries G i⁆ ≤ S (i+1) :=
      le_inf ((Subgroup.commutator_le_left _ _).trans inf_le_left)
        (Subgroup.commutator_mono inf_le_right le_rfl)
    have hc : ⁅T i,Subgroup.derivedSeries U i⁆ = ⊥ := by
      rw [show T i = (S i).map g from rfl,← map_derivedSeries_eq hg i,← Subgroup.map_commutator]
      exact le_bot_iff.mp ((Subgroup.map_mono hle).trans hz.le)
    have hEi : E ≤ Subgroup.derivedSeries U i := hD ▸ derivedSeries_antitone U hi.le
    have hTE : T i ≤ E := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans
      ((Subgroup.centralizer_le hEi).trans hself)
    have hS : (S i).Normal := inferInstanceAs (f.ker ⊓ Subgroup.derivedSeries G i).Normal
    obtain hbot | he := hmin (T i) (hS.map g hg) hTE
    · exact hbot
    · have hc' : ⁅Subgroup.derivedSeries U i,E⁆ = ⊥ := by
        rw [Subgroup.commutator_comm,← he]
        exact hc
      have hIE := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc').trans hself
      have hd : Subgroup.derivedSeries U (i+1) = ⊥ := by
        rw [Subgroup.derivedSeries_succ]
        exact le_bot_iff.mp ((Subgroup.commutator_mono le_rfl hIE).trans hc'.le)
      have hle : E ≤ Subgroup.derivedSeries U (i+1) := hD ▸ derivedSeries_antitone U hi
      exact (hE (le_bot_iff.mp (hle.trans hd.le))).elim
  have hback : ∀ d i : ℕ, i+d = k → T i = ⊥ := by
    intro d
    induction d with
    | zero =>
        intro i hi
        have he : i = k := by simpa only [Nat.add_zero] using hi
        exact he.symm ▸ hzero
    | succ d ih =>
        intro i hi
        exact hdown i (by omega) (ih (i+1) (by omega))
  have ht : (f.ker ⊓ Subgroup.derivedSeries G 0).map g = ⊥ := hback k 0 (zero_add k)
  rw [derivedSeries_zero,inf_top_eq] at ht
  exact (Subgroup.map_eq_bot_iff _).mp ht

theorem epi_ker_eq_of_inter_derivedSeries_eq
    (hD : Subgroup.derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (f g : G →* U) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker ⊓ Subgroup.derivedSeries G k = g.ker ⊓ Subgroup.derivedSeries G k) : f.ker = g.ker :=
  le_antisymm (epi_ker_le_of_inter_derivedSeries_le hD hE hmin hself f g hg (h.le.trans inf_le_left))
    (epi_ker_le_of_inter_derivedSeries_le hD hE hmin hself g f hf (h.ge.trans inf_le_left))

private def derivedRestriction (hD : Subgroup.derivedSeries U k = E) (f : G →* U) (hf : Function.Surjective f) :
    Subgroup.derivedSeries G k →* E :=
  (f.comp (Subgroup.derivedSeries G k).subtype).codRestrict E (fun x => by
    rw [← hD,← map_derivedSeries_eq hf k]
    exact Subgroup.mem_map_of_mem f x.property)

private theorem derived_character_normalCore_eq {C : Type*} [Group C]
    (hD : Subgroup.derivedSeries U k = E)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (f : G →* U) (hf : Function.Surjective f)
    (χ : E →* C) (hχ : ∃ z : E, χ z ≠ 1) :
    ((χ.comp (derivedRestriction hD f hf)).ker.map (Subgroup.derivedSeries G k).subtype).normalCore =
      f.ker ⊓ Subgroup.derivedSeries G k := by
  let q := χ.comp (derivedRestriction hD f hf)
  let Q := q.ker.map (Subgroup.derivedSeries G k).subtype
  have hQD : Q ≤ Subgroup.derivedSeries G k := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hcD := Q.normalCore_le.trans hQD
  have hCE : Q.normalCore.map f ≤ E :=
    (Subgroup.map_mono hcD).trans_eq ((map_derivedSeries_eq hf k).trans hD)
  have hnormal : (Q.normalCore.map f).Normal :=
    (inferInstance : Q.normalCore.Normal).map f hf
  have hbot : Q.normalCore.map f = ⊥ := by
    apply (hmin _ hnormal hCE).resolve_right
    intro he
    obtain ⟨z,hz⟩ := hχ
    have hzm : z.val ∈ Q.normalCore.map f := he.symm ▸ z.property
    obtain ⟨a,ha,hea⟩ := hzm
    obtain ⟨y,hy,hey⟩ := Q.normalCore_le ha
    have hzy : derivedRestriction hD f hf y = z := Subtype.ext (by
      change f y.val = z.val
      rw [show y.val = a from hey,hea])
    apply hz
    have hy' := MonoidHom.mem_ker.mp hy
    change χ (derivedRestriction hD f hf y) = 1 at hy'
    simpa only [hzy] using hy'
  apply le_antisymm (le_inf ((Subgroup.map_eq_bot_iff _).mp hbot) hcD)
  apply Subgroup.normal_le_normalCore.mpr
  intro x hx
  refine ⟨⟨x,hx.2⟩,?_,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change χ (derivedRestriction hD f hf ⟨x,hx.2⟩) = 1
  rw [← map_one χ]
  exact congrArg χ (Subtype.ext (MonoidHom.mem_ker.mp hx.1))

end KernelRecovery

theorem card_epimorphisms_le_minimal_derived_characters {G U C : Type*}
    [Group G] [Group U] [Group C] [Finite G] [Finite U] [Finite C]
    {E : Subgroup U} {k : ℕ} (hD : Subgroup.derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (χ : E →* C) (hχ : ∃ z : E, χ z ≠ 1) :
    Nat.card {f : G →* U // Function.Surjective f} ≤
      Nat.card (Subgroup.derivedSeries G k →* C) * Nat.card (U ≃* U) := by
  classical
  let F := {f : G →* U // Function.Surjective f}
  let D := Subgroup.derivedSeries G k
  let : Finite (D →* C) := Finite.of_injective (fun f : D →* C => (f : D → C)) DFunLike.coe_injective
  let restrict (f : F) : D →* C := χ.comp (derivedRestriction hD f.val f.property)
  have hker {f g : F} (h : restrict f = restrict g) : f.val.ker = g.val.ker := by
    apply epi_ker_eq_of_inter_derivedSeries_eq hD hE hmin hself f.val g.val f.property g.property
    rw [← derived_character_normalCore_eq hD hmin f.val f.property χ hχ,
      ← derived_character_normalCore_eq hD hmin g.val g.property χ hχ]
    change ((restrict f).ker.map D.subtype).normalCore = ((restrict g).ker.map D.subtype).normalCore
    rw [h]
  exact card_surjective_le_card_mul_card_mulAut restrict (fun _ _ he => hker he)

theorem minimal_derived_epimorphisms_le_prime_characters {U : Type*} [Group U] [Finite U]
    {E : Subgroup U} {k p b : ℕ} (hp : p.Prime) (J : Subgroup (Perm (Fin b)))
    (hD : Subgroup.derivedSeries U k = E) (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    (χ : E →* Multiplicative (ZMod p)) (hχ : ∃ z : E, χ z ≠ 1) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*p^(b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  let D := Subgroup.derivedSeries J k
  let V := D.map J.subtype
  let e := D.equivMapOfInjective J.subtype J.subtype_injective
  have hchar : Nat.card (D →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
    rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
    exact permutation_prime_character_card_le hp V
  rw [mul_comm]
  exact (card_epimorphisms_le_minimal_derived_characters hD hE hmin hself χ hχ).trans
    (Nat.mul_le_mul_right _ hchar)

theorem solvable_minimal_self_centralizing_epimorphisms_le_prime_characters
    {U : Type*} [Group U] [Finite U] [Group.IsSolvable U]
    (E : Subgroup U) [E.Normal] (hE : E ≠ ⊥)
    (hmin : ∀ S : Subgroup U, S.Normal → S ≤ E → S = ⊥ ∨ S = E)
    (hself : Subgroup.centralizer (E : Set U) ≤ E)
    {p b : ℕ} (hp : p.Prime) (J : Subgroup (Perm (Fin b)))
    (χ : E →* Multiplicative (ZMod p)) (hχ : ∃ z : E, χ z ≠ 1) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*p^(b/p) := by
  obtain ⟨k,hD⟩ := solvable_last_derived_eq_minimal_self_centralizing E hE hmin hself
  exact minimal_derived_epimorphisms_le_prime_characters hp J hD hE hmin hself χ hχ

end Erdos1162
end M1018

section M1062
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem quartet_normal_dvd_order
    {X : Type} [Finite X] (D : Subgroup (Perm X)) [IsPreprimitive D X]
    (hsize : Nat.card X = 4) (N : Subgroup D) [N.Normal] (hN : N ≠ ⊥) :
    4 ∣ Nat.card N := by
  have hfixed : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    apply le_bot_iff.mp
    intro n hn
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx : x ∈ fixedPoints N X := h.symm ▸ Set.mem_univ x
    exact mem_fixedPoints.mp hx (⟨n,hn⟩ : N)
  let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let : Nonempty X := Finite.card_pos_iff.mp (by omega)
  let x : X := Classical.choice inferInstance
  have hd := (stabilizer N x).index_dvd_card
  rwa [index_stabilizer_of_transitive, hsize] at hd

theorem quartet_pairing_kernel_le_nontrivial_normal
    {X : Type} [Finite X] (D : Subgroup (Perm X)) [IsPreprimitive D X]
    (hsize : Nat.card X = 4) (N : Subgroup D) [N.Normal] (hN : N ≠ ⊥) :
    (quartetPairing D hsize).rangeRestrict.ker ≤ N := by
  let φ := (quartetPairing D hsize).rangeRestrict
  let V := φ.ker
  have hV : Nat.card V = 4 := quartet_pairing_kernel_card D hsize
  have hI : N ⊓ V ≠ ⊥ := by
    intro h
    let f := φ.comp N.subtype
    have hk : f.ker = ⊥ := by
      apply le_bot_iff.mp
      intro a ha
      have ha' : a.val ∈ N ⊓ V := ⟨a.property,ha⟩
      rw [h, Subgroup.mem_bot] at ha'
      exact Subgroup.mem_bot.mpr (Subtype.ext ha')
    have hd : Nat.card N ∣ Nat.card (quartetPairing D hsize).range :=
      Subgroup.card_dvd_of_injective f (f.ker_eq_bot_iff.mp hk)
    have hr := (quartetPairing D hsize).range.card_subgroup_dvd_card
    rw [Nat.card_perm,Nat.card_fin] at hr
    exact (by decide : ¬ (4 : ℕ) ∣ 6)
      ((quartet_normal_dvd_order D hsize N hN).trans (hd.trans hr))
  have hd := quartet_normal_dvd_order D hsize (N ⊓ V) hI
  have he : (N ⊓ V : Subgroup D) = V :=
    Subgroup.eq_of_le_of_card_ge inf_le_right
      (hV.symm ▸ Nat.le_of_dvd (Nat.card_pos (α := ↥(N ⊓ V : Subgroup D))) hd)
  change V ≤ N
  rw [← he]
  exact inf_le_left

private theorem eq_of_ne_on_two {I : Type} [Finite I] {i j : I}
    (hcard : Nat.card I = 2) (hji : j ≠ i) (y : I) : y = i ∨ y = j := by
  obtain ⟨a,_,ha⟩ := (Nat.card_eq_two_iff' i).mp hcard
  by_cases h : y = i
  · exact Or.inl h
  · exact Or.inr ((ha y h).trans (ha j hji).symm)

section Literal

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
  {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)

omit [IsPretransitive U (Fin 8)] in
private theorem toInducedGroup_eq_one_of_smul_eq (hblocks : Nat.card (blockSystem U B) = 2) (a : U) (i : (blockSystem U B))
    (ha : a • i = i) : (toInducedGroup U (blockSystem U B)) a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro j
  change a • j = j
  by_cases hj : j = i
  · rw [hj]
    exact ha
  · rcases eq_of_ne_on_two hblocks hj (a • j) with h | h
    · exact (hj (MulAction.injective a (h.trans ha.symm))).elim
    · exact h

private noncomputable def blockKernelCoordinate (i : (blockSystem U B)) : ((toInducedGroup U (blockSystem U B))).ker →* (inducedGroup (stabilizer U B) B) where
  toFun a := ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left i
  map_one' := by
    change ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) 1).left i = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    have ha : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).right = 1 := a.property
    change ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) (a.val*b.val)).left i = ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left i * ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) b.val).left i
    rw [map_mul,mul_left_apply,ha,inv_one,one_smul]

private theorem blockKernelCoordinate_surjective (hblocks : Nat.card (blockSystem U B) = 2) (i : (blockSystem U B)) :
    Function.Surjective (blockKernelCoordinate U hB i) := by
  intro d
  obtain ⟨⟨a,ha⟩,had⟩ :=
    hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding
      (Classical.arbitrary _) i d
  exact ⟨⟨a,toInducedGroup_eq_one_of_smul_eq U hblocks a i ha⟩,had⟩

private theorem blockKernelCoordinate_ker_ne_bot (hblocks : Nat.card (blockSystem U B) = 2)
    (hfaith : ¬ Function.Injective (MulAction.toPermHom (stabilizer U B) B)) :
    (blockKernelCoordinate U hB (blockSystem.baseBlock U B)).ker ≠ ⊥ := by
  let f := MulAction.toPermHom (stabilizer U B) B
  have hf : f.ker ≠ ⊥ := fun he => hfaith (f.ker_eq_bot_iff.mp he)
  obtain ⟨b,hb⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hf
  let a := b.val
  have ha : f a = 1 := b.property
  have hane : a ≠ 1 := fun h => hb (Subtype.ext h)
  have hfix : a.val • blockSystem.baseBlock U B = blockSystem.baseBlock U B := by
    rw [← mem_stabilizer_iff,blockSystem.stabilizer_baseBlock]
    exact a.property
  let k : ((toInducedGroup U (blockSystem U B))).ker := ⟨a.val,toInducedGroup_eq_one_of_smul_eq U hblocks a.val _ hfix⟩
  let K := (blockKernelCoordinate U hB (blockSystem.baseBlock U B)).ker
  have hmem : k ∈ K := by
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact (congrArg Subtype.val (hB.canonicalLabelling.imprimitiveEmbedding_left_baseLabel
      (Classical.arbitrary _) hfix)).trans ha
  apply Subgroup.ne_bot_iff_exists_ne_one.mpr
  exact ⟨⟨k,hmem⟩,fun h => hane (Subtype.ext (congrArg (fun z : K => z.val.val) h))⟩

theorem twoQuartetTranslationCoordinates_surjective_of_noninjective
    (hsize : Nat.card B = 4) (hblocks : Nat.card (blockSystem U B) = 2)
    (hfaith : ¬ Function.Injective (MulAction.toPermHom (stabilizer U B) B)) :
    Function.Surjective (quartetTranslationCoordinates U hB hsize) := by
  classical
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let ψ := quartetPairingKernelBinaryEquiv (inducedGroup (stabilizer U B) B) hsize
  let E := quartetTranslationKernel U hB hsize
  let i := blockSystem.baseBlock U B
  obtain ⟨j,hji,_⟩ := (Nat.card_eq_two_iff' i).mp hblocks
  have hcases := eq_of_ne_on_two hblocks hji
  let ci := blockKernelCoordinate U hB i
  let cj := blockKernelCoordinate U hB j
  let H := ci.ker.map cj
  let : H.Normal := Subgroup.Normal.map inferInstance cj
    (blockKernelCoordinate_surjective U hB hblocks j)
  have hH : H ≠ ⊥ := by
    intro h
    apply blockKernelCoordinate_ker_ne_bot U hB hblocks hfaith
    apply le_bot_iff.mp
    intro a ha
    have haj : cj a = 1 := Subgroup.mem_bot.mp
      (h ▸ (show cj a ∈ H from ⟨a,ha,rfl⟩))
    have hai : ci a = 1 := ha
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext y
      rw [Subgroup.coe_one,map_one]
      rcases hcases y with rfl | rfl
      · exact hai
      · exact haj
    · rw [Subgroup.coe_one,map_one]
      exact a.property
  have hK : φ.ker ≤ H := quartet_pairing_kernel_le_nontrivial_normal (inducedGroup (stabilizer U B) B) hsize H hH
  have hj (z : φ.ker) : ∃ a : E, ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left i = 1 ∧ ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left j = z.val := by
    obtain ⟨a,ha,haz⟩ := hK z.property
    have hia : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left i = 1 := ha
    have hja : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left j = z.val := haz
    refine ⟨⟨a.val,?_⟩,hia,hja⟩
    apply mem_ker_map_comp.mpr
    refine ⟨a.property,fun y => ?_⟩
    rcases hcases y with rfl | rfl
    · exact MonoidHom.mem_ker.mpr ((congrArg φ hia).trans (map_one φ))
    · exact MonoidHom.mem_ker.mpr ((congrArg φ hja).trans z.property)
  obtain ⟨s,hs⟩ := exists_smul_eq U j i
  have hs' : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).right • j = i := hs
  have hsi : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).right⁻¹ • i = j := inv_smul_eq_iff.mpr hs'.symm
  have hsj : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).right⁻¹ • j = i := by
    rcases hcases (((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).right⁻¹ • j) with h | h
    · exact h
    · exact (hji ((MulAction.injective ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).right⁻¹) (h.trans hsi.symm))).elim
  have hi (z : φ.ker) : ∃ a : E, ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left i = z.val ∧ ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left j = 1 := by
    let c := MulAut.conjNormal (H := φ.ker) (((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).left i)
    obtain ⟨a,hia,hja⟩ := hj (c.symm z)
    let t := MulAut.conjNormal (H := E) s a
    have htop : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).right = 1 := (mem_ker_map_comp.mp a.property).1
    have hconj (y : (blockSystem U B)) : ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) t.val).left y =
        ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).left y * ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) a.val).left (((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).right⁻¹ • y) * (((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) s).left y)⁻¹ := by
      change ((hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) (s*a.val*s⁻¹)).left y = _
      simp only [map_mul,map_inv,mul_left_apply,SemidirectProduct.mul_right,inv_left_apply,htop,
        mul_one,smul_inv_smul]
    refine ⟨t,?_ ,?_⟩
    · rw [hconj,hsi,hja]
      exact congrArg Subtype.val (c.apply_symm_apply z)
    · rw [hconj,hsj,hia,mul_one,mul_inv_cancel]
  intro v
  obtain ⟨a,ha,ha'⟩ := hi (ψ.symm (Multiplicative.ofAdd (v.toAdd i)))
  obtain ⟨b,hb,hb'⟩ := hj (ψ.symm (Multiplicative.ofAdd (v.toAdd j)))
  let c (y : (blockSystem U B)) : E →* φ.ker := WreathProduct.kernelCoordinate (hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)) φ y
  have hea : c i a = ψ.symm (Multiplicative.ofAdd (v.toAdd i)) := Subtype.ext ha
  have hea' : c j a = 1 := Subtype.ext ha'
  have heb : c i b = 1 := Subtype.ext hb
  have heb' : c j b = ψ.symm (Multiplicative.ofAdd (v.toAdd j)) := Subtype.ext hb'
  refine ⟨a*b,Multiplicative.toAdd.injective (funext fun y => ?_)⟩
  change (ψ (c y (a*b))).toAdd = v.toAdd y
  rcases hcases y with rfl | rfl
  · simp only [map_mul,hea,heb,mul_one,ψ.apply_symm_apply]
    rfl
  · simp only [map_mul,hea',heb',one_mul,ψ.apply_symm_apply]
    rfl

end Literal

end Erdos1162
end M1062

section M1068
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

theorem full_quartet_klein_kernel_self_centralizing
    (hfull : Function.Surjective (quartetTranslationCoordinates U hB hsize)) :
    ∀ a : U, (∀ v ∈ quartetTranslationKernel U hB hsize, a * v = v * a) →
      a ∈ quartetTranslationKernel U hB hsize := by
  classical
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let c := quartetTranslationCoordinates U hB hsize
  intro a ha
  have hfix (i : blockSystem U B) (v : blockSystem U B → QuartetBinaryPlane) :
      v i = quartetPairingRepresentation (φ ((ρ a).left i)).val (v ((ρ a).right⁻¹ • i)) := by
    obtain ⟨k, hk⟩ := hfull (Multiplicative.ofAdd v)
    have hv : (c k).toAdd = v := congrArg Multiplicative.toAdd hk
    have hc : MulAut.conjNormal a k = k := by
      apply Subtype.ext
      change a * k.val * a⁻¹ = k.val
      rw [ha k.val k.property, mul_assoc, mul_inv_cancel, mul_one]
    have he := quartet_original_kernel_coordinate_conj U hB hsize a i k
    change (c (MulAut.conjNormal a k)).toAdd i =
      quartetPairingRepresentation (φ ((ρ a).left i)).val
        ((c k).toAdd ((ρ a).right⁻¹ • i)) at he
    rw [hc, hv] at he
    exact he
  have hfixTop (i : blockSystem U B) : (ρ a).right⁻¹ • i = i := by
    by_contra hi
    have he : (fun _ : Fin 2 => (1 : ZMod 2)) = (0 : QuartetBinaryPlane) := by
      have h := hfix i (fun j => if j = i then fun _ => 1 else 0)
      rwa [ite_eq_left rfl, ite_eq_right hi, map_zero] at h
    exact one_ne_zero (congrFun he (0 : Fin 2))
  have htop : (ρ a).right = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change (ρ a).right • i = i
    exact (congrArg (fun j : blockSystem U B => (ρ a).right • j) (hfixTop i).symm).trans
      (smul_inv_smul (ρ a).right i)
  change ρ a ∈ (WreathProduct.map φ).ker
  apply mem_ker_map.mpr
  refine ⟨htop, ?_⟩
  intro i
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  change (φ ((ρ a).left i)).val = (1 : Perm (Fin 3))
  apply quartetPairingRepresentation_injective
  rw [map_one]
  apply LinearMap.ext
  intro v
  change quartetPairingRepresentation (φ ((ρ a).left i)).val v = v
  exact (hfix i (fun _ => v)).symm

end Erdos1162
end M1068

section M66
open Filter
open scoped Topology

namespace Erdos1162

noncomputable def subgroupFamilyRatio (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) : ℝ :=
  Nat.card {H // P H} / subgroupCountBenchmark n

theorem familyRatio_nonneg (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) :
    0 ≤ subgroupFamilyRatio n P := by
  rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark]
  positivity

theorem familyRatio_mono (n : ℕ) {P Q : Subgroup (Equiv.Perm (Fin n)) → Prop}
    (h : ∀ H, P H → Q H) : subgroupFamilyRatio n P ≤ subgroupFamilyRatio n Q := by
  let f : {H // P H} → {H // Q H} := fun H => ⟨H.val, h H.val H.property⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun H : {H // Q H} => H.val) he)
  rw [subgroupFamilyRatio, subgroupFamilyRatio, ← card_configuration_eq_benchmark]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective f hi) (by positivity)

theorem familyRatio_split (n : ℕ) (P Q : Subgroup (Equiv.Perm (Fin n)) → Prop) :
    subgroupFamilyRatio n (fun H => P H ∧ Q H) + subgroupFamilyRatio n (fun H => P H ∧ ¬Q H) =
      subgroupFamilyRatio n P := by
  classical
  let e (T : Subgroup (Equiv.Perm (Fin n)) → Prop) : {H // P H ∧ T H} ≃ {H : {H // P H} // T H} :=
    ⟨fun H => ⟨⟨H.val, H.property.1⟩, H.property.2⟩, fun H => ⟨H.val.val, H.val.property, H.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [subgroupFamilyRatio, subgroupFamilyRatio, subgroupFamilyRatio, ← add_div,
    ← Nat.cast_add, Nat.card_congr (e Q), Nat.card_congr (e (fun H => ¬ Q H)), ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl (fun H : {H // P H} => Q H))]

theorem subgroupFamilyRatio_union_tendsto {P Q : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop}
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => subgroupFamilyRatio n (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => P n H ∨ Q n H)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => familyRatio_nonneg ..) _ (by simpa using hP.add hQ)
  intro n
  rw [← familyRatio_split n (fun H => P n H ∨ Q n H) (P n)]
  exact add_le_add (familyRatio_mono n (fun _ h => h.2))
    (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))

theorem subgroupFamilyRatio_tendsto_zero_iff_outside
    {P Q : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop}
    (hQ : Tendsto (fun n => subgroupFamilyRatio n (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0) ↔
      Tendsto (fun n => subgroupFamilyRatio n (fun H => P n H ∧ ¬Q n H)) atTop (𝓝 0) := by
  constructor
  · intro hP
    exact squeeze_zero (fun n => familyRatio_nonneg ..)
      (fun n => familyRatio_mono n (fun _ h => h.1)) hP
  · intro hout
    have hin : Tendsto (fun n => subgroupFamilyRatio n (fun H => P n H ∧ Q n H)) atTop (𝓝 0) :=
      squeeze_zero (fun n => familyRatio_nonneg ..) (fun n => familyRatio_mono n (fun _ h => h.2)) hQ
    simpa only [familyRatio_split, add_zero] using hin.add hout

theorem fraction_tendsto_zero_of_subgroupFamilyRatio
    (P : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => fraction n (P n)) atTop (𝓝 0) := by
  have hdec : Tendsto (fun n => 2 * subgroupFamilyRatio n (P n)) atTop (𝓝 0) := by
    simpa using hP.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fraction; positivity) _ hdec
  filter_upwards [subgroup_count_lower (1 / 2) (by norm_num)] with n hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hn
  have hc : (0 : ℝ) < Nat.card (DegreeConfiguration n) := by exact_mod_cast Nat.card_pos
  have ht : (0 : ℝ) < Nat.card (Subgroup (Equiv.Perm (Fin n))) := by exact_mod_cast Nat.card_pos
  rw [fraction, subgroupFamilyRatio, ← card_configuration_eq_benchmark, ← mul_div_assoc,
    div_le_div_iff₀ ht hc]
  have hle : (Nat.card (DegreeConfiguration n) : ℝ) ≤ 2 * Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity :
    (0 : ℝ) ≤ Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P n H})
  nlinarith only [hmul]

theorem canonical_subgroup_ratio_tendsto :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H ∈ Set.range (configurationEmbedding n)))
      atTop (𝓝 1) := by
  classical
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub configurationFull_failure_tendsto_degree
  rw [sub_zero] at h
  apply h.congr
  intro n
  let P := @ConfigurationFull (n / 2) (decide (n % 2 = 1))
  have hc : (Nat.card {x : DegreeConfiguration n // P x} : ℝ) +
      Nat.card {x : DegreeConfiguration n // ¬P x} = Nat.card (DegreeConfiguration n) := by
    exact_mod_cast (Nat.card_sum (α := {x // P x}) (β := {x // ¬ P x})).symm.trans
      (Nat.card_congr (Equiv.sumCompl P))
  have hpos : (Nat.card (DegreeConfiguration n) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark,
    ← Nat.card_congr (Equiv.ofInjective (configurationEmbedding n) (configurationEmbedding n).injective)]
  change 1 - (Nat.card {x : DegreeConfiguration n // ¬P x} : ℝ) / Nat.card (DegreeConfiguration n) =
    (Nat.card {x : DegreeConfiguration n // P x} : ℝ) / Nat.card (DegreeConfiguration n)
  field_simp
  linarith

theorem subgroupCountingAsymptotic_iff_outside
    (P : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0)) :
    SubgroupCountingAsymptotic ↔ Tendsto (fun n => subgroupFamilyRatio n
      (fun H => H ∉ Set.range (configurationEmbedding n) ∧ ¬P n H)) atTop (𝓝 0) := by
  let A (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := H ∈ Set.range (configurationEmbedding n)
  let B (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := ¬A n H ∧ P n H
  let C (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := ¬A n H ∧ ¬P n H
  have hB : Tendsto (fun n => subgroupFamilyRatio n (B n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => familyRatio_nonneg ..) (fun n => familyRatio_mono n (fun _ h => h.2)) hP
  have hAB := canonical_subgroup_ratio_tendsto.add hB
  rw [add_zero] at hAB
  have heq (n : ℕ) : (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n =
      (subgroupFamilyRatio n (A n) + subgroupFamilyRatio n (B n)) + subgroupFamilyRatio n (C n) := by
    have hc : (Nat.card {H // A n H} : ℝ) + Nat.card {H // ¬A n H} =
        Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
      classical
      exact_mod_cast (Nat.card_sum (α := {H // A n H}) (β := {H // ¬A n H})).symm.trans
        (Nat.card_congr (Equiv.sumCompl (A n)))
    rw [add_assoc, familyRatio_split n (fun H => ¬A n H) (P n), subgroupFamilyRatio,
      subgroupFamilyRatio, ← add_div, hc]
  constructor
  · intro h
    have hz := h.sub hAB
    rw [sub_self] at hz
    exact hz.congr fun n => by
      change (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n -
        (subgroupFamilyRatio n (A n) + subgroupFamilyRatio n (B n)) = subgroupFamilyRatio n (C n)
      rw [heq n]
      ring
  · intro h
    have hz := hAB.add h
    rw [add_zero] at hz
    exact hz.congr fun n => (heq n).symm

end Erdos1162
end M66

section M113
namespace Erdos1162

theorem elementary_kernel_lift_budget (p a m : ℕ) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ (s b t r : ℕ),
      M*t ≤ s → M*r ≤ s →
      p^(a*s*(t+r)+(b+1)*t) ≤ 2^(s*(s+b)/m) := by
  let M := m*(p+1)*(2*a+1)
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hm (Nat.succ_pos _)) (Nat.succ_pos _)
  refine ⟨M,hM,?_⟩
  intro s b t r ht hr
  by_cases hzero : s = 0
  · subst s
    have ht' : t = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero ht)).resolve_left (ne_of_gt hM)
    have hr' : r = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hr)).resolve_left (ne_of_gt hM)
    simp [ht',hr']
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hzero
  let E := a*s*(t+r)+(b+1)*t
  have hk : M*(a*s*(t+r)) ≤ (2*a)*(s*(s+b)) := by
    calc
      _ = a*s*(M*t+M*r) := by ring
      _ ≤ a*s*(s+s) := Nat.mul_le_mul_left _ (Nat.add_le_add ht hr)
      _ = (2*a)*(s*s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have he : M*((b+1)*t) ≤ s*(s+b) := by
    calc
      _ = (b+1)*(M*t) := by ring
      _ ≤ (b+s)*s := Nat.mul_le_mul (Nat.add_le_add_left hs _) ht
      _ = _ := by ring
  have h := Nat.add_le_add hk he
  have h' : (2*a+1)*(m*((p+1)*E)) ≤ (2*a+1)*(s*(s+b)) := by
    calc
      _ = M*(a*s*(t+r)) + M*((b+1)*t) := by dsimp [M,E]; ring
      _ ≤ (2*a)*(s*(s+b)) + s*(s+b) := h
      _ = _ := by ring
  have hexp : (p+1)*E ≤ s*(s+b)/m :=
    (Nat.le_div_iff_mul_le hm).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_of_mul_le_mul_left h' (Nat.succ_pos _))
  calc
    _ ≤ (2^(p+1))^E := Nat.pow_le_pow_left
      (p.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _
    _ = 2^((p+1)*E) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

theorem elementary_kernel_orbit_map_budget (p a m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ {s b t : ℕ} {U Q V : Type}
      [Group U] [Finite U] [Group Q] [Finite Q] [AddCommGroup V]
      [Module (ZMod p) V] [Module.Finite (ZMod p) V]
      (π : U →* Q), Function.Surjective π → (π.ker ≃* Multiplicative V) →
      OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t →
      Nat.card π.ker ≤ p^(a*s) → M*t ≤ s → M*Group.rank Q ≤ s →
      ∀ J : Subgroup (Equiv.Perm (Fin b)),
        Nat.card (OrbitQuotientMap J U) ≤ 2^(s*(s+b)/m) * Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨M,hM,hbudget⟩ := elementary_kernel_lift_budget p a m hm
  refine ⟨M,hM,?_⟩
  intro s b t U Q V _ _ _ _ _ _ _ π hπ e hsep hcard ht hr J
  apply (elementary_kernel_quotient_maps_le p π hπ e hsep J).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (p^(a*s))^(t+Group.rank Q)*p^((b+1)*t) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)
    _ = p^(a*s*(t+Group.rank Q)+(b+1)*t) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := hbudget s b t (Group.rank Q) ht hr

end Erdos1162
end M113

section M183
open Equiv

namespace Erdos1162

theorem degreeEight_normalGen_le_three_or_conj_finBlock
    (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (N : Subgroup K) [N.Normal] :
    normalGenerationNumber N ≤ 3 ∨ N = ⊤ ∧ ∃ p : Perm (Fin 8),
      K.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock :=
  TreeSylowEight.normalGen_le_three_or_conj_finBlock_of_census
    TreeSylowEight.fast_census_complete
    TreeSylowEight.normalGen_le_three_or_exceptionalMask_of_members K hK N

end Erdos1162
end M183

section M234
namespace Erdos1162.ElementaryEightModule

def HeadCertificate.isHigh {n : ℕ} : HeadCertificate n → Bool
  | .low _ => false
  | .high _ _ => true

theorem regularHeadTag : ∀ i : Fin 47,
    (regularHeads i).isHigh = decide (i = 27 ∨ i = 45) := by
  decide +kernel

theorem head_three_rows (B : Submodule K V) (hB : Stable B)
    (hhead : Nat.card B = 8*Nat.card (augmentation B)) :
    ∃ i : Fin 47, (i = 27 ∨ i = 45) ∧ ∀ v, maskHas (regularRows i).mask v ↔ decode v ∈ B := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  have hc := regularHeads_checked i
  cases he : regularHeads i with
  | low gs =>
    rw [he] at hc
    exact ((Nat.ne_of_lt (lowHeadCheck_sound (regularRows i) gs hc hi)) hhead).elim
  | high annihilators ps =>
    have h := regularHeadTag i
    rw [he,HeadCertificate.isHigh] at h
    exact ⟨i, of_decide_eq_true h.symm, hi⟩

theorem regular_saturation {B E : Submodule (ZMod 2) (BitVec 3 → ZMod 2)}
    (hB : Stable B) (hE : Stable E) (hBE : B ≤ E)
    (hhead : Nat.card B = 8*Nat.card (augmentation B))
    (D : Set (BitVec 3)) (hD : 4 ≤ Nat.card D)
    (haug : ∀ g ∈ D, ∀ v ∈ E, (fun i => v (g ^^^ i) + v i) ∈ augmentation B) : B = E := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  obtain ⟨j,hj⟩ := regular_submodule_row E hE
  exact saturation_of_checked_heads regularCertifiedRows i j (regularHeads i) (regularHeads_checked i)
    hBE hhead hi hj D hD haug

end Erdos1162.ElementaryEightModule
end M234

section M296
namespace Erdos1162.CyclicBlockCoordinates

open Equiv

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

section Quotient

variable (N : Subgroup U) [N.Normal]

noncomputable def blockSectionMap : F.blockPerm.range →* U ⧸ (F.blockKernel ⊔ N) :=
  (QuotientGroup.map F.blockKernel (F.blockKernel ⊔ N) (MonoidHom.id U)
    (by simpa only [Subgroup.comap_id] using (show F.blockKernel ≤ F.blockKernel ⊔ N from le_sup_left))).comp
    (QuotientGroup.quotientKerEquivRange F.blockPerm).symm.toMonoidHom

theorem blockSectionMap_rangeRestrict (u : U) :
    F.blockSectionMap N (F.blockPerm.rangeRestrict u) =
      QuotientGroup.mk' (F.blockKernel ⊔ N) u := by
  have he : (QuotientGroup.quotientKerEquivRange F.blockPerm).symm
      (F.blockPerm.rangeRestrict u) = QuotientGroup.mk' F.blockKernel u := by
    apply (QuotientGroup.quotientKerEquivRange F.blockPerm).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  unfold blockSectionMap
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he]
  rfl

theorem blockSectionMap_surjective : Function.Surjective (F.blockSectionMap N) := by
  intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (F.blockKernel ⊔ N) x
  exact ⟨F.blockPerm.rangeRestrict u, F.blockSectionMap_rangeRestrict N u⟩

theorem index_eq_relIndex_blockKernel_mul :
    N.index = (N ⊓ F.blockKernel).relIndex F.blockKernel * (F.blockKernel ⊔ N).index := by
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right]
  exact (Subgroup.relIndex_mul_index le_sup_right).symm

end Quotient

private theorem displacement_apply_blockPerm_of_commute (u : U) (k : F.blockKernel)
    (h : Commute u k.val) (i : I) :
    F.displacement k.val (F.blockPerm u i) = F.displacement k.val i := by
  have hc : u * k.val * u⁻¹ = k.val := by rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]
  simpa only [hc, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using
    F.displacement_conj u k.property (F.blockPerm u i)

private theorem eq_of_displacement_eq {k l : F.blockKernel}
    (h : F.displacement k.val = F.displacement l.val) : k = l :=
  F.displacementVector_injective (congrArg Multiplicative.ofAdd h)

theorem card_center_le_two_of_le_blockKernel [MulAction.IsPretransitive F.blockPerm.range I]
    (hZ : Subgroup.center U ≤ F.blockKernel) : Nat.card (Subgroup.center U) ≤ 2 := by
  classical
  by_cases hI : Nonempty I
  · let i := Classical.choice hI
    let f (z : Subgroup.center U) := F.displacement z.val i
    have hf : Function.Injective f := by
      intro z w he
      apply Subtype.ext
      apply congrArg Subtype.val (F.eq_of_displacement_eq (k := ⟨z.val, hZ z.property⟩)
        (l := ⟨w.val, hZ w.property⟩) ?_)
      funext j
      obtain ⟨p, hp⟩ := MulAction.exists_smul_eq F.blockPerm.range i j
      obtain ⟨u, hu⟩ := p.property
      have hui : F.blockPerm u i = j := by
        rw [hu]
        exact hp
      rw [← hui, F.displacement_apply_blockPerm_of_commute u ⟨z.val, hZ z.property⟩
        (Subgroup.mem_center_iff.mp z.property u) i,
        F.displacement_apply_blockPerm_of_commute u ⟨w.val, hZ w.property⟩
        (Subgroup.mem_center_iff.mp w.property u) i]
      exact he
    simpa using Nat.card_le_card_of_injective f hf
  · let f : Subgroup.center U → ZMod 2 := fun _ => 0
    have hf : Function.Injective f := by
      intro z w _
      apply Subtype.ext
      apply congrArg Subtype.val (F.eq_of_displacement_eq (k := ⟨z.val, hZ z.property⟩)
        (l := ⟨w.val, hZ w.property⟩) ?_)
      funext j
      exact (hI ⟨j⟩).elim
    simpa using Nat.card_le_card_of_injective f hf

section EightBlocks

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) (N : Subgroup U) [N.Normal]

private def commutatorOnKernel (u : U) : F.blockKernel →* F.blockKernel where
  toFun k := MulAut.conjNormal u k * k⁻¹
  map_one' := by simp
  map_mul' k l := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

omit [Finite X] in
private theorem card_ker_commutatorOnKernel_le_four (u : U) (i j : Fin 8)
    (horbits : ∀ x : Fin 8, ∃ n : Fin 4,
      (F.blockPerm u ^ n.val) i = x ∨ (F.blockPerm u ^ n.val) j = x) :
    Nat.card (F.commutatorOnKernel u).ker ≤ 4 := by
  let f (k : (F.commutatorOnKernel u).ker) : ZMod 2 × ZMod 2 :=
    (F.displacement k.val.val i, F.displacement k.val.val j)
  have hf : Function.Injective f := by
    intro k l h
    apply Subtype.ext
    apply F.eq_of_displacement_eq
    have fixed (a : (F.commutatorOnKernel u).ker) (n : ℕ) (y : Fin 8) :
        F.displacement a.val.val ((F.blockPerm u ^ n) y) = F.displacement a.val.val y := by
      have hzero : MulAut.conjNormal u a.val * a.val⁻¹ = 1 := a.property
      have hc : u * a.val.val * u⁻¹ = a.val.val :=
        congrArg Subtype.val (mul_inv_eq_one.mp hzero)
      have hcomm : Commute u a.val.val := by
        change u * a.val.val = a.val.val * u
        calc
          _ = (u * a.val.val * u⁻¹) * u := by group
          _ = _ := by rw [hc]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, F.displacement_apply_blockPerm_of_commute u a.val hcomm, ih]
    funext x
    obtain ⟨n, hn⟩ := horbits x
    rcases hn with hxi | hxj
    · rw [← hxi, fixed k, fixed l]
      exact congrArg Prod.fst h
    · rw [← hxj, fixed k, fixed l]
      exact congrArg (fun z : ZMod 2 × ZMod 2 => z.2) h
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hf

private theorem card_center_map_blockKernel_le_four (hU : IsPGroup 2 U)
    [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]
    (hnon : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1) :
    let q := ((QuotientGroup.mk' N)).comp ((F.blockKernel)).subtype
    Nat.card ((((Subgroup.center (U ⧸ N))).comap q).map q) ≤ 4 := by
  intro q
  let S := ((Subgroup.center (U ⧸ N))).comap q
  let A := q.ker
  have hAS : A ≤ S := by
    intro k hk
    change q k ∈ (Subgroup.center (U ⧸ N))
    rw [MonoidHom.mem_ker.mp hk]
    exact ((Subgroup.center (U ⧸ N))).one_mem
  have hP := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨u, hu⟩ := hnon
  have htop : ∃ g : F.blockPerm.range, g * g ≠ 1 :=
    ⟨F.blockPerm.rangeRestrict u, fun h => hu (congrArg Subtype.val h)⟩
  obtain ⟨g, _, i, j, hij⟩ := TreeSylowEight.exists_two_four_cycles _ hP htop
  obtain ⟨v, hv⟩ := g.property
  let c := F.commutatorOnKernel v
  have hc : Nat.card c.ker ≤ 4 := by
    apply F.card_ker_commutatorOnKernel_le_four v i j
    rwa [hv]
  let cS := c.comp S.subtype
  have hS : Nat.card S ≤ 4 * Nat.card A := by
    rw [← Subgroup.card_ker_mul_card_range cS]
    apply Nat.mul_le_mul
    · exact Nat.card_le_card_of_injective (fun k : cS.ker => (⟨k.val.val, k.property⟩ : c.ker))
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : c.ker => x.val) h))) |>.trans hc
    · apply Subgroup.card_le_of_le
      rintro _ ⟨k, rfl⟩
      change (QuotientGroup.mk' N) ((MulAut.conjNormal v k.val * k.val⁻¹).val) = 1
      have hk : (QuotientGroup.mk' N) k.val.val ∈ (Subgroup.center (U ⧸ N)) := k.property
      change (QuotientGroup.mk' N) (v * k.val.val * v⁻¹ * k.val.val⁻¹) = 1
      simp only [map_mul, map_inv, Subgroup.mem_center_iff.mp hk ((QuotientGroup.mk' N) v)]
      group
  have hcard := Subgroup.card_ker_mul_card_range (q.comp S.subtype)
  have hker : Nat.card (q.comp S.subtype).ker = Nat.card A :=
    Nat.card_congr
      { toFun := fun k => ⟨k.val.val, k.property⟩
        invFun := fun k => ⟨⟨k.val, hAS k.property⟩, k.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrange : (q.comp S.subtype).range = S.map q := by
    ext x
    exact ⟨fun ⟨k, hk⟩ => ⟨k.val, k.property, hk⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  rw [hker, hrange] at hcard
  rw [← hcard, mul_comm (Nat.card A)] at hS
  exact Nat.le_of_mul_le_mul_right hS Nat.card_pos

theorem card_center_quotient_le_four_mul_card_center_blockSection (hU : IsPGroup 2 U)
    [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]
    (hnon : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 4 * Nat.card (Subgroup.center (U ⧸ ((F.blockKernel) ⊔ N))) := by
  let q := ((QuotientGroup.mk' N)).comp ((F.blockKernel)).subtype
  let S := (((Subgroup.center (U ⧸ N))).comap q).map q
  have hle : N ≤ ((F.blockKernel) ⊔ N).comap (MonoidHom.id U) := by
    simpa only [Subgroup.comap_id] using (show N ≤ (F.blockKernel) ⊔ N from le_sup_right)
  let p := QuotientGroup.map N ((F.blockKernel) ⊔ N) (MonoidHom.id U) hle
  have hp : Function.Surjective p := QuotientGroup.map_surjective_of_surjective N ((F.blockKernel) ⊔ N)
    (MonoidHom.id U) (QuotientGroup.mk'_surjective ((F.blockKernel) ⊔ N)) hle
  have hpZ : ((Subgroup.center (U ⧸ N))).map p ≤ Subgroup.center (U ⧸ ((F.blockKernel) ⊔ N)) := Subgroup.map_center_le_center hp
  let z := p.comp ((Subgroup.center (U ⧸ N))).subtype
  have hker : Nat.card z.ker ≤ Nat.card S := by
    let f (a : z.ker) : S := ⟨a.val.val, by
      obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective N a.val.val
      have hq : p ((QuotientGroup.mk' N) u) = 1 := hu ▸ a.property
      have hmem : u ∈ (F.blockKernel) ⊔ N := (QuotientGroup.eq_one_iff u).mp hq
      obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
      have hn1 : (QuotientGroup.mk' N) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      have he : (QuotientGroup.mk' N) k = a.val.val := by
        rwa [map_mul, hn1, mul_one] at hu
      have hcent : q ⟨k, hk⟩ ∈ (Subgroup.center (U ⧸ N)) := by
        change (QuotientGroup.mk' N) k ∈ (Subgroup.center (U ⧸ N))
        rw [he]
        exact a.val.property
      exact ⟨⟨k, hk⟩, hcent, he⟩⟩
    exact Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : S => x.val) he)))
  have hzr : z.range ≤ Subgroup.center (U ⧸ ((F.blockKernel) ⊔ N)) := by
    rintro _ ⟨x, rfl⟩
    exact hpZ ⟨x.val, x.property, rfl⟩
  rw [← Subgroup.card_ker_mul_card_range z]
  exact Nat.mul_le_mul (hker.trans (F.card_center_map_blockKernel_le_four N hU hnon))
    (Subgroup.card_le_of_le hzr)

theorem card_center_quotient_le_four_of_preimage_le_blockKernel (hU : IsPGroup 2 U)
    [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]
    (hnon : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1)
    (hZ : ((Subgroup.center (U ⧸ N))).comap (QuotientGroup.mk' N) ≤ (F.blockKernel)) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 4 := by
  let q := ((QuotientGroup.mk' N)).comp ((F.blockKernel)).subtype
  have he : (Subgroup.center (U ⧸ N)) = (((Subgroup.center (U ⧸ N))).comap q).map q := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact ⟨⟨u, hZ hx⟩, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  rw [he]
  exact F.card_center_map_blockKernel_le_four N hU hnon

end EightBlocks

end Erdos1162.CyclicBlockCoordinates
end M296
