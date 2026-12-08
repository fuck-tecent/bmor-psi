import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P48
import Conjectures.Erdos.P1162.P49
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M131
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

open scoped Pointwise

theorem original_minimal_block_order_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) {q : ℕ}
    (hC : Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^q) (hgap : 8*q+2 ≤ Nat.card B)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let v := Nat.card (blockSystem U B)
  let k := v*q
  let Q := inducedGroup U (blockSystem U B)
  let π : U →* Q := toInducedGroup U (blockSystem U B)
  have hπ : Function.Surjective π := toInducedGroup_surjective
  let ρ := hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let a (g : π.ker) : (blockSystem U B) → (inducedGroup (stabilizer U B) B) := (ρ g.val).left
  have ha : Function.Injective a := by
    intro g h he
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext he
    exact (show (ρ g.val).right = 1 from g.property).trans
      (show (ρ h.val).right = 1 from h.property).symm
  have hK : Nat.card π.ker ≤ 2^k := by
    apply (Nat.card_le_card_of_injective a ha).trans
    rw [Nat.card_fun]
    change Nat.card (inducedGroup (stabilizer U B) B) ^ v ≤ 2^(v*q)
    rw [Nat.mul_comm v q,pow_mul]
    exact Nat.pow_le_pow_left hC v
  let e : (blockSystem U B) ≃ Fin v := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin v) := e.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  let C := f.range
  let D : ℝ := 2^(k*(2*k+Group.rank Q):ℕ)
  have hv : 2 ≤ v := hB.two_le_card_blockSystem
  have hprod : Nat.card B*v = w := by simpa only [v,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hwlow : (8*q+2)*v ≤ w := hprod ▸ Nat.mul_le_mul_right v hgap
  have hw : 0 < w := by
    have hh := Nat.mul_le_mul (show 2 ≤ 8*q+2 by omega) hv
    exact (by decide : 0 < 2*2).trans_le (hh.trans hwlow)
  have hwlowR : ((8:ℝ)*q+2)*v ≤ w := by exact_mod_cast hwlow
  have hwR : (w:ℝ) ≤ 2*((w/2:ℕ):ℝ)+1 := by exact_mod_cast (show w ≤ 2*(w/2)+1 by omega)
  have hvR : (2:ℝ) ≤ v := by exact_mod_cast hv
  have hmargin : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-(k:ℝ)-(v:ℝ)/8 := by
    dsimp only [k]
    push_cast
    nlinarith only [hwlowR,hwR,hvR]
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*((b+1:ℕ):ℝ)^0*(2:ℝ)^((k:ℝ)*b)*Nat.card (OrbitQuotientMap J C) := by
    have h := orbitQuotientMap_le_kernel_order J π hπ hK
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf),
      show k*(b+2*k+Group.rank Q) = k*(2*k+Group.rank Q)+k*b by ring,pow_add] at h
    simpa only [D,pow_zero,mul_one,← Nat.cast_mul,Real.rpow_natCast] using
      (show (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (2:ℝ)^(k*(2*k+Group.rank Q))*(2:ℝ)^(k*b:ℕ)*Nat.card (OrbitQuotientMap J C) by
        exact_mod_cast h)
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v 0 U C D (k:ℝ)
    (by positivity) (by linarith) (Eventually.of_forall hweight) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence hw U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

private theorem higher_even_affine_order_margin (d : ℕ) (hd : 7 ≤ d) :
    20*(d*(d+1))+18 ≤ 9*2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hm : 2*d ≤ d*d := Nat.mul_le_mul_right d (by omega)
    calc
      20*((d+1)*(d+1+1))+18 ≤ 2*(20*(d*(d+1))+18) := by nlinarith only [hd,hm]
      _ ≤ 2*(9*2^d) := Nat.mul_le_mul_left 2 ih
      _ = 9*2^(d+1) := by rw [pow_succ]; ring

theorem large_even_affine_original_minimal_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (hsize : 128 ≤ Nat.card B) (heven : Even (Nat.card B))
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  obtain ⟨d,hd,hC⟩ := card_le_of_preprimitive_elementary_normal hB.isPreprimitive_inducedGroup
    (⟨x,hB.mem⟩ : B) N hN hp hpow
  have hp2 : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp
    (hd ▸ (even_iff_two_dvd.mp heven))
  subst p
  have hdim : 7 ≤ d := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ 6 by omega)
    rw [hd] at hsize
    norm_num at hpow
    omega
  let v := Nat.card (blockSystem U B)
  let q := d*(d+1)
  let η := (v:ℝ)/2*affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B))
  obtain ⟨L,C,k,hCnonneg,hweight⟩ := original_block_weighted_top_comparison U hB
  have hbudget : affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B)) ≤ (5/9:ℝ)*q :=
    affineWreathOrderBudget_le_of_le_two_pow Nat.card_pos.ne' hC
  have hη : η ≤ (v:ℝ)/2*((5/9:ℝ)*q) := mul_le_mul_of_nonneg_left hbudget (by positivity)
  have hv : (2:ℝ) ≤ v := by exact_mod_cast hB.two_le_card_blockSystem
  have hnum : (20:ℝ)*q+18 ≤ 9*(2:ℝ)^d := by
    exact_mod_cast higher_even_affine_order_margin d hdim
  have hprod : Nat.card B*v = w := by simpa only [v,Nat.card_fin] using hB.card_mul_card_blockSystem
  have hwe : Even w := hprod ▸ heven.mul_right v
  have hwHalf : 2*(w/2) = w := by obtain ⟨a,ha⟩ := hwe; omega
  have hw : (2:ℝ)*((w/2:ℕ):ℝ) = (2:ℝ)^d*v := by
    exact_mod_cast (hwHalf.trans (hprod.symm.trans (congrArg (fun r => r*v) hd)))
  have hscaled := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg (α := ℝ) v)
  have hmargin : (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8 := by
    nlinarith only [hscaled,hη,hv,hw]
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v k U L C η hCnonneg
    (by linarith) (Eventually.of_forall hweight) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

def HasLargeEvenAffineMinimalBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (_hB : IsMinimalBlock U x B) (N : Subgroup (inducedGroup (stabilizer U B) B)),
      128 ≤ Nat.card B ∧ Even (Nat.card B) ∧ N.Normal ∧ N ≠ ⊥ ∧
      IsMulCommutative N ∧ (∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)

def HasBoundedLargeEvenAffineMinimalBlockAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasLargeEvenAffineMinimalBlockAction U ∧ ∃ u, InducesLocalAction H u U

private theorem fixed_large_even_affine_minimal_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasLargeEvenAffineMinimalBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  obtain ⟨h,x,B,hB,N,hsize,heven,hN,hne,hcomm,hmin⟩ := hU
  let := h
  let := hN
  let := hcomm
  exact large_even_affine_original_minimal_block_forward_row U hB hsize heven N hne hmin hcoarse

theorem bounded_large_even_affine_minimal_block_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedLargeEvenAffineMinimalBlockAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasLargeEvenAffineMinimalBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => fixed_large_even_affine_minimal_block_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedLargeEvenAffineMinimalBlockAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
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
end M131

section M203
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

theorem unitAxisEnvelope {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hK : Stable finBlock K) (hA : Stable finBlock A) (hAK : A ≤ K) :
    ((K = ⊤ ∧ ∃ a : Fin 15, (a = 0 ∨ a = 1) ∧
      ∀ v : BitVec 8, vector v ∈ A ↔ inMask (moduleMask a) v = true) ∨
      ∃ d z : ℕ, Nat.card K ≤ Nat.card A * 2^d ∧
        Nat.card {v // fixedAxis K A v} * Nat.card {g // centralTopAxis K A g} ≤
          Nat.card A * 2^z ∧ d + z ≤ 8 ∧ z ≤ 4) ∧
    (∃ d z : ℕ, Nat.card K ≤ 2 * Nat.card A * 2^d ∧
      (Nat.card {v // fixedAxis K A v} * Nat.card {g // topAxis K A g} ≤
          2 * Nat.card A * 2^z ∨ 4 * Nat.card K ≤ Nat.card A * 2^z) ∧
      d + z ≤ 8 ∧ z ≤ 4) := by
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨a,ha⟩ := exists_moduleMask A hA
  have hks : Nat.card K = axisCodeCount k := card_of_codedSpan K (moduleBasis k)
    (axis_codedSpan_nodup k).1 (fun v => (hk v).trans (inMask_span _ _))
  have has : Nat.card A = axisCodeCount a := card_of_codedSpan A (moduleBasis a)
    (axis_codedSpan_nodup a).1 (fun v => (ha v).trans (inMask_span _ _))
  obtain ⟨hker,hnonker⟩ := unitAxisCheck k a (mask_join_of_subspace_le ha hk hAK)
  constructor
  · rcases hker with ⟨rfl,hsmall⟩ | ⟨hd,hz,hcost,hz4⟩
    · left
      refine ⟨?_,a,hsmall,ha⟩
      apply top_unique
      intro v _
      obtain ⟨w,rfl⟩ := vector_surjective v
      exact (hk w).mpr (fullMask_fourteen w)
    · right
      rw [hks,has]
      exact ⟨_,_,hd,(Nat.mul_le_mul (fixed_axis_le hk ha) (central_axis_le hk ha)).trans hz,
        hcost,hz4⟩
  · obtain ⟨hd,hz,hcost,hz4⟩ := hnonker
    rw [hks,has]
    refine ⟨_,_,hd,?_,hcost,hz4⟩
    rcases hz with hc | hc
    · exact Or.inl ((Nat.mul_le_mul (fixed_axis_le hk ha) (top_axis_le hk ha)).trans hc)
    · exact Or.inr hc

end Erdos1162.ExtraspecialBinaryModule
end M203

section M246
open scoped commutatorElement

namespace Erdos1162.BinaryHighTop

open TreeSylowEight

private def p246_witnesses (m : Mask) (i : Fin 8) : Element × Element :=
  let p : Fin 128 × Fin 128 :=
    if m = 260215927645423530883757052741940396995 then
      ![(0,0),(6,8),(1,8),(7,9),(7,8),(1,14),(6,9),(1,24)] i
    else ![(0,0),(1,2),(2,40),(3,41),(3,40),(2,41),(1,24),(1,26)] i
  (⟨p.1⟩,⟨p.2⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem derivedMask_check {m : Mask} {k : Fin 15} (h : RankFivePair m k) :
    (maskRow m).card = 64 ∧ (maskRow (derivedMask m)).card = 8 ∧
      (∀ i, maskHas m (p246_witnesses m i).1 ∧ maskHas m (p246_witnesses m i).2) ∧
      (∀ x : Element, maskHas (derivedMask m) x → ∃ i, ⁅(p246_witnesses m i).1,(p246_witnesses m i).2⁆ = x) := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel

private theorem p246_card_members (G : Subgroup Element) :
    (IndexTwoCensus.members G).card = Nat.card G := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members G)
    (fun _ => IndexTwoCensus.mem_members)).symm

private theorem derivedMask_subset {G : Subgroup Element} {m : Mask} {k : Fin 15}
    (hm : IndexTwoCensus.members G = maskRow m) (hpair : RankFivePair m k) :
    maskRow (derivedMask m) ⊆ IndexTwoCensus.members ((commutator G).map G.subtype) := by
  intro x hx
  have hd := derivedMask_check hpair
  obtain ⟨i,hi⟩ := hd.2.2.2 x (mem_maskRow.mp hx)
  have hmem (y : Element) (hy : maskHas m y) : y ∈ G :=
    IndexTwoCensus.mem_members.mp (hm.symm ▸ mem_maskRow.mpr hy)
  let a : G := ⟨(p246_witnesses m i).1,hmem _ (hd.2.2.1 i).1⟩
  let b : G := ⟨(p246_witnesses m i).2,hmem _ (hd.2.2.1 i).2⟩
  have hc : ⁅a,b⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  apply IndexTwoCensus.mem_members.mpr
  refine ⟨⁅a,b⁆,hc,?_⟩
  change G.subtype ⁅a,b⁆ = x
  rw [map_commutatorElement]
  exact hi

private theorem relativeDenominator_top_eq_commutator {G : Type} [Group G]
    (habel : ∀ a : Group.Abelianization G, a^2 = 1) :
    relativeBurnsideDenominator (⊤ : Subgroup G) = commutator G := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨u,n⟩,rfl⟩ | ⟨n,rfl⟩)
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) n.property
    · rw [← Group.Abelianization.ker_of]
      apply MonoidHom.mem_ker.mpr
      rw [map_pow,habel]
  · rw [commutator_eq_normalClosure]
    apply Subgroup.normalClosure_mono
    rintro _ ⟨u,v,rfl⟩
    exact Or.inl ⟨⟨u,⟨v,Subgroup.mem_top v⟩⟩,rfl⟩

end Erdos1162.BinaryHighTop

namespace Erdos1162.CyclicBlockCoordinates

open Equiv TreeSylowEight BinaryHighTop

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

omit [Finite X] in
private theorem relativeDenominator_ker_le_commutator :
    relativeBurnsideDenominator F.blockKernel ≤ commutator U := by
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨u,k⟩,rfl⟩ | ⟨k,rfl⟩)
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top k.val)
  · change k.val^2 ∈ commutator U
    have he : k.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
    rw [he]
    exact (commutator U).one_mem

theorem high_top_derived_profile
    (hU : IsPGroup 2 U) {G : Subgroup Element} {m : Mask} {k : Fin 15}
    (htop : F.blockPerm.range = G.map elementPermutation)
    (hm : IndexTwoCensus.members G = maskRow m) (hpair : RankFivePair m k)
    (hrank : Group.rank U = 5) (habel : ∀ a : Group.Abelianization U, a^2 = 1)
    (hK : normalGenerationNumber F.blockKernel = 2) :
    Nat.card F.blockPerm.range = 64 ∧ Nat.card (commutator F.blockPerm.range) = 8 ∧
      Nat.card (commutator U) = 2 * Nat.card F.blockKernel ∧
      relativeBurnsideDenominator F.blockKernel = F.blockKernel ⊓ commutator U ∧
      IndexTwoCensus.members (((commutator F.blockPerm.range).map F.blockPerm.range.subtype).comap
        elementPermutation) = maskRow (derivedMask m) := by
  let f := F.blockPerm.rangeRestrict
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let I := K ⊓ commutator U
  let T := commutator F.blockPerm.range
  let CG := (commutator G).map G.subtype
  have hf := F.blockPerm.rangeRestrict_surjective
  have hk : f.ker = K := MonoidHom.ker_rangeRestrict _
  have hd := derivedMask_check hpair
  have htopCard : Nat.card F.blockPerm.range = 64 := by
    let e := Subgroup.equivMapOfInjective G elementPermutation elementPermutation_injective
    rw [htop,← Nat.card_congr e.toEquiv,← p246_card_members G,hm,hd.1]
  have hTopMap : T.map F.blockPerm.range.subtype = CG.map elementPermutation := by
    change (commutator F.blockPerm.range).map F.blockPerm.range.subtype =
      ((commutator G).map G.subtype).map elementPermutation
    rw [Subgroup.map_subtype_commutator,Subgroup.map_subtype_commutator,htop,Subgroup.map_commutator]
  have hTopDerivedCard : Nat.card T = Nat.card CG := by
    let eT := Subgroup.equivMapOfInjective T F.blockPerm.range.subtype Subtype.val_injective
    let eG := Subgroup.equivMapOfInjective CG elementPermutation elementPermutation_injective
    rw [Nat.card_congr eT.toEquiv,Nat.card_congr eG.toEquiv,hTopMap]
  have hTopDerivedLower : 8 ≤ Nat.card T := by
    rw [hTopDerivedCard,← p246_card_members CG,← hd.2.1]
    exact Finset.card_le_card (derivedMask_subset hm hpair)
  let : Group.IsNilpotent U := hU.isNilpotent
  have hUIndex := relativeBurnside_relIndex_eq_pow_normalGen hU (⊤ : Subgroup U)
  rw [Subgroup.relIndex_top_right,relativeDenominator_top_eq_commutator habel,
    normalGenerationNumber_top_eq_rank,hrank] at hUIndex
  have hUCard := Subgroup.card_ker_mul_card_of_surjective hf
  rw [hk,htopCard] at hUCard
  have hDerivedU := (commutator U).index_mul_card
  rw [hUIndex,← hUCard] at hDerivedU
  have hDerivedUCard : Nat.card (commutator U) = 2 * Nat.card K := by omega
  have hDleK : D ≤ K := relativeBurnsideDenominator_le _
  have hDleI : D ≤ I := le_inf hDleK (F.relativeDenominator_ker_le_commutator)
  have hDCard := D.relIndex_mul_card (K := K)
  have hDIndex : D.relIndex K = 4 := by
    change (relativeBurnsideDenominator F.blockKernel).relIndex F.blockKernel = 4
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hK]
    decide +kernel
  rw [hDIndex,inf_eq_left.mpr hDleK] at hDCard
  have hDerivedProd := f.ker.relIndex_mul_card (K := commutator U)
  rw [Subgroup.relIndex_ker,map_commutator_of_surjective hf,hk,hDerivedUCard] at hDerivedProd
  change Nat.card T * Nat.card I = 2 * Nat.card K at hDerivedProd
  have hDpositive : 0 < Nat.card D := Nat.card_pos
  have hTopDerivedUpper : Nat.card T ≤ 8 := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card D) _ hDpositive
    calc
      Nat.card T * Nat.card D ≤ Nat.card T * Nat.card I :=
        Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hDleI)
      _ = 2 * Nat.card K := hDerivedProd
      _ = 8 * Nat.card D := by omega
  have hTCard : Nat.card T = 8 := le_antisymm hTopDerivedUpper hTopDerivedLower
  rw [hTCard,← hDCard] at hDerivedProd
  have hD : D = I := Subgroup.eq_of_le_of_card_ge hDleI (by omega)
  refine ⟨htopCard,hTCard,hDerivedUCard,hD,?_⟩
  change IndexTwoCensus.members ((T.map F.blockPerm.range.subtype).comap elementPermutation) = _
  rw [hTopMap,Subgroup.comap_map_eq_self_of_injective elementPermutation_injective]
  apply (Finset.eq_of_subset_of_card_le (derivedMask_subset hm hpair) ?_).symm
  rw [p246_card_members CG,← hTopDerivedCard,hTCard,hd.2.1]

end Erdos1162.CyclicBlockCoordinates
end M246

section M282
open Equiv MulAction

namespace Erdos1162

private theorem exists_numbered_proper_normal {X : Type*} [Finite X] {n : ℕ}
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = n) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    ∃ V : Subgroup (Perm (Fin n)), IsPGroup 2 V ∧ IsPretransitive V (Fin n) ∧
      ∃ M : Subgroup V, M.Normal ∧ M ≠ ⊤ ∧
        normalGenerationNumber M = normalGenerationNumber N ∧ Group.rank V = Group.rank U := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let M := N.map φ.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hMproper : M ≠ ⊤ := by
    intro he
    exact hN (φ.mapSubgroup.injective (he.trans (Subgroup.map_equiv_top φ).symm))
  exact ⟨_, hU.of_equiv φ, isPretransitive_numberedGroup_iff.mpr htrans, M, hM, hMproper,
    normalGenerationNumber_map_equiv φ N, (Group.rank_congr φ).symm⟩

private theorem normalGenerationNumber_le_five_of_card_eq_sixteen_numbered {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 5 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) htrans hU (Fin 8) (by simp [hX])
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
  by_cases hfull : P = ⊤
  · have hsave := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    have htop := normalGenerationNumber_le_card_div_four_add_two hU htrans (⊤ : Subgroup U)
    rw [hX] at htop
    omega
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · have hker : normalGenerationNumber (N ⊓ f.ker) ≤ Nat.choose 3 (3 / 2) := by
      rw [MonoidHom.ker_rangeRestrict]
      exact C.normalGen_le_choose_half_of_le_ker hU 3 (by simp) _ inf_le_right
    have hcard : Nat.card C.blockPerm.range = 2 ^ 3 := by
      rw [C.card_top_range_of_elementary 0 hsq, Nat.card_fin]
      decide +kernel
    have himage := normalGen_proper_le_log_of_card P hfull (by decide +kernel) hcard
    have hbound := normalGenerationNumber_le_add_of_le f C.blockPerm.rangeRestrict_surjective
      N hker himage
    have hc : Nat.choose 3 (3 / 2) = 3 := by decide +kernel
    omega
  · have himage := (degreeEight_normalGen_le_three_or_conj_finBlock _ hB P).resolve_right
      (fun h => hfull h.1)
    have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC (not_forall.mp hsq) N
    rw [Nat.card_fin] at hbound
    change normalGenerationNumber N ≤ 8 / 4 + normalGenerationNumber P at hbound
    omega

theorem normalGenerationNumber_le_five_of_card_eq_sixteen {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 5 := by
  obtain ⟨V, hV, ht, M, hM, hMproper, hd, _⟩ := exists_numbered_proper_normal hU htrans hX N hN
  let : M.Normal := hM
  rw [← hd]
  exact normalGenerationNumber_le_five_of_card_eq_sixteen_numbered hV ht (Nat.card_fin 16) M hMproper

private theorem normalGenerationNumber_le_nine_of_card_eq_thirtyTwo_numbered {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 32) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 9 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) htrans hU (Fin 16) (by simp [hX])
  let : IsPretransitive C.blockPerm.range (Fin 16) := hC
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
  by_cases hfull : P = ⊤
  · have hsave := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    have htop := normalGenerationNumber_le_card_div_four_add_two hU htrans (⊤ : Subgroup U)
    rw [hX] at htop
    omega
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · have hker : normalGenerationNumber (N ⊓ f.ker) ≤ Nat.choose 4 (4 / 2) := by
      rw [MonoidHom.ker_rangeRestrict]
      exact C.normalGen_le_choose_half_of_le_ker hU 4 (by simp) _ inf_le_right
    have hcard : Nat.card C.blockPerm.range = 2 ^ 4 := by
      rw [C.card_top_range_of_elementary 0 hsq, Nat.card_fin]
      decide +kernel
    have himage := normalGen_proper_le_log_of_card P hfull (by decide +kernel) hcard
    have hbound := normalGenerationNumber_le_add_of_le f C.blockPerm.rangeRestrict_surjective
      N hker himage
    have hc : Nat.choose 4 (4 / 2) = 6 := by decide +kernel
    omega
  · have himage := normalGenerationNumber_le_five_of_card_eq_sixteen hB hC (by simp) P hfull
    have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC (not_forall.mp hsq) N
    rw [Nat.card_fin] at hbound
    change normalGenerationNumber N ≤ 16 / 4 + normalGenerationNumber P at hbound
    omega

theorem normalGenerationNumber_le_nine_of_card_eq_thirtyTwo {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 32) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 9 := by
  obtain ⟨V, hV, ht, M, hM, hMproper, hd, _⟩ := exists_numbered_proper_normal hU htrans hX N hN
  let : M.Normal := hM
  rw [← hd]
  exact normalGenerationNumber_le_nine_of_card_eq_thirtyTwo_numbered hV ht (Nat.card_fin 32) M hMproper

private theorem six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen_numbered
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (hU : IsPGroup 2 U) (htrans : IsPretransitive U X) (hX : Nat.card X = 16)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    6 ≤ Group.rank U := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) htrans hU (Fin 8) (by simp [hX])
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · exact C.six_le_rank_of_elementary_top_of_proper_rank_five hU hsq N hN hfive
  by_cases he : ∃ p : Perm (Fin 8),
      C.blockPerm.range.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock
  · obtain ⟨p, hp⟩ := he
    have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
      ext q i
      rfl
    have htop : (C.reindex p).blockPerm.range = ExtraspecialBlock.finBlock := by
      rwa [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
    let : IsPretransitive (C.reindex p).blockPerm.range (Fin 8) :=
      (C.isPretransitive_reindex_iff p).mpr hC
    exact (C.reindex p).six_le_rank_of_extraspecial_top_of_proper_rank_five hU htop N hN hfive
  · by_contra! hrank
    have h := C.proper_normalGen_le_four_of_nonexceptional_top hU hsq he (by omega) N hN
    omega

theorem six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
    {X : Type*} [Finite X] {U : Subgroup (Perm X)}
    (hU : IsPGroup 2 U) (htrans : IsPretransitive U X) (hX : Nat.card X = 16)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    6 ≤ Group.rank U := by
  obtain ⟨V, hV, ht, M, hM, hMproper, hd, hr⟩ := exists_numbered_proper_normal hU htrans hX N hN
  let : M.Normal := hM
  rw [← hd] at hfive
  rw [← hr]
  exact six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen_numbered
    hV ht (Nat.card_fin 16) M hMproper hfive

namespace BinaryNormalF

theorem excessClassificationAtDegree_sixteen : ExcessClassificationAtDegree 16 := by
  refine excessProfile_of_proper_saving (q := 4) (Or.inl rfl) (by decide +kernel) ?_ ?_
  · intro U hU htrans N hN
    simpa only [Nat.card_fin] using normalGenerationNumber_le_card_div_four_add_two hU htrans N
  · intro U hU htrans N hN hproper hfive
    exact six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
      hU htrans (Nat.card_fin 16) N hproper hfive

end BinaryNormalF

end Erdos1162
end M282

section M288
open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162.BinaryHighTop

open TreeSylowEight ExtraspecialBinaryModule BinaryPermutationGeneration

private def properFMask : Mask := 260215927645423530883757052741940396995

private def bodyRow (a : Fin 15) : Fin 15 := if a = 0 then 9 else 13

private def costRow (a : Fin 15) : Fin 15 := if a = 0 then 8 else 9

private def fixedKernelCodes (a : Fin 15) : List (BitVec 8) :=
  (codedSpan (moduleBasis 13)).filter fun x => inMask (moduleMask a) (actWord 120 x ^^^ x)

private def actorWords (b a : Fin 15) : List (Fin 128) :=
  (topWords properFMask).filter (wordFixesAxisMod b a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem properF_check (a : Fin 15) (ha : a = 0 ∨ a = 1) :
    let b := bodyRow a
    let c := costRow a
    moduleMask b ||| moduleMask 13 = moduleMask 13 ∧
    moduleMask c ||| moduleMask 13 = moduleMask 13 ∧
    moduleMask a ||| moduleMask c = moduleMask c ∧
    ((topWords properFMask).all fun w => (moduleBasis c).all fun x =>
      inMask (moduleMask c) (actWord w x)) = true ∧
    ((List.finRange 256).all fun x => inMask (moduleMask c)
      (actWord 120 (BitVec.ofFin x) ^^^ BitVec.ofFin x)) = true ∧
    ((topWords properFMask).all fun w => (moduleBasis b).all fun x =>
      inMask (moduleMask c) (actWord w x ^^^ x)) = true ∧
    axisCodeCount c ≤ axisCodeCount a * 16 ∧
    (fixedKernelCodes a).length * (actorWords b a).length ≤ axisCodeCount a * 16 := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem even_kernel_check (x : Fin 256) :
    (∑ i : Fin 8, vector (BitVec.ofFin x) i) = 0 →
    inMask (moduleMask 13) (BitVec.ofFin x) = true := by
  revert x
  decide +kernel

private theorem mem_G_iff {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask) (w : Fin 128) :
    (⟨w⟩ : Element) ∈ G ↔ properFMask.getLsbD w.val = true := by
  rw [← IndexTwoCensus.mem_members, hm, mem_maskRow]
  rfl

private theorem word_mem_topWords {G : Subgroup Element} (hm : IndexTwoCensus.members G =
    maskRow properFMask) (w : Fin 128) (hw : (⟨w⟩ : Element) ∈ G) :
    w ∈ topWords properFMask :=
  List.mem_filter.mpr ⟨List.mem_finRange _, (mem_G_iff hm w).mp hw⟩

private def centralTop {G : Subgroup Element} (hm : IndexTwoCensus.members G = maskRow properFMask) :
    G.map elementPermutation :=
  ⟨elementPermutation ⟨120⟩, ⟨⟨120⟩, (mem_G_iff hm _).mpr (by decide +kernel), rfl⟩⟩

private theorem central_check (w : Fin 128) :
    properFMask.getLsbD w.val = true → product w 120 = product 120 w := by
  revert w
  decide +kernel

private theorem centralTop_mem_center {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask) :
    centralTop hm ∈ Subgroup.center (G.map elementPermutation) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨⟨w⟩, hw, hg⟩ := g.property
  apply Subtype.ext
  change g.val * elementPermutation ⟨120⟩ = elementPermutation ⟨120⟩ * g.val
  rw [← hg, ←map_mul, ←map_mul]
  exact congrArg (fun x : Fin 128 => elementPermutation ⟨x⟩) (central_check w ((mem_G_iff hm w).mp hw))

private theorem centralTop_mem_derived {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask) :
    centralTop hm ∈ commutator (G.map elementPermutation) := by
  let x : G.map elementPermutation := ⟨elementPermutation ⟨30⟩,
    ⟨⟨30⟩, (mem_G_iff hm _).mpr (by decide +kernel), rfl⟩⟩
  let y : G.map elementPermutation := ⟨elementPermutation ⟨48⟩,
    ⟨⟨48⟩, (mem_G_iff hm _).mpr (by decide +kernel), rfl⟩⟩
  have he : ⁅x,y⁆ = centralTop hm := by
    apply Subtype.ext
    change ⁅elementPermutation ⟨30⟩, elementPermutation ⟨48⟩⁆ = elementPermutation ⟨120⟩
    rw [← map_commutatorElement]
    exact congrArg elementPermutation
      (show ⁅(⟨30⟩ : Element), (⟨48⟩ : Element)⁆ = ⟨120⟩ by decide +kernel)
  rw [← he]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

private theorem vector_top_shift {G : Subgroup Element} {g : G.map elementPermutation}
    {w : Fin 128} (hg : g.val = elementPermutation ⟨w⟩) (v : BitVec 8) :
    vector (actWord w v) = shift g⁻¹ (vector v) := by
  funext i
  rw [vector_actWord, shift_apply, inv_inv]
  change vector v (action (word w) i) = vector v (g.val i)
  rw [hg, elementPermutation_apply, action_word_eq_bitAction]

private theorem vector_top_difference {G : Subgroup Element} {g : G.map elementPermutation}
    {w : Fin 128} (hg : g.val = elementPermutation ⟨w⟩) (v : BitVec 8) :
    vector (actWord w v ^^^ v) = shift g⁻¹ (vector v) + vector v := by
  rw [vector_xor, vector_top_shift hg]

private theorem p288_row_mem_iff (i : Fin 15) (v : BitVec 8) :
    vector v ∈ submoduleOfCodes (moduleBasis i) ↔ inMask (moduleMask i) v = true :=
  (mem_submoduleOfCodes _ v).trans (inMask_span v _).symm

private theorem p288_card_of_row {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 15}
    (ha : ∀ v, vector v ∈ M ↔ inMask (moduleMask a) v = true) :
    Nat.card M = axisCodeCount a :=
  card_of_codedSpan M (moduleBasis a) (axis_codedSpan_nodup a).1
    (fun v => (ha v).trans (inMask_span _ _))

private theorem card_fixed_kernel_le {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask)
    {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} (a : Fin 15)
    (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask 13) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {v : Fin 8 → ZMod 2 // v ∈ K ∧ shift (centralTop hm)⁻¹ v + v ∈ A} ≤
      (fixedKernelCodes a).length := by
  classical
  let e := Equiv.ofBijective vector ⟨vector_injective, vector_surjective⟩
  let f (v : {v : Fin 8 → ZMod 2 // v ∈ K ∧ shift (centralTop hm)⁻¹ v + v ∈ A}) :
      {x : BitVec 8 // x ∈ fixedKernelCodes a} := by
    let x := e.symm v.val
    have hv : vector x = v.val := e.apply_symm_apply v.val
    refine ⟨x, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact (inMask_span x _).mp ((hk x).mp (hv.symm ▸ v.property.1))
    · apply (hA _).mp
      rw [vector_top_difference (g := centralTop hm) rfl, hv]
      exact v.property.2
  apply card_code_list _ f
  intro v w h
  exact Subtype.ext (e.symm.injective (congrArg (fun x => x.val) h))

private theorem card_actor_le {G : Subgroup Element}
    (hm : IndexTwoCensus.members G = maskRow properFMask)
    {B A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {b a : Fin 15}
    (hb : ∀ v, vector v ∈ B ↔ inMask (moduleMask b) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g : G.map elementPermutation // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} ≤
      (actorWords b a).length := by
  classical
  let e := G.equivMapOfInjective elementPermutation elementPermutation_injective
  let f (v : {g : G.map elementPermutation // ∀ v ∈ B, shift g⁻¹ v + v ∈ A}) :
      {w : Fin 128 // w ∈ actorWords b a} := by
    let x := e.symm v.val
    have he : v.val.val = elementPermutation x.val := by
      have hh := congrArg Subtype.val (e.apply_symm_apply v.val)
      exact hh.symm
    refine ⟨x.val.val, List.mem_filter.mpr ⟨word_mem_topWords hm _ x.property, ?_⟩⟩
    apply List.all_eq_true.mpr
    intro y hy
    apply (hA _).mp
    rw [vector_top_difference (g := v.val) (w := x.val.val) he y]
    exact v.property _ ((hb _).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hy)))
  apply card_code_list _ f
  intro g h hh
  apply Subtype.ext
  apply e.symm.injective
  apply Subtype.ext
  have he : (e.symm g.val).val.val = (e.symm h.val).val.val := congrArg (fun x => x.val) hh
  exact elementLabel.injective he

end Erdos1162.BinaryHighTop

namespace Erdos1162.CyclicBlockCoordinates

open TreeSylowEight ExtraspecialBinaryModule BinaryPermutationGeneration BinaryHighTop

theorem high_top_properF_packet {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (G : Subgroup Element)
    (htop : F.blockPerm.range = G.map elementPermutation)
    (hm : IndexTwoCensus.members G = maskRow 260215927645423530883757052741940396995)
    (hk : ∀ v, vector v ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask (moduleMask 13) v = true)
    (N : Subgroup U) [N.Normal] (a : Fin 15) (ha : a = 0 ∨ a = 1)
    (hA : ∀ v, vector v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right ↔
      inMask (moduleMask a) v = true) :
    ∃ W : Subgroup (U ⧸ N),
      W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let K := F.normalSpace F.blockKernel le_rfl
  let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  let b := bodyRow a
  let c := costRow a
  let B := submoduleOfCodes (moduleBasis b)
  let C := submoduleOfCodes (moduleBasis c)
  let z := centralTop hm
  have hb (v : BitVec 8) : vector v ∈ B ↔ inMask (moduleMask b) v = true := p288_row_mem_iff _ _
  have hc (v : BitVec 8) : vector v ∈ C ↔ inMask (moduleMask c) v = true := p288_row_mem_iff _ _
  have heven (v : Fin 8 → ZMod 2) (hv : (∑ i, v i) = 0) : v ∈ K := by
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hk _).mpr (even_kernel_check x.toFin (by simpa only [BitVec.ofFin_toFin] using hv))
  obtain ⟨l, hl, hl0⟩ := F.exists_zeroOffset_derived_lift htop z (centralTop_mem_derived hm) heven
  obtain ⟨hbK, hcK, haC, hCstable, hzdisp, hBdisp, hcost, hfixed⟩ := properF_check a ha
  apply F.binary_top_properF_packet htop N z (centralTop_mem_center hm) l hl hl0 B C
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hk x).mpr (mask_transfer hbK ((hb x).mp hv))
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hk x).mpr (mask_transfer hcK ((hc x).mp hv))
  · intro g v hv
    obtain ⟨⟨w⟩, hw, hg⟩ := (g⁻¹ : G.map elementPermutation).property
    have hw' := word_mem_topWords hm w hw
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    apply linearMap_codedSpan_mem C (shift g) (moduleBasis c) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hCstable w hw') y hy
    have he := vector_top_shift hg.symm y
    rw [inv_inv] at he
    rw [← he]
    exact (hc _).mpr hs
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hc _).mpr (mask_transfer haC ((hA x).mp hv))
  · intro v
    obtain ⟨x, rfl⟩ := vector_surjective v
    rw [← vector_top_difference (g := z) rfl]
    apply (hc _).mpr
    simpa only [BitVec.ofFin_toFin] using List.all_eq_true.mp hzdisp x.toFin (List.mem_finRange _)
  · intro g v hv
    obtain ⟨⟨w⟩, hw, hg⟩ := g.property
    have hw' := word_mem_topWords hm w hw
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    let D : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := shift g⁻¹ + LinearMap.id
    change D (vector x) ∈ C
    apply linearMap_codedSpan_mem C D (moduleBasis b) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    change shift g⁻¹ (vector y) + vector y ∈ C
    rw [← vector_top_difference hg.symm]
    exact (hc _).mpr (List.all_eq_true.mp (List.all_eq_true.mp hBdisp w hw') y hy)
  · change Nat.card C ≤ Nat.card A * 16
    rw [p288_card_of_row hc, p288_card_of_row hA]
    exact hcost
  · change Nat.card {v : Fin 8 → ZMod 2 // v ∈ K ∧ shift z⁻¹ v + v ∈ A} *
      Nat.card {g : G.map elementPermutation // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} ≤ Nat.card A * 16
    rw [p288_card_of_row hA]
    exact (Nat.mul_le_mul (card_fixed_kernel_le hm a hk hA) (card_actor_le hm hb hA)).trans hfixed

end Erdos1162.CyclicBlockCoordinates
end M288

section M289
open scoped commutatorElement

namespace Erdos1162.BinaryHighTop

open TreeSylowEight ExtraspecialBinaryModule

def actorTests (m : Mask) : List (Fin 128) :=
  if m == 260215927645423530883757052741940396995 then [1,6,8] else [1,2,40]

def commutatorWord (g h : Fin 128) : Fin 128 :=
  product (product (product g h) (inverse g)) (inverse h)

theorem commutatorWord_action (g h : Fin 128) :
    elementPermutation ⟨commutatorWord g h⟩ = ⁅elementPermutation ⟨g⟩,elementPermutation ⟨h⟩⁆ := by
  rw [← map_commutatorElement]
  rfl

def trivialOnKernel (k a : Fin 15) (g : Fin 128) : Bool :=
  (moduleBasis k).all fun v => inMask (moduleMask a) (actWord g v ^^^ v)

def quotientActorWords (m : Mask) (k a : Fin 15) (j : Mask) : List (Fin 128) :=
  (topWords m).filter fun g => trivialOnKernel k a g &&
    (actorTests m).all fun h => j.getLsbD (commutatorWord g h).val

def denominatorSize (a : Fin 15) (j : Mask) : ℕ := axisCodeCount a * (maskRow j).card

def highDerivedBits (k a : Fin 15) (j : Mask) : ℕ :=
  (2 * axisCodeCount k).log2 - (denominatorSize a j).log2

def highCenterBits (d : ℕ) : ℕ := min 4 (8 - d)

private def highTopCandidates : List Mask :=
  [260215927645423530883757052741940396995,338953159128644469015403805423079260415]

private theorem mem_highTopCandidates {m : Mask} {k : Fin 15} (h : RankFivePair m k) :
    m ∈ highTopCandidates := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel

private theorem actorTests_check (m : Mask) (h : m ∈ highTopCandidates) :
    (actorTests m).all (fun w => m.getLsbD w.val) = true := by
  have hc : (highTopCandidates.all fun m => (actorTests m).all fun w => m.getLsbD w.val) = true := by
    decide +kernel
  exact List.all_eq_true.mp hc m h

theorem actorTest_mem_top {m : Mask} {k : Fin 15} (h : RankFivePair m k)
    {w : Fin 128} (hw : w ∈ actorTests m) : w ∈ topWords m :=
  (mem_topWords m w).mpr (List.all_eq_true.mp (actorTests_check m (mem_highTopCandidates h)) w hw)

private def quotientEnvelope (m : Mask) (k a : Fin 15) (j : Mask) : Prop :=
  RankFivePair m k →
  moduleMask a ||| augmentationMask k = augmentationMask k →
  j ||| derivedMask m = derivedMask m →
  denominatorSize a j < 2 * axisCodeCount k →
  (topWords j).all (trivialOnKernel k a) = true →
  (m = 260215927645423530883757052741940396995 ∧ k = 13 ∧ (a = 0 ∨ a = 1)) ∨
    let d := highDerivedBits k a j
    let z := highCenterBits d
    2 * axisCodeCount k ≤ denominatorSize a j * 2^d ∧
      (carryFixedCodes k a).length * (quotientActorWords m k a j).length ≤ denominatorSize a j * 2^z ∧
      d + z ≤ 8 ∧ z ≤ 4

private instance (m : Mask) (k a : Fin 15) (j : Mask) : Decidable (quotientEnvelope m k a j) := by
  unfold quotientEnvelope
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem quotientEnvelopeCheck (m : Mask) (k a : Fin 15) (j : Mask) (hj : j ∈ fastMasks)
    (hm : RankFivePair m k)
    (hA : moduleMask a ||| augmentationMask k = augmentationMask k)
    (hJ : j ||| derivedMask m = derivedMask m)
    (hcard : denominatorSize a j < 2 * axisCodeCount k)
    (htriv : (topWords j).all (trivialOnKernel k a) = true) :
    (m = 260215927645423530883757052741940396995 ∧ k = 13 ∧ (a = 0 ∨ a = 1)) ∨
      let d := highDerivedBits k a j
      let z := highCenterBits d
      2 * axisCodeCount k ≤ denominatorSize a j * 2^d ∧
        (carryFixedCodes k a).length * (quotientActorWords m k a j).length ≤ denominatorSize a j * 2^z ∧
        d + z ≤ 8 ∧ z ≤ 4 := by
  have hc : (highTopCandidates.all fun m => decide (∀ k a : Fin 15,
      RankFivePair m k → moduleMask a ||| augmentationMask k = augmentationMask k →
      (fastMasks.all fun j => decide (quotientEnvelope m k a j)) = true)) = true := by
    decide +kernel
  have hma := (of_decide_eq_true (List.all_eq_true.mp hc m (mem_highTopCandidates hm))) k a hm hA
  exact (of_decide_eq_true (List.all_eq_true.mp hma j hj) : quotientEnvelope m k a j)
    hm hA hJ hcard htriv

end Erdos1162.BinaryHighTop
end M289

section M390
namespace Erdos1162.RegularOuterCarry

open Equiv
open scoped BigOperators

def binaryPairLabels : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun j := digitVector 3 j
  invFun a := ⟨((a 0).val + 2 * (a 1).val + 4 * (a 2).val) % 8,
    Nat.mod_lt _ (by decide)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def affinePairLabels : Fin 8 ≃ Fin 8 :=
  pairLabelEquiv.trans binaryPairLabels.symm

private theorem affinePairLabels_eq_carryPairLabel :
    ∀ j : Fin 8, affinePairLabels j = carryPairLabel j := by
  decide +kernel

def octetTranslation (t : Fin 3 → ZMod 2) : Perm (Fin 8) :=
  affinePairLabels.permCongr (pairTranslation t)

theorem binaryPairLabels_octetTranslation (t : Fin 3 → ZMod 2) (j : Fin 8) :
    binaryPairLabels (octetTranslation t j) = binaryPairLabels j + t := by
  change binaryPairLabels (affinePairLabels (pairTranslation t (affinePairLabels.symm j))) = _
  rw [show ∀ x, binaryPairLabels (affinePairLabels x) = pairLabel x from fun x =>
    binaryPairLabels.apply_symm_apply (pairLabelEquiv x), pairLabel_pairTranslation]
  change pairLabelEquiv (pairLabelEquiv.symm (binaryPairLabels j)) + t = _
  rw [Equiv.apply_symm_apply]

def octetTranslationGroup : Subgroup (Perm (Fin 8)) :=
  RegularPairConfiguration.pairGroup.map affinePairLabels.permCongrHom.toMonoidHom

theorem mem_octetTranslationGroup {p : Perm (Fin 8)} :
    p ∈ octetTranslationGroup ↔ ∃ t, octetTranslation t = p := by
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨pairTranslation t, ⟨t, rfl⟩, h⟩⟩

private theorem octetTranslation_injective : Function.Injective octetTranslation := by
  intro a b h
  have ha := binaryPairLabels_octetTranslation a 0
  rw [h, binaryPairLabels_octetTranslation] at ha
  exact add_left_cancel ha.symm

theorem octetTranslationGroup_regular :
    Nat.card octetTranslationGroup = 8 ∧ (∀ p : octetTranslationGroup, p ^ 2 = 1) ∧
      ∀ j k : Fin 8, ∃! p : octetTranslationGroup, p.val j = k := by
  let f (t : Fin 3 → ZMod 2) : octetTranslationGroup :=
    ⟨octetTranslation t, mem_octetTranslationGroup.mpr ⟨t, rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h => octetTranslation_injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨a, ha⟩ := mem_octetTranslationGroup.mp hp
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨?_, ?_, fun j k => ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_fun]
    simp
  · intro p
    obtain ⟨a, rfl⟩ := hs p
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply binaryPairLabels.injective
    change binaryPairLabels ((octetTranslation a * octetTranslation a) j) = binaryPairLabels j
    rw [Perm.mul_apply, binaryPairLabels_octetTranslation, binaryPairLabels_octetTranslation, add_assoc, show a + a = 0 from funext (fun i => CharTwo.add_self_eq_zero (a i)), add_zero]
  · let t := binaryPairLabels k - binaryPairLabels j
    refine ⟨f t, binaryPairLabels.injective ?_, fun p hp => ?_⟩
    · change binaryPairLabels (octetTranslation t j) = _
      rw [binaryPairLabels_octetTranslation, add_sub_cancel]
    · obtain ⟨a, rfl⟩ := hs p
      apply congrArg f
      have h := congrArg binaryPairLabels hp
      change binaryPairLabels (octetTranslation a j) = _ at h
      rw [binaryPairLabels_octetTranslation] at h
      exact eq_sub_of_add_eq (by rwa [add_comm])

theorem octetTranslationGroup_isPretransitive : MulAction.IsPretransitive octetTranslationGroup (Fin 8) :=
  ⟨fun j k => (octetTranslationGroup_regular.2.2 j k).exists⟩

def affineFlipDisplacementSpace : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  (linearMapOfCodes 8 ![255, 170, 204, 240]).range

private theorem exists_octetTranslation_coordinates :
    ∃ d : octetTranslationGroup → (Fin 3 → ZMod 2), Function.Surjective d ∧
      ∀ p j, binaryPairLabels (p.val j) = binaryPairLabels j + d p := by
  let d (p : octetTranslationGroup) := binaryPairLabels (p.val 0) - binaryPairLabels 0
  have hd (t : Fin 3 → ZMod 2) : binaryPairLabels (octetTranslation t 0) - binaryPairLabels 0 = t := by
    rw [binaryPairLabels_octetTranslation, add_comm, add_sub_cancel_right]
  refine ⟨d, fun t => ⟨⟨octetTranslation t, mem_octetTranslationGroup.mpr ⟨t, rfl⟩⟩, hd t⟩, ?_⟩
  rintro ⟨p, hp⟩ j
  obtain ⟨t, rfl⟩ := mem_octetTranslationGroup.mp hp
  change binaryPairLabels (octetTranslation t j) =
    binaryPairLabels j + (binaryPairLabels (octetTranslation t 0) - binaryPairLabels 0)
  rw [hd, binaryPairLabels_octetTranslation]

private theorem mem_affineFunctions_octetTranslationGroup_iff {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions octetTranslationGroup ↔ ∃ a, affineFunctionInChart binaryPairLabels a = f := by
  obtain ⟨d, hd, he⟩ := exists_octetTranslation_coordinates
  exact mem_affineFunctions_iff_exists_coefficients binaryPairLabels d hd he

private theorem affineFunctionInChart_binaryPairLabels_eq_columns :
    ∀ (a : ZMod 2) (v : Fin 3 → ZMod 2) (j : Fin 8),
      affineFunctionInChart binaryPairLabels (a, v) j =
        linearMapOfCodes 8 ![255, 170, 204, 240] (Fin.cons a v) j := by
  decide +kernel

theorem affineFunctions_octetTranslationGroup_eq :
    affineFunctions octetTranslationGroup = affineFlipDisplacementSpace := by
  ext f
  rw [mem_affineFunctions_octetTranslationGroup_iff, affineFlipDisplacementSpace, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a, v⟩, rfl⟩
    exact ⟨Fin.cons a v, funext (affineFunctionInChart_binaryPairLabels_eq_columns a v) |>.symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(a 0, fun j => a j.succ), ?_⟩
    have h : Fin.cons (a 0) (fun j : Fin 3 => a j.succ) = a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    exact (funext (affineFunctionInChart_binaryPairLabels_eq_columns _ _)).trans
      (congrArg (linearMapOfCodes 8 ![255, 170, 204, 240]) h)

def affineFlipGeneratorPerm (i : Fin 6) : Perm (Fin 16) where
  toFun := affineFlipGenerator i
  invFun := affineFlipGenerator i
  left_inv := generator_involution i
  right_inv := generator_involution i

theorem affineFlipGeneratorPerm_sq_eq_one (i : Fin 6) : affineFlipGeneratorPerm i ^ 2 = 1 := by
  apply Equiv.ext
  intro j
  exact generator_involution i j

def affinePairTranslationGenerator (i : Fin 3) : Perm (Fin 8) :=
  octetTranslation (Pi.single i 1)

theorem affineFlipGeneratorPerm_translation_apply :
    ∀ (i : Fin 3) (j : Fin 8),
      affineFlipGeneratorPerm (Fin.natAdd 3 i) (Fin.castAdd 8 j) =
        Fin.castAdd 8 (affinePairTranslationGenerator i j) := by
  decide +kernel

private def supportedGenerator (p : Perm (Fin 16)) (a : ZMod 2) : Perm (Fin 16) :=
  if a = 0 then 1 else p

private def affineFlipWord (t : Fin 3 → ZMod 2) (a : ZMod 2 × (Fin 3 → ZMod 2)) : Perm (Fin 16) :=
  supportedGenerator (affineFlipGeneratorPerm 3) (t 0) *
    supportedGenerator (affineFlipGeneratorPerm 4) (t 1) *
    supportedGenerator (affineFlipGeneratorPerm 5) (t 2) *
    supportedGenerator (affineFlipGeneratorPerm 0 * affineFlipGeneratorPerm 3 *
      affineFlipGeneratorPerm 0 * affineFlipGeneratorPerm 3) a.1 *
    supportedGenerator (affineFlipGeneratorPerm 0) (a.2 0) *
    supportedGenerator (affineFlipGeneratorPerm 1) (a.2 1) *
    supportedGenerator (affineFlipGeneratorPerm 2) (a.2 2)

set_option maxRecDepth 10000 in
private theorem affineFlipWord_apply :
    ∀ (t : Fin 3 → ZMod 2) (a : ZMod 2 × (Fin 3 → ZMod 2)) (j : Fin 16),
      affineFlipWord t a j =
        affinePairPermutation (octetTranslation t) (affineFunctionInChart binaryPairLabels a) j := by
  decide +kernel

private theorem affineFlipGeneratorPerm_exists_parameters :
    ∀ i : Fin 6, ∃ (t : Fin 3 → ZMod 2) (a : ZMod 2 × (Fin 3 → ZMod 2)), ∀ j : Fin 16,
      affinePairPermutation (octetTranslation t) (affineFunctionInChart binaryPairLabels a) j =
        affineFlipGeneratorPerm i j := by
  intro i
  fin_cases i
  · refine ⟨0, (0, Pi.single 0 1), ?_⟩
    decide +kernel
  · refine ⟨0, (0, Pi.single 1 1), ?_⟩
    decide +kernel
  · refine ⟨0, (0, Pi.single 2 1), ?_⟩
    decide +kernel
  · refine ⟨Pi.single 0 1, (0, 0), ?_⟩
    decide +kernel
  · refine ⟨Pi.single 1 1, (0, 0), ?_⟩
    decide +kernel
  · refine ⟨Pi.single 2 1, (0, 0), ?_⟩
    decide +kernel

def affineFlipGeneratorGroup : Subgroup (Perm (Fin 16)) :=
  Subgroup.closure (Set.range affineFlipGeneratorPerm)

theorem affineFlipGroup_octetTranslationGroup_eq :
    affineFlipGroup octetTranslationGroup = affineFlipGeneratorGroup := by
  apply le_antisymm
  · intro p hp
    obtain ⟨q, hq, f, hf, rfl⟩ := mem_affineFlipGroup.mp hp
    obtain ⟨t, rfl⟩ := mem_octetTranslationGroup.mp hq
    obtain ⟨a, rfl⟩ := mem_affineFunctions_octetTranslationGroup_iff.mp hf
    rw [← Equiv.ext (affineFlipWord_apply t a)]
    have hgen (i : Fin 6) : affineFlipGeneratorPerm i ∈ affineFlipGeneratorGroup :=
      Subgroup.subset_closure (Set.mem_range_self i)
    have hword (s : Perm (Fin 16)) (h : s ∈ affineFlipGeneratorGroup) (z : ZMod 2) :
        supportedGenerator s z ∈ affineFlipGeneratorGroup := by
      by_cases hz : z = 0 <;> simp [supportedGenerator, hz, h]
    apply affineFlipGeneratorGroup.mul_mem
    repeat' first | apply affineFlipGeneratorGroup.mul_mem | apply hword | exact hgen _
  · rw [affineFlipGeneratorGroup, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, a, h⟩ := affineFlipGeneratorPerm_exists_parameters i
    exact mem_affineFlipGroup.mpr ⟨_, mem_octetTranslationGroup.mpr ⟨t, rfl⟩, _,
      mem_affineFunctions_octetTranslationGroup_iff.mpr ⟨a, rfl⟩, Equiv.ext h⟩

theorem card_affineFlipGeneratorGroup : Nat.card affineFlipGeneratorGroup = 128 := by
  let : MulAction.IsPretransitive octetTranslationGroup (Fin 8) :=
    octetTranslationGroup_isPretransitive
  rw [← affineFlipGroup_octetTranslationGroup_eq]
  exact card_affineFlipGroup _ octetTranslationGroup_regular.1 octetTranslationGroup_regular.2.1

theorem octetTranslationGroup_eq_closure :
    octetTranslationGroup = Subgroup.closure (Set.range affinePairTranslationGenerator) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨t, rfl⟩ := mem_octetTranslationGroup.mp hp
    let H := Subgroup.closure (Set.range affinePairTranslationGenerator)
    have hgen (i : Fin 3) : affinePairTranslationGenerator i ∈ H :=
      Subgroup.subset_closure (Set.mem_range_self i)
    have hword (i : Fin 3) : (if t i = 0 then 1 else affinePairTranslationGenerator i) ∈ H := by
      by_cases hi : t i = 0 <;> simp [hi, hgen]
    have hformula : ∀ (t : Fin 3 → ZMod 2) (j : Fin 8), octetTranslation t j =
        ((if t 0 = 0 then 1 else affinePairTranslationGenerator 0) *
          (if t 1 = 0 then 1 else affinePairTranslationGenerator 1) *
          (if t 2 = 0 then 1 else affinePairTranslationGenerator 2) : Perm (Fin 8)) j := by
      decide +kernel
    rw [Equiv.ext (hformula t)]
    exact H.mul_mem (H.mul_mem (hword 0) (hword 1)) (hword 2)
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact mem_octetTranslationGroup.mpr ⟨Pi.single i 1, rfl⟩

private theorem mem_affineFunctions_regularPairGroup_iff_coefficients {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions RegularPairConfiguration.pairGroup ↔
      ∃ a, affineFunctionInChart pairLabelEquiv a = f := by
  let d (p : RegularPairConfiguration.pairGroup) := pairLabel (p.val 0) - pairLabel 0
  have hd (t : Fin 3 → ZMod 2) : pairLabel (pairTranslation t 0) - pairLabel 0 = t := by
    rw [pairLabel_pairTranslation, add_comm, add_sub_cancel_right]
  apply mem_affineFunctions_iff_exists_coefficients pairLabelEquiv d
  · intro t
    exact ⟨⟨pairTranslation t, ⟨t, rfl⟩⟩, hd t⟩
  · rintro ⟨p, hp⟩ j
    obtain ⟨t, rfl⟩ := RegularPairConfiguration.mem_pairGroup.mp hp
    change pairLabel (pairTranslation t j) =
      pairLabel j + (pairLabel (pairTranslation t 0) - pairLabel 0)
    rw [hd, pairLabel_pairTranslation]

theorem affineFunctions_regularPairGroup_eq :
    affineFunctions RegularPairConfiguration.pairGroup = RegularPairConfiguration.displacementSpace := by
  ext f
  rw [mem_affineFunctions_regularPairGroup_iff_coefficients, RegularPairConfiguration.mem_displacementSpace]
  constructor
  · rintro ⟨⟨c, a⟩, rfl⟩
    exact ⟨c, a 0, a 1, a 2, fun j => by
      simp [affineFunctionInChart, Fin.sum_univ_three, add_assoc]⟩
  · rintro ⟨c, a₀, a₁, a₂, hf⟩
    refine ⟨(c, ![a₀, a₁, a₂]), funext fun j => ?_⟩
    rw [hf]
    simp [affineFunctionInChart, Fin.sum_univ_three, add_assoc]

private theorem carryPointLabels_pair (j : Fin 8) (b : ZMod 2) :
    carryPointLabels (eightPairPointIndex (j, b)) =
      eightPairPointIndex (affinePairLabels j, b) := by
  simp [carryPointLabels, affinePairLabels_eq_carryPairLabel]

private theorem carryPointLabels_affinePairPermutation (p : Perm (Fin 8)) (f : Fin 8 → ZMod 2) :
    carryPointLabels.permCongr (affinePairPermutation p f) =
      affinePairPermutation (affinePairLabels.permCongr p) (f ∘ affinePairLabels.symm) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j, b⟩, rfl⟩ :=
    ((affinePairLabels.prodCongr (Equiv.refl (ZMod 2))).trans eightPairPointIndex).surjective x
  change (carryPointLabels.permCongr (affinePairPermutation p f))
    (eightPairPointIndex (affinePairLabels j, b)) =
    affinePairPermutation (affinePairLabels.permCongr p) (f ∘ affinePairLabels.symm)
      (eightPairPointIndex (affinePairLabels j, b))
  rw [← carryPointLabels_pair, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    affinePairPermutation_apply, carryPointLabels_pair, carryPointLabels_pair, affinePairPermutation_apply,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, Function.comp_apply, Equiv.symm_apply_apply]

private theorem affineFunctions_comp_affinePairLabels_symm_iff {f : Fin 8 → ZMod 2} :
    f ∘ affinePairLabels.symm ∈ affineFunctions octetTranslationGroup ↔
      f ∈ affineFunctions RegularPairConfiguration.pairGroup := by
  have h (a : ZMod 2 × (Fin 3 → ZMod 2)) (j : Fin 8) :
      affineFunctionInChart binaryPairLabels a (affinePairLabels j) =
        affineFunctionInChart pairLabelEquiv a j := by
    simp [affineFunctionInChart, affinePairLabels]
  rw [mem_affineFunctions_octetTranslationGroup_iff, mem_affineFunctions_regularPairGroup_iff_coefficients]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, funext fun j => by rw [← h, ha, Function.comp_apply, Equiv.symm_apply_apply]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun j => ?_⟩
    have hj := h a (affinePairLabels.symm j)
    simpa only [Equiv.apply_symm_apply, ha, Function.comp_apply] using hj

theorem map_carryPointLabels_affineFlipGroup_regularPairGroup :
    (affineFlipGroup RegularPairConfiguration.pairGroup).map carryPointLabels.permCongrHom.toMonoidHom =
      affineFlipGroup octetTranslationGroup := by
  ext s
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨p, hp, f, hf, rfl⟩ := mem_affineFlipGroup.mp hg
    exact mem_affineFlipGroup.mpr ⟨_, ⟨p, hp, rfl⟩, _, affineFunctions_comp_affinePairLabels_symm_iff.mpr hf,
      (carryPointLabels_affinePairPermutation p f).symm⟩
  · intro hs
    obtain ⟨q, ⟨p, hp, rfl⟩, f, hf, rfl⟩ := mem_affineFlipGroup.mp hs
    have hcomp : (f ∘ affinePairLabels) ∘ affinePairLabels.symm = f :=
      funext fun j => congrArg f (affinePairLabels.apply_symm_apply j)
    refine ⟨affinePairPermutation p (f ∘ affinePairLabels), mem_affineFlipGroup.mpr ⟨p, hp, _, ?_, rfl⟩, ?_⟩
    · exact affineFunctions_comp_affinePairLabels_symm_iff.mp (hcomp.symm ▸ hf)
    · change carryPointLabels.permCongr (affinePairPermutation p (f ∘ affinePairLabels)) = _
      rw [carryPointLabels_affinePairPermutation, hcomp]
      rfl

end Erdos1162.RegularOuterCarry

namespace Erdos1162.CyclicBlockCoordinates

open Equiv RegularOuterCarry

variable {I X : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
  {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem reindex_octetPointLabels_range_eq_affineFlipGeneratorGroup
    (houter : F.blockPerm.range = T)
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = octetTranslationGroup)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = affineFlipDisplacementSpace) :
    (F.reindex E.octetPointLabels).blockPerm.range = affineFlipGeneratorGroup := by
  rw [E.reindex_octetPointLabels_range_eq_affineFlipGroup F houter hzero htop
    (hdisp.trans affineFunctions_octetTranslationGroup_eq.symm), affineFlipGroup_octetTranslationGroup_eq]

theorem reindex_carryPointLabels_range_eq_affineFlipGeneratorGroup
    (houter : F.blockPerm.range = T)
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = RegularPairConfiguration.pairGroup)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = RegularPairConfiguration.displacementSpace) :
    (F.reindex (E.octetPointLabels.trans carryPointLabels)).blockPerm.range = affineFlipGeneratorGroup := by
  rw [F.reindex_range_blockPerm, houter]
  have he : (E.octetPointLabels.trans carryPointLabels).permCongrHom.toMonoidHom =
      carryPointLabels.permCongrHom.toMonoidHom.comp E.octetPointLabels.permCongrHom.toMonoidHom := rfl
  rw [he, ← Subgroup.map_map, E.map_octetPointLabels_eq_affineFlipGroup hzero htop
    (hdisp.trans affineFunctions_regularPairGroup_eq.symm),
    map_carryPointLabels_affineFlipGroup_regularPairGroup, affineFlipGroup_octetTranslationGroup_eq]

theorem exists_blockPerm_eq_affineFlipGeneratorPerm (e : I ≃ Fin 16)
    (h : (F.reindex e).blockPerm.range = affineFlipGeneratorGroup) (i : Fin 6) :
    ∃ u : U, (F.reindex e).blockPerm u = affineFlipGeneratorPerm i := by
  have hi : affineFlipGeneratorPerm i ∈ affineFlipGeneratorGroup :=
    Subgroup.subset_closure (Set.mem_range_self i)
  change affineFlipGeneratorPerm i ∈ (F.reindex e).blockPerm.range
  rwa [h]

end Erdos1162.CyclicBlockCoordinates
end M390

section M410
open Equiv
open scoped BigOperators

namespace Erdos1162.ExtraspecialK14

open ExtraspecialBinaryModule BinaryParityGraph

private theorem stateLow_iff_parity (a : Fin 8 → ZMod 2) :
    a ∈ submoduleOfCodes stateLow ↔ parity a = 0 := by
  obtain ⟨w,rfl⟩ := vector_surjective a
  rw [mem_submoduleOfCodes]
  have h : ∀ w : Fin 256, BitVec.ofFin w ∈ codedSpan stateLow ↔ parity (vector (BitVec.ofFin w)) = 0 := by
    decide +kernel
  exact h w.toFin

private theorem stateHigh_eq_row5 : submoduleOfCodes stateHigh = submoduleOfCodes (moduleBasis 5) := by
  ext a
  obtain ⟨w,rfl⟩ := vector_surjective a
  rw [mem_submoduleOfCodes,mem_submoduleOfCodes]
  have h : ∀ w : Fin 256, BitVec.ofFin w ∈ codedSpan stateHigh ↔ BitVec.ofFin w ∈ codedSpan (moduleBasis 5) := by
    decide +kernel
  exact h w.toFin

private theorem row13_eq_parity : submoduleOfCodes (moduleBasis 13) = parity.ker := by
  ext a
  obtain ⟨w,rfl⟩ := vector_surjective a
  rw [mem_submoduleOfCodes,LinearMap.mem_ker]
  have h : ∀ w : Fin 256, BitVec.ofFin w ∈ codedSpan (moduleBasis 13) ↔ parity (vector (BitVec.ofFin w)) = 0 := by
    decide +kernel
  exact h w.toFin

private theorem state_mem_iff (z : Layers) : z ∈ state ↔
    parity z.1 = 0 ∧ z.2 ∈ submoduleOfCodes (moduleBasis 5) := by
  change (z.1 ∈ submoduleOfCodes stateLow ∧ z.2 ∈ submoduleOfCodes stateHigh) ↔ _
  rw [stateLow_iff_parity,stateHigh_eq_row5]

private def lowerParity : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  parity.comp (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castAdd 8 : Fin 8 → Fin 16))

private theorem lowerParity_columnInclusion_zero :
    lowerParity.comp (ExtraspecialPairConfiguration.columnInclusion 0) = 0 := by
  have h : ∀ j : Fin 10,
      lowerParity (ExtraspecialPairConfiguration.columnInclusion 0 (Pi.single j 1)) = 0 := by
    decide +kernel
  apply LinearMap.pi_ext
  intro i a
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide +kernel) a with rfl | rfl
  · simp
  · exact h i

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

private theorem physical_zeroParity_of_pinned_membership (v : I → ZMod 2)
    (h : (E.relabelBlocks pinnedToDirect.symm).pairCoordinates v ∈
      (ExtraspecialPairConfiguration.columnInclusion 0).range) :
    parity (physicalLayers E v).1 = 0 := by
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp h
  have hp := congrArg (fun f : (Fin 10 → ZMod 2) →ₗ[ZMod 2] ZMod 2 => f a) lowerParity_columnInclusion_zero
  change lowerParity (ExtraspecialPairConfiguration.columnInclusion 0 a) = 0 at hp
  rw [ha] at hp
  change (∑ i, (E.relabelBlocks pinnedToDirect.symm).pairCoordinates v (Fin.castAdd 8 i)) = 0 at hp
  simp only [CyclicBlockCoordinates.pairCoordinates_left, CyclicBlockCoordinates.relabelBlocks,
    CyclicBlockCoordinates.reindex_coordinateEquiv, Equiv.symm_symm] at hp
  change (∑ i, v (E.coordinateEquiv (i,0))) = 0
  exact ((Fintype.sum_equiv pinnedToDirect _ _ (fun _ => rfl)).symm.trans hp)

theorem map_physicalLayers_eq_state_of_pinned_zero_graph
    (W : Submodule (ZMod 2) (I → ZMod 2))
    (hS : E.pairSumLayer W = submoduleOfCodes (moduleBasis 5))
    (hL : E.pairConstantLayer W = submoduleOfCodes (moduleBasis 13))
    (hGraph : W.map (E.relabelBlocks pinnedToDirect.symm).pairCoordinates =
      (ExtraspecialPairConfiguration.columnInclusion 0).range) :
    W.map (physicalLayers E) = state := by
  have hV (v : I → ZMod 2) (hv : v ∈ W) : parity (physicalLayers E v).1 = 0 := by
    apply physical_zeroParity_of_pinned_membership E v
    rw [← hGraph]
    exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  ext z
  rw [state_mem_iff]
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
    refine ⟨hV v hv,?_⟩
    change E.pairSum v ∈ submoduleOfCodes (moduleBasis 5)
    rw [← hS]
    exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  · rintro ⟨ha,hb⟩
    have hb' : z.2 ∈ E.pairSumLayer W := hS.symm ▸ hb
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp hb'
    let q := z.1 - (physicalLayers E v).1
    have hq : q ∈ E.pairConstantLayer W := by
      rw [hL,row13_eq_parity,LinearMap.mem_ker]
      change parity (z.1 - (physicalLayers E v).1) = 0
      rw [map_sub,ha,hV v hv,sub_zero]
    have hqW : E.pairConstant q ∈ W := hq
    refine Submodule.mem_map.mpr ⟨v + E.pairConstant q,W.add_mem hv hqW,?_⟩
    rw [map_add]
    have hqLow : (physicalLayers E (E.pairConstant q)).1 = q := by
      funext i
      change q (E.coordinateEquiv.symm (E.coordinateEquiv (i,0))).1 = q i
      rw [E.coordinateEquiv.symm_apply_apply]
    have hqHigh : (physicalLayers E (E.pairConstant q)).2 = 0 := by
      change E.pairSum (E.pairConstant q) = 0
      apply LinearMap.mem_ker.mp
      rw [E.pairSum_ker_eq_range_pairConstant]
      exact ⟨q,rfl⟩
    apply Prod.ext
    · change (physicalLayers E v).1 + (physicalLayers E (E.pairConstant q)).1 = z.1
      rw [hqLow]
      exact add_sub_cancel _ _
    · change E.pairSum v + (physicalLayers E (E.pairConstant q)).2 = z.2
      rw [hqHigh,add_zero]
      exact he

end Erdos1162.ExtraspecialK14
end M410

noncomputable section M450
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration BinaryNormalF

variable {X I : Type} [Finite X] [Fintype I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
  [IsPretransitive E.blockPerm.range (Fin 8)]

theorem regular45_augmentation_tiny_normalF_packet
    (hU : IsPGroup 2 U)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hInner : E.normalSpace E.blockKernel le_rfl = evenSpace (Fin 8))
    (hOuter : F.normalSpace F.blockKernel le_rfl = evenSpace I)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (hsmall : Nat.card N ≤ 8) :
    ∃ D : Subgroup (U ⧸ N), D.Normal ∧
      commutatorLog D + centralizerLog D ≤ 16 ∧ centralizerLog D ≤ 8 := by
  let M := F.normalSpace N hN
  let A := E.pairConstantLayer M
  have hM := F.normalSpace_stable N hN
  have hA := E.pairConstantLayer_stable hM
  have hdN : Nat.card M = Nat.card N := F.card_normalSpace_eq N hN
  have hMsmall : Nat.card M ≤ 8 := hdN.trans_le hsmall
  have hLower : M ≤ E.pairSum.ker := E.regular45_tiny_le_pairSum_ker hInner M hM hMsmall
  have hMapA : A.map E.pairConstant = M := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact ha
    · intro v hv
      have hh := hLower hv
      rw [E.pairSum_ker_eq_range_pairConstant] at hh
      obtain ⟨a,rfl⟩ := hh
      exact ⟨a,hv,rfl⟩
  have hAcard : Nat.card A = Nat.card N := by
    rw [Nat.card_congr (Submodule.equivMapOfInjective E.pairConstant
      E.pairConstant_injective A).toEquiv, hMapA, hdN]
  obtain ⟨hAeven,s,hseven,hsA,hsdisp⟩ := E.regular45_tiny_even_interval e c hc he A hA
    (hAcard.trans_le hsmall)
  let S := A ⊔ Submodule.span (ZMod 2) {s}
  let V := S.comap E.pairSum
  let W := A.comap E.pairSum
  have hSA : A ≤ S := le_sup_left
  have hSdisp (g : E.blockPerm.range) (w : Fin 8 → ZMod 2) (hw : w ∈ S) : shift g w + w ∈ A := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add, map_smul, add_add_add_comm, ← smul_add]
    exact A.add_mem (A.add_mem (hA g a ha) ha) (A.smul_mem k (hsdisp g))
  have hSeven : S ≤ evenSpace (Fin 8) :=
    sup_le hAeven (Submodule.span_le.mpr (fun w hw => Set.mem_singleton_iff.mp hw ▸ hseven))
  have hVkernel : V ≤ F.normalSpace F.blockKernel le_rfl := by
    intro v hv
    rw [hOuter,mem_evenSpace,← E.sum_pairSum]
    exact (mem_evenSpace _).mp (hSeven hv)
  have hWV : W ≤ V := Submodule.comap_mono hSA
  have hWkernel := hWV.trans hVkernel
  have hVdisp (t : F.blockPerm.range) (v : I → ZMod 2) (hv : v ∈ V) : shift t v + v ∈ W := by
    change E.pairSum (shift t v + v) ∈ A
    rw [map_add,E.pairSum_shift_regular]
    exact hSdisp _ _ hv
  have hWstable : Stable F.blockPerm.range W := by
    intro t v hv
    change E.pairSum (shift t v) ∈ A
    rw [E.pairSum_shift_regular]
    exact hA _ _ hv
  have hVstable : Stable F.blockPerm.range V := by
    intro t v hv
    have hd := V.add_mem (hWV (hVdisp t v hv)) hv
    have hv0 : v + v = 0 := by
      funext i
      exact CharTwo.add_self_eq_zero _
    rwa [add_assoc,hv0,add_zero] at hd
  let B := F.flipSubgroup V
  let C := F.flipSubgroup W
  let hBK : B ≤ F.blockKernel := F.flipSubgroup_le_ker V
  let hCK : C ≤ F.blockKernel := F.flipSubgroup_le_ker W
  let : B.Normal := F.flipSubgroup_normal V hVstable
  let : C.Normal := F.flipSubgroup_normal W hWstable
  have hBV : F.normalSpace B hBK = V := F.normalSpace_flipSubgroup V hVkernel
  have hCW : F.normalSpace C hCK = W := F.normalSpace_flipSubgroup W hWkernel
  have hNC : N ≤ C := by
    apply F.le_of_normalSpace_le hN hCK
    rw [hCW]
    intro v hv
    change E.pairSum v ∈ A
    rw [show E.pairSum v = 0 from hLower hv]
    exact A.zero_mem
  have hCB : C ≤ B := F.le_of_normalSpace_le hCK hBK (by rw [hCW,hBV]; exact hWV)
  have hBcomm : ⁅B,(⊤ : Subgroup U)⁆ ≤ C := by
    rw [Subgroup.commutator_comm,Subgroup.commutator_le]
    intro u _ b hb
    let k : F.blockKernel := ⟨b,hBK hb⟩
    have hk : F.displacement k ∈ V := (F.mem_flipSubgroup V k).mp hb
    exact F.commutator_mem_of_bits_displacement W u k (hVdisp _ _ hk)
  have hCcard : Nat.card C = Nat.card N * 256 := by
    rw [← F.card_normalSpace_eq C hCK,hCW,E.card_pairSum_preimage A,hAcard]
  obtain ⟨z,hzbits,hzcen,hzder⟩ := E.exists_regular45_derived_constant_flip e c hc he hInner
  obtain ⟨l,hl,hl0⟩ := F.exists_zeroOffset_derived_lift_of_even_kernel z.val hzder
    (fun v hv => hOuter.symm ▸ (mem_evenSpace v).mpr hv)
  have hzdisp (v : I → ZMod 2) :
      shift z.val⁻¹ v + v = E.pairConstant (E.pairSum v) := by
    have hh := E.shift_sub_eq_pair_product z v
    rw [hzbits] at hh
    have hadd : shift z.val⁻¹ v - v = shift z.val⁻¹ v + v := by
      funext j
      exact CharTwo.sub_eq_add _ _
    simpa only [hadd,Pi.one_apply,one_mul] using hh
  have hldisp (u : U) : ⁅l,u⁆ ∈ C := by
    obtain ⟨k,hk,hbits⟩ := F.bits_commutator_zeroOffset_eq_shift_displacement z.val hzcen l hl hl0 u
    have hmem : E.pairConstant (E.pairSum (F.displacement u)) ∈ W := by
      change E.pairSum (E.pairConstant _) ∈ A
      rw [E.pairSum_pairConstant_eq_zero]
      exact A.zero_mem
    have hkC : k.val ∈ C := (F.mem_flipSubgroup W k).mpr (by
      rw [hbits,hzdisp]
      exact hWstable _ _ hmem)
    rw [← commutatorElement_inv,← hk]
    exact C.inv_mem hkC
  apply regular45_tiny_packet_of_normal_lift N B C l hNC hCB hBcomm hldisp hCcard.le
  intro hD
  let D := B ⊔ Subgroup.zpowers l
  let q := QuotientGroup.mk' N
  let QD := D.map q
  let : D.Normal := hD
  let : QD.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N)
  let Z := Subgroup.centralizer (QD : Set (U ⧸ N))
  let P := Z.comap q
  let : Z.Normal := Subgroup.normal_centralizer
  let : P.Normal := Subgroup.Normal.comap inferInstance q
  have hcomm (u b : U) (hu : u ∈ P) (hb : b ∈ D) : ⁅u,b⁆ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅u,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.mp hu (q b) ⟨b,hb,rfl⟩).symm
  let J := P.map F.blockPerm.rangeRestrict
  let : J.Normal := Subgroup.Normal.map inferInstance _ F.blockPerm.rangeRestrict_surjective
  have hVL : E.pairConstant.range ≤ V := by
    rintro _ ⟨a,rfl⟩
    change E.pairSum (E.pairConstant a) ∈ S
    rw [E.pairSum_pairConstant_eq_zero]
    exact S.zero_mem
  have hVs : ∃ v ∈ V, E.pairSum v ∉ A := by
    obtain ⟨v,hv⟩ := E.pairSum_surjective s
    refine ⟨v,?_,hv.symm ▸ hsA⟩
    change E.pairSum v ∈ S
    rw [hv]
    exact (show Submodule.span (ZMod 2) {s} ≤ S from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton s))
  have hJdisp : ∀ t ∈ J, ∀ v ∈ V, shift t v + v ∈ A.map E.pairConstant := by
    intro t ht v hv
    obtain ⟨u,hu,rfl⟩ := ht
    have hv' : v ∈ F.normalSpace B hBK := hBV.symm ▸ hv
    change ∃ b : B, F.displacement b.val = v at hv'
    obtain ⟨b,hb⟩ := hv'
    let k : F.blockKernel := ⟨b.val,hBK b.property⟩
    change F.displacement k = v at hb
    rw [hMapA,← hb]
    exact F.bits_displacement_mem_of_commutator_mem N hN u k
      (hcomm u b.val hu ((show B ≤ D from le_sup_left) b.property))
  have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
  have hJ : J = ⊥ := E.regular45_normal_stabilizer_eq_bot hTop J e c he A (hAcard.trans_le hsmall)
    V hVL hVs hJdisp
  have hPK : P ≤ F.blockKernel := by
    intro u hu
    have hh : F.blockPerm.rangeRestrict u ∈ J := ⟨u,hu,rfl⟩
    rw [hJ,Subgroup.mem_bot] at hh
    exact congrArg Subtype.val hh
  have hPC : P ≤ C := by
    intro u hu
    let k : F.blockKernel := ⟨u,hPK hu⟩
    apply (F.mem_flipSubgroup W k).mpr
    have hlD : l ∈ D := (show Subgroup.zpowers l ≤ D from le_sup_right) (Subgroup.mem_zpowers l)
    have hh : ⁅l⁻¹,u⁆ ∈ N := by
      rw [← commutatorElement_inv]
      apply N.inv_mem
      exact hcomm u l⁻¹ hu (D.inv_mem hlD)
    have hd := F.bits_displacement_mem_of_commutator_mem N hN l⁻¹ k hh
    change shift (F.blockPerm.rangeRestrict l⁻¹) (F.displacement k) + F.displacement k ∈ M at hd
    rw [map_inv,show F.blockPerm.rangeRestrict l = z.val from Subtype.ext hl,hzdisp,hMapA.symm] at hd
    obtain ⟨a,ha,heq⟩ := Submodule.mem_map.mp hd
    change E.pairSum (F.displacement k) ∈ A
    have he : a = E.pairSum (F.displacement k) := E.pairConstant_injective heq
    exact he ▸ ha
  have hNleP : N ≤ P := by
    intro u hu
    change q u ∈ Z
    have hqu : q u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
    rw [hqu]
    exact Z.one_mem
  have hsize := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',inf_of_le_left hNleP,
    show P.map q = Z from Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Z] at hsize
  have hZmul := hsize.trans_le ((Subgroup.card_le_of_le hPC).trans_eq hCcard)
  rw [Nat.mul_comm (Nat.card N) 256] at hZmul
  exact Nat.le_of_mul_le_mul_right hZmul Nat.card_pos

end Erdos1162.CyclicBlockCoordinates
end M450

section M459
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem extraspecial_phi_zero_witness_provider
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    (hFour : normalGenerationNumber B = 4) (hzero : E.zeroLiftTop = ⊤) (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)
    (hPhi : (F.normalSpace B hB).map (ExtraspecialK14.physicalLayers E) = ExtraspecialK14.state) :
    ∀ v : I → ZMod 2, v ∉ F.normalSpace B hB → ∃ g : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
      shift (g i) v + shift (g j) v ∉ binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  have hMcard : Nat.card M = 1024 := by
    rw [Nat.card_congr (Submodule.equivMapOfInjective _ (ExtraspecialK14.physicalLayers_injective E) M).toEquiv,
      hPhi, ExtraspecialK14.card_state]
  have hAcard : Nat.card A ≤ 64 := by
    have h := F.card_normalSpace_eq_pow_normalGen_mul_augmentation hU B hB
    change Nat.card M = 2^normalGenerationNumber B * Nat.card A at h
    rw [hMcard, hFour] at h
    omega
  exact ExtraspecialK14.three_orbit_witnesses_of_state E hzero htop hK M hPhi hAcard

end Erdos1162.CyclicBlockCoordinates
end M459

section M638
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

abbrev LabelledTransitiveFamily (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) (w : ℕ) :=
  {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ P w U}

def MixedBlockRankIncrement (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)),
    ∀ [IsPretransitive U (Fin w)] {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B),
    hB.SatisfiesOrderBudget q → (Group.rank U:ℝ) ≤ Group.rank hB.Top+ε*w

def MixedBlockCensusStep (q : ℕ → ℕ) : Prop :=
  ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop, TransitiveFamilySublinearRank P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∀ s ≤ w/2, (Nat.card (LabelledTransitiveFamily P s):ℝ) ≤ T) →
      (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) ≤
        T*(2:ℝ)^(ε*(w:ℝ)^2/2)

theorem deep_mixed_block_sublinear_rank {q : ℕ → ℕ}
    {Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hlocal : MixedBlockRankIncrement q)
    (hBase : TransitiveFamilySublinearRank Base) :
    TransitiveFamilySublinearRank (DeepMixedBlockTower q Base) := by
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hlocal (δ/2) (by positivity)).and (hBase δ hδ))
  let K := N.factorial
  have hfinite (w : ℕ) (hw : w ≤ N) (U : Subgroup (Perm (Fin w))) : (Group.rank U:ℝ) ≤ K := by
    have hcard : Nat.card U ≤ K := U.card_le_card_group.trans (by
      rw [Nat.card_perm,Nat.card_fin]
      exact Nat.factorial_le hw)
    have hr := (rank_le_natLog_card U).trans ((Nat.log_mono_right
      (hcard.trans K.lt_two_pow_self.le)).trans_eq (Nat.log_pow (by decide) _))
    exact_mod_cast hr
  have hall (w : ℕ) (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w))
      (hU : DeepMixedBlockTower q Base w U) : (Group.rank U:ℝ) ≤ δ*w+K := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hw : N ≤ w
      · rcases deep_mixed_block_tower_iff.mp hU with hB | ⟨ht',x,B,hB,hD,hQ⟩
        · exact ((hN w hw).2 U ht hB).trans (le_add_of_nonneg_right (by positivity))
        · let : IsPretransitive U (Fin w) := ht'
          let s := Nat.card (blockSystem U B)
          let e := hB.topNumbering
          let eQ := numberedGroupEquiv hB.Top e
          have hprod : Nat.card B*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
          have hsw : 2*s ≤ w := (Nat.mul_le_mul_right s hB.two_le_card).trans_eq hprod
          have hpos : 0 < s := by have := hB.two_le_card_blockSystem; omega
          have hs : s < w := by omega
          have hhalf : (2:ℝ)*s ≤ w := by exact_mod_cast hsw
          have htop : (Group.rank hB.Top:ℝ) ≤ δ*s+K := by
            rw [Group.rank_congr eQ]
            exact ih s hs _ (isPretransitive_numberedGroup_iff.mpr hB.top_pretransitive) hQ
          have hl := (hN w hw).1 U hB hD
          have hδs := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ δ/2)
          nlinarith only [htop,hl,hδs]
      · exact (hfinite w (by omega) U).trans (le_add_of_nonneg_left (by positivity))
  filter_upwards [eventually_ge_atTop ⌈(K:ℝ)/δ⌉₊] with w hw
  intro U ht hU
  have hK : (K:ℝ)/δ ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
  have hw' := (div_le_iff₀ hδ).mp hK
  have hr := hall w U ht hU
  dsimp [δ] at hw' hr
  nlinarith only [hr,hw']

private theorem labelled_transitive_count_le_union {F G H : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (w : ℕ) (h : ∀ U, F w U → G w U ∨ H w U) :
    Nat.card (LabelledTransitiveFamily F w) ≤
      Nat.card (LabelledTransitiveFamily G w) + Nat.card (LabelledTransitiveFamily H w) := by
  let A : Set (Subgroup (Perm (Fin w))) := {U | IsPretransitive U (Fin w) ∧ F w U}
  let B : Set (Subgroup (Perm (Fin w))) := {U | IsPretransitive U (Fin w) ∧ G w U}
  let C : Set (Subgroup (Perm (Fin w))) := {U | IsPretransitive U (Fin w) ∧ H w U}
  have hs : A ⊆ B ∪ C := by
    rintro U ⟨ht,hU⟩
    rcases h U hU with hB | hC
    · exact Or.inl ⟨ht,hB⟩
    · exact Or.inr ⟨ht,hC⟩
  change Nat.card A ≤ Nat.card B + Nat.card C
  simp only [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hs (B ∪ C).toFinite).trans (Set.ncard_union_le B C)

private theorem eventually_two_le_quadratic_power {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ (2:ℝ)^(ε*(w:ℝ)^2/4) := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈(4:ℝ)/ε⌉₊)] with w hw
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (le_max_left _ _).trans hw
  have hwε : (4:ℝ)/ε ≤ (w:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hw)
  have hp : (w:ℝ) ≤ (w:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hw₁ (show 0 ≤ (w:ℝ) by positivity)]
  calc
    (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      nlinarith only [(div_le_iff₀ hε).mp hwε,mul_le_mul_of_nonneg_left hp hε.le])

theorem deep_mixed_block_subquadratic {q : ℕ → ℕ}
    {Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hrank : MixedBlockRankIncrement q) (hcensus : MixedBlockCensusStep q)
    (hBaseRank : TransitiveFamilySublinearRank Base)
    (hBaseCard : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily Base w))) :
    HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily (DeepMixedBlockTower q Base) w)) := by
  intro ε hε
  obtain ⟨A,hA,hBase⟩ := hBaseCard ε hε
  let P := DeepMixedBlockTower q Base
  let count (s : ℕ) := Nat.card (LabelledTransitiveFamily P s)
  have hr : TransitiveFamilySublinearRank P := deep_mixed_block_sublinear_rank hrank hBaseRank
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hcensus P hr ε hε).and (eventually_two_le_quadratic_power hε))
  let M := max 2 N
  let S := ∑ w ∈ Finset.range M, (count w:ℝ)
  let B := 2*A+1+S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B/2 := by dsimp [B]; linarith only [hS]
  have hSB : S ≤ B := by dsimp [B]; linarith only [hA]
  refine ⟨B,hB,?_⟩
  intro w
  change (count w:ℝ) ≤ _
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : M ≤ w
    · have hNw : N ≤ w := (le_max_right _ _).trans hw
      let E := (2:ℝ)^(ε*(w:ℝ)^2/4)
      have hpow : 2 ≤ E := (hN w hNw).2
      have htop (s : ℕ) (hs : s ≤ w/2) : (count s:ℝ) ≤ B*E := by
        apply (ih s (by have := (le_max_left 2 N).trans hw; omega)).trans
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hB
        have hs' : (s:ℝ)*2 ≤ w := by exact_mod_cast (show s*2 ≤ w by omega)
        have hp := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)*2 by positivity) hs' 2
        nlinarith only [mul_le_mul_of_nonneg_left hp hε.le]
      have hLayer := (hN w hNw).1 (B*E) (by positivity) htop
      have hsmall : (B*E)*(2:ℝ)^(ε*(w:ℝ)^2/2) ≤ B/2*(2:ℝ)^(ε*(w:ℝ)^2) := by
        calc
          _ = (B/2*(2:ℝ)^(3*ε*(w:ℝ)^2/4))*2 := by
            dsimp only [E]
            rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
              show ε*(w:ℝ)^2/4+ε*(w:ℝ)^2/2 = 3*ε*(w:ℝ)^2/4 by ring]
            ring
          _ ≤ (B/2*(2:ℝ)^(3*ε*(w:ℝ)^2/4))*E :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by
            dsimp only [E]
            rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
              show 3*ε*(w:ℝ)^2/4+ε*(w:ℝ)^2/4 = ε*(w:ℝ)^2 by ring]
      have hbase := (hBase w).trans (mul_le_mul_of_nonneg_right hAB
        (show 0 ≤ (2:ℝ)^(ε*(w:ℝ)^2) by positivity))
      have hUnion : (count w:ℝ) ≤ (Nat.card (LabelledTransitiveFamily Base w):ℝ) +
          (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) := by
        exact_mod_cast labelled_transitive_count_le_union w (fun _ h => deep_mixed_block_tower_iff.mp h)
      exact hUnion.trans ((add_le_add hbase (hLayer.trans hsmall)).trans_eq (by ring))
    · have hp : (count w:ℝ) ≤ S :=
        Finset.single_le_sum (f := fun u => (count u:ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hw))
      exact (hp.trans hSB).trans (le_mul_of_one_le_right hB (Real.one_le_rpow (by norm_num) (by positivity)))

theorem large_transitive_recurrence_of_mixed_blocks
    (hlocal : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockRankIncrement q)
    (hcensus : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockCensusStep q)
    (hcomparison : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q →
      ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop,
        TransitiveFamilySublinearRank P → LargeTransitiveComparisonFor (MixedBlockTop q P)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨q,hq,hu⟩ := uniform_primitive_order_budget
  let Base := PrimitiveBudgetTerminal q
  let P := DeepMixedBlockTower q Base
  have hBase := primitive_budget_terminal_sublinear_rank hq
  have hRank : TransitiveFamilySublinearRank P := deep_mixed_block_sublinear_rank (hlocal q hq) hBase
  have hDeep : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily P w)) :=
    deep_mixed_block_subquadratic (hlocal q hq) (hcensus q hq) hBase
      (primitive_budget_terminal_subquadratic hq)
  have hCount : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w)) := by
    intro ε hε
    obtain ⟨B,hB,hd⟩ := hDeep ε hε
    refine ⟨B,hB,fun w => ?_⟩
    let f (U : LabelledTransitiveFamily (MixedBlockTop q P) w) : LabelledTransitiveFamily P w :=
      ⟨U.val,U.property.1,deep_mixed_block_tower_iff.mpr (Or.inr U.property.2)⟩
    have hf : Function.Injective f := fun U V h => Subtype.ext (congrArg (fun V : LabelledTransitiveFamily P w => V.val) h)
    exact (by exact_mod_cast Nat.card_le_card_of_injective f hf :
      (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) ≤
        Nat.card (LabelledTransitiveFamily P w)).trans (hd w)
  obtain ⟨Wi,hi⟩ := transitive_orbit_recurrence_for (MixedBlockTop q P) hCount (hcomparison q hq P hRank)
  have hI : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc Wi n,
      HasTransitiveOrbitWith w (fun U => ¬IsPreprimitive U (Fin w)) H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
    filter_upwards [hi] with n hn
    apply (familyRatio_mono n ?_).trans hn
    rintro H ⟨w,hw,U,⟨ht,hU⟩,u,he⟩
    exact ⟨w,hw,U,⟨ht,mixed_block_top_of_uniform_primitive hu U ht hU⟩,u,he⟩
  obtain ⟨Wp,hp⟩ := large_primitive_orbit_recurrence
  refine ⟨max Wp Wi,?_⟩
  have h := transitive_orbit_recurrence_of_primitive_and_imprimitive Wp Wi 2 1 hp
    (by simpa only [one_mul] using hI)
  norm_num at h ⊢
  exact h

end Erdos1162
end M638

section M664
namespace Erdos1162

open Equiv Filter MulAction WreathProduct
open scoped BigOperators

noncomputable def transitiveMenuThrough (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), Nat.card (transitiveSubgroups k)

theorem transitive_card_le_menu_through {s n : ℕ} (h : s ≤ n) :
    Nat.card (transitiveSubgroups s) ≤ transitiveMenuThrough n :=
  Finset.single_le_sum (f := fun k => Nat.card (transitiveSubgroups k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

theorem labelled_alternating_block_census (w : ℕ) :
    Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val} ≤
      (w+1)^2 * 2*w.factorial*2^(6*w*(Nat.log 2 w+1)^2) *
        transitiveMenuThrough (w/5)*transitiveMenuThrough (2*w/5) := by
  classical
  let Width := {a : Fin (w+1) × Fin (w+1) //
    5 ≤ a.1.val ∧ 2 ≤ a.2.val ∧ a.1.val*a.2.val = w}
  let Local (a : Width) := {P : Subgroup (Perm (Fin a.val.1.val)) //
    alternatingGroup (Fin a.val.1.val) ≤ P}
  let Top (a : Width) := transitiveSubgroups a.val.2.val
  let Relabel (a : Width) := Fin w ≃ Fin a.val.1.val × Fin a.val.2.val
  let Rows (a : Width) (P : Local a) (Q : Top a) :=
    {H : Subgroup (WreathProduct P.val Q.val (Fin a.val.2.val)) //
      WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)}
  let Chart := Σ a : Width, Σ P : Local a, Σ Q : Top a, Relabel a × Rows a P Q
  let X := {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}
  have encode (U : X) : ∃ A : Chart,
      A.2.2.2.2.val.map (numberedWreathPermHom _ _ A.2.2.2.1) = U.val.val := by
    obtain ⟨ht,x,D,hD,hdeg,hP⟩ := U.property
    let := ht
    have hChart := hD.exists_locallyFull_fin_wreath_chart
    obtain ⟨H,hQ,hF,e,hE,_⟩ := hChart
    let r := Nat.card D
    let s := Nat.card (blockSystem U.val.val D)
    have hs : 2 ≤ s := hD.two_le_card_blockSystem
    have hprod : r*s = w := by simpa only [Nat.card_fin] using hD.card_mul_card_blockSystem
    have hrw : r < w+1 := by simpa only [Nat.card_fin] using Nat.lt_succ_of_lt hD.card_lt_card
    have hsw : s < w+1 := by
      simpa only [Nat.card_fin] using Nat.lt_succ_of_lt hD.card_blockSystem_lt_card
    let a : Width := ⟨⟨⟨r,hrw⟩,⟨s,hsw⟩⟩,hdeg,hs,hprod⟩
    let P : Local a := ⟨hD.finBaseGroup,hP⟩
    let Q : Top a := ⟨hD.finTopGroup,hD.finTopGroup_pretransitive⟩
    have htop : Function.Surjective (rightHom.comp H.subtype) := by
      intro q
      have hq : q ∈ H.map rightHom := hQ ▸ Subgroup.mem_top q
      obtain ⟨u,hu,he⟩ := hq
      exact ⟨⟨u,hu⟩,he⟩
    exact ⟨⟨a,P,Q,e,H,hF,htop⟩,hE⟩
  let f (U : X) := (encode U).choose
  let recover (A : Chart) : Subgroup (Perm (Fin w)) :=
    A.2.2.2.2.val.map (numberedWreathPermHom _ _ A.2.2.2.1)
  have hf : Function.Injective f := by
    intro U V he
    have h := congrArg recover he
    change recover (f U) = recover (f V) at h
    have hu : recover (f U) = U.val.val := (encode U).choose_spec
    have hv : recover (f V) = V.val.val := (encode V).choose_spec
    exact Subtype.ext (Subtype.ext (hu.symm.trans (h.trans hv)))
  let B := 2^(6*w*(Nat.log 2 w+1)^2)*transitiveMenuThrough (2*w/5)
  let T := transitiveMenuThrough (w/5)
  have hrow (a : Width) (P : Local a) (Q : Top a) : Nat.card (Rows a P Q) ≤ B := by
    let : IsPretransitive Q.val (Fin a.val.2.val) := Q.property
    obtain ⟨t,ht,h⟩ := card_natural_alternating_wreath_le_compressed_menu a.property.1
      (show 0 < a.val.2.val from lt_of_lt_of_le (by decide) a.property.2.1) P.val Q.val P.property
    have hp := a.property.2.2
    have h5 : 5*t ≤ 2*w := (Nat.mul_le_mul_left 5 (Finset.mem_Icc.mp ht).2).trans (by
      nlinarith only [hp,Nat.mul_le_mul_right a.val.2.val a.property.1])
    have hhi : t ≤ 2*w/5 := (Nat.le_div_iff_mul_le (by decide : 0<5)).mpr (by rwa [mul_comm])
    exact h.trans (Nat.mul_le_mul_left _ (transitive_card_le_menu_through hhi)) |>.trans_eq (by
      dsimp [B]
      rw [hp])
  have hTop (a : Width) : Nat.card (Top a) ≤ T := by
    have hmul : a.val.2.val*5 ≤ w := calc
      _ = 5*a.val.2.val := Nat.mul_comm ..
      _ ≤ a.val.1.val*a.val.2.val := Nat.mul_le_mul_right _ a.property.1
      _ = w := a.property.2.2
    exact transitive_card_le_menu_through ((Nat.le_div_iff_mul_le (by decide : 0<5)).mpr hmul)
  have hRelabel (a : Width) : Nat.card (Relabel a) = w.factorial := by
    let e : (Fin a.val.1.val × Fin a.val.2.val) ≃ Fin w :=
      finProdFinEquiv.trans (finCongr a.property.2.2)
    exact (Nat.card_congr ((Equiv.refl (Fin w)).equivCongr e)).trans
      (by rw [Nat.card_perm,Nat.card_fin])
  have hLocal (a : Width) : Nat.card (Local a) ≤ 2 := by
    let r := a.val.1.val
    have hr : 5 ≤ r := a.property.1
    let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let A := alternatingGroup (Fin r)
    let enc (P : Local a) := decide (P.val = A)
    have hi : Function.Injective enc := by
      intro P Q he
      have heq : P.val = A ↔ Q.val = A := by simpa only [enc,decide_eq_decide] using he
      have alt (P : Local a) : P.val = A ∨ P.val = ⊤ := by
        have hd := Subgroup.index_dvd_of_le P.property
        rw [alternatingGroup.index_eq_two (α := Fin r)] at hd
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with ho | ho
        · exact Or.inr (Subgroup.index_eq_one.mp ho)
        · exact Or.inl (Perm.eq_alternatingGroup_of_index_eq_two ho)
      apply Subtype.ext
      rcases alt P with hp | hp
      · exact hp.trans (heq.mp hp).symm
      · rcases alt Q with hq | hq
        · exact (heq.mpr hq).trans hq.symm
        · exact hp.trans hq.symm
    simpa [Nat.card_eq_fintype_card (α := Bool)] using Nat.card_le_card_of_injective enc hi
  let : Fintype Width := Fintype.ofFinite _
  let (a : Width) : Fintype (Local a) := Fintype.ofFinite _
  let (a : Width) : Fintype (Top a) := Fintype.ofFinite _
  have hWidth : Nat.card Width ≤ (w+1)^2 := by
    simpa only [Nat.card_prod,Nat.card_fin,pow_two] using
      (Finite.card_subtype_le (fun a : Fin (w+1) × Fin (w+1) =>
        5 ≤ a.1.val ∧ 2 ≤ a.2.val ∧ a.1.val*a.2.val = w))
  apply (Nat.card_le_card_of_injective f hf).trans
  dsimp only [Chart]
  simp only [Nat.card_sigma,Nat.card_prod]
  calc
    _ ≤ ∑ a : Width, ∑ P : Local a, ∑ _ : Top a, w.factorial * B := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro P _
      apply Finset.sum_le_sum
      intro Q _
      rw [hRelabel]
      exact Nat.mul_le_mul_left _ (hrow a P Q)
    _ ≤ ∑ _ : Width, 2*(T*(w.factorial*B)) := by
      apply Finset.sum_le_sum
      intro a _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,Nat.cast_id]
      exact Nat.mul_le_mul (hLocal a) (Nat.mul_le_mul_right _ (hTop a))
    _ = Nat.card Width*(2*(T*(w.factorial*B))) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,Nat.cast_id]
    _ ≤ (w+1)^2 * (2*(T*(w.factorial*B))) := Nat.mul_le_mul_right _ hWidth
    _ = _ := by dsimp [T,B]; ring

end Erdos1162
end M664

section M667
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

def SparseBlockBudgetTop (q : ℕ → ℕ) (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B),
      Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B)) ∧
        F (Nat.card (blockSystem U B)) (numberedGroup hB.Top hB.topNumbering)

private abbrev SparseBlockSources (q : ℕ → ℕ) (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) :=
  {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ SparseBlockBudgetTop q F w U}

private abbrev SparseBlockComponents (q : ℕ → ℕ) (r : ℕ) :=
  {R : Subgroup (Perm (Fin r)) // Nat.card R ≤ 2^(q r)}

private abbrev LabelledBlockTops (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) (s : ℕ) :=
  {Q : Subgroup (Perm (Fin s)) // IsPretransitive Q (Fin s) ∧ F s Q}

private abbrev SparseBlockChart (q : ℕ → ℕ) (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) :=
  Σ r : Fin (w+1), Σ s : Fin (w/2+1),
    SparseBlockComponents q r × LabelledBlockTops F s × (Fin w ≃ Fin r.val × Fin s.val)

private abbrev SparseBlockChart.wreath {q : ℕ → ℕ} {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    {w : ℕ} (c : SparseBlockChart q F w) :=
  WreathProduct c.2.2.1.val c.2.2.2.1.val (Fin c.2.1.val)

private def SparseBlockChart.decode {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} {w : ℕ} (c : SparseBlockChart q F w)
    (L : Subgroup c.wreath) : Subgroup (Perm (Fin w)) :=
  L.map (numberedWreathPermHom c.2.2.1.val c.2.2.2.1.val c.2.2.2.2)

private theorem sparseBlockChart_exists {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} {w : ℕ} (U : SparseBlockSources q F w) :
    ∃ (c : SparseBlockChart q F w) (L : Subgroup c.wreath),
      L.map WreathProduct.rightHom = ⊤ ∧ c.decode L = U.val ∧
        Group.rank L = Group.rank U.val := by
  obtain ⟨ht,x,B,hB,horder,hTop⟩ := U.property.2
  let := ht
  let r := Nat.card B
  let s := Nat.card (blockSystem U.val B)
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hr : r < w+1 := by simpa only [Nat.card_fin] using Nat.lt_succ_of_lt hB.card_lt_card
  have hs : s < w/2+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_comm, ← hprod]
    exact Nat.mul_le_mul_right _ hB.two_le_card
  obtain ⟨L,hTopL,e,hdecode,hRank⟩ := hB.exists_fin_wreath_chart
  let P : SparseBlockComponents q r :=
    ⟨hB.finBaseGroup, hB.card_finBaseGroup.trans_le horder⟩
  let Q : LabelledBlockTops F s :=
    ⟨numberedGroup hB.Top hB.topNumbering,inferInstance,hTop⟩

  let e₀ := Finite.equivFin (blockSystem U.val B)
  let τ := e₀.symm.trans hB.topNumbering
  let e₀Q := numberedGroupEquiv hB.Top e₀
  let eQ := numberedGroupEquiv hB.Top hB.topNumbering
  let t : hB.finTopGroup ≃* Q.val := e₀Q.symm.trans eQ
  have ht' (q : hB.finTopGroup) (j : Fin s) : τ (q • j) = t q • τ j := by
    obtain ⟨q,rfl⟩ := e₀Q.surjective q
    obtain ⟨j,rfl⟩ := e₀.surjective j
    change τ (toNumberedGroup hB.Top e₀ q • e₀ j) = eQ (e₀Q.symm (e₀Q q)) • τ (e₀ j)
    rw [toNumberedGroup_smul,MulEquiv.symm_apply_apply]
    simpa only [τ,eQ,Equiv.trans_apply,Equiv.symm_apply_apply,numberedGroupEquiv_apply] using
      (toNumberedGroup_smul (e := hB.topNumbering) q j).symm
  let R := WreathProduct.relabelEquiv (MulEquiv.refl hB.finBaseGroup) t τ ht'
  let σ := (Equiv.refl (Fin r)).prodCongr τ
  let e' := e.trans σ
  have hprojection : WreathProduct.rightHom.comp R.toMonoidHom =
      t.toMonoidHom.comp WreathProduct.rightHom := rfl
  have hdecode' : (numberedWreathPermHom P.val Q.val e').comp R.toMonoidHom =
      numberedWreathPermHom hB.finBaseGroup hB.finTopGroup e := by
    refine MonoidHom.ext fun a => Equiv.ext fun j => ?_
    change e'.symm (R a • e' j) = e.symm (a • e j)
    have hsmul : σ (a • e j) = R a • σ (e j) :=
      WreathProduct.prodCongr_smul_relabelEquiv (MulEquiv.refl _) t τ ht'
        (Equiv.refl (Fin r)) (fun _ _ => rfl) a (e j)
    rw [show e' j = σ (e j) by rfl,← hsmul]
    exact congrArg e.symm (σ.symm_apply_apply _)
  refine ⟨⟨⟨r,hr⟩,⟨s,hs⟩,P,Q,e'⟩,L.map R.toMonoidHom,?_,?_,?_⟩
  · rw [Subgroup.map_map,hprojection,← Subgroup.map_map,hTopL]
    exact Subgroup.map_top_of_surjective _ t.surjective
  · change (L.map R.toMonoidHom).map (numberedWreathPermHom P.val Q.val e') = U.val
    rwa [Subgroup.map_map,hdecode']
  · exact (Group.rank_congr (L.equivMapOfInjective R.toMonoidHom R.injective)).symm.trans hRank

private theorem card_sparseBlockSources_le {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} {w l C : ℕ} (hw : 0 < w)
    (hC : ∀ r > 0, q r ≤ C*r)
    (hSource : ∀ U : SparseBlockSources q F w, Group.rank U.val ≤ l)
    (hTop : ∀ s ≤ w/2, ∀ Q : LabelledBlockTops F s, Group.rank Q.val ≤ l) :
    Nat.card (SparseBlockSources q F w) ≤
      Nat.card (SparseBlockChart q F w)*2^(C*w*(l+l)) := by
  classical
  let Code := Σ c : SparseBlockChart q F w,
    {L : Subgroup c.wreath // L.map WreathProduct.rightHom = ⊤ ∧ Group.rank L ≤ l}
  choose chart subgroup htop hdecode hrank using fun U => sparseBlockChart_exists (q := q) (F := F) (w := w) U
  let encode (U : SparseBlockSources q F w) : Code :=
    ⟨chart U,subgroup U,htop U,(hrank U).trans_le (hSource U)⟩
  let decode (code : Code) := code.1.decode code.2.val
  have hi : Function.Injective encode := fun U V he =>
    Subtype.ext ((hdecode U).symm.trans ((congrArg decode he).trans (hdecode V)))
  have hc (c : SparseBlockChart q F w) :
      Nat.card {L : Subgroup c.wreath // L.map WreathProduct.rightHom = ⊤ ∧
          Group.rank L ≤ l} ≤ 2^(C*w*(l+l)) := by
    obtain ⟨r,s,R,Q,e⟩ := c
    have hprod : r.val*s.val = w := by
      simpa only [Nat.card_prod,Nat.card_fin] using (Nat.card_congr e).symm
    have hr : 0 < r.val := by
      by_contra! h
      have hzero : r.val = 0 := by omega
      rw [hzero,zero_mul] at hprod
      omega
    have ht := WreathProduct.card_subgroups_surjecting_right_le_base_power
      (D := R.val) (I := Fin s.val) (d := l) (hTop s.val (by omega) Q)
    rw [Nat.card_fin] at ht
    refine ht.trans ((Nat.pow_le_pow_left R.property _).trans ?_)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    calc
      q r.val * (s.val*(l+l)) ≤ (C*r.val) * (s.val*(l+l)) :=
        Nat.mul_le_mul_right _ (hC r.val hr)
      _ = C*(r.val*s.val)*(l+l) := by ring
      _ = C*w*(l+l) := by rw [hprod]
  refine (Nat.card_le_card_of_injective encode hi).trans ?_
  dsimp only [Code]
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum fun c _ => hc c).trans_eq (by simp [← Nat.card_eq_fintype_card])

private theorem card_point_chart_le_factorial (w r s : ℕ) :
    Nat.card (Fin w ≃ Fin r × Fin s) ≤ w.factorial := by
  classical
  rcases isEmpty_or_nonempty (Fin w ≃ Fin r × Fin s) with h | h
  · let := h
    simp
  · let e := Classical.choice h
    let p : (Fin w ≃ Fin r × Fin s) ≃ Perm (Fin w) := Equiv.equivCongr (Equiv.refl _) e.symm
    rw [Nat.card_congr p,Nat.card_perm,Nat.card_fin]

private theorem card_sparseBlockChart_le {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} (w : ℕ)
    (M T : ℝ) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hLocal : ∀ r ≤ w, (Nat.card (SparseBlockComponents q r):ℝ) ≤ M)
    (hTop : ∀ s ≤ w/2, (Nat.card (LabelledBlockTops F s):ℝ) ≤ T) :
    (Nat.card (SparseBlockChart q F w):ℝ) ≤ ((w:ℝ)+1)^2*w.factorial*M*T := by
  classical
  have hc (r : Fin (w+1)) (s : Fin (w/2+1)) :
      (Nat.card (SparseBlockComponents q r × LabelledBlockTops F s ×
        (Fin w ≃ Fin r.val × Fin s.val)):ℝ) ≤ w.factorial*M*T := by
    simp only [Nat.card_prod,Nat.cast_mul]
    have he : (Nat.card (Fin w ≃ Fin r.val × Fin s.val):ℝ) ≤ w.factorial :=
      by exact_mod_cast card_point_chart_le_factorial w r s
    calc
      _ ≤ M*(T*w.factorial) :=
        mul_le_mul (hLocal r (by omega)) (mul_le_mul (hTop s (by omega)) he (by positivity) hT)
          (by positivity) hM
      _ = _ := by ring
  dsimp only [SparseBlockChart]
  rw [Nat.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin (w+1), ∑ _ : Fin (w/2+1), w.factorial*M*T := by
      apply Finset.sum_le_sum
      intro r _
      rw [Nat.card_sigma,Nat.cast_sum]
      exact Finset.sum_le_sum fun s _ => hc r s
    _ = ((w:ℝ)+1)*((↑(w/2 : ℕ):ℝ)+1)*(w.factorial*M*T) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ ((w:ℝ)+1)*((w:ℝ)+1)*(w.factorial*M*T) := by
      have hs : (↑(w/2 : ℕ):ℝ) ≤ w := by exact_mod_cast Nat.div_le_self w 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hs])
        (by positivity)) (by positivity)
    _ = _ := by ring

private theorem smallBlockComponent_card_le_eventually {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w : ℕ in atTop, ∀ r ≤ w,
      (Nat.card (SparseBlockComponents q r):ℝ) ≤ (2:ℝ)^(ε*(w:ℝ)^2) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hq ε hε)
  let B := ∑ r ∈ Finset.range R, ((Nat.log 2 r+1)*r)*(q r)
  filter_upwards [eventually_ge_atTop (max 1 ⌈(B:ℝ)/ε⌉₊)] with w hw
  intro r hr
  let A := {K : Subgroup (Perm (Fin r)) // Group.rank K ≤ q r}
  let f (K : SparseBlockComponents q r) : A :=
    ⟨K.val,(rank_le_natLog_card K.val).trans
      ((Nat.log_mono_right K.property).trans_eq (Nat.log_pow (by decide) _))⟩
  have hf : Function.Injective f := fun K L h =>
    Subtype.ext (congrArg (fun k : A => k.val) h)
  have hcard := (Nat.card_le_card_of_injective f hf).trans
    (card_subgroup_rank_le_le_pow (Perm (Fin r)) (q r))
  rw [Nat.card_perm,Nat.card_fin] at hcard
  have hfac : r.factorial ≤ 2^((Nat.log 2 r+1)*r) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow r).trans
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) r).le _)
  have hNat := hcard.trans (Nat.pow_le_pow_left hfac (q r))
  rw [← pow_mul] at hNat
  apply (by exact_mod_cast hNat : (Nat.card (SparseBlockComponents q r):ℝ) ≤
    (2:ℝ)^(((Nat.log 2 r+1)*r)*(q r))).trans
  rw [← Real.rpow_natCast (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  by_cases h : R ≤ r
  · push_cast
    calc
      _ = ((q r:ℝ)*(Nat.log 2 r+1))*r := by ring
      _ ≤ ε*(r:ℝ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (hR r h) (Nat.cast_nonneg (α := ℝ) r)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 2) hε.le
  · have hB : ((Nat.log 2 r+1)*r)*(q r) ≤ B :=
      Finset.single_le_sum (f := fun j => ((Nat.log 2 j+1)*j)*(q j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (lt_of_not_ge h))
    have hw' : (B:ℝ)/ε ≤ w := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hw)
    have hεw := (div_le_iff₀ hε).mp hw'
    have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (le_max_left _ _).trans hw
    have hws : (w:ℝ) ≤ (w:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hw₁ (Nat.cast_nonneg (α := ℝ) w)]
    exact (by exact_mod_cast hB : _ ≤ (B:ℝ)).trans
      ((hεw.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hws hε.le))

private theorem exists_block_order_linear_bound {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q) :
    ∃ C : ℕ, 0 < C ∧ ∀ r > 0, q r ≤ C*r := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hq 1 zero_lt_one)
  let C := 1+∑ j ∈ Finset.range R, q j
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨C,hC,fun r hr => ?_⟩
  by_cases h : R ≤ r
  · have hlog : (1:ℝ) ≤ Nat.log 2 r+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have he := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (q r)) hlog).trans (hR r h)
    simp only [one_mul] at he
    have hn : q r ≤ r := by exact_mod_cast he
    exact hn.trans (Nat.le_mul_of_pos_left _ hC)
  · exact (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (lt_of_not_ge h))).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hr))

private theorem top_rank_le_at_smaller_degree
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} (hF : TransitiveFamilySublinearRank F)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w : ℕ in atTop, ∀ s ≤ w, ∀ Q : LabelledBlockTops F s,
      (Group.rank Q.val:ℝ) ≤ ε*w := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hF ε hε)
  filter_upwards [eventually_ge_atTop ⌈(S.factorial:ℝ)/ε⌉₊] with w hw
  intro s hsw Q
  by_cases hs : S ≤ s
  · exact (hS s hs Q.val Q.property.1 Q.property.2).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsw) hε.le)
  · have hcard : Nat.card Q.val ≤ S.factorial := Q.val.card_le_card_group.trans (by
      rw [Nat.card_perm,Nat.card_fin]
      exact Nat.factorial_le (by omega))
    have hl : Group.rank Q.val ≤ S.factorial := (rank_le_natLog_card Q.val).trans
      ((Nat.log_mono_right (hcard.trans S.factorial.lt_two_pow_self.le)).trans_eq
        (Nat.log_pow (by decide : 1 < 2) _))
    have hw' : (S.factorial:ℝ)/ε ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
    exact (by exact_mod_cast hl : (Group.rank Q.val:ℝ) ≤ S.factorial).trans
      (by simpa only [mul_comm] using (div_le_iff₀ hε).mp hw')

private theorem labelled_chart_overhead_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((w:ℝ)+1)^2*w.factorial ≤ (2:ℝ)^(ε*(w:ℝ)^2) := by
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono (fun n hn => by linarith)
  have hlog := hshift.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def
    (show (0:ℝ) < ε/6 by positivity))
  filter_upwards [hlog,eventually_ge_atTop 1] with w hlog hw
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hl : Real.logb 2 ((w:ℝ)+1) ≤ (ε/6)*((w:ℝ)+1) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_pos (show 0 < (w:ℝ)+1 by positivity)] using (le_abs_self _).trans hlog
  have hfact : (w.factorial:ℝ) ≤ ((w:ℝ)+1)^w := by
    exact_mod_cast (Nat.factorial_le_pow w).trans (Nat.pow_le_pow_left (Nat.le_succ w) _)
  calc
    _ ≤ ((w:ℝ)+1)^2*((w:ℝ)+1)^w := mul_le_mul_of_nonneg_left hfact (by positivity)
    _ = ((w:ℝ)+1)^(2+w) := (pow_add ..).symm
    _ = (2:ℝ)^(Real.logb 2 ((w:ℝ)+1)*(2+(w:ℝ))) := by
      rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      have hc : 2+(w:ℝ) = ((2+w:ℕ):ℝ) := by norm_cast
      rw [hc,Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply (mul_le_mul_of_nonneg_right hl (by positivity)).trans
      have h₁ : (ε/6)*((w:ℝ)+1) ≤ ε/3*(w:ℝ) := by nlinarith only [hw',hε]
      have h₂ : (2:ℝ)+w ≤ 3*w := by linarith
      calc
        _ ≤ (ε/3*(w:ℝ))*(3*w) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = _ := by ring

theorem sparse_block_budget_top_count_step {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hq : BlockOrderLogSublinear q)
    (hSource : TransitiveFamilySublinearRank (SparseBlockBudgetTop q F))
    (hTop : TransitiveFamilySublinearRank F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∀ s ≤ w/2, (Nat.card {Q : Subgroup (Perm (Fin s)) //
        IsPretransitive Q (Fin s) ∧ F s Q}:ℝ) ≤ T) →
      (Nat.card {U : Subgroup (Perm (Fin w)) //
        IsPretransitive U (Fin w) ∧ SparseBlockBudgetTop q F w U}:ℝ)
        ≤ T*(2:ℝ)^(ε*(w:ℝ)^2/2) := by
  obtain ⟨C,hC,hqC⟩ := exists_block_order_linear_bound hq
  let δ := ε/(16*(C:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let l (w : ℕ) := ⌈δ*w⌉₊
  filter_upwards [hSource δ hδ,top_rank_le_at_smaller_degree hTop δ hδ,
    labelled_chart_overhead_eventually (ε/8) (by positivity),
    smallBlockComponent_card_le_eventually hq (ε/8) (by positivity),
    eventually_ge_atTop (max 1 ⌈1/δ⌉₊)] with w hgen htopgen hfac hLocal hw
  intro T hT htCount
  have hpos : 0 < w := (le_max_left _ _).trans hw
  have hwδ : (1:ℝ)/δ ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hw)
  have hδw : 1 ≤ δ*w := by nlinarith only [(div_le_iff₀ hδ).mp hwδ]
  have hl : (l w:ℝ) ≤ δ*w+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hSource' (U : SparseBlockSources q F w) : Group.rank U.val ≤ l w :=
    Nat.cast_le.mp ((hgen U.val U.property.1 U.property.2).trans (Nat.le_ceil _))
  have hTop' (s : ℕ) (hs : s ≤ w/2) (Q : LabelledBlockTops F s) : Group.rank Q.val ≤ l w :=
    Nat.cast_le.mp ((htopgen s (hs.trans (Nat.div_le_self _ _)) Q).trans (Nat.le_ceil _))
  have hδ' : 4*(C:ℝ)*δ = ε/4 := by dsimp [δ]; field_simp; ring
  have hpow : (2:ℝ)^(C*w*(l w+l w)) ≤ (2:ℝ)^(ε/4*(w:ℝ)^2) := by
    rw [← Real.rpow_natCast (2:ℝ) (C*w*(l w+l w))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (show (l w:ℝ)+l w ≤ 4*(δ*w) by linarith only [hl,hδw])
      (show 0 ≤ (C:ℝ)*w by positivity)
    calc
      _ ≤ (C:ℝ)*w*(4*(δ*w)) := hmul
      _ = ε/4*(w:ℝ)^2 := by rw [← hδ']; ring
  let M := (2:ℝ)^(ε/8*(w:ℝ)^2)
  let E := (2:ℝ)^(ε/4*(w:ℝ)^2)
  have hmodel : (Nat.card (SparseBlockSources q F w):ℝ) ≤
      (Nat.card (SparseBlockChart q F w):ℝ)*(2:ℝ)^(C*w*(l w+l w)) := by
    exact_mod_cast card_sparseBlockSources_le (l := l w) hpos hqC hSource' hTop'
  calc
    _ ≤ _ := hmodel
    _ ≤ (((w:ℝ)+1)^2*w.factorial*M*T)*(2:ℝ)^(C*w*(l w+l w)) :=
      mul_le_mul_of_nonneg_right
        (card_sparseBlockChart_le w M T (by positivity) hT hLocal htCount) (by positivity)
    _ ≤ (E*T)*E := by
      have hM : M*M = E := by
        dsimp only [M,E]
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      rw [← hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hT
    _ = T*(2:ℝ)^(ε*(w:ℝ)^2/2) := by
      rw [show E*T*E=T*(E*E) by ring]
      dsimp only [E]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring

end Erdos1162
end M667

section M724
open Equiv MulAction

namespace Erdos1162

private theorem four_involution_of_no_fixed_point (g : Perm (Fin 4))
    (hsq : g^2 = 1) (hfixed : ∀ x, g x ≠ x) : g ∈ kleinBlock := by
  have hor : ∀ σ : Perm (Fin 4), σ^2 = 1 → (∀ x, σ x ≠ x) →
      σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
    decide +kernel
  rcases hor g hsq hfixed with rfl | rfl | rfl
  · exact mem_kleinBlock_of_double_swap (by decide)
  · exact mem_kleinBlock_of_double_swap (by decide)
  · exact mem_kleinBlock_of_double_swap (by decide)

theorem binary_four_conjugate_or_cyclic (U : Subgroup (Perm (Fin 4)))
    (hU : IsPGroup 2 U) [IsPretransitive U (Fin 4)] :
    (∃ e : Perm (Fin 4), U.map (MulAut.conj e).toMonoidHom = dihedralBlock) ∨
      U = kleinBlock ∨ IsCyclic U := by
  have hle := BinaryNormalF.card_le_eight_of_isPGroup_degree_four U hU
  have hdiv : 4 ∣ Nat.card U := by
    have h := (stabilizer U (0 : Fin 4)).index_dvd_card
    rwa [index_stabilizer_of_transitive U (0 : Fin 4), Nat.card_fin] at h
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hcases : Nat.card U = 4 ∨ Nat.card U = 8 := by omega
  rcases hcases with hcard | hcard
  · by_cases hsq : ∀ g : U, g^2 = 1
    · right
      left
      have hk : U ≤ kleinBlock := by
        intro σ hσ
        by_cases hδ : σ = 1
        · exact hδ ▸ kleinBlock.one_mem
        apply four_involution_of_no_fixed_point σ (congrArg Subtype.val (hsq ⟨σ,hσ⟩))
        intro x hx
        let K := stabilizer U x
        have hi : K.index = 4 := by rw [index_stabilizer_of_transitive U x,Nat.card_fin]
        have hc := K.index_mul_card
        rw [hi,hcard] at hc
        have hk1 : Nat.card K = 1 := by omega
        have hb : K = ⊥ := Subgroup.eq_bot_of_card_eq K hk1
        have hm : (⟨σ,hσ⟩ : U) ∈ K := hx
        have hm' : (⟨σ,hσ⟩ : U) ∈ (⊥ : Subgroup U) := hb ▸ hm
        have hσone : (⟨σ,hσ⟩ : U) = 1 := Subgroup.mem_bot.mp hm'
        exact hδ (congrArg (fun g : U => g.val) hσone)
      exact Subgroup.eq_of_le_of_card_ge hk (by rw [hcard,card_kleinBlock])
    · right
      right
      push Not at hsq
      obtain ⟨g,hg⟩ := hsq
      have hd := orderOf_dvd_natCard g
      rw [hcard] at hd
      have horder : orderOf g = 4 := by
        by_contra hn
        have hd2 : orderOf g ∣ 2 := by
          have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
          interval_cases h : orderOf g <;> simp_all
        exact hg (orderOf_dvd_iff_pow_eq_one.mp hd2)
      exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g,horder.trans hcard.symm⟩
  · left
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd : Nat.card dihedralBlock = 8 := card_profileOrbitNormalizer (0 : Fin 6)
    let P : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard U (by
      rw [hcard,Nat.card_perm,Nat.card_fin]
      decide +kernel)
    let Q : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard dihedralBlock (by
      rw [hd,Nat.card_perm,Nat.card_fin]
      decide +kernel)
    obtain ⟨e,he⟩ := exists_smul_eq (Perm (Fin 4)) P Q
    exact ⟨e,congrArg Sylow.toSubgroup he⟩

def binaryOrbitChartMap {n w : ℕ} {H : Subgroup (Perm (Fin n))} {x : Fin n}
    (e : orbit H x ≃ Fin w) : H →* Perm (Fin w) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (orbit H x))

theorem binaryOrbitChart_mark {n w : ℕ} {H : Subgroup (Perm (Fin n))} {x : Fin n}
    (e : orbit H x ≃ Fin w) :
    IsPretransitive (binaryOrbitChartMap e).range (Fin w) ∧
      ∃ u : Fin w ↪ Fin n, x ∈ Set.range u ∧ InducesLocalAction H u (binaryOrbitChartMap e).range := by
  let ρ := binaryOrbitChartMap e
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have h (g : H) (i : Fin w) : g.val (u i) = u (ρ g i) := by
    change g.val (e.symm i).val = (e.symm (e (g • e.symm i))).val
    rw [e.symm_apply_apply]
    rfl
  refine ⟨⟨?_⟩,u,⟨e ⟨x,mem_orbit_self x⟩,?_⟩,?_,?_⟩
  · intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq H (e.symm i) (e.symm j)
    refine ⟨ρ.rangeRestrict g,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  · change (e.symm (e ⟨x,mem_orbit_self x⟩)).val = x
    rw [e.symm_apply_apply]
  · intro g hg
    let k : H := ⟨g,hg⟩
    exact ⟨ρ.rangeRestrict k,h k⟩
  · intro p
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective p
    exact ⟨g.val,g.property,h g⟩

theorem noncritical_binary_has_cyclic_four_or_larger_orbit {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : IsDirectNoncriticalBinary H) :
    HasCyclicTransitiveOrbit 4 H ∨ ∃ x : Fin n, 8 ≤ Nat.card (orbit H x) ∧
      ¬ ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
        i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group := by
  by_contra! h
  apply hH.2
  intro x
  by_cases hwide : 8 ≤ Nat.card (orbit H x)
  · exact h.2 x hwide
  obtain ⟨k,hk⟩ := hH.1.1.card_orbit x
  have hlt : Nat.card (orbit H x) < 8 := Nat.lt_of_not_ge hwide
  have hklt : k < 3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk]
    exact hlt
  obtain ⟨g,hg⟩ := hH.1.2 x
  let p : orbit H x := ⟨x,mem_orbit_self x⟩
  let q : orbit H x := g • p
  have hpq : p ≠ q := fun he => hg (congrArg Subtype.val he).symm
  let : Nontrivial (orbit H x) := ⟨⟨p,q,hpq⟩⟩
  have hcard : Nat.card (orbit H x) = 2 ∨ Nat.card (orbit H x) = 4 := by
    let : Fintype (orbit H x) := Fintype.ofFinite _
    have hpos : 1 < Nat.card (orbit H x) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0,pow_zero] at hk
      exact (Nat.ne_of_gt hpos) hk
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  rcases hcard with hc | hc
  · let e := Finite.equivFinOfCardEq hc
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 2) := hU
    have hd : 2 ∣ Nat.card U := by
      have hi := (stabilizer U (0 : Fin 2)).index_dvd_card
      rwa [index_stabilizer_of_transitive U (0 : Fin 2),Nat.card_fin] at hi
    have htop : Nat.card (⊤ : Subgroup (Perm (Fin 2))) = 2 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_perm,Nat.card_fin]
      decide
    have ht : U = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [htop]
      exact Nat.le_of_dvd Nat.card_pos hd
    refine ⟨2,u,by decide,hu,?_⟩
    change InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 2)))
    exact ht ▸ hmark
  · let e := Finite.equivFinOfCardEq hc
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 4) := hU
    have hbinary : IsPGroup 2 U :=
      hH.1.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    rcases binary_four_conjugate_or_cyclic U hbinary with ⟨d,hd⟩ | hk | hcyclic
    · obtain ⟨_,v,hv,hD⟩ := binaryOrbitChart_mark (e.trans d)
      have heq : (binaryOrbitChartMap (e.trans d)).range = dihedralBlock := by
        change ((MulAut.conj d).toMonoidHom.comp (binaryOrbitChartMap e)).range = _
        rwa [MonoidHom.range_comp]
      refine ⟨0,v,by decide,hv,?_⟩
      change InducesLocalAction H v dihedralBlock
      exact heq ▸ hD
    · refine ⟨1,u,by decide,hu,?_⟩
      change InducesLocalAction H u kleinBlock
      exact hk ▸ hmark
    · exact False.elim (h.1 ⟨U,⟨hU,hcyclic⟩,u,hmark⟩)

end Erdos1162
end M724

section M734
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem regularCyclicFourSupport_of_local_action {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin 4))} [IsPretransitive U (Fin 4)] [IsCyclic U]
    {u : Fin 4 ↪ Fin n} (hu : InducesLocalAction H u U) :
    IsRegularCyclicFourSupport H (Set.range u) := by
  classical
  let : CommGroup U := IsCyclic.commGroup
  have hCard := BinaryNormalF.degreeFour_card_eq_four_of_commutative U
  let e : MulZMod4 ≃* U := mulEquivOfCyclicCardEq (natCard_mulZMod4.trans hCard.symm)
  let v (g : U) : Fin 4 := g.val 0
  have hv : Function.Surjective v := fun j => MulAction.exists_smul_eq U 0 j
  let : Fintype U := Fintype.ofFinite U
  have hCards : Fintype.card U = Fintype.card (Fin 4) := by
    rw [← Nat.card_eq_fintype_card,hCard,Fintype.card_fin]
  let j : U ≃ Fin 4 := Equiv.ofBijective v
    ((Fintype.bijective_iff_surjective_and_card v).2 ⟨hv,hCards⟩)
  let w := (e.toEquiv.trans j).toEmbedding.trans u
  refine ⟨w,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨j (e z),rfl⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨z,hz⟩ := (e.toEquiv.trans j).surjective i
      exact ⟨z,congrArg u hz⟩
  · intro g hg
    obtain ⟨l,hl⟩ := hu.1 g hg
    refine ⟨e.symm l,fun z => ?_⟩
    change g (u ((e z).val 0)) = u ((e (e.symm l * z)).val 0)
    rw [map_mul,e.apply_symm_apply]
    exact hl ((e z).val 0)
  · intro t
    obtain ⟨g,hg,hl⟩ := hu.2 (e t)
    refine ⟨g,hg,fun z => ?_⟩
    change g (u ((e z).val 0)) = u ((e (t*z)).val 0)
    rw [map_mul]
    exact hl ((e z).val 0)

theorem exists_regularCyclicFourSupport_of_hasCyclicTransitiveOrbit {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : HasCyclicTransitiveOrbit 4 H) :
    ∃ S, IsRegularCyclicFourSupport H S := by
  obtain ⟨U,⟨ht,hc⟩,u,hu⟩ := h
  let := ht
  let := hc
  exact ⟨Set.range u,regularCyclicFourSupport_of_local_action hu⟩

theorem regularCyclicFourSupports_count_residual {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasCyclicTransitiveOrbit 4 H) (hsmall : ¬ HasLargeCyclicFourPacket H) :
    0 < Nat.card (regularCyclicFourSupports H) ∧
      Nat.card (regularCyclicFourSupports H) < 64*(Nat.log 2 n+1) := by
  obtain ⟨S,hS⟩ := exists_regularCyclicFourSupport_of_hasCyclicTransitiveOrbit h
  let : Nonempty (regularCyclicFourSupports H) := ⟨⟨S,hS⟩⟩
  exact ⟨Nat.card_pos,regularCyclicFourSupports_card_lt_of_not_large H hsmall⟩

end Erdos1162
end M734

section M741
open Equiv Filter

namespace Erdos1162

theorem odd_short_comparator_polynomial {v w D d : ℕ} (hv : v + 2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (C : Subgroup (Perm (Fin v)))
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D * (b + 1)^d * Nat.card (OrbitQuotientMap J C)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let i := Fin.castLEEmb (show v ≤ w - 1 by omega)
  let f := (Perm.viaEmbeddingHom i).comp C.subtype
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp C.subtype_injective
  let x : Fin (w - 1) := ⟨v, by omega⟩
  have hx : x ∉ Set.range i := by
    rintro ⟨y, hy⟩
    have h : y.val = v := congrArg Fin.val hy
    exact (Nat.ne_of_lt y.isLt) h
  have hpre := subgroupFamilyRatio_le_marked_predecessor (D := D) (d := d)
    (show 0 < w by omega) U f.range (fun _ => HasCommonFixedPoint) (by
      rintro n H ⟨u, hu⟩
      refine ⟨u x, fun g hg => ?_⟩
      obtain ⟨l, hl⟩ := hu.1 g hg
      obtain ⟨c, hc⟩ := l.property
      rw [hl x, ← hc]
      exact congrArg u (Perm.viaEmbedding_apply_of_notMem c.val i x hx)) (by
      intro b J
      exact (hcomp b J).trans (Nat.mul_le_mul_left _
        (orbitQuotientMap_card_le_of_surjective J (MonoidHom.ofInjective hf).symm.toMonoidHom
          (MonoidHom.ofInjective hf).symm.surjective)))
  exact odd_forward_row_of_even_predecessor _ _ _ (fun n => familyRatio_nonneg n _)
    (w+d+3) (64*(D:ℝ)) (by positivity) (hpre.mono fun _ h _ => h)
    even_common_fixed_point_polynomial

end Erdos1162
end M741

section M758
open Equiv Filter MulAction

namespace Erdos1162

def DirectBoundedBinaryError (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff W H ∧ IsDirectNoncriticalBinary H

theorem card_direct_odd_zeroDefect_singleton_le (b W : ℕ) (hodd : Odd (b+1)) :
    Nat.card {H : Subgroup (Perm (Fin (b+1))) // IsDirectOddZeroDefectBinaryError W H ∧
      0 < actualOrbitCount H 1} ≤ (b+1) *
        Nat.card {J : Subgroup (Perm (Fin b)) // DirectBoundedBinaryError W J} := by
  let A := {H : Subgroup (Perm (Fin (b+1))) // IsDirectOddZeroDefectBinaryError W H ∧
    0 < actualOrbitCount H 1}
  let B := {H : Subgroup (Perm (Fin (b+1))) // HasOrbitCutoff W H ∧ IsPGroup 2 H ∧
    ∃ a : Fin (b+1), (∀ g : H, g.val a = a) ∧
      (∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x) ∧ HasNoncriticalMovingOrbitOutside a H}
  let f (H : A) : B := ⟨H.val, by
    obtain ⟨⟨hcut,hfit,hzero,hcrit⟩,hsingle⟩ := H.property
    obtain ⟨hbin,a,ha,hu⟩ := hfit.binary_uniqueFixedPoint_of_odd_zero_defect hodd hzero hsingle
    obtain ⟨x,hx,_,hbad⟩ := exists_uncovered_binary_movingPoint hfit hcrit
    have hxa : x ≠ a := by
      intro he
      subst x
      let : Fintype (orbit H.val a) := Fintype.ofFinite _
      have hf : a ∈ fixedPoints H.val (Fin (b+1)) := mem_fixedPoints.mpr ha
      have hc : Fintype.card (orbit H.val a) = 1 :=
        (mem_fixedPoints_iff_card_orbit_eq_one (M := H.val) (a := a)).mp hf
      rw [Nat.card_eq_fintype_card,hc] at hx
      exact (lt_irrefl _ hx).elim
    exact ⟨hcut,hbin,a,ha,hu,x,hxa,hbad⟩⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun H : B => H.val) h)
  have h := card_singleton_noncriticalBinary_le b W
  have hc : Nat.card {J : Subgroup (Perm (Fin b)) // IsDirectNoncriticalBinary J ∧ HasOrbitCutoff W J} =
      Nat.card {J : Subgroup (Perm (Fin b)) // DirectBoundedBinaryError W J} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))
  rw [hc] at h
  exact (Nat.card_le_card_of_injective f hf).trans h

theorem direct_odd_zeroDefect_singleton_polynomial (W : ℕ)
    (hP : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound
      (fun _ H => IsDirectOddZeroDefectBinaryError W H ∧ 0 < actualOrbitCount H 1) := by
  apply odd_family_polynomial_of_predecessor_card_le
    (fun _ H => DirectBoundedBinaryError W H) _ 1 1 ?_ hP
  filter_upwards [eventually_ge_atTop 1] with n hn hodd
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = b+1 := ⟨n-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have hcard := card_direct_odd_zeroDefect_singleton_le b W hodd
  apply hcard.trans
  simp only [pow_one, one_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Erdos1162
end M758

section M760
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem short_local_axis_even_polynomial {w : ℕ} (hw : 0 < w)
    (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (p : U →* Perm (Fin (w-1))) (hp : p.ker ≤ N) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalActionOverAxis H u U N) := by
  apply EvenFamilyPolynomialForwardBound.of_exponential_average
    (C := 64 * (2 : ℝ)^(w+4)) (c := 1/16) (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (max w 2),
    eventually_shifted_pow_le_mul_two_rpow 1 (w+4) (c := 1/8) (by norm_num)]
    with n hn hpoly
  intro hEven
  replace hpoly : ((n+1:ℕ):ℝ)^(w+4)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(w+4)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  let b := n-w
  let m := n-1
  have hnb : b+w = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hmb : b+(w-1) = m := by dsimp [b,m]; omega
  have hodd : m % 2 = 1 := by
    obtain ⟨k,hk⟩ := hEven
    dsimp [m]
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalActionOverAxis H u U N
  have hc : Nat.card {H : Subgroup (Perm (Fin n)) // P n H} ≤
      n.descFactorial w * Nat.card (Subgroup (Perm (Fin m))) := by
    have h := card_local_actions_over_axis_le b w (w-1) U N p hp
    rwa [hmb, hnb] at h
  have hbench : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      64 * ((n+1:ℕ):ℝ)^3 * (2:ℝ)^(-(1/8:ℝ)*n) := by
    have he : (m : ℝ) + 2 = ((n+1:ℕ):ℝ) := by
      rw [← hm]
      push_cast
      ring
    have h := benchmark_predecessor_div_le_parity m
    rw [hm, he, hodd, Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))
  have hmark : (n.descFactorial w : ℝ) ≤ ((n+1:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow n w).trans (Nat.pow_le_pow_left (by omega) _)
  have hlead : subgroupFamilyRatio n (P n) ≤
      ((n+1:ℕ):ℝ)^w * (subgroupCountBenchmark m / subgroupCountBenchmark n) *
        subgroupFamilyRatio m (fun _ => True) := by
    have hcount : (Nat.card {H : Subgroup (Perm (Fin n)) // P n H} : ℝ) ≤
        ((n+1:ℕ):ℝ)^w * Nat.card (Subgroup (Perm (Fin m))) := by
      have hcast : (Nat.card {H : Subgroup (Perm (Fin n)) // P n H} : ℝ) ≤
          (n.descFactorial w : ℝ) * Nat.card (Subgroup (Perm (Fin m))) := by
        exact_mod_cast hc
      exact hcast.trans (mul_le_mul_of_nonneg_right hmark (by positivity))
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans_eq
    simp only [subgroupFamilyRatio, Nat.card_subtype_true]
    field_simp [ne_of_gt (subgroupCountBenchmark_pos m)]
  have hcoef : ((n+1:ℕ):ℝ)^w * (64 * ((n+1:ℕ):ℝ)^3 * (2:ℝ)^(-(1/8:ℝ)*n)) ≤
      64 * (2:ℝ)^(w+4) * (2:ℝ)^(-(1/16:ℝ)*n) / n := by
    apply (le_div_iff₀ hnR).mpr
    calc
      _ ≤ ((n+1:ℕ):ℝ)^w * (64 * ((n+1:ℕ):ℝ)^3 * (2:ℝ)^(-(1/8:ℝ)*n)) *
          ((n+1:ℕ):ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (show n ≤ n+1 by omega)
      _ = 64 * (((n+1:ℕ):ℝ)^(w+4) * (2:ℝ)^(-(1/8:ℝ)*n)) := by
        rw [show w+4 = w+3+1 by omega, pow_succ, pow_add]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ) ≤ 64)
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, ← mul_assoc,
          show (1/8:ℝ)/2 = 1/16 by norm_num] using h
  have hmRatio : subgroupFamilyRatio m (fun _ => True) ≤
      ∑ i ∈ Finset.range n, subgroupFamilyRatio i (fun _ => True) :=
    Finset.single_le_sum (f := fun i => subgroupFamilyRatio i (fun _ => True))
      (fun i _ => familyRatio_nonneg i _) (Finset.mem_range.mpr (by omega))
  exact hlead.trans (mul_le_mul ((mul_le_mul_of_nonneg_left hbench (by positivity)).trans hcoef)
    hmRatio (familyRatio_nonneg m _) (by positivity))

def HasShortAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n),
    InducesLocalAction H u U ∧
      ∃ p : U →* Perm (Fin 7), p.ker ≤ localKernel H u U

theorem degree_eight_short_axis_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasShortAxisEight H) := by
  let (U : Subgroup (Perm (Fin 8))) : Finite (U →* Perm (Fin 7)) :=
    Finite.of_injective (fun f : U →* Perm (Fin 7) => (f : U → Perm (Fin 7)))
      DFunLike.coe_injective
  let T := Σ U : Subgroup (Perm (Fin 8)), U →* Perm (Fin 7)
  let : Finite T := inferInstanceAs (Finite (Σ U : Subgroup (Perm (Fin 8)), U →* Perm (Fin 7)))
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalActionOverAxis H u t.1 t.2.ker
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) :=
    short_local_axis_even_polynomial (by decide : 0 < 8) t.1 t.2.ker t.2 le_rfl
  apply (even_family_polynomial_exists_finite P hrow).mono
  intro n _ H h
  obtain ⟨U, u, hU, p, hp⟩ := h
  exact ⟨⟨U,p⟩,u,hU,hp⟩

theorem hasShortAxisEight_of_quotient_action {n v : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hv : v ≤ 7)
    (f : (U ⧸ N) →* Perm (Fin v)) (hf : Function.Injective f) : HasShortAxisEight H := by
  let j : Fin v ↪ Fin 7 := Fin.castLEEmb hv
  let g := (Perm.viaEmbeddingHom j).comp f
  have hg : Function.Injective g := (Perm.viaEmbeddingHom_injective j).comp hf
  refine ⟨U, u, hu, g.comp (QuotientGroup.mk' N), ?_⟩
  intro a ha
  have h : g (QuotientGroup.mk' N a) = 1 := ha
  rw [← map_one g] at h
  exact hN ((QuotientGroup.eq_one_iff a).mp (hg h))

theorem hasShortAxisEight_of_quotient_card_le {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hd : Nat.card (U ⧸ N) ≤ 7) : HasShortAxisEight H := by
  let Q := U ⧸ N
  let e := Finite.equivFin Q
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q Q)
  exact hasShortAxisEight_of_quotient_action H U u hu N hN hd f
    (e.permCongrHom.injective.comp (MulAction.toPerm_injective (α := Q) (β := Q)))

end Erdos1162
end M760

section M785
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local instance finiteCyclicAxisMonoidHom {A B : Type} [Monoid A] [Monoid B]
    [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

def HasCyclicQuotient {U : Type} [Group U] (N : Subgroup U) : Prop :=
  ∃ hN : N.Normal, letI := hN; IsCyclic (U ⧸ N)

abbrev HasCyclicLocalAxis {n w : ℕ} (H : Subgroup (Perm (Fin n))) (u : Fin w ↪ Fin n)
    (U : Subgroup (Perm (Fin w))) : Prop :=
  HasCyclicQuotient (localKernel H u U)

private abbrev CyclicAxes (U : Type) [Group U] :=
  {N : {N : Subgroup U // N.Normal} // letI := N.property; IsCyclic (U ⧸ N.val)}

private abbrev CyclicAxisQuotientMap (J U : Type) [Group J] [Group U] :=
  Σ N : CyclicAxes U, letI := N.val.property
    {f : J →* U ⧸ N.val.val // Function.Surjective f}

private theorem cyclic_axis_quotient_maps_le {b w : ℕ} (J : Subgroup (Perm (Fin b)))
    (U : Subgroup (Perm (Fin w))) :
    (Nat.card (CyclicAxisQuotientMap J U) : ℝ) ≤
      Nat.card (CyclicAxes U) * (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  classical
  let : Fintype (CyclicAxes U) := Fintype.ofFinite _
  rw [CyclicAxisQuotientMap, Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : CyclicAxes U, (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
      apply Finset.sum_le_sum
      intro N _
      let : N.val.val.Normal := N.val.property
      let : IsCyclic (U ⧸ N.val.val) := N.property
      exact cyclic_orbit_axis_maps_le J N.val.val
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private theorem card_induced_cyclic_axis_le {b w : ℕ} (u : Fin w ↪ Fin (b+w))
    (U : Subgroup (Perm (Fin w))) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U} ≤
        ∑ J : Subgroup (Perm (Fin b)), Nat.card (CyclicAxisQuotientMap J U) := by
  classical
  let E := (Equiv.sigmaCongrRight (fun J : Subgroup (Perm (Fin b)) =>
    orbitQuotientMapEquivFibre (L := U) J)).trans (inducedLocalActionEquiv u U)
  have he (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      localKernel (E y).val u U = y.2.1.val :=
    (inducedLocalActionEquiv_localKernel u U _).trans (orbitQuotientMapEquivFibre_goursatSnd y.2)
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U}
  let target (x : Src) := E.symm ⟨x.val,x.property.1⟩
  have hc (x : Src) : HasCyclicQuotient (target x).2.1.val := by
    have h := he (target x)
    change localKernel (E (E.symm ⟨x.val,x.property.1⟩)).val u U = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h ▸ x.property.2
  let mark (x : Src) : Σ J : Subgroup (Perm (Fin b)), CyclicAxisQuotientMap J U :=
    ⟨(target x).1,⟨⟨(target x).2.1,(hc x).choose_spec⟩,(target x).2.2⟩⟩
  let forget (y : Σ J : Subgroup (Perm (Fin b)), CyclicAxisQuotientMap J U) :
      Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U :=
    ⟨y.1,y.2.1.val,y.2.2⟩
  have hi : Function.Injective mark := by
    intro x y h
    have ht : target x = target y := congrArg forget h
    exact Subtype.ext (congrArg (fun H : {H // InducesLocalAction H u U} => H.val)
      (E.symm.injective ht))
  simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective mark hi

private theorem card_subgroups_with_cyclic_local_axis_le {b w : ℕ}
    (U : Subgroup (Perm (Fin w))) :
    (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U} : ℝ) ≤
      ((b+w).descFactorial w : ℝ) *
        (Nat.card (CyclicAxes U) * (2 : ℝ) ^ ((8 / 15 : ℝ) * b)) *
        Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U}
  let Rows (u : Fin w ↪ Fin (b+w)) := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U}
  let mark (H : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨H.property.choose,H.val,H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ u : Fin w ↪ Fin (b+w), Rows u => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ u, (Nat.card (Rows u) : ℝ) := by exact_mod_cast hcount
  apply hreal.trans
  let B : ℝ := Nat.card (CyclicAxes U) * (2 : ℝ) ^ ((8 / 15 : ℝ) * b)
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), ∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (CyclicAxisQuotientMap J U) : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      exact_mod_cast card_induced_cyclic_axis_le u U
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), ∑ _ : Subgroup (Perm (Fin b)), B :=
      Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun J _ => cyclic_axis_quotient_maps_le J U))
    _ = _ := by
      simp only [B, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card (α := Fin w ↪ Fin (b+w)),
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      ring

theorem cyclic_local_axis_even_polynomial {w : ℕ} (hw : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U) := by
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U
  let D : ℝ := Nat.card (CyclicAxes U)
  have hwR : (3 : ℝ) ≤ (w / 2 : ℕ) := by
    exact_mod_cast (show 3 ≤ w / 2 by omega)
  obtain ⟨K,hK,hrow⟩ := strict_width_cold_budget w D (8 / 15)
    (by dsimp [D]; positivity) (by linarith)
  have hrec : ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+w) (P (b+w)) ≤
      K*(2:ℝ)^(-(1/64:ℝ)*b)*subgroupFamilyRatio b (fun _ => True) := by
    filter_upwards [hrow] with b hb
    have hexp : (2:ℝ)^(-((((w/2:ℕ):ℝ)/4-8/15)/2)*b) ≤
        (2:ℝ)^(-(1/64:ℝ)*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith
    rw [show subgroupFamilyRatio b (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin b))) : ℝ)/subgroupCountBenchmark b by
        simp [subgroupFamilyRatio]]
    apply (div_le_div_of_nonneg_right
      (card_subgroups_with_cyclic_local_axis_le U) (subgroupCountBenchmark_pos _).le).trans
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
  intro k
  refine ⟨K*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrec, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 1 k (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b < n+1 := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hsum : subgroupFamilyRatio b (fun _ => True) ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr hbn)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hhalf : (2:ℝ)^(-((1/128:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpoly.trans
    simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf
  change subgroupFamilyRatio (b+w) (P (b+w)) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

def HasCyclicAxisTransitiveOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), IsPretransitive U (Fin w) ∧
    ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U

theorem bounded_cyclic_axis_transitive_orbit_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H) := by
  let T := Σ w : {w : Fin W // 6 ≤ w.val}, Subgroup (Perm (Fin w.val.val))
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u t.2 ∧ HasCyclicLocalAxis H u t.2
  have hrows := even_family_polynomial_exists_finite P
    (fun t => cyclic_local_axis_even_polynomial t.1.property t.2)
  apply hrows.mono
  intro n _ H hH
  obtain ⟨w,hw,hW,U,_,u,hu,hc⟩ := hH
  exact ⟨⟨⟨⟨w,hW⟩,hw⟩,U⟩,u,hu,hc⟩

end Erdos1162
end M785

section M834
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem exists_triple_orbit_support {n t : ℕ} (H : Subgroup (Perm (Fin n)))
    (ht : actualOrbitCount H 3 = t) :
    ∃ (u : Fin (3*t) ↪ Fin n) (o : Fin t → orbitRel.Quotient H (Fin n))
      (e : ∀ i, Fin 3 ≃ (o i).orbit),
      (∀ i x, u (equalBlockLabel 3 t ⟨i, x⟩) = (e i x).val) ∧
      (∀ x : Fin n, x ∈ Set.range u ↔
        Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient H (Fin n))) = 3) := by
  classical
  let I := orbitRel.Quotient H (Fin n)
  let T := {o : I // Nat.card o.orbit = 3}
  let a : Fin t ≃ T := (Finite.equivFinOfCardEq (show Nat.card T = t from ht)).symm
  let e (i : Fin t) : Fin 3 ≃ (a i).val.orbit :=
    (Finite.equivFinOfCardEq (a i).property).symm
  let label (p : Σ _ : Fin t, Fin 3) : Fin n := (e p.1 p.2).val
  have hlabel (i : Fin t) (x : Fin 3) : (Quotient.mk'' (label ⟨i, x⟩) : I) = (a i).val :=
    orbitRel.Quotient.mem_orbit.mp (e i x).property
  have hinj : Function.Injective label := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := a.injective (Subtype.ext ((hlabel i x).symm.trans
      ((congrArg (fun z : Fin n => (Quotient.mk'' z : I)) h).trans (hlabel j y))))
    subst j
    have hxy : x = y := (e i).injective (Subtype.ext h)
    cases hxy
    rfl
  let u := (equalBlockLabel 3 t).symm.toEmbedding.trans ⟨label, hinj⟩
  have hu (i : Fin t) (x : Fin 3) : u (equalBlockLabel 3 t ⟨i, x⟩) = label ⟨i, x⟩ := by
    change label ((equalBlockLabel 3 t).symm (equalBlockLabel 3 t ⟨i, x⟩)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨u, fun i => (a i).val, e, hu, ?_⟩
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := (equalBlockLabel 3 t).surjective y
    rw [hu, hlabel]
    exact (a i).property
  · intro hx
    let c : T := ⟨Quotient.mk'' x, hx⟩
    obtain ⟨i, hi⟩ := a.surjective c
    have hx' : x ∈ (a i).val.orbit :=
      orbitRel.Quotient.mem_orbit.mpr (congrArg Subtype.val hi).symm
    obtain ⟨j, hj⟩ := (e i).surjective ⟨x, hx'⟩
    refine ⟨equalBlockLabel 3 t ⟨i, j⟩, ?_⟩
    rw [hu]
    exact congrArg Subtype.val hj

private theorem sign_coordinate_square_eq_one (v : Multiplicative (Fin 1 → ZMod 2)) :
    v^2 = 1 := by
  rw [pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (v.toAdd i)

private theorem hasBinarySignTriplePacket_of_support {b t : ℕ}
    (H : Subgroup (Perm (Fin (b+3*t)))) (hfit : FitsDirectMarkerProfile H)
    (u : Fin (3*t) ↪ Fin (b+3*t)) (o : Fin t → orbitRel.Quotient H (Fin (b+3*t)))
    (e : ∀ i, Fin 3 ≃ (o i).orbit)
    (hu : ∀ i x, u (equalBlockLabel 3 t ⟨i, x⟩) = (e i x).val)
    (hrange : ∀ x : Fin (b+3*t), x ∈ Set.range u ↔
      Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient H (Fin (b+3*t)))) = 3) :
    HasBinarySignTriplePacket b t H := by
  classical
  let L := (symmetricPacket 3 t).range
  have hexterior (s : SymmetricTripleProduct b t) (j : Fin b) :
      placeSymmetricTriples u s (supportChart u (.inr j)) = supportChart u (.inr (s.1 j)) :=
    supportAction_apply_exterior u L (s.1, ⟨symmetricPacket 3 t s.2, ⟨s.2, rfl⟩⟩) j
  have hrestrict (g : H) : ∃ s : SymmetricTripleProduct b t, placeSymmetricTriples u s = g.val := by
    let p (i : Fin t) := MulAction.toPermHom H (o i).orbit g
    let a (i : Fin t) : symmetricBlock 3 := ⟨(e i).symm.permCongrHom (p i), Subgroup.mem_top _⟩
    let aL : L := ⟨symmetricPacket 3 t a, ⟨a, rfl⟩⟩
    have hlocal (j : Fin (3*t)) : g.val (u j) = u (aL.val j) := by
      obtain ⟨⟨i, x⟩, rfl⟩ := (equalBlockLabel 3 t).surjective j
      have hpoint : aL.val (equalBlockLabel 3 t ⟨i, x⟩) =
          equalBlockLabel 3 t ⟨i, (a i).val x⟩ :=
        labelledPermHom_apply_block (equalBlockLabel 3 t) _ i x
      rw [hpoint, hu, hu]
      change (p i (e i x)).val = (e i ((e i).symm (p i (e i x)))).val
      rw [(e i).apply_symm_apply]
    obtain ⟨k, hk⟩ := exists_supportAction u L g.val aL hlocal
    exact ⟨(k, a), hk⟩
  let S := H.comap (placeSymmetricTriples u)
  refine ⟨u, S, ?_, ?_⟩
  · rintro ⟨_, s, hs, rfl⟩
    let g : H := ⟨placeSymmetricTriples u s, hs⟩
    let E := {c : orbitRel.Quotient H (Fin (b+3*t)) // Nat.card c.orbit ≠ 3}
    let : Fintype E := Fintype.ofFinite _
    have hbinary (c : E) : IsPGroup 2 (transitiveConstituent H c.val) :=
      (hfit c.val).resolve_right (fun h => c.property h.1)
    choose k hk using fun c : E => hbinary c (toTransitiveConstituent H c.val g)
    let K := (∑ c : E, k c) + 1
    refine ⟨K, Subtype.ext ?_⟩
    apply Prod.ext
    · change s.1^(2^K) = 1
      apply Equiv.ext
      intro j
      let x := supportChart u (.inr j)
      have hx : x ∉ Set.range u := by
        rintro ⟨i, hi⟩
        exact nomatch ((supportChart u).injective ((supportChart_inl u i).trans hi))
      let c : E := ⟨Quotient.mk'' x, fun hc => hx ((hrange x).mpr hc)⟩
      let y : c.val.orbit := ⟨x, orbitRel.Quotient.mem_orbit.mpr rfl⟩
      have hle : k c ≤ K := (Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
        (Finset.mem_univ c)).trans (Nat.le_succ _)
      have hpower : toTransitiveConstituent H c.val g ^ (2^K) = 1 := by
        have hK : K = k c + (K-k c) := (Nat.add_sub_of_le hle).symm
        rw [hK, pow_add, pow_mul, hk c, one_pow]
      have hfix : (g.val^(2^K)) x = x := by
        have hh := (map_pow (toTransitiveConstituent H c.val) g (2^K)).trans hpower
        have h := congrArg (fun z : transitiveConstituent H c.val => (z.val y).val) hh
        change (g^(2^K) : H).val x = x at h
        simpa only [Subgroup.coe_pow] using h
      have hplaced : (g.val^(2^K)) x = supportChart u (.inr ((s.1^(2^K)) j)) := by
        change (placeSymmetricTriples u s ^ (2^K)) _ = _
        rw [← map_pow]
        exact hexterior (s^(2^K)) j
      exact Sum.inr.inj ((supportChart u).injective (hplaced.symm.trans hfix))
    · funext i
      change (symmetricBlockSign 3 (s.2 i))^(2^K) = 1
      have hk' : (2:ℕ)^K = 2 * 2^(∑ c : E, k c) := pow_succ' _ _
      rw [hk', pow_mul, sign_coordinate_square_eq_one, one_pow]
  · ext g
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hg
      obtain ⟨s, hs⟩ := hrestrict ⟨g, hg⟩
      exact ⟨s, show placeSymmetricTriples u s ∈ H from hs.symm ▸ hg, hs⟩

theorem FitsDirectMarkerProfile.hasBinarySignTriplePacketInDegree {n t : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : FitsDirectMarkerProfile H)
    (ht : actualOrbitCount H 3 = t) :
    HasBinarySignTriplePacketInDegree t H := by
  obtain ⟨u, o, e, hu, hrange⟩ := exists_triple_orbit_support H ht
  have hn : 3*t ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u u.injective
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨b, rfl, hasBinarySignTriplePacket_of_support H h u o e hu hrange⟩

theorem fixed_marker_profile_polynomial {t : ℕ} (ht : 2 ≤ t) :
    EvenFamilyPolynomialForwardBound (fun _ H => FitsDirectMarkerProfile H ∧ actualOrbitCount H 3 = t) :=
  (binary_sign_triple_packet_polynomial t ht).mono (fun _ _ _ h =>
    h.1.hasBinarySignTriplePacketInDegree h.2)

theorem bounded_marker_profile_polynomial (T : ℕ) : EvenFamilyPolynomialForwardBound
    (fun _ H => FitsDirectMarkerProfile H ∧ 2 ≤ actualOrbitCount H 3 ∧ actualOrbitCount H 3 < T) := by
  induction T with
  | zero =>
    intro k
    refine ⟨0,le_rfl,Eventually.of_forall fun n _ => ?_⟩
    let : IsEmpty {H : Subgroup (Perm (Fin n)) // FitsDirectMarkerProfile H ∧
        2 ≤ actualOrbitCount H 3 ∧ actualOrbitCount H 3 < 0} :=
      ⟨fun H => Nat.not_lt_zero _ H.property.2.2⟩
    simp [subgroupFamilyRatio]
  | succ T ih =>
    by_cases hT : 2 ≤ T
    · apply (ih.union (fixed_marker_profile_polynomial hT)).mono
      intro _ _ H hH
      obtain ⟨hfit, hlo, hhi⟩ := hH
      by_cases h : actualOrbitCount H 3 < T
      · exact Or.inl ⟨hfit,hlo,h⟩
      · exact Or.inr ⟨hfit,by omega⟩
    · apply ih.mono
      intro _ _ H hH
      obtain ⟨hfit, hlo, hhi⟩ := hH
      exact False.elim (by omega)

theorem bounded_positive_marker_defect_polynomial (T : ℕ) : EvenFamilyPolynomialForwardBound
    (fun _ H => HasDirectPositiveMarkerDefect H ∧ actualOrbitCount H 3 < T) := by
  have hfixed : EvenFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H) :=
    even_common_fixed_point_polynomial
  apply (hfixed.union (bounded_marker_profile_polynomial T)).mono
  intro n _ H hH
  by_cases hf : HasCommonFixedPoint H
  · exact Or.inl hf
  have hzero : actualOrbitCount H 1 = 0 := by
    classical
    unfold actualOrbitCount
    let : IsEmpty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1} := ⟨fun o => by
      have hcard : Nat.card (MulAction.orbit H o.val.out) = 1 := by
        rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
        exact o.property
      rw [Nat.card_eq_fintype_card] at hcard
      have hpoint := mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard
      exact hf ⟨o.val.out,fun g hg => mem_fixedPoints.mp hpoint ⟨g,hg⟩⟩⟩
    exact Nat.card_of_isEmpty
  have hdefect := hH.1.2
  exact Or.inr ⟨hH.1.1,by omega,hH.2⟩

theorem even_noncanonical_polynomial_of_large_marker_frontier (T : ℕ)
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsDirectNoncriticalBinary H))
    (hmarker : EvenFamilyPolynomialForwardBound
      (fun _ H => HasDirectPositiveMarkerDefect H ∧ T ≤ actualOrbitCount H 3))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideDirectEvenFrontier 5)) :
    EvenRemainderHasPolynomialForwardBounds := by
  apply even_noncanonical_polynomial_of_outside_frontier hbinary _ houtside
  apply ((bounded_positive_marker_defect_polynomial T).union hmarker).mono
  intro _ _ H hH
  rcases lt_or_ge (actualOrbitCount H 3) T with h | h
  · exact Or.inl ⟨hH,h⟩
  · exact Or.inr ⟨hH,h⟩

end Erdos1162
end M834

section M873
open Equiv MulAction
namespace Erdos1162

theorem hasOddCriticalOrbitCharts_of_cover {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : ∀ x : Fin n, ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
      x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group)
    (hone : actualOrbitCount H 1 + actualOrbitCount H 3 = 1) : HasOddCriticalOrbitCharts H := by
  let π := MulAction.orbitRel H (Fin n)
  have hex : ∀ o : Quotient π, ∃ (i : Fin 6)
      (e : Fin (profileOrbitDegree i) ≃ OrbitBlock π o), IsOrbitChart H (profileBlock i).group
        (fun x => (e x).val) := by
    intro o
    refine Quotient.inductionOn o ?_
    intro x
    obtain ⟨i, u, ⟨a, rfl⟩, hu⟩ := h x
    let j (b : Fin (profileOrbitDegree i)) : OrbitBlock π (Quotient.mk π (u a)) := ⟨u b, by
      obtain ⟨p, hp⟩ := (profileBlock i).transitive a b
      obtain ⟨g, hg, hgu⟩ := hu.2 p
      apply Quotient.sound
      exact ⟨⟨g, hg⟩, (hgu a).trans (congrArg u hp)⟩⟩
    have hj : Function.Bijective j := by
      constructor
      · intro b c hbc
        exact u.injective (congrArg Subtype.val hbc)
      · intro y
        obtain ⟨g, hg⟩ := Quotient.exact y.property
        obtain ⟨p, hp⟩ := hu.1 g.val g.property
        exact ⟨p.val a, Subtype.ext ((hp a).symm.trans hg)⟩
    refine ⟨i, Equiv.ofBijective j hj, ⟨u.injective, ?_, ?_⟩⟩
    · intro g
      exact hu.1 g.val g.property
    · intro p
      obtain ⟨g, hg, hgu⟩ := hu.2 p
      exact ⟨⟨g, hg⟩, hgu⟩
  choose kind chart hchart using hex
  refine ⟨kind,?_,fun o => ⟨chart o,hchart o⟩⟩
  have hcard (o : orbitRel.Quotient H (Fin n)) : Nat.card o.orbit = profileOrbitDegree (kind o) := by
    let e : o.orbit ≃ OrbitBlock π o := Equiv.subtypeEquivRight fun _ => orbitRel.Quotient.mem_orbit
    exact (Nat.card_congr (e.trans (chart o).symm)).trans (Nat.card_fin _)
  have htype (i : Fin 6) (k : ℕ) (hk : ∀ j : Fin 6, j = i ↔ profileOrbitDegree j = k) :
      Nat.card {o // kind o = i} = actualOrbitCount H k := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun o => (hk (kind o)).trans (by rw [hcard])
  have hfour := htype 4 3 (by intro j; fin_cases j <;> decide)
  have hfive := htype 5 1 (by intro j; fin_cases j <;> decide)
  exact (congrArg₂ (·+·) hfour hfive).trans ((Nat.add_comm _ _).trans hone)

theorem odd_noncanonical_orbit_cover_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, Odd n →
      subgroupFamilyRatio n (fun H => (∀ x : Fin n, ∃ (i : Fin 6)
        (u : Fin (profileOrbitDegree i) ↪ Fin n), x ∈ Set.range u ∧
          InducesLocalAction H u (profileBlock i).group) ∧
          actualOrbitCount H 1 + actualOrbitCount H 3 = 1 ∧
          H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨K,hK,h⟩ := odd_noncanonical_orbit_profile_polynomial k
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  intro hodd
  apply le_trans ?_ (hn hodd)
  unfold subgroupFamilyRatio
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
  exact_mod_cast Nat.card_le_card_of_injective
    (fun (x : {H : Subgroup (Perm (Fin n)) // (∀ x : Fin n, ∃ (i : Fin 6)
        (u : Fin (profileOrbitDegree i) ↪ Fin n), x ∈ Set.range u ∧
          InducesLocalAction H u (profileBlock i).group) ∧
          actualOrbitCount H 1 + actualOrbitCount H 3 = 1 ∧
          H ∉ Set.range (configurationEmbedding n)}) => (⟨x.val,hasOddCriticalOrbitCharts_of_cover x.property.1 x.property.2.1,
      x.property.2.2⟩ : {H : Subgroup (Perm (Fin n)) // HasOddCriticalOrbitCharts H ∧
        H ∉ Set.range (configurationEmbedding n)}))
    (fun _ _ e => Subtype.ext (congrArg (fun y : {H : Subgroup (Perm (Fin n)) // HasOddCriticalOrbitCharts H ∧ H ∉ Set.range (configurationEmbedding n)} => y.val) e))

end Erdos1162
end M873
