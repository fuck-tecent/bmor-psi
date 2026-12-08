import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P29
import Conjectures.Erdos.P1162.P30
import Conjectures.Erdos.P1162.P31
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P39
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P43
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P47
import Conjectures.Erdos.P1162.P48
import Conjectures.Erdos.P1162.P49
import Conjectures.Erdos.P1162.P50
import Conjectures.Erdos.P1162.P51
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M641
open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

theorem mixed_block_top_sublinear_rank_of_increment {q : ℕ → ℕ}
    {P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hlocal : MixedBlockRankIncrement q) (hP : TransitiveFamilySublinearRank P) :
    TransitiveFamilySublinearRank (MixedBlockTop q P) := by
  intro ε hε
  filter_upwards [deep_mixed_block_sublinear_rank hlocal hP ε hε] with w hw
  intro U ht hU
  obtain ⟨ht',x,D,hD,hBudget,hTop⟩ := hU
  exact hw U ht (deep_mixed_block_tower_iff.mpr (Or.inr
    ⟨ht',x,D,hD,hBudget,deep_mixed_block_tower_iff.mpr (Or.inl hTop)⟩))

def BoundedFibreWreathComparison : Prop :=
  ∀ R : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ᶠ w : ℕ in atTop,
    ∀ (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
      {x : Fin w} {D : Set (Fin w)} (_hD : IsMinimalBlock U x D),
      Nat.card D ≤ R → M*Group.rank U ≤ w →
      ∃ L : Subgroup (Perm (Fin (w/2))), ∀ b (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤ 2^(w*(b+w)/1024)*Nat.card (OrbitQuotientMap J L)

theorem mixed_block_comparison_of_bounded_fibres {q : ℕ → ℕ}
    {P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} (hq : BlockOrderLogSublinear q)
    (hlocal : MixedBlockRankIncrement q) (hP : TransitiveFamilySublinearRank P)
    (hBounded : BoundedFibreWreathComparison) : LargeTransitiveComparisonFor (MixedBlockTop q P) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hq (1/4096) (by norm_num))
  obtain ⟨M,hM,hMcomp⟩ := hBounded R
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hrank := mixed_block_top_sublinear_rank_of_increment hlocal hP
  filter_upwards [hMcomp,hrank (1/(M:ℝ)) (by positivity),hrank 1 (by norm_num),
    natural_alternating_block_comparison] with w hb hr h1 hn
  intro b U ht hU
  have hsmallRank : M*Group.rank U ≤ w := by
    have h := hr U ht hU
    rw [one_div_mul_eq_div] at h
    have h' := (le_div_iff₀ hM').mp h
    exact_mod_cast (by simpa only [mul_comm] using h' : (M:ℝ)*Group.rank U ≤ w)
  have hRank : Group.rank U ≤ w := by
    have h := h1 U ht hU
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨ht',x,D,hD,hBudget,_⟩ := hU
  let := ht'
  rcases hBudget with hsp | ⟨hdeg,hAlt⟩
  · by_cases hl : Nat.card D ≤ R
    · obtain ⟨L,hL⟩ := hb U hD hl hsmallRank
      exact ⟨L,hL b⟩
    · let r := Nat.card D
      have hq' := hR r (by dsimp [r] at *; omega)
      have hq'' : (q r:ℝ) ≤ (1/4096:ℝ)*r := by
        apply le_trans _ hq'
        exact le_mul_of_one_le_right (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)])
      have hqNat : q r≤r/4096 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
        have h : (q r:ℝ)*4096 ≤ r := by linarith
        exact_mod_cast h
      have hSmall : Nat.card (inducedGroup (stabilizer U D) D) ≤ 2^(r/4096) := by
        rw [← card_numberedGroup (G := inducedGroup (stabilizer U D) D) (e := Finite.equivFin D)]
        exact hsp.trans (Nat.pow_le_pow_right (by decide) hqNat)
      let f := MulAction.toPermHom U (blockSystem U D)
      have hTop : Group.rank f.range ≤ w :=
        (Group.rank_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans hRank
      obtain ⟨L,hL⟩ := original_minimal_block_half_degree_order_comparison U hD hSmall hTop
      exact ⟨L,hL b⟩
  · exact hn b U ht ⟨ht',x,D,hD,hdeg,hAlt⟩

end Erdos1162
end M641

section M665
namespace Erdos1162

open Filter
open scoped BigOperators

private theorem alternating_chart_overhead_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop,
      ((((w+1)^4*2*w.factorial*2^(6*w*(Nat.log 2 w+1)^2)):ℕ):ℝ) ≤
        (2:ℝ)^(ε*(w:ℝ)^2) := by
  filter_upwards [primitive_order_block_budget (ε/12) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with w hlog hw
  let l := Nat.log 2 w+1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hwl : w+1 ≤ 2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hfac : w.factorial ≤ 2^(l*w) := by
    rw [pow_mul]
    exact w.factorial_le_pow.trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans hwl) _)
  have hnat : (w+1)^4*2*w.factorial*2^(6*w*l^2) ≤ 2^(12*w*l^2) := by
    calc
      _ ≤ (2^l)^4*2*2^(l*w)*2^(6*w*l^2) := by
        gcongr
      _ = 2^(4*l+1+l*w+6*w*l^2) := by
        rw [← pow_mul]
        have htwo : (2:ℕ) = 2^1 := rfl
        calc
          2^(l*4)*2*2^(l*w)*2^(6*w*l^2) =
              2^(l*4)*2^1*2^(l*w)*2^(6*w*l^2) := by rfl
          _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h1 : 1 ≤ w*l^2 := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by positivity))
        have h2 : l ≤ w*l^2 := by
          exact (by nlinarith only [Nat.mul_le_mul_left l hl] : l ≤ l^2).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        have h3 : l*w ≤ w*l^2 := by
          have hh := Nat.mul_le_mul_right w (show l ≤ l^2 by
            nlinarith only [Nat.mul_le_mul_left l hl])
          simpa only [Nat.mul_comm _ w] using hh
        nlinarith only [h1,h2,h3]
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hb : (l:ℝ)^2 ≤ (primitiveOrderBudget w:ℝ)*(l:ℝ) := by
    have hp : l^2 ≤ primitiveOrderBudget w := by
      unfold primitiveOrderBudget
      change l^2 ≤ 4*l^2*2^(Nat.log 2 w/2)
      exact (le_mul_of_one_le_left (by positivity) (by decide)).trans
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_pow _ _ (by decide)))
    have h : (l:ℝ)^2 ≤ primitiveOrderBudget w := by exact_mod_cast hp
    exact h.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl')
  have hb' : (l:ℝ)^2 ≤ (ε/12)*(w:ℝ) := hb.trans (by simpa only [l,Nat.cast_add,Nat.cast_one] using hlog)
  calc
    _ ≤ (2:ℝ)^(12*w*l^2:ℕ) := by exact_mod_cast hnat
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) w)]

private theorem transitive_menu_through_le_of_bounds {n w : ℕ} (hn : n ≤ w) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ t ≤ n, (Nat.card (transitiveSubgroups t):ℝ) ≤ T) :
    (transitiveMenuThrough n:ℝ) ≤ ((w:ℝ)+1)*T := by
  unfold transitiveMenuThrough
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), T := Finset.sum_le_sum fun t ht =>
      h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = ((n:ℝ)+1)*T := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) hT

theorem natural_alternating_census_step {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∀ s ≤ w/2, (Nat.card (transitiveSubgroups s):ℝ) ≤ T) →
      (Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}:ℝ) ≤
        T^2*(2:ℝ)^(ε*(w:ℝ)^2) := by
  filter_upwards [alternating_chart_overhead_eventually hε] with w hcost
  intro T hT ht
  have h₁ : w/5 ≤ w/2 := Nat.div_le_div_left (by decide : 2≤5) (by decide)
  have h₂ : 2*w/5 ≤ w/2 := by
    have h := Nat.div_mul_le_self (2*w) 5
    omega
  have hmenu₁ := transitive_menu_through_le_of_bounds (h₁.trans (Nat.div_le_self ..)) hT
    (fun s hs => ht s (hs.trans h₁))
  have hmenu₂ := transitive_menu_through_le_of_bounds (h₂.trans (Nat.div_le_self ..)) hT
    (fun s hs => ht s (hs.trans h₂))
  let C := ((w:ℝ)+1)^2*2*(w.factorial:ℝ)*(2:ℝ)^(6*w*(Nat.log 2 w+1)^2:ℕ)
  have hb : 0 ≤ C := by dsimp [C]; positivity
  have hcount : (Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}:ℝ) ≤
      C*transitiveMenuThrough (w/5)*transitiveMenuThrough (2*w/5) := by
    dsimp only [C]
    exact_mod_cast labelled_alternating_block_census w
  calc
    _ ≤ C*(((w:ℝ)+1)*T)*(((w:ℝ)+1)*T) := hcount.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hmenu₁ hb) hmenu₂ (Nat.cast_nonneg _) (by positivity))
    _ = T^2*(C*((w:ℝ)+1)^2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
      have hc : (((w:ℝ)+1)^4*2*(w.factorial:ℝ)*(2:ℝ)^(6*w*(Nat.log 2 w+1)^2:ℕ)) ≤
          (2:ℝ)^(ε*(w:ℝ)^2) := by exact_mod_cast hcost
      convert hc using 1; dsimp only [C]; ring

end Erdos1162
end M665

section M736
open Equiv MulAction

namespace Erdos1162

def HasNoncriticalBinaryEightOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n),
    IsPretransitive U (Fin 8) ∧ IsPGroup 2 U ∧ InducesLocalAction H u U ∧
      ∃ x ∈ Set.range u, ¬ HasEvenCriticalOrbitAt H x

theorem IsDirectFixedPointFreeBinary.hasCriticalOrCyclicFourOrbitAt_of_card_lt_eight {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : IsDirectFixedPointFreeBinary H) (x : Fin n)
    (hs : Nat.card (orbit H x) < 8) :
    (∃ S ∈ regularCyclicFourSupports H, x ∈ S) ∨ HasEvenCriticalOrbitAt H x := by
  obtain ⟨k,hk⟩ := hH.1.card_orbit x
  have hklt : k < 3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk]
    exact hs
  obtain ⟨g,hg⟩ := hH.2 x
  let p : orbit H x := ⟨x,mem_orbit_self x⟩
  let q : orbit H x := g • p
  have hpq : p ≠ q := fun he => hg (congrArg Subtype.val he).symm
  let : Nontrivial (orbit H x) := ⟨⟨p,q,hpq⟩⟩
  have hk0 : k ≠ 0 := by
    intro h0
    let : Fintype (orbit H x) := Fintype.ofFinite _
    have hpos : 1 < Nat.card (orbit H x) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    rw [hk,h0,pow_zero] at hpos
    exact (lt_irrefl 1) hpos
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · let e := Finite.equivFinOfCardEq (show Nat.card (orbit H x) = 2 from hk)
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
    refine Or.inr ⟨2,u,by decide,hu,?_⟩
    change InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 2)))
    exact ht ▸ hmark
  · let e := Finite.equivFinOfCardEq (show Nat.card (orbit H x) = 4 from hk)
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 4) := hU
    have hbinary : IsPGroup 2 U :=
      hH.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    rcases binary_four_conjugate_or_cyclic U hbinary with ⟨d,hd⟩ | hk | hcyclic
    · obtain ⟨_,v,hv,hD⟩ := binaryOrbitChart_mark (e.trans d)
      have heq : (binaryOrbitChartMap (e.trans d)).range = dihedralBlock := by
        change ((MulAut.conj d).toMonoidHom.comp (binaryOrbitChartMap e)).range = _
        rwa [MonoidHom.range_comp]
      refine Or.inr ⟨0,v,by decide,hv,?_⟩
      change InducesLocalAction H v dihedralBlock
      exact heq ▸ hD
    · refine Or.inr ⟨1,u,by decide,hu,?_⟩
      change InducesLocalAction H u kleinBlock
      exact hk ▸ hmark
    · let := hcyclic
      exact Or.inl ⟨Set.range u,regularCyclicFourSupport_of_local_action hmark,hu⟩

theorem IsDirectFixedPointFreeBinary.hasNoncriticalEightOrWideOrbit_of_not_cover {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : IsDirectFixedPointFreeBinary H)
    (hcover : ¬ HasCyclicFourOrEvenCriticalOrbitCover H) :
    HasNoncriticalBinaryEightOrbit H ∨
      ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n),
        16 ≤ w ∧ IsPretransitive U (Fin w) ∧ IsPGroup 2 U ∧ InducesLocalAction H u U := by
  classical
  have hx : ∃ x : Fin n, ¬ ((∃ S ∈ regularCyclicFourSupports H, x ∈ S) ∨
      HasEvenCriticalOrbitAt H x) := not_forall.mp hcover
  obtain ⟨x,hx⟩ := hx
  have hw : 8 ≤ Nat.card (orbit H x) :=
    le_of_not_gt fun hs => hx (hH.hasCriticalOrCyclicFourOrbitAt_of_card_lt_eight x hs)
  obtain ⟨k,hk⟩ := hH.1.card_orbit x
  have hk3 : 3 ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk]
    exact hw
  have hwidth : Nat.card (orbit H x) = 8 ∨ 16 ≤ Nat.card (orbit H x) := by
    rcases eq_or_lt_of_le hk3 with rfl | hk4
    · exact Or.inl hk
    · right
      rw [hk]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)
  rcases hwidth with h8 | h16
  · let e := Finite.equivFinOfCardEq h8
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    have hbinary : IsPGroup 2 (binaryOrbitChartMap e).range :=
      hH.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    exact Or.inl ⟨_,u,hU,hbinary,hmark,x,hu,(not_or.mp hx).2⟩
  · let e := Finite.equivFin (orbit H x)
    obtain ⟨hU,u,_,hmark⟩ := binaryOrbitChart_mark e
    have hbinary : IsPGroup 2 (binaryOrbitChartMap e).range :=
      hH.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    exact Or.inr ⟨_,_,u,h16,hU,hbinary,hmark⟩

end Erdos1162
end M736

section M742
open Equiv MulAction

namespace Erdos1162

open scoped Pointwise

def HasTwoLabelComparator {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ v, v+2 ≤ w ∧ ∃ (C : Subgroup (Perm (Fin v))) (D d : ℕ),
    ∀ b (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D * (b+1)^d * Nat.card (OrbitQuotientMap J C)

theorem hasTwoLabelComparator_of_semisimple {w v : ℕ} (hv : v+2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (D : DirectPowerDecomposition M) (C : Subgroup (Perm (Fin v)))
    (f : C →* U ⧸ M) (hf : Function.Surjective f) :
    HasTwoLabelComparator U := by
  refine ⟨v,hv,C,semisimpleCoverWeight (U ⧸ M) D 0,2*D.n,?_⟩
  intro b J
  simpa only [semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using
    orbitQuotientMap_le_semisimple_cover J M D C f hf

theorem hasTwoLabelComparator_of_original_block {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal] [IsPretransitive S (b ⁻¹' {x₀})]
    (D : DirectPowerDecomposition S) :
    HasTwoLabelComparator U := by
  obtain ⟨E,hE,⟨n,⟨e⟩⟩,C,f,hf⟩ := original_block_quotient_cover U b hb x₀ hr hs S D
  cases n with
  | zero =>
    have hbot : E = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      have h : (⟨g,hg⟩ : E) = 1 := e.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val h
    subst E
    refine ⟨v,le_rfl,C,1,0,?_⟩
    intro b J
    simpa using orbitQuotientMap_card_le_of_surjective J
      (QuotientGroup.quotientBot.toMonoidHom.comp f) (QuotientGroup.quotientBot.surjective.comp hf)
  | succ n =>
    apply hasTwoLabelComparator_of_semisimple le_rfl U E _ C f hf
    exact {
      T := D.T, n := n+1, n_pos := Nat.succ_pos _, equiv := e }

end Erdos1162
end M742

noncomputable section M780
open Equiv
open scoped BigOperators

namespace Erdos1162

theorem exists_perm_hom_with_kernel_le_of_coset_cover {G I : Type*} [Group G]
    [Finite G] [Fintype I] (N : Subgroup G) (S : I → Subgroup G)
    (hcore : (⨅ i, (S i).normalCore) ≤ N) {v : ℕ} (hsize : (∑ i, (S i).index) ≤ v) :
    ∃ p : G →* Perm (Fin v), p.ker ≤ N := by
  let B := Σ i : I, G ⧸ S i
  let F := MonoidHom.pi (fun i : I => MulAction.toPermHom G (G ⧸ S i))
  let σ := Perm.sigmaCongrRightHom (fun i : I => G ⧸ S i)
  let e := Finite.equivFin B
  have hB : Nat.card B ≤ v := by
    rw [Nat.card_sigma]
    simpa only [Subgroup.index_eq_card] using hsize
  let j : Fin (Nat.card B) ↪ Fin v := Fin.castLEEmb hB
  let coord := (Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp σ)
  have hi : Function.Injective coord := (Perm.viaEmbeddingHom_injective j).comp
    (e.permCongrHom.injective.comp Perm.sigmaCongrRightHom_injective)
  let p := coord.comp F
  refine ⟨p, ?_⟩
  intro a ha
  apply hcore
  have he : coord (F a) = 1 := ha
  rw [← map_one coord] at he
  have he' := hi he
  rw [Subgroup.mem_iInf]
  intro i
  rw [Subgroup.normalCore_eq_ker]
  exact congrFun he' i

theorem hasShortAxisEight_of_coset_cover {n : ℕ} {I : Type*} [Fintype I]
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (S : I → Subgroup U)
    (hcore : (⨅ i, (S i).normalCore) ≤ localKernel H u U)
    (hsize : (∑ i, (S i).index) ≤ 7) : HasShortAxisEight H := by
  obtain ⟨p, hp⟩ := exists_perm_hom_with_kernel_le_of_coset_cover _ S hcore hsize
  exact ⟨U, u, hu, p, hp⟩

theorem hasShortAxisEight_of_dihedral_quotient {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (e : (U ⧸ N) ≃* dihedralBlock) : HasShortAxisEight H := by
  exact hasShortAxisEight_of_quotient_action H U u hu N hN (by decide : 4 ≤ 7)
    (dihedralBlock.subtype.comp e.toMonoidHom) (dihedralBlock.subtype_injective.comp e.injective)

theorem hasShortAxisEight_of_elementary_order_eight_quotient {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hcard : Nat.card (U ⧸ N) = 8)
    (hpow : ∀ g : U ⧸ N, g^2 = 1) : HasShortAxisEight H := by
  let Q := U ⧸ N
  obtain ⟨_, c, _⟩ := elementaryBinary_action_chart (1 : Q) 3 hcard hpow
  let A := Multiplicative (Fin 3 → ZMod 2)
  let B := Multiplicative (ZMod 2)
  let proj (i : Fin 3) : A →* B :=
    { toFun := fun a => Multiplicative.ofAdd (a.toAdd i)
      map_one' := rfl
      map_mul' _ _ := rfl }
  let F := MonoidHom.pi (fun i : Fin 3 => (MulAction.toPermHom B B).comp (proj i))
  let perm := (Perm.sigmaCongrRightHom (fun _ : Fin 3 => B)).comp F
  have hp : Function.Injective perm := by
    intro a b h
    have h' := Perm.sigmaCongrRightHom_injective h
    apply Multiplicative.toAdd.injective
    funext i
    have hi : proj i a = proj i b :=
      MulAction.toPerm_injective (α := B) (β := B) (congrFun h' i)
    exact congrArg Multiplicative.toAdd hi
  let label : (Σ _ : Fin 3, B) ≃ Fin 6 := Fintype.equivFinOfCardEq (by simp [B, ZMod.card])
  let f := label.permCongrHom.toMonoidHom.comp (perm.comp c.toMonoidHom)
  exact hasShortAxisEight_of_quotient_action H U u hu N hN (by decide : 6 ≤ 7) f
    (label.permCongrHom.injective.comp (hp.comp c.injective))

theorem hasShortAxisEight_of_product_quotient {n : ℕ} {A B : Type*}
    [Group A] [Group B] [Finite A] [Finite B]
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (e : (U ⧸ N) ≃* A × B)
    (hsize : Nat.card A + Nat.card B ≤ 7) : HasShortAxisEight H := by
  let p := (Perm.sumCongrHom A B).comp ((MulAction.toPermHom A A).prodMap (MulAction.toPermHom B B))
  have hp : Function.Injective p := Perm.sumCongrHom_injective.comp (Function.Injective.prodMap
    (MulAction.toPerm_injective (α := A) (β := A)) (MulAction.toPerm_injective (α := B) (β := B)))
  let l := Finite.equivFin (A ⊕ B)
  let f := l.permCongrHom.toMonoidHom.comp (p.comp e.toMonoidHom)
  have hl : Nat.card (A ⊕ B) ≤ 7 := by rwa [Nat.card_sum]
  exact hasShortAxisEight_of_quotient_action H U u hu N hN hl f
    (l.permCongrHom.injective.comp (hp.comp e.injective))

theorem hasShortAxisEight_of_nontrivial_axis_order_eight {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hcard : Nat.card U = 8) (hn : N ≠ ⊥) : HasShortAxisEight H := by
  apply hasShortAxisEight_of_quotient_card_le H U u hu N hN
  suffices h : Nat.card (U ⧸ N) ≤ 4 from h.trans (by decide)
  have hmul := N.index_mul_card
  rw [Subgroup.index_eq_card, hcard] at hmul
  have hbig := N.one_lt_card_iff_ne_bot.mpr hn
  by_contra! h
  have hcontra := (Nat.mul_le_mul (show 5 ≤ Nat.card (U ⧸ N) by omega)
    (show 2 ≤ Nat.card N by omega)).trans_eq hmul
  omega

end Erdos1162
end M780

section M786
open Equiv MulAction

namespace Erdos1162.TreeSylowEight

def cyclicEightSourceRows : List (Mask × Element) :=
  [(1329390265042636653005647610848477185, ⟨19⟩),
   (1329877032892535105980704770106589185, ⟨21⟩),
   (1370766370730566338989111034758825985, ⟨11⟩),
   (1495381497734212667060461582776541185, ⟨13⟩)]

private def cyclicEightSourceCheck (r : Mask × Element) : Bool :=
  maskHas r.1 r.2 && decide ((maskRow r.1).card = 8) &&
    decide (r.2^4 ≠ 1)

private theorem cyclicEightSourceRows_checked :
    cyclicEightSourceRows.all cyclicEightSourceCheck = true := by decide +kernel

theorem cyclicEightSourceRows_sound {G : Subgroup Element} {r : Mask × Element}
    (hr : r ∈ cyclicEightSourceRows) (hg : Matches r.1 G) : IsCyclic G := by
  have hc := List.all_eq_true.mp cyclicEightSourceRows_checked r hr
  simp only [cyclicEightSourceCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hmem,hsize⟩,hpow⟩ := hc
  let x : G := ⟨r.2,(hg _).mp hmem⟩
  have hcard : Nat.card G = 8 := (matches_card hg).symm.trans hsize
  have hd : orderOf x ∣ 8 := hcard ▸ orderOf_dvd_natCard x
  have hbound := Nat.le_of_dvd (by decide : 0 < 8) hd
  apply isCyclic_of_orderOf_eq_card x
  rw [hcard]
  by_contra h
  have small : ∀ d : Fin 9, d.val ∣ 8 → d.val ≠ 8 → d.val ∣ 4 := by decide
  have h4 := (orderOf_dvd_iff_pow_eq_one).mp (small ⟨orderOf x,by omega⟩ hd h)
  exact hpow (congrArg Subtype.val h4)

theorem cyclicEightSourceRows_hasCyclicLocalAxis {n : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin 8))} {u : Fin 8 ↪ Fin n}
    (hn : (localKernel H u U).Normal) {G : Subgroup Element} (e : U ≃* G)
    {r : Mask × Element} (hr : r ∈ cyclicEightSourceRows) (hg : Matches r.1 G) :
    HasCyclicLocalAxis H u U := by
  let : IsCyclic G := cyclicEightSourceRows_sound hr hg
  let : IsCyclic U := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let := hn
  exact ⟨hn, isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)⟩

end Erdos1162.TreeSylowEight
end M786

section M836
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

def HasCompressedBinarySignTriplePacket (b t d : ℕ)
    (H : Subgroup (Perm (Fin (b+3*t)))) : Prop :=
  ∃ (u : Fin (3*t) ↪ Fin (b+3*t)) (S : Subgroup (SymmetricTripleProduct b t)),
    IsPGroup 2 (S.map (tripleSignMap b t)) ∧
      tripleSignClassCount (S.map (tripleSignMap b t)) = d ∧
      S.map (placeSymmetricTriples u) = H

theorem card_hasCompressedBinarySignTriplePacket_le (b t d : ℕ) :
    Nat.card {H // HasCompressedBinarySignTriplePacket b t d H} ≤
      (b+3*t).descFactorial (3*t) * d^t *
        Nat.card (Subgroup (Perm (Fin (b+2*d)))) * (repeatedTripleKernelCharge t d * 3^t) := by
  classical
  let A := {B : Subgroup (TripleSignProduct b t) // IsPGroup 2 B ∧ tripleSignClassCount B = d}
  let F (B : A) := {S : Subgroup (SymmetricTripleProduct b t) // S.map (tripleSignMap b t) = B.val}
  let X := {H // HasCompressedBinarySignTriplePacket b t d H}
  let Code := (Fin (3*t) ↪ Fin (b+3*t)) × (Σ B : A, F B)
  let realize (z : Code) := z.2.2.val.map (placeSymmetricTriples z.1)
  have cover (H : X) : ∃ z : Code, realize z = H.val := by
    obtain ⟨u,S,hS,hd,hH⟩ := H.property
    exact ⟨(u,⟨⟨S.map (tripleSignMap b t),hS,hd⟩,⟨S,rfl⟩⟩),hH⟩
  have hinj : Function.Injective (fun H : X => (cover H).choose) := by
    intro H J he
    exact Subtype.ext ((cover H).choose_spec.symm.trans ((congrArg realize he).trans (cover J).choose_spec))
  let : Fintype A := Fintype.ofFinite A
  have hsum : Nat.card (Σ B : A, F B) ≤ Nat.card A * (repeatedTripleKernelCharge t d * 3^t) := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : A, repeatedTripleKernelCharge t d * 3^t := by
        apply Finset.sum_le_sum
        intro B _
        simpa only [Nat.card_eq_fintype_card] using
          card_fixed_tripleSignImage_le_charge B.val B.property.1 B.property.2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card]
  apply (Nat.card_le_card_of_injective _ hinj).trans
  change Nat.card Code ≤ _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (3*t) ↪ Fin (b+3*t)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc _ (d ^ t),
    Nat.mul_assoc ((b+3*t).descFactorial (3*t))]
  exact Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _
    (card_binary_tripleSignImages_classCount_le b t d)))

theorem compressed_binary_sign_triple_packet_row :
    ∀ᶠ n : ℕ in atTop, ∀ b t d : ℕ, n = b+3*t → 2 ≤ t → Even t → d ≤ t →
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) ≤
        (2:ℝ)^(-(t:ℝ)*n/2400) * subgroupFamilyRatio (b+2*d) (fun _ => True) := by
  filter_upwards [marker_comparison_eventually_le 5] with n hn
  intro b t d hdeg ht hEven hd
  let q : ℝ := (if 5*d ≤ 4*t then (2/5:ℝ) else 2/125) * (t:ℝ)^2 + 5*t
  let B := subgroupCountBenchmark
  let m := b+2*d
  have hbudget := hn b t d q hdeg ht hEven hd le_rfl
  have hpow : (repeatedTripleKernelCharge t d:ℝ) ≤ (2:ℝ)^q :=
    repeatedTripleKernelCharge_le_exponent t d ht hd
  have hdesc : (((b+3*t).descFactorial (3*t)):ℝ) ≤ (n:ℝ)^(3*t) := by
    rw [hdeg]
    exact_mod_cast Nat.descFactorial_le_pow (b+3*t) (3*t)
  have hd' : (d:ℝ)^t ≤ (t:ℝ)^t := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) _
  have hcount := card_hasCompressedBinarySignTriplePacket_le b t d
  have htotal : subgroupFamilyRatio m (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin m))):ℝ) / B m := by
    simp only [subgroupFamilyRatio,Nat.card_subtype_true,B]
  calc
    _ ≤ (((b+3*t).descFactorial (3*t)):ℝ) * (d:ℝ)^t *
          (Nat.card (Subgroup (Perm (Fin m))):ℝ) *
          ((repeatedTripleKernelCharge t d:ℝ) * (3:ℝ)^t) / B n := by
      rw [subgroupFamilyRatio, hdeg]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hcount
    _ = ((((b+3*t).descFactorial (3*t)):ℝ) * (d:ℝ)^t * (3:ℝ)^t *
          (repeatedTripleKernelCharge t d:ℝ) * (B m / B n)) *
            subgroupFamilyRatio m (fun _ => True) := by
      rw [htotal]
      have hBm : B m ≠ 0 := (subgroupCountBenchmark_pos m).ne'
      have hBn : B n ≠ 0 := (subgroupCountBenchmark_pos n).ne'
      field_simp [hBm,hBn]
    _ ≤ ((n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q * (B m / B n)) *
          subgroupFamilyRatio m (fun _ => True) := by
      have hB : 0 ≤ B m / B n :=
        div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le
      have htotal0 := familyRatio_nonneg m (fun _ => True)
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (familyRatio_nonneg ..)

def CompressedBinarySignTriplePacketAt (n t d : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  2 ≤ t ∧ Even t ∧ d ≤ t ∧
    ∃ (b : ℕ) (e : b+3*t=n), (e ▸ HasCompressedBinarySignTriplePacket b t d) H

def HasEvenBinarySignTriplePacket {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ t d, CompressedBinarySignTriplePacketAt n t d H

private theorem hasEvenBinarySignTriplePacket_of_binarySignTriplePacket {n t : ℕ}
    {H : Subgroup (Perm (Fin n))} (ht : 2 ≤ t) (htEven : Even t)
    (h : HasBinarySignTriplePacketInDegree t H) : HasEvenBinarySignTriplePacket H := by
  obtain ⟨b,e,hpacket⟩ := h
  subst n
  obtain ⟨u,S,hS,hEq⟩ := hpacket
  let d := tripleSignClassCount (S.map (tripleSignMap b t))
  exact ⟨t,d,ht,htEven,tripleSignClassCount_le _,b,rfl,u,S,hS,rfl,hEq⟩

private theorem card_compressedTriplePacketAt_le (b t d n : ℕ) (e : b+3*t=n) :
    Nat.card {H // CompressedBinarySignTriplePacketAt n t d H} ≤
      Nat.card {H // HasCompressedBinarySignTriplePacket b t d H} := by
  subst n
  let f (H : {H // CompressedBinarySignTriplePacketAt (b+3*t) t d H}) :
      {H // HasCompressedBinarySignTriplePacket b t d H} := ⟨H.val, by
    obtain ⟨_,_,_,b',h,h'⟩ := H.property
    obtain rfl : b'=b := by omega
    exact h'⟩
  refine Nat.card_le_card_of_injective f ?_
  intro H J he
  apply Subtype.ext
  exact congrArg (fun z : {H // HasCompressedBinarySignTriplePacket b t d H} => z.val) he

private theorem compressedTriplePacketAt_ratio_le (b t d n : ℕ) (e : b+3*t=n) :
    subgroupFamilyRatio n (CompressedBinarySignTriplePacketAt n t d) ≤
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) := by
  subst n
  unfold subgroupFamilyRatio
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
  exact_mod_cast card_compressedTriplePacketAt_le b t d (b+3*t) rfl

private theorem triple_packet_ratio_le_of_multiplicity_bound (n : ℕ) (B : ℝ)
    (hh : ∀ t d : Fin n,
      subgroupFamilyRatio n (CompressedBinarySignTriplePacketAt n t.val d.val) ≤ B) :
    subgroupFamilyRatio n HasEvenBinarySignTriplePacket ≤ (n:ℝ)*(n:ℝ)*B := by
  classical
  let X := {H : Subgroup (Perm (Fin n)) // HasEvenBinarySignTriplePacket H}
  let A (p : Fin n × Fin n) :=
    {H : Subgroup (Perm (Fin n)) // CompressedBinarySignTriplePacketAt n p.1.val p.2.val H}
  have mark (H : X) : ∃ p : Fin n × Fin n,
      CompressedBinarySignTriplePacketAt n p.1.val p.2.val H.val := by
    obtain ⟨t,d,ht,hEven,hd,b,e,hH⟩ := H.property
    exact ⟨(⟨t,by omega⟩,⟨d,by omega⟩),ht,hEven,hd,b,e,hH⟩
  let enc (H : X) : Σ p, A p := ⟨(mark H).choose,H.val,(mark H).choose_spec⟩
  have hi : Function.Injective enc :=
    fun _ _ h => Subtype.ext (congrArg (fun z : Σ p, A p => z.2.val) h)
  have hc : (Nat.card X:ℝ) ≤ ∑ p : Fin n × Fin n, (Nat.card (A p):ℝ) := by
    have h := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun p _ => hh p.1 p.2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

set_option maxHeartbeats 900000 in

theorem even_binary_sign_triple_packet_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasEvenBinarySignTriplePacket H) := by
  intro k
  let D : ℝ := (2:ℝ)^(k+2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [compressed_binary_sign_triple_packet_row,
    eventually_shifted_pow_le_mul_two_rpow 1 (k+2) (show (0:ℝ)<1/600 by norm_num)]
    with n hn hdec
  intro _
  let E : ℝ := (2:ℝ)^(-(n:ℝ)/1200)
  have hEpos : 0 < E := Real.rpow_pos_of_pos (by norm_num) _
  let s : ℝ := ((n+1:ℕ):ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : E ≤ D / s^(k+2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    have h := mul_le_mul_of_nonneg_right hdec hEpos.le
    change s^(k+2)*E ≤ ((1+1:ℕ):ℝ)^(k+2)*(2:ℝ)^((1/600:ℝ)*n/2)*E at h
    have hexp : (2:ℝ)^((1/600:ℝ)*n/2)*E = 1 := by
      dsimp only [E]
      rw [← Real.rpow_add (by norm_num),
        show (1/600:ℝ)*n/2+(-(n:ℝ)/1200) = 0 by ring, Real.rpow_zero]
    rw [mul_assoc,hexp,mul_one] at h
    simpa only [D,Nat.reduceAdd,Nat.cast_ofNat] using h
  have hsum : 0 ≤ evenForwardSum n := by
    unfold evenForwardSum
    exact add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..))
  have each (t d : Fin n) : subgroupFamilyRatio n (CompressedBinarySignTriplePacketAt n t.val d.val) ≤
      E * evenForwardSum n := by
    by_cases h : Nonempty {H // CompressedBinarySignTriplePacketAt n t.val d.val H}
    · obtain ⟨ht,hEven,hd,b,e,_⟩ := h.some.property
      have hsub := compressedTriplePacketAt_ratio_le b t.val d.val n e
      have hm : subgroupFamilyRatio (b+2*d.val) (fun _ => True) ≤ evenForwardSum n := by
        apply le_trans _ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
          (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega : b+2*d.val<n+1))
      apply (hsub.trans (hn b t.val d.val e.symm ht hEven hd)).trans
      have hE : (2:ℝ)^(-(t.val:ℝ)*n/2400) ≤ E := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have ht' : (2:ℝ) ≤ t.val := by exact_mod_cast ht
        change -(t.val:ℝ)*n/2400 ≤ -(n:ℝ)/1200
        nlinarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul hE hm (familyRatio_nonneg ..) hEpos.le
    · have : IsEmpty {H // CompressedBinarySignTriplePacketAt n t.val d.val H} :=
        ⟨fun H => h ⟨H⟩⟩
      simpa only [subgroupFamilyRatio, Nat.card_of_isEmpty, Nat.cast_zero, zero_div] using
        mul_nonneg hEpos.le hsum
  apply (triple_packet_ratio_le_of_multiplicity_bound n _ each).trans
  calc
    _ ≤ (n:ℝ)*(n:ℝ)*((D/s^(k+2))*evenForwardSum n) := by gcongr
    _ ≤ s*s*((D/s^(k+2))*evenForwardSum n) := by
      have hns : (n:ℝ) ≤ s := by dsimp [s]; simp
      gcongr
    _ = _ := by
      change s*s*((D/s^(k+2))*evenForwardSum n) =
        (D/s^k)*evenForwardSum n
      rw [pow_add]
      field_simp

theorem positive_marker_defect_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasDirectPositiveMarkerDefect H) := by
  have hfixed : EvenFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H) :=
    even_common_fixed_point_polynomial
  apply (hfixed.union even_binary_sign_triple_packet_polynomial).mono
  intro n hn H hH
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
  let t := actualOrbitCount H 3
  have hdefect := hH.2
  have ht : 2 ≤ t := by dsimp [t]; omega
  have htEven : Even t := by
    have he := hH.1.orbitCount_modEq
    rw [hzero, add_zero] at he
    change n % 2 = t % 2 at he
    exact Nat.even_iff.mpr (he.symm.trans (Nat.even_iff.mp hn))
  exact Or.inr (hasEvenBinarySignTriplePacket_of_binarySignTriplePacket ht htEven
    (hH.1.hasBinarySignTriplePacketInDegree (show actualOrbitCount H 3=t from rfl)))

theorem even_noncanonical_polynomial_of_binary_and_outside_frontier
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsDirectNoncriticalBinary H))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideDirectEvenFrontier 5)) :
    EvenRemainderHasPolynomialForwardBounds :=
  even_noncanonical_polynomial_of_outside_frontier hbinary positive_marker_defect_polynomial houtside

end Erdos1162
end M836

section M865
open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

def HasCyclicFourProperAxis {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 4)), (IsPretransitive U (Fin 4) ∧ IsCyclic U) ∧
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥

def HasCyclicFourFullAxis {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 4)), (IsPretransitive U (Fin 4) ∧ IsCyclic U) ∧
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = ⊥

theorem hasCyclicTransitiveOrbit_four_iff_axes {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    HasCyclicTransitiveOrbit 4 H ↔ HasCyclicFourProperAxis H ∨ HasCyclicFourFullAxis H := by
  constructor
  · rintro ⟨U,hU,u,hu⟩
    by_cases h : localKernel H u U = ⊥
    · exact Or.inr ⟨U,hU,u,hu,h⟩
    · exact Or.inl ⟨U,hU,u,hu,h⟩
  · rintro (⟨U,hU,u,hu,_⟩ | ⟨U,hU,u,hu,_⟩)
    all_goals exact ⟨U,hU,u,hu⟩

private theorem card_four_fixed_axis_le {b : ℕ} (u : Fin 4 ↪ Fin (b+4))
    (U : Subgroup (Perm (Fin 4))) (N : Subgroup U) [N.Normal]
    (hQ : Nat.card (U ⧸ N) ≤ 2) :
    Nat.card {H : {K // InducesLocalAction K u U} // localKernel H.val u U = N} ≤
      Nat.card (Subgroup (Perm (Fin (b+2)))) := by
  let Q := U ⧸ N
  let j := (Finite.equivFin Q).toEmbedding.trans (Fin.castLEEmb hQ)
  let q : Q →* Perm (Fin 2) := (Perm.viaEmbeddingHom j).comp (MulAction.toPermHom Q Q)
  have hq : Function.Injective q :=
    (Perm.viaEmbeddingHom_injective j).comp MulAction.toPerm_injective
  let G := Perm (Fin b)
  let F : G × U →* G × Q := (MonoidHom.id G).prodMap (QuotientGroup.mk' N)
  let i : Fin 2 ↪ Fin (b+2) := Fin.castLEEmb (by omega)
  let C : G × Q →* Perm (Fin (b+2)) :=
    (supportAction i q.range).comp ((MonoidHom.id G).prodMap q.rangeRestrict)
  have hC : Function.Injective C := by
    intro x y hxy
    have he := supportAction_injective i q.range hxy
    exact Prod.ext (congrArg (fun z : G × q.range => z.1) he)
      (hq (congrArg (fun z : G × q.range => z.2.val) he))
  let E := inducedLocalActionEquiv u U
  let X := {H : {K // InducesLocalAction K u U} // localKernel H.val u U = N}
  let source (H : X) : Subgroup (G × U) := (E.symm H.val).2.val
  have recover (H : X) : H.val.val = (source H).map (supportAction u U) := by
    rw [← inducedLocalActionEquiv_apply_subgroup u U (E.symm H.val),show
      inducedLocalActionEquiv u U (E.symm H.val) = H.val from E.apply_symm_apply H.val]
  have hker (H : X) : F.ker ≤ source H := by
    have hN : (source H).goursatSnd = N := by
      have h := inducedLocalActionEquiv_localKernel u U (E.symm H.val)
      change localKernel (E (E.symm H.val)).val u U = _ at h
      rw [Equiv.apply_symm_apply,H.property] at h
      exact h.symm
    rintro ⟨g,l⟩ h
    have hh : (g,QuotientGroup.mk' N l) = (1,1) := MonoidHom.mem_ker.mp h
    have hg : g = 1 := congrArg Prod.fst hh
    have hl : l ∈ N := (QuotientGroup.eq_one_iff l).mp (congrArg Prod.snd hh)
    subst g
    exact Subgroup.mem_goursatSnd.mp (hN.symm ▸ hl)
  let code (H : X) := ((source H).map F).map C
  have hi : Function.Injective code := by
    intro H K h
    have hv := congrArg (Subgroup.comap F) (Subgroup.map_injective hC h)
    rw [Subgroup.comap_map_eq_self (hker H),Subgroup.comap_map_eq_self (hker K)] at hv
    exact Subtype.ext (Subtype.ext ((recover H).trans (hv ▸ (recover K).symm)))
  exact Nat.card_le_card_of_injective code hi

private theorem card_four_proper_axes_le (b : ℕ) (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] [IsCyclic U] :
    Nat.card {H : Subgroup (Perm (Fin (b+4))) // ∃ u,
        InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥} ≤
      (b+4).descFactorial 4 * (Nat.card {N : Subgroup U // N ≠ ⊥} *
        Nat.card (Subgroup (Perm (Fin (b+2))))) := by
  classical
  let : CommGroup U := IsCyclic.commGroup
  have hU := BinaryNormalF.degreeFour_card_eq_four_of_commutative U
  let A := {N : Subgroup U // N ≠ ⊥}
  let T (u : Fin 4 ↪ Fin (b+4)) (N : A) :=
    {H : {K // InducesLocalAction K u U} // localKernel H.val u U = N.val}
  let X := {H : Subgroup (Perm (Fin (b+4))) // ∃ u,
    InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥}
  let mark (H : X) : Σ u : Fin 4 ↪ Fin (b+4), Σ N : A, T u N :=
    ⟨H.property.choose,⟨localKernel H.val H.property.choose U,H.property.choose_spec.2⟩,
      ⟨H.val,H.property.choose_spec.1⟩,rfl⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ u : Fin 4 ↪ Fin (b+4), Σ N : A, T u N => z.2.2.val.val) h)
  have hN (N : A) : Nat.card (U ⧸ N.val) ≤ 2 := by
    have hmin := N.val.one_lt_card_iff_ne_bot.mpr N.property
    have hprod := N.val.card_eq_card_quotient_mul_card_subgroup
    rw [hU] at hprod
    nlinarith only [hprod,Nat.mul_le_mul_left (Nat.card (U ⧸ N.val)) (show 2 ≤ Nat.card N.val by omega)]
  let : Fintype A := Fintype.ofFinite _
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin 4 ↪ Fin (b+4), ∑ _ : A, Nat.card (Subgroup (Perm (Fin (b+2)))) := by
      apply Finset.sum_le_sum
      intro u _
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun N _ => card_four_fixed_axis_le u U N.val (hN N)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,
        Fintype.card_fin,← Nat.card_eq_fintype_card (α := A)]
      rfl

private theorem cyclic_four_proper_axis_ratio_le (b : ℕ) (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] [IsCyclic U] :
    subgroupFamilyRatio (b+4) (fun H => ∃ u, InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥) ≤
      (64*(2:ℝ)^(1/2:ℝ)*(Nat.card {N : Subgroup U // N ≠ ⊥}:ℝ)) *
        ((b+5:ℕ):ℝ)^6*(2:ℝ)^(-((b+2:ℕ):ℝ)/4)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) (b+2) := by
  let n := b+4
  let m := b+2
  let D : ℝ := Nat.card {N : Subgroup U // N ≠ ⊥}
  let V : ℝ := Nat.card (Subgroup (Perm (Fin m)))
  have hd : (n.descFactorial 4 : ℝ) = (m.descFactorial 2 : ℝ)*(n.descFactorial 2 : ℝ) := by
    exact_mod_cast (show n.descFactorial 4 = m.descFactorial 2*n.descFactorial 2 by
      simpa [n,m] using (Nat.descFactorial_mul_descFactorial
        (n := b+4) (k := 2) (m := 4) (by decide)).symm)
  have hmark : ((m.descFactorial 2 : ℕ) : ℝ) ≤ (((n+1:ℕ):ℝ)^2) := by
    exact_mod_cast (Nat.descFactorial_le_pow m 2).trans
      (Nat.pow_le_pow_left (show m ≤ n+1 by dsimp [m,n]; omega) _)
  have hpoint : ((m+2).descFactorial 2:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark (m+2) ≤
      (4*(2:ℝ)^(1/2:ℝ))*(2*(((n+1:ℕ):ℝ)))^4*(2:ℝ)^(-((m:ℕ):ℝ)/4) := by
    have hpow : ((1:ℝ)+1)/4 = (1/2:ℝ) := by norm_num
    have hrate : -((1:ℝ)/4)*m = -((m:ℕ):ℝ)/4 := by ring
    simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.cast_one,hpow,hrate,← Nat.cast_succ,
      show m+2 = n by rfl] using benchmark_pointing_le m 2
  have hV : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m = V/subgroupCountBenchmark m := by simp [subgroupFamilyRatio,V]
  have hVpos : 0 ≤ (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := familyRatio_nonneg _ _
  have hBpos := subgroupCountBenchmark_pos n
  have hMpos := subgroupCountBenchmark_pos m
  rw [subgroupFamilyRatio]
  calc
    _ ≤ ((n.descFactorial 4 : ℝ)*(D*V))/subgroupCountBenchmark n := by
      apply div_le_div_of_nonneg_right _ hBpos.le
      dsimp only [n,D,V,m]
      exact_mod_cast card_four_proper_axes_le b U
    _ = (((m+2).descFactorial 2:ℝ)*subgroupCountBenchmark m/subgroupCountBenchmark (m+2))*
        ((m.descFactorial 2:ℝ)*D)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
      rw [hd,hV,show m+2=n by rfl]
      field_simp [hBpos.ne',hMpos.ne']
    _ ≤ ((4*(2:ℝ)^(1/2:ℝ))*(2*(((n+1:ℕ):ℝ)))^4*(2:ℝ)^(-((m:ℕ):ℝ)/4))*
        ((((n+1:ℕ):ℝ)^2)*D)*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m := by
      apply mul_le_mul_of_nonneg_right _ hVpos
      exact mul_le_mul hpoint (mul_le_mul_of_nonneg_right hmark (by dsimp [D]; positivity))
        (by dsimp [D]; positivity) (by positivity)
    _ = _ := by dsimp only [n,m,D]; ring

private theorem cyclic_four_proper_axis_local_even_polynomial (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] [IsCyclic U] : EvenFamilyPolynomialForwardBound
    (fun _ H => ∃ u, InducesLocalAction H u U ∧ localKernel H u U ≠ ⊥) := by
  let D : ℝ := Nat.card {N : Subgroup U // N ≠ ⊥}
  let K := 64*(2:ℝ)^(1/2:ℝ)*D
  intro k
  refine ⟨K*(2:ℝ)^(6+k:ℕ),by dsimp [K,D]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),
    eventually_shifted_pow_le_mul_two_rpow 1 (6+k) (show (0:ℝ) < 1/8 by norm_num)]
    with n hn hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^(6+k)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(6+k)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  obtain ⟨b,rfl⟩ : ∃ b, n = b+4 := ⟨n-4,by omega⟩
  let m := b+2
  have hm : (b+4:ℝ) ≤ 2*m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hdecay : (2:ℝ)^(-((m:ℕ):ℝ)/4) ≤ (2:ℝ)^(-(1/8:ℝ)*(b+4:ℕ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hrest : (2:ℝ)^(-((1/8:ℝ)/2)*(b+4:ℕ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hprice : ((b+5:ℕ):ℝ)^6*(2:ℝ)^(-(1/8:ℝ)*(b+4:ℕ)) ≤
      (2:ℝ)^(6+k:ℕ)/((b+5:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_right_comm,← pow_add]
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hrest)
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) m ≤ evenForwardSum (b+4) :=
    (Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun t _ => familyRatio_nonneg t _)
      (Finset.mem_range.mpr (show m < b+4+1 by dsimp [m]; omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have h := cyclic_four_proper_axis_ratio_le b U
  apply h.trans
  have hf : ((b+5:ℕ):ℝ)^6*(2:ℝ)^(-((m:ℕ):ℝ)/4) ≤
      (2:ℝ)^(6+k:ℕ)/((b+5:ℕ):ℝ)^k :=
    (mul_le_mul_of_nonneg_left hdecay (by positivity)).trans hprice
  rw [mul_assoc K, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by dsimp [K,D]; positivity))
    hsum (familyRatio_nonneg _ _) (by dsimp [K,D]; positivity)

theorem cyclic_four_proper_axis_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicFourProperAxis H) := by
  let T := {U : Subgroup (Perm (Fin 4)) // IsPretransitive U (Fin 4) ∧ IsCyclic U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u t.val ∧ localKernel H u t.val ≠ ⊥
  have hr := even_family_polynomial_exists_finite P (fun t => by
    let := t.property.1
    let := t.property.2
    exact cyclic_four_proper_axis_local_even_polynomial t.val)
  apply hr.mono
  rintro _ _ _ ⟨U,hU,u,hu,hN⟩
  exact ⟨⟨U,hU⟩,u,hu,hN⟩

theorem cyclic_four_full_axis_exterior_epimorphism {b : ℕ}
    {H : Subgroup (Perm (Fin (b+4)))} {U : Subgroup (Perm (Fin 4))}
    [IsPretransitive U (Fin 4)] [IsCyclic U]
    {u : Fin 4 ↪ Fin (b+4)} (hu : InducesLocalAction H u U)
    (h0 : localKernel H u U = ⊥) :
    ∃ f : inducedExterior u U ⟨H,hu⟩ →* MulZMod4, Function.Surjective f := by
  let : CommGroup U := IsCyclic.commGroup
  let E := inducedLocalActionEquiv u U
  let x := E.symm ⟨H,hu⟩
  let A := orbitQuotientMapEquivFibre (L := U) x.1
  let y := A.symm x.2
  have hy : y.1.val = ⊥ := by
    have hN := orbitQuotientMapEquivFibre_goursatSnd y
    change (A (A.symm x.2)).val.goursatSnd = y.1.val at hN
    rw [Equiv.apply_symm_apply] at hN
    have hx := inducedLocalActionEquiv_localKernel u U x
    change localKernel (E (E.symm ⟨H,hu⟩)).val u U = x.2.val.goursatSnd at hx
    rw [Equiv.apply_symm_apply,h0] at hx
    exact hN.symm.trans hx.symm
  let : y.1.val.Normal := y.1.property
  let e := (QuotientGroup.quotientMulEquivOfEq hy).trans (QuotientGroup.quotientBot (G := U))
  let c : U ≃* MulZMod4 := mulEquivOfCyclicCardEq
    ((BinaryNormalF.degreeFour_card_eq_four_of_commutative U).trans natCard_mulZMod4.symm)
  exact ⟨(c.toMonoidHom.comp e.toMonoidHom).comp y.2.val,
    c.surjective.comp (e.surjective.comp y.2.property)⟩

theorem cyclic_four_full_axis_small_residual {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasCyclicTransitiveOrbit 4 H) (hproper : ¬ HasCyclicFourProperAxis H)
    (hlarge : ¬ HasLargeCyclicFourPacket H) :
    HasCyclicFourFullAxis H ∧ 0 < Nat.card (regularCyclicFourSupports H) ∧
      Nat.card (regularCyclicFourSupports H) < 64*(Nat.log 2 n+1) :=
  ⟨((hasCyclicTransitiveOrbit_four_iff_axes H).mp h).resolve_left hproper,
    regularCyclicFourSupports_count_residual h hlarge⟩

end Erdos1162
end M865

section M880
open Equiv MulAction

namespace Erdos1162

theorem directBoundedBinaryError_of_exterior_and_pair {n m b W : ℕ}
    {H : Subgroup (Perm (Fin n))} {K : Subgroup (Perm (Fin m))}
    {J : Subgroup (Perm (Fin b))} {u : Fin b ↪ Fin n} {v : Fin b ↪ Fin m}
    {a : Fin 2 ↪ Fin m} (hu : InducesLocalAction H u J) (hv : InducesLocalAction K v J)
    (ha : InducesLocalAction K a (symmetricBlock 2))
    (hcover : ∀ y : Fin m, y ∈ Set.range v ∨ y ∈ Set.range a)
    (hbin : IsPGroup 2 K) (hcut : HasOrbitCutoff W H) (hW : 2 < W)
    (hfixed : ∀ x : Fin b, Nat.card (orbit H (u x)) ≠ 1)
    (hbad : ∃ x : Fin b, ¬ HasEvenCriticalOrbitAt H (u x)) :
    DirectBoundedBinaryError W K := by
  have hext (x : Fin b) : Nat.card (orbit K (v x)) = Nat.card (orbit H (u x)) :=
    Nat.card_congr ((hv.actualOrbitEquiv x).symm.trans (hu.actualOrbitEquiv x))
  let : IsPretransitive (symmetricBlock 2) (Fin 2) := ⟨symmetricBlock_transitive 2⟩
  have hpair (y : Fin 2) : Nat.card (orbit K (a y)) = 2 := by
    have he := Nat.card_congr (ha.actualOrbitEquiv y)
    rw [orbit_eq_univ,Nat.card_univ,Nat.card_fin] at he
    exact he.symm
  have hKcut : HasOrbitCutoff W K := by
    intro y
    rcases hcover y with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · rw [hext]
      exact hcut (u x)
    · rw [hpair]
      exact hW
  have hmoves (y : Fin m) : ∃ g : K, g.val y ≠ y := by
    by_contra! hfix
    let : Fintype (orbit K y) := Fintype.ofFinite _
    have hf : y ∈ fixedPoints K (Fin m) := mem_fixedPoints.mpr hfix
    have hcard : Fintype.card (orbit K y) = 1 :=
      (mem_fixedPoints_iff_card_orbit_eq_one (M := K) (a := y)).mp hf
    rw [← Nat.card_eq_fintype_card] at hcard
    rcases hcover y with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · rw [hext] at hcard
      exact hfixed x hcard
    · rw [hpair] at hcard
      omega
  refine ⟨hKcut,⟨hbin,hmoves⟩,?_⟩
  intro hK
  obtain ⟨x,hx⟩ := hbad
  exact hx ((hu.evenCriticalOrbitAt_iff x).mpr ((hv.evenCriticalOrbitAt_iff x).mp (hK (v x))))

end Erdos1162
end M880

section M902
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem InducesLocalAction.isPGroup {p n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin w))} {u : Fin w ↪ Fin n}
    (h : InducesLocalAction H u L) (hH : IsPGroup p H) : IsPGroup p L := by
  classical
  have hx (g : H) : ∃ l : L, ∀ i, g.val (u i) = u (l.val i) := h.1 g g.property
  let f : H →* L := {
    toFun := fun g => (hx g).choose
    map_one' := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact u.injective ((hx 1).choose_spec i).symm
    map_mul' := fun g g' => by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply u.injective
      exact ((hx (g*g')).choose_spec i).symm.trans
        ((congrArg g.val ((hx g').choose_spec i)).trans ((hx g).choose_spec _)) }
  apply hH.of_surjective f
  intro l
  obtain ⟨g,hg,he⟩ := h.2 l
  refine ⟨⟨g,hg⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact u.injective (((hx ⟨g,hg⟩).choose_spec i).symm.trans (he i))

def SafeOddSupportPredecessor {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ¬ IsPGroup 2 H ∨ HasCommonFixedPoint H

theorem safeOddSupportPredecessor_of_induced_odd_support {n w : ℕ} (hw : Odd w)
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin w))} {u : Fin w ↪ Fin n}
    (h : InducesLocalAction H u L) : SafeOddSupportPredecessor H := by
  by_cases hH : IsPGroup 2 H
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnd : ¬ 2 ∣ Nat.card (Fin w) := by
      rw [Nat.card_fin]
      exact Nat.not_even_iff_odd.mpr hw |>.comp even_iff_two_dvd.mpr
    obtain ⟨i,hi⟩ := (h.isPGroup hH).nonempty_fixed_point_of_prime_not_dvd_card (Fin w) hnd
    refine Or.inr ⟨u i,fun g hg => ?_⟩
    obtain ⟨l,hl⟩ := h.1 g hg
    exact (hl i).trans (congrArg u (mem_fixedPoints.mp hi l))
  · exact Or.inl hH

theorem even_safe_odd_support_predecessor_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    EvenFamilyPolynomialForwardBound (fun _ H => SafeOddSupportPredecessor H) := by
  have hb : EvenFamilyPolynomialForwardBound (fun _ H => ¬ IsPGroup 2 H) := by
    apply (show EvenFamilyPolynomialForwardBound (fun n H =>
      H ∉ Set.range (configurationEmbedding n)) from heven).mono
    rintro n hn H hH ⟨x,rfl⟩
    exact hH (configurationEmbedding_isPGroup_of_even hn x)
  exact hb.union even_common_fixed_point_polynomial

theorem card_odd_local_quotient_maps_sum_le_safe_predecessors {b v : ℕ} (hv : Odd v)
    (L : Subgroup (Perm (Fin v))) :
    (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} := by
  classical
  let u : Fin v ↪ Fin (b+v) := Fin.castLEEmb (Nat.le_add_left _ _)
  rw [← card_inducesLocalAction u L]
  let mark (H : {H : Subgroup (Perm (Fin (b+v))) // InducesLocalAction H u L}) :
      {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} :=
    ⟨H.val,safeOddSupportPredecessor_of_induced_odd_support hv H.property⟩
  exact Nat.card_le_card_of_injective mark fun _ _ h =>
    Subtype.ext (congrArg
      (fun H : {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} => H.val) h)

end Erdos1162
end M902

section M954
open Equiv Filter
open scoped commutatorElement

namespace Erdos1162

local instance finiteThreePairMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem permutation_embedding_of_degree_le {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G ≤ n) : ∃ f : G →* Perm (Fin n), Function.Injective f :=
  let e := (Finite.equivFin G).toEmbedding.trans (Fin.castLEEmb hG)
  ⟨(Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G),
    (Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective⟩

private theorem cyclic_six_cover_faithful_five {C T : Type} [Group C] [Group T] [Finite C] [Finite T]
    (hC : Nat.card C = 3) (q : C × (Multiplicative (ZMod 2)) →* T) (hq : Function.Surjective q) :
    ∃ f : T →* Perm (Fin 5), Function.Injective f := by
  let : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  have hb : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have h6 : Nat.card (C × (Multiplicative (ZMod 2))) = 6 := by rw [Nat.card_prod,hC,hb]
  have ht : Nat.card T ≤ 6 := (Nat.card_le_card_of_surjective q hq).trans_eq h6
  by_cases h : Nat.card T = 6
  · let e := (MulEquiv.ofBijective q ((Nat.bijective_iff_surjective_and_card q).mpr
      ⟨hq,h6.trans h.symm⟩)).symm
    obtain ⟨p,hp⟩ := permutation_embedding_of_degree_le (show Nat.card C ≤ 3 by omega)
    obtain ⟨g,hg⟩ := symmetricThree_binary_faithful_five
    let q' := p.prodMap (MonoidHom.id (Multiplicative (ZMod 2)))
    have hq' : Function.Injective q' := Function.Injective.prodMap hp Function.injective_id
    exact ⟨g.comp (q'.comp e.toMonoidHom),hg.comp (hq'.comp e.injective)⟩
  · exact permutation_embedding_of_degree_le (by omega)

theorem alternating_product_proper_quotient_five {C : Type} [Group C] [Finite C]
    (π : alternatingGroup (Fin 4) →* C) (hπ : Function.Surjective π) (hC : Nat.card C = 3)
    (hminimal : ∀ M : Subgroup (alternatingGroup (Fin 4)), M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆)
    (N : Subgroup ThreePairAlternatingProduct) [N.Normal] (hN : N ≠ ⊥) :
    ∃ f : (ThreePairAlternatingProduct ⧸ N) →* Perm (Fin 5), Function.Injective f := by
  rcases central_binary_product_quotient_cases π hπ hminimal habsorb N with ⟨f,hf⟩ | ⟨e⟩ | ⟨e⟩
  · exact cyclic_six_cover_faithful_five hC f hf
  · let e := e.some
    let u := Fin.castLEEmb (by decide : 4 ≤ 5)
    have he := Subtype.val_injective.comp e.injective
    exact ⟨(Perm.viaEmbeddingHom u).comp ((alternatingGroup (Fin 4)).subtype.comp e.toMonoidHom),
      (Perm.viaEmbeddingHom_injective u).comp he⟩
  · let e := e.some
    have hi : N.index = Nat.card ThreePairAlternatingProduct :=
      N.index_eq_card.trans (Nat.card_congr e.toEquiv)
    have hmul : Nat.card N * N.index = 1 * N.index := by
      rw [N.card_mul_index,hi,one_mul]
    have he : Nat.card N = 1 := Nat.eq_of_mul_eq_mul_right
      (by rw [hi]; exact Nat.card_pos) hmul
    exact (hN ((Subgroup.eq_bot_iff_card N).mpr he)).elim

theorem alternating_four_binary_even_polynomial {C : Type} [Group C] [Finite C]
    (π : alternatingGroup (Fin 4) →* C) (hπ : Function.Surjective π) (hC : Nat.card C = 3)
    (hminimal : ∀ M : Subgroup (alternatingGroup (Fin 4)), M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆)
    (U : Subgroup (Perm (Fin 6))) (e : U ≃* ThreePairAlternatingProduct) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let D : ℝ := Nat.card (ThreePairAlternatingProduct ≃* ThreePairAlternatingProduct)
  apply even_local_action_polynomial_of_proper_quotients (by decide : 2 ≤ 6) U
    (D := D) (a := 8/15) (Nat.cast_nonneg _) (by norm_num) (by norm_num)
  · intro N hnormal hN
    let M := N.map e.toMonoidHom
    let : M.Normal := hnormal.map e.toMonoidHom e.surjective
    have hM : M ≠ ⊥ := by
      intro h
      apply hN
      apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
      exact h.trans (Subgroup.map_bot e.toMonoidHom).symm
    obtain ⟨f,hf⟩ := alternating_product_proper_quotient_five π hπ hC hminimal habsorb M hM
    let e₀ := QuotientGroup.congr N M e rfl
    exact ⟨f.comp e₀.toMonoidHom,hf.comp e₀.injective⟩
  · filter_upwards [] with b
    intro J
    let : IsCyclic (Multiplicative (ZMod 2)) := inferInstance
    let f (u : {f : J →* U // Function.Surjective f}) :
        {f : J →* ThreePairAlternatingProduct // Function.Surjective f} :=
      ⟨e.toMonoidHom.comp u.val,e.surjective.comp u.property⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply MonoidHom.ext
      intro q
      exact e.injective (DFunLike.congr_fun (congrArg Subtype.val he) q)
    have hraw := epimorphism_card_le_of_power_character 2 threePairAlternatingCore
      threePairAlternatingCore_square threePairAlternatingCore_contains_cube
      threePairAlternatingCore_centralizer_le threePairAlternatingCharacter
      threePairAlternatingCharacter_separates J
    exact (by exact_mod_cast Nat.card_le_card_of_injective f hf :
      (Nat.card {f : J →* U // Function.Surjective f}:ℝ) ≤
        Nat.card {f : J →* ThreePairAlternatingProduct // Function.Surjective f}).trans hraw

end Erdos1162
end M954

section M960
open Equiv Filter MulAction

namespace Erdos1162

theorem exists_perm_embedding_of_card_le {G : Type} [Group G] [Finite G]
    {v : ℕ} (hG : Nat.card G ≤ v) :
    ∃ f : G →* Perm (Fin v), Function.Injective f := by
  let ρ := MulAction.toPermHom G G
  have hρ : Function.Injective ρ := by
    intro x y h
    have h₁ := congrArg (fun g : Perm G => g 1) h
    change x*1 = y*1 at h₁
    simpa only [mul_one] using h₁
  let e := Finite.equivFin G
  let u := Fin.castLEEmb hG
  exact ⟨(Perm.viaEmbeddingHom u).comp (e.permCongrHom.toMonoidHom.comp ρ),
    (Perm.viaEmbeddingHom_injective u).comp (e.permCongrHom.injective.comp hρ)⟩

theorem exists_perm_embedding_of_small_epimorphic_image
    {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] {v : ℕ}
    (hG : Nat.card G ≤ 2*v) (ρ : G →* Perm (Fin v)) (hρ : Function.Injective ρ)
    (f : G →* Q) (hf : Function.Surjective f) :
    ∃ g : Q →* Perm (Fin v), Function.Injective g := by
  by_cases hi : Function.Injective f
  · let e := MulEquiv.ofBijective f ⟨hi,hf⟩
    exact ⟨ρ.comp e.symm.toMonoidHom,hρ.comp e.symm.injective⟩
  · have hker : 2 ≤ Nat.card f.ker := by
      by_contra h
      apply hi
      apply (MonoidHom.ker_eq_bot_iff f).mp
      apply Subgroup.card_eq_one.mp
      exact le_antisymm (by omega) (Nat.card_pos (α := f.ker))
    have heq := Subgroup.card_ker_mul_card_of_surjective hf
    apply exists_perm_embedding_of_card_le
    nlinarith [Nat.mul_le_mul_right (Nat.card Q) hker]

theorem six_ternary_quotient_even_polynomial
    (U : Subgroup (Perm (Fin 6))) (A : Subgroup U) [A.Normal]
    (hA : ∀ a : A, a ^ 3 = 1) (hU : ∀ u : U, u ^ 4 ∈ A)
    (hcentral : Subgroup.centralizer (A : Set U) ≤ A)
    (χ : A →* Multiplicative (ZMod 3))
    (hχ : ∀ a : A, (∀ u : U, χ (MulAut.conjNormal u a) = 1) → a = 1)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin 5), Function.Injective f) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  apply even_local_action_polynomial_of_proper_quotients (by decide : 2 ≤ 6) U
    (D := Nat.card (U ≃* U)) (a := 8/15) (Nat.cast_nonneg _) (by norm_num) (by norm_num) haxes
  filter_upwards [] with b
  exact fun J => epimorphism_card_le_of_power_character 3 A hA hU hcentral χ hχ J

end Erdos1162
end M960

section M1028
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem nine_diagonal_orbit_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasNineDiagonalOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply nine_diagonal_quotient_comparison_family_forward_row NineDiagonalLocalAction
  intro U hU
  obtain ⟨htrans,x,B,hB,hsize,hdiag,hreflection⟩ := hU
  let := htrans
  exact nine_diagonal_quotient_maps_le U hB hsize hdiag hreflection

theorem nine_diagonal_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineDiagonalOrbit H) := by
  obtain ⟨K,hK,h⟩ := nine_diagonal_orbit_forward_row
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)

end Erdos1162
end M1028

section M244
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryNormalF ExtraspecialBinaryModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem extraspecial_unit_normalF_packet_of_derived_denominator
    (htop : F.blockPerm.range = ExtraspecialBlock.finBlock) (hAb : Nat.card (Group.Abelianization U) = 32)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  apply F.extraspecial_unit_packet_of_full_axes htop hAb N hND hnonab
  intro hfull _ a ha hA
  obtain ⟨B,C,hC,hAC,hzdisp,hBdisp,hCcard,hcenter⟩ :=
    exists_fullProperF_axis_data _ a ha hA
  exact F.extraspecial_full_properF_packet htop hfull N
    properF_centralTop properF_centralTop_mem_center B C hC hAC hzdisp hBdisp hCcard hcenter

theorem extraspecial_rank_five_normalF_packet
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U = 5) (hexp : ∀ a : Group.Abelianization U, a^2 = 1)
    (N : Subgroup U) [N.Normal] (hquot : Group.rank (U ⧸ N) = Group.rank U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  have hAb := card_abelianization_of_sq_eq_one hU hexp
  rw [hrank] at hAb
  have hND := ker_le_commutator_of_rank_eq hU
    (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hexp hquot
  rw [QuotientGroup.ker_mk'] at hND
  exact F.extraspecial_unit_normalF_packet_of_derived_denominator htop hAb N hND hnonab

end Erdos1162.CyclicBlockCoordinates
end M244

section M284
namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule BinaryHighTop

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem high_top_normalGen_kernel (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    (hlarge : 32 < Nat.card F.blockPerm.range) : normalGenerationNumber F.blockKernel = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have htopP := hU.of_surjective f hf
  have hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1 := by
    intro hs
    have h := F.card_top_eq_eight_of_elementary hs
    omega
  have hKupper :=
    F.normalGenerationNumber_le_card_div_four hU inferInstance hsq (N := F.blockKernel) le_rfl
  rw [Nat.card_fin] at hKupper
  have hTupper : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply (degreeEight_normalGen_le_three_or_conj_finBlock F.blockPerm.range htopP ⊤).resolve_right
    rintro ⟨_,e,he⟩
    let eq := ((MulAut.conj e).subgroupMap F.blockPerm.range).trans (MulEquiv.subgroupCongr he)
    exact (Nat.not_lt_of_ge ((Nat.card_congr eq.toEquiv).trans ExtraspecialBlock.card_finBlock).le) hlarge
  let : Group.IsNilpotent U := hU.isNilpotent
  have h := normalGenerationNumber_le_add_of_le f hf (⊤ : Subgroup U) (b := 3) le_rfl
    (by rw [Subgroup.map_top_of_surjective f hf]; exact hTupper)
  rw [normalGenerationNumber_top_eq_rank,top_inf_eq,
    show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _] at h
  omega

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem extraspecial_submodule_stable_of_top (hE : ExtraspecialBlock.finBlock ≤ F.blockPerm.range)
    {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} (hM : Stable F.blockPerm.range M) :
    Stable ExtraspecialBlock.finBlock M := by
  intro g v hv
  exact hM ⟨g.val,hE g.property⟩ v hv

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem augmentation_finBlock_le (hE : ExtraspecialBlock.finBlock ≤ F.blockPerm.range)
    (K : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    binaryAugmentation ExtraspecialBlock.finBlock K ≤ binaryAugmentation F.blockPerm.range K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,v⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨⟨g.val,hE g.property⟩,v⟩,rfl⟩

omit [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem highTop_card_kernel_eq_four_mul_augmentation (hU : IsPGroup 2 U)
    (hK : normalGenerationNumber F.blockKernel = 2) :
    Nat.card (F.normalSpace F.blockKernel le_rfl) =
      4 * Nat.card (binaryAugmentation F.blockPerm.range (F.normalSpace F.blockKernel le_rfl)) := by
  let D := relativeBurnsideDenominator F.blockKernel
  have hDK : D ≤ F.blockKernel := relativeBurnsideDenominator_le _
  rw [← F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl,
    F.card_normalSpace_eq,F.card_normalSpace_eq]
  have hc := D.relIndex_mul_card (K := F.blockKernel)
  rw [inf_eq_left.mpr hDK] at hc
  change (relativeBurnsideDenominator F.blockKernel).relIndex F.blockKernel * Nat.card D =
    Nat.card F.blockKernel at hc
  rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hK] at hc
  exact hc.symm

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem top_word_actWord_eq (g : F.blockPerm.range) (w : Fin 128)
    (hg : g.val = elementPermutation ⟨w⟩) (a : BitVec 8) :
    vector (actWord w a) = shift g⁻¹ (vector a) := by
  funext i
  rw [vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) = vector a (g.val i)
  rw [hg,elementPermutation_apply,action_word_eq_bitAction]

theorem large_top_rank_five_kernel_profile
    (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U) (hlarge : 32 < Nat.card F.blockPerm.range)
    (H : Subgroup Element) (m : Mask) (hH : F.blockPerm.range = H.map elementPermutation)
    (hm : IndexTwoCensus.members H = maskRow m)
    (hrow : m ∈ [259512229402444357352478392854987422915,
      260215927645423530883757052741940396995,338953159128644469015403805423079260415,
      340282366920938463463374607431768211455])
    (hE : ExtraspecialBlock.finBlock ≤ F.blockPerm.range) :
    let K := F.normalSpace F.blockKernel le_rfl
    let R := binaryAugmentation F.blockPerm.range K
    ∃ k : Fin 15, RankFivePair m k ∧ Nat.card K = 4 * Nat.card R ∧
      (∀ v : BitVec 8, vector v ∈ K ↔ inMask (moduleMask k) v = true) ∧
      (∀ v : BitVec 8, vector v ∈ R ↔ inMask (augmentationMask k) v = true) := by
  let K := F.normalSpace F.blockKernel le_rfl
  let R := binaryAugmentation F.blockPerm.range K
  let R₀ := binaryAugmentation ExtraspecialBlock.finBlock K
  have hK := F.high_top_normalGen_kernel hU hrank hlarge
  have hcard : Nat.card K = 4 * Nat.card R := F.highTop_card_kernel_eq_four_mul_augmentation hU hK
  have hstable : Stable F.blockPerm.range K := F.normalSpace_stable _ _
  obtain ⟨k,hk⟩ := exists_moduleMask K (F.extraspecial_submodule_stable_of_top hE hstable)
  have hsR₀ (v : BitVec 8) : vector v ∈ R₀ ↔ inMask (augmentationMask k) v = true := by
    rw [show R₀ = binaryAugmentation ExtraspecialBlock.finBlock K from rfl,
      augmentation_eq_submoduleOfCodes K k hk,mem_submoduleOfCodes,augmentationMask,inMask_span]
  have hKcard : Nat.card K = axisCodeCount k := card_of_codedSpan _ _ (axis_codedSpan_nodup k).1
    (fun v => (hk v).trans (inMask_span _ _))
  have hR₀card : Nat.card R₀ = axisAugmentationCount k := card_of_codedSpan _ _ (axis_codedSpan_nodup k).2
    (fun v => (hsR₀ v).trans (inMask_span _ _))
  have hle : R₀ ≤ R := F.augmentation_finBlock_le hE K
  have hcardle := Nat.card_le_card_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hkd := extraspecial_head_le_two_check k
  have hecard : Nat.card R ≤ Nat.card R₀ := by omega
  have hRe : R₀ = R := SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le
    (Set.toFinite (R : Set (Fin 8 → ZMod 2))) hle hecard)
  have hR (v : BitVec 8) : vector v ∈ R ↔ inMask (augmentationMask k) v = true := hRe ▸ hsR₀ v
  have hsize : axisCodeCount k = 4 * axisAugmentationCount k := by omega
  have htest : kernelRowTest m k = true := by
    apply List.all_eq_true.mpr
    intro w hw
    have hHg : (⟨w⟩ : Element) ∈ H := by
      apply IndexTwoCensus.mem_members.mp
      rw [hm]
      exact mem_maskRow.mpr (List.mem_filter.mp hw).2
    let g : F.blockPerm.range := ⟨elementPermutation ⟨w⟩,hH.symm ▸ ⟨⟨w⟩,hHg,rfl⟩⟩
    apply List.all_eq_true.mpr
    intro a ha
    have haK : vector a ∈ K := (hk a).mpr
      ((inMask_span _ _).mpr (basis_mem_codedSpan ha))
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply (hk _).mp
      rw [F.top_word_actWord_eq g w rfl]
      exact hstable g⁻¹ _ haK
    · apply (hR _).mp
      rw [vector_xor,F.top_word_actWord_eq g w rfl]
      exact Submodule.subset_span ⟨⟨g⁻¹,⟨vector a,haK⟩⟩,rfl⟩
  exact ⟨k,rankFivePairCheck m hrow k hsize htest,hcard,hk,hR⟩

end Erdos1162.CyclicBlockCoordinates
end M284

section M307
open Equiv MulAction

namespace Erdos1162

private theorem index_eq_two_of_five_le_normalGenerationNumber_fin
    {U : Subgroup (Perm (Fin 16))} (hU : IsPGroup 2 U) (htrans : IsPretransitive U (Fin 16))
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    N.index = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPretransitive U (Fin 16) := htrans
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by simp) htrans hU (Fin 8) (by simp)
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
  by_cases hfull : P = ⊤
  · exact C.index_two_of_full_image_of_five_le_normalGen hU N hproper hfive hfull
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · exact (C.elementary_top_kernel_le_of_rank_five_proper_image hU hsq N hfull hfive).2.1
  have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC (not_forall.mp hsq) N
  change normalGenerationNumber N ≤ Nat.card (Fin 8) / 4 + normalGenerationNumber P at hbound
  rw [Nat.card_fin] at hbound
  have htrans' (i j : Fin 8) : ∃ g ∈ C.blockPerm.range, g i = j := by
    obtain ⟨g, hg⟩ := hC.exists_smul_eq i j
    exact ⟨g.val, g.property, hg⟩
  obtain ⟨p, hp⟩ :=
    (normalGenerationNumber_le_two_or_map_conj_eq_finBlock hB htrans' P hfull).resolve_left
      (by omega)
  have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
    ext q i
    rfl
  have htop : (C.reindex p).blockPerm.range = ExtraspecialBlock.finBlock := by
    rwa [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
  let : IsPretransitive (C.reindex p).blockPerm.range (Fin 8) :=
    (C.isPretransitive_reindex_iff p).mpr hC
  have hproper' : N.map (C.reindex p).blockPerm.rangeRestrict ≠ ⊤ := by
    intro h
    apply hfull
    apply Subgroup.comap_injective C.blockPerm.rangeRestrict_surjective
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, MonoidHom.ker_rangeRestrict]
    have h' := congrArg (Subgroup.comap (C.reindex p).blockPerm.rangeRestrict) h
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, MonoidHom.ker_rangeRestrict] at h'
    change N ⊔ (C.reindex p).blockKernel = ⊤ at h'
    simpa only [CyclicBlockCoordinates.reindex_blockKernel] using h'
  exact (C.reindex p).proper_rank_five_extraspecial_top_index_two_of_proper_image hU htop N
    hproper' hfive

theorem index_eq_two_of_five_le_normalGenerationNumber_of_card_eq_sixteen
    {X : Type*} [Finite X] {U : Subgroup (Perm X)} (hU : IsPGroup 2 U)
    (htrans : IsPretransitive U X) (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal]
    (hproper : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) : N.index = 2 := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hMproper : M ≠ ⊤ := by
    intro h
    exact hproper (φ.mapSubgroup.injective (h.trans (Subgroup.map_equiv_top φ).symm))
  rw [← N.index_map_equiv φ]
  exact index_eq_two_of_five_le_normalGenerationNumber_fin (hU.of_equiv φ)
    (isPretransitive_numberedGroup_iff.mpr htrans) M hMproper
    ((normalGenerationNumber_map_equiv φ N).symm ▸ hfive)

theorem quotientLogBound_of_hasExcess_two_of_degree_sixteen {U : Subgroup (Perm (Fin 16))}
    (hU : IsPGroup 2 U) (htrans : IsPretransitive U (Fin 16)) (hexcess : HasExcess U 16 2)
    (N : Subgroup U) [N.Normal] (hQ : ¬ IsMulCommutative (U ⧸ N)) :
    HasQuotientLogBound (U ⧸ N) (5 / 4) 8 4 := by
  obtain ⟨W, hW, hgen⟩ := hexcess.1
  let : W.Normal := hW
  have hgen' : normalGenerationNumber W = 6 := by
    norm_num at hgen
    exact_mod_cast hgen
  have hrank : 6 ≤ Group.rank U := by
    by_cases htop : W = ⊤
    · let : Group.IsNilpotent U := hU.isNilpotent
      rw [htop, normalGenerationNumber_top_eq_rank] at hgen'
      exact hgen'.ge
    · exact six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
        hU htrans (Nat.card_fin 16) W htop (by omega)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPretransitive U (Fin 16) := htrans
  obtain ⟨C, hC, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by simp) htrans hU (Fin 8) (by simp)
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · exact C.regular_rank_six_normalF_packet hU hsq hrank N (fun h => hQ ⟨⟨h⟩⟩)
  obtain ⟨_, _, _, p, hp⟩ := C.nonelementary_top_rank_six_profile hU hrank hsq
  have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
    ext q i
    rfl
  have htop : (C.reindex p).blockPerm.range = ExtraspecialBlock.finBlock := by
    rwa [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
  exact (C.reindex p).quotientLogBound_of_extraspecial_block_group hU htop hrank N hQ le_rfl

end Erdos1162
end M307

noncomputable section M407
namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration AlgebraicNormalForm
open AlgebraicNormalForm (digitSet)
open BinaryQuadraticRigidity AlgebraicNormalForm

private theorem quadratic_shear_has_low_mask : ∀ a b : Fin 16, 11 ≤ a.val →
    digitSet b ∈ commonShearFamily → gradedMask a ≠ b := by
  decide +kernel

theorem generated_six_of_rank_six_elementary_kernel
    {X I : Type} [Finite I] {U : Subgroup (Equiv.Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [MulAction.IsPretransitive F.blockPerm.range I]
    (h16 : Nat.card I = 16) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1)
    (hrank : normalGenerationNumber F.blockKernel = 6)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  obtain ⟨e, htranslations⟩ := F.exists_elementary_sixteen_translations h16 hpow
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let W := F.normalSpace F.blockKernel le_rfl
  have hW : Stable U W := F.binary_normalSpace_stable F.blockKernel le_rfl
  have hn : ¬ Generated U W 5 := by
    intro h
    have hh := F.normalGen_le_of_binary_generated F.blockKernel le_rfl 5 h
    omega
  have hT : ∀ i : Fin 4, ∃ u : U, ∀ j, u⁻¹ • e.symm j = e.symm (translate j i) := htranslations
  have hQ := quadratic_eq_of_not_generated_five W hW (gradedCoordinates e)
    (gradedCoordinates_injective e) (fun v _ a b hba hv =>
      exists_leading_translate_of_below e hT v a b hba hv) hn
  apply F.generated_six_of_translations_and_shears e htranslations _ M hM
  intro b hb
  let v : I → ZMod 2 := fun x => monomialFunction (digitSet b) (e x)
  have hv : v ∈ W := by
    rw [hQ]
    intro a ha
    change gradedCoordinates e v a = 0
    have hfun : (fun j => v (e.symm j)) = monomialFunction (digitSet b) := by
      funext j
      simp only [v, Equiv.apply_symm_apply]
    change moebiusTransform (fun j => v (e.symm j)) (gradedMask a) = 0
    rw [hfun, moebiusTransform_monomialFunction]
    simp [quadratic_shear_has_low_mask a b ha hb]
  change ∃ k : F.blockKernel, F.displacement k = v at hv
  obtain ⟨k,hk⟩ := hv
  refine ⟨k, ?_⟩
  intro j
  rw [hk]
  exact congrArg (monomialFunction (digitSet b)) (e.apply_symm_apply j)

end Erdos1162.CyclicBlockCoordinates

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

theorem binary_degree_thirty_two_width_six_of_nonelementary_frames
    (h : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
      (¬ ∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 6 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6) :
    BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  refine @binary_degree_thirty_two_width_six_of_frame_branches ?_ h
  intro X I _ _ U _ F _ _ _ h16 hpow hK _ M hM
  exact F.generated_six_of_rank_six_elementary_kernel h16 hpow hK M hM

end Erdos1162
end M407

section M411
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialBinaryModule TreeSylowEight BinaryPermutationGeneration

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem exists_zeroLiftTop_reorient_of_extraspecial_k14
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hM : ∀ w : BitVec 8, vector w ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)
    (hAug : ∀ w : BitVec 8, vector w ∈ binaryAugmentation ExtraspecialBlock.finBlock
      (F.normalSpace F.blockKernel le_rfl) ↔ inMask k14Masks.2 w = true) :
    ∃ a : Fin 8 → ZMod 2, (F.reorient a).zeroLiftTop = ⊤ := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDker : D ≤ K := relativeBurnsideDenominator_le K
  let M := F.normalSpace K le_rfl
  let A := binaryAugmentation ExtraspecialBlock.finBlock M
  have hsq := F.exists_nontrivial_square_of_extraspecial_top (MulEquiv.subgroupCongr htop)
  have hD : D = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ K :=
    (F.nonelementary_top_rank_six_profile hU hrank hsq).2.2.1
  have hc : commutator U ≤ relativeBurnsideDenominator (⊤ : Subgroup U) :=
    commutator_le_relativeBurnsideDenominator ⊤ ⊤
  have hA : F.normalSpace D hDker = A := by
    change F.normalSpace D hDker = binaryAugmentation ExtraspecialBlock.finBlock M
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hgen_mem (i : Fin 4) : action (word (carryGenerator i)) ∈ F.blockPerm.range := by
    rw [htop,← closure_carryGenerator_actions_eq_finBlock]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  choose u hu using hgen_mem
  have hgen : Subgroup.closure (Set.range fun i : Fin 4 => F.blockPerm (u i)) = F.blockPerm.range := by
    rw [show (fun i => F.blockPerm (u i)) = (fun i => action (word (carryGenerator i))) from funext hu,
      closure_carryGenerator_actions_eq_finBlock,htop]
  let x : Fin 4 → Fin 8 → ZMod 2 := fun i => F.displacement (u i)
  have hs (i : Fin 4) : carryMaskMem k14Masks.1 (carryOffsets (squareLetters i) x) := by
    apply (carryMaskMem_iff hM).mpr
    rw [← F.bits_carrySquare u hu]
    exact ⟨⟨(u i)^2,F.top_square_mem_ker u hu i⟩,rfl⟩
  have hr (r : Fin 11) : carryMaskMem k14Masks.2 (carryOffsets (carryRelator r) x) := by
    apply (carryMaskMem_iff hAug).mpr
    change carryOffsets (carryRelator r) x ∈ A
    rw [← hA,← F.bits_carryRelator u hu]
    let a := evalCarryLetters u (carryRelator r)
    have ha : a ∈ D := by
      rw [hD]
      exact ⟨hc (evalCarryLetters_derived_mem_commutator u (extraspecialRelator r)),F.carryRelator_mem_ker u hu r⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨a,ha⟩ := k14_exists_source_orientation x hs hr
  let E := F.reorient a
  have htopE : E.blockPerm = F.blockPerm := F.top_reorient a
  have hkerE : E.blockKernel = F.blockKernel := F.moveBasePoints_blockKernel a
  have hspace : E.normalSpace E.blockKernel le_rfl = F.normalSpace F.blockKernel le_rfl := by
    have heq (B : Subgroup U) (hB : E.blockKernel = B) :
        E.normalSpace E.blockKernel le_rfl = E.normalSpace B hB.ge := by
      subst B
      rfl
    exact (heq F.blockKernel hkerE).trans (F.normalSpace_reorient a F.blockKernel le_rfl)
  refine ⟨a,E.zeroLiftTop_eq_top_of_lifts u ?_ ?_⟩
  · apply Subgroup.map_injective E.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top]
    change Subgroup.closure (E.blockPerm.range.subtype '' Set.range fun i => E.blockPerm.rangeRestrict (u i)) = _
    rw [← Set.range_comp,Subgroup.range_subtype]
    change Subgroup.closure (Set.range fun i => E.blockPerm (u i)) = E.blockPerm.range
    rwa [htopE]
  · intro i
    have h := (carryMaskMem_iff hM).mp (ha i)
    have hoff : E.displacement (u i) = x i + (fun j => a (bitAction (carryGenerator i) j)) - a := by
      funext j
      change (F.reorient a).displacement (u i) j = _
      rw [F.offset_reorient,hu i,action_word_eq_bitAction]
      change F.displacement (u i) j + a j + a (bitAction (carryGenerator i) j) =
        F.displacement (u i) j + a (bitAction (carryGenerator i) j) - a j
      rw [CharTwo.sub_eq_add,add_right_comm]
    change E.displacement (u i) ∈ E.normalSpace E.blockKernel le_rfl
    rw [hspace,hoff]
    exact h

end Erdos1162.CyclicBlockCoordinates
end M411

section M415
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightCarry

def regularEightDirection (i : Fin 3) : BitVec 3 := BitVec.ofNat 3 (2^i.val)

private theorem regularEightDirection_ne_zero : ∀ i, regularEightDirection i ≠ 0 := by
  decide +kernel

private theorem regularEightDirection_injective : Function.Injective regularEightDirection := by
  unfold Function.Injective
  decide +kernel

private theorem regularEightDirection_spans : ∀ x : BitVec 3, ∃ a b d : Bool,
    ((if a then regularEightDirection 0 else 0) ^^^ (if b then regularEightDirection 1 else 0)) ^^^
      (if d then regularEightDirection 2 else 0) = x := by
  decide +kernel

private theorem exists_regular_eight_standard_lifts {X : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (e : Fin 8 ≃ BitVec 3)
    (c : F.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x) :
    ∃ u : Fin 3 → U,
      (∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i) ∧
      Subgroup.closure (Set.range fun i => F.blockPerm (u i)) = F.blockPerm.range := by
  choose u hu using fun i : Fin 3 => (hc.comp F.blockPerm.rangeRestrict_surjective) (regularEightDirection i)
  change ∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i at hu
  have hci := injective_xor_actor e.injective he
  have h1 : c 1 = 0 := by
    simpa only [one_mul,BitVec.xor_self,BitVec.ofNat_eq_ofNat] using xor_actor_mul he 1 1
  let H := Subgroup.closure (Set.range fun i => F.blockPerm (u i))
  have hU (i : Fin 3) : F.blockPerm (u i) ∈ H := Subgroup.subset_closure (Set.mem_range_self i)
  refine ⟨u,hu,le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  · intro t ht
    let g : F.blockPerm.range := ⟨t,ht⟩
    obtain ⟨a,b,d,hbits⟩ := regularEightDirection_spans (c g)
    let f (i : Fin 3) (z : Bool) : F.blockPerm.range := if z then F.blockPerm.rangeRestrict (u i) else 1
    have hf (i : Fin 3) (z : Bool) : c (f i z) = if z then regularEightDirection i else 0 := by
      cases z <;> simp [f,h1,hu]
    have hm (i : Fin 3) (z : Bool) : (f i z).val ∈ H := by
      cases z
      · exact H.one_mem
      · exact hU i
    have hprod : f 0 a * f 1 b * f 2 d = g := hci (by
      rw [xor_actor_mul he (f 0 a * f 1 b),xor_actor_mul he (f 0 a),hf,hf,hf]
      exact hbits)
    have hp : (f 0 a * f 1 b * f 2 d).val ∈ H := H.mul_mem (H.mul_mem (hm 0 a) (hm 1 b)) (hm 2 d)
    have hg : (f 0 a * f 1 b * f 2 d).val = t := congrArg Subtype.val hprod
    exact hg ▸ hp

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

open ElementaryEightModule in

theorem exists_source_orientation_of_regular_rank_six_row27
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (hrow : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    ∃ (u : Fin 3 → U) (a : Fin 8 → ZMod 2),
      (∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i) ∧
      Subgroup.closure (Set.range fun i => F.blockPerm (u i)) = F.blockPerm.range ∧
      ∀ i, F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a ∈ F.normalSpace F.blockKernel le_rfl := by
  obtain ⟨hKrank,_,hD⟩ := F.regular_top_rank_six_profile hU hrank hsq
  obtain ⟨u,hu,hgen⟩ := F.exists_regular_eight_standard_lifts e c hc he
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects K)).Normal
  let L := elementaryEightLabelMap e
  let B := (F.normalSpace K le_rfl).map L.toLinearMap
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = augmentation B := by
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he _
  have hcard (M : Subgroup U) (hM : M ≤ K) : Nat.card ((F.normalSpace M hM).map L.toLinearMap) = Nat.card M :=
    (Nat.card_congr (L.submoduleMap (F.normalSpace M hM)).toEquiv).symm.trans (F.card_normalSpace_eq M hM)
  have hDindex : D.relIndex K = 8 := by
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU K,hKrank]
    decide
  have hhead : Nat.card B = 8 * Nat.card (augmentation B) := by
    rw [hcard K le_rfl,← hAug,hcard D hDK]
    have h := D.relIndex_mul_card (K := K)
    rw [hDindex,inf_eq_left.mpr hDK] at h
    exact h.symm
  have hSquare (i : Fin 3) : (u i)^2 ∈ D := by
    change (u i)^2 ∈ relativeBurnsideDenominator F.blockKernel
    rw [hD]
    refine ⟨Subgroup.subset_normalClosure (Or.inr ⟨⟨u i,Subgroup.mem_top _⟩,rfl⟩),?_⟩
    change F.blockPerm ((u i)^2) = 1
    rw [map_pow,hsq]
  have hMixed (i j : Fin 3) : ⁅u i,u j⁆ ∈ D := by
    change ⁅u i,u j⁆ ∈ relativeBurnsideDenominator F.blockKernel
    rw [hD]
    refine ⟨Subgroup.subset_normalClosure (Or.inl ⟨⟨u i,⟨u j,Subgroup.mem_top _⟩⟩,rfl⟩),?_⟩
    change F.blockPerm ⁅u i,u j⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,← map_mul,← map_mul]
    let f := F.blockPerm.rangeRestrict
    have hcomm : f (u i * u j) = f (u j * u i) :=
      (injective_xor_actor e.injective he) (by rw [map_mul,map_mul,xor_actor_mul he,xor_actor_mul he,BitVec.xor_comm])
    exact congrArg Subtype.val hcomm
  obtain ⟨a,ha⟩ := F.exists_source_orientation_of_regular_eight_carries e c he u
    (fun i => hu i ▸ regularEightDirection_ne_zero i)
    (fun i j hij => regularEightDirection_injective ((hu i).symm.trans (hij.trans (hu j))))
    (row27_mem_iff_inJ2 B hrow) D hDK
    (fun z hz => (row27_augmentation B hrow hhead z).mp (hAug ▸ hz))
    hSquare (fun i j _ => hMixed i j)
  exact ⟨u,a,hu,hgen,ha⟩

end Erdos1162.CyclicBlockCoordinates
end M415

section M419
namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementaryEightModule Equiv MulAction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem row45_mask_contains_pairs : ∀ i j : BitVec 3,
    maskHas (regularRows 45).mask (encode (Pi.single i 1 + Pi.single j 1)) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem row27_mask_card : (maskFinset (regularRows 27).mask).card = 16 := by
  decide +kernel

private theorem elementaryEightLabelMap_single (e : Fin 8 ≃ BitVec 3) (i : Fin 8) :
    elementaryEightLabelMap e (Pi.single i 1) = Pi.single (e i) 1 := by
  funext j
  change (Pi.single i 1 : Fin 8 → ZMod 2) (e.symm j) = (Pi.single (e i) 1 : BitVec 3 → ZMod 2) j
  by_cases h : j = e i
  · subst j
    simp
  · have h' : e.symm j ≠ i := by
      intro he
      exact h ((e.apply_symm_apply j).symm.trans (congrArg e he))
    simp [h,h']

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem regular_top_pairs_of_head_row45 (e : Fin 8 ≃ BitVec 3)
    (hrow : ∀ v, maskHas (regularRows 45).mask v ↔
      decode v ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (i j : Fin 8) :
    Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl := by
  let L := elementaryEightLabelMap e
  let w : Fin 8 → ZMod 2 := Pi.single i 1 + Pi.single j 1
  have hv : L w = Pi.single (e i) 1 + Pi.single (e j) 1 := by
    change elementaryEightLabelMap e (Pi.single i 1 + Pi.single j 1) = _
    rw [map_add,elementaryEightLabelMap_single,elementaryEightLabelMap_single]
  have h := (hrow _).mp (row45_mask_contains_pairs (e i) (e j))
  rw [decode_encode,← hv] at h
  obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp h
  change L a = L w at he
  change w ∈ F.normalSpace F.blockKernel le_rfl
  rw [← L.injective he]
  exact ha

theorem regular_top_head_row27_of_not_generated_three
    [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] (hU : IsPGroup 2 U)
    (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M)
    (hwide : ¬ Generated U M 3) :
    ∀ v, maskHas (regularRows 27).mask v ↔
      decode v ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap := by
  obtain ⟨hKrank,_,_⟩ := F.regular_top_rank_six_profile hU hrank hsq
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let L := elementaryEightLabelMap e
  let V := F.normalSpace K le_rfl
  let W := V.map L.toLinearMap
  have hW : ElementaryEightModule.Stable W :=
    elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable K le_rfl)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = ElementaryEightModule.augmentation W := by
    change (F.normalSpace (relativeBurnsideDenominator K) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he V
  have hHead : Nat.card W = 8*Nat.card (ElementaryEightModule.augmentation W) := by
    have hIdx := relativeBurnside_relIndex_eq_pow_normalGen hU K
    change normalGenerationNumber K = 3 at hKrank
    rw [hKrank] at hIdx
    change D.relIndex K = 8 at hIdx
    have hSize := D.relIndex_mul_card K
    rw [hIdx,inf_of_le_left hDK] at hSize
    rw [← hAug,← Nat.card_congr (L.submoduleMap V).toEquiv,
      ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
      F.card_normalSpace_eq K le_rfl,F.card_normalSpace_eq D hDK]
    exact hSize.symm
  obtain ⟨i,hi,hrow⟩ := ElementaryEightModule.head_three_rows W hW hHead
  rcases hi with rfl | rfl
  · exact hrow
  · exact (hwide (F.generated_le_three_of_elementary_eight_top_with_pairs hsq
      (fun i j _ => F.regular_top_pairs_of_head_row45 e hrow i j) M hM)).elim

theorem regular_top_card_eq_128_of_head_row27
    [IsPretransitive F.blockPerm.range (Fin 8)] (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (e : Fin 8 ≃ BitVec 3)
    (hrow : ∀ v, maskHas (regularRows 27).mask v ↔
      decode v ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    Nat.card U = 128 := by
  have hK : Nat.card F.blockKernel = 16 := by
    rw [← F.card_normalSpace_eq F.blockKernel le_rfl,
      Nat.card_congr ((elementaryEightLabelMap e).submoduleMap (F.normalSpace F.blockKernel le_rfl)).toEquiv]
    exact (card_mask_matches hrow).symm.trans row27_mask_card
  rw [← Subgroup.card_ker_mul_card_range F.blockPerm,hK,F.card_top_eq_eight_of_elementary hsq]

end Erdos1162.CyclicBlockCoordinates
end M419

section M460
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration RegularOuterCarry
open BinaryRegularParityZeroOrbitWitness (state carryRelabel state_comap_carryRelabel
  carryRelabel_comp_layerCoordinateMap state_eq_carry_state)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem regular_parity_zero_witness_provider
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (B : Subgroup U) [B.Normal]
    (hB : B ≤ F.blockKernel) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hFlat : (F.normalSpace B hB).map E.pairCoordinates = BinaryRegularParityZeroOrbitWitness.state) :
    ∀ v : I → ZMod 2, v ∉ F.normalSpace B hB →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let e := E.octetPointLabels.trans carryPointLabels
  let F' := F.relabelBlocks e
  let hB' : B ≤ F'.blockKernel := (F.top_ker_reindexBlocks e).symm ▸ hB
  let D := relativeBurnsideDenominator B
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hL (v : I → ZMod 2) : L v = carryRelabel (E.octetPointCoordinates v) := rfl
  have hStatePoint (v : I → ZMod 2) :
      E.pairCoordinates v ∈ state ↔ L v ∈ constantPairSumPointSpace := by
    rw [hL,E.pairCoordinates_eq_layerCoordinateMap]
    change layerCoordinateMap (E.octetPointCoordinates v) ∈ state ↔
      layerCoordinateMap (carryRelabel (E.octetPointCoordinates v)) ∈ constantPairSumSpace
    have he := LinearMap.congr_fun carryRelabel_comp_layerCoordinateMap (E.octetPointCoordinates v)
    change carryRelabel (layerCoordinateMap (E.octetPointCoordinates v)) =
      layerCoordinateMap (carryRelabel (E.octetPointCoordinates v)) at he
    rw [← he,← state_eq_carry_state]
    change _ ↔ layerCoordinateMap (E.octetPointCoordinates v) ∈ state.comap carryRelabel
    rw [state_comap_carryRelabel]
  have hFlatIff (v : I → ZMod 2) : E.pairCoordinates v ∈ BinaryRegularParityZeroOrbitWitness.state ↔ v ∈ M := by
    rw [← hFlat]
    constructor
    · intro hv
      obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv
      exact E.pairCoordinates_injective he ▸ hw
    · intro hv
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  have hState : M.map L.toLinearMap = constantPairSumPointSpace := by
    ext w
    obtain ⟨v,rfl⟩ := L.surjective w
    rw [← hStatePoint,hFlatIff]
    constructor
    · intro hv
      obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
      exact L.injective he ▸ hu
    · intro hv
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  have hTop' : F'.blockPerm.range = affineFlipGeneratorGroup :=
    reindex_top_range_eq_affineFlipGeneratorGroup_of_canonical_top_kernel F E hzero hTop hInnerK
  have hState' : F'.normalSpace B hB' = constantPairSumPointSpace :=
    (F.normalSpace_reindexBlocks e B hB).trans hState
  have hRadical' := normalSpace_relativeDenominator_eq_parityZeroPointRadical F' hTop' B hB' hState'
  have hRadical : A.map L.toLinearMap = parityZeroPointRadical := by
    have h := F.normalSpace_reindexBlocks e D ((relativeBurnsideDenominator_le B).trans hB)
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hB] at h
    exact h.symm.trans hRadical'
  have hReg (i : Fin 3) : binaryCommonRegularTranslation i ∈ E.blockPerm.range := by
    rw [hTop]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  intro v hv
  obtain ⟨t,ht⟩ := E.exists_actual_parity_zero_three_orbit_witnesses hzero hReg hInnerK.ge v
    (fun he => hv ((hFlatIff _).mp he))
  refine ⟨t,fun i j hij hmem => ht i j hij ?_⟩
  apply (E.pairCoordinates_mem_radical_iff_point_radical _).mpr
  rw [← hL,← hRadical]
  exact Submodule.mem_map.mpr ⟨_,hmem,rfl⟩

end Erdos1162.CyclicBlockCoordinates
end M460

section M549
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

theorem binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width
    (hSix : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → Group.rank F.blockPerm.range = 6 →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → normalGenerationNumber K = 3 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 7) :
    BinaryDegreeThirtyTwoNormalWidth 9 7 := by
  apply binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width
  · intro X I _ _ U F _ hU h16 hnon K _ hK hRank M hM
    exact F.generated_le_seven_of_nonelementary_sixteen_kernel_rank_four
      hU h16 hnon K hK hRank.ge M hM
  · intro X I _ _ U F _ hU h16 hRank K _ hK hThree M hM
    by_cases hFour : 4 ≤ normalGenerationNumber K
    · have hnon : ¬∀ u : U, (F.blockPerm u)^2 = 1 := by
        intro helem
        let i : I := Classical.choice (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
        have hc := (F.card_top_range_of_elementary i helem).trans h16
        have h := rank_le_natLog_card F.blockPerm.range
        rw [hc, show Nat.log 2 16 = 4 by decide +kernel] at h
        omega
      exact F.generated_le_seven_of_nonelementary_sixteen_kernel_rank_four
        hU h16 hnon K hK hFour M hM
    · exact hSix F hU h16 hRank K hK (by omega) M hM

end Erdos1162
end M549

section M563
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

theorem binary_degreeThirtyTwo_normalWidth_ten_of_rank_six_top_width
    (hSix : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → Group.rank F.blockPerm.range = 6 →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → normalGenerationNumber K = 4 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6) :
    BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  intro X _ U _ hU h32 D _ hD M hM
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 16) (by simp [h32])
  let : IsPretransitive F.blockPerm.range (Fin 16) := hT
  have h16 := Nat.card_fin 16
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · exact F.generated_le_six_of_normal_rank_nine_elementary_top h16 hel D (by omega) M hM
  · let f := F.blockPerm.rangeRestrict
    let K := D ⊓ F.blockKernel
    have hf := F.blockPerm.rangeRestrict_surjective
    have htop := hU.of_surjective f hf
    let : Group.IsNilpotent F.blockPerm.range := htop.isNilpotent
    have hk : normalGenerationNumber K ≤ 4 := by
      have h := F.normalGenerationNumber_le_card_div_four (N := K) hU hT hel inf_le_right
      simpa only [h16] using h
    have hsum := normalGenerationNumber_le_inf_ker_add_map f hf D
    rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict F.blockPerm] at hsum
    change normalGenerationNumber D ≤ normalGenerationNumber K + normalGenerationNumber (D.map f) at hsum
    rcases F.normal_rank_nine_nonelementary_top_cases hU h16 hel D (by omega) with h | h
    · have hK : normalGenerationNumber K = 4 := h.1
      have hi : normalGenerationNumber (D.map f) = 5 := h.2
      omega
    · have hi : normalGenerationNumber (D.map f) = 6 := by
        rw [h.2.2, normalGenerationNumber_top_eq_rank, h.2.1]
      exact hSix F hU h16 h.2.1 K inf_le_right (by omega) M hM

end Erdos1162
end M563

section M642
namespace Erdos1162

open Equiv Filter MulAction WreathProduct
open scoped Pointwise

theorem bounded_fibre_wreath_comparison_of_commutative_steps
    (hComm : BoundedCommutativeWreathOrbitStep) : BoundedFibreWreathComparison := by
  intro R
  obtain ⟨M₀,hM₀,hW⟩ :=
    bounded_wreath_orbit_comparison hComm R.factorial 1024 (Nat.factorial_pos R) (by decide)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hW
  let M := M₀*(R+1)
  refine ⟨M,Nat.mul_pos hM₀ (Nat.succ_pos _),?_⟩
  filter_upwards [eventually_ge_atTop ((R+1)*S)] with w hw
  intro U _ x D hD hR hRank
  let r := Nat.card D
  let s := Nat.card (blockSystem U D)
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hD.card_mul_card_blockSystem
  have hr : 2 ≤ r := hD.two_le_card
  have hs : 2 ≤ s := hD.two_le_card_blockSystem
  have hwidth : w ≤ (R+1)*s := hprod ▸ Nat.mul_le_mul_right _ (hR.trans (Nat.le_succ _))
  have hsS : S ≤ s := Nat.le_of_mul_le_mul_left (hw.trans hwidth) (Nat.succ_pos R)
  have hcost : M₀*Group.rank U ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos R)
    calc
      (R+1)*(M₀*Group.rank U) = M*Group.rank U := by dsimp [M]; ring
      _ ≤ w := hRank
      _ ≤ (R+1)*s := hwidth
  have hOrder : Nat.card hD.finBaseGroup ≤ R.factorial := by
    rw [hD.card_finBaseGroup]
    exact (inducedGroup (stabilizer U D) D).card_le_card_group.trans
      (by rw [Nat.card_perm]; exact Nat.factorial_le hR)
  let P := hD.finBaseGroup
  let Q := hD.finTopGroup
  obtain ⟨A,hTop,hFull,e,hdecode,hRankA⟩ := hD.exists_locallyFull_fin_wreath_chart
  have hρ : Function.Surjective (rightHom.comp A.subtype) := by
    intro q
    have hq : q ∈ A.map rightHom := hTop ▸ Subgroup.mem_top q
    obtain ⟨a,ha,he⟩ := hq
    exact ⟨⟨a,ha⟩,he⟩
  have hRankL : M₀*Group.rank A ≤ s := by simpa only [hRankA] using hcost
  let dec := numberedWreathPermHom P Q e
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  let : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (by omega)
  have hdec : Function.Injective dec :=
    e.symm.permCongrHom.injective.comp WreathProduct.toPerm_injective
  let eSrc : A ≃* U :=
    (A.equivMapOfInjective dec hdec).trans (MulEquiv.subgroupCongr hdecode)
  have hhalf : s ≤ w/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right s hr).trans_eq hprod
  let i : Fin s ↪ Fin (w/2) := Fin.castLEEmb hhalf
  let f : Q →* Perm (Fin (w/2)) := (Perm.viaEmbeddingHom i).comp Q.subtype
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp Q.subtype_injective
  refine ⟨f.range,fun b J => ?_⟩
  have h := hS s hsS A P Q hD.finTopGroup_pretransitive hOrder A.subtype
    A.subtype_injective hρ hFull hRankL b J
  rw [orbit_quotient_maps_congr J eSrc,orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  have hsw : s ≤ w := hhalf.trans (Nat.div_le_self _ _)
  have he : s*(s+b)/1024 ≤ w*(b+w)/1024 :=
    Nat.div_le_div_right (Nat.mul_le_mul hsw (by omega))
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))

end Erdos1162
end M642

section M666
namespace Erdos1162

open Equiv Filter MulAction
open scoped BigOperators Pointwise

def HasSparseOrderBlock (q : ℕ → ℕ) (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    let := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧
      Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B))

def SparseTransitiveCensusStep (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
    (∀ s ≤ w/2, (Nat.card (transitiveSubgroups s):ℝ) ≤ T) →
    (Nat.card {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val}:ℝ) ≤
      T*(2:ℝ)^(ε*(w:ℝ)^2)

private theorem transitive_count_le_terminal_sparse_alternating {q : ℕ → ℕ}
    (hU : UniformPrimitiveOrderBudget q) (w : ℕ) :
    Nat.card (transitiveSubgroups w) ≤
      Nat.card (LabelledTransitiveFamily (PrimitiveBudgetTerminal q) w) +
      Nat.card {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val} +
      Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val} := by
  classical
  let A := LabelledTransitiveFamily (PrimitiveBudgetTerminal q) w
  let B := {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val}
  let C := {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}
  let forget : (A ⊕ B) ⊕ C → Subgroup (Perm (Fin w)) :=
    Sum.elim (Sum.elim Subtype.val (fun U => U.val.val)) (fun U => U.val.val)
  have pick (U : transitiveSubgroups w) : ∃ x, forget x = U.val := by
    rcases deep_mixed_block_tower_iff.mp (deep_mixed_block_of_uniform_primitive hU w U.val U.property)
      with h | ⟨ht,x,D,hD,hBudget,_⟩
    · exact ⟨Sum.inl (Sum.inl ⟨U.val,U.property,h⟩),rfl⟩
    · let := ht
      rcases hBudget with h | ⟨hr,hAlt⟩
      · have hc : Nat.card (inducedGroup (stabilizer U.val D) D) ≤ 2^(q (Nat.card D)) :=
          hD.card_finBaseGroup.symm.trans_le h
        exact ⟨Sum.inl (Sum.inr ⟨U,ht,x,D,hD,hc⟩),rfl⟩
      · exact ⟨Sum.inr ⟨U,ht,x,D,hD,hr,hAlt⟩,rfl⟩
  let enc (U : transitiveSubgroups w) := (pick U).choose
  have hi : Function.Injective enc := fun U V h => Subtype.ext
    ((pick U).choose_spec.symm.trans ((congrArg forget h).trans (pick V).choose_spec))
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective enc hi

private theorem eventually_const_le_quad_exp {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D ≤ (2:ℝ)^(ε*(n:ℝ)^2) := by
  obtain ⟨k,hk⟩ := exists_nat_ge D
  filter_upwards [eventually_ge_atTop (max 1 ⌈(k:ℝ)/ε⌉₊)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hkn : (k:ℝ)/ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(k:ℝ)/ε⌉₊ ≤ n by omega))
  have hpow : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
  apply (hk.trans hpow).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := (div_le_iff₀ hε).mp hkn
  have h' := mul_le_mul_of_nonneg_right hn1 (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [h,mul_le_mul_of_nonneg_left h' hε.le]

theorem transitive_census_of_sparse_step {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q)
    (hu : UniformPrimitiveOrderBudget q) (hsparse : SparseTransitiveCensusStep q) :
    HasSubquadraticExponent (fun w => Nat.card (transitiveSubgroups w)) := by
  apply hasSubquadraticExponent_of_eventually_le
  intro δ hδ
  let ε := δ/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A,hA,hTerminal⟩ := primitive_budget_terminal_subquadratic hq (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hsparse (ε/2) (by positivity)).and
      ((natural_alternating_census_step (ε := ε/4) (by positivity)).and
        ((eventually_const_le_quad_exp (show 0 < ε/4 by positivity) A).and
          (eventually_const_le_quad_exp (show 0 < ε/4 by positivity) 3))))
  let c (w : ℕ) := Nat.card (transitiveSubgroups w)
  let M := max 2 N
  let K := ∑ w ∈ Finset.range M, c w
  have hall (w : ℕ) : (c w:ℝ) ≤ (2:ℝ)^(ε*(w:ℝ)^2+(K:ℝ)*w) := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hw : M ≤ w
      · have hw2 : 2 ≤ w := (le_max_left ..).trans hw
        have hwN : N ≤ w := (le_max_right ..).trans hw
        obtain ⟨hSparse,hAlt,hAexp,h3⟩ := hN w hwN
        let T := (2:ℝ)^(ε*(w:ℝ)^2/4+(K:ℝ)*w/2)
        let Z := (2:ℝ)^(3*ε*(w:ℝ)^2/4+(K:ℝ)*w)
        have hchild (s : ℕ) (hs : s ≤ w/2) : (c s:ℝ) ≤ T := by
          apply (ih s (by omega)).trans
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hle : (s:ℝ)*2 ≤ w := by exact_mod_cast (show s*2 ≤ w by omega)
          have hsq := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)*2 by positivity) hle 2
          nlinarith only [mul_le_mul_of_nonneg_left hsq hε.le,
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) K)]
        have hsp := hSparse T (by dsimp [T]; positivity) hchild
        have ha := hAlt T (by dsimp [T]; positivity) hchild
        have hzsp : T*(2:ℝ)^((ε/2)*(w:ℝ)^2) ≤ Z := by
          dsimp only [T,Z]
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) w)]
        have hza : T^2*(2:ℝ)^((ε/4)*(w:ℝ)^2) = Z := by
          dsimp only [T,Z]
          rw [pow_two,← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
          congr 1
          ring
        have hb := (hTerminal w).trans (mul_le_mul_of_nonneg_right hAexp (by positivity))
        have hzb : (2:ℝ)^((ε/4)*(w:ℝ)^2)*(2:ℝ)^((ε/2)*(w:ℝ)^2) ≤ Z := by
          dsimp only [Z]
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) w)]
        have hallNat := transitive_count_le_terminal_sparse_alternating hu w
        have hallReal : (c w:ℝ) ≤
            (Nat.card (LabelledTransitiveFamily (PrimitiveBudgetTerminal q) w):ℝ) +
            (Nat.card {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val}:ℝ) +
            (Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}:ℝ) := by
          exact_mod_cast hallNat
        calc
          _ ≤ Z+Z+Z := hallReal.trans (add_le_add (add_le_add (hb.trans hzb) (hsp.trans hzsp)) (ha.trans_eq hza))
          _ = 3*Z := by ring
          _ ≤ (2:ℝ)^((ε/4)*(w:ℝ)^2)*Z := mul_le_mul_of_nonneg_right h3 (by dsimp [Z]; positivity)
          _ = _ := by
            dsimp only [Z]
            rw [← Real.rpow_add (by norm_num)]
            congr 1
            ring
      · by_cases h0 : w = 0
        · subst w
          have hzero : Nat.card (transitiveSubgroups 0) ≤ 1 :=
            (Finite.card_le_one_iff_subsingleton).mpr inferInstance
          simpa [c]
            using (show (Nat.card (transitiveSubgroups 0):ℝ) ≤ 1 by exact_mod_cast hzero)
        · have hK : c w ≤ K := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_of_not_ge hw))
          have h2 : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast K.lt_two_pow_self.le
          apply (show (c w:ℝ) ≤ K by exact_mod_cast hK).trans (h2.trans ?_)
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hw1 : (1:ℝ) ≤ w := by exact_mod_cast (show 1≤w by omega)
          nlinarith only [mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg (α := ℝ) K),
            mul_nonneg hε.le (sq_nonneg (w:ℝ))]
  filter_upwards [eventually_ge_atTop ⌈(K:ℝ)/ε⌉₊] with w hw
  apply (hall w).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk : (K:ℝ)/ε ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
  have hk' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hk) (Nat.cast_nonneg (α := ℝ) w)
  dsimp only [ε] at hk' ⊢
  nlinarith only [hk']

theorem large_transitive_recurrence_of_combined_census
    (hSparse : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → SparseTransitiveCensusStep q)
    (hlocal : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockRankIncrement q)
    (hcomparison : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q →
      ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop,
        TransitiveFamilySublinearRank P → LargeTransitiveComparisonFor (MixedBlockTop q P)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨q,hq,hu⟩ := uniform_primitive_order_budget
  let P := DeepMixedBlockTower q (PrimitiveBudgetTerminal q)
  have hRank : TransitiveFamilySublinearRank P := deep_mixed_block_sublinear_rank (hlocal q hq)
    (primitive_budget_terminal_sublinear_rank hq)
  have hCount := transitive_census_of_sparse_step hq hu (hSparse q hq)
  have hMenu : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w)) := by
    intro ε hε
    obtain ⟨A,hA,h⟩ := hCount ε hε
    refine ⟨A,hA,fun w => ?_⟩
    let f (U : LabelledTransitiveFamily (MixedBlockTop q P) w) : transitiveSubgroups w :=
      ⟨U.val,U.property.1⟩
    have hf : Function.Injective f := by
      intro U V he
      have he' := congrArg Subtype.val he
      exact Subtype.ext he'
    have hc : (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) ≤
        Nat.card (transitiveSubgroups w) := by
      exact_mod_cast Nat.card_le_card_of_injective f hf
    exact hc.trans (h w)
  obtain ⟨Wi,hi⟩ := transitive_orbit_recurrence_for (MixedBlockTop q P) hMenu (hcomparison q hq P hRank)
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
end M666

noncomputable section M743
open Equiv

namespace Erdos1162

private abbrev p743_C2 := Multiplicative (ZMod 2)

private def p743_pairActionEquiv : Multiplicative (ZMod 2) ≃ Fin 2 :=
  Multiplicative.toAdd.trans (ZMod.finEquiv 2).symm.toEquiv

private def p743_pairAction : Multiplicative (ZMod 2) →* Perm (Fin 2) :=
  p743_pairActionEquiv.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

private def sixPointProductAction : Perm (Fin 4) × Multiplicative (ZMod 2) →* Perm (Fin 6) :=
  (finSumFinEquiv (m := 4) (n := 2)).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom (Fin 4) (Fin 2)).comp
      ((MonoidHom.fst _ _).prod (p743_pairAction.comp (MonoidHom.snd _ _))))

private theorem sixPointProductAction_injective : Function.Injective sixPointProductAction := by
  intro x y h
  have hh := Perm.sumCongrHom_injective
    ((finSumFinEquiv (m := 4) (n := 2)).permCongrHom.injective h)
  apply Prod.ext
  · exact congrArg (fun z : Perm (Fin 4) × Perm (Fin 2) => z.1) hh
  · exact MulAction.toPerm_injective
      (p743_pairActionEquiv.permCongrHom.injective (congrArg Prod.snd hh))

private theorem embeds_binary_of_card_le_two (G : Type) [Group G] [Finite G]
    (hG : Nat.card G ≤ 2) : ∃ f : G →* p743_C2, Function.Injective f := by
  by_cases hs : Nat.card G ≤ 1
  · let : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hs
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩
  · have h₂ : Nat.card G = 2 := by omega
    let : IsCyclic G := isCyclic_of_prime_card h₂
    let e : G ≃* p743_C2 := mulEquivOfCyclicCardEq
      (by rw [h₂,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    exact ⟨e.toMonoidHom,e.injective⟩

theorem small_normal_subgroup_central {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K ≤ 2) :
    ∀ z ∈ K, ∀ x : G, z*x=x*z := by
  obtain ⟨χ,hχ⟩ := embeds_binary_of_card_le_two K hK
  have hbinary : ∀ a b : p743_C2, a ≠ 1 → b ≠ 1 → a=b := by decide +kernel
  intro z hz x
  by_cases hz' : z=1
  · simp [hz']
  · let k : K := ⟨z,hz⟩
    let w := MulAut.conjNormal x k
    have hk : k ≠ 1 := fun h => hz' (congrArg Subtype.val h)
    have hw : w ≠ 1 := fun h => hk ((MulAut.conjNormal x).injective (h.trans (map_one _).symm))
    have he := hχ (hbinary (χ w) (χ k)
      (fun h => hw (hχ (h.trans (map_one _).symm)))
      (fun h => hk (hχ (h.trans (map_one _).symm))))
    have hv : x*z*x⁻¹=z := congrArg Subtype.val he
    calc
      z*x = (x*z*x⁻¹)*x := by rw [hv]
      _ = x*z := by group

def productTopAction (P : Subgroup (Perm (Fin 4))) : P × p743_C2 →* Perm (Fin 6) :=
  sixPointProductAction.comp ((P.subtype.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _))

theorem productTopAction_injective (P : Subgroup (Perm (Fin 4))) :
    Function.Injective (productTopAction P) := by
  apply sixPointProductAction_injective.comp
  intro x y h
  apply Prod.ext
  · exact Subtype.val_injective (congrArg (fun z : Perm (Fin 4) × p743_C2 => z.1) h)
  · exact congrArg (fun z : Perm (Fin 4) × p743_C2 => z.2) h

theorem hasTwoLabelComparator_of_small_four_pair_kernel
    (U : Subgroup (Perm (Fin 8))) (P : Subgroup (Perm (Fin 4)))
    (π : U →* P) (hπ : Function.Surjective π) (hK : Nat.card π.ker ≤ 2) :
    HasTwoLabelComparator U := by
  classical
  let B := (productTopAction P).range
  let e := (MonoidHom.ofInjective (productTopAction_injective P)).symm
  let K := Nat.card {N : Subgroup U // N.Normal} * (1+2^Nat.card P)
  refine ⟨6,by decide,B,K,0,?_⟩
  intro b J
  rw [pow_zero,mul_one]
  have hc : π.ker ≤ Subgroup.center U := fun z hz =>
    Subgroup.mem_center_iff.mpr fun x => (small_normal_subgroup_central π.ker hK z hz x).symm
  apply (card_orbitQuotientMap_le_of_ker_le_center (π := π) hπ hc hK J).trans
  exact Nat.mul_le_mul_left K (orbitQuotientMap_card_le_of_surjective J e.toMonoidHom e.surjective)

end Erdos1162
end M743

section M781
open Equiv
open scoped BigOperators

namespace Erdos1162.TreeSylowEight

def shortCosetPairCheck (gm nm sm tm : Mask) : Bool :=
  maskSubgroupCheck sm && maskSubgroupCheck tm &&
    maskLe sm gm && maskLe tm gm &&
    (packetElements gm).all (fun x =>
      maskHas nm x || (packetElements gm).any fun y =>
        !(maskHas sm (y*x*y⁻¹)) || !(maskHas tm (y*x*y⁻¹))) &&
    decide (maskCard gm / maskCard sm + maskCard gm / maskCard tm ≤ 7)

theorem index_comap_eq_mask_div {G S : Subgroup Element} {gm sm : Mask}
    (hg : Matches gm G) (hs : Matches sm S) (hSG : S ≤ G) :
    (S.comap G.subtype).index = (maskRow gm).card / (maskRow sm).card := by
  have hmap : (S.comap G.subtype).map G.subtype = S := by
    apply Subgroup.map_comap_eq_self
    simpa only [G.range_subtype] using hSG
  rw [Subgroup.index_eq_card_div, ← matches_card hg,
    ← (S.comap G.subtype).card_map_of_injective G.subtype_injective, hmap, ← matches_card hs]

theorem shortCosetPairCheck_sound {G : Subgroup Element} (N : Subgroup G)
    {gm nm sm tm : Mask} (hg : Matches gm G) (hn : Matches nm (N.map G.subtype))
    (hc : shortCosetPairCheck gm nm sm tm = true) :
    ∃ p : G →* Perm (Fin 7), p.ker ≤ N := by
  simp only [shortCosetPairCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hS,hT⟩,hSG⟩,hTG⟩,hcheck⟩,hsize⟩ := hc
  let S := maskSubgroup sm hS
  let T := maskSubgroup tm hT
  let S₀ := S.comap G.subtype
  let T₀ := T.comap G.subtype
  let L : Fin 2 → Subgroup G := ![S₀, T₀]
  have hs : Matches sm S := maskSubgroup_matches sm hS
  have ht : Matches tm T := maskSubgroup_matches tm hT
  have hSle : S ≤ G := maskLe_matches hs hg hSG
  have hTle : T ≤ G := maskLe_matches ht hg hTG
  have hcore : (⨅ i, (L i).normalCore) ≤ N := by
    intro x hx
    have hreach := List.all_eq_true.mp hcheck x.val ((mem_packetElements _ _).mpr
      ((hg _).mpr x.property))
    rcases Bool.or_eq_true_iff.mp hreach with hxN | hbad
    · exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp ((hn _).mp hxN)
    · obtain ⟨y, hy, hybad⟩ := List.any_eq_true.mp hbad
      let a : G := ⟨y, (hg _).mp ((mem_packetElements _ _).mp hy)⟩
      have hxS : x ∈ S₀.normalCore := (Subgroup.mem_iInf.mp hx) (0 : Fin 2)
      have hxT : x ∈ T₀.normalCore := (Subgroup.mem_iInf.mp hx) (1 : Fin 2)
      have hyS : maskHas sm (y*x.val*y⁻¹) := (hs _).mpr (hxS a)
      have hyT : maskHas tm (y*x.val*y⁻¹) := (ht _).mpr (hxT a)
      simp [hyS, hyT] at hybad
  have hL : (∑ i, (L i).index) ≤ 7 := by
    rw [Fin.sum_univ_two]
    change S₀.index + T₀.index ≤ 7
    rw [index_comap_eq_mask_div hg hs hSle, index_comap_eq_mask_div hg ht hTle]
    simpa only [maskCard_eq] using hsize
  exact exists_perm_hom_with_kernel_le_of_coset_cover N L hcore hL

theorem degree_eight_order_sixteen_coset_row {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (G : Subgroup Element) (e : U ≃* G)
    (hg : Matches 3987699199166483829341840497969201155 G) : HasShortAxisEight H := by
  have hbot : Matches 1 ((⊥ : Subgroup G).map G.subtype) := by
    rw [Subgroup.map_bot]
    have hmask : maskRow 1 = {(1 : Element)} := by decide +kernel
    intro x
    rw [← mem_maskRow, hmask, Finset.mem_singleton, Subgroup.mem_bot]
  have hc : shortCosetPairCheck 3987699199166483829341840497969201155 1 3298534883331
      1329233066388827943113946832656400385 = true := by decide +kernel
  obtain ⟨p, hp⟩ := shortCosetPairCheck_sound (⊥ : Subgroup G) hg hbot hc
  have hi : Function.Injective p := p.ker_eq_bot_iff.mp (le_antisymm hp bot_le)
  refine ⟨U, u, hu, p.comp e.toMonoidHom, ?_⟩
  intro x hx
  have hx' : p (e x) = 1 := hx
  have hone : p (e (1 : U)) = 1 := by simp
  have he : e x = e 1 := hi (hx'.trans hone.symm)
  rw [e.injective he]
  exact Subgroup.one_mem _

end Erdos1162.TreeSylowEight
end M781

section M876
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

theorem odd_compressed_binary_sign_triple_packet_row :
    ∀ᶠ n : ℕ in atTop, ∀ b t d : ℕ, n = b+3*t → 3 ≤ t → Odd t → 1 ≤ d → d ≤ t →
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) ≤
        (24576:ℝ)*(2:ℝ)^(-(t:ℝ)*n/7200) *
          subgroupFamilyRatio (b+2*d) (fun _ => True) := by
  filter_upwards [odd_uniform_marker_comparison_budget] with n hn
  intro b t d hdeg ht hodd hpos hd
  let q : ℝ := (if 5*d ≤ 4*t then (2/5:ℝ) else 2/125) * (t:ℝ)^2 + 5*t
  let B := subgroupCountBenchmark
  let m := b+2*d
  have hbudget := hn b t d hdeg ht hodd hpos hd
  have hpow : (repeatedTripleKernelCharge t d:ℝ) ≤ (2:ℝ)^q :=
    repeatedTripleKernelCharge_le_exponent t d (by omega) hd
  have hdesc : (((b+3*t).descFactorial (3*t)):ℝ) ≤ (n:ℝ)^(3*t) := by
    rw [hdeg]
    exact_mod_cast Nat.descFactorial_le_pow (b+3*t) (3*t)
  have hd' : (d:ℝ)^t ≤ (t:ℝ)^t := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) _
  have hcount := card_hasCompressedBinarySignTriplePacket_le b t d
  have htotal : subgroupFamilyRatio m (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin m))):ℝ) / B m := by
    simp only [subgroupFamilyRatio,Nat.card_subtype_true,B]
  calc
    _ ≤ (((b+3*t).descFactorial (3*t)):ℝ) * (d:ℝ)^t *
          (Nat.card (Subgroup (Perm (Fin m))):ℝ) *
          ((repeatedTripleKernelCharge t d:ℝ) * (3:ℝ)^t) / B n := by
      rw [subgroupFamilyRatio, hdeg]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hcount
    _ = ((((b+3*t).descFactorial (3*t)):ℝ) * (d:ℝ)^t * (3:ℝ)^t *
          (repeatedTripleKernelCharge t d:ℝ) * (B m / B n)) *
            subgroupFamilyRatio m (fun _ => True) := by
      rw [htotal]
      have hBm : B m ≠ 0 := (subgroupCountBenchmark_pos m).ne'
      have hBn : B n ≠ 0 := (subgroupCountBenchmark_pos n).ne'
      field_simp [hBm,hBn]
    _ ≤ ((n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q * (B m / B n)) *
          subgroupFamilyRatio m (fun _ => True) := by
      have hB : 0 ≤ B m / B n :=
        div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le
      have htotal0 := familyRatio_nonneg m (fun _ => True)
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (familyRatio_nonneg ..)

def OddCompressedBinarySignTriplePacketAt (n t d : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  3 ≤ t ∧ Odd t ∧ 1 ≤ d ∧ d ≤ t ∧
    ∃ (b : ℕ) (e : b+3*t=n), (e ▸ HasCompressedBinarySignTriplePacket b t d) H

def HasOddBinarySignTriplePacket {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ t d, OddCompressedBinarySignTriplePacketAt n t d H

private theorem hasOddBinarySignTriplePacket_of_binarySignTriplePacket {n t : ℕ}
    {H : Subgroup (Perm (Fin n))} (ht : 3 ≤ t) (htodd : Odd t)
    (h : HasBinarySignTriplePacketInDegree t H) : HasOddBinarySignTriplePacket H := by
  obtain ⟨b,e,hpacket⟩ := h
  subst n
  obtain ⟨u,S,hS,hEq⟩ := hpacket
  let d := tripleSignClassCount (S.map (tripleSignMap b t))
  exact ⟨t,d,ht,htodd,tripleSignClassCount_pos _ (by omega),tripleSignClassCount_le _,
    b,rfl,u,S,hS,rfl,hEq⟩

private theorem odd_compressedTriplePacketAt_ratio_le (b t d n : ℕ) (e : b+3*t=n) :
    subgroupFamilyRatio n (OddCompressedBinarySignTriplePacketAt n t d) ≤
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) := by
  subst n
  apply familyRatio_mono
  rintro H ⟨_,_,_,_,b',hb',h⟩
  obtain rfl : b'=b := by omega
  exact h

private theorem odd_triple_packet_ratio_le_of_multiplicity_bound (n : ℕ) (B : ℝ)
    (hh : ∀ t d : Fin n,
      subgroupFamilyRatio n (OddCompressedBinarySignTriplePacketAt n t.val d.val) ≤ B) :
    subgroupFamilyRatio n HasOddBinarySignTriplePacket ≤ (n:ℝ)*(n:ℝ)*B := by
  classical
  let X := {H : Subgroup (Perm (Fin n)) // HasOddBinarySignTriplePacket H}
  let A (p : Fin n × Fin n) :=
    {H : Subgroup (Perm (Fin n)) // OddCompressedBinarySignTriplePacketAt n p.1.val p.2.val H}
  have mark (H : X) : ∃ p : Fin n × Fin n,
      OddCompressedBinarySignTriplePacketAt n p.1.val p.2.val H.val := by
    obtain ⟨t,d,ht,hodd,hpos,hd,b,e,hH⟩ := H.property
    exact ⟨(⟨t,by omega⟩,⟨d,by omega⟩),ht,hodd,hpos,hd,b,e,hH⟩
  let enc (H : X) : Σ p, A p := ⟨(mark H).choose,H.val,(mark H).choose_spec⟩
  have hi : Function.Injective enc :=
    fun _ _ h => Subtype.ext (congrArg (fun z : Σ p, A p => z.2.val) h)
  have hc : (Nat.card X:ℝ) ≤ ∑ p : Fin n × Fin n, (Nat.card (A p):ℝ) := by
    have h := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun p _ => hh p.1 p.2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

set_option maxHeartbeats 900000 in

theorem odd_binary_sign_triple_packet_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasOddBinarySignTriplePacket H) := by
  intro k
  let D : ℝ := (24576:ℝ)*(2:ℝ)^(k+2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [odd_compressed_binary_sign_triple_packet_row,
    eventually_shifted_pow_le_mul_two_rpow 1 (k+2) (show (0:ℝ)<1/1200 by norm_num)]
    with n hn hdec
  intro _
  let E : ℝ := (24576:ℝ)*(2:ℝ)^(-(n:ℝ)/2400)
  have hEpos : 0 < E := by dsimp [E]; positivity
  let s : ℝ := ((n+1:ℕ):ℝ)
  let S : ℝ := 1 + ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : E ≤ D / s^(k+2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hbase : s^(k+2) * (2:ℝ)^(-(n:ℝ)/2400) ≤ (2:ℝ)^(k+2) := by
      have hpow : 0 ≤ (2:ℝ)^(-(n:ℝ)/2400) := by positivity
      have h := mul_le_mul_of_nonneg_right hdec hpow
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
        show (1/1200:ℝ)*n/2+(-(n:ℝ)/2400) = 0 by ring, Real.rpow_zero, mul_one] at h
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using h
    calc
      _ = (24576:ℝ)*(s^(k+2) * (2:ℝ)^(-(n:ℝ)/2400)) := by dsimp [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by norm_num)
  have hS : 0 ≤ S := add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..))
  have each (t d : Fin n) : subgroupFamilyRatio n (OddCompressedBinarySignTriplePacketAt n t.val d.val) ≤
      E*S := by
    by_cases h : Nonempty {H // OddCompressedBinarySignTriplePacketAt n t.val d.val H}
    · obtain ⟨ht,hodd,hpos,hd,b,e,_⟩ := h.some.property
      have hsub := odd_compressedTriplePacketAt_ratio_le b t.val d.val n e
      have hm : subgroupFamilyRatio (b+2*d.val) (fun _ => True) ≤ S := by
        apply le_trans _ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
          (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega : b+2*d.val<n))
      apply (hsub.trans (hn b t.val d.val e.symm ht hodd hpos hd)).trans
      have hE : (24576:ℝ)*(2:ℝ)^(-(t.val:ℝ)*n/7200) ≤ E := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have ht' : (3:ℝ) ≤ t.val := by exact_mod_cast ht
        change -(t.val:ℝ)*n/7200 ≤ -(n:ℝ)/2400
        nlinarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul hE hm (familyRatio_nonneg ..) hEpos.le
    · have : IsEmpty {H // OddCompressedBinarySignTriplePacketAt n t.val d.val H} :=
        ⟨fun H => h ⟨H⟩⟩
      simpa only [subgroupFamilyRatio,Nat.card_of_isEmpty,Nat.cast_zero,zero_div] using
        mul_nonneg hEpos.le hS
  apply (odd_triple_packet_ratio_le_of_multiplicity_bound n _ each).trans
  calc
    _ ≤ (n:ℝ)*(n:ℝ)*((D/s^(k+2))*S) := by gcongr
    _ ≤ s*s*((D/s^(k+2))*S) := by
      have hns : (n:ℝ) ≤ s := by dsimp [s]; simp
      gcongr
    _ = (D/s^k)*S := by
      rw [pow_add]
      field_simp

theorem odd_positive_marker_without_fixed_points_polynomial :
    OddFamilyPolynomialForwardBound
      (fun _ H => HasDirectPositiveMarkerDefect H ∧ ¬ HasCommonFixedPoint H) := by
  intro k
  obtain ⟨C,hC,hrow⟩ := odd_binary_sign_triple_packet_polynomial k
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n hrow
  intro hodd
  apply le_trans (familyRatio_mono n (Q := HasOddBinarySignTriplePacket) ?_) (hrow hodd)
  intro H hH
  have hzero : actualOrbitCount H 1 = 0 := by
    classical
    unfold actualOrbitCount
    let : IsEmpty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1} := ⟨fun o => by
      have hcard : Nat.card (MulAction.orbit H o.val.out) = 1 := by
        rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
        exact o.property
      rw [Nat.card_eq_fintype_card] at hcard
      have hpoint := mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard
      exact hH.2 ⟨o.val.out,fun g hg => mem_fixedPoints.mp hpoint ⟨g,hg⟩⟩⟩
    exact Nat.card_of_isEmpty
  let t := actualOrbitCount H 3
  have hn : n %2 = 1 := by obtain ⟨_,h⟩ := hodd; omega
  have hnum := hH.1.2
  have ht : 3 ≤ t := by rw [hzero,hn] at hnum; dsimp [t]; omega
  have hparity := hH.1.1.orbitCount_modEq
  change n %2 = (actualOrbitCount H 3 + actualOrbitCount H 1)%2 at hparity
  have htodd : Odd t := by
    rw [Nat.odd_iff]
    simpa only [hzero,add_zero,hn,t] using hparity.symm
  exact hasOddBinarySignTriplePacket_of_binarySignTriplePacket ht htodd
    (hH.1.1.hasBinarySignTriplePacketInDegree (show actualOrbitCount H 3 = t from rfl))

end Erdos1162
end M876

section M881
open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

private theorem exists_singleTripleCover {b W : ℕ} (H : Subgroup (Perm (Fin (b+3))))
    (hodd : Odd (b+3)) (hH : IsDirectOddZeroDefectBinaryError W H) (hthree : 0 < actualOrbitCount H 3) :
    HasFullSingleTripleComparison b (fun K => DirectBoundedBinaryError W K) H := by
  classical
  obtain ⟨hcut,hfit,hzero,hcrit⟩ := hH
  have hcounts := direct_odd_zero_defect_marker_counts H hodd hfit hzero
  have h1 : actualOrbitCount H 1 = 0 := by rcases hcounts with h | h <;> omega
  have h3 : actualOrbitCount H 3 = 1 := by rcases hcounts with h | h <;> omega
  let I := orbitRel.Quotient H (Fin (b+3))
  let A := {o : I // Nat.card o.orbit = 3}
  have hu := Nat.card_eq_one_iff_unique.mp (show Nat.card A = 1 from h3)
  let : Subsingleton A := hu.1
  let o : A := Classical.choice hu.2
  let x := o.val.out
  let ox : I := Quotient.mk'' x
  have ho : ox = o.val := Quotient.out_eq' o.val
  have hx : Nat.card (orbit H x) = 3 := by
    change Nat.card ox.orbit = 3
    rw [ho]
    exact o.property
  obtain ⟨u,hrange,hmark⟩ := exists_marked_full_orbit H x hx (hfit.full_three_orbit x hx)
  have hext (j : Fin b) : IsPGroup 2 (transitiveConstituent H
      (Quotient.mk'' (singleTripleSourceExterior u j))) := by
    let z := singleTripleSourceExterior u j
    let a : I := Quotient.mk'' z
    rcases hfit a with hbin | hfull
    · exact hbin
    · have he : a = o.val := congrArg Subtype.val (Subsingleton.elim (⟨a,hfull.1⟩ : A) o)
      have hz : z ∈ orbit H x := orbitRel.Quotient.mem_orbit.mpr (he.trans ho.symm)
      exact (singleTripleSourceExterior_notMem_marker u j (hrange.symm ▸ hz)).elim
  obtain ⟨S,hB,hfull,hS⟩ := exists_fullSingleTriple_of_marked_binaryExterior H u hmark hext
  refine ⟨u,S,hB,hfull,hS,?_⟩
  have hW : 2 < W := (by decide : 2 < 3).trans (hx ▸ hcut x)
  have hfree (j : Fin b) : Nat.card (orbit H (singleTripleSourceExterior u j)) ≠ 1 :=
    orbit_card_ne_of_actualOrbitCount_eq_zero h1 (Quotient.mk'' (singleTripleSourceExterior u j))
  obtain ⟨y,_,hy3,hybad⟩ := exists_uncovered_binary_movingPoint hfit hcrit
  have hy : y ∉ Set.range u := by
    intro h
    have he : orbit H y = orbit H x := orbit_eq_iff.mpr (hrange ▸ h)
    exact hy3 (he.symm ▸ hx)
  obtain ⟨j,rfl⟩ := (singleTripleSource_marker_or_exterior u y).resolve_left hy
  have hs := singleTripleSource_inducesExterior u S
  rw [hS] at hs
  exact directBoundedBinaryError_of_exterior_and_pair hs (singleTripleComparison_inducesExterior S)
    (singleTripleComparison_inducesPair hfull)
    (fun z => (singleTripleComparator_pair_or_exterior b z).symm)
    (singleTripleComparison_isPGroup hB) hcut hW hfree ⟨j,hybad⟩

theorem card_direct_odd_zeroDefect_triple_le (b W : ℕ) (hodd : Odd (b+3)) :
    Nat.card {H : Subgroup (Perm (Fin (b+3))) // IsDirectOddZeroDefectBinaryError W H ∧
      0 < actualOrbitCount H 3} ≤ (b+3).descFactorial 3 *
        Nat.card {J : Subgroup (Perm (Fin (b+2))) // DirectBoundedBinaryError W J} := by
  let A := {H : Subgroup (Perm (Fin (b+3))) // IsDirectOddZeroDefectBinaryError W H ∧
    0 < actualOrbitCount H 3}
  let P (J : Subgroup (Perm (Fin (b+2)))) := DirectBoundedBinaryError W J
  let B := {H // HasFullSingleTripleComparison b P H}
  let C := {J : Subgroup (Perm (Fin (b+2))) // IsPGroup 2 J ∧ P J}
  let f (H : A) : B := ⟨H.val,exists_singleTripleCover H.val hodd H.property.1 H.property.2⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun H : B => H.val) h)
  let g (J : C) : {J // P J} := ⟨J.val,J.property.2⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun J : {J // P J} => J.val) h)
  exact (Nat.card_le_card_of_injective f hf).trans ((card_hasFullSingleTripleComparison_le b P).trans
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg)))

theorem direct_odd_zeroDefect_triple_polynomial (W : ℕ)
    (hP : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound
      (fun _ H => IsDirectOddZeroDefectBinaryError W H ∧ 0 < actualOrbitCount H 3) := by
  apply odd_family_polynomial_of_predecessor_card_le
    (fun _ H => DirectBoundedBinaryError W H) _ 1 3 ?_ hP
  filter_upwards [eventually_ge_atTop 3] with n hn hodd
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = b+3 := ⟨n-3,by omega⟩
  rw [show b+3-1 = b+2 by omega]
  apply (card_direct_odd_zeroDefect_triple_le b W hodd).trans
  rw [one_mul]
  exact Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem direct_odd_zeroDefect_binary_polynomial (W : ℕ)
    (hP : EvenFamilyPolynomialForwardBound (fun _ H => DirectBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound (fun _ H => IsDirectOddZeroDefectBinaryError W H) := by
  intro k
  obtain ⟨A,hA,ha⟩ := direct_odd_zeroDefect_singleton_polynomial W hP k
  obtain ⟨B,hB,hb⟩ := direct_odd_zeroDefect_triple_polynomial W hP k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  intro hodd
  let P (H : Subgroup (Perm (Fin n))) := IsDirectOddZeroDefectBinaryError W H
  let Q (H : Subgroup (Perm (Fin n))) := 0 < actualOrbitCount H 1
  rw [← familyRatio_split n P Q]
  let d : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1 + ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hr : subgroupFamilyRatio n (fun H => P H ∧ ¬ Q H) ≤ B/d*S := by
    apply (familyRatio_mono n (Q := fun H => P H ∧ 0 < actualOrbitCount H 3) ?_).trans (hb hodd)
    rintro H ⟨hH,hcount⟩
    refine ⟨hH,?_⟩
    change ¬ 0 < actualOrbitCount H 1 at hcount
    rcases direct_odd_zero_defect_marker_counts H hodd hH.2.1 hH.2.2.1 with h | h <;> omega
  calc
    _ ≤ A/d*S+B/d*S := add_le_add (ha hodd) hr
    _ = (A+B)/d*S := by rw [add_div,add_mul]

end Erdos1162
end M881

section M903
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem odd_polynomial_of_additive_marked_predecessor
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    (v : ℕ) (hv : v ≤ w) {A D a : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ᶠ b : ℕ in atTop, Odd (b+w) →
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ)) ≤
        A * Nat.card {H : Subgroup (Perm (Fin (b+(w-1)))) // SafeOddSupportPredecessor H} +
          D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v)))))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let e (m : ℕ) := subgroupFamilyRatio m SafeOddSupportPredecessor
  let q (n : ℕ) := (64*A)*((n+1:ℕ):ℝ)^(w+3)*e (n-1)
  have hq := odd_forward_row_of_even_predecessor (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) e q
    (fun n => familyRatio_nonneg n _) (w+3) (64*A) (by positivity)
    (.of_forall fun _ _ => le_rfl) (even_safe_odd_support_predecessor_polynomial heven)
  have hvn : v < w := hv.lt_of_ne (by
    intro heq
    rw [heq,Nat.sub_self] at hmargin
    norm_num at hmargin
    linarith)
  obtain ⟨K,hK,hcold⟩ := strict_width_cold_budget (w-v) D a hD (by linarith)
  intro k
  obtain ⟨C,hC,hCbound⟩ := hq k
  refine ⟨C+K*(2:ℝ)^(v+k),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hcomp,
    (tendsto_sub_atTop_nat (w-v)).eventually hcold, eventually_ge_atTop (2*w),hCbound,
    eventually_shifted_pow_le_mul_two_rpow 1 (v+k) (show (0:ℝ) < 1/32 by norm_num)]
    with n hcomp hcold hn hCbound hpoly
  intro ho
  replace hpoly : ((n+1:ℕ):ℝ)^(v+k)*(2:ℝ)^(-(1/32:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(v+k)*(2:ℝ)^(-((1/32:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*n/2+-(1/32)*n = -((1/32)/2)*n by ring] at h
  let b := n-w
  let m := b+(w-1)
  let t := b+v
  have ht : n-(w-v) = t := by dsimp [t,b]; omega
  have hnt : t+(w-v) = n := by dsimp [t,b]; omega
  rw [ht,hnt] at hcold
  have hnb : b+w = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hparity : m %2 = 0 := by
    obtain ⟨r,hr⟩ := hew
    obtain ⟨j,hj⟩ := ho
    omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hdesc : ((b+w).descFactorial w:ℝ) ≤ ((n+1:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+w) w).trans
      (Nat.pow_le_pow_left (by omega : b+w ≤ n+1) w)
  have hcoefficient :
      subgroupCountBenchmark m / subgroupCountBenchmark (b+w) ≤ 64*((n+1:ℕ):ℝ)^3 := by
    have hbench := benchmark_predecessor_div_le_parity m
    have hmR : (m:ℝ)+2 = ((n+1:ℕ):ℝ) := by exact_mod_cast (show m+2=n+1 by omega)
    rw [hm,hparity,hmR] at hbench
    rw [hnb]
    simpa only [Nat.cast_zero,neg_zero,zero_div,zero_mul,Real.rpow_zero,mul_one] using hbench
  have htotal (i : ℕ) : (Nat.card (Subgroup (Perm (Fin i))):ℝ) /
      subgroupCountBenchmark i = (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) i := by simp [subgroupFamilyRatio]
  let count (i : ℕ) : ℝ := Nat.card (Subgroup (Perm (Fin i)))
  let B := (2:ℝ)^(-(1/32:ℝ)*n)
  let p := ((n+1:ℕ):ℝ)
  let S := 1+∑ j ∈ Finset.range n,(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) j
  have ht_lt : t < n := by dsimp [t]; omega
  have hsum : (fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t ≤ S :=
    (Finset.single_le_sum (f := (fun n : ℕ => subgroupFamilyRatio n (fun _ => True))) (fun j _ => familyRatio_nonneg j _)
      (Finset.mem_range.mpr ht_lt)).trans (le_add_of_nonneg_left zero_le_one)
  let marked (i : ℕ) : ℝ := Nat.card {H : Subgroup (Perm (Fin i)) // SafeOddSupportPredecessor H}
  have hcount : (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(A*marked m + D*(2:ℝ)^(a*b)*count t) := by
    apply (show (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J U):ℝ) by
      exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
    exact mul_le_mul_of_nonneg_left (hcomp (hnb.symm ▸ ho)) (Nat.cast_nonneg _)
  have hcmp : ((b+w).descFactorial w:ℝ)*(A*marked m) / subgroupCountBenchmark (b+w) ≤ q n := by
    have hfactor : ((b+w).descFactorial w:ℝ)*(A*marked m) / subgroupCountBenchmark (b+w) =
        (((b+w).descFactorial w:ℝ)*(subgroupCountBenchmark m / subgroupCountBenchmark (b+w))*A) *
          e m := by
      dsimp only [e,marked,subgroupFamilyRatio]
      field_simp [(subgroupCountBenchmark_pos m).ne',(subgroupCountBenchmark_pos (b+w)).ne']
    rw [hfactor]
    change _ ≤ (64*A)*p^(w+3)*e (n-1)
    rw [show n-1=m by omega]
    apply mul_le_mul_of_nonneg_right _ (familyRatio_nonneg m _)
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hdesc hcoefficient
        (div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le)
        (by positivity)) hA).trans_eq
    dsimp only [p]
    rw [pow_add]
    ring
  have herror : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*count t /
      subgroupCountBenchmark (b+w) ≤ K*p^v*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
    have he : (2:ℝ)^(-(((((w-v)/2:ℕ):ℝ)/4-a)/2)*t) ≤ B := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have htHalf : (n:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
      nlinarith only [htHalf,mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) t)]
    have hpolyT : (t.descFactorial v:ℝ) ≤ p^v := by
      dsimp only [p]
      exact_mod_cast (Nat.descFactorial_le_pow t v).trans
        (Nat.pow_le_pow_left (by omega : t ≤ n+1) v)
    have hfactor := Nat.descFactorial_mul_descFactorial (n := n) (Nat.sub_le w v)
    rw [ht,show w-(w-v)=v by omega] at hfactor
    have hPow : (2:ℝ)^(a*b) ≤ (2:ℝ)^(a*t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ t by dsimp [t]; omega)) ha)
    have hc' : ((n.descFactorial (w-v):ℝ)*(D*(2:ℝ)^(a*t))*count t) /
        subgroupCountBenchmark n ≤ K*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
      rw [← htotal t]
      exact hcold.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
    rw [hnb,← hfactor,Nat.cast_mul]
    calc
      _ ≤ (t.descFactorial v:ℝ)*(((n.descFactorial (w-v):ℝ)*(D*(2:ℝ)^(a*t))*count t) /
          subgroupCountBenchmark n) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
        calc
          _ ≤ ((n.descFactorial (w-v):ℝ)*(t.descFactorial v:ℝ))*
              (D*(2:ℝ)^(a*t))*count t := by
            rw [mul_comm (t.descFactorial v:ℝ) (n.descFactorial (w-v):ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPow hD) (by positivity)) (by dsimp [count]; positivity)
          _ = _ := by ring
      _ ≤ p^v*(K*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t) := mul_le_mul hpolyT hc'
        (div_nonneg (by dsimp [count]; positivity) (subgroupCountBenchmark_pos n).le)
        (by dsimp [p]; positivity)
      _ = _ := by ring
  have hratio : subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
      q n + K*p^v*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
    conv_lhs => rw [← hnb, subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div]
    have herror' : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*count t) /
        subgroupCountBenchmark (b+w) ≤ K*p^v*B*(fun n : ℕ => subgroupFamilyRatio n (fun _ => True)) t := by
      simpa only [mul_assoc] using herror
    exact add_le_add hcmp herror'
  have hdecay : p^v*B ≤ (2:ℝ)^(v+k)/p^k := by
    apply (le_div_iff₀ (show 0 < p^k by dsimp [p]; positivity)).mpr
    rw [show p^v*B*p^k = p^(v+k)*B by rw [pow_add]; ring]
    have hhalf : (2:ℝ)^(-((1/32:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    exact hpoly.trans (mul_le_of_le_one_right (by positivity) hhalf)
  apply hratio.trans
  calc
    _ ≤ C/p^k*S+(K*((2:ℝ)^(v+k)/p^k))*S := by
      apply add_le_add
      · exact hCbound ho
      · rw [mul_assoc K]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdecay hK) hsum
          (familyRatio_nonneg t _) (by dsimp [p]; positivity)
    _ = _ := by
      change _ = (C+K*(2:ℝ)^(v+k))/p^k*S
      ring

end Erdos1162
end M903

section M905
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem hasTwoLabelComparator_of_nonaffine_original_block {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    (hP : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S) :
    HasTwoLabelComparator U := by
  let : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}) := hP
  have hfixed : fixedPoints S (b ⁻¹' {x₀}) ≠ Set.univ := by
    intro h
    have hone (m : S) : m = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∈ fixedPoints S (b ⁻¹' {x₀}) := by rw [h]; exact Set.mem_univ _
      exact (mem_fixedPoints.mp hx) m
    exact hnc ⟨⟨fun x y => by rw [hone x,one_mul,mul_one]⟩⟩
  let : IsPretransitive S (b ⁻¹' {x₀}) := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal S hnc hmin
  exact hasTwoLabelComparator_of_original_block U b hb x₀ hr hs S D

theorem hasTwoLabelComparator_of_alternating {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    HasTwoLabelComparator U := by
  obtain ⟨C,h⟩ := large_natural_alternating_quotient_comparison hw U hU
  refine ⟨2,by omega,C,2*(1+w.factorial^4)*w.factorial,2,?_⟩
  intro b J
  apply (h b J).trans
  apply Nat.mul_le_mul_right
  have h₁ : 1 ≤ (b+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : b*(b+1) ≤ (b+1)^2 := by nlinarith
  have h₃ := Nat.mul_le_mul_right (w.factorial^4) h₂
  calc
    _ ≤ (2*((b+1)^2+(b+1)^2*w.factorial^4))*w.factorial := by gcongr
    _ = _ := by ring

theorem hasTwoLabelComparator_of_small_suborbit {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (hproper : ¬ alternatingGroup (Fin w) ≤ U) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (x : Fin w) (s : Set (Fin w))
    (hxs : x ∉ s) (hpos : 0 < s.ncard) (hsmall : s.ncard ≤ 3)
    (hstable : ∀ g : stabilizer U x, (g.val : U) • s = s) : HasTwoLabelComparator U := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨C,p,hp⟩ := quotient_has_small_suborbit_comparator U M hU hproper x s hxs hsmall hstable
  have hw : 2 ≤ w := by
    have h := Set.ncard_le_card (insert x s)
    rw [Set.ncard_insert_of_notMem hxs, Nat.card_fin] at h
    omega
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  exact hasTwoLabelComparator_of_semisimple (v := w-(s.ncard+1)) (by omega) U M D C p hp

theorem hasTwoLabelComparator_of_odd_strict_cover {w : ℕ} (hw : Odd w)
    (U : Subgroup (Perm (Fin w))) (h : HasStrictSemisimpleCover U) :
    HasTwoLabelComparator U := by
  obtain ⟨M,hM,⟨D⟩,v,hv,C,p,hp⟩ := h
  obtain ⟨k,hk⟩ := hw
  exact hasTwoLabelComparator_of_semisimple (by omega) U M D C p hp

end Erdos1162
end M905

section M959
namespace Erdos1162

theorem evenFamilyPolynomialForwardBound_hasOriginalThreePairSixAction :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H) := by
  obtain ⟨π, hπ, hnormal, hcomm⟩ := alternating_four_ternary_quotient
  have hthree : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    have hsame := Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 3) ≃ ZMod 3)
    rwa [Nat.card_zmod] at hsame
  apply three_pair_six_even_polynomial_of_central_products
  · rintro U ⟨e⟩
    exact alternating_four_binary_even_polynomial π hπ hthree hnormal hcomm U e
  · rintro U ⟨e⟩
    exact symmetric_four_binary_even_polynomial U e

end Erdos1162
end M959
