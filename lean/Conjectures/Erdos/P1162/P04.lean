import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M624
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162.GreedyHalving

variable {G X : Type} [Group G] [Fintype X] [MulAction G X]

omit [Fintype X] in
private theorem index_insert (s : Finset X) (x : X) [DecidableEq X] :
    (fixingSubgroup G (↑(insert x s) : Set X)).index =
      (orbit (fixingSubgroup G (s : Set X)) x).ncard * (fixingSubgroup G (s : Set X)).index := by
  let H := fixingSubgroup G (s : Set X)
  let K := fixingSubgroup G (↑(insert x s) : Set X)
  have hle : K ≤ H := fixingSubgroup_antitone G X (fun y hy => Finset.mem_insert_of_mem hy)
  have he : K.subgroupOf H = stabilizer H x := by
    ext g
    change g.val ∈ fixingSubgroup G _ ↔ g.val • x = x
    rw [mem_fixingSubgroup_iff]
    constructor
    · exact fun h => h x (Finset.mem_insert_self ..)
    · intro h y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h
      · exact (mem_fixingSubgroup_iff _).mp g.property y hy
  change K.index = (orbit H x).ncard * H.index
  rw [← Subgroup.relIndex_mul_index hle, Subgroup.relIndex,he,index_stabilizer]

private theorem index_le_half {k : ℕ} (s : Finset X) (hs : s.card = k)
    (hsection : ∀ H : Subgroup G, ∀ f : H →* Perm (Fin k), ¬Function.Surjective f) :
    2*(fixingSubgroup G (s : Set X)).index ≤ (Nat.card X).choose k * k.factorial := by
  classical
  let T := stabilizer G (s : Set X)
  let P := fixingSubgroup G (s : Set X)
  let f := MulAction.toPermHom T (s : Set X)
  let e : (s : Set X) ≃ Fin k := Finite.equivFinOfCardEq (by simpa using hs)
  have hproper : f.range ≠ ⊤ := by
    intro h
    apply hsection T (e.permCongrHom.toMonoidHom.comp f)
    exact e.permCongrHom.surjective.comp (MonoidHom.range_eq_top.mp h)
  have hker : f.ker = P.subgroupOf T := by
    ext g
    change (MulAction.toPerm g : Perm (s : Set X)) = 1 ↔ g.val ∈ fixingSubgroup G (s : Set X)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      exact congrArg Subtype.val (Equiv.congr_fun h ⟨y,hy⟩)
    · intro h
      exact Equiv.ext fun y => Subtype.ext (h y y.property)
  have hsize : 2*Nat.card f.range ≤ k.factorial := by
    have h2 : 2 ≤ f.range.index := by
      have := f.range.index_ne_zero_of_finite
      have := mt Subgroup.index_eq_one.mp hproper
      omega
    have h := Nat.mul_le_mul_right (Nat.card f.range) h2
    rw [Subgroup.index_mul_card,Nat.card_perm,show Nat.card (s : Set X) = k by simpa using hs] at h
    exact h
  let A : Set.powersetCard X k := ⟨s,hs⟩
  have ht : T.index ≤ (Nat.card X).choose k := by
    change (stabilizer G (A : Set X)).index ≤ _
    rw [← Set.powersetCard.stabilizer_coe (G := G) A,index_stabilizer,← Set.powersetCard.card]
    exact (Set.ncard_univ _ ▸ Set.ncard_le_ncard (Set.subset_univ _))
  have hle : P ≤ T := fixingSubgroup_le_stabilizer G _
  have hi : P.relIndex T = Nat.card f.range := by
    change (P.subgroupOf T).index = _
    rw [← hker,Subgroup.index_ker]
  rw [← Subgroup.relIndex_mul_index hle,hi,← Nat.mul_assoc]
  exact (Nat.mul_le_mul hsize ht).trans_eq (Nat.mul_comm ..)

theorem exists_shrinking_set {k : ℕ} (hk : 0 < k) (hn : 2 ≤ Nat.card X)
    (hsection : ∀ H : Subgroup G, ∀ f : H →* Perm (Fin k), ¬Function.Surjective f) :
    ∃ s : Finset X, s.card ≤ k ∧ ∀ x : X,
      ((orbit (fixingSubgroup G (s : Set X)) x).ncard : ℝ) ≤
        (1 - 1/(4*k:ℝ)) * Nat.card X := by
  classical
  let n := Nat.card X
  let a := 1 - 1/(4*k:ℝ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 1/(4*k:ℝ) ≤ 1/4 := by gcongr; linarith
  have ha : 3/4 ≤ a := by dsimp [a]; linarith
  have hlarge : 1 ≤ a*n := by
    have hn' : (2:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n),hn']
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ k) :
      ∃ s : Finset X, s.card = i ∧ (a*n)^i ≤ ((fixingSubgroup G (s : Set X)).index : ℝ) := by
    induction i with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨s,hs,hi'⟩ := ih (by omega)
      obtain ⟨x,hx⟩ := h s (hs ▸ (by omega))
      have hx' : x ∉ s := by
        intro hxs
        have ho : orbit (fixingSubgroup G (s : Set X)) x = {x} := by
          ext y
          constructor
          · rintro ⟨g,rfl⟩
            exact (mem_fixingSubgroup_iff _).mp g.property x hxs
          · rintro rfl
            exact mem_orbit_self _
        rw [ho,Set.ncard_singleton,Nat.cast_one] at hx
        exact (not_lt_of_ge hlarge) hx
      refine ⟨insert x s,by simp [hx',hs],?_⟩
      rw [pow_succ',index_insert,Nat.cast_mul]
      exact mul_le_mul hx.le hi' (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  obtain ⟨s,hs,hg⟩ := grow k le_rfl
  have hu := index_le_half (G := G) s hs hsection
  have hpow : 2*(fixingSubgroup G (s : Set X)).index ≤ n^k :=
    hu.trans (by rw [Nat.mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow ..)
  have hgap : 3/4 ≤ a^k := by
    have hb := one_add_mul_le_pow (a := -(1/(4*k:ℝ))) (by linarith : -2 ≤ -(1/(4*k:ℝ))) k
    have hh : (k:ℝ)*(1/(4*k:ℝ)) = 1/4 := by field_simp
    dsimp [a]
    rw [sub_eq_add_neg]
    linarith only [hb,hh]
  rw [mul_pow] at hg
  have hp : 0 < (n:ℝ)^k := by positivity
  have hreal : (2:ℝ)*(fixingSubgroup G (s : Set X)).index ≤ (n:ℝ)^k := by exact_mod_cast hpow
  nlinarith only [mul_le_mul_of_nonneg_right hgap hp.le,hg,hreal,hp]

theorem exists_halving_set {k : ℕ} (hk : 0 < k) (hn : 2 ≤ Nat.card X)
    (hsection : ∀ H : Subgroup G, ∀ f : H →* Perm (Fin k), ¬Function.Surjective f) :
    ∃ s : Finset X, s.card ≤ 4*k*k ∧ ∀ x : X,
      2*(orbit (fixingSubgroup G (s : Set X)) x).ncard ≤ Nat.card X := by
  classical
  let n : ℝ := Nat.card X
  let d := n/(8*k)
  have hd : 8*(k:ℝ)*d = n := by dsimp [d]; field_simp
  have hl (i : ℕ) : ∃ s : Finset X, s.card ≤ i*k ∧ ∀ x : X,
      ((orbit (fixingSubgroup G (s : Set X)) x).ncard : ℝ) ≤ max (n/2) (n-i*d) := by
    induction i with
    | zero =>
      refine ⟨∅,by simp,fun x => ?_⟩
      simp only [Nat.cast_zero,zero_mul,sub_zero]
      apply le_trans _ (le_max_right ..)
      dsimp only [n]
      exact_mod_cast ((Set.ncard_le_ncard (Set.subset_univ (orbit (fixingSubgroup G (↑(∅ : Finset X) : Set X)) x))).trans_eq (Set.ncard_univ X))
    | succ i ih =>
      obtain ⟨s,hs,h⟩ := ih
      let H := fixingSubgroup G (s : Set X)
      by_cases done : ∀ x : X, ((orbit H x).ncard : ℝ) ≤ n/2
      · exact ⟨s,hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
          fun x => (done x).trans (le_max_left ..)⟩
      push Not at done
      obtain ⟨x,hx⟩ := done
      let O : SubMulAction H X := ⟨orbit H x,fun g y hy => by
        obtain ⟨u,rfl⟩ := hy
        exact ⟨g*u,mul_smul ..⟩⟩
      have hO : Nat.card O = (orbit H x).ncard := Nat.card_coe_set_eq _
      have hO₂ : 2 ≤ Nat.card O := by
        rw [hO]
        have hn' : (2:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
        have : (1:ℝ) < (orbit H x).ncard := by linarith
        exact_mod_cast this
      have hsect (K : Subgroup H) (f : K →* Perm (Fin k)) (hf : Function.Surjective f) : False := by
        let e := K.equivMapOfInjective H.subtype Subtype.val_injective
        exact hsection _ (f.comp e.symm.toMonoidHom) (hf.comp e.symm.surjective)
      let : Fintype O := Fintype.ofFinite _
      obtain ⟨t,ht,ht'⟩ := exists_shrinking_set (G := H) (X := O) hk hO₂ hsect
      let u := s ∪ t.image Subtype.val
      have hsu : ∀ {y : X}, y ∈ s → y ∈ u := fun hy => Finset.mem_union_left _ hy
      have hsub : fixingSubgroup G (u : Set X) ≤ H :=
        fixingSubgroup_antitone G X (fun _ hy => hsu hy)
      refine ⟨u,?_,fun y => ?_⟩
      · exact (Finset.card_union_le ..).trans ((Nat.add_le_add hs (Finset.card_image_le.trans ht)).trans_eq
          (Nat.succ_mul i k).symm)
      by_cases hy : y ∈ O
      · let y' : O := ⟨y,hy⟩
        have hinc : orbit (fixingSubgroup G (u : Set X)) y ⊆
            Subtype.val '' orbit (fixingSubgroup H (t : Set O)) y' := by
          rintro _ ⟨g,rfl⟩
          let g' : H := ⟨g.val,hsub g.property⟩
          have hg' : g' ∈ fixingSubgroup H (t : Set O) := by
            apply (mem_fixingSubgroup_iff _).mpr
            intro z hz
            exact Subtype.ext ((mem_fixingSubgroup_iff _).mp g.property _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem Subtype.val hz)))
          exact ⟨g' • y',⟨⟨g',hg'⟩,rfl⟩,rfl⟩
        have hc := Set.ncard_le_ncard hinc
        rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
        have hb := (show ((orbit (fixingSubgroup G (u : Set X)) y).ncard : ℝ) ≤ _ from by exact_mod_cast hc).trans (ht' y')
        rw [hO] at hb
        have hh := h x
        change ((orbit H x).ncard : ℝ) ≤ _ at hh
        have hh' := (le_max_iff.mp hh).resolve_left (not_le.mpr hx)
        have hdiff : n/(8*k) ≤ ((orbit H x).ncard : ℝ)/(4*k) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith only [mul_lt_mul_of_pos_right hx (by positivity : 0 < (8:ℝ)*k)]
        apply le_trans _ (le_max_right ..)
        dsimp only [d] at *
        push_cast
        rw [sub_mul,one_mul,one_div_mul_eq_div] at hb
        linarith
      · have hinc : orbit (fixingSubgroup G (u : Set X)) y ⊆ (orbit H x)ᶜ := by
          rintro _ ⟨g,rfl⟩ hgy
          apply hy
          let g' : H := ⟨g.val,hsub g.property⟩
          change g' • y ∈ O at hgy
          simpa using O.smul_mem g'⁻¹ hgy
        have hc := Set.ncard_le_ncard hinc
        have hsum := Set.ncard_add_ncard_compl (orbit H x)
        have hle : 2*(orbit (fixingSubgroup G (u : Set X)) y).ncard ≤ Nat.card X := by
          have hx' : (Nat.card X:ℝ) < 2*(orbit H x).ncard := by change n < _; linarith
          have hx'' : Nat.card X < 2*(orbit H x).ncard := by exact_mod_cast hx'
          omega
        apply le_trans _ (le_max_left ..)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        dsimp only [n]
        rw [mul_comm]
        exact_mod_cast hle
  obtain ⟨s,hs,hh⟩ := hl (4*k)
  refine ⟨s,hs,fun x => ?_⟩
  have h := hh x
  push_cast at h
  rw [max_eq_left (by linarith only [hd] : n-4*(k:ℝ)*d ≤ n/2)] at h
  have : (2:ℝ)*(orbit (fixingSubgroup G (s : Set X)) x).ncard ≤ n := by linarith
  dsimp only [n] at this
  exact_mod_cast this

end Erdos1162.GreedyHalving
end M624

section M625
open Equiv
open scoped BigOperators Classical

namespace Erdos1162.OrderFromMotion

private theorem power_fixes_iff_cycle_order_dvd
    {X : Type*} [Fintype X] (g : Perm X)
    [DecidableRel g.SameCycle] (x : X) (k : ℕ) :
    (g^k) x = x ↔ orderOf (g.cycleOf x) ∣ k := by
  rw [← g.cycleOf_pow_apply_self x,orderOf_dvd_iff_pow_eq_one]
  by_cases h : g x = x
  · simp [(Perm.cycleOf_eq_one_iff g).mpr h]
  · have hx : g.cycleOf x x ≠ x := by rwa [Perm.cycleOf_apply_self]
    exact ((Perm.isCycle_cycleOf g h).pow_eq_one_iff' hx).symm

theorem mem_support_pow_div_iff_order_factorization_le_cycle
    {X : Type*} [Fintype X] [DecidableEq X] (g : Perm X)
    [DecidableRel g.SameCycle] {p : ℕ} (hp : p.Prime) (hdiv : p ∣ orderOf g)
    {x : X} :
    x ∈ (g^(orderOf g/p)).support ↔
      (orderOf g).factorization p ≤ (orderOf (g.cycleOf x)).factorization p := by
  let m := orderOf g
  let c := orderOf (g.cycleOf x)
  have hm : 0 < m := orderOf_pos g
  have hc : c ≠ 0 := (orderOf_pos (g.cycleOf x)).ne'
  have hpdiv : p ∣ m := hdiv
  have hd : m/p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hpdiv) hp.pos).ne'
  have hcd : c ∣ m := (power_fixes_iff_cycle_order_dvd g x m).mp (by
    rw [show g^m = 1 from pow_orderOf_eq_one g]
    rfl)
  have hle := (Nat.factorization_le_iff_dvd hc hm.ne').mpr hcd
  change x ∈ (g^(m/p)).support ↔ m.factorization p ≤ c.factorization p
  rw [Perm.mem_support,ne_eq,power_fixes_iff_cycle_order_dvd]
  change ¬(c ∣ m/p) ↔ m.factorization p ≤ c.factorization p
  rw [← Nat.factorization_le_iff_dvd hc hd,Nat.factorization_div hpdiv,hp.factorization]
  constructor
  · intro h
    by_contra! hlt
    apply h
    intro q
    rw [Finsupp.tsub_apply]
    by_cases hq : q = p
    · subst q
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hq,tsub_zero]
      exact hle q
  · intro h hdvd
    have hw := hdvd p
    rw [Finsupp.tsub_apply,Finsupp.single_eq_same] at hw
    have hp0 := hp.factorization_pos_of_dvd hm.ne' hpdiv
    omega

theorem orderOf_le_card_pow_of_motion {G X : Type*} [Group G] [Finite X] [Nonempty X]
    [MulAction G X] [FaithfulSMul G X] (a : ℕ)
    (hmove : ∀ g : G, g ≠ 1 → Nat.card X ≤ a * Nat.card {x : X // g • x ≠ x})
    (g : G) : orderOf g ≤ (Nat.card X)^a := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let n := Nat.card X
  have hn : 0 < n := Nat.card_pos
  let f := MulAction.toPermHom G X
  let u := f g
  let m := orderOf u
  have hm : 0 < m := orderOf_pos u
  have hmg : m = orderOf g := orderOf_injective f MulAction.toPerm_injective g
  let len (x : X) := orderOf (u.cycleOf x)
  let L := ∏ x : X, len x
  have hlpos (x : X) : 0 < len x := orderOf_pos _
  have hLpos : 0 < L := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun x _ => (hlpos x).ne')
  have hlle (x : X) : len x ≤ n := by
    by_cases hx : u x = x
    · have h := (Perm.cycleOf_eq_one_iff u).mpr hx
      simpa only [len,h,orderOf_one] using (Nat.succ_le_of_lt hn)
    · have h := (Perm.isCycle_cycleOf u hx).orderOf
      rw [show len x = _ from h]
      simpa only [n,Nat.card_eq_fintype_card] using
        (u.cycleOf x).support.card_le_univ
  have hL : L ≤ n^n := by
    calc
      _ ≤ ∏ _ : X, n := Finset.prod_le_prod (fun x _ => hlle x)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]
  have hdiv : m^n ∣ L^a := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne') (pow_ne_zero _ hLpos.ne')).mp
    rw [Finsupp.le_def]
    intro p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul]
    by_cases hz : m.factorization p = 0
    · simp [hz]
    have hp : p.Prime := by
      by_contra hp
      exact hz (m.factorization_eq_zero_of_not_prime hp)
    have hdp : p ∣ m :=
      (hp.dvd_iff_one_le_factorization hm.ne').mpr (Nat.pos_of_ne_zero hz)
    have hpow : g^(m/p) ≠ 1 := by
      intro he
      have hd := orderOf_dvd_of_pow_eq_one he
      rw [← hmg] at hd
      have hmp : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hdp) hp.pos
      exact (not_le_of_gt (Nat.div_lt_self hm hp.one_lt)) (Nat.le_of_dvd hmp hd)
    let q := u^(m/p)
    have hset : (q.support : Set X) = {x | g^(m/p) • x ≠ x} := by
      ext x
      change x ∈ q.support ↔ g^(m/p) • x ≠ x
      rw [Perm.mem_support,show q = f (g^(m/p)) by rw [map_pow]]
      rfl
    have hc : Nat.card {x : X // g^(m/p) • x ≠ x} = q.support.card := by
      change Nat.card ↥{x : X | g^(m/p) • x ≠ x} = q.support.card
      rw [← hset,Nat.card_coe_set_eq,Set.ncard_coe_finset]
    have hM : n ≤ a*q.support.card := by
      have h := hmove (g^(m/p)) hpow
      rwa [hc] at h
    have hf : q.support.card * m.factorization p ≤ L.factorization p := by
      calc
        _ = ∑ _ ∈ q.support, m.factorization p := by
          simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        _ ≤ ∑ x ∈ q.support, (len x).factorization p :=
          Finset.sum_le_sum (fun _ hx =>
            (mem_support_pow_div_iff_order_factorization_le_cycle u hp hdp).mp hx)
        _ ≤ ∑ x : X, (len x).factorization p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := (Nat.factorization_prod_apply (fun x _ => (hlpos x).ne')).symm
    calc
      _ ≤ (a*q.support.card)*m.factorization p := Nat.mul_le_mul_right _ hM
      _ = a*(q.support.card*m.factorization p) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  have hbound : m^n ≤ (n^a)^n := by
    calc
      _ ≤ L^a := Nat.le_of_dvd (Nat.pow_pos hLpos) hdiv
      _ ≤ (n^n)^a := Nat.pow_le_pow_left hL _
      _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm n a]
  rw [← hmg]
  exact (Nat.pow_le_pow_iff_left hn.ne').mp hbound

end Erdos1162.OrderFromMotion
end M625

section M626
open scoped BigOperators

namespace Erdos1162

theorem pyber_exists_dyadic_primes {j : ℕ} (hj : 51 ≤ j) :
    ∃ p : Fin 48 → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime) ∧
      (∀ i, Odd (p i)) ∧ (∀ i, 2^(j-50) ≤ p i) ∧ (∑ i,p i) ≤ 2^j := by
  let a := j-50
  have ha : 1 ≤ a := by dsimp [a]; omega
  have h (i : Fin 48) := Nat.exists_prime_lt_and_le_two_mul (2^(a+i.val))
    (Nat.two_pow_pos _).ne'
  choose p hprime hlower hupper using h
  have hupper' (i : Fin 48) : p i ≤ 2^(a+(i.val+1)) := by
    rw [← Nat.add_assoc,pow_succ,Nat.mul_comm]
    exact hupper i
  have hinj : Function.Injective p := by
    apply StrictMono.injective
    intro i k hik
    have hik' : a+(i.val+1) ≤ a+k.val := by
      have : i.val < k.val := hik
      omega
    exact (hupper' i).trans_lt ((Nat.pow_le_pow_right (by decide) hik').trans_lt (hlower k))
  have hodd (i : Fin 48) : Odd (p i) := by
    apply (hprime i).odd_of_ne_two
    have hlarge : 2 ≤ 2^(a+i.val) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a+i.val by omega))
    exact ne_of_gt (hlarge.trans_lt (hlower i))
  have hlow (i : Fin 48) : 2^(j-50) ≤ p i :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a i.val)).trans (hlower i).le
  refine ⟨p,hinj,hprime,hodd,hlow,?_⟩
  have hgeom : (∑ i : Fin 48, (2:ℕ)^(i.val+1)) ≤ 2^50 := by decide
  calc
    _ ≤ ∑ i : Fin 48, (2:ℕ)^(a+(i.val+1)) := Finset.sum_le_sum fun i _ => hupper' i
    _ = 2^a * (∑ i : Fin 48, (2:ℕ)^(i.val+1)) := by simp only [pow_add,Finset.mul_sum]
    _ ≤ 2^a * 2^50 := Nat.mul_le_mul_left _ hgeom
    _ = 2^j := by rw [← pow_add]; congr 1; dsimp [a]; omega

end Erdos1162
end M626

section M627
open Equiv
open scoped BigOperators

namespace Erdos1162.PyberHighOrder

theorem exists_even_perm_order_eq_prod_of_odd_primes {k n : ℕ} (p : Fin k → ℕ)
    (hi : Function.Injective p) (hp : ∀ i, (p i).Prime) (ho : ∀ i, Odd (p i))
    (hs : ∑ i, p i ≤ n) :
    ∃ g : Perm (Fin n), g ∈ alternatingGroup (Fin n) ∧ orderOf g = ∏ i, p i := by
  classical
  let m := (Finset.univ : Finset (Fin k)).val.map p
  have hm₁ : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hs
  have hm₂ (a : ℕ) (ha : a ∈ m) : 2 ≤ a := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact (hp i).two_le
  obtain ⟨g,hg⟩ := (Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hm₁,hm₂⟩
  refine ⟨g,?_,?_⟩
  · rw [Perm.mem_alternatingGroup,Perm.sign_of_cycleType',hg]
    apply Multiset.prod_eq_one
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hq
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    rw [(ho i).neg_one_pow,neg_neg]
  · rw [← Perm.lcm_cycleType,hg]
    change (Finset.univ : Finset (Fin k)).lcm p = _
    apply Finset.lcm_eq_prod
    intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))

end Erdos1162.PyberHighOrder
end M627

section M629
open MulAction
open scoped BigOperators

namespace Erdos1162.PyberSplitting

variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

theorem card_good_translates (h₂ : IsMultiplyPretransitive G X 2) (K : Subgroup G) (r : ℕ)
    (hlarge : ∀ x : X, Nat.card X ≤ r*Nat.card {y : X // y ∉ orbit K x})
    {x y : X} (hxy : x ≠ y) :
    Nat.card G ≤ r*Nat.card {g : G // g • y ∉ orbit K (g • x)} := by
  classical
  let P := {p : X × X // p.1 ≠ p.2}
  let Good (p : P) := p.val.2 ∉ orbit K p.val.1
  let : Fintype X := Fintype.ofFinite X
  let : Fintype P := Fintype.ofFinite P
  let : Fintype {p : P // Good p} := Fintype.ofFinite _
  let e : {p : P // Good p} ≃ Σ u : X, {v : X // v ∉ orbit K u} :=
    ⟨fun p => ⟨p.val.val.1,p.val.val.2,p.property⟩,
      fun p => ⟨⟨(p.1,p.2.val),fun h => p.2.property (by
        have he : p.1 = p.2.val := h
        rw [← he]
        exact mem_orbit_self p.1)⟩,p.2.property⟩,
      by rintro ⟨⟨⟨u,v⟩,hne⟩,hv⟩; rfl,by rintro ⟨u,v,hv⟩; rfl⟩
  have hP : Nat.card P ≤ Nat.card X*Nat.card X := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hgood : Nat.card P ≤ r*Nat.card {p : P // Good p} := by
    rw [Nat.card_congr e,Nat.card_sigma,Finset.mul_sum]
    calc
      _ ≤ Nat.card X*Nat.card X := hP
      _ = ∑ _ : X, Nat.card X := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
      _ ≤ _ := Finset.sum_le_sum fun u _ => hlarge u
  let f (g : G) : P := ⟨g • (x,y),fun h => hxy ((MulAction.injective g) h)⟩
  let m := Nat.card {g : G // f g = f 1}
  have hf (p : P) : Nat.card {g : G // f g = p} = m := by
    obtain ⟨g,hu,hv⟩ := (is_two_pretransitive_iff.mp h₂) p.property (f 1).property
    have he : g • p.val = (f 1).val := Prod.ext hu hv
    apply Nat.card_congr ((Equiv.mulLeft g).subtypeEquiv ?_)
    intro a
    constructor
    · intro ha
      apply Subtype.ext
      change (g*a) • (x,y) = (f 1).val
      rw [mul_smul,← he]
      exact congrArg (g • ·) (congrArg Subtype.val ha)
    · intro ha
      apply Subtype.ext
      have hh := congrArg Subtype.val ha
      change (g*a) • (x,y) = (f 1).val at hh
      rw [mul_smul,← he] at hh
      exact MulAction.injective g hh
  have hG : Nat.card G = Nat.card P*m := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
    simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
  have hpre : Nat.card {g : G // Good (f g)} = Nat.card {p : P // Good p}*m := by
    let eGood := Equiv.sigmaSubtypeFiberEquivSubtype f (q := Good) (fun _ => Iff.rfl)
    rw [← Nat.card_congr eGood,Nat.card_sigma]
    simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
  change Nat.card G ≤ r*Nat.card {g : G // Good (f g)}
  rw [hG,hpre,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right m hgood

private theorem exists_testing_tuple {P A : Type*} [Finite P] [Finite A] [Nonempty A]
    (good : P → A → Prop) (s l : ℕ) (hs : 0 < s)
    (hP : Nat.card P < 2^l)
    (hgood : ∀ p, Nat.card A ≤ (s+1)*Nat.card {a : A // good p a}) :
    ∃ a : Fin (s*l) → A, ∀ p, ∃ i, good p (a i) := by
  classical
  let B (p : P) := {a : A // ¬good p a}
  let : Fintype P := Fintype.ofFinite P
  have hgap (p : P) : 2^l*(Nat.card (B p))^(s*l) ≤ (Nat.card A)^(s*l) := by
    let b := Nat.card (B p)
    let d := Nat.card {a : A // good p a}
    let T : Set A := {a | good p a}
    have he := Set.ncard_add_ncard_compl T
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at he
    have hd : b+d = Nat.card A := (Nat.add_comm b d).trans (show d+b = Nat.card A from he)
    have hh := hgood p
    change Nat.card A ≤ (s+1)*d at hh
    rw [Nat.add_mul,one_mul,← hd] at hh
    have hb : b ≤ s*d := Nat.le_of_add_le_add_right hh
    have hpow := pow_add_mul_le_add_pow (a := b) (b := d) (Nat.zero_le _) (Nat.zero_le _) s
    rw [hd] at hpow
    have hprod : b^s ≤ s*b^(s-1)*d := by
      calc
        b^s = b^(s-1)*b := by rw [← pow_succ,show s-1+1=s by omega]
        _ ≤ b^(s-1)*(s*d) := Nat.mul_le_mul_left _ hb
        _ = _ := by ac_rfl
    have hhalf : 2*b^s ≤ (Nat.card A)^s := by
      calc
        _ = b^s+b^s := two_mul _
        _ ≤ b^s+s*b^(s-1)*d := Nat.add_le_add_left hprod _
        _ ≤ _ := hpow
    change 2^l*b^(s*l) ≤ (Nat.card A)^(s*l)
    rw [pow_mul b,pow_mul (Nat.card A),← mul_pow]
    exact Nat.pow_le_pow_left hhalf _
  by_contra! h
  let code (a : Fin (s*l) → A) : Σ p : P, Fin (s*l) → B p :=
    ⟨(h a).choose,fun i => ⟨a i,(h a).choose_spec i⟩⟩
  let forget (a : Σ p : P, Fin (s*l) → B p) : Fin (s*l) → A := fun i => (a.2 i).val
  have hi : Function.Injective code := fun _ _ e => congrArg forget e
  have hc := Nat.card_le_card_of_injective code hi
  rw [Nat.card_fun,Nat.card_fin,Nat.card_sigma] at hc
  simp only [Nat.card_fun,Nat.card_fin] at hc
  have hp : 0 < (Nat.card A)^(s*l) := Nat.pow_pos Nat.card_pos
  apply (not_lt_of_ge (Nat.mul_le_mul_left (2^l) hc))
  calc
    _ = ∑ p : P, 2^l*(Nat.card (B p))^(s*l) := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : P, (Nat.card A)^(s*l) := Finset.sum_le_sum fun p _ => hgap p
    _ = Nat.card P*(Nat.card A)^(s*l) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card]
    _ < _ := (Nat.mul_lt_mul_right hp).mpr hP

theorem exists_base_of_large_orbit_complements [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) {I : Type*} (h : I → X) (r : ℕ)
    (hlarge : ∀ x : X,
      Nat.card X ≤ r*Nat.card {y : X // y ∉ orbit (fixingSubgroup G (Set.range h)) x}) :
    ∃ a : Fin (max 1 (r-1)*(2*Nat.log 2 (Nat.card X)+2)) → G,
      ∀ g : G, (∀ i j, g • (a i • h j) = a i • h j) → g = 1 := by
  let K := fixingSubgroup G (Set.range h)
  let P := {p : X × X // p.1 ≠ p.2}
  let good (p : P) (g : G) := g • p.val.2 ∉ orbit K (g • p.val.1)
  let s := max 1 (r-1)
  let l := 2*Nat.log 2 (Nat.card X)+2
  have hs : 0 < s := (show 0 < 1 by decide).trans_le (le_max_left _ _)
  have hr : r ≤ s+1 := by dsimp [s]; omega
  have hP : Nat.card P < 2^l := by
    have hc : Nat.card P ≤ (Nat.card X)^2 := by
      rw [pow_two,← Nat.card_prod]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    calc
      _ ≤ (Nat.card X)^2 := hc
      _ < (2^(Nat.log 2 (Nat.card X)+1))^2 :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
      _ = 2^l := by rw [← pow_mul]; congr 1; dsimp [l]; omega
  obtain ⟨u,hu⟩ := exists_testing_tuple good s l hs hP (fun p =>
    (card_good_translates h₂ K r hlarge p.property).trans (Nat.mul_le_mul_right _ hr))
  refine ⟨fun i => (u i)⁻¹,fun g hg => ?_⟩
  apply eq_of_smul_eq_smul (α := X)
  intro x
  by_contra hx
  rw [one_smul] at hx
  let p : P := ⟨(x,g • x),Ne.symm hx⟩
  obtain ⟨i,hi⟩ := hu p
  have hK : u i*g*(u i)⁻¹ ∈ K := by
    apply (mem_fixingSubgroup_iff G).mpr
    rintro _ ⟨j,rfl⟩
    rw [mul_smul,mul_smul,hg i j,smul_inv_smul]
  apply hi
  refine mem_orbit_iff.mpr ⟨⟨u i*g*(u i)⁻¹,hK⟩,?_⟩
  change (u i*g*(u i)⁻¹) • (u i • x) = u i • (g • x)
  rw [mul_smul,inv_smul_smul,mul_smul]

omit [Finite G] in

theorem card_group_le_of_base {I : Type*} [Finite I] (a : I → X)
    (ha : ∀ g : G, (∀ i, g • a i = a i) → g = 1) :
    Nat.card G ≤ (Nat.card X)^(Nat.card I) := by
  let f (g : G) : I → X := fun i => g • a i
  have hf : Function.Injective f := by
    intro g u e
    have he (i : I) : g • a i = u • a i := congrFun e i
    have hfix : u⁻¹*g = 1 := ha _ (fun i => by rw [mul_smul,he i,inv_smul_smul])
    calc
      g = u*(u⁻¹*g) := by rw [mul_inv_cancel_left]
      _ = u := by rw [hfix,mul_one]
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective f hf

theorem exists_base_of_halving_tuple [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) {I : Type*} (h : I → X)
    (hhalf : ∀ x : X, Nat.card (orbit (fixingSubgroup G (Set.range h)) x) ≤ Nat.card X/2) :
    ∃ a : Fin (2*Nat.log 2 (Nat.card X)+2) → G,
      ∀ g : G, (∀ i j, g • (a i • h j) = a i • h j) → g = 1 := by
  have hlarge (x : X) :
      Nat.card X ≤ 2*Nat.card {y : X // y ∉ orbit (fixingSubgroup G (Set.range h)) x} := by
    have he := Set.ncard_add_ncard_compl (orbit (fixingSubgroup G (Set.range h)) x)
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq] at he
    have hx := hhalf x
    change Nat.card (orbit (fixingSubgroup G (Set.range h)) x) +
      Nat.card {y : X // y ∉ orbit (fixingSubgroup G (Set.range h)) x} = Nat.card X at he
    omega
  have he := exists_base_of_large_orbit_complements h₂ h 2 hlarge
  have hnum : max 1 (2-1 : ℕ) = 1 := rfl
  rw [hnum,one_mul] at he
  exact he

theorem card_group_le_of_halving_tuple [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) {k : ℕ} (h : Fin k → X)
    (hhalf : ∀ x : X, Nat.card (orbit (fixingSubgroup G (Set.range h)) x) ≤ Nat.card X/2) :
    Nat.card G ≤ (Nat.card X)^(k*(2*Nat.log 2 (Nat.card X)+2)) := by
  obtain ⟨a,ha⟩ := exists_base_of_halving_tuple h₂ h hhalf
  let u (i : Fin (2*Nat.log 2 (Nat.card X)+2) × Fin k) := a i.1 • h i.2
  have hu (g : G) (hg : ∀ i, g • u i = u i) : g = 1 := ha g (fun i j => hg (i,j))
  simpa only [Nat.card_prod,Nat.card_fin,Nat.mul_comm] using card_group_le_of_base u hu

theorem card_group_le_of_halving_finset [FaithfulSMul G X]
    (h₂ : IsMultiplyPretransitive G X 2) (s : Finset X)
    (hhalf : ∀ x : X, 2*(orbit (fixingSubgroup G (s : Set X)) x).ncard ≤ Nat.card X) :
    Nat.card G ≤ (Nat.card X)^(s.card*(2*Nat.log 2 (Nat.card X)+2)) := by
  let h : ↥s → X := Subtype.val
  have hrange : Set.range h = (s : Set X) := Subtype.range_coe_subtype
  have hs (x : X) :
      Nat.card (orbit (fixingSubgroup G (Set.range h)) x) ≤ Nat.card X/2 := by
    rw [hrange,Nat.card_coe_set_eq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hhalf x)
  obtain ⟨a,ha⟩ := exists_base_of_halving_tuple h₂ h hs
  let u (i : Fin (2*Nat.log 2 (Nat.card X)+2) × ↥s) := a i.1 • h i.2
  have hu (g : G) (hg : ∀ i, g • u i = u i) : g = 1 := ha g (fun i j => hg (i,j))
  have hc : Nat.card ↥s = s.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [Nat.card_prod,Nat.card_fin,hc,Nat.mul_comm] using card_group_le_of_base u hu

end Erdos1162.PyberSplitting
end M629

section M631
open Filter

namespace Erdos1162

private theorem square_log_budget (j : ℕ) (hj : 20 ≤ j) :
    2000 * (j + 1) ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (2 : ℕ) j]
    have hsq : 2 * (j + 1) ^ 2 ≥ (j + 2) ^ 2 := by
      nlinarith only [Nat.mul_le_mul hj hj, hj]
    nlinarith only [ih, hsq]

theorem log_square_le_of_large {n : ℕ} (hn : 2 ^ 20 ≤ n) :
    2000 * (Nat.log 2 n + 1) ^ 2 ≤ n := by
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hl : 20 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) hnpos.ne').2 hn
  exact (square_log_budget _ hl).trans (Nat.pow_log_le_self 2 hnpos.ne')

theorem eventually_abelianThree_orbit_budget :
    ∀ᶠ n : ℕ in atTop, (n ^ n * n.factorial ^ Nat.log 2 n) *
      ((n / 3 + 2) * 3 ^ ((n / 3 + 2) ^ 2 / 4)) * 2 ^ n ≤ 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_ge_atTop (2 ^ 20 : ℕ)] with n hn
  let l := Nat.log 2 n + 1
  let a := n / 3 + 2
  let t := a ^ 2 / 4
  let k := n / 4
  have hlog : 1000 * l ^ 2 ≤ n := by
    have h := log_square_le_of_large hn
    change 2000 * l ^ 2 ≤ n at h
    omega
  have he : 1000 * (l ^ 2 * n) ≤ n ^ 2 := by
    simpa only [Nat.mul_assoc, pow_two] using Nat.mul_le_mul_right n hlog
  have hfact : n ^ n * n.factorial ^ Nat.log 2 n ≤ 2 ^ (l ^ 2 * n) := calc
    _ ≤ (n ^ n) ^ l := by
      dsimp only [l]
      rw [pow_succ, mul_comm (n ^ n)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.factorial_le_pow _)
    _ ≤ ((2 ^ l) ^ n) ^ l := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le n) l
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hsize : 3 * a ≤ n + 6 := by dsimp [a]; omega
  have hdim : 36 * t ≤ (n + 6) ^ 2 := by
    dsimp only [t]
    nlinarith only [Nat.mul_div_le (a ^ 2) 4, Nat.pow_le_pow_left hsize 2]
  have hnk : n ≤ 4 * k + 3 := by dsimp [k]; omega
  have hkk : 1000 * k ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right k (by dsimp [k]; omega : 1000 ≤ k)
  have hbudget : l ^ 2 * n + (n + 2 * t) + n ≤ k ^ 2 := by
    nlinarith only [he, hdim, hnk, Nat.pow_le_pow_left hnk 2, hkk,
      (show 1000 ≤ k by dsimp [k]; omega)]
  have ha : a ≤ 2 ^ n :=
    (show a ≤ n + 1 by dsimp [a]; omega).trans Nat.lt_two_pow_self
  calc
    _ ≤ 2 ^ (l ^ 2 * n) * (2 ^ n * (2 ^ 2) ^ t) * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hfact
        (Nat.mul_le_mul ha (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) t)))
    _ = 2 ^ (l ^ 2 * n + (n + 2 * t) + n) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

end Erdos1162
end M631

section M646
open scoped BigOperators

namespace Erdos1162

variable {G : Type*}
variable [Group G]

theorem finite_doubleCoset_quotient [Finite G] (H P : Subgroup G) :
    Finite (DoubleCoset.Quotient (H : Set G) (P : Set G)) :=
  Quotient.finite _

theorem orbit_mk_inv_eq_iff (H P : Subgroup G) (x y : G) :
    (Quotient.mk'' ((x⁻¹ : G) : G ⧸ H) : MulAction.orbitRel.Quotient P (G ⧸ H)) =
        Quotient.mk'' ((y⁻¹ : G) : G ⧸ H) ↔
      DoubleCoset.mk H P x = DoubleCoset.mk H P y := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨p, hp⟩
    rw [Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hp
    refine ⟨y * (p : G)⁻¹ * x⁻¹, ?_, p, p.property, by group⟩
    simpa [mul_assoc] using hp
  · rintro ⟨h, hh, p, hp, rfl⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
    simpa [mul_assoc] using hh

noncomputable def doubleCosetQuotientEquivOrbits (H P : Subgroup G) :
    DoubleCoset.Quotient (H : Set G) (P : Set G) ≃ MulAction.orbitRel.Quotient P (G ⧸ H) :=
  let toOrbit : DoubleCoset.Quotient (H : Set G) (P : Set G) →
      MulAction.orbitRel.Quotient P (G ⧸ H) :=
    Quotient.lift (fun x : G => Quotient.mk'' ((x⁻¹ : G) : G ⧸ H))
      (fun x y hxy => (orbit_mk_inv_eq_iff H P x y).mpr (Quotient.sound hxy))
  Equiv.ofBijective toOrbit <| by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h x => ?_
      induction b using Quotient.inductionOn with | h y => ?_
      exact (orbit_mk_inv_eq_iff H P x y).mp hab
    · intro ω
      induction ω using Quotient.inductionOn with | h c => ?_
      induction c using QuotientGroup.induction_on with | H g => ?_
      refine ⟨DoubleCoset.mk H P g⁻¹, ?_⟩
      change Quotient.mk'' ((g⁻¹⁻¹ : G) : G ⧸ H) = _
      rw [inv_inv]

@[simp] theorem doubleCosetQuotientEquivOrbits_mk (H P : Subgroup G) (x : G) :
    doubleCosetQuotientEquivOrbits H P (DoubleCoset.mk H P x) =
      Quotient.mk'' ((x⁻¹ : G) : G ⧸ H) :=
  rfl

variable [Finite G] {q : ℕ} [Fact q.Prime]

theorem primePow_dvd_card_orbit_sylow {X : Type*} [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] (P : Sylow q G) (x : X) {e : ℕ}
    (hdvd : q ^ e ∣ Nat.card X) : q ^ e ∣ Nat.card (MulAction.orbit P x) := by
  set SP := MulAction.stabilizer (P : Subgroup G) x
  set SG := MulAction.stabilizer G x
  obtain ⟨s, hs⟩ := (P.isPGroup'.to_subgroup SP).exists_card_eq
  have hSPindex : SP.index = Nat.card (MulAction.orbit P x) := by
    rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
  have hSGindex : SG.index = Nat.card X := MulAction.index_stabilizer_of_transitive G x
  have hmap_le : SP.map (P : Subgroup G).subtype ≤ SG := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  have hs_dvd : q ^ s ∣ Nat.card SG := by
    rw [← hs, ← Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective]
    exact Subgroup.card_dvd_of_le hmap_le
  have hG : q ^ (e + s) ∣ Nat.card G := by
    rw [← SG.index_mul_card, hSGindex, pow_add]
    exact mul_dvd_mul hdvd hs_dvd
  have hP := P.pow_dvd_card_of_pow_dvd_card hG
  rw [← SP.index_mul_card, hSPindex, hs, pow_add] at hP
  exact Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : q.Prime).pos s) hP

theorem natCard_doubleCoset_mul_pow_le_index (H : Subgroup G) (P : Sylow q G) {e : ℕ}
    (hdvd : q ^ e ∣ H.index) :
    Nat.card (DoubleCoset.Quotient (H : Set G) ((P : Subgroup G) : Set G)) * q ^ e ≤
      H.index := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient P (G ⧸ H)) := Fintype.ofFinite _
  rw [Nat.card_congr (doubleCosetQuotientEquivOrbits H P)]
  have hsum : H.index = ∑ ω : MulAction.orbitRel.Quotient P (G ⧸ H),
      Nat.card (MulAction.orbit P ω.out) := by
    rw [Subgroup.index, Nat.card_congr (MulAction.selfEquivSigmaOrbits P (G ⧸ H)),
      Nat.card_sigma]
  have hterm (ω : MulAction.orbitRel.Quotient P (G ⧸ H)) :
      q ^ e ≤ Nat.card (MulAction.orbit P ω.out) := by
    have : Nonempty (MulAction.orbit P ω.out) := ⟨⟨ω.out, MulAction.mem_orbit_self _⟩⟩
    exact Nat.le_of_dvd Nat.card_pos (primePow_dvd_card_orbit_sylow P ω.out hdvd)
  rw [hsum, Nat.card_eq_fintype_card, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω _ => hterm ω

end Erdos1162
end M646

section M651
open Filter
open scoped BigOperators

namespace Erdos1162

theorem eventually_large_valuation_or_other_prime_power (B L M : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ p ≤ B,
      L ≤ s.factorization p ∨ ∃ q ∈ s.primeFactors, q ≠ p ∧ M ≤ q^(s.factorization q) := by
  classical
  let K := max 2 (max (B^L) M)
  filter_upwards [eventually_ge_atTop (K^(K+1)+1)] with s hs
  intro p hp
  by_cases hL : L ≤ s.factorization p
  · exact Or.inl hL
  right
  by_contra hM
  have hpow (q : ℕ) (hq : q ∈ s.primeFactors) : q^(s.factorization q) ≤ K := by
    by_cases hqp : q = p
    · subst q
      have hpB : 0 < B := (Nat.prime_of_mem_primeFactors hq).pos.trans_le hp
      exact ((Nat.pow_le_pow_left hp _).trans
        (Nat.pow_le_pow_right hpB (Nat.le_of_lt (Nat.lt_of_not_ge hL)))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hsmall : ¬ M ≤ q^(s.factorization q) := fun h => hM ⟨q,hq,hqp,h⟩
      exact (Nat.le_of_lt (Nat.lt_of_not_ge hsmall)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hcard : s.primeFactors.card ≤ K+1 := by
    have hsub : s.primeFactors ⊆ Finset.range (K+1) := by
      intro q hq
      have hne : s.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hq)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hne q).trans (hpow q hq)))
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hK : 0 < K := (by decide : 0 < 2).trans_le (le_max_left _ _)
  have hsne : s ≠ 0 := by omega
  have hbound : s ≤ K^(K+1) := calc
    s = ∏ q ∈ s.primeFactors, q^(s.factorization q) :=
      Nat.prod_primeFactors_pow_factorization hsne
    _ ≤ ∏ _q ∈ s.primeFactors, K := Finset.prod_le_prod hpow
    _ = K^s.primeFactors.card := Finset.prod_const K
    _ ≤ K^(K+1) := Nat.pow_le_pow_right hK hcard
  omega

end Erdos1162
end M651

section M655
namespace Erdos1162

private theorem p655_subgroup_eq_top_of_pairwise_full {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Group.IsPerfect (S i)]
    (H : Subgroup (∀ i, S i))
    (hproj : ∀ i (x : S i), ∃ f ∈ H, f i = x)
    (hpair : ∀ i j, i ≠ j → ∀ x : S i, ∃ f ∈ H, f i = x ∧ f j = 1) :
    H = ⊤ := by
  classical
  let f (i : ι) : H →* S i := (Pi.evalMonoidHom S i).comp H.subtype
  have hnormal (s : Finset ι) : (s.inf fun j => (f j).ker).Normal := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      infer_instance
    | insert j s _ ih =>
      rw [Finset.inf_insert]
      let : (s.inf fun j => (f j).ker).Normal := ih
      infer_instance
  have hfull (i : ι) (s : Finset ι) (hi : i ∉ s) :
      (s.inf fun j => (f j).ker).map (f i) = ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      apply Subgroup.map_top_of_surjective
      intro x
      obtain ⟨y,hy,he⟩ := hproj i x
      exact ⟨⟨y,hy⟩,he⟩
    | insert j s _ ih =>
      have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
      have his : i ∉ s := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
      have hj : (f j).ker.map (f i) = ⊤ := by
        apply top_unique
        intro x _
        obtain ⟨y,hy,hei,hej⟩ := hpair i j hij x
        exact ⟨⟨y,hy⟩,hej,hei⟩
      let K : Subgroup H := s.inf fun k => (f k).ker
      let : K.Normal := hnormal s
      have hK : K.map (f i) = ⊤ := ih his
      have hc : (⁅(f j).ker,K⁆ : Subgroup H).map (f i) = ⊤ := by
        rw [Subgroup.map_commutator,hj,hK,← commutator_def,Group.IsPerfect.commutator_eq_top]
      rw [Finset.inf_insert]
      apply top_unique
      rw [← hc]
      exact Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
  apply top_unique
  intro x _
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  let A : Subgroup H := (Finset.univ.erase i).inf fun j => (f j).ker
  have hA : A.map (f i) = ⊤ := hfull i _ (Finset.notMem_erase i Finset.univ)
  have hx : x i ∈ A.map (f i) := hA ▸ Subgroup.mem_top _
  obtain ⟨y,hy,he⟩ := hx
  have hsingle : y.val = Pi.mulSingle i (x i) := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact he
    · rw [Pi.mulSingle_eq_of_ne hji]
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩
      exact (Finset.inf_le (f := fun k => (f k).ker) hj) hy
  rw [← hsingle]
  exact y.property

theorem rank_perfect_power_le {ι S : Type*} [Finite ι]
    [Group S] [Finite S] [Group.IsPerfect S] :
    Group.rank (ι → S) ≤ 2*Group.rank S*(Nat.log 2 (Nat.card ι+1)+1) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let k := Nat.log 2 (Nat.card ι+1)+1
  have hk : 0 < k := Nat.succ_pos _
  let code : ι ↪ (Fin k → Bool) := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← Nat.card_eq_fintype_card]
    exact (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le)).some
  obtain ⟨G,hG,hgen⟩ := Group.rank_spec S
  let t (l : (Fin k × Bool) × G) (i : ι) : S :=
    if code i l.1.1 = l.1.2 then l.2.val else 1
  let A := Finset.univ.image t
  let H := Subgroup.closure (A : Set (ι → S))
  have ht (l : (Fin k × Bool) × G) : t l ∈ H :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
  let ev (i : ι) : (ι → S) →* S := Pi.evalMonoidHom (fun _ : ι => S) i
  have hfull (i : ι) (K : Subgroup (ι → S))
      (h : ∀ g : G, ∃ u ∈ K, u i = g.val) (x : S) : ∃ u ∈ K, u i = x := by
    suffices hK : K.map (ev i) = ⊤ by
      have hx : x ∈ K.map (ev i) := hK ▸ Subgroup.mem_top x
      exact hx
    apply top_unique
    rw [← hgen]
    exact (Subgroup.closure_le _).mpr (fun g hg => h ⟨g,hg⟩)
  have hproj (i : ι) (x : S) : ∃ f ∈ H, f i = x := by
    apply hfull i H _ x
    intro g
    let b : Fin k := ⟨0,hk⟩
    exact ⟨t ((b,code i b),g),ht _,by simp [t]⟩
  have hpair (i j : ι) (hij : i ≠ j) (x : S) : ∃ f ∈ H, f i = x ∧ f j = 1 := by
    obtain ⟨b,hb⟩ : ∃ b, code i b ≠ code j b := by
      by_contra! h
      exact hij (code.injective (funext h))
    let K := H ⊓ (ev j).ker
    have hK (g : G) : ∃ u ∈ K, u i = g.val := by
      refine ⟨t ((b,code i b),g),⟨ht _,?_⟩,by simp [t]⟩
      change t ((b,code i b),g) j = 1
      simp [t,Ne.symm hb]
    obtain ⟨y,hy,hei⟩ := hfull i K hK x
    exact ⟨y,hy.1,hei,hy.2⟩
  have htop : H = ⊤ := p655_subgroup_eq_top_of_pairwise_full (fun _ : ι => S) H hproj hpair
  refine (Group.rank_le (S := A) htop).trans (Finset.card_image_le.trans_eq ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,hG]
  change k*2*Group.rank S = 2*Group.rank S*k
  ac_rfl

end Erdos1162
end M655

section M674
open Equiv Pointwise

namespace Erdos1162

def labelledAffineStructure (v : Fin 4 → ZMod 2) : Finset (Finset (Fin 8)) :=
  (List.lookup v [
    (![1, 0, 0, 0], {{0, 1, 2, 3}, {0, 1, 4, 5}, {0, 1, 6, 7}, {0, 2, 4, 6}, {0, 2, 5, 7},
      {0, 3, 4, 7}, {0, 3, 5, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 3, 4, 6},
      {1, 3, 5, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}),
    (![0, 1, 0, 0], {{0, 1, 2, 3}, {0, 1, 4, 6}, {0, 1, 5, 7}, {0, 2, 4, 7}, {0, 2, 5, 6},
      {0, 3, 4, 5}, {0, 3, 6, 7}, {1, 2, 4, 5}, {1, 2, 6, 7}, {1, 3, 4, 7},
      {1, 3, 5, 6}, {2, 3, 4, 6}, {2, 3, 5, 7}, {4, 5, 6, 7}}),
    (![1, 1, 0, 0], {{0, 1, 2, 3}, {0, 1, 4, 7}, {0, 1, 5, 6}, {0, 2, 4, 5}, {0, 2, 6, 7},
      {0, 3, 4, 6}, {0, 3, 5, 7}, {1, 2, 4, 6}, {1, 2, 5, 7}, {1, 3, 4, 5},
      {1, 3, 6, 7}, {2, 3, 4, 7}, {2, 3, 5, 6}, {4, 5, 6, 7}}),
    (![0, 0, 1, 0], {{0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 6, 7}, {0, 2, 3, 7}, {0, 2, 5, 6},
      {0, 3, 4, 6}, {0, 4, 5, 7}, {1, 2, 3, 6}, {1, 2, 5, 7}, {1, 3, 4, 7},
      {1, 4, 5, 6}, {2, 3, 4, 5}, {2, 4, 6, 7}, {3, 5, 6, 7}}),
    (![1, 0, 1, 0], {{0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 6, 7}, {0, 2, 3, 6}, {0, 2, 4, 7},
      {0, 3, 5, 7}, {0, 4, 5, 6}, {1, 2, 3, 7}, {1, 2, 4, 6}, {1, 3, 5, 6},
      {1, 4, 5, 7}, {2, 3, 4, 5}, {2, 5, 6, 7}, {3, 4, 6, 7}}),
    (![0, 1, 1, 0], {{0, 1, 2, 7}, {0, 1, 3, 6}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 5, 6},
      {0, 3, 5, 7}, {0, 4, 6, 7}, {1, 2, 3, 5}, {1, 2, 4, 6}, {1, 3, 4, 7},
      {1, 5, 6, 7}, {2, 3, 6, 7}, {2, 4, 5, 7}, {3, 4, 5, 6}}),
    (![1, 1, 1, 0], {{0, 1, 2, 6}, {0, 1, 3, 7}, {0, 1, 4, 5}, {0, 2, 3, 5}, {0, 2, 4, 7},
      {0, 3, 4, 6}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 5, 7}, {1, 3, 5, 6},
      {1, 4, 6, 7}, {2, 3, 6, 7}, {2, 4, 5, 6}, {3, 4, 5, 7}}),
    (![0, 0, 0, 1], {{0, 1, 2, 4}, {0, 1, 3, 6}, {0, 1, 5, 7}, {0, 2, 3, 5}, {0, 2, 6, 7},
      {0, 3, 4, 7}, {0, 4, 5, 6}, {1, 2, 3, 7}, {1, 2, 5, 6}, {1, 3, 4, 5},
      {1, 4, 6, 7}, {2, 3, 4, 6}, {2, 4, 5, 7}, {3, 5, 6, 7}}),
    (![1, 0, 0, 1], {{0, 1, 2, 7}, {0, 1, 3, 5}, {0, 1, 4, 6}, {0, 2, 3, 6}, {0, 2, 4, 5},
      {0, 3, 4, 7}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 5, 6}, {1, 3, 6, 7},
      {1, 4, 5, 7}, {2, 3, 5, 7}, {2, 4, 6, 7}, {3, 4, 5, 6}}),
    (![0, 1, 0, 1], {{0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 5, 7}, {0, 2, 3, 7}, {0, 2, 4, 5},
      {0, 3, 5, 6}, {0, 4, 6, 7}, {1, 2, 3, 5}, {1, 2, 4, 7}, {1, 3, 6, 7},
      {1, 4, 5, 6}, {2, 3, 4, 6}, {2, 5, 6, 7}, {3, 4, 5, 7}}),
    (![1, 1, 0, 1], {{0, 1, 2, 5}, {0, 1, 3, 7}, {0, 1, 4, 6}, {0, 2, 3, 4}, {0, 2, 6, 7},
      {0, 3, 5, 6}, {0, 4, 5, 7}, {1, 2, 3, 6}, {1, 2, 4, 7}, {1, 3, 4, 5},
      {1, 5, 6, 7}, {2, 3, 5, 7}, {2, 4, 5, 6}, {3, 4, 6, 7}}),
    (![0, 0, 1, 1], {{0, 1, 2, 4}, {0, 1, 3, 7}, {0, 1, 5, 6}, {0, 2, 3, 6}, {0, 2, 5, 7},
      {0, 3, 4, 5}, {0, 4, 6, 7}, {1, 2, 3, 5}, {1, 2, 6, 7}, {1, 3, 4, 6},
      {1, 4, 5, 7}, {2, 3, 4, 7}, {2, 4, 5, 6}, {3, 5, 6, 7}}),
    (![1, 0, 1, 1], {{0, 1, 2, 6}, {0, 1, 3, 5}, {0, 1, 4, 7}, {0, 2, 3, 4}, {0, 2, 5, 7},
      {0, 3, 6, 7}, {0, 4, 5, 6}, {1, 2, 3, 7}, {1, 2, 4, 5}, {1, 3, 4, 6},
      {1, 5, 6, 7}, {2, 3, 5, 6}, {2, 4, 6, 7}, {3, 4, 5, 7}}),
    (![0, 1, 1, 1], {{0, 1, 2, 5}, {0, 1, 3, 6}, {0, 1, 4, 7}, {0, 2, 3, 7}, {0, 2, 4, 6},
      {0, 3, 4, 5}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 6, 7}, {1, 3, 5, 7},
      {1, 4, 5, 6}, {2, 3, 5, 6}, {2, 4, 5, 7}, {3, 4, 6, 7}}),
    (![1, 1, 1, 1], {{0, 1, 2, 7}, {0, 1, 3, 4}, {0, 1, 5, 6}, {0, 2, 3, 5}, {0, 2, 4, 6},
      {0, 3, 6, 7}, {0, 4, 5, 7}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 3, 5, 7},
      {1, 4, 6, 7}, {2, 3, 4, 7}, {2, 5, 6, 7}, {3, 4, 5, 6}})
  ]).getD ∅

theorem labelledAffineStructure_injective : Function.Injective labelledAffineStructure := by
  have h : ∀ v w : Fin 4 → ZMod 2,
      labelledAffineStructure v = labelledAffineStructure w → v = w := by
    decide +kernel
  exact fun v w => h v w

theorem exists_linearEquiv_swap_mul_finRotate_smul_labelledAffineStructure :
    ∃ L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ v,
      (swap 0 1 * finRotate 8) • labelledAffineStructure v = labelledAffineStructure (L v) := by
  refine ⟨LinearEquiv.ofLinearMap
    (Matrix.toLin' !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 1, 1; 0, 1, 1, 0])
    (Matrix.toLin' !![1, 0, 1, 0; 0, 1, 1, 0; 0, 1, 1, 1; 1, 0, 0, 1]) ?_ ?_, ?_⟩
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · simp only [LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply]
    decide +kernel

theorem exists_linearEquiv_finRotate_mul_swap_smul_labelledAffineStructure :
    ∃ L : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ v,
      (finRotate 8 * swap 0 1) • labelledAffineStructure v = labelledAffineStructure (L v) := by
  refine ⟨LinearEquiv.ofLinearMap
    (Matrix.toLin' !![1, 1, 0, 0; 0, 1, 1, 1; 0, 1, 1, 0; 1, 0, 0, 1])
    (Matrix.toLin' !![0, 1, 1, 1; 1, 1, 1, 1; 1, 1, 0, 1; 0, 1, 1, 0]) ?_ ?_, ?_⟩
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one]
    congr 1
    decide
  · simp only [LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply]
    decide +kernel

theorem exists_swap_mul_finRotate_smul_labelledAffineStructure_ne :
    ∃ v, (swap 0 1 * finRotate 8) • labelledAffineStructure v ≠ labelledAffineStructure v := by
  decide +kernel

end Erdos1162
end M674

section M686
namespace Erdos1162

theorem card_fixed_image_kernel_le {G Q ι : Type*} [Group G] [Group Q] [Finite G]
    [Finite ι] (f : G →* Q) (U : Subgroup Q) (N : Subgroup G)
    [(N.comap f.ker.subtype).Normal] (b : ι → Q)
    (hb : Subgroup.closure (Set.range b) = U) :
    Nat.card {J : Subgroup G // J.map f = U ∧ J ⊓ f.ker = N} ≤
      Nat.card (f.ker ⧸ N.comap f.ker.subtype) ^ Nat.card ι := by
  classical
  let F := {J : Subgroup G // J.map f = U ∧ J ⊓ f.ker = N}
  by_cases hF : Nonempty F
  · let J₀ : F := Classical.choice hF
    have hex (J : F) (i : ι) : ∃ a ∈ J.1, f a = b i := by
      have hmem : b i ∈ U := hb ▸ Subgroup.subset_closure ⟨i, rfl⟩
      rw [← J.2.1] at hmem
      exact hmem
    let a (J : F) (i : ι) : G := Classical.choose (hex J i)
    have ha (J : F) (i : ι) : a J i ∈ J.1 ∧ f (a J i) = b i :=
      Classical.choose_spec (hex J i)
    let d (J : F) (i : ι) : f.ker := ⟨a J i / a J₀ i, by
      simp [MonoidHom.mem_ker, (ha J i).2, (ha J₀ i).2]⟩
    let encode (J : F) (i : ι) : f.ker ⧸ N.comap f.ker.subtype :=
      QuotientGroup.mk' (N.comap f.ker.subtype) (d J i)
    have hle {J H : F} (he : encode J = encode H) : J.1 ≤ H.1 := by
      have hN (K : F) : N ≤ K.1 := K.2.2.symm.le.trans inf_le_left
      have hgen (i : ι) : a J i ∈ H.1 := by
        have hcoset : d J i / d H i ∈ N.comap f.ker.subtype :=
          QuotientGroup.eq_iff_div_mem.mp (congrFun he i)
        change (a J i / a J₀ i) / (a H i / a J₀ i) ∈ N at hcoset
        have hdiv : a J i / a H i ∈ N := by
          rwa [div_div_div_cancel_right] at hcoset
        have hmul := H.1.mul_mem (hN H hdiv) (ha H i).1
        simpa using hmul
      let L := Subgroup.closure (Set.range (a J))
      have hL (K : Subgroup G) (h : ∀ i, a J i ∈ K) : L ≤ K :=
        (Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr h)
      have hLJ := hL J.1 fun i => (ha J i).1
      have hLH := hL H.1 hgen
      have hmap : L.map f = U := by
        change (Subgroup.closure (Set.range (a J))).map f = U
        have hrange : f '' Set.range (a J) = Set.range b := by
          ext z
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, (ha J i).2.symm⟩
          · rintro ⟨i, rfl⟩
            exact ⟨a J i, ⟨i, rfl⟩, (ha J i).2⟩
        rw [MonoidHom.map_closure, hrange, hb]
      intro x hx
      have hfx : f x ∈ L.map f := hmap.symm ▸ J.2.1 ▸ Subgroup.mem_map_of_mem f hx
      obtain ⟨y, hy, hyx⟩ := hfx
      have hdiff : x / y ∈ J.1 ⊓ f.ker := ⟨J.1.div_mem hx (hLJ hy), by
        simp [hyx]⟩
      rw [J.2.2] at hdiff
      simpa using H.1.mul_mem (hN H hdiff) (hLH hy)
    have hinj : Function.Injective encode := fun _ _ h =>
      Subtype.ext (le_antisymm (hle h) (hle h.symm))
    exact (Nat.card_le_card_of_injective encode hinj).trans_eq Nat.card_fun
  · let : IsEmpty F := not_nonempty_iff.mp hF
    change Nat.card F ≤ _
    simp

end Erdos1162
end M686

section M698
namespace Erdos1162

theorem ker_eq_pullback_polar_ker {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (q : QuadraticForm K W) (hq : q.polarBilin.Nondegenerate)
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    LinearMap.ker f = LinearMap.ker (q.comp f).polarBilin := by
  apply Submodule.ext
  intro x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    apply LinearMap.ext
    intro y
    simp [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply, hx]
  · intro hx
    apply hq.1 (f x)
    intro z
    obtain ⟨y, rfl⟩ := hf z
    have hy := DFunLike.congr_fun hx y
    simpa only [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply,
      LinearMap.zero_apply] using hy

theorem card_surjective_linear_quadratic_pullback_le (k d : ℕ)
    (q : QuadraticForm (ZMod 2) (Fin d → ZMod 2))
    (hq : q.polarBilin.Nondegenerate)
    (r : QuadraticForm (ZMod 2) (Fin k → ZMod 2)) :
    Nat.card {f : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
      Function.Surjective f ∧ q.comp f = r} ≤ 2 ^ (d * d) := by
  classical
  let F := {f : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
    Function.Surjective f ∧ q.comp f = r}
  change Nat.card F ≤ _
  by_cases h : Nonempty F
  · let f₀ := Classical.choice h
    have hker (f : F) : LinearMap.ker f.val = LinearMap.ker r.polarBilin := by
      rw [ker_eq_pullback_polar_ker q hq f.val f.property.1, f.property.2]
    let encode (f : F) :
        {g : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
          LinearMap.ker f₀.val ≤ LinearMap.ker g} :=
      ⟨f.val, le_of_eq ((hker f₀).trans (hker f).symm)⟩
    let lift :
        {g : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) //
          LinearMap.ker f₀.val ≤ LinearMap.ker g} ≃
        ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) :=
      f₀.val.liftOfSurjective f₀.property.1
    have hinj : Function.Injective (fun f : F => lift (encode f)) := by
      intro f g hfg
      exact Subtype.ext (congrArg (fun H => H.val) (lift.injective hfg))
    let mat : ((Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) ≃ₗ[ZMod 2]
        Matrix (Fin d) (Fin d) (ZMod 2) := LinearMap.toMatrix'
    calc
      Nat.card F ≤ Nat.card (Matrix (Fin d) (Fin d) (ZMod 2)) :=
        Nat.card_le_card_of_injective (fun f : F => mat (lift (encode f)))
          (mat.injective.comp hinj)
      _ = 2 ^ (d * d) := by
        change Nat.card (Fin d → Fin d → ZMod 2) = _
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul]
  · let : IsEmpty F := ⟨fun f => h ⟨f⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end Erdos1162
end M698

section M699
namespace Erdos1162

theorem binary_bit_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

noncomputable def binaryFlipEquiv {G : Type*} [Group G] (g : G)
    (hc : Nat.card G = 2) (hne : g ≠ 1) (hsq : g^2 = 1) : Multiplicative (ZMod 2) ≃* G := by
  let f : Multiplicative (ZMod 2) →* G :=
    { toFun := fun a => g^a.toAdd.val
      map_one' := by change g^(0:ℕ) = 1; exact pow_zero g
      map_mul' := by
        intro a b
        change g^(a.toAdd+b.toAdd).val = g^a.toAdd.val * g^b.toAdd.val
        generalize a.toAdd = x, b.toAdd = y
        rcases binary_bit_eq_zero_or_one x with rfl | rfl <;> rcases binary_bit_eq_zero_or_one y with rfl | rfl <;>
          simp only [zero_add, add_zero, show (1 : ZMod 2)+1 = 0 by decide,
            show (0:ZMod 2).val=0 by decide, show (1:ZMod 2).val=1 by decide,
            pow_zero, pow_one, one_mul, mul_one, ← pow_two, hsq, one_pow] }
  have hzero : f (Multiplicative.ofAdd 0) = 1 := pow_zero g
  have hone : f (Multiplicative.ofAdd 1) = g := pow_one g
  apply MulEquiv.ofBijective f
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
    rcases binary_bit_eq_zero_or_one x with rfl | rfl <;> rcases binary_bit_eq_zero_or_one y with rfl | rfl
    · rfl
    · exact (hne ((hzero.symm.trans h).trans hone).symm).elim
    · exact (hne ((hone.symm.trans h).trans hzero)).elim
    · rfl
  · obtain ⟨x, _, hx⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hc
    intro y
    by_cases hy : y = 1
    · exact ⟨Multiplicative.ofAdd 0, hzero.trans hy.symm⟩
    · exact ⟨Multiplicative.ofAdd 1, hone.trans ((hx g hne).trans (hx y hy).symm)⟩

@[simp] theorem binaryFlipEquiv_apply {G : Type*} [Group G] (g : G)
    (hc : Nat.card G = 2) (hne : g ≠ 1) (hsq : g^2 = 1) (a : Multiplicative (ZMod 2)) :
    binaryFlipEquiv g hc hne hsq a = g^a.toAdd.val := rfl

end Erdos1162
end M699

section M704
namespace Erdos1162

theorem card_subgroups_fixing_point {n : ℕ} (i : Fin (n + 1)) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin (n + 1))) // ∀ g ∈ H, g i = i} =
      Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  let f := (Equiv.Perm.ofSubtype : Equiv.Perm {j : Fin (n+1) // j ≠ i} →* Equiv.Perm (Fin (n+1)))
  have hfix (H : Subgroup (Equiv.Perm (Fin (n+1)))) :
      (∀ g ∈ H, g i = i) ↔ H ≤ f.range := by
    constructor
    · intro h g hg
      apply Equiv.Perm.mem_range_ofSubtype_iff.mpr
      rintro j hj rfl
      exact Equiv.Perm.mem_support.mp hj (h g hg)
    · intro h g hg
      by_contra hn
      exact Equiv.Perm.mem_range_ofSubtype_iff.mp (h hg) (Equiv.Perm.mem_support.mpr hn) rfl
  let e := MonoidHom.ofInjective (f := f) Equiv.Perm.ofSubtype_injective
  exact Nat.card_congr <| (Equiv.subtypeEquivRight hfix).trans
    ((Subgroup.MapSubtype.orderIso f.range).symm.toEquiv.trans <|
      (e.symm.mapSubgroup.toEquiv.trans (finSuccAboveEquiv i).symm.permCongrHom.mapSubgroup.toEquiv))

theorem card_subgroups_with_fixed_point_le (n : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin (n+1))) // ∃ i, ∀ g ∈ H, g i = i} ≤
      (n+1) * Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  let H := Subgroup (Equiv.Perm (Fin (n+1)))
  let F (i : Fin (n+1)) (K : H) := ∀ g ∈ K, g i = i
  let mark (K : {K : H // ∃ i, F i K}) : Σ i, {K : H // F i K} :=
    ⟨K.property.choose, K.val, K.property.choose_spec⟩
  have hinj : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ i, {K : H // F i K} => x.2.val) h)
  have h := Nat.card_le_card_of_injective mark hinj
  simpa only [Nat.card_sigma, F, H, card_subgroups_fixing_point, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using h

end Erdos1162
end M704

section M709
namespace Erdos1162

section Coordinates

variable {t : ℕ} {V B : Type*} [Group V]

private def packetRestrict (S : Finset (Fin t)) (W : Subgroup (Fin t → V)) :
    W →* (S → V) where
  toFun x i := x.val i.val
  map_one' := rfl
  map_mul' _ _ := rfl

def PacketInvariant (a : B → Fin t → MulAut V) (W : Subgroup (Fin t → V)) : Prop :=
  ∀ b x, x ∈ W → (fun i => a b i (x i)) ∈ W

private theorem packet_pivots (a : B → Fin t → MulAut V)
    (ha : ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ b, a b i x = y)
    (W : Subgroup (Fin t → V)) (hW : PacketInvariant a W) :
    ∃ S : Finset (Fin t), Function.Bijective (packetRestrict S W) := by
  classical
  let good := Finset.univ.filter (fun S : Finset (Fin t) => Function.Surjective (packetRestrict S W))
  have he : ∅ ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨1, funext fun i => by
    exact (Finset.notMem_empty i.val i.property).elim⟩⟩
  obtain ⟨S,hS,hmax⟩ := good.exists_max_image Finset.card ⟨_,he⟩
  have hs := (Finset.mem_filter.mp hS).2
  refine ⟨S, (injective_iff_map_eq_one _).mpr ?_, hs⟩
  intro x hx
  by_contra hne
  obtain ⟨j,hj⟩ : ∃ j, x.val j ≠ 1 := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  have hxS (i : S) : x.val i.val = 1 := congrFun hx i
  have hjS : j ∉ S := fun h => hj (hxS ⟨j,h⟩)
  have lift (z : V) : ∃ k : W, k.val j = z ∧ ∀ i : S, k.val i.val = 1 := by
    by_cases hz : z = 1
    · exact ⟨1,hz.symm,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := ha j _ z hj hz
    exact ⟨⟨_,hW b x.val x.property⟩, hb, fun i => by
      change a b i.val (x.val i.val) = 1
      rw [hxS i, map_one]⟩
  have hsur : Function.Surjective (packetRestrict (insert j S) W) := by
    intro y
    obtain ⟨u,hu⟩ := hs (fun i => y ⟨i.val,Finset.mem_insert_of_mem i.property⟩)
    obtain ⟨k,hkj,hk⟩ := lift ((u.val j)⁻¹ * y ⟨j,Finset.mem_insert_self j S⟩)
    refine ⟨u*k, funext fun i => ?_⟩
    change u.val i.val * k.val i.val = y i
    rcases i with ⟨i,hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [hkj]
    · rw [hk ⟨i,hi⟩, mul_one]
      exact congrFun hu ⟨i,hi⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsur⟩)
  rw [Finset.card_insert_of_notMem hjS] at this
  omega

private theorem packet_pivot_rows_determine (a : B → Fin t → MulAut V)
    (ha : ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ b, a b i x = y)
    {v : V} (hv : v ≠ 1) (S : Finset (Fin t)) (W U : Subgroup (Fin t → V))
    (hW : PacketInvariant a W) (hU : PacketInvariant a U)
    (hinj : Function.Injective (packetRestrict S W)) (rows : S → Fin t → V)
    (hw : ∀ i, rows i ∈ W) (hu : ∀ i, rows i ∈ U)
    (hr : ∀ i j : S, rows i j.val = Pi.mulSingle (M := fun _ => V) i v j) : W ≤ U := by
  classical
  let T := W ⊓ U
  let f := packetRestrict S T
  have htop : f.range = ⊤ := by
    apply top_unique
    have he : (⊤ : Subgroup (S → V)) = Subgroup.pi Set.univ (fun _ => ⊤) := (Subgroup.pi_top _).symm
    rw [he, Subgroup.pi_le_iff]
    intro i z hz
    obtain ⟨x,_,rfl⟩ := hz
    by_cases hx : x = 1
    · subst x
      simp
    obtain ⟨b,hb⟩ := ha i.val v x hv hx
    refine ⟨⟨_,hW b _ (hw i),hU b _ (hu i)⟩,funext fun j => ?_⟩
    change a b j.val (rows i j.val) = Pi.mulSingle (M := fun _ => V) i x j
    rw [hr]
    by_cases hij : j = i
    · subst j
      simpa using hb
    · simp [Pi.mulSingle_eq_of_ne hij]
  intro x hx
  obtain ⟨y,hy⟩ := MonoidHom.range_eq_top.mp htop (packetRestrict S W ⟨x,hx⟩)
  have he := hinj (a₁ := ⟨y.val,y.property.1⟩) (a₂ := ⟨x,hx⟩) hy
  have heq : y.val = x := congrArg Subtype.val he
  exact heq ▸ y.property.2

theorem card_packet_invariant_le [Finite V] [Nontrivial V] (a : B → Fin t → MulAut V)
    (ha : ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ b, a b i x = y) :
    Nat.card {W : Subgroup (Fin t → V) // PacketInvariant a W} ≤
      2^t * (Nat.card V)^(t^2/4) := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (1 : V)
  let X := {W : Subgroup (Fin t → V) // PacketInvariant a W}
  let S (W : X) := (packet_pivots a ha W.val W.property).choose
  have bij (W : X) := (packet_pivots a ha W.val W.property).choose_spec
  let row (W : X) (i : S W) := ((bij W).2 (Pi.mulSingle (M := fun _ => V) i v)).choose
  have hr (W : X) (i j : S W) : (row W i).val j.val = Pi.mulSingle (M := fun _ => V) i v j :=
    congrFun (((bij W).2 (Pi.mulSingle (M := fun _ => V) i v)).choose_spec) j
  let Code := (I : Finset (Fin t)) × (I → ↥Iᶜ → V)
  let enc (W : X) : Code := ⟨S W, fun i j => (row W i).val j.val⟩
  have hi : Function.Injective enc := by
    intro W U he
    have decode (W : X) (I : Finset (Fin t)) (data : I → ↥Iᶜ → V) (e : enc W = ⟨I,data⟩) :
        ∃ rows : I → Fin t → V, (∀ i, rows i ∈ W.val) ∧ Function.Injective (packetRestrict I W.val) ∧
          (∀ i j : I, rows i j.val = Pi.mulSingle (M := fun _ => V) i v j) ∧ ∀ i (j : ↥Iᶜ), rows i j.val = data i j := by
      obtain rfl : S W = I := congrArg Sigma.fst e
      exact ⟨fun i => (row W i).val,fun i => (row W i).property,(bij W).1,hr W,
        fun i j => congrFun (congrFun (Sigma.mk.inj_iff.mp e).2.eq i) j⟩
    obtain ⟨r,hwr,hwj,hri,hro⟩ := decode W _ _ he
    have eqr (i : S U) : r i = (row U i).val := by
      funext j
      by_cases hj : j ∈ S U
      · exact (hri i ⟨j,hj⟩).trans (hr U i ⟨j,hj⟩).symm
      · exact hro i ⟨j,Finset.mem_compl.mpr hj⟩
    have hur (i : S U) : r i ∈ U.val := (eqr i) ▸ (row U i).property
    exact Subtype.ext (le_antisymm
      (packet_pivot_rows_determine a ha hv _ _ _ W.property U.property hwj r hwr hur hri)
      (packet_pivot_rows_determine a ha hv _ _ _ U.property W.property (bij U).1 r hur hwr hri))
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [show Nat.card Code = ∑ I : Finset (Fin t), Nat.card (I → ↥Iᶜ → V) from Nat.card_sigma]
  calc
    _ ≤ ∑ _I : Finset (Fin t), (Nat.card V)^(t^2/4) := by
      apply Finset.sum_le_sum
      intro I _
      simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥I), Nat.card_eq_fintype_card (α := ↥Iᶜ),
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ← pow_mul]
      apply Nat.pow_le_pow_right Nat.card_pos
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      have hle : I.card ≤ t := by simpa using I.card_le_univ
      simpa only [Nat.add_sub_of_le hle, mul_assoc, mul_left_comm, mul_comm] using
        four_mul_le_sq_add I.card (t-I.card)
    _ = _ := by simp

end Coordinates

end Erdos1162
end M709

section M720
open Filter
open scoped BigOperators

namespace Erdos1162

theorem odd_forward_row_of_even_predecessor
    (a e q : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (p : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hcmp : ∀ᶠ n : ℕ in atTop, Odd n →
      q n ≤ D*((n+1:ℕ):ℝ)^p*e (n-1))
    (heven : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      e n ≤ C/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range (n+1), a m)) :
    ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      q n ≤ K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, a m) := by
  intro k
  obtain ⟨C,hC,h⟩ := heven (p+k)
  let t : ℝ := (2:ℝ)^(p+k)
  refine ⟨D*C*t,by positivity,?_⟩
  filter_upwards [hcmp,(tendsto_sub_atTop_nat 1).eventually h,eventually_ge_atTop 1]
    with n hn hm hn₁ ho
  have hne : n-1+1 = n := by omega
  have hpar : Even (n-1) := by
    obtain ⟨r,hr⟩ := ho
    exact ⟨r,by omega⟩
  specialize hm hpar
  rw [hne] at hm
  let B : ℝ := (n:ℝ)+1
  let S : ℝ := 1+∑ m ∈ Finset.range n, a m
  have hS : 0 ≤ S := add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => ha m)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : B^(p+k) ≤ t*(n:ℝ)^(p+k) := by
    have hb : B ≤ 2*(n:ℝ) := by
      dsimp [B]
      have hnR' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
      linarith
    exact (pow_le_pow_left₀ hB.le hb _).trans_eq (mul_pow ..)
  have hratio : B^p/(n:ℝ)^(p+k) ≤ t/B^k := by
    apply (div_le_div_iff₀ (pow_pos hnR _) (pow_pos hB _)).mpr
    simpa only [← pow_add] using hpow
  have hq := hn ho
  push_cast at hq
  change q n ≤ D*B^p*e (n-1) at hq
  calc
    q n ≤ D*B^p*e (n-1) := hq
    _ ≤ D*B^p*(C/(n:ℝ)^(p+k)*S) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (D*C)*(B^p/(n:ℝ)^(p+k))*S := by ring
    _ ≤ (D*C)*(t/B^k)*S := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hS
    _ = (D*C*t)/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, a m) := by
      rw [Nat.cast_add,Nat.cast_one]
      change _ = (D*C*t)/B^k*S
      ring

end Erdos1162
end M720

noncomputable section M773
open Equiv
open scoped BigOperators

namespace Erdos1162.BinaryColouringWeight

abbrev Bit := Multiplicative (ZMod 2)

abbrev Fixed {X : Type*} (p : X → X) :=
  {c : X → Bool // ∀ x, c (p x) = c x}

def mass {G X : Type*} (ρ : G → Perm X) : ℕ :=
  Nat.card (Σ g : G, Fixed (ρ g))

theorem mass_eq_sum {G X : Type*} [Fintype G] [Finite X] (ρ : G → Perm X) :
    mass ρ = ∑ g : G, Nat.card (Fixed (ρ g)) :=
  Nat.card_sigma

private def other : Bit := Multiplicative.ofAdd (1 : ZMod 2)

private theorem bit_cases : ∀ b : Bit, b = 1 ∨ b = other := by decide +kernel

private theorem other_ne_one : other ≠ 1 := by decide +kernel

private theorem other_mul_other : other * other = 1 := by decide +kernel

private def twoValues (D : Type*) : (Bit → D) ≃ D × D where
  toFun a := (a 1, a other)
  invFun ab b := if b = 1 then ab.1 else ab.2
  left_inv a := by
    funext b
    rcases bit_cases b with rfl | rfl
    · simp
    · simp [other_ne_one]
  right_inv ab := by simp [other_ne_one]

variable {D X : Type*} [Group D] [MulAction D X]

private def preserveColourings (a : Bit → D) :
    Fixed (RegularWreathProduct.toPerm D Bit X (⟨a, 1⟩ : D ≀ᵣ Bit)) ≃
      Fixed (fun x : X => a 1 • x) × Fixed (fun x : X => a other • x) where
  toFun c := (⟨fun x => c.val (x, 1), fun x => by
    have h := c.property (x, 1)
    simpa only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      RegularWreathProduct.smul_def, one_mul] using h⟩,
    ⟨fun x => c.val (x, other), fun x => by
    have h := c.property (x, other)
    simpa only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      RegularWreathProduct.smul_def, one_mul] using h⟩)
  invFun cs := ⟨fun x => if x.2 = 1 then cs.1.val x.1 else cs.2.val x.1, fun x => by
    rcases x with ⟨x, b⟩
    change (if (1 : Bit) * b = 1 then cs.1.val (a (1 * b) • x) else
      cs.2.val (a (1 * b) • x)) = if b = 1 then cs.1.val x else cs.2.val x
    rcases bit_cases b with rfl | rfl
    · simpa only [one_mul, ite_eq_left (show (1 : Bit) = 1 from rfl), ite_true] using cs.1.property x
    · simpa only [one_mul, ite_eq_right other_ne_one] using cs.2.property x⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with ⟨x, b⟩
    rcases bit_cases b with rfl | rfl
    · rfl
    · change (if other = (1 : Bit) then c.val (x, 1) else c.val (x, other)) = c.val (x, other)
      rw [ite_eq_right other_ne_one]
  right_inv cs := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · rfl
    · change (if other = (1 : Bit) then cs.1.val x else cs.2.val x) = cs.2.val x
      rw [ite_eq_right other_ne_one]

private def swapColourings (a : Bit → D) :
    Fixed (RegularWreathProduct.toPerm D Bit X (⟨a, other⟩ : D ≀ᵣ Bit)) ≃
      Fixed (fun x : X => (a 1 * a other) • x) where
  toFun c := ⟨fun x => c.val (x, 1), fun x => by
    have h1 := c.property (x, 1)
    have h2 := c.property (a other • x, other)
    simp only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply, RegularWreathProduct.smul_def,
      mul_one, other_mul_other] at h1 h2
    simpa only [mul_smul] using h2.trans h1⟩
  invFun c := ⟨fun x => if x.2 = 1 then c.val x.1 else c.val (a 1 • x.1), fun x => by
    rcases x with ⟨x, b⟩
    change (if other * b = 1 then c.val (a (other * b) • x) else
      c.val (a 1 • (a (other * b) • x))) = if b = 1 then c.val x else c.val (a 1 • x)
    rcases bit_cases b with rfl | rfl
    · simpa only [mul_one, ite_eq_right other_ne_one, ite_eq_left (show (1 : Bit) = 1 from rfl), ite_true, mul_smul] using c.property x
    · simp only [other_mul_other, ite_true, ite_eq_right other_ne_one]⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with ⟨x, b⟩
    rcases bit_cases b with rfl | rfl
    · rfl
    · have h := c.property (x, other)
      change (if other = (1 : Bit) then c.val (x, 1) else c.val (a 1 • x, 1)) = c.val (x, other)
      rw [ite_eq_right other_ne_one]
      simpa only [RegularWreathProduct.toPerm, MulAction.toPermHom_apply, MulAction.toPerm_apply,
        RegularWreathProduct.smul_def, other_mul_other] using h
  right_inv c := by
    apply Subtype.ext
    funext x
    rfl

private theorem sum_bit (f : Bit → ℕ) [Fintype Bit] :
    (∑ b, f b) = f 1 + f other := by
  classical
  have ht : (Finset.univ : Finset Bit) = {1, other} := by
    ext b
    rcases bit_cases b with rfl | rfl <;> simp
  rw [ht, Finset.sum_insert (by simpa only [Finset.mem_singleton] using other_ne_one.symm),
    Finset.sum_singleton]

theorem wreath_mass [Finite D] [Finite X] :
    mass (RegularWreathProduct.toPerm D Bit X) =
      mass (MulAction.toPermHom D X)^2 + Nat.card D * mass (MulAction.toPermHom D X) := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let : Fintype Bit := Fintype.ofFinite Bit
  let : Fintype (D ≀ᵣ Bit) := Fintype.ofFinite (D ≀ᵣ Bit)
  let w (d : D) := Nat.card (Fixed (fun x : X => d • x))
  let wW (g : D ≀ᵣ Bit) := Nat.card (Fixed (RegularWreathProduct.toPerm D Bit X g))
  have hbase : mass (MulAction.toPermHom D X) = ∑ d : D, w d := mass_eq_sum _
  have hhalf (a : Bit → D) :
      (∑ b : Bit, wW ⟨a, b⟩) = w (a 1) * w (a other) + w (a 1 * a other) := by
    rw [sum_bit]
    congr 1
    · rw [show wW ⟨a, 1⟩ = Nat.card (Fixed (fun x : X => a 1 • x) ×
          Fixed (fun x : X => a other • x)) from Nat.card_congr (preserveColourings a)]
      exact Nat.card_prod _ _
    · exact Nat.card_congr (swapColourings a)
  have hright (a : D) : (∑ b : D, w (a * b)) = ∑ b : D, w b :=
    Equiv.sum_comp (Equiv.mulLeft a) w
  calc
    _ = ∑ g : D ≀ᵣ Bit, wW g := mass_eq_sum _
    _ = ∑ ab : (Bit → D) × Bit, wW ⟨ab.1, ab.2⟩ :=
      Fintype.sum_equiv (RegularWreathProduct.equivProd D Bit) _ _ fun _ => rfl
    _ = ∑ a : Bit → D, (w (a 1) * w (a other) + w (a 1 * a other)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => hhalf a
    _ = ∑ ab : D × D, (w ab.1 * w ab.2 + w (ab.1 * ab.2)) :=
      Fintype.sum_equiv (twoValues D) _ _ fun _ => rfl
    _ = _ := by
      rw [hbase, Nat.card_eq_fintype_card, Fintype.sum_prod_type]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hright]
      rw [← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Nat.nsmul_eq_mul, pow_two]

theorem mass_arithmetic_step {a g m : ℕ} (ha : 3 * a ≤ 2 * 3^m) (hg : 3 * g ≤ 3^m) :
    3 * (a^2 + g*a) ≤ 2 * 3^(2*m) := by
  have hs : a + g ≤ 3^m := by omega
  calc
    _ = (3*a) * (a+g) := by ring
    _ ≤ (2*3^m) * 3^m := Nat.mul_le_mul ha hs
    _ = _ := by rw [show 2*m = m+m by omega, pow_add]; ring

end Erdos1162.BinaryColouringWeight
end M773

section M778
namespace Erdos1162

variable {G : Type*} [Group G]

private lemma card_commute_coset_le [Finite G] (K : Subgroup G) (A : G → Prop) (y : G) :
    Nat.card {p : G × G // A p.1 ∧ y⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2} ≤
      Nat.card {p : G × G // A p.1 ∧ p.2 ∈ K ∧ Commute p.1 p.2} := by

  obtain ⟨c, hc⟩ : ∃ c : G → G, ∀ g h, y⁻¹ * h ∈ K ∧ Commute g h →
      y⁻¹ * c g ∈ K ∧ Commute g (c g) :=
    ⟨fun g => Classical.epsilon fun h => y⁻¹ * h ∈ K ∧ Commute g h,
      fun g h hh => Classical.epsilon_spec (p := fun h => y⁻¹ * h ∈ K ∧ Commute g h) ⟨h, hh⟩⟩

  refine Nat.card_le_card_of_injective
    (fun p => ⟨(p.1.1, (c p.1.1)⁻¹ * p.1.2), p.2.1, ?_, ?_⟩) ?_
  · have hmem := K.mul_mem (K.inv_mem (hc _ _ p.2.2).1) p.2.2.1
    simpa [mul_assoc] using hmem
  · exact (hc _ _ p.2.2).2.inv_right.mul_right p.2.2.2
  · rintro ⟨⟨g, h⟩, hp⟩ ⟨⟨g', h'⟩, hp'⟩ he
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain rfl := mul_left_cancel he
    rfl

private lemma card_commute_swap (A B : G → Prop) :
    Nat.card {p : G × G // A p.1 ∧ B p.2 ∧ Commute p.1 p.2} =
      Nat.card {p : G × G // B p.1 ∧ A p.2 ∧ Commute p.1 p.2} :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm G G) fun _ =>
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩⟩)

private lemma card_commute_coset_coset_le [Finite G] (K : Subgroup G) (x y : G) :
    Nat.card {p : G × G // x⁻¹ * p.1 ∈ K ∧ y⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2} ≤
      Nat.card {p : K × K // Commute p.1 p.2} := by
  have hK : Nat.card {p : K × K // Commute p.1 p.2} =
      Nat.card {p : G × G // p.1 ∈ K ∧ p.2 ∈ K ∧ Commute p.1 p.2} :=
    Nat.card_congr
      { toFun := fun p => ⟨(p.1.1, p.1.2), p.1.1.2, p.1.2.2, p.2.map K.subtype⟩
        invFun := fun p => ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), Subtype.ext p.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  calc Nat.card {p : G × G // x⁻¹ * p.1 ∈ K ∧ y⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2}
      ≤ Nat.card {p : G × G // x⁻¹ * p.1 ∈ K ∧ p.2 ∈ K ∧ Commute p.1 p.2} :=
        card_commute_coset_le K (fun g => x⁻¹ * g ∈ K) y
    _ = Nat.card {p : G × G // p.1 ∈ K ∧ x⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2} :=
        card_commute_swap (fun g => x⁻¹ * g ∈ K) (· ∈ K)
    _ ≤ Nat.card {p : G × G // p.1 ∈ K ∧ p.2 ∈ K ∧ Commute p.1 p.2} :=
        card_commute_coset_le K (· ∈ K) x
    _ = Nat.card {p : K × K // Commute p.1 p.2} := hK.symm

private lemma card_commute_le_mul_quotient [Finite G] (K : Subgroup G) [K.Normal] :
    Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card {p : K × K // Commute p.1 p.2} *
        Nat.card {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} := by
  let f : {p : G × G // Commute p.1 p.2} → {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} :=
    fun p => ⟨((p.1.1 : G ⧸ K), (p.1.2 : G ⧸ K)), p.2.map (QuotientGroup.mk' K)⟩

  have hfib : ∀ q, Nat.card {p // f p = q} ≤ Nat.card {p : K × K // Commute p.1 p.2} := by
    rintro ⟨⟨a, b⟩, hq⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine le_trans ?_ (card_commute_coset_coset_le K x y)
    refine Nat.card_le_card_of_injective (fun p => ⟨p.1.1, ?_, ?_, p.1.2⟩) ?_
    · exact QuotientGroup.eq.mp (congrArg (fun q => q.1.1) p.2).symm
    · exact QuotientGroup.eq.mp (congrArg (fun q => q.1.2) p.2).symm
    · intro p p' h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
  have : Fintype {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} := Fintype.ofFinite _
  calc Nat.card {p : G × G // Commute p.1 p.2}
      = Nat.card (Σ q, {p // f p = q}) := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ q, Nat.card {p // f p = q} := Nat.card_sigma
    _ ≤ ∑ _q, Nat.card {p : K × K // Commute p.1 p.2} := Finset.sum_le_sum fun q _ => hfib q
    _ = Nat.card {p : K × K // Commute p.1 p.2} *
          Nat.card {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
          mul_comm]

theorem card_conjClasses_le_mul_card_conjClasses_quotient [Finite G] (K : Subgroup G)
    [K.Normal] :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses K) * Nat.card (ConjClasses (G ⧸ K)) := by
  have hpairs := card_commute_le_mul_quotient K
  rw [card_comm_eq_card_conjClasses_mul_card, card_comm_eq_card_conjClasses_mul_card,
    card_comm_eq_card_conjClasses_mul_card] at hpairs
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := G))
  calc Nat.card (ConjClasses G) * Nat.card G
      ≤ Nat.card (ConjClasses K) * Nat.card K *
          (Nat.card (ConjClasses (G ⧸ K)) * Nat.card (G ⧸ K)) := hpairs
    _ = Nat.card (ConjClasses K) * Nat.card (ConjClasses (G ⧸ K)) * Nat.card G := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K]
        ring

end Erdos1162
end M778

section M809
open MulAction

namespace Erdos1162

private theorem seven_dvd_card_of_pretransitive {G X : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] (hX : Nat.card X = 7) : 7 ∣ Nat.card G := by
  let : Nonempty X := (Nat.card_ne_zero.mp (hX ▸ (by decide : 7 ≠ 0))).1
  let x : X := Classical.choice inferInstance
  rw [← hX, ← index_stabilizer_of_transitive G x]
  exact (stabilizer G x).index_dvd_card

private theorem pretransitive_of_card_seven {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hG : Nat.card G = 7)
    (hX : Nat.card X = 7) : IsPretransitive G X := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Finite X := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  have hmove : ∃ x : X, g • x ≠ x := by
    by_contra! h
    exact hg (eq_of_smul_eq_smul fun x => (h x).trans (one_smul G x).symm)
  obtain ⟨x,hx⟩ := hmove
  have hd : (orbit G x).ncard ∣ 7 := by
    rw [← index_stabilizer G x, ← hG]
    exact (stabilizer G x).index_dvd_card
  have hn : 1 < (orbit G x).ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨g • x,⟨g,rfl⟩,x,mem_orbit_self x,hx⟩
  have hcard := (Nat.prime_seven.dvd_iff_eq hn.ne').mp hd
  exact (isPretransitive_iff_orbit_eq_univ (G := G) x).mpr ((Set.eq_univ_iff_ncard _).mpr
    (hcard.symm.trans hX.symm))

private theorem seven_sylow_card {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G ∣ 168) (h₇ : 7 ∣ Nat.card G) (P : Sylow 7 G) :
    Nat.card P = 7 := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hd := P.dvd_card_of_dvd_card h₇
  have h1 : k ≠ 0 := by
    intro h
    rw [hk,h,pow_zero] at hd
    exact (by decide : ¬ 7 ∣ 1) hd
  have h2 : k < 2 := by
    by_contra! h
    have hpow : 7^2 ∣ Nat.card P := hk ▸ pow_dvd_pow 7 h
    exact (by decide : ¬ (7^2 : ℕ) ∣ 168)
      (hpow.trans (P.1.card_subgroup_dvd_card.trans hG))
  have hk1 : k = 1 := by omega
  rw [hk,hk1,pow_one]

private theorem seven_sylow_index {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G ∣ 168) (h₇ : 7 ∣ Nat.card G) (P : Sylow 7 G) :
    P.index ∣ 24 := by
  have h := P.card_mul_index
  rw [seven_sylow_card hG h₇ P] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    (show 7 * P.index ∣ 7 * 24 from h ▸ hG)

private theorem seven_sylow_count {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G ∣ 168) (h₇ : 7 ∣ Nat.card G) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have hd := P.card_dvd_index.trans (seven_sylow_index hG h₇ P)
  have hc := card_sylow_modEq_one 7 G
  have hcheck : ∀ n ∈ (24 : ℕ).divisors, n % 7 = 1 → n = 1 ∨ n = 8 := by decide
  exact hcheck _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hc

private theorem pretransitive_of_nontrivial_normal_on_seven {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] (hX : Nat.card X = 7)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : IsPretransitive N X := by
  let : IsPreprimitive G X := IsPreprimitive.of_prime_card (hX ▸ Nat.prime_seven)
  have hmov : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    apply eq_bot_iff.mpr
    intro g hg
    show g = 1
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro x
    have hx : (⟨g,hg⟩ : N) • x = x :=
      mem_fixedPoints.mp (h.symm ▸ Set.mem_univ x) ⟨g,hg⟩
    exact (show g • x = x from hx).trans (one_smul G x).symm
  exact IsQuasiPreprimitive.isPretransitive_of_normal hmov

private theorem seven_dvd_card_of_normal {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] (hX : Nat.card X = 7)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : 7 ∣ Nat.card N := by
  let : IsPretransitive N X := pretransitive_of_nontrivial_normal_on_seven hX N hN
  exact seven_dvd_card_of_pretransitive (G := N) hX

private theorem natCard_ne_one {G : Type*} [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem two_sylow_card_of_fifty_six {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (hG : Nat.card G = 56) (P : Sylow 2 G) : Nat.card P = 8 := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hd : 2^3 ∣ Nat.card P :=
    P.pow_dvd_card_of_pow_dvd_card (hG ▸ (by decide : (2^3 : ℕ) ∣ 56))
  have h4 : k < 4 := by
    by_contra! h
    have hpow : 2^4 ∣ Nat.card P := hk ▸ pow_dvd_pow 2 h
    exact (by decide : ¬ (2^4 : ℕ) ∣ 56)
      (hpow.trans (hG ▸ P.1.card_subgroup_dvd_card))
  have hk3 : k = 3 := by
    rw [hk] at hd
    interval_cases k <;> norm_num at hd
    rfl
  rw [hk,hk3]
  norm_num

private theorem unique_sylow_two_of_order_fifty_six {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)] (hG : Nat.card G = 56)
    (hcount : Nat.card (Sylow 7 G) = 8) : Subsingleton (Sylow 2 G) := by
  classical
  have hcard (P : Sylow 7 G) : Nat.card P = 7 :=
    seven_sylow_card (hG ▸ (by decide : 56 ∣ 168)) (hG ▸ (by decide : 7 ∣ 56)) P
  let A := {g : G // orderOf g = 7}
  let B := {g : G // ¬ orderOf g = 7}
  have hA (P : Sylow 7 G) (x : {g : P // g ≠ 1}) : orderOf ((x.val : P) : G) = 7 := by
    have hd := orderOf_dvd_natCard x.val
    change orderOf x.val ∣ Nat.card (P : Subgroup G) at hd
    rw [hcard P] at hd
    have hx := (Nat.prime_seven.dvd_iff_eq (fun he => x.property (orderOf_eq_one_iff.mp he))).mp hd
    exact (orderOf_injective P.1.subtype P.1.subtype_injective x.val).trans hx.symm
  let f : (Σ P : Sylow 7 G, {g : P // g ≠ 1}) → A :=
    fun x => ⟨x.2.val.val, hA x.1 x.2⟩
  have hf : Function.Injective f := by
    rintro ⟨P,x⟩ ⟨Q,y⟩ h
    have hg : (x.val.val : G) = y.val.val := congrArg Subtype.val h
    have hgp : Subgroup.zpowers x.val.val ≤ (P : Subgroup G) :=
      Subgroup.zpowers_le.mpr x.val.property
    have hgq : Subgroup.zpowers x.val.val ≤ (Q : Subgroup G) :=
      Subgroup.zpowers_le.mpr (hg.symm ▸ y.val.property)
    have hc : Nat.card (Subgroup.zpowers x.val.val) = 7 :=
      (Nat.card_zpowers _).trans (hA P x)
    have he : P = Q := Sylow.ext <|
      (Subgroup.eq_of_le_of_card_ge hgp (by rw [hc,hcard P])).symm.trans
        (Subgroup.eq_of_le_of_card_ge hgq (by rw [hc,hcard Q]))
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext hg))
  let : Fintype (Sylow 7 G) := Fintype.ofFinite _
  have h48 : 48 ≤ Nat.card A := by
    have hc : Nat.card (Σ P : Sylow 7 G, {g : P // g ≠ 1}) = 48 := by
      rw [Nat.card_sigma]
      calc
        _ = ∑ _P : Sylow 7 G, (6 : ℕ) := by
          apply Finset.sum_congr rfl
          intro P _
          change Nat.card {g : (P : Subgroup G) // g ≠ 1} = 6
          rw [natCard_ne_one,hcard P]
        _ = 48 := by
          rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,hcount]
          norm_num [nsmul_eq_mul]
    exact hc ▸ Nat.card_le_card_of_injective f hf
  let : Fintype G := Fintype.ofFinite G
  have hB : Nat.card B ≤ 8 := by
    have he : Nat.card B = Nat.card G - Nat.card A := by
      simp only [A, B, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    omega
  have hSylow2 (Q : Sylow 2 G) : Nat.card Q = 8 :=
    two_sylow_card_of_fifty_six hG Q
  let j (Q : Sylow 2 G) : Q → B := fun x => ⟨x.val, fun he => by
    have hd := orderOf_dvd_natCard x
    change orderOf x ∣ Nat.card (Q : Subgroup G) at hd
    have ho : orderOf x = 7 :=
      (orderOf_injective Q.1.subtype Q.1.subtype_injective x).symm.trans he
    rw [ho,hSylow2 Q] at hd
    exact (by decide : ¬ 7 ∣ 8) hd⟩
  have hj (Q : Sylow 2 G) : Function.Injective (j Q) := fun _ _ h =>
    Subtype.ext (congrArg (fun y : B => y.val) h)
  have hsurj (Q : Sylow 2 G) : Function.Surjective (j Q) := by
    exact ((hj Q).bijective_of_nat_card_le (hSylow2 Q ▸ hB)).2
  have hle (P Q : Sylow 2 G) : (P : Subgroup G) ≤ (Q : Subgroup G) := by
    intro x hx
    obtain ⟨y,hy⟩ := hsurj Q (j P ⟨x,hx⟩)
    have hy' : (y.val : G) = x := congrArg Subtype.val hy
    exact hy' ▸ y.property
  exact ⟨fun P Q => Sylow.ext (le_antisymm (hle P Q) (hle Q P))⟩

private theorem card_eq_168_of_eight_sylow_seven {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] [Fact (Nat.Prime 7)]
    (hX : Nat.card X = 7) (hG : Nat.card G ∣ 168)
    (hcount : Nat.card (Sylow 7 G) = 8) : Nat.card G = 168 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 7 ∣ Nat.card G := seven_dvd_card_of_pretransitive (G := G) hX
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have hm := P.card_mul_index
  rw [seven_sylow_card hG hd P] at hm
  have hi : 8 ∣ P.index := hcount ▸ P.card_dvd_index
  have hcheck : ∀ n ∈ (24 : ℕ).divisors, 8 ∣ n → n = 8 ∨ n = 24 := by decide
  rcases hcheck _ (Nat.mem_divisors.mpr ⟨seven_sylow_index hG hd P,by decide⟩) hi with hi | hi
  · have h56 : Nat.card G = 56 := by omega
    let : Subsingleton (Sylow 2 G) := unique_sylow_two_of_order_fifty_six h56 hcount
    obtain ⟨Q⟩ : Nonempty (Sylow 2 G) := inferInstance
    let : (Q : Subgroup G).Normal := Q.normal_of_subsingleton
    have hc : Nat.card Q = 8 := two_sylow_card_of_fifty_six h56 Q
    have hne : (Q : Subgroup G) ≠ ⊥ := by
      intro h
      rw [h,Subgroup.card_bot] at hc
      omega
    have hbad := seven_dvd_card_of_normal hX (Q : Subgroup G) hne
    rw [hc] at hbad
    exact False.elim ((by decide : ¬ 7 ∣ 8) hbad)
  · omega

private theorem normal_card_seven_bound {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] (hX : Nat.card X = 7) (P : Subgroup G) [P.Normal]
    (hP : Nat.card P = 7) : Nat.card G ≤ 42 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsPretransitive P X := pretransitive_of_card_seven hP hX
  let : Finite X := Nat.finite_of_card_ne_zero (by omega)
  let : Nonempty X := (Nat.card_ne_zero.mp (by omega : Nat.card X ≠ 0)).1
  let x : X := Classical.choice inferInstance
  let f : G →* MulAut P := MulAut.conjNormal
  have he (g : f.ker) (p : P) : (g.val : G) * p.val = p.val * g.val := by
    have hg := MonoidHom.mem_ker.mp g.property
    have hh := congrArg (fun a : MulAut P => (a p).val) hg
    change g.val * p.val * g.val⁻¹ = p.val at hh
    exact eq_mul_of_mul_inv_eq hh
  let eval : f.ker → X := fun g => g.val • x
  have heval : Function.Injective eval := by
    intro g h hgh
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨p,hp⟩ := exists_smul_eq P x y
    change (p.val : G) • x = y at hp
    rw [← hp, ← mul_smul, he g p, mul_smul, show g.val • x = h.val • x from hgh,
      ← mul_smul, ← he h p, mul_smul]
  have hk := Nat.card_le_card_of_injective eval heval
  rw [hX] at hk
  have hr := Nat.card_le_card_of_injective f.range.subtype f.range.subtype_injective
  rw [IsCyclic.card_mulAut, hP, show Nat.totient 7 = 6 by decide] at hr
  rw [← Subgroup.card_ker_mul_card_range f]
  exact (Nat.mul_le_mul hk hr).trans_eq (by decide)

private theorem eight_sylow_seven_of_card_168 {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [Fact (Nat.Prime 7)] (hX : Nat.card X = 7)
    (hG : Nat.card G = 168) : Nat.card (Sylow 7 G) = 8 := by
  have hd : 7 ∣ Nat.card G := hG ▸ (by decide : 7 ∣ 168)
  rcases seven_sylow_count (hG ▸ (dvd_rfl : 168 ∣ 168)) hd with h | h
  · let : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    have hc := normal_card_seven_bound hX (P : Subgroup G)
      (seven_sylow_card (hG ▸ (dvd_rfl : 168 ∣ 168)) hd P)
    omega
  · exact h

private theorem isSimple_of_eight_sylow_seven {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] [Fact (Nat.Prime 7)]
    (hX : Nat.card X = 7) (hG : Nat.card G = 168) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun N _ => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    have hd := seven_dvd_card_of_normal hX N hN
    have hNd : Nat.card N ∣ 168 := hG ▸ N.card_subgroup_dvd_card
    rcases seven_sylow_count hNd hd with hn | hn
    · let : Subsingleton (Sylow 7 N) := (Nat.card_eq_one_iff_unique.mp hn).1
      obtain ⟨P⟩ : Nonempty (Sylow 7 N) := inferInstance
      let Q := (P : Subgroup N).map N.subtype
      let : Q.Normal := inferInstance
      have hq : Nat.card Q = 7 := by
        rw [Subgroup.card_map_of_injective N.subtype_injective, seven_sylow_card hNd hd P]
      have hbad := normal_card_seven_bound hX Q hq
      omega
    · let : IsPretransitive N X := pretransitive_of_nontrivial_normal_on_seven hX N hN
      exact N.eq_top_of_card_eq ((card_eq_168_of_eight_sylow_seven hX hNd hn).trans hG.symm)

theorem seven_point_group_dichotomy {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] (hX : Nat.card X = 7) (hG : Nat.card G = 168)
    (H : Subgroup G) [IsPretransitive H X] :
    (IsSimpleGroup H ∧ ¬ IsMulCommutative H) ∨
      ∃ P : Subgroup H, ∃ _ : P.Normal, Nat.card P = 7 ∧ Nat.card (H ⧸ P) ∣ 3 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hHd : Nat.card H ∣ 168 := hG ▸ H.card_subgroup_dvd_card
  have hd := seven_dvd_card_of_pretransitive (G := H) hX
  rcases seven_sylow_count hHd hd with hn | hn
  · right
    let : Subsingleton (Sylow 7 H) := (Nat.card_eq_one_iff_unique.mp hn).1
    obtain ⟨P⟩ : Nonempty (Sylow 7 H) := inferInstance
    have hP := seven_sylow_card hHd hd P
    let : (P : Subgroup H).Normal := P.normal_of_subsingleton
    let Q := (P : Subgroup H).map H.subtype
    have hc : Nat.card Q = 7 := by
      rw [Subgroup.card_map_of_injective H.subtype_injective, hP]
    have hp : IsPGroup 7 Q := IsPGroup.of_card (hc.trans (pow_one 7).symm)
    obtain ⟨S, hQS⟩ := hp.exists_le_sylow
    have hS := seven_sylow_card (hG ▸ (dvd_rfl : 168 ∣ 168))
      (hG ▸ (by decide : 7 ∣ 168)) S
    have hSQ : Q = (S : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hQS (by rw [hc,hS])
    have hNorm : H ≤ Subgroup.normalizer (S : Set G) := by
      have h : H ≤ Subgroup.normalizer (Q : Set G) := by
        have h := (P : Subgroup H).le_normalizer_map H.subtype
        rwa [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
      change H ≤ Subgroup.normalizer ((S : Subgroup G) : Set G)
      simpa only [hSQ] using h
    have hIndex := S.card_eq_index_normalizer
    rw [eight_sylow_seven_of_card_168 hX hG] at hIndex
    have hN := (Subgroup.normalizer (S : Set G)).card_mul_index
    rw [← hIndex] at hN
    have hNC : Nat.card (Subgroup.normalizer (S : Set G)) = 21 := by omega
    have hH21 := Subgroup.card_dvd_of_le hNorm
    rw [hNC] at hH21
    have hprod := (P : Subgroup H).card_eq_card_quotient_mul_card_subgroup
    rw [hP] at hprod
    refine ⟨P,inferInstance,hP,?_⟩
    exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 7)
      (show Nat.card (H ⧸ (P : Subgroup H)) * 7 ∣ 3 * 7 from hprod ▸ hH21)
  · left
    have hc := card_eq_168_of_eight_sylow_seven hX hHd hn
    let : IsSimpleGroup H := isSimple_of_eight_sylow_seven hX hc
    refine ⟨inferInstance,fun h => ?_⟩
    let : IsMulCommutative H := h
    have hp := Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup H)
    rw [hc] at hp
    exact (by decide : (168 : ℕ) ≠ 2) ((hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp
      (by decide : 2 ∣ 168))

end Erdos1162
end M809

section M812
open scoped BigOperators

namespace Erdos1162

variable {G Q : Type*} [Group G] [Group Q] [Finite G]

theorem index_eq_card_ker_of_binary_full_image (f : G →* Q)
    (hf : Function.Surjective f) (hodd : ¬ 2 ∣ Nat.card f.ker)
    {P : Subgroup G} (hP : IsPGroup 2 P) (hmap : P.map f = ⊤) :
    P.index = Nat.card f.ker := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hintersection : P ⊓ f.ker = ⊥ := by
    apply Subgroup.card_eq_one.mp
    have hp : IsPGroup 2 (P ⊓ f.ker : Subgroup G) := hP.to_le inf_le_left
    obtain ⟨k, hk⟩ := hp.exists_card_eq
    cases k with
    | zero => simpa using hk
    | succ k =>
      have hd : 2 ∣ Nat.card (P ⊓ f.ker : Subgroup G) := by
        rw [hk, pow_succ]
        exact dvd_mul_left 2 (2 ^ k)
      exact (hodd (hd.trans (Subgroup.card_dvd_of_le inf_le_right))).elim
  have hinj : Function.Injective (f.domRestrict P) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : x.val ∈ P ⊓ f.ker := ⟨x.property, hx⟩
    rw [hintersection, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')
  have hsurj : Function.Surjective (f.domRestrict P) := by
    apply MonoidHom.range_eq_top.mp
    rwa [MonoidHom.domRestrict_range]
  have hcard : Nat.card P = Nat.card Q :=
    Nat.card_eq_of_bijective (f.domRestrict P) ⟨hinj, hsurj⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
  calc
    Nat.card P * P.index = Nat.card G := Subgroup.card_mul_index P
    _ = Nat.card f.ker * Nat.card Q := (Subgroup.card_ker_mul_card_of_surjective hf).symm
    _ = Nat.card P * Nat.card f.ker := by rw [hcard, mul_comm]

theorem card_full_image_subgroups_le_of_odd_ker (f : G →* Q) (hf : Function.Surjective f)
    (hQ : IsPGroup 2 Q) (hodd : Odd (Nat.card f.ker)) :
    Nat.card {H : Subgroup G // H.map f = ⊤} ≤
      Nat.card (Subgroup f.ker) * Nat.card f.ker := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd' : ¬ 2 ∣ Nat.card f.ker :=
    fun he => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr he)
  let F := {H : Subgroup G // H.map f = ⊤}
  have hchoose (H : F) :
      ∃ S : Sylow 2 G, S.toSubgroup ≤ H.val ∧ S.toSubgroup.map f = ⊤ := by
    let P : Sylow 2 H.val := Classical.choice inferInstance
    let fH := f.domRestrict H.val
    have hfH : Function.Surjective fH := by
      apply MonoidHom.range_eq_top.mp
      change (f.domRestrict H.val).range = ⊤
      rw [MonoidHom.domRestrict_range]
      exact H.property
    let U := P.mapSurjective hfH
    have hP : P.toSubgroup.map fH = ⊤ := by
      change U.toSubgroup = ⊤
      exact U.maximal_isPGroup.eq_of_le (hQ.to_subgroup (⊤ : Subgroup Q)) le_top
    let T := P.toSubgroup.map H.val.subtype
    have hTmap : T.map f = ⊤ := by
      change (P.toSubgroup.map H.val.subtype).map f = ⊤
      rw [Subgroup.map_map]
      exact hP
    have hT : IsPGroup 2 T := P.isPGroup'.map H.val.subtype
    have hi : ¬ 2 ∣ T.index := by
      rw [index_eq_card_ker_of_binary_full_image f hf hodd' hT hTmap]
      exact hodd'
    exact ⟨hT.toSylow hi, Subgroup.map_subtype_le _, hTmap⟩
  let S (H : F) := (hchoose H).choose
  let encode (H : F) : Subgroup f.ker × Sylow 2 G := (H.val.subgroupOf f.ker, S H)
  let recover (x : Subgroup f.ker × Sylow 2 G) := x.2.toSubgroup ⊔ x.1.map f.ker.subtype
  have hrecover (H : F) : recover (encode H) = H.val := by
    obtain ⟨hS, hmap⟩ := (hchoose H).choose_spec
    change (S H).toSubgroup ⊔ (H.val.subgroupOf f.ker).map f.ker.subtype = H.val
    rw [Subgroup.subgroupOf_map_subtype]
    apply le_antisymm (sup_le hS inf_le_left)
    intro x hx
    have hm : f x ∈ (S H).toSubgroup.map f := by rw [hmap]; trivial
    obtain ⟨s, hs, he⟩ := hm
    have hdiff : s⁻¹ * x ∈ H.val ⊓ f.ker := by
      refine ⟨H.val.mul_mem (H.val.inv_mem (hS hs)) hx, ?_⟩
      change f (s⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    rw [← mul_inv_cancel_left s x]
    exact Subgroup.mul_mem_sup hs hdiff
  have hinj : Function.Injective encode := fun H K he =>
    Subtype.ext ((hrecover H).symm.trans ((congrArg recover he).trans (hrecover K)))
  let H₀ : F := ⟨⊤, Subgroup.map_top_of_surjective _ hf⟩
  let S₀ := S H₀
  let : Finite (Sylow 2 G) := S₀.finite_of_finiteIndex
  let : Finite (Subgroup f.ker) :=
    Finite.of_injective (fun K : Subgroup f.ker => (K : Set f.ker)) SetLike.coe_injective
  have hindex : S₀.toSubgroup.index = Nat.card f.ker :=
    index_eq_card_ker_of_binary_full_image f hf hodd' S₀.isPGroup' (hchoose H₀).choose_spec.2
  have hS : Nat.card (Sylow 2 G) ≤ Nat.card f.ker := by
    apply Nat.le_of_dvd Nat.card_pos
    exact hindex ▸ S₀.card_dvd_index
  calc
    Nat.card F ≤ Nat.card (Subgroup f.ker × Sylow 2 G) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Subgroup f.ker) * Nat.card (Sylow 2 G) := Nat.card_prod _ _
    _ ≤ Nat.card (Subgroup f.ker) * Nat.card f.ker := Nat.mul_le_mul_left _ hS

theorem card_binary_image_subgroups_le_of_odd_ker (f : G →* Q)
    (hf : Function.Surjective f) (hodd : Odd (Nat.card f.ker)) :
    Nat.card {H : Subgroup G // IsPGroup 2 (H.map f)} ≤
      Nat.card (Subgroup Q) * (Nat.card (Subgroup f.ker) * Nat.card f.ker) := by
  classical
  let : Finite Q := Finite.of_surjective f hf
  let : Fintype (Subgroup Q) := Fintype.ofFinite _
  let A := {H : Subgroup G // IsPGroup 2 (H.map f)}
  let image (H : A) := H.val.map f
  let Fibre (T : Subgroup Q) := {H : A // image H = T}
  have hbound (T : Subgroup Q) :
      Nat.card (Fibre T) ≤ Nat.card (Subgroup f.ker) * Nat.card f.ker := by
    by_cases hT : IsPGroup 2 T
    · let C := T.comap f
      let g : C →* T := (f.domRestrict C).codRestrict T (fun x => x.property)
      have hg : Function.Surjective g := by
        intro y
        obtain ⟨x, hx⟩ := hf y.val
        have hxC : x ∈ C := by
          change f x ∈ T
          rw [hx]
          exact y.property
        exact ⟨⟨x, hxC⟩, Subtype.ext hx⟩
      have hkernel : g.ker.map C.subtype = f.ker := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
        · intro hx
          refine ⟨⟨x,f.ker_le_comap T hx⟩, ?_,rfl⟩
          exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx))
      let e : g.ker ≃* f.ker :=
        (g.ker.equivMapOfInjective C.subtype C.subtype_injective).trans
          (MulEquiv.subgroupCongr hkernel)
      have hker : Nat.card g.ker = Nat.card f.ker := Nat.card_congr e.toEquiv
      have hsubgroups : Nat.card (Subgroup g.ker) ≤ Nat.card (Subgroup f.ker) :=
        Nat.card_le_card_of_injective _ (Subgroup.map_injective (f := e.toMonoidHom) e.injective)
      have hle (H : Fibre T) : H.val.val ≤ C :=
        Subgroup.map_le_iff_le_comap.mp H.property.le
      let encode (H : Fibre T) : {L : Subgroup C // L.map g = ⊤} := by
        refine ⟨H.val.val.subgroupOf C, top_unique ?_⟩
        intro y _
        have hHT : H.val.val.map f = T := H.property
        have hy : y.val ∈ H.val.val.map f := by
          rw [hHT]
          exact y.property
        obtain ⟨x, hx, hfx⟩ := hy
        exact ⟨⟨x, hle H hx⟩, hx, Subtype.ext hfx⟩
      have hinj : Function.Injective encode := by
        intro H K hHK
        apply Subtype.ext
        apply Subtype.ext
        have he := congrArg (fun L : {L : Subgroup C // L.map g = ⊤} => L.val.map C.subtype) hHK
        change (H.val.val.subgroupOf C).map C.subtype = (K.val.val.subgroupOf C).map C.subtype at he
        simpa only [Subgroup.map_subgroupOf_eq_of_le (hle H),
          Subgroup.map_subgroupOf_eq_of_le (hle K)] using he
      have hcount := card_full_image_subgroups_le_of_odd_ker g hg hT (hker.symm ▸ hodd)
      rw [hker] at hcount
      exact (Nat.card_le_card_of_injective encode hinj).trans
        (hcount.trans (Nat.mul_le_mul_right _ hsubgroups))
    · let : IsEmpty (Fibre T) := ⟨fun H => hT (H.property ▸ H.val.property)⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  calc
    Nat.card A = Nat.card (Σ T : Subgroup Q, Fibre T) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv image)).symm
    _ = ∑ T : Subgroup Q, Nat.card (Fibre T) := Nat.card_sigma
    _ ≤ ∑ _T : Subgroup Q, Nat.card (Subgroup f.ker) * Nat.card f.ker :=
      Finset.sum_le_sum (fun T _ => hbound T)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Nat.card_eq_fintype_card]

end Erdos1162
end M812

section M815
open scoped BigOperators

namespace Erdos1162

variable {Λ T : Type*} (χ : Λ → T → ZMod 3)

def signOperator (t : T) : Module.End (ZMod 3) (Λ → ZMod 3) where
  toFun v l := χ l t * v l
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

@[simp]
theorem signOperator_apply (t : T) (v : Λ → ZMod 3) (l : Λ) :
    signOperator χ t v l = χ l t * v l :=
  rfl

def signStableSubspaces : Set (Submodule (ZMod 3) (Λ → ZMod 3)) :=
  {K | ∀ t, ∀ v ∈ K, signOperator χ t v ∈ K}

theorem mem_signStableSubspaces {K : Submodule (ZMod 3) (Λ → ZMod 3)} :
    K ∈ signStableSubspaces χ ↔ ∀ t, ∀ v ∈ K, signOperator χ t v ∈ K :=
  Iff.rfl

theorem signStableSubspaces_finite [Finite Λ] : (signStableSubspaces χ).Finite :=
  have : Finite (Submodule (ZMod 3) (Λ → ZMod 3)) :=
    Finite.of_injective (fun K => (K : Set (Λ → ZMod 3))) SetLike.coe_injective
  Set.toFinite _

instance finite_signStableSubspaces [Finite Λ] : Finite (signStableSubspaces χ) :=
  (signStableSubspaces_finite χ).to_subtype

variable {χ}

theorem indicator_sign_mem_of_mem_signStableSubspaces (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1)
    {K : Submodule (ZMod 3) (Λ → ZMod 3)} (hK : K ∈ signStableSubspaces χ)
    {v : Λ → ZMod 3} (hv : v ∈ K) (t : T) {c : ZMod 3} (hc : c = 1 ∨ c = -1) :
    {l | χ l t = c}.indicator v ∈ K := by
  classical

  have hsign : ∀ x y : ZMod 3, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      (if y = x then 1 else 0) = 2 * (1 + x * y) := by
    decide +kernel
  have hpart : {l | χ l t = c}.indicator v = (2 : ZMod 3) • (v + c • signOperator χ t v) := by
    funext l
    have h := hsign c (χ l t) hc (hχ l t)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.smul_apply, Pi.add_apply,
      signOperator_apply, smul_eq_mul]
    split_ifs at h ⊢ <;> linear_combination v l * h
  rw [hpart]
  exact K.smul_mem _ (K.add_mem hv (K.smul_mem _ (hK t v hv)))

theorem indicator_class_mem_of_mem_signStableSubspaces [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) {K : Submodule (ZMod 3) (Λ → ZMod 3)}
    (hK : K ∈ signStableSubspaces χ) {v : Λ → ZMod 3} (hv : v ∈ K) (l₀ : Λ) :
    {l | χ l = χ l₀}.indicator v ∈ K := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ

  have key : ∀ s : Finset Λ, ∃ w ∈ K, (∀ l, χ l = χ l₀ → w l = v l) ∧
      ∀ l ∈ s, χ l ≠ χ l₀ → w l = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, fun _ _ => rfl, by simp⟩
    | insert l' s _ ih =>
      obtain ⟨w, hw, hwv, hw0⟩ := ih
      by_cases hl' : χ l' = χ l₀
      · refine ⟨w, hw, hwv, fun l hl hne => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact absurd hl' hne
        · exact hw0 l hl hne
      · 
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hl'
        refine ⟨_, indicator_sign_mem_of_mem_signStableSubspaces hχ hK hw t (hχ l₀ t),
          fun l hl => ?_, fun l hl hne => ?_⟩
        · simp [hl, hwv l hl]
        · rcases Finset.mem_insert.mp hl with rfl | hl
          · simp [ht]
          · simp [Set.indicator_apply, hw0 l hl hne]
  obtain ⟨w, hw, hwv, hw0⟩ := key Finset.univ
  convert hw using 1
  funext l
  by_cases h : χ l = χ l₀
  · rw [Set.indicator_of_mem (show l ∈ {l | χ l = χ l₀} from h), hwv l h]
  · rw [Set.indicator_of_notMem (show l ∉ {l | χ l = χ l₀} from h),
      hw0 l (Finset.mem_univ l) h]

theorem indicator_label_mem_of_mem_signStableSubspaces {α : Type*} [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) (r : Λ → α) (hr : ∀ l l', r l = r l' ↔ χ l = χ l')
    {K : Submodule (ZMod 3) (Λ → ZMod 3)} (hK : K ∈ signStableSubspaces χ)
    {v : Λ → ZMod 3} (hv : v ∈ K) (a : α) :
    {l | r l = a}.indicator v ∈ K := by
  by_cases ha : ∃ l₀, r l₀ = a
  · obtain ⟨l₀, rfl⟩ := ha
    simpa only [hr] using indicator_class_mem_of_mem_signStableSubspaces hχ hK hv l₀
  · rw [show {l | r l = a}.indicator v = 0 from funext fun l =>
      Set.indicator_of_notMem (show l ∉ {l | r l = a} from fun hl => ha ⟨l, hl⟩) v]
    exact K.zero_mem

theorem injective_map_restrict_signStableSubspaces {α : Type*} [Fintype α] [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) (r : Λ → α) (hr : ∀ l l', r l = r l' ↔ χ l = χ l') :
    Function.Injective fun K : signStableSubspaces χ => fun a =>
      (K : Submodule (ZMod 3) (Λ → ZMod 3)).map
        (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : {l // r l = a} → Λ)) := by
  classical

  have hle : ∀ K K' : signStableSubspaces χ,
      (∀ a, (K : Submodule (ZMod 3) (Λ → ZMod 3)).map
          (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : {l // r l = a} → Λ)) ≤
        (K' : Submodule (ZMod 3) (Λ → ZMod 3)).map
          (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : {l // r l = a} → Λ))) →
      (K : Submodule (ZMod 3) (Λ → ZMod 3)) ≤ K' := by
    intro K K' h v hv

    have hsum : v = ∑ a, {l | r l = a}.indicator v := by
      funext l
      simp [Finset.sum_apply, Set.indicator_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun a _ => ?_
    obtain ⟨v', hv', hv'v⟩ := h a ⟨v, hv, rfl⟩
    have hpart : {l | r l = a}.indicator v' = {l | r l = a}.indicator v :=
      Set.indicator_congr fun l hl => congrFun hv'v ⟨l, hl⟩
    rw [← hpart]
    exact indicator_label_mem_of_mem_signStableSubspaces hχ r hr K'.2 hv' a
  intro K K' h
  exact Subtype.ext (le_antisymm (hle K K' fun a => (congrFun h a).le)
    (hle K' K fun a => (congrFun h a).ge))

theorem natCard_signStableSubspaces_le {α : Type*} [Fintype α] [Finite Λ]
    (hχ : ∀ l t, χ l t = 1 ∨ χ l t = -1) (r : Λ → α) (hr : ∀ l l', r l = r l' ↔ χ l = χ l') :
    Nat.card (signStableSubspaces χ) ≤
      ∏ a, Nat.card (Submodule (ZMod 3) ({l // r l = a} → ZMod 3)) := by
  have : ∀ a, Finite (Submodule (ZMod 3) ({l // r l = a} → ZMod 3)) := fun a =>
    Finite.of_injective (fun K => (K : Set ({l // r l = a} → ZMod 3))) SetLike.coe_injective
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective _ (injective_map_restrict_signStableSubspaces hχ r hr)

end Erdos1162
end M815

section M838
open Filter
open scoped BigOperators Topology

namespace Erdos1162

theorem weighted_remainder_tendsto_zero
    {total core remainder scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ}
    (hpartition : ∀ n, total n = core n + remainder n)
    (htotal : ∀ n, 0 ≤ total n) (hrem : ∀ n, 0 ≤ remainder n)
    (hcore : Tendsto core atTop (𝓝 1))
    (hkernel : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (n + 1), 0 ≤ kernel n m)
    (hrec : ∀ᶠ n in atTop, remainder n ≤ scalar n +
      ∑ m ∈ Finset.range (n + 1), kernel n m * total m)
    (hscalar : Tendsto scalar atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ Finset.range (n + 1), kernel n m) atTop (𝓝 0)) :
    Tendsto remainder atTop (𝓝 0) := by
  have hforcing : Tendsto (fun n => core n + scalar n) atTop (𝓝 1) := by
    simpa using hcore.add hscalar
  have heventual : ∀ᶠ n in atTop, core n + scalar n ≤ 2 ∧
      (∑ m ∈ Finset.range (n + 1), kernel n m) ≤ 1 / 2 ∧
      (∀ m ∈ Finset.range (n + 1), 0 ≤ kernel n m) ∧
      remainder n ≤ scalar n + ∑ m ∈ Finset.range (n + 1), kernel n m * total m := by
    filter_upwards [hforcing.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hrow.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), hkernel, hrec]
      with n hforce hsum hpos hle
    exact ⟨hforce.le, hsum.le, hpos, hle⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp heventual
  let M : ℝ := max 4 (∑ m ∈ Finset.range N, total m)
  have hM : ∀ n, total n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < N
      · exact (Finset.single_le_sum (f := total) (fun m _ => htotal m)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · obtain ⟨hforce, hsum, hpos, hle⟩ := hN n (Nat.le_of_not_gt hn)
        by_contra! hlarge
        have hprev (m : ℕ) (hm : m ∈ Finset.range (n + 1)) : total m ≤ total n := by
          rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).lt_or_eq with hm | rfl
          · exact (ih m hm).trans hlarge.le
          · exact le_rfl
        have hweighted : (∑ m ∈ Finset.range (n + 1), kernel n m * total m) ≤
            total n / 2 := by
          calc
            _ ≤ ∑ m ∈ Finset.range (n + 1), kernel n m * total n :=
              Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hprev m hm) (hpos m hm)
            _ = (∑ m ∈ Finset.range (n + 1), kernel n m) * total n := (Finset.sum_mul ..).symm
            _ ≤ (1 / 2) * total n := mul_le_mul_of_nonneg_right hsum (htotal n)
            _ = total n / 2 := by linarith
        have hn4 : total n ≤ 4 := by linarith [hpartition n]
        exact hlarge.not_ge (hn4.trans (le_max_left _ _))
  have hupper : ∀ᶠ n in atTop, remainder n ≤
      scalar n + (∑ m ∈ Finset.range (n + 1), kernel n m) * M := by
    filter_upwards [hkernel, hrec] with n hpos hle
    refine hle.trans (add_le_add le_rfl ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hM m) (hpos m hm)
  exact squeeze_zero' (Eventually.of_forall hrem) hupper (by simpa using hscalar.add (hrow.mul_const M))

end Erdos1162
end M838

section M840
namespace Erdos1162.AbelianOrbit

theorem card_functions_fixing_at_least (n k : ℕ) (hn : 0 < n) :
    Nat.card {f : Fin n → Fin n // k ≤ (Finset.univ.filter (fun x => f x = x)).card}
      ≤ 2^n * n^(n-k) := by
  classical
  let A := {f : Fin n → Fin n // k ≤ (Finset.univ.filter (fun x => f x = x)).card}
  let B := {S : Finset (Fin n) // k ≤ S.card}
  let F (S : B) := {x : Fin n // x ∉ S.val} → Fin n
  let code (x : A) : (S : B) × F S :=
    ⟨⟨Finset.univ.filter (fun i => x.val i = i), x.property⟩, fun i => x.val i.val⟩
  let decode (y : (S : B) × F S) (i : Fin n) := if h : i ∈ y.1.val then i else y.2 ⟨i,h⟩
  have hd (x : A) : decode (code x) = x.val := by
    funext i
    dsimp [decode, code]
    split_ifs with h
    · exact (Finset.mem_filter.mp h).2.symm
    · rfl
  have hi : Function.Injective code := fun x y h =>
    Subtype.ext ((hd x).symm.trans ((congrArg decode h).trans (hd y)))
  have hf (s : B) : Nat.card (F s) ≤ n^(n-k) := by
    have hc : Nat.card {x : Fin n // x ∉ s.val} = n - s.val.card := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.card_fun, hc, Nat.card_fin]
    exact Nat.pow_le_pow_right hn (Nat.sub_le_sub_left s.property n)
  have hb : Nat.card B ≤ 2^n := (Finite.card_subtype_le (fun s : Finset (Fin n) => k ≤ s.card)).trans_eq (by
    simp [Nat.card_eq_fintype_card])
  calc
    _ ≤ Nat.card ((S : B) × F S) := Nat.card_le_card_of_injective _ hi
    _ = ∑ S, Nat.card (F S) := Nat.card_sigma
    _ ≤ ∑ _S : B, n^(n-k) := Finset.sum_le_sum fun s _ => hf s
    _ = Nat.card B * _ := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hb

def IsOrbitLabel {n : ℕ} (f : Fin n → Fin n) : Prop := ∀ i, f (f i) = f i

noncomputable def badPointCount {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, let m := Nat.card {x // f x = i}; if m = 2 ∨ m = 4 then 0 else m

theorem card_le_four_mul_fixed_add_bad {n : ℕ} (f : Fin n → Fin n) (hf : IsOrbitLabel f) :
    n ≤ (4 : ℕ) * (Finset.univ.filter (fun x => f x = x)).card + badPointCount f := by
  classical
  let m (i : Fin n) := Nat.card {x // f x = i}
  have hsum : ∑ i, m i = n := (Nat.card_sigma.symm.trans (Nat.card_congr (Equiv.sigmaFiberEquiv f))).trans (Nat.card_fin n)
  have hp (i : Fin n) : m i ≤ (if f i = i then 4 else 0) +
      (if m i = 2 ∨ m i = 4 then 0 else m i) := by
    by_cases h : m i = 2 ∨ m i = 4
    · have hm : 0 < Nat.card {x // f x = i} := by change 0 < m i; omega
      let ⟨x,hx⟩ := Classical.choice (Nat.card_pos_iff.mp hm).1
      have hi : f i = i := by simpa only [hx] using hf x
      rw [if_pos hi, if_pos h]
      omega
    · rw [if_neg h]
      omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [hsum, Finset.sum_add_distrib] at hs
  have hfix : (∑ i : Fin n, if f i = i then 4 else 0) =
      4 * (Finset.univ.filter (fun i => f i = i)).card := by simp [Finset.sum_ite, Nat.mul_comm]
  rw [hfix] at hs
  exact hs

theorem binary_orbit_dimension_deficit {a m : ℕ} (h : 2^a ≤ m) :
    (16 : ℕ)*a + (if m=2 ∨ m=4 then 0 else m) ≤ (8 : ℕ)*m := by
  by_cases ha : a < 3
  · interval_cases a <;> split_ifs <;> norm_num at h ⊢ <;> omega
  · replace ha : 3 ≤ a := by omega
    have hlarge : 16*a ≤ 7 * 2^a := by
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ a ha ih =>
        rw [pow_succ (2 : ℕ)]
        omega
    split_ifs <;> omega

theorem card_idempotent_labels_with_bad_count {n : ℕ} (hn : 0 < n) (b : ℕ) :
    Nat.card {f : Fin n → Fin n // IsOrbitLabel f ∧ badPointCount f = b} ≤
      2 ^ n * n ^ (n - (n-b)/4) := by
  classical
  let A := {f : Fin n → Fin n // IsOrbitLabel f ∧ badPointCount f = b}
  let T := {f : Fin n → Fin n //
    (n-b)/4 ≤ (Finset.univ.filter (fun i => f i = i)).card}
  let e (x : A) : T :=
    ⟨x.val, by
      have hh := card_le_four_mul_fixed_add_bad x.val x.property.1
      rw [x.property.2] at hh
      omega⟩
  exact (Nat.card_le_card_of_injective e (fun _ _ h => Subtype.ext (congrArg (fun v : T => v.val) h))).trans
    (card_functions_fixing_at_least n _ hn)

theorem badPointCount_le {n : ℕ} (f : Fin n → Fin n) : badPointCount f ≤ n := by
  have hs : ∑ i : Fin n, Nat.card {x // f x = i} = n :=
    Nat.card_sigma.symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv f)).trans (Nat.card_fin n))
  calc
    _ ≤ ∑ i : Fin n, Nat.card {x // f x = i} := by
      apply Finset.sum_le_sum
      intro i _
      dsimp
      split <;> omega
    _ = _ := hs

end Erdos1162.AbelianOrbit
end M840

section M844
namespace Erdos1162

theorem mixedOrbitRank_budget {n a B : ℕ} (h : 16*a + B ≤ 8*n) :
    1152 * ((a+1)^2/4 + 2*((((n-2*a)/3+2)^2)/4)) + n*B ≤ 72*n^2 + 768*n + 2592 := by
  let d := n - 2*a
  let b := d/3 + 1
  let e := (a + 1)^2/4 + 2 * ((b + 1)^2/4)
  change 1152*e + n*B ≤ _
  have hn : n = 2*a + d := by dsimp [d]; omega
  have hB : B ≤ 8*d := by omega
  have hb : 3*(b+1) ≤ d+6 := by dsimp [b]; omega
  have h₁ := Nat.mul_div_le ((a+1)^2) 4
  have h₂ := Nat.mul_div_le ((b+1)^2) 4
  have hbudget : 144*e + n*d ≤ 9*n^2 + 96*n + 324 := by
    dsimp only [e]
    rw [hn]
    nlinarith only [h₁, h₂, Nat.pow_le_pow_left hb 2, Nat.zero_le (a*d), Nat.zero_le a]
  nlinarith only [hbudget, Nat.mul_le_mul_left n hB]

end Erdos1162
end M844
