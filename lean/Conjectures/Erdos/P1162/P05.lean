import Conjectures.Erdos.P1162.P01
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M851
namespace Erdos1162

theorem exists_sylow_factors_of_card_primeFactors_le_two {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) (hn : 2 ≤ n)
    (h : (Nat.card H).primeFactors.card ≤ 2) :
    ∃ (p q : {i : Fin (n + 1) // (i : ℕ).Prime})
      (P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)))
      (Q : Sylow (q.val : ℕ) (Equiv.Perm (Fin n))),
      ∀ g : H, ∃ x : P, ∃ y : Q, x.val * y.val = g.val := by
  classical
  let primes := (Finset.range (n + 1)).filter Nat.Prime
  have hdiv : Nat.card H ∣ n.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using H.card_subgroup_dvd_card
  have hsub : (Nat.card H).primeFactors ⊆ primes := by
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hp'.dvd_factorial.mp (hd.trans hdiv))), hp'⟩
  have hfactor := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := H)).ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hfactor
  by_cases ht : (Nat.card H).primeFactors.card = 2
  · obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp ht
    rw [he] at hsub
    have hpm := Finset.mem_filter.mp (hsub (Finset.mem_insert_self p {q}))
    have hqm := Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    let : Fact p.Prime := ⟨hpm.2⟩
    let : Fact q.Prime := ⟨hqm.2⟩
    let P : Sylow p H := Classical.choice inferInstance
    let Q : Sylow q H := Classical.choice inferInstance
    have hcard : Nat.card P * Nat.card Q = Nat.card H := by
      rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]
      rwa [he, Finset.prod_pair hpq] at hfactor
    have hc := Subgroup.isComplement'_of_card_mul_and_disjoint hcard
      (IsPGroup.disjoint_of_ne p q hpq (P : Subgroup H) (Q : Subgroup H) P.isPGroup' Q.isPGroup')
    obtain ⟨P', hP⟩ := (P.isPGroup'.map H.subtype).exists_le_sylow
    obtain ⟨Q', hQ⟩ := (Q.isPGroup'.map H.subtype).exists_le_sylow
    refine ⟨⟨⟨p, Finset.mem_range.mp hpm.1⟩, hpm.2⟩,
      ⟨⟨q, Finset.mem_range.mp hqm.1⟩, hqm.2⟩, P', Q', ?_⟩
    intro g
    obtain ⟨⟨x, y⟩, hxy⟩ := hc.2 g
    exact ⟨⟨x.val.val, hP ⟨x.val, x.property, rfl⟩⟩,
      ⟨y.val.val, hQ ⟨y.val, y.property, rfl⟩⟩, congrArg Subtype.val hxy⟩
  · have hpos : 1 ≤ primes.card := Finset.card_pos.mpr
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
    obtain ⟨s, hs, hsp, hs1⟩ := Finset.exists_subsuperset_card_eq hsub (by omega : _ ≤ 1) hpos
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hs1
    have hpm := Finset.mem_filter.mp (hsp (Finset.mem_singleton_self p))
    have hPgroup : IsPGroup p H := by
      apply IsPGroup.of_card (n := (Nat.card H).factorization p)
      apply hfactor.symm.trans
      apply Finset.prod_eq_single p
      · exact fun q hq hqp => (hqp (Finset.mem_singleton.mp (hs hq))).elim
      · intro hp
        rw [← Nat.support_factorization] at hp
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    obtain ⟨P, hP⟩ := hPgroup.exists_le_sylow
    let i : {i : Fin (n + 1) // (i : ℕ).Prime} :=
      ⟨⟨p, Finset.mem_range.mp hpm.1⟩, hpm.2⟩
    exact ⟨i, i, P, P, fun g => ⟨⟨g.val, hP g.property⟩, 1, mul_one _⟩⟩

end Erdos1162
end M851

section M853
namespace Erdos1162

theorem card_subgroups_index_eq_le_hom {G : Type*} [Group G] [Finite G] (m : ℕ) :
    Nat.card {H : Subgroup G // H.index = m} ≤ Nat.card (G →* Equiv.Perm (Fin m)) := by
  classical
  let A := {H : Subgroup G // H.index = m}
  let base (H : A) : G ⧸ H.val := (1 : G)
  let zeroAt (H : A) : Fin m := ⟨0, by rw [← H.property]; exact Nat.card_pos (α := G ⧸ H.val)⟩
  let label (H : A) : (G ⧸ H.val) ≃ Fin m :=
    (Finite.equivFinOfCardEq H.property).setValue (base H) (zeroAt H)
  have hbase (H : A) : label H (base H) = zeroAt H := Equiv.setValue_eq ..
  let repr (H : A) : G →* Equiv.Perm (Fin m) :=
    (label H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H.val))
  have recover (H : A) (g : G) : g ∈ H.val ↔ repr H g (zeroAt H) = zeroAt H := by
    change g ∈ H.val ↔ label H (g • (label H).symm (zeroAt H)) = zeroAt H
    rw [← hbase H, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    change g ∈ H.val ↔ g ∈ MulAction.stabilizer G (base H)
    rw [show MulAction.stabilizer G (base H) = H.val from MulAction.stabilizer_quotient H.val]
  have hinj : Function.Injective repr := by
    intro H K h
    apply Subtype.ext
    ext g
    rw [recover H, recover K, h]
  let : Finite (G →* Equiv.Perm (Fin m)) := Finite.of_injective
    (fun f : G →* Equiv.Perm (Fin m) => (f : G → Equiv.Perm (Fin m))) DFunLike.coe_injective
  exact Nat.card_le_card_of_injective repr hinj

end Erdos1162
end M853

section M854
open Filter

namespace Erdos1162

def lowIndexCutoff (n : ℕ) : ℕ := n ^ 2 / (256 * (Nat.log 2 n + 1))

private theorem eventually_log_bound :
    ∀ᶠ n : ℕ in atTop, 256 * (Nat.log 2 n + 1) ≤ n := by
  have hpow (k : ℕ) (hk : 16 ≤ k) : 256 * (k + 1) ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  filter_upwards [eventually_ge_atTop (2 ^ 16 : ℕ)] with n hn
  have hn0 : n ≠ 0 := by omega
  exact (hpow _ ((Nat.le_log_iff_pow_le (by decide) hn0).2 hn)).trans
    (Nat.pow_log_le_self 2 hn0)

theorem eventually_le_lowIndexCutoff : ∀ᶠ n : ℕ in atTop, n ≤ lowIndexCutoff n := by
  filter_upwards [eventually_log_bound] with n hn
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 256 * (Nat.log 2 n + 1))).2
  simpa only [pow_two] using Nat.mul_le_mul_left n hn

theorem eventually_lowIndex_budget :
    ∀ᶠ n : ℕ in atTop, (lowIndexCutoff n + 1) ^ 2 * (lowIndexCutoff n).factorial ^ 2 *
      2 ^ n ≤ 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_log_bound, eventually_ge_atTop 400] with n hlog hn
  let l := Nat.log 2 n + 1
  let m := lowIndexCutoff n
  let k := n / 4
  have hl : 256 * l ≤ n := hlog
  have hm : m * (256 * l) ≤ n ^ 2 := Nat.div_mul_le_self _ _
  have hnexp : n + 1 ≤ 2 ^ l := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hmsq : m ≤ n ^ 2 := Nat.div_le_self _ _
  have hmexp : m + 1 ≤ 2 ^ (2 * l) := calc
    _ ≤ (n + 1) ^ 2 := by nlinarith only [hmsq, hn]
    _ ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left hnexp 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm l 2]
  have hfac : (m + 1).factorial ≤ (2 ^ (2 * l)) ^ (m + 1) :=
    (m + 1).factorial_le_pow.trans (Nat.pow_le_pow_left hmexp _)
  have hnk : n ≤ 5 * k := by dsimp [k]; omega
  have hkk : 64 * k ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right k (by dsimp [k]; omega : 64 ≤ k)
  have hbudget : 4 * l * (m + 1) + n ≤ k ^ 2 := by
    nlinarith only [hm, hl, hnk, Nat.pow_le_pow_left hnk 2, hkk]
  calc
    _ = (m + 1).factorial ^ 2 * 2 ^ n := by rw [Nat.factorial_succ, mul_pow]
    _ ≤ ((2 ^ (2 * l)) ^ (m + 1)) ^ 2 * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfac _)
    _ = 2 ^ (4 * l * (m + 1) + n) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

end Erdos1162
end M854

section M855
namespace Erdos1162

theorem card_monoidHom_perm_le_factorial_sq (n m : ℕ) :
    Nat.card (Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)) ≤ m.factorial ^ 2 := by
  have htarget : Nat.card (Equiv.Perm (Fin m)) = m.factorial := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases Nat.lt_or_ge n 2 with hsmall | hlarge
  · have hsub : Subsingleton (Equiv.Perm (Fin n)) := by
      rw [← Finite.card_le_one_iff_subsingleton, Nat.card_perm, Nat.card_eq_fintype_card,
        Fintype.card_fin, Nat.factorial_eq_one.mpr (by omega)]
    have hhom : Subsingleton (Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr hhom).trans
      (Nat.one_le_pow _ _ (Nat.factorial_pos m))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hgen := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := k))
      support_finRotate 0
    let evalGens : (Equiv.Perm (Fin (k + 2)) →* Equiv.Perm (Fin m)) →
        Equiv.Perm (Fin m) × Equiv.Perm (Fin m) := fun f =>
      ⟨f (finRotate _), f (Equiv.swap 0 (finRotate _ 0))⟩
    have hevalInj : Function.Injective evalGens := by
      intro f g hfg
      obtain ⟨hrot, hswap⟩ := Prod.mk.inj hfg
      refine MonoidHom.eq_of_eqOn_dense hgen ?_
      rintro x (rfl | rfl)
      · exact hrot
      · exact hswap
    calc Nat.card (Equiv.Perm (Fin (k + 2)) →* Equiv.Perm (Fin m))
        ≤ Nat.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
          Nat.card_le_card_of_injective evalGens hevalInj
      _ = m.factorial ^ 2 := by rw [Nat.card_prod, htarget, sq]

end Erdos1162
end M855

section M857
open Filter

namespace Erdos1162

private theorem linear_le_two_pow (c b : ℕ) (hb : c * (b + 1) ≤ 2 ^ b)
    (k : ℕ) (hk : b ≤ k) : c * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact hb
  | succ k _ ih =>
    rw [pow_succ]
    have hc : c ≤ c * (k + 1) := by
      simpa using Nat.mul_le_mul_left c (by omega : 1 ≤ k + 1)
    nlinarith only [hc, ih]

def primeExtensionCutoff (n : ℕ) : ℕ := n / (256 * (Nat.log 2 n + 1))

theorem eventually_primeSubgroup_extension_budget :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 5 ≤ p →
      (n + 1) * (n.factorial * ((n / (p - 1) + 1) *
        p ^ ((n / (p - 1) + 1) ^ 2 / 4))) * n.factorial ^ primeExtensionCutoff n * 2 ^ n ≤
        2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_ge_atTop 2800] with n hn
  intro p hp
  let a := n / (p - 1)
  let q := 3 * (p - 1) / 4
  let t := (a + 1) ^ 2 / 4
  let d := n / 200
  let k := n / 4
  let l := Nat.log 2 n + 1
  let e := primeExtensionCutoff n
  have hpq : p ≤ 2 ^ q :=
    (show p ≤ 2 * (q + 1) by dsimp [q]; omega).trans
      (linear_le_two_pow 2 3 (by decide) q (by dsimp [q]; omega))
  have hnd : n + 1 ≤ 2 ^ d :=
    (show n + 1 ≤ 200 * (d + 1) by dsimp [d]; omega).trans
      (linear_le_two_pow 200 14 (by decide) d (by dsimp [d]; omega))
  have hpa : (p - 1) * a ≤ n := Nat.mul_div_le n (p - 1)
  have hqa : 4 * q * a ≤ 3 * n := calc
    _ ≤ 3 * (p - 1) * a :=
      Nat.mul_le_mul_right a (Nat.mul_div_le (3 * (p - 1)) 4)
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hpa
  have ha : 4 * a ≤ n :=
    (Nat.mul_le_mul_right a (by omega : 4 ≤ p - 1)).trans hpa
  have hdim : 4 * t ≤ a ^ 2 + 3 * a := by
    by_cases h : a = 0
    · simp [t, h]
    · dsimp [t]
      nlinarith only [Nat.mul_div_le ((a + 1) ^ 2) 4, (show 1 ≤ a by omega)]
  have hprime : 64 * (q * t) ≤ 3 * n ^ 2 + 36 * n := by
    nlinarith only [Nat.mul_le_mul hqa ha, hqa, Nat.mul_le_mul_left q hdim]
  have hfac : 200 * (d * (n + 2)) ≤ n * (n + 2) := by
    simpa only [← Nat.mul_assoc] using
      Nat.mul_le_mul_right (n + 2) (Nat.mul_div_le n 200)
  have hnk : n ≤ 4 * k + 3 := by dsimp [k]; omega
  have hkk : 100 * k ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right k (by dsimp [k]; omega : 100 ≤ k)
  have he : e * (256 * l) ≤ n := Nat.div_mul_le_self n _
  have htuple : 256 * (l * n * e) ≤ n ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right n he]
  have hbudget : d * (n + 2) + q * t + l * n * e + n ≤ k ^ 2 := by
    nlinarith only [hprime, hfac, htuple, hnk, Nat.pow_le_pow_left hnk 2, hkk,
      (show 100 ≤ k by dsimp [k]; omega)]
  have hf : n.factorial ≤ (2 ^ d) ^ n :=
    n.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega : n ≤ 2 ^ d) n)
  have hfe : n.factorial ^ e ≤ 2 ^ (l * n * e) := calc
    _ ≤ (n ^ n) ^ e := Nat.pow_le_pow_left n.factorial_le_pow e
    _ ≤ ((2 ^ l) ^ n) ^ e := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _) _
    _ = _ := by simp only [pow_mul]
  have had : a + 1 ≤ 2 ^ d := (by omega : a + 1 ≤ n + 1).trans hnd
  calc
    _ ≤ 2 ^ d * ((2 ^ d) ^ n * (2 ^ d * (2 ^ q) ^ t)) * 2 ^ (l * n * e) * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hnd (Nat.mul_le_mul hf
        (Nat.mul_le_mul had (Nat.pow_le_pow_left hpq t)))) hfe)
    _ = 2 ^ (d * (n + 2) + q * t + l * n * e + n) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

theorem eventually_primeSubgroup_dimension_budget :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 5 ≤ p →
      (n + 1) * (n.factorial * ((n / (p - 1) + 1) *
        p ^ ((n / (p - 1) + 1) ^ 2 / 4))) * 2 ^ n ≤ 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_primeSubgroup_extension_budget] with n hn
  intro p hp
  apply le_trans _ (hn p hp)
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_right _ (pow_pos n.factorial_pos _)

end Erdos1162
end M857

section M887
namespace Erdos1162

namespace NormalEpimorphismCoordinates

variable {J S : Type*} [Group J] [Group S]

abbrev Epi := {f : J →* S // Function.Surjective f}

variable (F : Subgroup J) (K : Subgroup S)
    (hF : ∀ f : Epi (J := J) (S := S), F.map f.val = K)

def restrict (f : Epi (J := J) (S := S)) : F →* K :=
  (f.val.comp F.subtype).codRestrict K (fun x => hF f ▸ ⟨x.val,x.property,rfl⟩)

theorem restrict_surjective (f : Epi (J := J) (S := S)) :
    Function.Surjective (restrict F K hF f) := by
  intro y
  obtain ⟨x,hx,hr⟩ := (show y.val ∈ F.map f.val from hF f ▸ y.property)
  exact ⟨⟨x,hx⟩,Subtype.ext hr⟩

def coordinates {n : ℕ} (f : Fin n → Epi (J := J) (S := S)) : F →* (Fin n → K) :=
  MonoidHom.pi (fun i => restrict F K hF (f i))

@[simp] theorem coordinates_apply {n : ℕ} (f : Fin n → Epi (J := J) (S := S)) (x : F) (i : Fin n) :
    coordinates F K hF f x i = restrict F K hF (f i) x := rfl

theorem exists_surjective_coordinates [Finite J] [Finite S] [F.Normal]
    (hK : 1 < Nat.card K)
    (hminimal : ∀ L : Subgroup S, L.Normal → L ≤ K → L = ⊥ ∨ L = K) :
    ∃ n : ℕ, ∃ f : Fin n → Epi (J := J) (S := S),
      Function.Surjective (coordinates F K hF f) ∧
      ∀ g : Epi (J := J) (S := S), ∃ q : (Fin n → K) →* K,
        q.comp (coordinates F K hF f) = restrict F K hF g := by
  classical
  let Good (n : ℕ) := ∃ f : Fin n → Epi (J := J) (S := S),
    Function.Surjective (coordinates F K hF f)
  have base : Good 0 := ⟨Fin.elim0,fun _ => ⟨1,funext (fun i => i.elim0)⟩⟩
  have bound (n : ℕ) (hn : Good n) : n ≤ Nat.card F := by
    obtain ⟨f,hf⟩ := hn
    have hcard := Nat.card_le_card_of_surjective _ hf
    rw [Nat.card_fun,Nat.card_fin] at hcard
    exact n.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hK n).trans hcard)
  let n := Nat.findGreatest Good (Nat.card F)
  obtain ⟨f,hf⟩ := Nat.findGreatest_spec (Nat.zero_le (Nat.card F)) base
  refine ⟨n,f,hf,?_⟩
  intro g
  let a : J →* (Fin n → S) := MonoidHom.pi (fun i => (f i).val)
  let R : Subgroup J := F ⊓ a.ker
  have hR : R.Normal := by dsimp only [R]; infer_instance
  have hRK : R.map g.val ≤ K := by
    rw [← hF g]
    exact Subgroup.map_mono inf_le_left
  have hmap : R.map g.val = ⊥ := by
    rcases hminimal _ (hR.map _ g.property) hRK with he | he
    · exact he
    exfalso
    have extend : Good (n+1) := by
      refine ⟨Fin.snoc f g,?_⟩
      intro v
      obtain ⟨x,hx⟩ := hf (fun i => v i.castSucc)
      let w := (restrict F K hF g x)⁻¹ * v (Fin.last n)
      obtain ⟨y,hy,hyw⟩ := (show w.val ∈ R.map g.val by rw [he]; exact w.property)
      let z : F := ⟨y,hy.1⟩
      have hz (i : Fin n) : restrict F K hF (f i) z = 1 := by
        apply Subtype.ext
        exact congrFun (MonoidHom.mem_ker.mp hy.2) i
      refine ⟨x*z,funext (Fin.lastCases ?_ ?_)⟩
      · rw [coordinates_apply,Fin.snoc_last,map_mul]
        have hw : restrict F K hF g z = w := Subtype.ext hyw
        rw [hw]
        simp [w]
      · intro i
        rw [coordinates_apply,Fin.snoc_castSucc,map_mul,hz,mul_one]
        exact congrFun hx i
    exact Nat.findGreatest_is_greatest (show n < n+1 from Nat.lt_succ_self n)
      (bound _ extend) extend
  let π := coordinates F K hF f
  let ρ := restrict F K hF g
  have hk : π.ker ≤ ρ.ker := by
    intro x hx
    have hxR : x.val ∈ R := by
      refine ⟨x.property,MonoidHom.mem_ker.mpr (funext fun i => ?_)⟩
      exact congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp hx) i)
    have hmem : g.val x.val ∈ R.map g.val := ⟨x.val,hxR,rfl⟩
    rw [hmap] at hmem
    exact MonoidHom.mem_ker.mpr (Subtype.ext (Subgroup.mem_bot.mp hmem))
  refine ⟨π.liftOfSurjective hf ⟨ρ,hk⟩,?_⟩
  exact π.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hf) ⟨ρ,hk⟩

end NormalEpimorphismCoordinates

end Erdos1162
end M887

section M892
open scoped BigOperators

namespace Erdos1162

variable {G : Type*} {Ω : Type*} [Group G] [Finite G] [Finite Ω]
  [MulAction G Ω] [MulAction.IsPretransitive G Ω] {p k : ℕ} [Fact p.Prime]

omit [Finite Ω] in

theorem prime_pow_dvd_card_orbit_of_sylow (P : Sylow p G)
    (hdvd : p ^ k ∣ Nat.card Ω) (x : Ω) :
    p ^ k ∣ Nat.card (MulAction.orbit P x) := by
  set S := MulAction.stabilizer G x

  have horbit : Nat.card (MulAction.orbit P x) = S.relIndex P := by
    rw [Subgroup.relIndex, MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer,
      Nat.card_coe_set_eq]

  have hsplit : Nat.card Ω ∣ S.relIndex P * (P : Subgroup G).index :=
    calc Nat.card Ω = S.index := (MulAction.index_stabilizer_of_transitive G x).symm
      _ ∣ (S ⊓ P).index := Subgroup.index_dvd_of_le inf_le_left
      _ = (S ⊓ P).relIndex P * (P : Subgroup G).index :=
          (Subgroup.relIndex_mul_index inf_le_right).symm
      _ = S.relIndex P * (P : Subgroup G).index := by rw [Subgroup.inf_relIndex_right]
  have hcoprime : (p ^ k).Coprime (P : Subgroup G).index :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr P.not_dvd_index)
  rw [horbit]
  exact hcoprime.dvd_of_dvd_mul_right (hdvd.trans hsplit)

theorem prime_pow_le_card_orbit_of_sylow (P : Sylow p G)
    (hdvd : p ^ k ∣ Nat.card Ω) (x : Ω) :
    p ^ k ≤ Nat.card (MulAction.orbit P x) := by
  have : Nonempty (MulAction.orbit P x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  exact Nat.le_of_dvd Nat.card_pos (prime_pow_dvd_card_orbit_of_sylow P hdvd x)

theorem card_orbitRel_quotient_le_div_of_sylow (P : Sylow p G)
    (hdvd : p ^ k ∣ Nat.card Ω) :
    Nat.card (MulAction.orbitRel.Quotient P Ω) ≤ Nat.card Ω / p ^ k := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient P Ω)
  rw [Nat.le_div_iff_mul_le (pow_pos (Fact.out : p.Prime).pos k)]
  calc Nat.card (MulAction.orbitRel.Quotient P Ω) * p ^ k
      = ∑ _ω : MulAction.orbitRel.Quotient P Ω, p ^ k := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ ω : MulAction.orbitRel.Quotient P Ω, Nat.card (MulAction.orbit P ω.out) :=
        Finset.sum_le_sum fun ω _ => prime_pow_le_card_orbit_of_sylow P hdvd ω.out
    _ = Nat.card (Σ ω : MulAction.orbitRel.Quotient P Ω, MulAction.orbit P ω.out) :=
        Nat.card_sigma.symm
    _ = Nat.card Ω := Nat.card_congr (MulAction.selfEquivSigmaOrbits P Ω).symm

end Erdos1162
end M892

section M909
namespace Erdos1162

private theorem quartet_residual_counts {s : ℕ} (hs : 3 ≤ s)
    (hOdd : ∀ p e : ℕ, p.Prime → p ≠ 2 → 5 ≤ p ^ e → ¬ p ^ e ∣ s)
    (hTwo : ∀ k : ℕ, 3 ≤ k → s ≠ 2 ^ k) (h24 : ¬ 24 ∣ s) :
    s = 3 ∨ s = 4 ∨ s = 6 ∨ s = 12 := by
  obtain ⟨k, m, hm, hsplit⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : s ≠ 0) 2 (by decide)
  have hms : m ∣ s := by
    rw [hsplit]
    exact dvd_mul_left m (2 ^ k)
  have prime_eq_three {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : p = 3 := by
    have hp₂ : p ≠ 2 := by
      rintro rfl
      exact hm hpm
    have hlt : p < 5 := by
      by_contra! hle
      exact hOdd p 1 hp hp₂ (by simpa only [pow_one] using hle)
        (by simpa only [pow_one] using hpm.trans hms)
    have hp₄ : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have hmin := hp.two_le
    omega
  have hmCases : m = 1 ∨ m = 3 := by
    by_cases hm₁ : m = 1
    · exact Or.inl hm₁
    right
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm₁
    have hthree : 3 ∣ m := by simpa only [prime_eq_three hp hpm] using hpm
    obtain ⟨t, ht⟩ := hthree
    have ht₁ : t = 1 := by
      by_contra ht₁
      obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht₁
      have hqm : q ∣ m := by
        rw [ht]
        exact hqt.mul_left 3
      have hthree_t : 3 ∣ t := by simpa only [prime_eq_three hq hqm] using hqt
      have h₉ : 3 ^ 2 ∣ m := by
        rw [ht, pow_two]
        exact mul_dvd_mul_left 3 hthree_t
      exact hOdd 3 2 Nat.prime_three (by decide) (by decide) (h₉.trans hms)
    simpa only [ht₁, mul_one] using ht
  rcases hmCases with hm₁ | hm₃
  · have hsPow : s = 2 ^ k := by simpa only [hm₁, mul_one] using hsplit
    have hk : k < 3 := by
      by_contra! hle
      exact hTwo k hle hsPow
    interval_cases k <;> norm_num at hsPow <;> omega
  · have hsThree : s = 2 ^ k * 3 := by simpa only [hm₃] using hsplit
    have hk : k < 3 := by
      by_contra! hle
      apply h24
      rw [hsThree, show (24 : ℕ) = 2 ^ 3 * 3 by decide]
      exact mul_dvd_mul_right (pow_dvd_pow 2 hle) 3
    interval_cases k <;> norm_num at hsThree <;> omega

theorem quartet_residual_counts_of_not_dvd_twelve {s : ℕ} (hs : 3 ≤ s)
    (hOdd : ∀ p e : ℕ, p.Prime → p ≠ 2 → 5 ≤ p ^ e → ¬ p ^ e ∣ s)
    (hTwo : ∀ k : ℕ, 3 ≤ k → s ≠ 2 ^ k) (h12 : ¬ 12 ∣ s) :
    s = 3 ∨ s = 4 ∨ s = 6 := by
  have h24 : ¬ 24 ∣ s := fun h => h12 ((by decide : 12 ∣ 24).trans h)
  rcases quartet_residual_counts hs hOdd hTwo h24 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · subst s
    exact (h12 (dvd_refl 12)).elim

end Erdos1162
end M909

section M930
open Equiv

namespace Erdos1162

private theorem card_centralizer_of_orderOf_eq_prime {p : ℕ} (hp : p.Prime) (σ : Perm (Fin p))
    (hσ : orderOf σ = p) : Nat.card (Subgroup.centralizer ({σ} : Set (Perm (Fin p)))) = p := by
  have hcard : Fintype.card (Fin p) = p := Fintype.card_fin p
  have hcyc : σ.IsCycle :=
    Perm.isCycle_of_prime_order'' (by rw [hcard]; exact hp) (hσ.trans hcard.symm)
  have hsupp : σ.support.card = p := hcyc.orderOf.symm.trans hσ
  rw [Perm.nat_card_centralizer, hcyc.cycleType, hsupp, hcard]
  simp

theorem centralizer_eq_self_of_card_eq_prime {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (C : Subgroup G) (hC : Nat.card C = p) : Subgroup.centralizer (C : Set G) = C := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC ▸ dvd_rfl)
  have hgG : orderOf (g : G) = p := (Subgroup.orderOf_coe g).trans hg
  have hzp : Subgroup.zpowers (g : G) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
      (by rw [Nat.card_zpowers, hgG, hC])
  let φ := MulAction.toPermHom G (Fin p)
  have hφ : Function.Injective φ := MulAction.toPerm_injective
  have hφg : orderOf (φ g) = p := (orderOf_injective φ hφ g).trans hgG
  have hmap : (Subgroup.centralizer (C : Set G)).map φ ≤ Subgroup.centralizer {φ g} := by
    rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ rfl
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hx g g.2]
  have hsmall : Nat.card (Subgroup.centralizer (C : Set G)) ≤ p :=
    calc Nat.card (Subgroup.centralizer (C : Set G))
        = Nat.card ((Subgroup.centralizer (C : Set G)).map φ) :=
          (Subgroup.card_map_of_injective hφ).symm
      _ ≤ Nat.card (Subgroup.centralizer {φ g}) := Subgroup.card_le_of_le hmap
      _ = p := card_centralizer_of_orderOf_eq_prime hp _ hφg
  have hself : C ≤ Subgroup.centralizer (C : Set G) := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    rw [← hzp] at hx hy
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (Commute.zpow_zpow_self (g : G) b a).eq
  exact (Subgroup.eq_of_le_of_card_ge hself (hsmall.trans hC.ge)).symm

theorem card_normalizer_le_of_card_eq_prime {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (C : Subgroup G) (hC : Nat.card C = p) :
    Nat.card (Subgroup.normalizer (C : Set G)) ≤ p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic C := isCyclic_of_prime_card hC
  have hauto : Nat.card (MulAut C) = p - 1 := by
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  have : Finite (MulAut C) := Nat.finite_of_card_ne_zero (by rw [hauto]; have := hp.two_le; omega)
  let ψ := C.normalizerMonoidHom
  have hker : Nat.card ψ.ker ≤ p := by
    have hmem (x : ψ.ker) : ((x : Subgroup.normalizer (C : Set G)) : G) ∈
        Subgroup.centralizer (C : Set G) := by
      have h : (x : Subgroup.normalizer (C : Set G)) ∈
          (Subgroup.centralizer (C : Set G)).subgroupOf (Subgroup.normalizer (C : Set G)) := by
        rw [← Subgroup.normalizerMonoidHom_ker]
        exact x.2
      exact Subgroup.mem_subgroupOf.mp h
    have hembed : Function.Injective
        (fun x : ψ.ker => (⟨_, hmem x⟩ : Subgroup.centralizer (C : Set G))) :=
      fun x y hxy => Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
    calc Nat.card ψ.ker ≤ Nat.card (Subgroup.centralizer (C : Set G)) :=
          Nat.card_le_card_of_injective _ hembed
      _ = p := by rw [centralizer_eq_self_of_card_eq_prime hp C hC, hC]
  have hrange : Nat.card ψ.range ≤ p - 1 := hauto ▸ Subgroup.card_le_card_group _
  have hsplit := ψ.ker.card_mul_index
  rw [Subgroup.index_ker] at hsplit
  rw [← hsplit]
  exact Nat.mul_le_mul hker hrange

end Erdos1162
end M930

section M932
open scoped BigOperators commutatorElement

namespace Erdos1162

theorem ker_le_of_eq_on_commutator {G U : Type*} [Group G] [Group U]
    (hcenter : ∀ a : U, (∀ b : U, Commute a b) → a = 1)
    (f g : G →* U) (hg : Function.Surjective g)
    (h : ∀ x ∈ commutator G, f x = g x) : f.ker ≤ g.ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply hcenter
  intro a
  obtain ⟨y,rfl⟩ := hg a
  have hm : ⁅x,y⁆ ∈ commutator G := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have he := h ⁅x,y⁆ hm
  rw [map_commutatorElement,map_commutatorElement,MonoidHom.mem_ker.mp hx] at he
  apply commutatorElement_eq_one_iff_commute.mp
  simpa [commutatorElement_def] using he.symm

theorem card_epimorphisms_le_commutator_characters {G U C : Type*}
    [Group G] [Group U] [Group C] [Finite G] [Finite U] [Finite C]
    (P : Subgroup U) (hP : commutator U ≤ P) (e : P ≃* C)
    (hcenter : ∀ a : U, (∀ b : U, Commute a b) → a = 1) :
    Nat.card {f : G →* U // Function.Surjective f} ≤
      Nat.card (commutator G →* C) * Nat.card (U ≃* U) := by
  classical
  let : Finite (G →* U) := Finite.of_injective (fun f : G →* U => (f : G → U)) DFunLike.coe_injective
  let E := {f : G →* U // Function.Surjective f}
  let D := commutator G
  let : Finite (D →* C) := Finite.of_injective (fun f : D →* C => (f : D → C)) DFunLike.coe_injective
  let : Fintype (D →* C) := Fintype.ofFinite _
  let restrict (f : E) : D →* C := e.toMonoidHom.comp ((f.val.comp D.subtype).codRestrict P (fun x => by
    apply hP
    rw [← map_commutator_of_surjective f.property]
    exact ⟨x.val,x.property,rfl⟩))
  have hker {f g : E} (h : restrict f = restrict g) : f.val.ker = g.val.ker := by
    have he (x : G) (hx : x ∈ D) : f.val x = g.val x := by
      have hi := e.injective (DFunLike.congr_fun h (⟨x,hx⟩ : D))
      exact congrArg Subtype.val hi
    exact le_antisymm (ker_le_of_eq_on_commutator hcenter f.val g.val g.property he)
      (ker_le_of_eq_on_commutator hcenter g.val f.val f.property (fun x hx => (he x hx).symm))
  have hcount (c : D →* C) : Nat.card {f : E // restrict f = c} ≤ Nat.card (U ≃* U) := by
    let X := {f : E // restrict f = c}
    by_cases hX : Nonempty X
    · obtain ⟨f⟩ := hX
      let a (g : X) : U ≃* U :=
        ((QuotientGroup.quotientKerEquivOfSurjective f.val.val f.val.property).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (hker (f.property.trans g.property.symm)))).trans
            (QuotientGroup.quotientKerEquivOfSurjective g.val.val g.val.property)
      have ha (g : X) (x : G) : a g (f.val.val x) = g.val.val x := by
        let F := QuotientGroup.quotientKerEquivOfSurjective f.val.val f.val.property
        have hF : F.symm (f.val.val x) = QuotientGroup.mk' f.val.val.ker x := by
          apply F.injective
          rw [F.apply_symm_apply]
          rfl
        change (QuotientGroup.quotientKerEquivOfSurjective g.val.val g.val.property)
          ((QuotientGroup.quotientMulEquivOfEq (hker (f.property.trans g.property.symm))) (F.symm (f.val.val x))) = g.val.val x
        rw [hF]
        rfl
      apply Nat.card_le_card_of_injective a
      intro g k h
      apply Subtype.ext
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      rw [← ha g x, ← ha k x,h]
    · let noEpic (f : X) : U ≃* U := (hX ⟨f⟩).elim
      exact Nat.card_le_card_of_injective noEpic (fun f _ _ => (hX ⟨f⟩).elim)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv restrict),Nat.card_sigma]
  apply (Finset.sum_le_sum (fun c _ => hcount c)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  rfl

end Erdos1162
end M932

section M935
open Equiv MulAction

namespace Erdos1162

theorem prime_degree_sylow_card {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    [IsPretransitive G (Fin p)] (P : Sylow p G) : Nat.card P = p := by
  have hp : p.Prime := Fact.out
  have hd : Nat.card G ∣ p.factorial := by
    simpa only [Nat.card_perm,Nat.card_fin] using
      Subgroup.card_dvd_of_injective (MulAction.toPermHom G (Fin p)) MulAction.toPerm_injective
  let x : Fin p := ⟨0,hp.pos⟩
  have hdiv : p ∣ Nat.card G := by
    have h := (stabilizer G x).index_dvd_card
    rwa [index_stabilizer_of_transitive,Nat.card_fin] at h
  have hfac : p.factorial.factorization p = 1 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hnot : ¬p ∣ n.factorial := by
      intro h
      have hle := hp.dvd_factorial.mp h
      omega
    have hz : n.factorial.factorization p = 0 := by
      have hone := (hp.dvd_iff_one_le_factorization n.factorial_ne_zero).not.mp hnot
      omega
    calc
      p.factorial.factorization p = (p*n.factorial).factorization p := by
        rw [hn,Nat.factorial_succ]
      _ = 1 := by
        rw [Nat.factorization_mul hp.ne_zero n.factorial_ne_zero,Finsupp.add_apply,
          hp.factorization_self,hz,add_zero]
  have hval : (Nat.card G).factorization p = 1 := by
    have hhi := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' p.factorial_ne_zero).mpr hd p
    have hlo := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hdiv
    omega
  rw [P.card_eq_multiplicity,hval,pow_one]

theorem prime_sylow_two_mul_le_normalizer {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G] (P : Sylow p G)
    (hP : Nat.card P = p) : 2*p ≤ Nat.card (Subgroup.normalizer (P : Set G)) := by
  let N := Subgroup.normalizer (P : Set G)
  have hPN : (P : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hlt : p < Nat.card N := by
    by_contra! h
    have he : (P : Subgroup G) = N := Subgroup.eq_of_le_of_card_ge hPN (h.trans_eq hP.symm)
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hc : N ≤ Subgroup.centralizer (P : Set G) := by
      rw [← he]
      exact Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
    have hs : Function.Surjective ((MonoidHom.transferSylow P hc).domRestrict (P : Subgroup G)) := by
      exact (MonoidHom.transferSylow_domRestrict_eq_pow P hc).symm ▸
        (P.isPGroup.powEquiv' P.not_dvd_index).surjective
    have ht : Function.Surjective (MonoidHom.transferSylow P hc) := by
      intro x
      obtain ⟨y,hy⟩ := hs x
      exact ⟨y.val,hy⟩
    let : Group.IsPerfect P := Group.IsPerfect.ofSurjective ht
    let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
      (hP.symm ▸ (Fact.out : p.Prime).one_lt)
    exact Group.IsPerfect.not_isMulCommutative P inferInstance
  obtain ⟨k,hk⟩ := hP ▸ Subgroup.card_dvd_of_le hPN
  have hk2 : 2 ≤ k := by
    by_contra! hn
    apply (not_le_of_gt hlt)
    rw [hk]
    simpa using Nat.mul_le_mul_left p (show k ≤ 1 by omega)
  rw [hk,mul_comm 2 p]
  exact Nat.mul_le_mul_left p hk2

end Erdos1162
end M935

section M945
open scoped commutatorElement

namespace Erdos1162

private abbrev p945_A := alternatingGroup (Fin 4)
private abbrev p945_V := alternatingGroup.kleinFour (Fin 4)

private instance : p945_V.Normal := alternatingGroup.normal_kleinFour (by simp)

private theorem card_alternatingFour : Nat.card p945_A = 12 :=
  alternatingGroup.card_of_card_eq_four (by simp)

private theorem card_alternatingFour_klein : Nat.card p945_V = 4 :=
  alternatingGroup.kleinFour_card_of_card_eq_four (by simp)

private theorem index_alternatingFour_klein : p945_V.index = 3 := by
  rw [Subgroup.index_eq_card_div,card_alternatingFour,card_alternatingFour_klein]

private theorem centralizer_alternatingFour_klein_le :
    Subgroup.centralizer (p945_V : Set p945_A) ≤ p945_V := by
  let C := Subgroup.centralizer (p945_V : Set p945_A)
  let : IsKleinFour p945_V := alternatingGroup.kleinFour_isKleinFour (by simp)
  let : IsMulCommutative p945_V := IsKleinFour.isMulCommutative
  have hVC : p945_V ≤ C := Subgroup.le_centralizer p945_V
  have hdiv : C.index ∣ 3 := index_alternatingFour_klein ▸ Subgroup.index_dvd_of_le hVC
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
  · have hv := Subgroup.centralizer_eq_top_iff_subset.mp (Subgroup.index_eq_one.mp h)
    rw [alternatingGroup.center_eq_bot (by simp)] at hv
    have hbot : p945_V = ⊥ := eq_bot_iff.mpr hv
    have hc := card_alternatingFour_klein
    rw [hbot,Subgroup.card_bot] at hc
    omega
  · have hc := C.index_mul_card
    rw [h,card_alternatingFour] at hc
    have hc' : Nat.card C = 4 := by omega
    exact (Subgroup.eq_of_le_of_card_ge hVC (by rw [hc',card_alternatingFour_klein])).ge

private theorem alternatingFour_normal_card_ne_two (N : Subgroup p945_A) [N.Normal] :
    Nat.card N ≠ 2 := by
  intro h
  obtain ⟨x,hx,hunique⟩ := (Nat.card_eq_two_iff' (1 : N)).mp h
  have hc : x.val ∈ Subgroup.center p945_A := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    let c := MulAut.conjNormal (H := N) g
    have hne : c x ≠ 1 := fun he => hx (c.injective (he.trans (map_one c).symm))
    have he := congrArg Subtype.val (hunique (c x) hne)
    change g*x.val*g⁻¹ = x.val at he
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (·*g) he
  rw [alternatingGroup.center_eq_bot (by simp)] at hc
  exact hx (Subtype.ext (Subgroup.mem_bot.mp hc))

private theorem alternatingFour_klein_le_of_normal_ne_bot
    (N : Subgroup p945_A) [N.Normal] (hN : N ≠ ⊥) : p945_V ≤ N := by
  have hmeet : N ⊓ p945_V ≠ ⊥ := by
    intro h
    have hcomm : ⁅N,p945_V⁆ = ⊥ := by
      rw [eq_bot_iff,← h]
      exact Subgroup.commutator_le_inf (H₁ := N) (H₂ := p945_V)
    have hle := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm).trans
      centralizer_alternatingFour_klein_le
    exact hN ((inf_eq_left.mpr hle).symm.trans h)
  have hle : N ⊓ p945_V ≤ p945_V := inf_le_right
  have hd : Nat.card (N ⊓ p945_V : Subgroup p945_A) ∣ 4 := by
    simpa only [card_alternatingFour_klein] using Subgroup.card_dvd_of_le hle
  have hlo := (N ⊓ p945_V).one_lt_card_iff_ne_bot.mpr hmeet
  have hhi := Nat.le_of_dvd (by decide) hd
  have hne := alternatingFour_normal_card_ne_two (N ⊓ p945_V)
  have hcard : Nat.card (N ⊓ p945_V : Subgroup p945_A) = 4 := by
    interval_cases h : Nat.card (N ⊓ p945_V : Subgroup p945_A) <;> omega
  have he := Subgroup.eq_of_le_of_card_ge hle (by rw [card_alternatingFour_klein,hcard])
  exact he ▸ (show N ⊓ p945_V ≤ N from inf_le_left)

private theorem alternatingFour_klein_le_commutator :
    p945_V ≤ ⁅(⊤ : Subgroup p945_A),p945_V⁆ := by
  apply alternatingFour_klein_le_of_normal_ne_bot
  intro h
  have hv : (⊤ : Subgroup p945_A) ≤ p945_V := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h).trans
    centralizer_alternatingFour_klein_le
  have hi := index_alternatingFour_klein
  rw [top_unique hv,Subgroup.index_top] at hi
  omega

theorem alternating_four_ternary_quotient :
    ∃ π : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3), Function.Surjective π ∧
      (∀ N : Subgroup (alternatingGroup (Fin 4)), N.Normal → N ≠ ⊥ → π.ker ≤ N) ∧
      π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : (p945_A ⧸ p945_V) ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq (p945_V.index_eq_card.symm.trans index_alternatingFour_klein)
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
  let π := e.toMonoidHom.comp (QuotientGroup.mk' p945_V)
  have hker : π.ker = p945_V := by
    ext g
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' p945_V g) = 1 ↔ g ∈ p945_V
    rw [e.map_eq_one_iff,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  refine ⟨π,e.surjective.comp (QuotientGroup.mk'_surjective p945_V),?_⟩
  rw [hker]
  refine ⟨fun N hN hne => ?_,alternatingFour_klein_le_commutator⟩
  let : N.Normal := hN
  exact alternatingFour_klein_le_of_normal_ne_bot N hne

end Erdos1162
end M945

section M975
open scoped commutatorElement

namespace Erdos1162

theorem exists_joint_kernel_element_of_selfCentralizing_minimal
    {G U I : Type} [Group G] [Finite G] [Group U] [Finite U] [Finite I]
    {R : I → Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
    (V : Subgroup U) [V.Normal] (hV : V ≠ ⊥)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → V ≤ N)
    (hcent : Subgroup.centralizer (V : Set U) ≤ V)
    (ρ : ∀ i, G →* R i) (hsmall : ∀ i, Nat.card (R i) < Nat.card U)
    (f : G →* U) (hf : Function.Surjective f)
    (B : Subgroup G) [B.Normal] (hVB : V ≤ B.map f) :
    ∃ g ∈ B, (∀ i, ρ i g = 1) ∧ f g ≠ 1 := by
  classical
  by_contra hnone
  let : Fintype I := Fintype.ofFinite I
  let K (s : Finset I) : Subgroup G := B ⊓ ⨅ i : {i // i ∈ s}, (ρ i.val).ker
  have hK (s : Finset I) : (K s).Normal := by
    let : (⨅ i : {i // i ∈ s}, (ρ i.val).ker).Normal :=
      Subgroup.normal_iInf_normal (fun _ => inferInstance)
    exact Subgroup.normal_inf_normal _ _
  let S := (Finset.univ : Finset (Finset I)).filter (fun s => K s ≤ f.ker)
  have hu : (Finset.univ : Finset I) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro g hg
    apply MonoidHom.mem_ker.mpr
    by_contra hfg
    apply hnone
    refine ⟨g,hg.1,fun i => ?_,hfg⟩
    exact MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hg.2 ⟨i,Finset.mem_univ _⟩)
  obtain ⟨s,hs,hminimal⟩ := Finset.exists_min_image S Finset.card ⟨_,hu⟩
  have hs' : K s ≤ f.ker := (Finset.mem_filter.mp hs).2
  have hpos : s.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨v,hv1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hV
    obtain ⟨g,hgB,hg⟩ := hVB v.property
    have hk : g ∈ K s := by
      refine ⟨hgB,Subgroup.mem_iInf.mpr ?_⟩
      intro i
      exact False.elim (by simpa only [he,Finset.notMem_empty] using i.property)
    exact hv1 (Subtype.ext (hg.symm.trans (MonoidHom.mem_ker.mp (hs' hk))))
  obtain ⟨i,hi⟩ := hpos
  let L := K (s.erase i)
  have hL : L.Normal := hK _
  have hnot : ¬ L ≤ f.ker := by
    intro h
    have hl : s.erase i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact (not_lt_of_ge (hminimal _ hl)) (Finset.card_erase_lt_of_mem hi)
  have hN : L.map f ≠ ⊥ := by
    intro hb
    apply hnot
    intro g hg
    exact Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem f hg)
  have hVL : V ≤ L.map f := hmin _ (hL.map f hf) hN
  have hmeet : L ⊓ (ρ i).ker ≤ f.ker := by
    intro g hg
    apply hs'
    refine ⟨hg.1.1,Subgroup.mem_iInf.mpr ?_⟩
    intro j
    by_cases hj : j.val = i
    · rw [hj]
      exact hg.2
    · exact Subgroup.mem_iInf.mp hg.1.2 ⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩
  have hcoord : (ρ i).ker ≤ V.comap f := by
    intro g hg
    apply hcent
    apply Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr
    intro v hv
    obtain ⟨a,ha,rfl⟩ := hVL hv
    rw [← map_commutatorElement]
    apply MonoidHom.mem_ker.mp
    apply hmeet
    constructor
    · rw [commutatorElement_def]
      exact L.mul_mem (hL.conj_mem a ha g) (L.inv_mem ha)
    · change ⁅g,a⁆ ∈ (ρ i).ker
      rw [MonoidHom.mem_ker,map_commutatorElement,MonoidHom.mem_ker.mp hg,commutatorElement_def]
      simp
  let A := L ⊓ V.comap f
  let Q := G ⧸ (ρ i).ker
  let q : Q →* U ⧸ V := QuotientGroup.lift (ρ i).ker ((QuotientGroup.mk' V).comp f)
    (fun _ hg => (QuotientGroup.eq_one_iff _).mpr (hcoord hg))
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨g,hg⟩ := ((QuotientGroup.mk'_surjective V).comp hf) v
    exact ⟨QuotientGroup.mk' _ g,hg⟩
  let a : A →* V := (f.comp A.subtype).codRestrict V (fun g => g.property.2)
  have ha : Function.Surjective a := by
    intro v
    obtain ⟨g,hg,he⟩ := hVL v.property
    exact ⟨⟨g,hg,show f g ∈ V from he ▸ v.property⟩,Subtype.ext he⟩
  let b : A →* q.ker :=
    ((QuotientGroup.mk' (ρ i).ker).comp A.subtype).codRestrict q.ker (fun g =>
      MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr g.property.2))
  have hb : b.ker ≤ a.ker := by
    intro g hg
    have hgb : (QuotientGroup.mk' (ρ i).ker) g.val = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    have hgρ : g.val ∈ (ρ i).ker := (QuotientGroup.eq_one_iff _).mp hgb
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact MonoidHom.mem_ker.mp (hmeet ⟨g.property.1,hgρ⟩)
  let a' := QuotientGroup.lift b.ker a (fun g hg => MonoidHom.mem_ker.mp (hb hg))
  have ha' : Function.Surjective a' := by
    intro v
    obtain ⟨g,rfl⟩ := ha v
    exact ⟨QuotientGroup.mk' _ g,rfl⟩
  have hVcard : Nat.card V ≤ Nat.card q.ker :=
    (Nat.card_le_card_of_surjective a' ha').trans
      (Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective b))
  have hUQ : Nat.card U ≤ Nat.card Q := by
    change Nat.card U ≤ Nat.card (G ⧸ (ρ i).ker)
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup V,
      Subgroup.card_eq_card_quotient_mul_card_subgroup q.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv]
    exact Nat.mul_le_mul_left _ hVcard
  have hQR : Nat.card Q ≤ Nat.card (R i) :=
    Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective (ρ i))
  exact (not_le_of_gt (hsmall i)) (hUQ.trans hQR)

def affineComparatorKernel (G R : Type) [Group G] [Group R] : Subgroup G :=
  ⨅ ρ : G →* R, ρ.ker

theorem affineComparatorKernel_map_inf {G U R : Type} [Group G] [Finite G]
    [Group U] [Finite U] [Group R] [Finite R]
    (V : Subgroup U) [V.Normal] (hV : V ≠ ⊥)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → V ≤ N)
    (hcent : Subgroup.centralizer (V : Set U) ≤ V)
    (π : U →* R) (hπ : π.ker = V) (hsmall : Nat.card R < Nat.card U)
    (f : G →* U) (hf : Function.Surjective f)
    (B : Subgroup G) [B.Normal] (hVB : V ≤ B.map f) :
    (B ⊓ affineComparatorKernel G R).map f = V := by
  let F := affineComparatorKernel G R
  let : F.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  let : Finite (G →* R) := Finite.of_injective
    (fun a : G →* R => (a : G → R)) DFunLike.coe_injective
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    rw [← hπ]
    exact Subgroup.mem_iInf.mp hg.2 (π.comp f)
  · apply hmin _ ((Subgroup.normal_inf_normal B F).map f hf)
    obtain ⟨g,hgB,hg,hne⟩ := exists_joint_kernel_element_of_selfCentralizing_minimal
      V hV hmin hcent (fun ρ : G →* R => ρ) (fun _ => hsmall) f hf B hVB
    have hmem : g ∈ B ⊓ F := ⟨hgB,Subgroup.mem_iInf.mpr (fun ρ =>
      MonoidHom.mem_ker.mpr (hg ρ))⟩
    intro hb
    exact hne (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem f hmem))

end Erdos1162
end M975

section M977
open Equiv

namespace Erdos1162

abbrev TernaryPlane := Fin 2 → ZMod 3

private def inversePairLabel (x : TernaryPlane) : Fin 4 :=
  if x 0 = 0 then 0 else if x 1 = 0 then 1 else if x 0 = x 1 then 2 else 3

private def pairRepresentative : Fin 4 → TernaryPlane
  | 0 => ![0,1]
  | 1 => ![1,0]
  | 2 => ![1,1]
  | 3 => ![1,2]

private theorem pairRepresentative_ne_zero : ∀ i, pairRepresentative i ≠ 0 := by decide

private theorem inversePairLabel_representative : ∀ i, inversePairLabel (pairRepresentative i) = i := by
  decide

private theorem inversePairLabel_eq_iff : ∀ x y : TernaryPlane,
    x ≠ 0 → y ≠ 0 → (inversePairLabel x = inversePairLabel y ↔ x = y ∨ x = -y) := by
  decide

private theorem inversePairLabel_map_aux (f : AddAut TernaryPlane) (x y : TernaryPlane)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : inversePairLabel x = inversePairLabel y) :
    inversePairLabel (f x) = inversePairLabel (f y) := by
  apply (inversePairLabel_eq_iff _ _ (f.map_ne_zero_iff.mpr hx) (f.map_ne_zero_iff.mpr hy)).mpr
  rcases (inversePairLabel_eq_iff x y hx hy).mp h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by rw [h,map_neg])

private theorem inversePairLabel_map (f : AddAut TernaryPlane) {x : TernaryPlane} (hx : x ≠ 0) :
    inversePairLabel (f (pairRepresentative (inversePairLabel x))) = inversePairLabel (f x) :=
  inversePairLabel_map_aux f _ x (pairRepresentative_ne_zero _) hx (inversePairLabel_representative _)

private def planeProjectivePerm (f : AddAut TernaryPlane) : Perm (Fin 4) where
  toFun i := inversePairLabel (f (pairRepresentative i))
  invFun i := inversePairLabel (f.symm (pairRepresentative i))
  left_inv i := by
    change inversePairLabel (f.symm (pairRepresentative
      (inversePairLabel (f (pairRepresentative i))))) = i
    rw [inversePairLabel_map f.symm (f.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i)),
      f.symm_apply_apply,inversePairLabel_representative]
  right_inv i := by
    change inversePairLabel (f (pairRepresentative
      (inversePairLabel (f.symm (pairRepresentative i))))) = i
    rw [inversePairLabel_map f (f.symm.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i)),
      f.apply_symm_apply,inversePairLabel_representative]

abbrev TernaryPlaneAut := Multiplicative (AddAut TernaryPlane)

def ternaryPlaneProjectiveAction : TernaryPlaneAut →* Perm (Fin 4) where
  toFun f := planeProjectivePerm f.toAdd
  map_one' := by
    apply Equiv.ext
    intro i
    exact inversePairLabel_representative i
  map_mul' f g := by
    apply Equiv.ext
    intro i
    change inversePairLabel (f.toAdd (g.toAdd (pairRepresentative i))) =
      inversePairLabel (f.toAdd (pairRepresentative (inversePairLabel (g.toAdd (pairRepresentative i)))))
    symm
    exact inversePairLabel_map f.toAdd (g.toAdd.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i))

private def ternaryNegation : TernaryPlaneAut := Multiplicative.ofAdd (AddEquiv.neg _)

private theorem ternary_basis_sum (x : TernaryPlane) :
    x = (x 0).val • pairRepresentative 1 + (x 1).val • pairRepresentative 0 := by
  funext i
  fin_cases i <;> simp [pairRepresentative,nsmul_eq_mul]

private theorem ternary_equal_on_basis (f g : AddAut TernaryPlane)
    (h₀ : f (pairRepresentative 0) = g (pairRepresentative 0))
    (h₁ : f (pairRepresentative 1) = g (pairRepresentative 1)) : f = g := by
  ext x
  conv_lhs => rw [ternary_basis_sum x]
  conv_rhs => rw [ternary_basis_sum x]
  rw [map_add,map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,h₀,h₁]

private theorem ternary_same_sign_of_preserve_sum (a b : TernaryPlane)
    (ha : a = pairRepresentative 0 ∨ a = -pairRepresentative 0)
    (hb : b = pairRepresentative 1 ∨ b = -pairRepresentative 1)
    (hab : a+b = pairRepresentative 2 ∨ a+b = -pairRepresentative 2) :
    (a = pairRepresentative 0 ∧ b = pairRepresentative 1) ∨
      (a = -pairRepresentative 0 ∧ b = -pairRepresentative 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl,rfl⟩
  · exfalso
    revert hab
    decide
  · exfalso
    revert hab
    decide
  · exact Or.inr ⟨rfl,rfl⟩

private theorem eq_one_or_negation_of_mem_ker (f : ternaryPlaneProjectiveAction.ker) :
    f.val = 1 ∨ f.val = ternaryNegation := by
  have h (i : Fin 4) : f.val.toAdd (pairRepresentative i) = pairRepresentative i ∨
      f.val.toAdd (pairRepresentative i) = -pairRepresentative i := by
    apply (inversePairLabel_eq_iff _ _ (f.val.toAdd.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i))
      (pairRepresentative_ne_zero i)).mp
    rw [inversePairLabel_representative]
    change ternaryPlaneProjectiveAction f.val i = i
    exact (congrArg (fun g : Perm (Fin 4) => g i) (MonoidHom.mem_ker.mp f.property)).trans rfl
  have hsum : pairRepresentative 0 + pairRepresentative 1 = pairRepresentative 2 := by decide
  have hsign := ternary_same_sign_of_preserve_sum _ _ (h 0) (h 1)
    (by simpa only [← map_add,hsum] using h 2)
  rcases hsign with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (ternary_equal_on_basis _ _ h.1 h.2))
  · exact Or.inr (Multiplicative.toAdd.injective (ternary_equal_on_basis _ _ h.1 h.2))

theorem ternaryPlaneProjectiveAction_kernel :
    ternaryPlaneProjectiveAction.ker ≤ Subgroup.center TernaryPlaneAut ∧
      Nat.card ternaryPlaneProjectiveAction.ker ≤ 2 := by
  classical
  constructor
  · intro f hf
    have he : f = 1 ∨ f = ternaryNegation := eq_one_or_negation_of_mem_ker ⟨f,hf⟩
    rcases he with he | he
    · simpa only [he] using (Subgroup.center TernaryPlaneAut).one_mem
    · rw [he]
      apply Subgroup.mem_center_iff.mpr
      intro g
      apply Multiplicative.toAdd.injective
      apply AddEquiv.ext
      intro x
      change g.toAdd (-x) = -g.toAdd x
      exact map_neg g.toAdd x
  · let f (g : ternaryPlaneProjectiveAction.ker) : Fin 2 := if g.val = 1 then 0 else 1
    have hf : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      change (if a.val = 1 then (0 : Fin 2) else 1) =
        (if b.val = 1 then 0 else 1) at he
      rcases eq_one_or_negation_of_mem_ker a with ha|ha <;>
        rcases eq_one_or_negation_of_mem_ker b with hb|hb
      · exact ha.trans hb.symm
      · by_contra hne
        have hb' : b.val ≠ 1 := fun h => hne (ha.trans h.symm)
        simp [ha,hb'] at he
      · by_contra hne
        have ha' : a.val ≠ 1 := fun h => hne (h.trans hb.symm)
        simp [ha',hb] at he
      · exact ha.trans hb.symm
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

end Erdos1162
end M977

section M989
open Equiv
open scoped IsMulCommutative

namespace Erdos1162.InversePairComparison

private abbrev Nonidentity (A : Type) [One A] := {a : A // a ≠ 1}

private def inverseSetoid (A : Type) [Group A] : Setoid (Nonidentity A) where
  r a b := a.val = b.val ∨ a.val = b.val⁻¹
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro a b (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by simpa using congrArg Inv.inv h.symm)
    · rintro a b c (h | h) (k | k)
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (h.trans (congrArg Inv.inv k))
      · exact Or.inl (by simpa using h.trans (congrArg Inv.inv k))

private abbrev Pairs (A : Type) [Group A] := Quotient (inverseSetoid A)

private def pairOf {A : Type} [Group A] (a : Nonidentity A) : Pairs A := Quotient.mk (inverseSetoid A) a

private def invNonidentity {A : Type} [Group A] (a : Nonidentity A) : Nonidentity A :=
  ⟨a.val⁻¹, fun h => a.property (inv_eq_one.mp h)⟩

private theorem inversePair_card {A : Type} [Group A] [Finite A]
    (hno : ∀ a : A, a = a⁻¹ → a = 1) : Nat.card (Pairs A) = (Nat.card A-1)/2 := by
  classical
  let : Finite (Pairs A) :=
    Finite.of_surjective pairOf (fun z => Quotient.inductionOn z (fun a => ⟨a,rfl⟩))
  let : Fintype (Pairs A) := Fintype.ofFinite _
  have hfibre (x : Pairs A) : Nat.card {a : Nonidentity A // pairOf a = x} = 2 := by
    refine Quotient.inductionOn x fun a => ?_
    change Nat.card {a' : Nonidentity A // pairOf a' = pairOf a} = 2
    let f (b : Bool) : {a' : Nonidentity A // pairOf a' = pairOf a} :=
      if b then ⟨invNonidentity a, Quotient.sound (s := inverseSetoid A) (Or.inr rfl)⟩ else ⟨a,rfl⟩
    have hneq : invNonidentity a ≠ a := fun he =>
      a.property (hno a.val (congrArg Subtype.val he).symm)
    have hi : Function.Injective f := by
      intro b c h
      cases b <;> cases c
      · rfl
      · exact False.elim (hneq (congrArg Subtype.val h).symm)
      · exact False.elim (hneq (congrArg Subtype.val h))
      · rfl
    have hs : Function.Surjective f := by
      rintro ⟨b,hb⟩
      have hr := Quotient.exact (s := inverseSetoid A) hb
      change b.val = a.val ∨ b.val = a.val⁻¹ at hr
      rcases hr with he | he
      · exact ⟨false, Subtype.ext (Subtype.ext he.symm)⟩
      · exact ⟨true, Subtype.ext (Subtype.ext he.symm)⟩
    simp [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm, Nat.card_eq_fintype_card]
  have hn : Nat.card (Nonidentity A) = Nat.card A - 1 := by
    let : Fintype A := Fintype.ofFinite _
    simp [Nonidentity, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hs := Nat.card_congr (Equiv.sigmaFiberEquiv (pairOf (A := A)))
  rw [Nat.card_sigma, hn] at hs
  simp_rw [hfibre] at hs
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hs
  omega

private def p989_pairPerm {A : Type} [Group A] (g : MulAut A) : Perm (Pairs A) where
  toFun := Quotient.map' (fun a => ⟨g a.val,fun h => a.property (g.injective (h.trans g.map_one.symm))⟩)
    (by
      rintro a b (h | h)
      · exact Or.inl (congrArg g h)
      · exact Or.inr ((congrArg g h).trans (map_inv g _)))
  invFun := Quotient.map' (fun a => ⟨g.symm a.val,fun h => a.property (g.symm.injective (h.trans g.symm.map_one.symm))⟩)
    (by
      rintro a b (h | h)
      · exact Or.inl (congrArg g.symm h)
      · exact Or.inr ((congrArg g.symm h).trans (map_inv g.symm _)))
  left_inv a := Quotient.inductionOn a (fun x => Quotient.sound' (Or.inl (g.symm_apply_apply x.val)))
  right_inv a := Quotient.inductionOn a (fun x => Quotient.sound' (Or.inl (g.apply_symm_apply x.val)))

private def p989_pairAction (A : Type) [Group A] : MulAut A →* Perm (Pairs A) where
  toFun := p989_pairPerm
  map_one' := by
    ext a
    refine Quotient.inductionOn a fun x => ?_
    exact Quotient.sound' (Or.inl rfl)
  map_mul' g h := by
    ext a
    refine Quotient.inductionOn a fun x => ?_
    exact Quotient.sound' (Or.inl rfl)

private theorem pointwise_of_pair_kernel {A : Type} [Group A]
    (g : MulAut A) (hg : g ∈ (p989_pairAction A).ker) :
    ∀ a : A, g a = a ∨ g a = a⁻¹ := by
  intro a
  by_cases h : a = 1
  · subst a
    exact Or.inl g.map_one
  have he := congrArg (fun f : Perm (Pairs A) => f (pairOf ⟨a,h⟩)) (MonoidHom.mem_ker.mp hg)
  exact Quotient.exact (s := inverseSetoid A) he

private theorem pair_kernel_eq_one_or_inv {A : Type} [Group A] [IsMulCommutative A]
    (g : MulAut A) (hg : g ∈ (p989_pairAction A).ker) :
    (∀ a : A, g a = a) ∨ (∀ a : A, g a = a⁻¹) := by
  classical
  have hs := pointwise_of_pair_kernel g hg
  by_cases h : ∀ a : A, g a = a
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hxi := (hs x).resolve_left hx
  right
  intro y
  rcases hs y with hy | hy
  · by_contra hyi
    rcases hs (x*y) with hxy | hxy
    · apply hx
      rw [map_mul, hy] at hxy
      exact mul_right_cancel hxy
    · apply hyi
      rw [map_mul,hxi,hy,mul_inv_rev,mul_comm y⁻¹] at hxy
      exact hy.trans (mul_left_cancel hxy)
  · exact hy

theorem exists_comparison {A R : Type} [Group A] [IsMulCommutative A] [Finite A] [Group R] [Finite R]
    (ρ : R →* MulAut A) (hρ : Function.Injective ρ)
    (hodd : Odd (Nat.card A)) :
    ∃ f : R →* Perm (Fin ((Nat.card A-1)/2)), Nat.card f.ker ≤ 2 := by
  classical
  have hno (a : A) (ha : a = a⁻¹) : a = 1 := by
    have hp : a^2 = 1 := by
      calc
        a^2 = a*a := pow_two a
        _ = a*a⁻¹ := congrArg (a*·) ha
        _ = 1 := mul_inv_cancel a
    have hd := orderOf_dvd_of_pow_eq_one hp
    have hc := orderOf_dvd_natCard a
    have : orderOf a = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h | h
      · exact h
      · rw [h] at hc
        obtain ⟨k,hk⟩ := hodd
        omega
    exact orderOf_eq_one_iff.mp this
  let : Finite (Pairs A) :=
    Finite.of_surjective pairOf (fun z => Quotient.inductionOn z (fun a => ⟨a,rfl⟩))
  let e := Finite.equivFinOfCardEq (inversePair_card hno)
  let f := (e.permCongrHom.toMonoidHom.comp (p989_pairAction A)).comp ρ
  refine ⟨f,?_⟩
  let assign (r : f.ker) : Bool := decide (∀ a : A, ρ r.val a = a)
  have hclass (r : f.ker) :
      (∀ a : A, ρ r.val a = a) ∨ (∀ a : A, ρ r.val a = a⁻¹) := by
    apply pair_kernel_eq_one_or_inv
    rw [MonoidHom.mem_ker]
    apply e.permCongrHom.injective
    simpa only [f,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_one] using MonoidHom.mem_ker.mp r.property
  have hi : Function.Injective assign := by
    intro y z he
    apply Subtype.ext
    apply hρ
    ext a
    by_cases h : ∀ a : A, ρ y.val a = a
    · have h' : ∀ a : A, ρ z.val a = a := by
        simpa [assign,h] using he.symm
      exact (h a).trans (h' a).symm
    · have h' : ¬ ∀ a : A, ρ z.val a = a := by simpa [assign,h] using he.symm
      exact ((hclass y).resolve_left h a).trans ((hclass z).resolve_left h' a).symm
  simpa using Nat.card_le_card_of_injective assign hi

end Erdos1162.InversePairComparison
end M989

section M1004
namespace Erdos1162

theorem small_even_affine_original_fibre_cases {r p d : ℕ} (hp : p.Prime) (hr : r = p^d)
    (hfive : 5 ≤ r) (he : Even r) (hsize : r < 128) : r = 8 ∨ r = 16 ∨ r = 32 ∨ r = 64 := by
  have htwo : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp
    (hr ▸ (even_iff_two_dvd.mp he))
  subst p
  rw [hr] at hsize ⊢
  have hd : d < 7 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hpow
    omega
  rw [hr] at hfive
  interval_cases d <;> norm_num <;> omega

end Erdos1162
end M1004

section M1012
namespace Erdos1162

section QuotientTop

variable {G T : Type*} [Group G] [Group T]
  (top : G →* T) (hsurj : Function.Surjective top) (N : Subgroup G) [N.Normal]

noncomputable abbrev quotientImageTop :=
  letI : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  QuotientGroup.map N (N.map top) top (Subgroup.le_comap_map top N)

noncomputable abbrev imageTopProjection :=
  letI : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  QuotientGroup.mk' (N.map top)

theorem quotientImageTop_surjective : Function.Surjective (quotientImageTop top hsurj N) := by
  let : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  exact QuotientGroup.map_surjective_of_surjective N (N.map top) top
    ((QuotientGroup.mk'_surjective (N.map top)).comp hsurj) (Subgroup.le_comap_map top N)

theorem exists_representative_with_top (z : G ⧸ N)
    (t : T) (h : quotientImageTop top hsurj N z = imageTopProjection top hsurj N t) :
    ∃ u : G, QuotientGroup.mk' N u = z ∧ top u = t := by
  let : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  let q := QuotientGroup.mk' N
  let p := QuotientGroup.mk' (N.map top)
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N z
  have h' : p (top v) = p t := h
  have hm : (top v)⁻¹*t ∈ N.map top := by
    apply (QuotientGroup.eq_one_iff (N := N.map top) _).mp
    change p ((top v)⁻¹*t) = 1
    rw [map_mul,map_inv,h',inv_mul_cancel]
  obtain ⟨n,hn,hnt⟩ := hm
  have hq : q n = 1 := (QuotientGroup.eq_one_iff (N := N) n).mpr hn
  refine ⟨v*n,?_,?_⟩
  · change q (v*n) = q v
    rw [map_mul,hq,mul_one]
  · rw [map_mul,hnt,mul_inv_cancel_left]

theorem quotientImageTop_ker :
    letI : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
    (quotientImageTop top hsurj N).ker = top.ker.map (QuotientGroup.mk' N) := by
  let : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  let p := QuotientGroup.mk' (N.map top)
  ext z
  constructor
  · intro hz
    have he : quotientImageTop top hsurj N z = p 1 :=
      (MonoidHom.mem_ker.mp hz).trans (map_one p).symm
    obtain ⟨u,hu,hut⟩ := exists_representative_with_top top hsurj N z 1 he
    exact ⟨u,MonoidHom.mem_ker.mpr hut,hu⟩
  · rintro ⟨u,hu,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change p (top u) = 1
    rw [MonoidHom.mem_ker.mp hu,map_one]

end QuotientTop

end Erdos1162
end M1012

section M1031
open Equiv MulAction

namespace Erdos1162

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem even_nine_involution_support
    (a : Perm (Fin 9)) (ha : a ^ 2 = 1) (hne : a ≠ 1)
    (hsgn : Perm.sign a = 1) (hfour : a.support.card ≠ 4) :
    a.support.card = 8 := by
  have hpos : 0 < a.support.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun h => hne (Perm.support_eq_empty_iff.mp h)))
  have hcard := a.support.card_le_univ
  rw [Fintype.card_fin] at hcard
  rw [Perm.sign_of_pow_two_eq_one ha,Perm.card_fixedPoints,Perm.sum_cycleType,
    Fintype.card_fin,Nat.sub_sub_self hcard] at hsgn
  have he := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hsgn
  obtain ⟨k,hk⟩ := he
  obtain ⟨m,hm⟩ := Perm.two_dvd_card_support ha
  omega

private theorem even_nine_involution_fixed_unique
    (a : Perm (Fin 9)) (ha : a ^ 2 = 1) (hne : a ≠ 1)
    (hsgn : Perm.sign a = 1) (hfour : a.support.card ≠ 4)
    {x y : Fin 9} (hx : a x = x) (hy : a y = y) : x = y := by
  classical
  have hcard := even_nine_involution_support a ha hne hsgn hfour
  have hc : (a.supportᶜ : Finset (Fin 9)).card = 1 := by
    rw [Finset.card_compl,hcard,Fintype.card_fin]
  have hx' : x ∈ (a.supportᶜ : Finset (Fin 9)) :=
    Finset.mem_compl.mpr (fun h => Perm.mem_support.mp h hx)
  have hy' : y ∈ (a.supportᶜ : Finset (Fin 9)) :=
    Finset.mem_compl.mpr (fun h => Perm.mem_support.mp h hy)
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  rw [hz,Finset.mem_singleton] at hx' hy'
  exact hx'.trans hy'.symm

theorem binary_subgroup_card_le_eight_of_no_support_four
    (B : Subgroup (Perm (Fin 9))) (hB : IsPGroup 2 B)
    (hsgn : B ≤ alternatingGroup (Fin 9))
    (hfour : ∀ g ∈ B, g ^ 2 = 1 → g.support.card ≠ 4) : Nat.card B ≤ 8 := by
  classical
  obtain ⟨x,hx⟩ := hB.nonempty_fixed_point_of_prime_not_dvd_card (Fin 9)
    (by rw [Nat.card_fin]; decide)
  obtain ⟨y,hy⟩ := exists_ne x
  have hone (g : B) (hg : g.val y = y) : g = 1 := by
    by_contra hne
    obtain ⟨k,hk⟩ := hB.exists_orderOf_eq_pow g
    have hkpos : 0 < k := by
      by_contra! hh
      exact hne (orderOf_eq_one_iff.mp (by rwa [Nat.eq_zero_of_le_zero hh,pow_zero] at hk))
    let h := g^(2^(k-1))
    have horder : orderOf h = 2 := by
      change orderOf (g^(2^(k-1))) = 2
      have he : 2^k = 2^(k-1)*2 := by
        rw [← pow_succ,Nat.sub_add_cancel hkpos]
      rw [orderOf_pow_of_dvd (by positivity) (by rw [hk,he]; exact dvd_mul_right _ _),
        hk,he,Nat.mul_div_cancel_left]
      positivity
    have horder' : orderOf h.val = 2 := (Subgroup.orderOf_coe h).trans horder
    have hne' : h.val ≠ 1 := fun he => by rw [he,orderOf_one] at horder'; contradiction
    have hs : h.val ^ 2 = 1 := by rw [← horder',pow_orderOf_eq_one]
    have hy' : h.val y = y := by
      change (g^(2^(k-1))) • y = y
      exact mem_stabilizer_iff.mp (Subgroup.pow_mem _ (mem_stabilizer_iff.mpr hg) _)
    have hx' : h.val x = x := mem_fixedPoints.mp hx h
    have hs' := Perm.mem_alternatingGroup.mp (hsgn h.property)
    exact hy (even_nine_involution_fixed_unique h.val hs hne' hs'
      (hfour h.val h.property hs) hy' hx')
  let f (g : B) : {z : Fin 9 // z ∈ ({x} : Set (Fin 9))ᶜ} := ⟨g.val y,by
    intro h
    apply hy
    have hfix : g.val x = x := mem_fixedPoints.mp hx g
    exact g.val.injective ((Set.mem_singleton_iff.mp h).trans hfix.symm)⟩
  have hf : Function.Injective f := by
    intro g h he
    have hh : (h⁻¹*g).val y = y := by
      change h.val⁻¹ (g.val y) = y
      rw [show g.val y = h.val y from congrArg Subtype.val he]
      exact h.val.symm_apply_apply y
    exact (inv_mul_eq_one.mp (hone (h⁻¹*g) hh)).symm
  have hcount := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,Nat.card_fin] at hcount
  exact hcount

theorem nine_group_card_dvd_eight_mul_three_pow_of_no_support_four
    (M : Subgroup (Perm (Fin 9))) (hsgn : M ≤ alternatingGroup (Fin 9))
    (hfour : ∀ g ∈ M, g ^ 2 = 1 → g.support.card ≠ 4)
    {a b : ℕ} (hcard : Nat.card M = 2^a*3^b) :
    Nat.card M ∣ 8*3^b := by
  let P : Sylow 2 M := Classical.choice inferInstance
  let B := (P : Subgroup M).map M.subtype
  have hB : IsPGroup 2 B := P.isPGroup'.map M.subtype
  have hBM : B ≤ M := Subgroup.map_subtype_le _
  have hP : Nat.card P ≤ 8 := by
    have hBcard := binary_subgroup_card_le_eight_of_no_support_four B hB
      (hBM.trans hsgn) (fun g hg => hfour g (hBM hg))
    rwa [Subgroup.card_map_of_injective M.subtype_injective] at hBcard
  have hd : 2^a ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card (hcard.symm ▸ dvd_mul_right _ _)
  have ha : a ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd Nat.card_pos hd).trans hP)
  rw [hcard]
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (dvd_refl _)

end Erdos1162
end M1031

section M3
open Function

namespace Erdos1162

local instance cpqm_finite_monoidHom {J A : Type*} [Group J] [Group A] [Finite J] [Finite A] :
    Finite (J →* A) :=
  .of_injective _ DFunLike.coe_injective

variable {J S : Type*} [Group J] [Group S]

theorem card_range_ker_le_log [Finite J] [IsSimpleGroup S] [IsCenterless S] :
    Nat.card (Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker) ≤
      Nat.log 2 (Nat.card J) := by
  classical
  let Λ := Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker
  let := Fintype.ofFinite Λ
  have hnormal (K : Λ) : K.1.Normal := by
    obtain ⟨φ, hφ⟩ := K.2
    rw [← hφ]
    infer_instance

  have hequiv (K : Λ) : Nonempty (J ⧸ K.1 ≃* S) := by
    obtain ⟨φ, hφ⟩ := K.2
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hφ).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2)⟩
  have hsimple (K : Λ) : IsSimpleGroup (J ⧸ K.1) := (hequiv K).some.isSimpleGroup
  have hcenterless (K : Λ) : IsCenterless (J ⧸ K.1) := .of_mulEquiv (hequiv K).some

  have hsurj := pi_mk'_surjective (K := fun K : Λ => K.1) Subtype.val_injective
  have hle : 2 ^ Nat.card Λ ≤ Nat.card J := by
    calc
      2 ^ Nat.card Λ = 2 ^ (Finset.univ : Finset Λ).card := by
        rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ ∏ K : Λ, Nat.card (J ⧸ K.1) :=
        Finset.pow_card_le_prod _ _ _ fun K _ => Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      _ = Nat.card (∀ K : Λ, J ⧸ K.1) := Nat.card_pi.symm
      _ ≤ Nat.card J := Nat.card_le_card_of_surjective _ hsurj
  exact Nat.le_log_of_pow_le one_lt_two hle

theorem card_surjective_le_log_mul_card_mulAut [Finite J] [Finite S] [IsSimpleGroup S]
    [IsCenterless S] :
    Nat.card {f : J →* S // Surjective f} ≤ Nat.log 2 (Nat.card J) * Nat.card (MulAut S) := by
  let label (φ : {f : J →* S // Surjective f}) :
      Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker :=
    ⟨φ.1.ker, φ, rfl⟩
  calc
    _ ≤ Nat.card (Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker) *
          Nat.card (MulAut S) :=
      card_surjective_le_card_mul_card_mulAut label fun φ ψ h => congrArg Subtype.val h
    _ ≤ _ := Nat.mul_le_mul_right _ card_range_ker_le_log

variable {L I : Type*} [Group L] {T : I → Type*} [∀ i, Group (T i)]

private theorem p3_card_surjective_quotient_le [Finite J] [Fintype I]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (e : L ≃* ∀ i, T i) (N : Subgroup L) [N.Normal] :
    Nat.card {f : J →* L ⧸ N // Surjective f} ≤
      ∏ i, (Nat.card {g : J →* T i // Surjective g} + 1) := by
  classical

  let p (i : I) : L →* T i := (Pi.evalMonoidHom T i).comp e.toMonoidHom
  have hp (i : I) : Surjective (p i) := fun t =>
    ⟨e.symm (Pi.mulSingle i t), by simp [p]⟩
  let code (f : {f : J →* L ⧸ N // Surjective f}) (i : I) :
      Option {g : J →* T i // Surjective g} :=
    if h : N ≤ (p i).ker then
      some ⟨(QuotientGroup.lift N (p i) h).comp f.1,
        (QuotientGroup.lift_surjective_of_surjective N (p i) (hp i) h).comp f.2⟩
    else none
  have hcode : Injective code := by
    intro f f' hff'
    apply Subtype.ext
    ext j
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f.1 j)
    obtain ⟨y', hy'⟩ := QuotientGroup.mk_surjective (f'.1 j)

    have hcoord (i : I) (h : N ≤ (p i).ker) : e y i = e y' i := by
      have hi := congrFun hff' i
      simp only [code, h, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hi
      have hj := DFunLike.congr_fun hi j
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hy, ← hy'] at hj
      exact hj

    have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
    have hmem : e (y⁻¹ * y') ∈ N.map e.toMonoidHom := by
      refine (mem_iff_of_normal_pi _ _).mpr fun i hi => ?_
      have h : N ≤ (p i).ker := fun n hn => hi (e n) ⟨n, hn, rfl⟩
      rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hcoord i h, inv_mul_cancel]
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at hmem
    rw [← hy, ← hy']
    exact QuotientGroup.eq.mpr hmem
  calc
    _ ≤ Nat.card (∀ i, Option {g : J →* T i // Surjective g}) :=
      Nat.card_le_card_of_injective code hcode
    _ = ∏ i, (Nat.card {g : J →* T i // Surjective g} + 1) := by
      rw [Nat.card_pi]
      exact Finset.prod_congr rfl fun i _ => Finite.card_option

theorem card_orbitQuotientMap_le_of_mulEquiv_pi [Finite J] [Finite L] [Finite I]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (e : L ≃* ∀ i, T i) {A k : ℕ} (hA : ∀ i, Nat.card (MulAut (T i)) ≤ A)
    (hk : Nat.log 2 (Nat.card J) ≤ k) :
    Nat.card (OrbitQuotientMap J L) ≤
      Nat.card {N : Subgroup L // N.Normal} * (1 + k * A) ^ Nat.card I := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite {N : Subgroup L // N.Normal}
  have (N : {N : Subgroup L // N.Normal}) :
      Finite (letI := N.2; {f : J →* L ⧸ N.1 // Surjective f}) := by
    have := N.2
    infer_instance

  have hfactor (i : I) : Nat.card {g : J →* T i // Surjective g} + 1 ≤ 1 + k * A := by
    rw [add_comm]
    exact Nat.add_le_add_left
      (card_surjective_le_log_mul_card_mulAut.trans (Nat.mul_le_mul hk (hA i))) 1
  have hquotient (N : {N : Subgroup L // N.Normal}) :
      (letI := N.2; Nat.card {f : J →* L ⧸ N.1 // Surjective f}) ≤ (1 + k * A) ^ Nat.card I := by
    have := N.2
    calc
      _ ≤ ∏ i, (Nat.card {g : J →* T i // Surjective g} + 1) := p3_card_surjective_quotient_le e N.1
      _ ≤ ∏ _i : I, (1 + k * A) := Finset.prod_le_prod fun i _ => hfactor i
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
  calc
    Nat.card (OrbitQuotientMap J L) =
        ∑ N : {N : Subgroup L // N.Normal},
          (letI := N.2; Nat.card {f : J →* L ⧸ N.1 // Surjective f}) :=
      Nat.card_sigma
    _ ≤ ∑ _N : {N : Subgroup L // N.Normal}, (1 + k * A) ^ Nat.card I :=
      Finset.sum_le_sum fun N _ => hquotient N
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card (α := {N : Subgroup L // N.Normal})]

end Erdos1162
end M3

section M5
open Equiv Filter
open scoped Topology

namespace Erdos1162

noncomputable def largeOrbitFibreCount (b v : ℕ) (L : Subgroup (Perm (Fin v))) (t : ℕ) : ℕ :=
  ∑ J : Subgroup (Perm (Fin b)), if t ≤ Nat.card (OrbitQuotientMap J L) then
    Nat.card (OrbitQuotientMap J L) else 0

theorem largeOrbitFibreCount_quadratic_deficit
    (coarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    {v : ℕ} (hv : 0 < v) (L : Subgroup (Perm (Fin v))) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b : ℕ in atTop,
      (largeOrbitFibreCount b v L ⌈(2:ℝ)^(((v:ℝ)/8+e)*b)⌉₊ : ℝ) ≤
        (2:ℝ)^((1/16-2*e^2/(v:ℝ)^2)*(b:ℝ)^2) := by
  let k := 8*e/(v:ℝ)^2
  let q (b : ℕ) := ⌊k*(b:ℝ)⌋₊
  let m (b : ℕ) := b+(q b+1)*v
  let d := (e^2/(v:ℝ)^2)/(1+k*v)^2
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hk : 0 < k := by dsimp [k]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : Tendsto (fun b : ℕ => (q b : ℝ)/b) atTop (𝓝 k) :=
    (tendsto_nat_floor_mul_div_atTop hk.le).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun b : ℕ => (1:ℝ)/b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun b : ℕ => (m b : ℝ)/b) atTop (𝓝 (1+k*v)) := by
    have h := ((hq.add hi).mul_const (v:ℝ)).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with b hb
    dsimp [m]
    push_cast
    field_simp
  have hlim := ((hm.pow 2).const_mul (1/16+d)).sub (hq.const_mul ((v:ℝ)/8+e))
  have hgap : (1/16+d)*(1+k*v)^2-((v:ℝ)/8+e)*k < 1/16-2*e^2/(v:ℝ)^2 := by
    have hkd : 0 < 1+k*v := by positivity
    have hde : d*(1+k*v)^2 = e^2/(v:ℝ)^2 := div_mul_cancel₀ _ (pow_ne_zero _ hkd.ne')
    rw [add_mul, hde]
    dsimp [k]
    field_simp
    nlinarith only [sq_pos_of_pos he, hv']
  have hm' : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_add_right b _) tendsto_id
  filter_upwards [hlim.eventually_lt_const hgap, hm'.eventually (coarse d hd),
    eventually_ge_atTop 1] with b hex hc hb
  let x := ((v:ℝ)/8+e)*b
  let t := ⌈(2:ℝ)^x⌉₊
  have hp : 0 < (2:ℝ)^(x*(q b)) := by positivity
  have hmoment := orbitQuotientMap_tail_le b v (q b) t L
  have hcast : (t:ℝ)^(q b) * largeOrbitFibreCount b v L t ≤
      (Nat.card (Subgroup (Perm (Fin (m b)))) : ℝ) := by exact_mod_cast hmoment
  have hreal : (2:ℝ)^(x*(q b)) * largeOrbitFibreCount b v L t ≤
      (2:ℝ)^((1/16+d)*(m b:ℝ)^2) := by
    apply le_trans _ (hcast.trans hc)
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    gcongr
    exact Nat.le_ceil _
  change (largeOrbitFibreCount b v L t : ℝ) ≤ _
  apply le_trans (b := (2:ℝ)^((1/16+d)*(m b:ℝ)^2) / (2:ℝ)^(x*(q b)))
  · exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm (largeOrbitFibreCount b v L t : ℝ)] using hreal)
  rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change (1/16+d)*((m b:ℝ)/b)^2 - ((v:ℝ)/8+e)*((q b:ℝ)/b) < _ at hex
  have hbp : (0:ℝ) < b := by exact_mod_cast hb
  have h := mul_lt_mul_of_pos_right hex (sq_pos_of_pos hbp)
  dsimp [x]
  field_simp at h ⊢
  nlinarith only [h]

end Erdos1162
end M5

section M11
open Filter MulAction

namespace Erdos1162

private theorem extend_generators {G : Type*} [Group G] [Finite G] (s : Finset G) :
    ∃ t : Finset G, Subgroup.closure (t : Set G) = ⊤ ∧
      t.card ≤ s.card + (Subgroup.closure (s : Set G)).index.primeFactorsList.length := by
  classical
  let H := Subgroup.closure (s : Set G)
  by_cases h : H = ⊤
  · exact ⟨s, h, Nat.le_add_right _ _⟩
  have hn : ¬ ∀ x : G, x ∈ H := fun ha => h (eq_top_iff.mpr (fun x _ => ha x))
  obtain ⟨x, hx⟩ := not_forall.mp hn
  let s' := insert x s
  let K := Subgroup.closure (s' : Set G)
  have hHK : H < K := by
    have hHK : H ≤ K := Subgroup.closure_mono (fun _ hy => Finset.mem_insert_of_mem hy)
    exact lt_of_le_of_ne hHK (fun h => hx (h ▸ Subgroup.subset_closure (Finset.mem_insert_self x s)))
  have hi : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hHK.le
  have hr₀ : H.relIndex K ≠ 0 := by
    intro he
    exact H.index_ne_zero_of_finite (by simpa [he] using hi.symm)
  have hr₁ : H.relIndex K ≠ 1 := fun h => hHK.not_ge (Subgroup.relIndex_eq_one.mp h)
  have hlen := (Nat.perm_primeFactorsList_mul hr₀ K.index_ne_zero_of_finite).length_eq
  rw [hi, List.length_append] at hlen
  have hr : 0 < (H.relIndex K).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  have hdec : K.index.primeFactorsList.length < H.index.primeFactorsList.length := by omega
  obtain ⟨t, ht, hcard⟩ := extend_generators s'
  refine ⟨t, ht, ?_⟩
  have hcard' : s'.card ≤ s.card + 1 := Finset.card_insert_le _ _
  change t.card ≤ s'.card + K.index.primeFactorsList.length at hcard
  change t.card ≤ s.card + H.index.primeFactorsList.length
  omega
termination_by (Subgroup.closure (s : Set G)).index.primeFactorsList.length
decreasing_by simpa only [K, H, s', Finset.coe_insert] using hdec

private theorem subgroup_generators {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ s : Finset G, Subgroup.closure (s : Set G) = H ∧ s.card = Group.rank H := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec H
  refine ⟨s.map ⟨H.subtype, H.subtype_injective⟩, ?_, (Finset.card_map _).trans hs⟩
  rw [Finset.coe_map]
  change Subgroup.closure (H.subtype '' (s : Set H)) = H
  rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, H.range_subtype]

theorem rank_le_rank_add_index_factors {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Group.rank G ≤ Group.rank H + H.index.primeFactorsList.length := by
  obtain ⟨t, ht, hcard⟩ := subgroup_generators H
  obtain ⟨u, hu, huCard⟩ := extend_generators t
  exact (Group.rank_le hu).trans (by simpa only [ht, hcard] using huCard)

theorem transitive_rank_le_stabilizer {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [IsPretransitive G X] (x : X) :
    Group.rank G ≤ Group.rank (stabilizer G x) + (Nat.card X).primeFactorsList.length := by
  simpa only [index_stabilizer_of_transitive] using rank_le_rank_add_index_factors (stabilizer G x)

theorem rank_le_stabilizer_add_one_of_primitive {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [Nontrivial X] [IsPreprimitive G X] (x : X) :
    Group.rank G ≤ Group.rank (stabilizer G x) + 1 := by
  classical
  let H := stabilizer G x
  have hmax : IsCoatom H := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  have hn : ¬ ∀ g : G, g ∈ H := fun ha => hmax.1 (eq_top_iff.mpr (fun g _ => ha g))
  obtain ⟨g, hg⟩ := not_forall.mp hn
  obtain ⟨s, hs, hsCard⟩ := subgroup_generators H
  have hlt : H < Subgroup.closure (↑(insert g s : Finset G) : Set G) := by
    rw [← hs]
    apply lt_of_le_of_ne (Subgroup.closure_mono (fun _ hk => Finset.mem_insert_of_mem hk))
    exact fun he => hg (hs ▸ he ▸ Subgroup.subset_closure (Finset.mem_insert_self g s))
  exact (Group.rank_le (hmax.2 _ hlt)).trans ((Finset.card_insert_le _ _).trans_eq (congrArg (· + 1) hsCard))

private theorem exists_generators_of_rank_le {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : Group.rank G ≤ n) : ∃ s : Finset G, Subgroup.closure (s : Set G) = ⊤ ∧ s.card ≤ n := by
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  exact ⟨s, hgen, hs.le.trans hn⟩

theorem rank_le_natLog_card (G : Type*) [Group G] [Finite G] :
    Group.rank G ≤ Nat.log 2 (Nat.card G) := by
  have hrank : Group.rank G ≤ (Nat.card G).primeFactorsList.length := by
    obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset G)
    exact (Group.rank_le hs).trans (by simpa using hcard)
  exact hrank.trans (primeFactors_length_le_log (Nat.card_pos (α := G)).ne')

theorem rank_le_logb_card (G : Type*) [Group G] [Finite G] :
    (Group.rank G : ℝ) ≤ Real.logb 2 (Nat.card G) := by
  have hlog := rank_le_natLog_card G
  exact (show (Group.rank G : ℝ) ≤ Nat.log 2 (Nat.card G) by exact_mod_cast hlog).trans
    (Real.natLog_le_logb _ _)

theorem eventually_generators_of_polynomial_order (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Subgroup (Equiv.Perm (Fin n)), Nat.card G ≤ n ^ k →
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
        S.card ≤ transitiveGeneratorCeiling n := by
  filter_upwards [eventually_logb_mul_le_tracey k] with n hn
  intro G hG
  apply exists_generators_of_rank_le
  have hcard : (Nat.card G : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hG
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast (Nat.card_pos (α := G))) hcard
  rw [Real.logb_pow] at hlog
  exact Nat.cast_le.mp (((rank_le_logb_card G).trans hlog).trans
    (hn.trans (Nat.le_ceil _)))

theorem transitive_generation_of_cyclic_stabilizer {w : ℕ} (hw : 2 ≤ w)
    (G : Subgroup (Equiv.Perm (Fin w))) [IsPretransitive G (Fin w)] (x : Fin w)
    [IsCyclic (stabilizer G x)] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w := by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (stabilizer G x))
  have h₁ : Group.rank (stabilizer G x) ≤ 1 := by
    apply le_trans (Group.rank_le (S := {g}) ?_) (Finset.card_singleton g).le
    simpa only [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] using hg
  apply exists_generators_of_rank_le
  have hr := transitive_rank_le_stabilizer (G := G) x
  rw [Nat.card_fin] at hr
  have h₂ : w.primeFactorsList.length < transitiveGeneratorCeiling w :=
    primeFactors_length_lt_tracey_ceiling hw
  omega

private theorem abelian_stabilizer_eq_bot {G X : Type*} [Group G] [IsMulCommutative G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] (x : X) :
    stabilizer G x = ⊥ := by
  apply bot_unique
  intro g hg
  change g = 1
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨k, rfl⟩ := exists_smul_eq G x y
  rw [one_smul, ← mul_smul, mul_comm' g k, mul_smul, mem_stabilizer_iff.mp hg]

theorem transitive_generation_of_abelian {w : ℕ} (hw : 2 ≤ w) (G : Subgroup (Equiv.Perm (Fin w)))
    [IsPretransitive G (Fin w)] [IsMulCommutative G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w := by
  let x : Fin w := ⟨0, by omega⟩
  let : IsCyclic (stabilizer G x) := by rw [abelian_stabilizer_eq_bot]; infer_instance
  exact transitive_generation_of_cyclic_stabilizer hw G x

def TransitiveGroupGeneratorBound : Prop :=
  ∀ (w : ℕ) (G : Subgroup (Equiv.Perm (Fin w))), 2 ≤ w → IsPretransitive G (Fin w) →
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w

theorem transitiveGeneratorBound_iff_high_stabilizer_rank :
    TransitiveGroupGeneratorBound ↔
      ∀ (w : ℕ) (G : Subgroup (Equiv.Perm (Fin w))), 2 ≤ w → IsPretransitive G (Fin w) →
        2 ^ (transitiveGeneratorCeiling w + 1) ≤ Nat.card G →
        (∀ x : Fin w, transitiveGeneratorCeiling w <
          Group.rank (stabilizer G x) + w.primeFactorsList.length) →
        (IsPreprimitive G (Fin w) → ∀ x : Fin w,
          transitiveGeneratorCeiling w < Group.rank (stabilizer G x) + 1) →
        ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w := by
  refine ⟨fun h w G hw ht _ _ _ => h w G hw ht, ?_⟩
  intro h w G hw ht
  let := ht
  by_cases hRank : Group.rank G ≤ transitiveGeneratorCeiling w
  · exact exists_generators_of_rank_le hRank
  · apply h w G hw ht
    · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.card_pos (α := G)).ne').mp
      exact Nat.succ_le_of_lt ((lt_of_not_ge hRank).trans_le (rank_le_natLog_card G))
    · intro x
      simpa only [Nat.card_fin] using (lt_of_not_ge hRank).trans_le (transitive_rank_le_stabilizer (G := G) x)
    · intro hp x
      let := hp
      let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp
        (by simpa only [Nat.card_fin] using (show 1 < w by omega))
      exact (lt_of_not_ge hRank).trans_le (rank_le_stabilizer_add_one_of_primitive (G := G) x)

end Erdos1162
end M11

section M12
open Equiv Filter MulAction

namespace Erdos1162

def transitiveSubgroups (n : ℕ) : Set (Subgroup (Perm (Fin n))) :=
  {H | IsPretransitive H (Fin n)}

@[simp]
theorem mem_transitiveSubgroups {n : ℕ} {H : Subgroup (Perm (Fin n))} :
    H ∈ transitiveSubgroups n ↔ IsPretransitive H (Fin n) :=
  Iff.rfl

theorem subsingleton_transitiveSubgroups_zero : (transitiveSubgroups 0).Subsingleton :=
  fun H _ K _ => H.eq_bot_of_subsingleton.trans K.eq_bot_of_subsingleton.symm

theorem card_transitiveSubgroups_zero_le_one : Nat.card (transitiveSubgroups 0) ≤ 1 :=
  have : Subsingleton (transitiveSubgroups 0) := subsingleton_transitiveSubgroups_zero.coe_sort
  Finite.card_le_one_iff_subsingleton.mpr this

def rankCutoff (n : ℕ) : ℕ :=
  Nat.sqrt n

theorem eventually_factorial_pow_rankCutoff_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) ^ rankCutoff n ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := by
  have hc : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos one_lt_two)
  have hlog : ∀ᶠ n : ℕ in atTop,
      ‖Real.log n‖ ≤ ε * Real.log 2 * ‖(n : ℝ) ^ (1 / (2 : ℝ))‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num)).bound hc)
  filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_of_nonneg hlog0, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have ht : (rankCutoff n : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  calc
    (n.factorial : ℝ) ^ rankCutoff n ≤ ((n : ℝ) ^ n) ^ rankCutoff n := by
      gcongr
      exact_mod_cast Nat.factorial_le_pow n
    _ = Real.exp (Real.log n * ((n * rankCutoff n : ℕ) : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hn0]
    _ ≤ Real.exp (Real.log 2 * (ε * (n : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      calc
        Real.log n * (n * rankCutoff n) ≤ (ε * Real.log 2 * Real.sqrt n) * (n * Real.sqrt n) := by
          gcongr
        _ = ε * Real.log 2 * n * (Real.sqrt n * Real.sqrt n) := by ring
        _ = Real.log 2 * (ε * (n : ℝ) ^ 2) := by
          rw [Real.mul_self_sqrt hn0.le]
          ring
    _ = (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := (Real.rpow_def_of_pos two_pos _).symm

private theorem card_transitiveSubgroups_le (n : ℕ) :
    Nat.card (transitiveSubgroups n) ≤ n.factorial ^ rankCutoff n +
      Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1} := by
  classical
  let few (H : transitiveSubgroups n) : Prop := Group.rank H.1 ≤ rankCutoff n
  rw [← Nat.card_congr (Equiv.sumCompl few), Nat.card_sum]
  gcongr
  · calc
      Nat.card {H // few H} ≤
          Nat.card {H : Subgroup (Perm (Fin n)) // Group.rank H ≤ rankCutoff n} :=
        Nat.card_le_card_of_injective (fun H => ⟨H.1.1, H.2⟩)
          (fun H K h => by
            have h' := congrArg Subtype.val h
            exact Subtype.ext (Subtype.ext h'))
      _ ≤ Nat.card (Perm (Fin n)) ^ rankCutoff n := card_subgroup_rank_le_le_pow _ _
      _ = n.factorial ^ rankCutoff n := by rw [Nat.card_perm, Nat.card_fin]
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun H => not_le)).le

theorem hasSubquadraticExponent_card_transitiveSubgroups_iff :
    HasSubquadraticExponent (fun n => Nat.card (transitiveSubgroups n)) ↔
      HasSubquadraticExponent
        (fun n => Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1}) := by
  constructor
  · intro h ε hε
    obtain ⟨B, hB, hb⟩ := h ε hε
    refine ⟨B, hB, fun n => le_trans ?_ (hb n)⟩
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
  · intro h
    apply hasSubquadraticExponent_of_eventually_le
    intro ε hε
    obtain ⟨B, hB, hb⟩ := h (ε / 2) (half_pos hε)
    have hc : 0 < Real.log 2 * (ε / 2) := mul_pos (Real.log_pos one_lt_two) (half_pos hε)
    have hlarge : ∀ᶠ n : ℕ in atTop, 1 + B ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by
      filter_upwards [eventually_ge_atTop ⌈B / (Real.log 2 * (ε / 2))⌉₊] with n hn
      have hBn : B ≤ n * (Real.log 2 * (ε / 2)) := (div_le_iff₀ hc).mp (Nat.ceil_le.mp hn)
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      have hmono : n * (Real.log 2 * (ε / 2)) ≤ Real.log 2 * (ε / 2 * (n : ℝ) ^ 2) := by
        nlinarith
      rw [Real.rpow_def_of_pos two_pos]
      linarith [Real.add_one_le_exp (Real.log 2 * (ε / 2 * (n : ℝ) ^ 2))]
    filter_upwards [eventually_factorial_pow_rankCutoff_le (half_pos hε), hlarge] with n hf hl
    have hsplit : (Nat.card (transitiveSubgroups n) : ℝ) ≤ (n.factorial : ℝ) ^ rankCutoff n +
        Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1} := by
      exact_mod_cast card_transitiveSubgroups_le n
    have hpos : 0 < (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by positivity
    calc
      (Nat.card (transitiveSubgroups n) : ℝ) ≤ (n.factorial : ℝ) ^ rankCutoff n +
          Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1} := hsplit
      _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) + B * (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := add_le_add hf (hb n)
      _ = (1 + B) * (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hl hpos.le
      _ = (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_add two_pos]
        ring_nf

end Erdos1162
end M12

section M16
universe u

namespace Erdos1162

structure DirectPowerDecomposition (E : Type u) [Group E] where

  n : ℕ

  n_pos : 0 < n

  T : Type u

  [group : Group T]

  [finite : Finite T]

  [isSimpleGroup : IsSimpleGroup T]

  [isCenterless : IsCenterless T]

  equiv : E ≃* (Fin n → T)

instance DirectPowerDecomposition.instGroup {E : Type u} [Group E] (D : DirectPowerDecomposition E) : Group D.T := D.group
instance DirectPowerDecomposition.instFinite {E : Type u} [Group E] (D : DirectPowerDecomposition E) : Finite D.T := D.finite
instance DirectPowerDecomposition.instIsSimpleGroup {E : Type u} [Group E] (D : DirectPowerDecomposition E) : IsSimpleGroup D.T := D.isSimpleGroup
instance DirectPowerDecomposition.instIsCenterless {E : Type u} [Group E] (D : DirectPowerDecomposition E) : IsCenterless D.T := D.isCenterless

def IsTrivialOrPowerOfSimple {Q : Type u} [Group Q] (N : Subgroup Q) : Prop :=
  N = ⊥ ∨ Nonempty (DirectPowerDecomposition N)

end Erdos1162
end M16

section M22
namespace Erdos1162

theorem degree_from_rank_parity (n : ℕ) :
    2 * (n / 2) + (decide (n % 2 = 1)).toNat = n := by
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

def subgroupDegreeEquiv {m n : ℕ} (h : m = n) :
    Subgroup (Equiv.Perm (Fin m)) ≃ Subgroup (Equiv.Perm (Fin n)) := by
  cases h
  exact Equiv.refl _

theorem card_subgroupDegreeEquiv {m n : ℕ} (h : m = n) (K : Subgroup (Equiv.Perm (Fin m))) :
    Nat.card (subgroupDegreeEquiv h K) = Nat.card K := by
  cases h
  rfl

end Erdos1162
end M22

section M25
open Equiv Equiv.Perm

namespace Erdos1162

def squareFlip : Perm (Fin 4) :=
  swap 0 1 * swap 2 3

def octetFlip : Perm (Fin 8) :=
  (swap 0 1 * swap 2 3) * (swap 4 5 * swap 6 7)

theorem squareFlip_cycleType : squareFlip.cycleType = {2, 2} :=
  cycleType_swap_mul_swap_of_nodup (by decide)

theorem octetFlip_cycleType : octetFlip.cycleType = {2, 2, 2, 2} := by
  have hd : (swap (0 : Fin 8) 1 * swap 2 3).Disjoint (swap 4 5 * swap 6 7) := by
    intro x
    fin_cases x <;> decide
  rw [octetFlip, hd.cycleType_mul,
    cycleType_swap_mul_swap_of_nodup (x := (0 : Fin 8)) (by decide),
    cycleType_swap_mul_swap_of_nodup (x := (4 : Fin 8)) (by decide)]
  rfl

def profileOrbitDegree : Fin 6 → ℕ := ![4, 4, 2, 8, 3, 1]

def profileOrbitNormalizer : (i : Fin 6) → Subgroup (Perm (Fin (profileOrbitDegree i)))
  | 0 => Subgroup.centralizer {squareFlip}
  | 1 => ⊤
  | 2 => ⊤
  | 3 => Subgroup.centralizer {octetFlip}
  | 4 => ⊤
  | 5 => ⊤

theorem card_profileOrbitNormalizer (i : Fin 6) :
    Nat.card (profileOrbitNormalizer i) = ![8, 24, 2, 384, 6, 1] i := by
  fin_cases i
  · change Nat.card (Subgroup.centralizer {squareFlip}) = 8
    rw [nat_card_centralizer, squareFlip_cycleType]
    decide
  · change Nat.card (⊤ : Subgroup (Perm (Fin 4))) = 24
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · change Nat.card (⊤ : Subgroup (Perm (Fin 2))) = 2
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · change Nat.card (Subgroup.centralizer {octetFlip}) = 384
    rw [nat_card_centralizer, octetFlip_cycleType]
    decide
  · change Nat.card (⊤ : Subgroup (Perm (Fin 3))) = 6
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · change Nat.card (⊤ : Subgroup (Perm (Fin 1))) = 1
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

open scoped Pointwise in

theorem card_conjugateActions {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (Set.range (fun g : G => H.map (MulAut.conj g).toMonoidHom)) =
      (Subgroup.normalizer (H : Set G)).index := by
  let _ := MulAction.compHom (Subgroup G) (MulAut.conj : G →* MulAut G)
  have h : MulAction.stabilizer G H = Subgroup.normalizer (H : Set G) := by
    ext g
    exact (mem_normalizer_iff_map_conj _ _).symm
  change Nat.card (MulAction.orbit G H) = _
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G H), h]
  rfl

theorem profileOrbitNormalizer_index (i : Fin 6) :
    (profileOrbitNormalizer i).index = ![3, 1, 1, 105, 1, 1] i := by
  have hs (j : Fin 6) : Nat.card (Perm (Fin (profileOrbitDegree j))) =
      ![24, 24, 2, 40320, 6, 1] j := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    fin_cases j <;> decide
  have hm (j : Fin 6) : ![3, 1, 1, 105, 1, 1] j * ![8, 24, 2, 384, 6, 1] j =
      (![24, 24, 2, 40320, 6, 1] j : ℕ) := by
    fin_cases j <;> decide
  have hn (j : Fin 6) : 0 < (![8, 24, 2, 384, 6, 1] j : ℕ) := by
    fin_cases j <;> decide
  apply Nat.eq_of_mul_eq_mul_right (hn i)
  rw [hm, ← card_profileOrbitNormalizer, Subgroup.index_mul_card, hs]

end Erdos1162
end M25

section M26
open Filter

namespace Erdos1162

noncomputable def uniformFraction {α : Type*} (P : α → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Nat.card α

private theorem uniformFraction_mem_Icc {α : Type*} [Finite α] (P : α → Prop) :
    uniformFraction P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold uniformFraction; positivity, ?_⟩
  unfold uniformFraction
  exact div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le P) (by positivity)

private theorem card_split {α : Type*} [Finite α] (G : α → Prop) :
    Nat.card {x // G x} + Nat.card {x // ¬ G x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl G)

private theorem event_card_split {α : Type*} [Finite α] (P G : α → Prop) :
    Nat.card {x : {x // G x} // P x.1} + Nat.card {x : {x // ¬ G x} // P x.1} =
      Nat.card {x // P x} := by
  let swap (Q : α → Prop) :
      {x : {x // Q x} // P x.1} ≃ {x : {x // P x} // Q x.1} :=
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (swap G), Nat.card_congr (swap (fun x => ¬ G x))]
  exact card_split (fun x : {x // P x} => G x.1)

private theorem uniformFraction_mul_card {α : Type*} [Finite α] (P : α → Prop) :
    uniformFraction P * Nat.card α = Nat.card {x // P x} := by
  unfold uniformFraction
  rcases eq_or_ne (Nat.card α) 0 with h | h
  · have hz : Nat.card {x // P x} = 0 :=
      Nat.eq_zero_of_le_zero (h ▸ Finite.card_subtype_le P)
    simp [h, hz]
  · exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem uniformFraction_restriction_bound {α : Type*} [Finite α] [Nonempty α]
    (P G : α → Prop) :
    |uniformFraction P - uniformFraction (fun x : {x // G x} => P x.1)| ≤
      uniformFraction (fun x => ¬ G x) := by
  let pg := uniformFraction (fun x : {x // G x} => P x.1)
  let pb := uniformFraction (fun x : {x // ¬ G x} => P x.1)
  have htotal : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  have hsplit : (Nat.card {x // G x} : ℝ) + Nat.card {x // ¬ G x} = Nat.card α := by
    exact_mod_cast card_split G
  have hmass : pg * Nat.card {x // G x} + pb * Nat.card {x // ¬ G x} =
      uniformFraction P * Nat.card α := by
    dsimp only [pg, pb]
    rw [uniformFraction_mul_card, uniformFraction_mul_card, uniformFraction_mul_card]
    exact_mod_cast event_card_split P G
  have hp : |pb - pg| ≤ 1 := by
    have hg := uniformFraction_mem_Icc (fun x : {x // G x} => P x.1)
    have hb := uniformFraction_mem_Icc (fun x : {x // ¬ G x} => P x.1)
    exact abs_le.mpr ⟨by dsimp [pb, pg]; linarith [hg.1, hb.2, hg.2, hb.1],
      by dsimp [pb, pg]; linarith [hg.1, hb.2]⟩
  change |uniformFraction P - pg| ≤ (Nat.card {x // ¬ G x} : ℝ) / Nat.card α
  apply (le_div_iff₀ htotal).2
  rw [← abs_of_pos htotal, ← abs_mul]
  have hid : (uniformFraction P - pg) * Nat.card α =
      (pb - pg) * Nat.card {x // ¬ G x} := by
    rw [sub_mul, ← hmass, ← hsplit, mul_add]
    ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.card {x // ¬ G x})]
  simpa using mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ Nat.card {x // ¬ G x})

theorem uniformFraction_equiv_bound {α β : Type*} [Finite α] [Finite β] [Nonempty α] [Nonempty β]
    (P G : α → Prop) (Q V : β → Prop) (e : {x // G x} ≃ {y // V y})
    (he : ∀ x, P x.1 ↔ Q (e x).1) :
    |uniformFraction P - uniformFraction Q| ≤
      uniformFraction (fun x => ¬ G x) + uniformFraction (fun y => ¬ V y) := by
  have heq : uniformFraction (fun x : {x // G x} => P x.1) =
      uniformFraction (fun y : {y // V y} => Q y.1) := by
    unfold uniformFraction
    rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv (q := fun y => Q y.1) he)]
  calc
    _ ≤ |uniformFraction P - uniformFraction (fun x : {x // G x} => P x.1)| +
        |uniformFraction (fun x : {x // G x} => P x.1) - uniformFraction Q| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      refine add_le_add (uniformFraction_restriction_bound P G) ?_
      rw [heq, abs_sub_comm]
      exact uniformFraction_restriction_bound Q V

theorem subgroup_order_limit_of_configuration_equiv
    {C : ℕ → Type*} [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]
    (valid : (n : ℕ) → C n → Prop)
    (canonical : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (realize : ∀ n, {x // valid n x} ≃ {H // canonical n H})
    (modelOrder : (n : ℕ) → C n → ℕ)
    (horder : ∀ n (x : {x // valid n x}), modelOrder n x.1 = Nat.card (realize n x).1)
    (hinvalid : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    (hmissing : Tendsto (fun n => fraction n (fun H => ¬ canonical n H)) atTop (nhds 0))
    (event : ℕ → ℕ → Prop) {L : ℝ}
    (hmodel : Tendsto (fun n => uniformFraction (fun x => event n (modelOrder n x)))
      atTop (nhds L)) :
    Tendsto (fun n => fraction n (fun H => event n (Nat.card H))) atTop (nhds L) := by
  let a (n : ℕ) := fraction n (fun H => event n (Nat.card H))
  let b (n : ℕ) := uniformFraction (fun x => event n (modelOrder n x))
  have hbound (n : ℕ) : |a n - b n| ≤
      uniformFraction (fun x => ¬ valid n x) + fraction n (fun H => ¬ canonical n H) := by
    let _ : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin n)) => (H : Set (Equiv.Perm (Fin n))))
        SetLike.coe_injective
    rw [abs_sub_comm]
    exact uniformFraction_equiv_bound _ _ _ _ (realize n) (fun x => by rw [horder n x])
  have hsub : Tendsto (fun n => a n - b n) atTop (nhds 0) := by
    apply squeeze_zero_norm hbound
    simpa using hinvalid.add hmissing
  change Tendsto a atTop (nhds L)
  change Tendsto b atTop (nhds L) at hmodel
  simpa only [sub_add_cancel, zero_add] using hsub.add hmodel

end Erdos1162
end M26

section M28
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

abbrev EvenProfile := ((ℕ × ℕ) × ℕ) × ℕ

abbrev OrbitProfile := EvenProfile × Bool

def profileRank (p : OrbitProfile) : ℕ := lightDegree p.2.toNat p.1.1 + 4 * p.1.2

def evenProfileFiber (R s : ℕ) : Finset EvenProfile :=
  let box := Finset.range (R + 1)
  (((box ×ˢ box) ×ˢ box) ×ˢ box).filter (fun q => lightDegree s q.1 + 4 * q.2 = R)

@[simp] theorem mem_evenProfileFiber {R s : ℕ} {q : EvenProfile} :
    q ∈ evenProfileFiber R s ↔ lightDegree s q.1 + 4 * q.2 = R := by
  rcases q with ⟨⟨⟨b, v⟩, a⟩, e⟩
  rw [evenProfileFiber, Finset.mem_filter]
  simp only [Finset.mem_product, Finset.mem_range, lightDegree]
  omega

def profileFiber (R : ℕ) (ε : Bool) : Finset OrbitProfile :=
  ((evenProfileFiber R 0) ×ˢ {false}) ∪
    (if ε then (evenProfileFiber R 1) ×ˢ {true} else ∅)

@[simp] theorem mem_profileFiber {R : ℕ} {ε : Bool} {p : OrbitProfile} :
    p ∈ profileFiber R ε ↔ (p.2 = true → ε = true) ∧ profileRank p = R := by
  rcases p with ⟨q, s⟩
  cases ε <;> cases s <;> simp [profileFiber, profileRank]

noncomputable def orbitWeight (d k : ℕ) : ℝ := (1 / (d : ℝ)) ^ k / k.factorial

noncomputable def profileWeight (p : OrbitProfile) : ℝ :=
  orbitWeight 8 p.1.1.1.1 * orbitWeight 24 p.1.1.1.2 *
    orbitWeight 2 p.1.1.2 * orbitWeight 384 p.1.2 * (1 / 6) ^ p.2.toNat

theorem profileWeight_pos (p : OrbitProfile) : 0 < profileWeight p := by
  unfold profileWeight orbitWeight
  positivity

theorem profileWeight_sum_pos (R : ℕ) (ε : Bool) : 0 < ∑ p ∈ profileFiber R ε, profileWeight p := by
  apply Finset.sum_pos' (fun p _ => (profileWeight_pos p).le)
  refine ⟨((((0, 0), R), 0), false), ?_, profileWeight_pos _⟩
  simp [profileRank, lightDegree]

noncomputable def markerMass (ε : Bool) (r : ℝ≥0) (s : Bool) : ℝ :=
  if s && !ε then 0 else ((r : ℝ) / 6) ^ s.toNat / (if ε then 1 + (r : ℝ) / 6 else 1)

theorem markerMass_add (ε : Bool) (r : ℝ≥0) :
    markerMass ε r false + markerMass ε r true = 1 := by
  cases ε <;> simp [markerMass]
  field_simp

noncomputable def tiltedProfileMass (r : ℝ≥0) (ε : Bool) (p : OrbitProfile) : ℝ :=
  (poissonMeasure (r ^ 2 / 8)).real {p.1.1.1.1} *
    (poissonMeasure (r ^ 2 / 24)).real {p.1.1.1.2} *
    (poissonMeasure (r / 2)).real {p.1.1.2} *
    (poissonMeasure (r ^ 4 / 384)).real {p.1.2} *
    markerMass ε r p.2

private theorem poisson_tilt (r : ℝ) (d j k : ℕ) :
    Real.exp (-(r ^ j / d)) * (r ^ j / d) ^ k / k.factorial =
      Real.exp (-r ^ j / d) * r ^ (j * k) * orbitWeight d k := by
  rw [orbitWeight, div_pow, pow_mul, one_div, inv_pow, neg_div]
  ring

noncomputable def profileTiltFactor (r : ℝ≥0) (ε : Bool) (R : ℕ) : ℝ :=
  Real.exp (-((r : ℝ) ^ 2 / 8 + (r : ℝ) ^ 2 / 24 + (r : ℝ) / 2 + (r : ℝ) ^ 4 / 384)) *
    (r : ℝ) ^ R / (if ε then 1 + (r : ℝ) / 6 else 1)

theorem tiltedProfileMass_eq {r : ℝ≥0} {ε : Bool} {R : ℕ} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    tiltedProfileMass r ε p = profileTiltFactor r ε R * profileWeight p := by
  obtain ⟨hs, hR⟩ := mem_profileFiber.mp hp
  rcases p with ⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩
  unfold tiltedProfileMass profileWeight
  dsimp only
  simp only [poissonMeasure_real_singleton, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow]
  have ha := poisson_tilt (r : ℝ) 2 1 a
  norm_num only [Nat.cast_ofNat, pow_one, one_mul] at ha
  rw [ha]
  have hb := poisson_tilt (r : ℝ) 8 2 b
  have hv := poisson_tilt (r : ℝ) 24 2 v
  have he := poisson_tilt (r : ℝ) 384 4 e
  norm_num only [Nat.cast_ofNat] at hb hv he
  rw [hb, hv, he]
  have hpow : R = 2 * b + 2 * v + a + 4 * e + s.toNat := by
    simp [profileRank, lightDegree] at hR
    omega
  rw [profileTiltFactor, hpow]
  simp only [pow_add]
  rw [show -((r : ℝ) ^ 2 / 8 + (r : ℝ) ^ 2 / 24 + (r : ℝ) / 2 + (r : ℝ) ^ 4 / 384) =
    -(r : ℝ) ^ 2 / 8 + -(r : ℝ) ^ 2 / 24 + -(r : ℝ) / 2 + -(r : ℝ) ^ 4 / 384 by ring,
    Real.exp_add, Real.exp_add, Real.exp_add]
  cases ε <;> cases s <;> simp_all [markerMass] <;> ring

theorem profileTiltFactor_pos (r : ℝ≥0) (hr : 0 < r) (ε : Bool) (R : ℕ) :
    0 < profileTiltFactor r ε R := by
  have hr' : 0 < (r : ℝ) := hr
  cases ε <;> simp only [profileTiltFactor, Bool.false_eq_true, ↓reduceIte] <;> positivity

theorem profile_conditional_expectation (r : ℝ≥0) (hr : 0 < r) (ε : Bool) (R : ℕ)
    (f : OrbitProfile → ℝ) :
    (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p * f p) /
        (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p) =
      (∑ p ∈ profileFiber R ε, profileWeight p * f p) /
        (∑ p ∈ profileFiber R ε, profileWeight p) := by
  have hnum : ∀ p ∈ profileFiber R ε, tiltedProfileMass r ε p * f p =
      profileTiltFactor r ε R * (profileWeight p * f p) := by
    intro p hp
    rw [tiltedProfileMass_eq hp, mul_assoc]
  rw [Finset.sum_congr rfl hnum, ← Finset.mul_sum,
    Finset.sum_congr rfl (fun p hp => tiltedProfileMass_eq (r := r) hp), ← Finset.mul_sum,
    mul_div_mul_left _ _ (profileTiltFactor_pos r hr ε R).ne']

end Erdos1162
end M28

section M34
namespace Erdos1162

def binaryGaussianBinomial (R k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((2 : ℚ)^R - 2^i) / ((2 : ℚ)^k - 2^i)

theorem binaryRankCount_eq_gaussian (R k : ℕ) (hk : k ≤ R) :
    (binaryRankCount R k : ℚ) = binaryGaussianBinomial R k := by
  have hpow {i j : ℕ} (hij : i ≤ j) : (2 : ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
  have h := congrArg (fun x : ℕ => (x : ℚ)) (binaryRankCount_frames R k hk)
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_sub (hpow (Fin.isLt _).le),
    Nat.cast_sub (hpow ((Fin.isLt _).le.trans hk)), Nat.cast_pow, Nat.cast_ofNat] at h
  rw [binaryGaussianBinomial, ← Fin.prod_univ_eq_prod_range, Finset.prod_div_distrib]
  apply (eq_div_iff ?_).2 h
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi : (2 : ℚ)^i.val < 2^k := pow_lt_pow_right₀ (by norm_num) i.isLt
  exact sub_ne_zero.mpr (ne_of_gt hi)

theorem pow_le_binaryRankCount (R k : ℕ) (hk : k ≤ R) :
    2 ^ ((R - k) * k) ≤ binaryRankCount R k := by
  suffices h : (2 : ℚ) ^ ((R - k) * k) ≤ (binaryRankCount R k : ℚ) by exact_mod_cast h
  rw [binaryRankCount_eq_gaussian _ _ hk, binaryGaussianBinomial, pow_mul]
  calc
    _ = ∏ _i ∈ Finset.range k, (2 : ℚ) ^ (R - k) := by simp
    _ ≤ _ := by
      gcongr with i hi
      have hdiv : (0 : ℚ) < 2 ^ k - 2 ^ i := sub_pos.mpr
        (pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.mp hi))
      apply (le_div_iff₀ hdiv).mpr
      have hR : (2 : ℚ) ^ R = 2 ^ (R-k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hR, mul_sub]
      have hc : (1 : ℚ) ≤ 2 ^ (R-k) := one_le_pow₀ (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℚ)^i)]

theorem binarySubspaceCount_eq_gaussian_sum (R : ℕ) :
    (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℚ) =
      ∑ k ∈ Finset.range (R+1), binaryGaussianBinomial R k := by
  classical
  have h := card_binarySubspace_rank_event R (fun _ => True)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))] at h
  simp only [Finset.filter_true] at h
  rw [h, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k hk =>
    binaryRankCount_eq_gaussian R k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem half_pow_succ_le_half (n : ℕ) : (1/2 : ℚ)^(n+1) ≤ 1/2 := by
  rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))

private theorem binary_density_tail_le (n : ℕ) :
    (1/2 : ℚ) + (1/2)^(n+1) ≤ ∏ i ∈ Finset.range n, (1 - (1/2 : ℚ)^(i+2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.prod_range_succ]
      let t := (1/2 : ℚ)^(n+1)
      have ht₀ : 0 ≤ t := by dsimp [t]; positivity
      have ht₁ : t ≤ 1/2 := half_pow_succ_le_half n
      have he : (1/2 : ℚ)^(n+2) = t/2 := by
        rw [pow_succ]
        change t*(1/2) = t/2
        ring
      change (1/2 : ℚ) + (1/2)^(n+2) ≤
        (∏ i ∈ Finset.range n, (1 - (1/2 : ℚ)^(i+2))) * (1-(1/2)^(n+2))
      rw [he]
      have hfactor : 0 ≤ (1 : ℚ) - t/2 := by linarith
      calc
        _ ≤ (1/2 + t) * (1 - t/2) := by
          nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hfactor

private theorem binary_density_product_le (k : ℕ) :
    (1/4 : ℚ) ≤ ∏ i ∈ Finset.range k, (1 - (1/2 : ℚ)^(i+1)) := by
  cases k with
  | zero => norm_num
  | succ k =>
      rw [Finset.prod_range_succ']
      norm_num only [zero_add, pow_one]
      have htail : (1/2 : ℚ) ≤ ∏ i ∈ Finset.range k, (1 - (1/2 : ℚ)^(i+2)) :=
        (le_add_of_nonneg_right (by positivity)).trans (binary_density_tail_le k)
      calc
        (1/4 : ℚ) = (1/2)*(1/2) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right htail (by norm_num : (0 : ℚ) ≤ 1/2)

private theorem normalized_binary_denominator_lower (k : ℕ) :
    (1/4 : ℚ) ≤ ∏ i ∈ Finset.range k, (1 - (2 : ℚ)^i / 2^k) := by
  have he :
      (∏ i ∈ Finset.range k, (1 - (2 : ℚ)^i / 2^k)) =
        ∏ i ∈ Finset.range k, (1 - (1/2 : ℚ)^(i+1)) := by
    calc
      _ = ∏ i ∈ Finset.range k, (1 - (2 : ℚ)^(k-1-i) / 2^k) :=
        (Finset.prod_range_reflect (fun i => 1 - (2 : ℚ)^i / 2^k) k).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hp : (2 : ℚ)^k = 2^(k-1-i) * 2^(i+1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hp, div_mul_eq_div_div, div_self (by positivity : (2 : ℚ)^(k-1-i) ≠ 0), one_div_pow]
  rw [he]
  exact binary_density_product_le k

theorem binaryRankCount_le_four_mul_pow (R k : ℕ) :
    binaryRankCount R k ≤ 4 * 2^((R-k)*k) := by
  by_cases hk : k ≤ R
  · suffices h : (binaryRankCount R k : ℚ) ≤ 4 * 2^((R-k)*k) by exact_mod_cast h
    rw [binaryRankCount_eq_gaussian _ _ hk, binaryGaussianBinomial]
    let d := ∏ i ∈ Finset.range k, (1 - (2 : ℚ)^i / 2^k)
    have hd : (1/4 : ℚ) ≤ d := normalized_binary_denominator_lower k
    calc
      _ ≤ ∏ i ∈ Finset.range k, ((2 : ℚ)^R / (2^k - 2^i)) := by
        have hnonneg (i : ℕ) (hi : i ∈ Finset.range k) :
            0 ≤ ((2 : ℚ)^R - 2^i) / (2^k - 2^i) := by
          have hik := (Finset.mem_range.mp hi).le
          exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (hik.trans hk)))
            (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hik))
        have hle (i : ℕ) (hi : i ∈ Finset.range k) :
            ((2 : ℚ)^R - 2^i) / (2^k - 2^i) ≤ 2^R / (2^k - 2^i) := by
          have hd₀ : (0 : ℚ) ≤ 2^k - 2^i :=
            sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
          exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hd₀
        gcongr 1 with i hi
        · exact hnonneg
        · exact hle i hi
      _ = ∏ i ∈ Finset.range k, ((2 : ℚ)^(R-k) / (1 - 2^i / 2^k)) := by
        apply Finset.prod_congr rfl
        intro i _
        have hR : (2 : ℚ)^R = (2 : ℚ)^(R-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel hk]
        have he : (2 : ℚ)^k - 2^i = 2^k * (1 - 2^i / 2^k) := by
          rw [mul_sub, mul_one, mul_div_cancel₀]
          positivity
        rw [hR, he, mul_comm ((2 : ℚ)^k) (1-2^i/2^k)]
        exact mul_div_mul_right _ _ (by positivity)
      _ = (2 : ℚ)^((R-k)*k) / d := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, pow_mul]
      _ ≤ (2 : ℚ)^((R-k)*k) / (1/4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
      _ = _ := by ring
  · let : IsEmpty {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
        Module.finrank (ZMod 2) S = k} :=
      ⟨fun S => hk (by simpa [S.property] using S.val.finrank_le)⟩
    simp [binaryRankCount]

private theorem binary_rank_exponent_le (R k : ℕ) (hk : k ≤ R) :
    (R-k)*k ≤ R^2/4 := by
  have hsum : (R : ℤ) = ((R-k : ℕ) : ℤ) + k := by
    exact_mod_cast (Nat.sub_add_cancel hk).symm
  have h : (4 : ℤ) * ((R-k : ℕ) : ℤ) * (k : ℤ) ≤ (R : ℤ)^2 := by
    rw [hsum]
    nlinarith only [sq_nonneg (((R-k : ℕ) : ℤ) - (k : ℤ))]
  have hz : ((4*((R-k)*k) : ℕ) : ℤ) ≤ ((R^2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h
  have hnat : 4*((R-k)*k) ≤ R^2 := by exact_mod_cast hz
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  simpa only [Nat.mul_comm _ 4] using hnat

theorem card_binarySubspace_le_four_mul_pow (R : ℕ) :
    Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) ≤ 4*(R+1)*2^(R^2/4) := by
  classical
  have he := card_binarySubspace_rank_event R (fun _ => True)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))] at he
  simp only [Finset.filter_true] at he
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range (R+1), (4*2^(R^2/4) : ℕ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply (binaryRankCount_le_four_mul_pow R k).trans
      have hk' : k ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (binary_rank_exponent_le R k hk'))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      ring

theorem card_binarySubspace_le_quadratic (R : ℕ) :
    (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) ≤
      4 * ((R : ℝ) + 1) * (2 : ℝ)^((R : ℝ)^2/4) := by
  have he : ((R^2/4 : ℕ) : ℝ) ≤ (R : ℝ)^2/4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast Nat.div_mul_le_self (R^2) 4
  calc
    _ ≤ 4 * ((R : ℝ)+1) * (2 : ℝ)^(R^2/4 : ℕ) := by
      exact_mod_cast card_binarySubspace_le_four_mul_pow R
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

end Erdos1162
end M34
