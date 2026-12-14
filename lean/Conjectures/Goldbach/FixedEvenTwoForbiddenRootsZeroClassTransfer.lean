import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
namespace ZeroClassTransfer
noncomputable section

variable {P U : Finset ℕ} {T p : ℕ} {a b : ℕ → ℕ}

lemma uniform (hT : 0 < T) (hd : (∏ q ∈ P, q) ∣ T) (hp : p ∈ P)
    (hP : ∀ q ∈ P, Nat.Prime q) (F : ℕ → ℝ)
    (hF : ∀ x y : ℕ, (∀ q ∈ P.erase p, x % q = y % q) → F x = F y)
    (c : ℕ) (hc : c < p) :
    (∑ r ∈ Icc 1 T, if r % p = 0 then F r else 0) =
    (∑ r ∈ Icc 1 T, if r % p = c then F r else 0) := by
  have hco : ∀ S : Finset ℕ, S ⊆ P.erase p → Nat.Coprime p (∏ q ∈ S, q) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hn ih =>
      intro h
      obtain ⟨hq,hS⟩ := insert_subset_iff.mp h
      obtain ⟨hne,hqP⟩ := mem_erase.mp hq
      rw [prod_insert hn]
      refine Nat.Coprime.mul_right ((hP p hp).coprime_iff_not_dvd.mpr ?_) (ih hS)
      intro hdv
      exact hne (((Nat.dvd_prime (hP q hqP)).mp hdv).resolve_left (hP p hp).ne_one).symm
  obtain ⟨k,hk,hl⟩ := Nat.chineseRemainder (hco _ (Subset.refl _)) c 0
  let f := fun r : ℕ => (r-1+k) % T + 1
  have hf : ∀ r ∈ Icc 1 T, f r ∈ Icc 1 T := by
    intro r _
    exact mem_Icc.mpr ⟨Nat.succ_pos _, Nat.mod_lt _ hT⟩
  have hi : Set.InjOn f ↑(Icc 1 T) := by
    intro r hr s hs e
    obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
    obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
    have he : r-1+k ≡ s-1+k [MOD T] := Nat.add_right_cancel e
    have hh := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl k) he).eq_of_lt_of_lt
      (by omega) (by omega)
    omega
  have him : (Icc 1 T).image f = Icc 1 T :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hf) (card_image_of_injOn hi).ge
  have hmod : ∀ r ∈ Icc 1 T, ∀ q ∈ P, f r ≡ r+k [MOD q] := by
    intro r hr q hq
    have hqT := dvd_trans (dvd_prod_of_mem (fun i : ℕ => i) hq) hd
    have hr1 := (mem_Icc.mp hr).1
    have h := ((Nat.mod_modEq (r-1+k) T).of_dvd hqT).add_right 1
    rw [show r-1+k+1 = r+k by omega] at h
    exact h
  conv_rhs => rw [← him, sum_image hi]
  refine sum_congr rfl ?_
  intro r hr
  have e : F (f r) = F r := by
    apply hF
    intro q hq
    have e := hl.of_dvd (dvd_prod_of_mem (fun i : ℕ => i) hq)
    exact (hmod r hr q (mem_erase.mp hq).2).trans (e.add_left r)
  have eq := (hmod r hr p hp).trans (hk.add_left r)
  have hz : f r % p = c ↔ r % p = 0 := by
    rw [show f r % p = (r+c) % p from eq]
    constructor
    · intro he
      have hh : r+c ≡ 0+c [MOD p] := by
        change (r+c) % p = (0+c) % p
        rw [he,zero_add,Nat.mod_eq_of_lt hc]
      simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel (Nat.ModEq.refl c) hh
    · intro he
      rw [Nat.add_mod, he, zero_add,Nat.mod_mod, Nat.mod_eq_of_lt hc]
  simp only [hz,e]

def h (p : ℕ) : ℝ := 2/((p : ℝ)-1)
def cost (p : ℕ) := h p / (1-h p)
def zs (P : Finset ℕ) (r : ℕ) := P.filter (fun q => q ∣ r)
def hit (a b : ℕ → ℕ) (U : Finset ℕ) (r : ℕ) :=
  U.filter (fun q => r % q = a q ∨ r % q = b q)

lemma dist (hT : 0 < T) (hd : (∏ q ∈ P, q) ∣ T) (hp : p ∈ P)
    (hP : ∀ q ∈ P, Nat.Prime q) (F : ℕ → ℝ)
    (hF : ∀ x y : ℕ, (∀ q ∈ P.erase p, x % q = y % q) → F x = F y)
    {x y : ℕ} (hx : x < p) (hy : y < p) (hne : x ≠ y) :
    (∑ r ∈ Icc 1 T, ((if r % p = x ∨ r % p = y then F r else 0) -
      h p * (if p ∣ r then 0 else F r))) = 0 := by
  let C := ∑ r ∈ Icc 1 T, if r % p = 0 then F r else 0
  have hc := uniform hT hd hp hP F hF
  have ht : (∑ r ∈ Icc 1 T, F r) = (p : ℝ)*C := by
    rw [← sum_fiberwise_of_maps_to (s := Icc 1 T) (t := range p) (g := fun r => r % p)
      (fun r _ => mem_range.mpr (Nat.mod_lt r (hP p hp).pos)) F]
    calc
      _ = ∑ _i ∈ range p, C := by
        refine sum_congr rfl ?_
        intro i hi
        rw [sum_filter]
        exact (hc i (mem_range.mp hi)).symm
      _ = _ := by simp
  have hne' : (∑ r ∈ Icc 1 T, if p ∣ r then (0:ℝ) else F r) = (p : ℝ)*C-C := by
    rw [← ht]
    unfold C
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro r _
    by_cases hz : r % p = 0 <;> simp [Nat.dvd_iff_mod_eq_zero,hz]
  have hhit : (∑ r ∈ Icc 1 T, if r % p = x ∨ r % p = y then F r else 0) = C + C := by
    calc
      _ = (∑ r ∈ Icc 1 T, if r % p = x then F r else 0) +
          (∑ r ∈ Icc 1 T, if r % p = y then F r else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl ?_
        intro r _
        by_cases hz : r % p = x <;> simp [hz,hne]
      _ = _ := congrArg₂ (· + ·) (hc x hx).symm (hc y hy).symm
  have h1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
  rw [sum_sub_distrib, ← mul_sum, hne', hhit, h]
  field_simp
  ring

abbrev Weight := Finset ℕ → ℝ
def updated (W : Weight) (p : ℕ) (S : Finset ℕ) :=
  W S + cost p * (if p ∈ S then W S else 0)
def avg (Q : Weight) (p : ℕ) (S : Finset ℕ) :=
  (1 - h p) * Q S + h p * Q (insert p S)
def model (Q : Weight) (U : Finset ℕ) :=
  ∑ S ∈ U.powerset, Q S * (∏ q ∈ S, h q) * (∏ q ∈ U \ S, (1-h q))
def valid (a b : ℕ → ℕ) (p : ℕ) : Prop :=
  5 ≤ p ∧ 0 < a p ∧ a p < p ∧ 0 < b p ∧ b p < p ∧ a p ≠ b p

lemma prob (hp : 5 ≤ p) : 0 < h p ∧ 0 < 1 - h p ∧ 0 ≤ cost p := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < h p := div_pos (by norm_num) h1
  have h3 : 0 < 1 - h p := sub_pos.mpr ((div_lt_iff₀ h1).mpr (by linarith))
  exact ⟨h2,h3,div_nonneg h2.le h3.le⟩

lemma transfer (hT : 0 < T) (hd : (∏ q ∈ P, q) ∣ T) (hp : p ∈ P)
    (hP : ∀ q ∈ P, Nat.Prime q) (hu : U ⊆ P) (hn : p ∉ U) (hv : valid a b p)
    (W Q : Weight) (hw : ∀ S, 0 ≤ W S) (hq : ∀ S, 0 ≤ Q S) :
    (∑ r ∈ Icc 1 T, W (zs P r) * Q (hit a b (insert p U) r)) ≤
    (∑ r ∈ Icc 1 T, updated W p (zs P r) * avg Q p (hit a b U r)) := by
  let F := fun r => W (zs (P.erase p) r) * (Q (insert p (hit a b U r)) - Q (hit a b U r))
  have hF : ∀ x y : ℕ, (∀ q ∈ P.erase p, x % q = y % q) → F x = F y := by
    intro x y he
    have hz : zs (P.erase p) x = zs (P.erase p) y := by
      apply filter_congr
      intro q hq'
      simp only [Nat.dvd_iff_mod_eq_zero, he q hq']
    have hh : hit a b U x = hit a b U y := by
      apply filter_congr
      intro q hq'
      have hmem : q ∈ P.erase p := mem_erase.mpr ⟨fun e => hn (e ▸ hq'),hu hq'⟩
      simp only [he q hmem]
    simp only [F,hz,hh]
  obtain ⟨hp5,ha,ha',hb,hb',hab⟩ := hv
  obtain ⟨hp0,hp1,hc⟩ := prob hp5
  have dz := dist hT hd hp hP F hF ha' hb' hab
  conv_rhs => rw [← add_zero (∑ r ∈ Icc 1 T, updated W p (zs P r) * avg Q p (hit a b U r)), ← dz, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro r _
  have hh : hit a b (insert p U) r =
      if r % p = a p ∨ r % p = b p then insert p (hit a b U r) else hit a b U r :=
    filter_insert _ _ _
  rw [hh, updated, avg]
  by_cases hvp : p ∣ r
  · have h0 := Nat.dvd_iff_mod_eq_zero.mp hvp
    have hm : p ∈ zs P r := mem_filter.mpr ⟨hp,hvp⟩
    have nohit : ¬(r % p = a p ∨ r % p = b p) := by omega
    simp only [ite_eq_right nohit, ite_eq_left hm, ite_eq_left hvp, mul_zero, sub_zero, add_zero]
    have he : (1 + cost p) * (1-h p) = 1 := by
      unfold cost
      field_simp
      ring
    calc
      _ = (W (zs P r) + cost p * W (zs P r)) * ((1-h p) * Q (hit a b U r)) := by
        linear_combination - W (zs P r) * Q (hit a b U r) * he
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hp0.le (hq _))) (add_nonneg (hw _) (mul_nonneg hc (hw _)))
  · have hm : p ∉ zs P r := fun h => hvp (mem_filter.mp h).2
    have hze : zs (P.erase p) r = zs P r := by
      unfold zs at *
      rw [filter_erase, erase_eq_of_notMem hm]
    simp only [ite_eq_right hm, ite_eq_right hvp, F, hze]
    by_cases ht : r % p = a p ∨ r % p = b p <;> simp only [ht, ite_true, ite_false] <;>
      exact le_of_eq (by ring)

lemma model_step (Q : Weight) (hn : p ∉ U) :
    model (avg Q p) U = model Q (insert p U) := by
  unfold model
  rw [sum_powerset_insert hn, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro S hS
  have hs : p ∉ S := fun hx => hn (mem_powerset.mp hS hx)
  have ht : p ∉ U \ S := fun hx => hn (mem_sdiff.mp hx).1
  rw [insert_sdiff_of_notMem U hs, insert_sdiff_insert, sdiff_insert_of_notMem hn,
    prod_insert ht, prod_insert hs, avg]
  ring

def moment (P : Finset ℕ) (T : ℕ) (W : Weight) (D : Finset ℕ) :=
  (∑ r ∈ (Icc 1 T).filter (fun r => D ⊆ zs P r), W (zs P r))/(T : ℝ)
def rate (p : ℕ) : ℝ := 4/(p:ℝ)
def fac (p : ℕ) := 1 + rate p * cost p

lemma moment_step (W : Weight) (D : Finset ℕ) :
    moment P T (updated W p) D = moment P T W D + cost p * moment P T W (insert p D) := by
  unfold moment
  rw [← mul_div_assoc, ← add_div, sum_filter, sum_filter, sum_filter, mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro r _
  by_cases h1 : D ⊆ zs P r <;> by_cases h2 : p ∈ zs P r <;>
    simp [insert_subset_iff, h1, h2, updated]

lemma main (hT : 0 < T) (hd : (∏ q ∈ P, q) ∣ T) (hP : ∀ q ∈ P, Nat.Prime q)
    (hu : U ⊆ P) (hv : ∀ p ∈ U, valid a b p)
    (W Q : Weight) (M : ℝ) (hw : ∀ S, 0 ≤ W S) (hq : ∀ S, 0 ≤ Q S)
    (hb : ∀ D ∈ U.powerset, moment P T W D ≤ M * ∏ q ∈ D, rate q) :
    (∑ r ∈ Icc 1 T, W (zs P r) * Q (hit a b U r))/(T : ℝ) ≤
      M * model Q U * ∏ p ∈ U, fac p := by
  induction U using Finset.induction_on generalizing W Q M with
  | empty =>
    have h0 := hb ∅ (by simp)
    simp [moment] at h0
    simp only [hit, filter_empty, ← sum_mul, model, powerset_empty, sum_singleton,
      prod_empty, empty_sdiff, mul_one]
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h0 (hq _)
  | @insert p U hn ih =>
    obtain ⟨hp,hu'⟩ := insert_subset_iff.mp hu
    have hvp := hv p (mem_insert_self _ _)
    obtain ⟨h0,h1,hc⟩ := prob hvp.1
    have hnw : ∀ S, 0 ≤ updated W p S := by
      intro S
      unfold updated
      exact add_nonneg (hw _) (mul_nonneg hc (by split <;> simp [hw]))
    have hnq : ∀ S, 0 ≤ avg Q p S := fun S => add_nonneg (mul_nonneg h1.le (hq _)) (mul_nonneg h0.le (hq _))
    have hnb : ∀ D ∈ U.powerset, moment P T (updated W p) D ≤
        M * fac p * ∏ q ∈ D, rate q := by
      intro D hD
      have hsub := mem_powerset.mp hD
      have hnp : p ∉ D := fun e => hn (hsub e)
      have hbd := hb D (mem_powerset.mpr (hsub.trans (subset_insert _ _)))
      have hbi := hb (insert p D) (mem_powerset.mpr (insert_subset_insert p hsub))
      rw [prod_insert hnp] at hbi
      rw [moment_step]
      refine (add_le_add hbd (mul_le_mul_of_nonneg_left hbi hc)).trans ?_
      unfold fac
      exact le_of_eq (by ring)
    have hih := ih hu' (fun q hq' => hv q (mem_insert_of_mem hq')) (updated W p)
      (avg Q p) (M * fac p) hnw hnq hnb
    rw [model_step Q hn] at hih
    refine (div_le_div_of_nonneg_right (transfer hT hd hp hP hu' hn hvp W Q hw hq)
      (Nat.cast_nonneg _)).trans (hih.trans ?_)
    rw [prod_insert hn]
    exact le_of_eq (by ring)

end
end ZeroClassTransfer


theorem Conjectures.Goldbach.FixedEvenTwoForbiddenRootsZeroClassTransfer : (by
  classical
  exact ∀ (P U : Finset ℕ) (T : ℕ) (a b : ℕ → ℕ)
    (W Q : Finset ℕ → ℝ) (M : ℝ),
    U ⊆ P → 0 < T → (∏ p ∈ P, p) ∣ T →
    (∀ p ∈ P, p.Prime) →
    (∀ p ∈ U, 5 ≤ p ∧ 0 < a p ∧ a p < p ∧ 0 < b p ∧ b p < p ∧ a p ≠ b p) →
    (∀ S, 0 ≤ W S ∧ 0 ≤ Q S) → 0 ≤ M →
    let I := Finset.Icc 1 T
    let Z := fun r => P.filter (fun p => p ∣ r)
    let H := fun r => U.filter (fun p => r % p = a p ∨ r % p = b p)
    let h := fun p : ℕ => 2/((p : ℝ)-1)
    let E := ∑ S ∈ U.powerset, Q S *
      (∏ p ∈ S, h p) * (∏ p ∈ U \ S, (1-h p))
    (∀ D ∈ U.powerset,
      (∑ r ∈ I.filter (fun r => D ⊆ Z r), W (Z r))/(T : ℝ) ≤
        M * (∏ p ∈ D, 4/(p : ℝ))) →
    (∑ r ∈ I, W (Z r) * Q (H r))/(T : ℝ) ≤
      M * E * (∏ p ∈ U, (1 + (4/(p : ℝ)) * (h p/(1-h p))))) := by

  classical
  intro P U T a b W Q M hu hT hd hP hv hw _ I Z H h E hb
  exact ZeroClassTransfer.main (a := a) (b := b) hT hd hP hu hv W Q M
    (fun S => (hw S).1) (fun S => (hw S).2) hb

