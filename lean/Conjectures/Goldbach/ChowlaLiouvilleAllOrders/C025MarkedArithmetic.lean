import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C017Divisors

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.MarkedArithmetic.Basic
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels
variable {ι κ : Type}

/-- Each slot has its own finite set of primes. Choices are fully independent,
including two slots from the same band. -/
abbrev Tuple (A : ι → Finset ℕ) := (i : ι) → ↥(A i)

def modulus [Fintype ι] {A : ι → Finset ℕ} (v : Tuple A) :=
  ∏ i, (v i:ℕ)

def primes [Fintype ι] {A : ι → Finset ℕ} (v : Tuple A) :=
  univ.image (fun i => (v i:ℕ))

def combined [Fintype ι] (A : ι → Finset ℕ) : ℝ :=
  ∏ i, Band.mass (A i)

def ρ [Fintype ι] [DecidableEq ι] (A : ι → Finset ℕ) (n : ℤ) : ℝ :=
  (combined A)⁻¹ * ∑ v : Tuple A, if (modulus v:ℤ) ∣ n then (1:ℝ) else 0

/-- Uniform slot bounds. P is a lower bound for prime sizes, U bounds
the reciprocal sums from above, H bounds their inverses and N bounds
the number of labels in one slot. -/
structure Data (A : ι → Finset ℕ) (P U H N : ℝ) : Prop where
  prime : ∀ i p, p ∈ A i → p.Prime
  minimum : ∀ i p, p ∈ A i → P ≤ p
  massPos : ∀ i, 0 < Band.mass (A i)
  massLe : ∀ i, Band.mass (A i) ≤ U
  invLe : ∀ i, (Band.mass (A i))⁻¹ ≤ H
  count : ∀ i, ((A i).card:ℝ) ≤ N
  ppos : 1 ≤ P
  upos : 0 ≤ U
  hpos : 1 ≤ H
  npos : 1 ≤ N

variable [Fintype ι] {A : ι → Finset ℕ} {P U H N : ℝ}

lemma Data.mod_pos (h : Data A P U H N) (v : Tuple A) : 0 < modulus v :=
  prod_pos fun i _ => (h.prime i _ (v i).property).pos

lemma Data.mem (h : Data A P U H N) (v : Tuple A) {p : ℕ} (hp : p ∈ primes v) :
    p.Prime ∧ P ≤ p := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact ⟨h.prime _ _ (v i).property,h.minimum _ _ (v i).property⟩

lemma Data.combined_pos (h : Data A P U H N) : 0 < combined A :=
  prod_pos fun i _ => h.massPos i

lemma Data.combined_inv_le (h : Data A P U H N) :
    (combined A)⁻¹ ≤ H ^ Fintype.card ι := by
  unfold combined
  rw [← prod_inv_distrib]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => (Band.mass (A i))⁻¹) (g:=fun _ => H)
    (fun i _ => inv_nonneg.mpr (h.massPos i).le) (fun i _ => h.invLe i)

variable [DecidableEq ι]

lemma ρ_nonneg (A : ι → Finset ℕ) (n : ℤ) : 0 ≤ ρ A n := by
  have h : 0 ≤ combined A := prod_nonneg (fun i _ => sum_nonneg fun p _ => by positivity)
  exact mul_nonneg (inv_nonneg.mpr h) (sum_nonneg fun _ _ => by split <;> simp)

lemma sum_reciprocal (A : ι → Finset ℕ) :
    (∑ v : Tuple A, (modulus v:ℝ)⁻¹) = combined A := by
  have he (i : ι) : Band.mass (A i) = ∑ p : ↥(A i), ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass,← sum_attach,attach_eq_univ]
    simp only [one_div]
  simp only [combined,he,modulus,Nat.cast_prod,← prod_inv_distrib]
  rw [Fintype.prod_sum]

lemma Data.tuple_count (h : Data A P U H N) :
    (Fintype.card (Tuple A):ℝ) ≤ N ^ Fintype.card ι := by
  rw [Fintype.card_pi, Nat.cast_prod]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ((A i).card:ℝ)) (g:=fun _ => N)
    (fun i _ => by positivity) (fun i _ => h.count i)

/-- The matrix of prime choices, flattened row by row. -/
def flatten (κ : Type) (A : ι → Finset ℕ) :
    (κ → Tuple A) ≃ Tuple (fun i : κ × ι => A i.2) where
  toFun v i := v i.1 i.2
  invFun w k i := w (k,i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma Data.matrix (h : Data A P U H N) (κ : Type) :
    Data (fun i : κ × ι => A i.2) P U H N where
  prime i := h.prime i.2
  minimum i := h.minimum i.2
  massPos i := h.massPos i.2
  massLe i := h.massLe i.2
  invLe i := h.invLe i.2
  count i := h.count i.2
  ppos := h.ppos
  upos := h.upos
  hpos := h.hpos
  npos := h.npos

omit [DecidableEq ι] in
lemma modulus_flatten [Fintype κ] (v : κ → Tuple A) :
    modulus (flatten κ A v) = ∏ k, modulus (v k) := by
  rw [modulus,Fintype.prod_prod_type]
  rfl

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Patterns
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels
variable {ι : Type} {P U H N : ℝ}

def exceptionalCost (R : Finset ℕ) (p : ℕ) : ℝ := if p ∈ R then 1 else (p:ℝ)⁻¹

def cost (R S : Finset ℕ) : ℝ := ∏ p ∈ S, exceptionalCost R p

lemma cost_nonneg (R S : Finset ℕ) : 0 ≤ cost R S := by
  apply prod_nonneg
  intro p _
  unfold exceptionalCost
  split <;> positivity

lemma sum_indicator_le (A S : Finset ℕ) :
    (∑ p ∈ A, if p ∈ S then (1:ℝ) else 0) ≤ S.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card (show A.filter (· ∈ S) ⊆ S from fun p hp => (mem_filter.mp hp).2)

lemma cost_insert_le (R S : Finset ℕ) (p : ℕ) :
    cost R (insert p S) ≤ (1 / (p:ℝ) + (if p ∈ S then 1 else 0) +
      (if p ∈ R then 1 else 0)) * cost R S := by
  have h0 := cost_nonneg R S
  by_cases h : p ∈ S
  · rw [insert_eq_of_mem h,ite_eq_left h]
    apply le_mul_of_one_le_left h0
    split <;> linarith only [one_div_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  · unfold cost
    rw [prod_insert h,ite_eq_right h,add_zero]
    apply mul_le_mul_of_nonneg_right _ h0
    unfold exceptionalCost
    split <;> simp [one_div,inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

lemma cost_step (R S A : Finset ℕ) :
    (∑ p : ↥A, cost R (insert (p:ℕ) S)) ≤
      (Band.mass A + S.card + R.card) * cost R S := by
  calc
    _ = ∑ p ∈ A, cost R (insert p S) := by rw [← sum_attach A,attach_eq_univ]
    _ ≤ _ := by
      apply (sum_le_sum (fun p _ => cost_insert_le R S p)).trans
      rw [← sum_mul,sum_add_distrib,sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl
        (sum_indicator_le A S)) (sum_indicator_le A R)) (cost_nonneg R S)

private lemma fin_cost (R : Finset ℕ) (hU : 0 ≤ U) (k : ℕ) (A : Fin k → Finset ℕ)
    (hA : ∀ i, Band.mass (A i) ≤ U) :
    (∑ v : Tuple A, cost R (primes v)) ≤ (U+k+R.card)^k := by
  induction k with
  | zero => simp [primes,cost]
  | succ k ih =>
    let B (i : Fin k) := A i.succ
    have he (p : ↥(A 0)) (v : Tuple B) :
        primes (Fin.consEquiv (fun i => ↥(A i)) (p,v)) = insert (p:ℕ) (primes v) := by
      ext q
      simp only [primes,mem_image,mem_univ,true_and,mem_insert,Fin.consEquiv_apply]
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,eq_comm]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun i => ↥(A i))),Fintype.sum_prod_type,
      sum_comm]
    simp only [he]
    let C : ℝ := U+(↑(k+1:ℕ):ℝ)+R.card
    have hC : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ∑ v : Tuple B, C * cost R (primes v) := by
        apply sum_le_sum
        intro v _
        apply (cost_step R (primes v) (A 0)).trans
        apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ _)
        have hs : #(primes v) ≤ k := by
          simpa [primes] using (card_image_le (s:=univ) (f:=fun i => (v i:ℕ)))
        exact add_le_add (add_le_add (hA 0) (by exact_mod_cast Nat.le_succ_of_le hs)) le_rfl
      _ ≤ _ := by
        rw [← mul_sum,pow_succ']
        apply mul_le_mul_of_nonneg_left _ hC
        exact (ih B (fun i => hA _)).trans (pow_le_pow_left₀ (by positivity)
          (by push_cast; linarith) _)

lemma sum_cost [Fintype ι] [DecidableEq ι] (R : Finset ℕ) (A : ι → Finset ℕ)
    (hU : 0 ≤ U) (hA : ∀ i, Band.mass (A i) ≤ U) :
    (∑ v : Tuple A, cost R (primes v)) ≤ (U+Fintype.card ι+R.card)^Fintype.card ι := by
  let e := Fintype.equivFin ι
  let B (i : Fin (Fintype.card ι)) := A (e.symm i)
  let t : Tuple A ≃ Tuple B := Equiv.piCongrLeft' (fun i => ↥(A i)) e
  apply le_trans _ (fin_cost R hU _ B (fun i => hA _))
  apply le_of_eq
  apply Fintype.sum_equiv t
  intro v
  apply congrArg (cost R)
  ext p
  simp only [primes,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,hi⟩ => ⟨e i,(congrArg (fun j => (v j:ℕ)) (e.symm_apply_apply i)).trans hi⟩,
    fun ⟨i,hi⟩ => ⟨e.symm i,hi⟩⟩

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Bands
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels

def repeatBand (S : Finset ℕ) (k : ℕ) (_i : Fin k) := S
def bands (S T : Finset ℕ) (j l : ℕ) : Fin j ⊕ Fin l → Finset ℕ :=
  Sum.elim (fun _ => S) (fun _ => T)

lemma ρ_repeat (S : Finset ℕ) (k n : ℕ) :
    ρ (repeatBand S k) n = Band.ν S k n := by
  simp only [ρ,repeatBand,combined,modulus,prod_const,card_univ,Fintype.card_fin,
    inv_pow,Int.natCast_dvd_natCast,Band.ν,Band.count]
  rfl

variable {S T : Finset ℕ}

lemma ρ_bands (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T)
    (j l n : ℕ) : ρ (bands S T j l) n = Band.ν S j n * Band.ν T l n := by
  let A := bands S T j l
  let e : Tuple A ≃ (Fin j → ↥S) × (Fin l → ↥T) :=
    Equiv.sumPiEquivProdPi (fun i => ↥(A i))
  have he (u : Fin j → ↥S) (v : Fin l → ↥T) :
      modulus (e.symm (u,v)) = (∏ i, (u i:ℕ)) * (∏ i, (v i:ℕ)) := by
    rw [modulus,Fintype.prod_sum_type]
    rfl
  have hc (u : Fin j → ↥S) (v : Fin l → ↥T) :
      (∏ i, (u i:ℕ)).Coprime (∏ i, (v i:ℕ)) := by
    refine Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_right (fun k _ => ?_))
    apply (Nat.coprime_primes (hS _ (u i).property) (hT _ (v k).property)).mpr
    intro h
    exact disjoint_left.mp hd (u i).property (h.symm ▸ (v k).property)
  have hsum : (∑ v : Tuple A, if (modulus v:ℤ) ∣ n then (1:ℝ) else 0) =
      Band.count S j n * Band.count T l n := by
    rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Band.count,Band.count,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [he]
    have hf : (∏ i, (u i:ℕ)) * (∏ i, (v i:ℕ)) ∣ n ↔
        (∏ i, (u i:ℕ)) ∣ n ∧ (∏ i, (v i:ℕ)) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => (hc u v).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [Int.natCast_dvd_natCast,hf]
    split_ifs <;> grind
  have hmass : combined A = (Band.mass S)^j * (Band.mass T)^l := by
    rw [combined,Fintype.prod_sum_type]
    simp [A,bands]
  rw [ρ,hsum,hmass,Band.ν,Band.ν,mul_inv,inv_pow,inv_pow]
  ring

lemma ρ_mark (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ρ (repeatBand S 1) n = Band.mark S n := by rw [ρ_repeat,Band.nu_one hS]

lemma ρ_joint (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T)
    (j n : ℕ) : ρ (bands S T j 1) n = Band.ν S j n * Band.mark T n := by
  rw [ρ_bands hS hT hd, Band.nu_one hT]

/-- Dyadic prime band with reciprocal mass at least 1/H. -/
structure BandBounds (S : Finset ℕ) (P Y H : ℝ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  span : ∀ p ∈ S, Y ≤ p ∧ (p:ℝ) < 2*Y
  mass : 1 / H ≤ Band.mass S
  ppos : 1 ≤ P
  ple : P ≤ Y
  hpos : 1 ≤ H

variable {P Y Z H : ℝ}

lemma BandBounds.card (h : BandBounds S P Y H) : (S.card:ℝ) ≤ 2*Y := by
  have hsub : S ⊆ Ioc 0 ⌊2*Y⌋₊ := fun p hp => mem_Ioc.mpr
    ⟨(h.prime _ hp).pos,Nat.le_floor (h.span _ hp).2.le⟩
  have he := card_le_card hsub
  rw [Nat.card_Ioc,Nat.sub_zero] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith only [h.ppos,h.ple]))

lemma BandBounds.mass_le (h : BandBounds S P Y H) : Band.mass S ≤ 2 := by
  have hY : 0 < Y := by linarith only [h.ppos,h.ple]
  calc
    _ ≤ ∑ _p ∈ S, 1/Y := sum_le_sum fun p hp => one_div_le_one_div_of_le hY (h.span _ hp).1
    _ = (S.card:ℝ)/Y := by rw [sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hY).mpr h.card

lemma BandBounds.mass_pos (h : BandBounds S P Y H) : 0 < Band.mass S :=
  lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans_le h.hpos)) h.mass

lemma BandBounds.inv_le (h : BandBounds S P Y H) : (Band.mass S)⁻¹ ≤ H := by
  have hh := inv_anti₀ (one_div_pos.mpr (zero_lt_one.trans_le h.hpos)) h.mass
  simpa using hh

lemma BandBounds.repeat (h : BandBounds S P Y H) (j : ℕ) :
    Data (repeatBand S j) P 2 H (2*Y) where
  prime _ := h.prime
  minimum _ p hp := h.ple.trans (h.span p hp).1
  massPos _ := h.mass_pos
  massLe _ := h.mass_le
  invLe _ := h.inv_le
  count _ := h.card
  ppos := h.ppos
  upos := by norm_num
  hpos := h.hpos
  npos := by linarith only [h.ppos,h.ple]

lemma BandBounds.pair (hs : BandBounds S P Y H) (ht : BandBounds T P Z H)
    (hyz : Y ≤ Z) (j l : ℕ) :
    Data (bands S T j l) P 2 H (2*Z) where
  prime i := by cases i; exact hs.prime; exact ht.prime
  minimum i p hp := by
    cases i
    · exact hs.ple.trans (hs.span p hp).1
    · exact ht.ple.trans (ht.span p hp).1
  massPos i := by cases i; exact hs.mass_pos; exact ht.mass_pos
  massLe i := by cases i; exact hs.mass_le; exact ht.mass_le
  invLe i := by cases i; exact hs.inv_le; exact ht.inv_le
  count i := by
    cases i
    · exact hs.card.trans (by linarith only [hyz])
    · exact ht.card
  ppos := hs.ppos
  upos := by norm_num
  hpos := hs.hpos
  npos := by linarith only [ht.ppos,ht.ple]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.CRT
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

/-- Any integer translate of a complete-period count loses at most one
at either endpoint. -/
lemma abs_sum_dvd (z : ℤ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range n, if (d:ℤ) ∣ z+i then (1:ℝ) else 0) - n * (d:ℝ)⁻¹| ≤ 1 := by
  refine abs_le.mpr ⟨?_,by linarith only [Divisors.sum_shift_dvd_le z n hd]⟩
  let a := ((z - 1) % (d : ℤ)).toNat
  have h0 : 0 ≤ (z-1) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (z-1) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have ha : a < d := by unfold a; omega
  have he (i : ℕ) : (d : ℤ) ∣ z+i ↔ d ∣ a+i+1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.natCast_add, Int.natCast_one,
      show (a:ℤ) = (z-1) % (d:ℤ) from Int.toNat_of_nonneg h0, add_assoc]
    conv_lhs => rw [show z+(i:ℤ) = z-1+(i+1) by omega]
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod, Int.emod_emod]
  let f (j : ℕ) := if d ∣ j+1 then (1:ℝ) else 0
  have hv : ∑ i ∈ range n, f (a+i) = ∑ i ∈ range (a+n), f i := by
    rw [sum_range_add,show ∑ i ∈ range a, f i = 0 by
      simp only [f, Swap.sum_dvd, Nat.div_eq_of_lt ha,Nat.cast_zero],zero_add]
  simp only [he]
  rw [hv]
  have h := (abs_le.mp (Swap.abs_sum_dvd_sub (a+n) hd)).1
  simp only [Nat.cast_add,div_eq_mul_inv,add_mul] at h
  exact h.trans (sub_le_sub_left (le_add_of_nonneg_left (by positivity)) _)

variable {κ : Type} [Fintype κ]

def event (d : κ → ℕ) (z : κ → ℤ) (x : ℤ) : ℝ :=
  ∏ i, if (d i:ℤ) ∣ x+z i then (1:ℝ) else 0

lemma event_yes {d : κ → ℕ} {z : κ → ℤ} {x : ℤ}
    (h : ∀ i, (d i:ℤ) ∣ x+z i) : event d z x = 1 := prod_eq_one fun i _ => ite_eq_left (h i)

lemma event_no {d : κ → ℕ} {z : κ → ℤ} {x : ℤ}
    (h : ¬ ∀ i, (d i:ℤ) ∣ x+z i) : event d z x = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma event_nonneg (d : κ → ℕ) (z : κ → ℤ) (x : ℤ) :
    0 ≤ event d z x := prod_nonneg fun i _ => by split <;> simp

lemma exists_solution {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) :
    ∃ x : ℤ, ∀ i, (d i:ℤ) ∣ x+z i := by
  let a (i : κ) := ((-z i) % (d i:ℤ)).toNat
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a d univ
    (fun i _ => (hd i).ne') (fun _ _ _ _ h => hco h)
  refine ⟨x,?_⟩
  intro i
  have he := Int.natCast_modEq_iff.mpr (hx i (mem_univ _))
  unfold a at he
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hd i).ne'))] at he
  simpa only [sub_neg_eq_add] using
    Int.modEq_iff_dvd.mp (he.trans (Int.mod_modEq _ _)).symm

lemma event_crt {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) :
    ∃ r : ℤ, ∀ x, event d z x =
      if ((↑(∏ i,d i):ℤ) ∣ x-r) then (1:ℝ) else 0 := by
  obtain ⟨r,hr⟩ := exists_solution hd hco z
  refine ⟨r,?_⟩
  intro x
  by_cases h : ∀ i, (d i:ℤ) ∣ x+z i
  · rw [event_yes h,eq_comm]
    apply ite_eq_left
    rw [Nat.cast_prod]
    apply prod_dvd_of_coprime (fun i _ j _ hij => (hco hij).isCoprime)
    intro i _
    simpa only [add_sub_add_right_eq_sub] using dvd_sub (h i) (hr i)
  · rw [event_no h,eq_comm]
    apply ite_eq_right
    intro hx
    apply h
    intro i
    have hdx := (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem d (mem_univ i))).trans hx
    rw [show x+z i = x-r+(r+z i) by abel]
    exact dvd_add hdx (hr i)

lemma abs_sum_event_crt {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event d z (a+t)) - n * ((↑(∏ i,d i):ℝ)⁻¹)| ≤ 1 := by
  obtain ⟨r,hr⟩ := event_crt hd hco z
  simp only [hr,add_sub_right_comm a _ r]
  exact abs_sum_dvd (a-r) n (prod_pos fun i _ => hd i)

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Radical
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} {P U H N : ℝ}

def rad (S : Finset ℕ) := ∏ p ∈ S,p

lemma rad_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : 0 < rad S :=
  prod_pos fun _p hp => (hs _ hp).pos

lemma rad_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {x : ℤ}
    (h : ∀ p ∈ S, (p:ℤ) ∣ x) : (rad S:ℤ) ∣ x := by
  rw [rad,Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p:ℤ))
    (fun p hp q hq hn => ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hn).isCoprime) h

lemma cost_bound (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (rad S:ℝ)⁻¹ ≤ cost R S := by
  rw [rad,Nat.cast_prod,← prod_inv_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  unfold exceptionalCost
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).pos)
  · exact le_rfl

lemma cost_saving (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hpr : p ∈ R) (hp : p ∈ S) (hl : P ≤ p) (hp0 : 0 < P) :
    (rad S:ℝ)⁻¹ ≤ P⁻¹ * cost R S := by
  have he : rad S = p*rad (S.erase p) := (mul_prod_erase _ _ hp).symm
  have hc : cost R S = cost R (S.erase p) := by
    unfold cost
    rw [← mul_prod_erase S _ hp,show exceptionalCost R p = 1 from ite_eq_left hpr,one_mul]
  rw [he,hc,Nat.cast_mul,mul_inv]
  exact mul_le_mul (inv_anti₀ hp0 hl)
    (cost_bound _ _ (fun q hq => hs _ (mem_of_mem_erase hq))) (by positivity) (by positivity)

variable [Fintype ι] {A : ι → Finset ℕ}

lemma Data.rad_mod (h : Data A P U H N) (v : Tuple A) :
    rad (primes v) ∣ modulus v := by
  apply Int.natCast_dvd_natCast.mp
  apply rad_dvd (fun p hp => (h.mem v hp).1)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun i => (v i:ℕ)) hi)

lemma Data.repeated (h : Data A P U H N) (v : Tuple A) {i j : ι} (hne : i ≠ j)
    (he : (v i:ℕ) = v j) :
    (v i:ℕ) * rad (primes v) ∣ modulus v := by
  classical
  have ha : rad (primes v) ∣ ∏ k ∈ univ.erase i, (v k:ℕ) := by
    apply Int.natCast_dvd_natCast.mp
    apply rad_dvd (fun p hp => (h.mem v hp).1)
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    apply Int.natCast_dvd_natCast.mpr
    by_cases hki : k = i
    · rw [hki,he]
      exact dvd_prod_of_mem (fun k => (v k:ℕ)) (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
    · exact dvd_prod_of_mem (fun k => (v k:ℕ)) (mem_erase.mpr ⟨hki,hk⟩)
  rw [modulus,← mul_prod_erase _ _ (mem_univ i)]
  exact mul_dvd_mul_left _ ha

lemma Data.repeated_saving (h : Data A P U H N) (R : Finset ℕ) (v : Tuple A)
    {i j : ι} (hne : i ≠ j) (he : (v i:ℕ) = v j) :
    (modulus v:ℝ)⁻¹ ≤ P⁻¹ * cost R (primes v) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hv : 0 < (v i:ℕ) * rad (primes v) :=
    Nat.mul_pos (h.prime i _ (v i).property).pos (rad_pos (fun p hp => (h.mem v hp).1))
  have hle := Nat.le_of_dvd (h.mod_pos v) (h.repeated v hne he)
  apply (inv_anti₀ (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hle)).trans
  rw [Nat.cast_mul,mul_inv]
  exact mul_le_mul (inv_anti₀ hp (h.minimum i _ (v i).property))
    (cost_bound _ _ (fun p hp => (h.mem v hp).1)) (by positivity) (by positivity)

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Shared
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real
variable {κ ι : Type} [Fintype κ] [Fintype ι]
variable {A : ι → Finset ℕ} {P U H N : ℝ}

/-- The exceptional primes are the prime divisors of nonzero pair differences. -/
def bad (z : κ → ℤ) := (univ : Finset (κ × κ)).biUnion
  (fun e => (z e.1 - z e.2).natAbs.primeFactors)

lemma bad_mem {z : κ → ℤ} (hz : Function.Injective z) {i j : κ} (hij : i ≠ j)
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ z i-z j) :
    p ∈ bad z := by
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,?_,?_⟩⟩
  · simpa using Int.natAbs_dvd_natAbs.mpr hd
  · exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hz.ne hij))

lemma card_factors_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hn : (n:ℝ) ≤ exp L) :
    (n.primeFactors.card:ℝ) ≤ 2*L := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp only [h,Nat.primeFactors_zero,card_empty,Nat.cast_zero]; positivity
  have h2 : 2^(n.primeFactors.card) ≤ n := by
    apply le_trans _ (Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he := log_le_log (show (0:ℝ) < 2^n.primeFactors.card by positivity)
    ((show (2:ℝ)^n.primeFactors.card ≤ n by exact_mod_cast h2).trans hn)
  rw [log_pow,log_exp] at he
  have hlog := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [log_inv] at hlog
  have hh : (1:ℝ)/2 ≤ log 2 := by linarith only [hlog]
  linarith only [he,mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg n.primeFactors.card : (0:ℝ) ≤ n.primeFactors.card)]

lemma bad_card {z : κ → ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ exp L) :
    ((bad z).card:ℝ) ≤ (Fintype.card κ:ℝ)^2 * (2*L) := by
  unfold bad
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have he : (Fintype.card κ:ℝ)^2 * (2*L) = ∑ _i : κ × κ, 2*L := by
    simp [Fintype.card_prod,sq]
  rw [he]
  exact sum_le_sum fun i _ => card_factors_le hL (hz i.1 i.2)

def row (v : κ → Tuple A) := fun k => modulus (v k)

omit [Fintype κ] in
lemma slot_dvd (v : κ → Tuple A) (k : κ) (i : ι) : (v k i:ℕ) ∣ row v k :=
  dvd_prod_of_mem (fun i => (v k i:ℕ)) (mem_univ i)

lemma Data.coset (h : Data A P U H N) (v : κ → Tuple A) (z : κ → ℤ)
    {x y : ℤ} (hx : ∀ k, (row v k:ℤ) ∣ x+z k) (hy : ∀ k, (row v k:ℤ) ∣ y+z k) :
    (rad (primes (flatten κ A v)):ℤ) ∣ x-y := by
  apply rad_dvd (fun p hp => ((h.matrix κ).mem _ hp).1)
  intro p hp
  obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp hp
  have hd := Int.natCast_dvd_natCast.mpr (slot_dvd v k i)
  simpa only [add_sub_add_right_eq_sub] using! hd.trans (dvd_sub (hx k) (hy k))

lemma Data.event_upper (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsol : ∀ x : ℤ, (∀ k, (row v k:ℤ) ∣ x+z k) →
      (rad (primes (flatten κ A v)):ℝ)⁻¹ ≤ c) :
    ∑ t ∈ range n, event (row v) z (a+t) ≤ 1 + n*c := by
  by_cases hx : ∃ x : ℤ, ∀ k, (row v k:ℤ) ∣ x+z k
  · obtain ⟨x,hx⟩ := hx
    let d := rad (primes (flatten κ A v))
    have hd : 0 < d := rad_pos (fun p hp => ((h.matrix κ).mem _ hp).1)
    calc
      (∑ t ∈ range n, event (row v) z (a+t)) ≤ ∑ t ∈ range n, if (d:ℤ) ∣ a-x+t then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro t ht
        by_cases ht' : ∀ k, (row v k:ℤ) ∣ a+t+z k
        · rw [event_yes ht',← add_sub_right_comm a (t:ℤ) x, ite_eq_left (h.coset v z ht' hx)]
        · rw [event_no ht']
          split <;> simp
      _ ≤ n * (d:ℝ)⁻¹ + 1 := Divisors.sum_shift_dvd_le _ _ hd
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsol x hx) (by positivity))
  · push Not at hx
    have hzero (t : ℕ) : event (row v) z (a+t) = 0 :=
      event_no (fun hh => by obtain ⟨k,hk⟩ := hx (a+t); exact hk (hh k))
    simp only [hzero,sum_const_zero]
    positivity

/-- A repeated label in two different rows is the only obstruction to
the exact independent density formula. Repeated labels within one row
are kept with their full powers, covered by Chinese remaindering. -/
lemma Data.event_distinct (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (hz : Function.Injective z) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event (row v) z (a+t)) -
      n * (modulus (flatten κ A v):ℝ)⁻¹| ≤
      1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hc : 0 ≤ P⁻¹ * cost (bad z) (primes (flatten κ A v)) :=
    mul_nonneg (by positivity) (cost_nonneg ..)
  by_cases hne : ∀ k m : κ, k ≠ m → ∀ i j : ι, (v k i:ℕ) ≠ v m j
  · have hco : Pairwise (Function.onFun Nat.Coprime (row v)) := by
      intro k m hkm
      apply Nat.Coprime.prod_right (s:=fun j => (v m j:ℕ))
      intro j _
      apply Nat.Coprime.prod_left (s:=fun i => (v k i:ℕ))
      intro i _
      exact (Nat.coprime_primes (h.prime _ _ (v k i).property)
        (h.prime _ _ (v m j).property)).mpr (hne _ _ hkm _ _)
    rw [modulus_flatten]
    exact (abs_sum_event_crt (fun k => h.mod_pos (v k)) hco z a n).trans
      (le_add_of_nonneg_right (by positivity))
  · push Not at hne
    obtain ⟨k,m,hkm,i,j,he⟩ := hne
    have H1 := (h.matrix κ).repeated_saving (bad z) (flatten κ A v)
      (show (k,i) ≠ (m,j) from fun e => hkm (congrArg Prod.fst e)) he
    have H2 : ∑ t ∈ range n, event (row v) z (a+t) ≤
        1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
      apply h.event_upper _ _ _ _ hc
      intro x hx
      have hk := (Int.natCast_dvd_natCast.mpr (slot_dvd v k i)).trans (hx k)
      have hm := (Int.natCast_dvd_natCast.mpr (slot_dvd v m j)).trans (hx m)
      rw [← he] at hm
      have hd := dvd_sub hk hm
      rw [add_sub_add_left_eq_sub] at hd
      have hb := bad_mem hz hkm (h.prime _ _ (v k i).property) hd
      have hmem : (v k i:ℕ) ∈ primes (flatten κ A v) :=
        mem_image.mpr ⟨(k,i),mem_univ _,rfl⟩
      exact cost_saving _ _ (fun p hp => ((h.matrix κ).mem _ hp).1) hb hmem
        (h.minimum _ _ (v k i).property) hp
    have hl : 0 ≤ ∑ t ∈ range n, event (row v) z (a+t) :=
      sum_nonneg fun _ _ => event_nonneg _ _ _
    exact abs_le.mpr ⟨by linarith only [hl,mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg n)],
      (sub_le_self _ (by positivity)).trans H2⟩

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Moments
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

abbrev rows (κ : Type) (A : ι → Finset ℕ) (i : κ × ι) := A i.2

def raw (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ w : Tuple (rows κ A),
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a+t)

omit [DecidableEq κ] in
def moment (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, ρ A (a+t+z k)

omit [DecidableEq κ] in
lemma moment_nonneg (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    0 ≤ moment A z a n := sum_nonneg fun _t _ => prod_nonneg fun _k _ => ρ_nonneg ..

omit [DecidableEq ι] [DecidableEq κ] in
lemma combined_rows (A : ι → Finset ℕ) :
    combined (rows κ A) = (combined A)^Fintype.card κ := by
  unfold combined rows
  rw [Fintype.prod_prod_type]
  simp

lemma moment_eq (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n = (combined (rows κ A))⁻¹ * raw A z a n := by
  rw [moment,raw, sum_comm (s:=univ),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (flatten κ A),combined_rows]
  simp only [ρ,prod_mul_distrib,prod_const,card_univ,inv_pow,Equiv.symm_apply_apply]
  rw [Fintype.prod_sum]
  rfl

/-- Explicit finite moment bound. R is an upper bound for the number of
rows and K bounds the total number of slots. The final multiplier is 1/P
for the independent-density estimate and 1 for the unrestricted upper bound. -/
def budget (R K n : ℕ) (U H N L d : ℝ) : ℝ :=
  H^K * (N^K + n*d*(1+U+K+(R:ℝ)^2*(2*L))^K)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma Data.budget_nonneg (h : Data A P U H N) (R K n : ℕ) (hL : 0 ≤ L) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ budget R K n U H N L d := by
  have hH := zero_le_one.trans h.hpos
  have hN := zero_le_one.trans h.npos
  have hU := h.upos
  unfold budget
  positivity

private lemma Data.cost_sum (h : Data A P U H N) {R K n : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L) {d : ℝ} (hd : 0 ≤ d)
    (B : Finset ℕ) (hb : (B.card:ℝ) ≤ (R:ℝ)^2*(2*L)) :
    (combined (rows κ A))⁻¹ *
      (∑ w : Tuple (rows κ A), (1 + n * (d * cost B (primes w)))) ≤
      budget R K n U H N L d := by
  have hm := h.matrix κ
  have hH := zero_le_one.trans h.hpos
  have hU := h.upos
  have hs : (combined (rows κ A))⁻¹ ≤ H^K :=
    hm.combined_inv_le.trans (pow_le_pow_right₀ h.hpos hK)
  have hn : (Fintype.card (Tuple (rows κ A)):ℝ) ≤ N^K :=
    hm.tuple_count.trans (pow_le_pow_right₀ h.npos hK)
  have he : U + (Fintype.card (κ × ι):ℝ) + B.card ≤ 1 + U + K + (R:ℝ)^2*(2*L) := by
    linarith only [hb,(Nat.cast_le.mpr hK : (Fintype.card (κ × ι):ℝ) ≤ K)]
  have hc : 1 ≤ 1 + U + K + (R:ℝ)^2*(2*L) := by
    linarith only [he,hU,Nat.cast_nonneg (Fintype.card (κ × ι)) (α:=ℝ),
      Nat.cast_nonneg B.card (α:=ℝ),hL,show (0:ℝ) ≤ (R:ℝ)^2*(2*L) by positivity,Nat.cast_nonneg K (α:=ℝ)]
  have hcost := (sum_cost B (rows κ A) hU hm.massLe).trans
    ((pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hc hK))
  apply mul_le_mul hs _ (sum_nonneg fun w _ =>
    (add_nonneg) zero_le_one (mul_nonneg (by positivity) (mul_nonneg hd (cost_nonneg ..))))
    (by positivity)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,← mul_sum,mul_assoc]
  exact add_le_add hn (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost hd)
    (by positivity))

/-- Arbitrary repeated shifts. -/
theorem Data.moment_upper (h : Data A P U H N) {R K : ℕ} (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n ≤ budget R K n U H N L 1 := by
  rw [moment_eq]
  refine le_trans ?_ (h.cost_sum hK hL zero_le_one ∅ (by simp; positivity))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (h.matrix κ).combined_pos.le)
  apply sum_le_sum
  intro w _
  rw [one_mul]
  apply h.event_upper _ _ _ _ (cost_nonneg _ _)
  intro x hx
  rw [Equiv.apply_symm_apply]
  exact cost_bound _ _ fun p hp => ((h.matrix κ).mem w hp).1

/-- Distinct shifts. Exact reciprocal product as main term, with a power
saving in the smallest label size. This allows arbitrarily many slots. -/
theorem Data.moment_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L)
    (z : κ → ℤ) (hz : Function.Injective z) (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L)
    (a : ℤ) (n : ℕ) :
    |moment A z a n - n| ≤ budget R K n U H N L P⁻¹ := by
  have hp := zero_le_one.trans h.ppos
  have hb := (bad_card hL hz').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hR) 2) (by positivity))
  let V := combined (rows κ A)
  have hv : 0 < V := (h.matrix κ).combined_pos
  have hc (m : ℕ) :
      (m:ℝ) = V⁻¹ * ∑ w : Tuple (rows κ A), m * (modulus w:ℝ)⁻¹ := by
    rw [← mul_sum,sum_reciprocal,mul_left_comm,inv_mul_cancel₀ hv.ne',mul_one]
  have he : moment A z a n - n = V⁻¹ * ∑ w : Tuple (rows κ A),
      ((∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a+t)) -
      n * (modulus w:ℝ)⁻¹) := by
    rw [sum_sub_distrib,mul_sub,← hc n,moment_eq]
    rfl
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le)]
  refine le_trans ?_ (h.cost_sum hK hL (inv_nonneg.mpr hp) (bad z) hb)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  simpa only [Equiv.apply_symm_apply] using!
    (h.event_distinct ((flatten κ A).symm w) z hz a n)

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Centered
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

def centered (A : ι → Finset ℕ) (x : ℤ) := ρ A x - 1
def centeredSum (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, centered A (a+t+z k)

omit [Fintype κ] [DecidableEq κ] in
lemma prod_partial (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) (s : Finset κ) :
    ∑ t ∈ range n, ∏ i ∈ s, ρ A (a+t+z i) =
      moment A (fun i : ↥s => z i) a n := by
  apply sum_congr rfl
  intro t _
  rw [← prod_attach,attach_eq_univ]

lemma centered_expansion [Nonempty κ] (A : ι → Finset ℕ)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) (c : ℝ) :
    centeredSum A z a n =
    ∑ s ∈ (univ : Finset κ).powerset,
      (-1:ℝ)^s.card * (moment A (fun i : ↥(univ \ s : Finset κ) => z i) a n - c) := by
  have hzero : ∑ s ∈ (univ : Finset κ).powerset, (-1:ℝ)^s.card = 0 := by
    have he := prod_sub (fun _ : κ => (1:ℝ)) (fun _ => 1) univ
    simpa using he.symm
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hzero,zero_mul,sub_zero]
  unfold centeredSum centered
  simp only [prod_sub,prod_const_one,mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum,prod_partial]

lemma centered_estimate [Nonempty κ] (A : ι → Finset ℕ)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) (c : ℝ) {B : ℝ}
    (h : ∀ s : Finset κ, |moment A (fun i : ↥s => z i) a n - c| ≤ B) :
    |centeredSum A z a n| ≤ 2^Fintype.card κ * B := by
  rw [centered_expansion A z a n c]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset κ).powerset, B := by
      apply sum_le_sum
      intro s _
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact h _
    _ = _ := by simp

variable [Nonempty κ]

theorem Data.centered_upper (h : Data A P U H N) {R K : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    |centeredSum A z a n| ≤ 2^Fintype.card κ * budget R K n U H N L 1 := by
  apply centered_estimate A z a n 0
  intro s
  rw [sub_zero,abs_of_nonneg (moment_nonneg ..)]
  apply h.moment_upper _ hL
  rw [Fintype.card_prod] at hK ⊢
  exact (Nat.mul_le_mul_right _
    (show Fintype.card ↥s ≤ Fintype.card κ by simpa using card_le_univ s)).trans hK

theorem Data.centered_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) :
    |centeredSum A z a n| ≤ 2^Fintype.card κ * budget R K n U H N L P⁻¹ := by
  apply centered_estimate A z a n n
  intro s
  have hs : Fintype.card ↥s ≤ Fintype.card κ := by simpa using card_le_univ s
  refine h.moment_distinct (hs.trans hR) ?_ hL _
    (hz.comp Subtype.val_injective) (fun i j => hz' i j) a n
  rw [Fintype.card_prod] at hK ⊢
  exact (Nat.mul_le_mul_right _ hs).trans hK

omit [Fintype κ] [DecidableEq κ] in
lemma centered_abs_pow (A : ι → Finset ℕ) (z : ℤ) (k : ℕ) :
    |centered A z|^k ≤ (ρ A z)^k + 1 := by
  have h0 := ρ_nonneg A z
  unfold centered
  by_cases h : 1 ≤ ρ A z
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ zero_le_one) _).trans
      (le_add_of_nonneg_right zero_le_one)
  · rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]
    have he := pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr (not_le.mp h).le))
      (show -(ρ A z-1) ≤ 1 by linarith only [h0]) k
    rw [one_pow] at he
    exact he.trans (le_add_of_nonneg_left (by positivity))

omit [Fintype κ] [DecidableEq κ] in
theorem Data.centered_pow (h : Data A P U H N)
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, |centered A (a+t)|^k) ≤
      budget k (k*Fintype.card ι) n U H N 0 1 + n := by
  apply (sum_le_sum (s:=range n) (fun t _ => centered_abs_pow A (a+t) k)).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine add_le_add ?_ le_rfl
  have he := h.moment_upper (R:=k) (K:=k*Fintype.card ι)
    (κ:=Fin k) (by simp) (by exact le_refl (0:ℝ)) (fun _ => 0) a n
  simpa only [moment,add_zero,prod_const,card_univ,Fintype.card_fin] using! he

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Envelope
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- An envelope for the arithmetic parameters, so that the whole conclusion
can be used via log-size comparisons with the test parameter p. -/
def perSlot (T i : ℕ) (U H L : ℝ) :=
  H * (1 + U + (↑(T*i:ℕ):ℝ) + (T:ℝ)^2*(2*L))

structure Envelope (T i n : ℕ) (P U H N L p : ℝ) : Prop where
  PP : 1 ≤ P
  UU : 0 ≤ U
  HH : 1 ≤ H
  NN : 1 ≤ N
  LL : 0 ≤ L
  interval : P*(H*N)^(T*i) ≤ n
  small : (perSlot T i U H L)^i ≤ exp (p/128)
  big : 64 ≤ p

variable {T i n : ℕ} {P U H N L p : ℝ}

lemma Envelope.nonneg (e : Envelope T i n P U H N L p) :
    1 ≤ perSlot T i U H L := by
  have h₁ : 0 ≤ (T:ℝ)^2*(2*L) := by have := e.LL; positivity
  exact one_le_mul_of_one_le_of_one_le e.HH
    (by linarith only [h₁,e.UU,Nat.cast_nonneg (T*i) (α:=ℝ)])

lemma Envelope.raw (e : Envelope T i n P U H N L p) {R : ℕ} (hR : R ≤ T)
    {l d : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) (hd : P⁻¹ ≤ d) :
    budget R (R*i) n U H N l d ≤ 2*n*d*exp ((p/128)*R) := by
  have hH := zero_le_one.trans e.HH
  have hN := zero_le_one.trans e.NN
  have hP : 0 < P := zero_lt_one.trans_le e.PP
  have hU := e.UU
  have hd0 := (inv_nonneg.mpr hP.le).trans hd
  have h₁ : H^(R*i) * N^(R*i) ≤ n*d := by
    rw [← mul_pow]
    have he := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le e.HH e.NN)
      (Nat.mul_le_mul_right i hR)
    have hx := (le_inv_mul_iff₀ hP).mpr e.interval
    exact he.trans (hx.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd (by positivity)))
  have h₂ : H^(R*i)*(1+U+(↑(R*i:ℕ):ℝ)+(R:ℝ)^2*(2*l))^(R*i) ≤ exp ((p/128)*R) := by
    rw [← mul_pow,mul_comm (p/128),exp_nat_mul]
    have he : H*(1+U+(↑(R*i:ℕ):ℝ)+(R:ℝ)^2*(2*l)) ≤ perSlot T i U H L := by
      unfold perSlot
      have hr : (R:ℝ) ≤ T := Nat.cast_le.mpr hR
      have hri : (↑(R*i:ℕ):ℝ) ≤ (↑(T*i:ℕ):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_right i hR)
      apply mul_le_mul_of_nonneg_left _ hH
      exact add_le_add (add_le_add le_rfl hri)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) (by linarith only [hlL])
          (by positivity) (by positivity))
    apply (pow_le_pow_left₀ (by positivity) he (R*i)).trans
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans e.nonneg) _) e.small _
  have h₃ : 1 ≤ exp ((p/128)*R) := one_le_exp_iff.mpr (by
    have hp : 0 ≤ p := by linarith only [e.big]
    positivity)
  have h₄ := h₁.trans (le_mul_of_one_le_right (show (0:ℝ) ≤ n*d by positivity) h₃)
  unfold budget
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ n*d by positivity)]

lemma Envelope.input (e : Envelope T i n P U H N L p) {R : ℕ}
    (hR : R ≤ T) (hr : 2 ≤ R) :
    budget R (R*i) n U H N 0 1 + n ≤ n*exp (p*R/32) := by
  have h := e.raw hR (le_refl 0) e.LL (inv_le_one_of_one_le₀ e.PP)
  have hp : 0 ≤ p := by linarith only [e.big]
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
  have he : 3 ≤ exp (p*R/32-(p/128)*R) := by
    linarith only [add_one_le_exp (p*R/32-(p/128)*R),mul_le_mul e.big hr'
      (show (0:ℝ) ≤ 2 by norm_num) hp]
  have he' : 3*exp ((p/128)*R) ≤ exp (p*R/32) := by
    rw [exp_sub] at he
    exact (le_div_iff₀ (exp_pos _)).mp he
  have h1 : 1 ≤ exp ((p/128)*R) := one_le_exp_iff.mpr (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)]

lemma Envelope.second (e : Envelope T i n P U H N L p) (hT : 2 ≤ T) :
    budget 2 (2*i) n U H N 0 1 + n ≤ n*exp (p/16) := by
  have h := e.input hT le_rfl
  rw [Nat.cast_ofNat,show p*2/32=p/16 by ring] at h
  exact h

lemma Envelope.high (e : Envelope T i n P U H N L p)
    {R k : ℕ} (hR : R+k ≤ T) (hr : 2 ≤ R) (hk : R ≤ k) :
    budget (R+k) ((R+k)*i) n U H N 0 1 + n ≤ n*exp (p*k/8) := by
  have hp : 0 ≤ p := by linarith only [e.big]
  apply (e.input hR (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (show (↑(R+k:ℕ):ℝ) ≤ 4*k by
    exact_mod_cast (show R+k ≤ 4*k by omega)) hp]

private lemma exp_step {R : ℕ} (hr : 1 ≤ R) (hp : 64 ≤ p) {q : ℝ} (hpq : p ≤ q) :
    2^R * 2 * (1+(R:ℝ)^2) * exp (p/128 * R) ≤ exp ((R:ℝ)*q) := by
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have h1 : (2:ℝ)^R ≤ exp R := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) R
    rw [← exp_nat_mul,mul_one] at he
    exact he
  have h2 : 2 ≤ exp R := by linarith only [hr',add_one_le_exp R]
  have h3 : 1+(R:ℝ)^2 ≤ exp R * exp R := by
    have he := add_one_le_exp R
    linarith only [hr',mul_le_mul he he (by positivity) (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
      h3 (by positivity) (by positivity)) (exp_pos (p/128*R)).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg R)]

lemma Envelope.cube (e : Envelope T i n P U H N L p) {R D : ℕ}
    (hR : R ≤ T) (hr : 1 ≤ R) {q : ℝ} (hpq : p ≤ q)
    (hP : exp (5*R*q) ≤ P) (hD : P ≤ D) :
    2^R * budget R (R*i) n U H N L P⁻¹ +
      ((R:ℝ) * (R*(D:ℝ)⁻¹)) * (2^R * budget R (R*i) n U H N L 1)
      ≤ n * exp (-4*R*q) := by
  have hl : 0 < P := zero_lt_one.trans_le e.PP
  have h₁ := e.raw hR e.LL le_rfl (le_refl P⁻¹)
  have h₂ := e.raw hR e.LL le_rfl (inv_le_one_of_one_le₀ e.PP)
  have h3 : (D:ℝ)⁻¹ ≤ P⁻¹ := inv_anti₀ hl hD
  have h4 := exp_step hr e.big hpq
  calc
    _ ≤ 2^R * (2*n*P⁻¹*exp ((p/128)*R)) +
        ((R:ℝ) * (R*(D:ℝ)⁻¹)) * (2^R * (2*n*1*exp ((p/128)*R))) :=
      (add_le_add) (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))
    _ ≤ 2^R * (2*n*P⁻¹*exp ((p/128)*R)) +
        ((R:ℝ) * (R*P⁻¹)) * (2^R * (2*n*1*exp ((p/128)*R))) :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity))
        (by positivity))
    _ = n * ((2^R * 2 * (1+(R:ℝ)^2) * exp (p/128 * R)) * P⁻¹) := by ring
    _ ≤ n * (exp ((R:ℝ)*q)*(exp (5*R*q))⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul h4 (inv_anti₀ (exp_pos _) hP) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← exp_neg,← exp_add,show (R:ℝ)*q + -(5*R*q) = -4*R*q by ring]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Range
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- Small arithmetic parameters at r = log log log X. The location of the
averaging interval is unrestricted. Its integer length is n. -/
structure Range (i n : ℕ) (P U H N L r : ℝ) : Prop where
  large : 100 ≤ r
  slots : (i:ℝ) ≤ 2*r
  pmin : 1 ≤ P
  pmax : P ≤ exp (exp (4*r))
  umin : 0 ≤ U
  umax : U ≤ 2
  hmin : 1 ≤ H
  hmax : H ≤ exp (6*r)
  nmin : 1 ≤ N
  nmax : N ≤ exp (exp (4*r))
  lmin : 0 ≤ L
  lmax : L ≤ exp (4*r)
  wide : exp (exp (7*r)) ≤ n

variable {r U H L N P p : ℝ} {i T n : ℕ}

lemma exp_twice (hr : 100 ≤ r) : 2*r ≤ exp r := by
  have h := add_one_le_exp (r/2)
  have h0 : 0 < r := by linarith
  have hh := mul_le_mul h h (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves] at hh
  nlinarith only [hh,hr]

lemma perSlot_bound (hr : 100 ≤ r) (hT : (T:ℝ) ≤ exp r) (hi : (i:ℝ) ≤ 2*r)
    (hu : U ≤ 2) (hh0 : 0 ≤ H) (hh : H ≤ exp (6*r))
    (hl : L ≤ exp (4*r)) :
    perSlot T i U H L ≤ exp (14*r) := by
  have hpos : 0 < r := by linarith
  have ht := mul_le_mul hT (hi.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  rw [← exp_add] at ht
  have h1 : (↑(T*i:ℕ):ℝ) ≤ exp (6*r) := by
    rw [Nat.cast_mul]
    exact ht.trans (exp_le_exp.mpr (by linarith only [hpos]))
  have h2 : (T:ℝ)^2 * L ≤ exp (6*r) := by
    rw [show 6*r=r+r+4*r by ring,exp_add,exp_add]
    apply le_trans (b := T^2*exp (4*r)) (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hT) (by positivity)
  have h3 := one_le_exp_iff.mpr (show 0 ≤ 6*r by positivity)
  have h4 : 6 ≤ exp (2*r) := by linarith only [add_one_le_exp (2*r),hr]
  have h5 : 1+U+(↑(T*i:ℕ):ℝ)+(T:ℝ)^2*(2*L) ≤ exp (8*r) := by
    rw [show 8*r=2*r+6*r by ring,exp_add]
    linarith only [h1,h2,h3,hu,mul_le_mul_of_nonneg_right h4 (exp_pos (6*r)).le]
  unfold perSlot
  rw [show 14*r=6*r+8*r by ring,exp_add]
  exact (mul_le_mul_of_nonneg_left h5 hh0).trans
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le)

lemma Range.rounding (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r) :
    P * (H*N)^(T*i) ≤ n := by
  have hr := w.large
  have hpos : 0 < r := by linarith
  have h4 : 6*r ≤ exp (4*r) := by
    have he := exp_twice (show 100 ≤ 4*r by linarith)
    linarith only [he,hpos]
  have hn := zero_le_one.trans w.nmin
  have hh := zero_le_one.trans w.hmin
  have h5 := mul_le_mul (w.hmax.trans (exp_le_exp.mpr h4)) w.nmax hn (exp_pos _).le
  rw [← exp_add] at h5
  have h6 := mul_le_mul hT (w.slots.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  have h7 : exp (4*r) ≤ exp (6*r) := exp_le_exp.mpr (by linarith)
  have h8 := mul_le_mul_of_nonneg_right h6 (exp_pos (4*r)).le
  rw [← exp_add,← exp_add, show r+r+4*r=6*r by ring] at h8
  have h9 : 3 ≤ exp r := by linarith only [add_one_le_exp r,hr]
  have hw := mul_le_mul_of_nonneg_right h9 (exp_pos (6*r)).le
  rw [← exp_add,show r+6*r=7*r by ring] at hw
  apply le_trans _ w.wide
  apply (mul_le_mul w.pmax (pow_le_pow_left₀ (by positivity) h5 (T*i))
    (by positivity) (by positivity)).trans
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_mul]
  linarith only [h7,h8,hw]

lemma Range.envelope (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r)
    (hp : 64 ≤ p) (hi : 1792*r*i ≤ p) :
    Envelope T i n P U H N L p := by
  refine ⟨w.pmin,w.umin,w.hmin,w.nmin,w.lmin,w.rounding hT,?_,hp⟩
  have h := perSlot_bound w.large hT w.slots w.umax (zero_le_one.trans w.hmin) w.hmax w.lmax
  have hr0 : 0 ≤ perSlot T i U H L := by
    have := zero_le_one.trans w.hmin
    have := w.umin
    have := w.lmin
    unfold perSlot
    positivity
  apply (pow_le_pow_left₀ hr0 h _).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hi]

/-- The dependence on the number i of slots is linear in the exponent. -/
lemma Range.budget_le (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r)
    {d : ℝ} (hd : P⁻¹ ≤ d) :
    budget T (T*i) n U H N L d ≤
      2*n*d*exp (14*r*((i:ℝ)+1)*T) := by
  let p := 1792*r*((i:ℝ)+1)
  have hp : 64 ≤ p := by
    unfold p
    linarith only [w.large,mul_nonneg (show 0 ≤ r by linarith only [w.large])
      (Nat.cast_nonneg i)]
  have h' := w.envelope hT hp (by unfold p; linarith only [w.large])
  rw [show 14*r*((i:ℝ)+1)=p/128 by unfold p; ring]
  exact h'.raw le_rfl w.lmin le_rfl hd

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : ι → Finset ℕ}

theorem Range.shifted (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ:ℝ) ≤ exp r)
    (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L) (a : ℤ) :
    |moment A z a n - n| ≤
      2*n*P⁻¹*exp (14*r*((Fintype.card ι:ℝ)+1)*Fintype.card κ) := by
  exact (h.moment_distinct le_rfl (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card ι by rw [Fintype.card_prod]).le w.lmin z hz hz' a n).trans
    (w.budget_le hκ le_rfl)

theorem Range.repeated (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ:ℝ) ≤ exp r)
    (z : κ → ℤ) (a : ℤ) :
    moment A z a n ≤
      2*n*exp (14*r*((Fintype.card ι:ℝ)+1)*Fintype.card κ) := by
  have he := w.budget_le hκ (inv_le_one_of_one_le₀ w.pmin)
  rw [mul_one] at he
  exact (h.moment_upper (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card ι by rw [Fintype.card_prod]).le w.lmin z a n).trans he

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Tests
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- The window detector only needs a low power of log log X as its log budget.
In particular p can be any sufficiently large fixed power of r. -/
structure Tests (R C : ℕ) (p B r : ℝ) : Prop where
  large : 100 ≤ r
  exponent : 2 ≤ C
  vertices : 1 ≤ R
  logBound : 4096*r^2 ≤ p
  maxLog : p+C ≤ exp (r/(16*C))
  maxPeriod : B ≤ exp (r/16)
  period : 0 ≤ B
  size : (R:ℝ) ≤ exp (r/16)

variable {R C : ℕ} {p B r : ℝ}

def highOrder (R C : ℕ) (p B : ℝ) := ⌈4*(R:ℝ)*((p+C)^C+B)⌉₊

lemma Tests.p_lower (h : Tests R C p B r) : 64 ≤ p := by
  nlinarith only [h.large,h.logBound]

lemma Tests.loss (h : Tests R C p B r) :
    (p+C)^C+B ≤ 2 * exp (r/16) := by
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by have := h.exponent; omega)
  have hp : 0 ≤ p+C := by linarith only [h.p_lower,hc]
  have he := pow_le_pow_left₀ hp h.maxLog C
  rw [← exp_nat_mul,show (C:ℝ)*(r/(16*C))=r/16 by field_simp] at he
  linarith only [he,h.maxPeriod]

lemma Tests.power (h : Tests R C p B r) :
    5*(R:ℝ)*((p+C)^C+B) ≤ 10*exp (r/8) := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have := h.period
  have he := mul_le_mul h.size h.loss (by positivity) (exp_pos _).le
  rw [show r/8 = r/16+r/16 by ring,exp_add]
  linarith only [he]

lemma ten_mul (hr : 100 ≤ r) : 10*exp (r/8) * r ≤ exp r := by
  have h0 : 0 ≤ r := by linarith
  have he := add_one_le_exp (7*r/16)
  have h1 := mul_self_le_mul_self (by positivity) he
  rw [← exp_add,show 7*r/16+7*r/16=7*r/8 by ring] at h1
  have h2 : 10*r ≤ exp (7*r/8) := by nlinarith only [hr,h1]
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (r/8)).le
  rw [← exp_add,show 7*r/8+r/8 = r by ring] at h3
  linarith only [h3]

lemma Tests.power_bound (h : Tests R C p B r) :
    5*(R:ℝ)*((p+C)^C+B) ≤ exp r/r := by
  rw [le_div_iff₀ (by linarith only [h.large])]
  exact (mul_le_mul_of_nonneg_right h.power (show 0 ≤ r by linarith only [h.large])).trans
    (ten_mul h.large)

lemma Tests.slots (h : Tests R C p B r) :
    (↑(R+highOrder R C p B:ℕ):ℝ) ≤ exp r := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have h0 := h.period
  have hpos : 0 ≤ 4*(R:ℝ)*((p+C)^C+B) := by positivity
  have he := Nat.ceil_lt_add_one hpos
  have h1 : (R:ℝ) ≤ exp (r/8) := h.size.trans
    (exp_le_exp.mpr (by linarith only [h.large]))
  have h2 := ten_mul h.large
  have h3 := mul_le_mul_of_nonneg_right h.large (exp_pos (r/8)).le
  unfold highOrder
  rw [Nat.cast_add]
  linarith only [h1,h2,h3,he,h.power,add_one_le_exp (r/8),h.large]

lemma Tests.high (h : Tests R C p B r) :
    4*(R:ℝ)*((p+C)^C+B) ≤ p * (highOrder R C p B:ℝ) := by
  apply (Nat.le_ceil _).trans
  exact le_mul_of_one_le_left (by positivity) (by linarith only [h.p_lower])

variable {i n : ℕ} {P U H N L : ℝ}

lemma Range.test_envelope (w : Range i n P U H N L r) (h : Tests R C p B r) :
    Envelope (R+highOrder R C p B) i n P U H N L p := by
  apply w.envelope h.slots h.p_lower
  have hr : 0 ≤ r := by linarith only [w.large]
  linarith only [h.logBound,mul_le_mul_of_nonneg_left w.slots hr,sq_nonneg r]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Powers
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter

lemma tests_pow (W C k : ℕ) (hW : 1 ≤ W) (hC : 2 ≤ C) (hk : 3 ≤ k) :
    ∀ᶠ r : ℝ in atTop, Tests W C (r^k) (r^k) r := by
  have hC0 : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 0 < (16*(C:ℝ))⁻¹ := by positivity
  have he := tendsto_exp_mul_div_rpow_atTop (k:ℝ) _ hb
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (C:ℝ),
    eventually_ge_atTop (16*(W:ℝ)),he.eventually_ge_atTop 2] with r hr hrC hrW hlim
  have hr0 : 1 ≤ r := by linarith
  have hr' : 0 < r := by linarith
  have hC' : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hk' : r ≤ r^k := le_self_pow₀ hr0 (by omega)
  have h₁ : 2*r^k ≤ exp (r/(16*C)) := by
    change 2 ≤ exp ((16*(C:ℝ))⁻¹ * r) / r ^ (k:ℝ) at hlim
    rw [rpow_natCast,mul_comm,← div_eq_mul_inv] at hlim
    exact (le_div_iff₀ (by positivity)).mp hlim
  have h₂ : r^k ≤ exp (r/(16*C)) := by linarith only [h₁,hk',hr']
  refine ⟨by linarith,hC,hW,?_,by linarith only [h₁,hk',hrC],?_,by positivity,?_⟩
  · apply le_trans _ (pow_le_pow_right₀ hr0 hk)
    rw [pow_succ]
    exact (by linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r)])
  · apply h₂.trans
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hr'.le (by norm_num) (by linarith only [hC'])
  · linarith only [hrW,add_one_le_exp (r/16)]

lemma Tests.zero_period {W C : ℕ} {p B r : ℝ} (h : Tests W C p B r) : Tests W C p 0 r :=
  { h with period := le_rfl, maxPeriod := (exp_pos _).le }

/-- The detector saving dominates each fixed negative power of R=exp r. -/
lemma exp_saving (r : ℝ) (hr : 100 ≤ r) :
    5*exp (-(r^3)/16) ≤ 1/(exp r)^2 /8 := by
  have h₁ : 40 ≤ exp r := by linarith only [add_one_le_exp r,hr]
  have h₂ : 3*r ≤ r^3/16 := by
    have hpos : 0 < r := by linarith
    have he : 48 ≤ r^2 := by nlinarith only [hr]
    linarith only [mul_le_mul_of_nonneg_right he hpos.le]
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  calc
    _ = 40 * exp (-r^3/16+2*r) := by
      rw [exp_add,two_mul,exp_add]
      ring
    _ ≤ exp r * exp (-r^3/16+2*r) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ 1 := by rw [← exp_add,exp_le_one_iff]; linarith only [h₂]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Scales
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- A high moment can absorb the detector loss before taking any limit.
Here r is the number of cube vertices and q bounds the log detector cost. -/
structure Scales (M D r k : ℕ) (p q : ℝ) : Prop where
  pbig : 8 ≤ p
  qbig : p ≤ q
  vertex : 1 ≤ r
  moment : 4*(r:ℝ)*q ≤ p*k
  group : 0 < D
  ratio : (D:ℝ) ≤ M * exp q

variable {M D r k : ℕ} {p q : ℝ}

lemma Scales.p_pos (h : Scales M D r k p q) : 0 < p := by linarith only [h.pbig]
lemma Scales.q_pos (h : Scales M D r k p q) : 0 < q := h.p_pos.trans_le h.qbig
lemma Scales.pq (h : Scales M D r k p q) : p ≤ (r:ℝ)*q :=
  h.qbig.trans (le_mul_of_one_le_left h.q_pos.le (by exact_mod_cast h.vertex))

lemma Scales.low (h : Scales M D r k p q) :
    exp (p/2)*exp (-p) + (exp (-q))^r ≤ 2*exp (-p/16) := by
  rw [← exp_add,← exp_nat_mul,two_mul]
  exact add_le_add (exp_le_exp.mpr (by linarith only [h.p_pos]))
    (exp_le_exp.mpr (by linarith only [h.pq,h.p_pos]))

lemma Scales.tail (h : Scales M D r k p q) :
    exp (p*k/4) ≤ (exp (-q))^r * (exp (p/2))^k := by
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [h.moment]

lemma Scales.detector (h : Scales M D r k p q) :
    exp (-2*q) ≤ ((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)) := by
  have hD := h.group
  have hA : 3 ≤ exp (p/2) := by linarith only [h.pbig,add_one_le_exp (p/2)]
  have hM : exp (-q) ≤ (M:ℝ)/D := by
    rw [exp_neg,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact h.ratio
  rw [show -2*q = -q + -q by ring,exp_add]
  apply mul_le_mul hM _ (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hA (exp_pos (-q)).le]

lemma Scales.rpos (h : Scales M D r k p q) :
    0 < ((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)) := (exp_pos _).trans_le h.detector

lemma Scales.recombine (h : Scales M D r k p q) {n W Y G : ℝ} (hn : 0 ≤ n)
    (hw : W ≤ n * exp (p/16)) (hy : Y ≤ n * exp (p*k/8))
    (hg : G ≤ n * exp (-4*r*q)) :
    n*(exp (p/2)*exp (-p) + (exp (-q))^r) + exp (-p/8)*W +
      (exp (-p/8))⁻¹ * (((exp (-q))^r * (exp (p/2))^k)⁻¹*Y +
      ((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹*G) ≤
      5*n*exp (-p/16) := by
  have h₁ := mul_le_mul_of_nonneg_left h.low hn
  have h₂ : exp (-p/8)*W ≤ n * exp (-p/16) := by
    apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add,show -p/8+p/16 = -p/16 by ring]
  have h₃ : (exp (-p/8))⁻¹ * (((exp (-q))^r * (exp (p/2))^k)⁻¹*Y) ≤ n * exp (-p/16) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
      (show 0 ≤ ((exp (-q))^r * (exp (p/2))^k)⁻¹ by positivity))
      (show 0 ≤ (exp (-p/8))⁻¹ by positivity)).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (exp_pos _) h.tail)
        (show 0 ≤ n * exp (p*k/8) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n, mul_left_comm _ n,← exp_neg,← exp_neg,← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.moment,h.pq,h.p_pos])) hn
  have h₄ : (exp (-p/8))⁻¹ *
      (((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹*G) ≤ n*exp (-p/16) := by
    have hp := h.rpos
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ ((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹ by positivity))
      (show 0 ≤ (exp (-p/8))⁻¹ by positivity)).trans
    have hstep := pow_le_pow_left₀ (exp_pos _).le h.detector r
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hstep)
        (show 0 ≤ n * exp (-4*r*q) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n,mul_left_comm _ n,← exp_nat_mul,← exp_neg,← exp_neg,
      ← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.pq,h.p_pos])) hn
  rw [mul_add (exp (-p/8))⁻¹]
  linarith only [h₁,h₂,h₃,h₄]

end Chowla.MarkedArithmetic
end
end

-- Chowla.PeriodicTwists.Moments
/-! # Positive initial segments of powers of the mark

The zero-shift system of congruences always contains zero. Including it
first, then subtracting it for each tuple, pays for the unit error in
the congruence count. No relation between the length of the interval
and the product of the prime band endpoints is needed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → Finset ℕ} {P U H N : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem event_positive (h : Data A P U H N)
    (w : Tuple (rows κ A)) (n : ℕ) :
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) (fun _ => 0) (1+t) ≤
      ((n:ℝ)+1)*cost ∅ (primes w) := by
  have hsol (x : ℤ) (_ : ∀ k, (row ((flatten κ A).symm w) k:ℤ) ∣ x+(0:ℤ)) :
      (rad (primes (flatten κ A ((flatten κ A).symm w))):ℝ)⁻¹ ≤ cost ∅ (primes w) := by
    rw [Equiv.apply_symm_apply]
    exact cost_bound _ _ fun p hp => ((h.matrix κ).mem _ hp).1
  have hu := h.event_upper ((flatten κ A).symm w) (fun _ => 0) 0 (n+1)
    (cost_nonneg ∅ (primes w)) hsol
  rw [sum_range_succ'] at hu
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at hu
  have h0 : event (row ((flatten κ A).symm w)) (fun _ => 0) 0 = 1 :=
    event_yes (fun _ => dvd_zero _)
  rw [h0,add_comm (1:ℝ)] at hu
  simpa only [add_comm (1:ℤ)] using (le_of_add_le_add_right hu)

theorem moment_positive (h : Data A P U H N) (n : ℕ) :
    moment A (fun _ : κ => 0) 1 n ≤
      ((n:ℝ)+1)*(H*(U+Fintype.card (κ × ι)))^Fintype.card (κ × ι) := by
  have hm := h.matrix κ
  have hh := zero_le_one.trans h.hpos
  have hu := h.upos
  have he : raw A (fun _ : κ => 0) 1 n ≤ ((n:ℝ)+1) *
      (U+Fintype.card (κ × ι))^Fintype.card (κ × ι) := by
    refine (sum_le_sum (s := univ) (fun w _ => event_positive (κ := κ) h w n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [card_empty,Nat.cast_zero,add_zero] using
      sum_cost ∅ (rows κ A) h.upos hm.massLe
  rw [moment_eq]
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hm.combined_pos.le)).trans
  refine (mul_le_mul_of_nonneg_right hm.combined_inv_le (by positivity :
    0 ≤ ((n:ℝ)+1)*(U+Fintype.card (κ × ι))^Fintype.card (κ × ι))).trans_eq ?_
  rw [mul_pow]
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem second_segment (h : Data A P U H N) (n : ℕ) :
    ∑ m ∈ Icc 1 n, ρ A (m:ℤ)^2 ≤
      ((n:ℝ)+1)*((H*(U+2*Fintype.card ι))^Fintype.card ι)^2 := by
  have hu := moment_positive (κ := Fin 2) h n
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [moment,add_zero,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [← pow_mul, Nat.mul_comm _ 2]
  simpa only [Nat.cast_add,Nat.cast_one] using hu

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Second
/-! # Second moments for the Mellin windows -/

noncomputable section

noncomputable section
open Finset

namespace Chowla.PeriodicTwists
open MarkedArithmetic Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Finset ℕ} {P H N c X U : ℝ}

theorem second_window (h : Data A P 2 H N) (hX : 1 ≤ X) (hc : 0 ≤ c) (hc8 : c ≤ 8)
    (hU : 3*(H*(2+2*Fintype.card ι))^Fintype.card ι ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊c*X⌋₊, ρ A (n:ℤ)^2 ≤ X*U^2 := by
  have hx := zero_lt_one.trans_le hX
  have hh := zero_lt_one.trans_le h.hpos
  have h1 : 1 ≤ ⌈X / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2 : (⌊c*X⌋₊:ℝ)+1 ≤ 9*X := by
    linarith [Nat.floor_le (mul_nonneg hc hx.le), mul_le_mul_of_nonneg_right hc8 hx.le]
  have hs : Icc ⌈X / 4⌉₊ ⌊c*X⌋₊ ⊆ Icc 1 ⌊c*X⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨h1.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (second_segment h _).trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU 2) hx.le)
  apply le_of_eq
  ring

variable {S T : Finset ℕ} {Y Z : ℝ} {j : ℕ}

theorem second_nu (hS : BandBounds S P Y H) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*(j:ℝ)))^j ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊4*X⌋₊, Band.ν S j n ^ 2 ≤ X*U^2 := by
  have hu := second_window (hS.repeat j) hX (c := 4) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_fin] using hU)
  simpa only [ρ_repeat] using hu

theorem second_joint (hS : BandBounds S P Y H) (hT : BandBounds T P Z H)
    (hd : Disjoint S T) (hYZ : Y ≤ Z) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊8*X⌋₊, (Band.ν S j n * Band.mark T n)^2 ≤ X*U^2 := by
  have hu := second_window (hS.pair hT hYZ j 1) hX (c := 8) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hU)
  simpa only [ρ_joint hS.prime hT.prime hd] using hu

end Chowla.PeriodicTwists
end
end
