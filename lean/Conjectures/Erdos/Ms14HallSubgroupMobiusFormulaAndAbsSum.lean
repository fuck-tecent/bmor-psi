import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset IncidenceAlgebra
open scoped Classical
namespace HallInterval
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [Finite G]
variable {B A D : Subgroup G}

def rank (p : ℕ) (B A : Subgroup G) : ℕ := multiplicity p (B.relIndex A)

lemma index_pow (hG : IsPGroup p G) (B A : Subgroup G) :
    B.relIndex A = p ^ rank p B A := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp ((hG.to_subgroup A).to_quotient (B.subgroupOf A))
  change B.relIndex A = p ^ n at hn
  rw [rank,hn,Nat.multiplicity_prime_pow]

lemma rank_add (hG : IsPGroup p G) (h : B ≤ D) (h' : D ≤ A) :
    rank p B D + rank p D A = rank p B A := by
  apply Nat.pow_right_injective hp.out.one_lt
  dsimp only
  rw [pow_add,← index_pow hG,← index_pow hG,← index_pow hG,
    Subgroup.relIndex_mul_relIndex _ _ _ h h']

lemma rank_zero (hG : IsPGroup p G) (h : B ≤ A) : rank p B A = 0 ↔ B = A := by
  rw [← (Nat.pow_right_injective hp.out.one_lt).eq_iff,← index_pow hG,pow_zero,
    Subgroup.relIndex_eq_one]
  exact ⟨le_antisymm h, fun e => e.ge⟩

def powerPart (p : ℕ) (A : Subgroup G) := A.map (powMonoidHom p)

omit [Finite G] in
lemma pp_le (p : ℕ) (A : Subgroup G) : powerPart p A ≤ A := by
  rintro _ ⟨x,hx,rfl⟩
  exact A.pow_mem hx p

omit [Finite G] in
lemma pp_eq (p : ℕ) (B A : Subgroup G) :
    (∀ x : A ⧸ B.subgroupOf A, x ^ p = 1) ↔ powerPart p A ≤ B := by
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    have he := h (QuotientGroup.mk (⟨x,hx⟩ : A))
    rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff] at he
    exact he
  · intro h x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
      exact h ⟨x,x.property,rfl⟩

omit hp in
lemma pp_lt (hG : IsPGroup p G) (h : B < A) : B ⊔ powerPart p A < A := by
  refine lt_of_le_of_ne (sup_le h.le (pp_le p A)) ?_
  intro he
  obtain ⟨n,hn⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hG
  have hz : ∀ x ∈ A, x ^ (p ^ n) ∈ B := by
    intro x _
    rw [hn x]
    exact B.one_mem
  apply h.not_ge
  clear hn
  induction n with
  | zero => exact fun x hx => by simpa using hz x hx
  | succ n ih =>
    apply ih
    intro x hx
    rw [← he] at hx
    obtain ⟨y,hy,_,⟨z,hz',rfl⟩,rfl⟩ := Subgroup.mem_sup.mp hx
    rw [powMonoidHom_apply,mul_pow,← pow_mul,← pow_succ']
    exact B.mul_mem (B.pow_mem hy _) (hz z hz')

lemma rank_step (hG : IsPGroup p G) {x : G} (hx : x ∈ A) (he : powerPart p A ≤ B) :
    rank p B (B ⊔ Subgroup.zpowers x) ≤ 1 := by
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  rw [← index_pow hG,pow_one,Subgroup.relIndex_sup_left]
  have hh : x ^ p ∈ B := he ⟨x,hx,rfl⟩
  have heq : B.relIndex (Subgroup.zpowers x) =
      Nat.card ((Subgroup.zpowers x).map (QuotientGroup.mk' B)) := by
    rw [← Subgroup.relIndex_ker,QuotientGroup.ker_mk']
  rw [heq,MonoidHom.map_zpowers,Nat.card_zpowers]
  apply Nat.le_of_dvd hp.out.pos
  rw [orderOf_dvd_iff_pow_eq_one,← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  exact hh

variable [LocallyFiniteOrder (Subgroup G)]

omit hp in
lemma vanishes (hG : IsPGroup p G) {B : Subgroup G} (h : B ≤ A) (he : ¬powerPart p A ≤ B) :
    mu ℤ B A = 0 := by
  have ht : B < A := lt_of_le_of_ne h (fun e => he (e.symm ▸ pp_le p A))
  have hs : B < B ⊔ powerPart p A := lt_of_le_of_ne le_sup_left
    (fun e => he (le_sup_right.trans e.ge))
  have hl := pp_lt hG ht
  rw [mu_eq_neg_sum_Ioc_of_ne ht.ne]
  have sub : Icc (B ⊔ powerPart p A) A ⊆ Ioc B A := by
    exact fun X hX => mem_Ioc.mpr ⟨hs.trans_le (mem_Icc.mp hX).1,(mem_Icc.mp hX).2⟩
  rw [← sum_subset sub,sum_Icc_mu_left,ite_eq_right hl.ne,neg_zero]
  intro X hX hx
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hX
  have hn : ¬powerPart p A ≤ X := fun hh => hx (mem_Icc.mpr ⟨sup_le h₁.le hh,h₂⟩)
  exact vanishes hG h₂ hn
termination_by (Icc B A).card
decreasing_by
  apply card_lt_card
  refine ⟨Icc_subset_Icc h₁.le le_rfl,?_⟩
  intro hs
  have hx := hs (mem_Icc.mpr ⟨le_rfl,h⟩)
  exact h₁.not_ge (mem_Icc.mp hx).1

lemma small_tuples (hG : IsPGroup p G) (h : B ≤ A) (he : powerPart p A ≤ B)
    (k : ℕ) (hk : k < rank p B A) :
    ∑ D ∈ Icc B A, mu ℤ D A * (Nat.card D:ℤ)^k = 0 := by
  induction k generalizing B with
  | zero =>
    have hn : B ≠ A := fun e => (ne_of_gt hk) ((rank_zero hG h).mpr e)
    simp only [pow_zero,mul_one,sum_Icc_mu_left,ite_eq_right hn]
  | succ k ih =>
    let _ := Fintype.ofFinite G
    let S := univ.filter fun x : G => x ∈ A
    let f (D : Subgroup G) := mu ℤ D A * (Nat.card D:ℤ)^k
    calc
      _ = ∑ D ∈ Icc B A, ∑ x ∈ S, if x ∈ D then f D else 0 := by
        refine sum_congr rfl fun D hD => ?_
        have hs : S.filter (fun x => x ∈ D) = univ.filter fun x => x ∈ D := by
          ext x
          simp only [S,mem_filter,mem_univ,true_and]
          exact and_iff_right_of_imp (fun hx => (mem_Icc.mp hD).2 hx)
        have hc : (univ.filter fun x : G => x ∈ D).card = Nat.card D := by
          rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
        rw [← sum_filter,hs,sum_const,hc,nsmul_eq_mul,pow_succ,← mul_assoc,mul_comm]
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro x hx
        have ha : x ∈ A := (mem_filter.mp hx).2
        have hl : B ⊔ Subgroup.zpowers x ≤ A := sup_le h (Subgroup.zpowers_le.mpr ha)
        have hi : (Icc B A).filter (fun D => x ∈ D) = Icc (B ⊔ Subgroup.zpowers x) A := by
          ext D
          simp only [mem_filter,mem_Icc,sup_le_iff,Subgroup.zpowers_le]
          exact and_right_comm
        rw [← sum_filter,hi]
        apply ih hl (he.trans le_sup_left)
        have := rank_add hG (show B ≤ B ⊔ Subgroup.zpowers x from le_sup_left) hl
        have := rank_step hG ha he
        omega

open Polynomial

def charPoly (p : ℕ) (B A : Subgroup G) : ℤ[X] :=
  ∑ D ∈ Icc B A, C (mu ℤ D A) * X ^ rank p B D

lemma shape (hG : IsPGroup p G) (h : B ≤ A) :
    (charPoly p B A).Monic ∧ (charPoly p B A).degree = ↑(rank p B A) := by
  let f (D : Subgroup G) : ℤ[X] := C (mu ℤ D A) * X ^ rank p B D
  have hh : (∑ D ∈ (Icc B A).erase A, f D).degree < (X ^ rank p B A : ℤ[X]).degree := by
    rw [degree_X_pow]
    apply lt_of_le_of_lt (degree_sum_le _ _)
    refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)).mpr ?_
    intro D hD
    obtain ⟨hne,hD⟩ := mem_erase.mp hD
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hD
    have := rank_add hG h₁ h₂
    have := mt (rank_zero hG h₂).mp hne
    have hr : rank p B D < rank p B A := by omega
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr hr)
  change (∑ D ∈ Icc B A, f D).Monic ∧ (∑ D ∈ Icc B A, f D).degree = _
  rw [← add_sum_erase _ _ (mem_Icc.mpr ⟨h,le_rfl⟩),
    show f A = X ^ rank p B A by simp [f]]
  exact ⟨(monic_X_pow _).add_of_left hh,(degree_add_eq_left_of_degree_lt hh).trans (degree_X_pow _)⟩

lemma root (hG : IsPGroup p G) (h : B ≤ A) (he : powerPart p A ≤ B)
    (k : ℕ) (hk : k < rank p B A) :
    eval ((p:ℤ)^k) (charPoly p B A) = 0 := by
  have hn : (Nat.card B:ℤ)^k ≠ 0 := by
    have : 0 < Nat.card B := Nat.card_pos
    positivity
  apply mul_right_cancel₀ hn
  rw [zero_mul,← small_tuples hG h he k hk,charPoly,eval_finsetSum,sum_mul]
  refine sum_congr rfl fun D hD => ?_
  have hi := Subgroup.relIndex_mul_card B D
  rw [inf_eq_left.mpr (mem_Icc.mp hD).1,index_pow hG] at hi
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_assoc,← pow_mul,mul_comm k,pow_mul,← mul_pow]
  have hc : (p:ℤ)^rank p B D * Nat.card B = Nat.card D := by exact_mod_cast hi
  rw [hc]

lemma factor (hG : IsPGroup p G) (h : B ≤ A) (he : powerPart p A ≤ B) :
    charPoly p B A = ∏ j ∈ range (rank p B A), (X - C ((p:ℤ)^j)) := by
  let n := rank p B A
  let Q : ℤ[X] := ∏ j ∈ range n, (X - C ((p:ℤ)^j))
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hd : Q.degree = ↑n := by
    unfold Q
    rw [degree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp only [degree_X_sub_C,sum_const,card_range,nsmul_eq_mul,mul_one]
  obtain ⟨hp₁,hp₂⟩ := shape hG h
  have hdif := degree_sub_lt_left (hp₂.trans hd.symm) hp₁.ne_zero (hp₁.trans hQ.symm)
  rw [hp₂] at hdif
  change charPoly p B A = Q
  by_contra hn
  apply sub_ne_zero.mpr hn
  have hi : Function.Injective (fun i : Fin n => (p:ℤ)^i.val) := by
    intro i j hij
    apply Fin.ext
    dsimp only at hij
    apply Nat.pow_right_injective hp.out.one_lt
    dsimp only
    exact_mod_cast hij
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi ?_ ?_
  · intro i
    rw [eval_sub,root hG h he i.val i.isLt]
    unfold Q
    rw [eval_prod,prod_eq_zero (mem_range.mpr i.isLt)]
    · rw [sub_zero]
    · rw [eval_sub,eval_X,eval_C,sub_self]
  · rw [Fintype.card_fin]
    exact (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hn)).mpr hdif

lemma polynomial_identity (hG : IsPGroup p G) (h : B ≤ A) (he : powerPart p A ≤ B) (z : ℤ) :
    ∑ D ∈ Icc B A, mu ℤ D A * z^rank p B D =
      ∏ j ∈ range (rank p B A), (z - (p:ℤ)^j) := by
  simpa only [charPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_prod,eval_sub]
    using congrArg (eval z) (factor hG h he)

def tri (n : ℕ) := n * (n-1) / 2

lemma elementary (hG : IsPGroup p G) (h : B ≤ A) (he : powerPart p A ≤ B) :
    mu ℤ B A = (-1:ℤ)^rank p B A * (p:ℤ)^tri (rank p B A) := by
  have hu := polynomial_identity hG h he 0
  rw [sum_eq_single_of_mem B (mem_Icc.mpr ⟨le_rfl,h⟩)] at hu
  · rw [(rank_zero hG (le_refl B)).mpr rfl,pow_zero,mul_one] at hu
    rw [hu]
    simp only [zero_sub,show ∀ j : ℕ, -((p:ℤ)^j) = -1*(p:ℤ)^j from fun j => (neg_one_mul _).symm,prod_mul_distrib,prod_const,card_range]
    rw [prod_pow_eq_pow_sum _ (fun j => j) (p:ℤ),sum_range_id,tri]
  · intro D hD hn
    have hne := mt (rank_zero hG (mem_Icc.mp hD).1).mp (Ne.symm hn)
    rw [zero_pow hne,mul_zero]

lemma absolute_interval (hG : IsPGroup p G) (h : B ≤ A) (he : powerPart p A ≤ B) :
    ∑ D ∈ Icc B A, |mu ℤ D A| =
      ∏ j ∈ range (rank p B A), (1 + (p:ℤ)^j) := by
  have hn : (-1:ℤ)^rank p B A ≠ 0 := pow_ne_zero _ (by decide)
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ D ∈ Icc B A, mu ℤ D A * (-1:ℤ)^rank p B D := by
      rw [mul_sum]
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hD
      rw [elementary hG h₂ (he.trans h₁),abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (by positivity : 0 ≤ (p:ℤ)^tri (rank p D A)),← rank_add hG h₁ h₂,pow_add]
      ring
    _ = _ := by
      rw [polynomial_identity hG h he]
      simp only [show ∀ j : ℕ, (-1:ℤ)-p^j = -1*(1+(p:ℤ)^j) from fun j => by ring,
        prod_mul_distrib,prod_const,card_range]

lemma full_sum [Fintype (Subgroup G)] (hG : IsPGroup p G) :
    ∑ D : Subgroup G, |mu ℤ D ⊤| =
      ∏ j ∈ range (rank p (powerPart p (⊤ : Subgroup G)) ⊤), (1 + (p:ℤ)^j) := by
  rw [← absolute_interval hG (pp_le p (⊤ : Subgroup G)) le_rfl]
  symm
  refine sum_subset (subset_univ _) ?_
  intro D _ hD
  have he : ¬ powerPart p (⊤ : Subgroup G) ≤ D := fun hh => hD (mem_Icc.mpr ⟨hh,le_top⟩)
  rw [vanishes hG le_top he,abs_zero]

lemma pp_index (p : ℕ) (G : Type) [CommGroup G] [Finite G] :
    (powerPart p (⊤ : Subgroup G)).relIndex ⊤ = Nat.card {x : G // x ^ p = 1} := by
  rw [Subgroup.relIndex_top_right,powerPart,Subgroup.map_top,Subgroup.index_range]
  rfl

def budget (q : ℤ) (n : ℕ) : ℤ := ∏ j ∈ range n, (1 + q^j)

lemma spare (q : ℤ) (hq : 2 ≤ q) (n : ℕ) (hn : 3 ≤ n) :
    budget q n * 2^n ≤ 5 * q^tri n * (2^n-2) := by
  have hq0 : 0 < q := by linarith
  induction n,hn using Nat.le_induction with
  | base =>
    have h₁ : 2 * (1+q) ≤ 3*q := by linarith
    have h₂ : 4 * (1+q^2) ≤ 5*q^2 := by nlinarith
    have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    norm_num [budget,prod_range_succ,tri]
    linarith
  | succ n _ ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih (show 0 ≤ 2 * (1+q^n) by positivity)
    have h₂ : 2 * (2^n-2) * (1+q^n) ≤ q^n * (2*2^n-2) := by
      linarith [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hq n]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 5 * q^tri n by positivity)
    rw [show budget q (n+1) = budget q n * (1+q^n) by exact prod_range_succ _ _,
        show tri (n+1) = tri n + n from Nat.triangle_succ n,pow_add q,pow_succ (2:ℤ) n]
    linarith

lemma uniform_bound (q : ℤ) (hq : 2 ≤ q) (n : ℕ) :
    budget q n < 5 * q^tri n := by
  have hq0 : 0 < q := by linarith
  by_cases hn : 3 ≤ n
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2:ℤ)^n by positivity)
    exact lt_of_le_of_lt (spare q hq n hn)
      (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  · have hh : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hh with rfl|rfl|rfl <;> norm_num [budget,prod_range_succ,tri]; linarith
end
end HallInterval
open HallInterval

theorem Conjectures.Erdos.Ms14HallSubgroupMobiusFormulaAndAbsSum : (
letI := Classical.propDecidable;
∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [CommGroup G] [Finite G],
  IsPGroup p G →
  letI := Fintype.ofFinite (Subgroup G);
  letI : LocallyFiniteOrder (Subgroup G) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _);
  (∀ (B A : Subgroup G), B ≤ A →
    let Q := A ⧸ (B.subgroupOf A);
    let i : ℕ := padicValNat p (Nat.card Q);
    IncidenceAlgebra.mu ℤ B A =
      if ∀ x : Q, x ^ p = 1 then (-1 : ℤ) ^ i * (p : ℤ) ^ (i * (i - 1) / 2) else 0) ∧
  (let t : ℕ := padicValNat p (Nat.card {x : G // x ^ p = 1});
   Nat.card {x : G // x ^ p = 1} = p ^ t ∧
   (Finset.univ.sum fun B : Subgroup G => |IncidenceAlgebra.mu ℤ B ⊤|) =
     ((Finset.range t).prod fun j => (1 : ℤ) + (p : ℤ) ^ j) ∧
   ((Finset.range t).prod fun j => (1 : ℤ) + (p : ℤ) ^ j) <
     5 * (p : ℤ) ^ (t * (t - 1) / 2))) := by
  intro p hp G _ _ hG
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  constructor
  · intro B A h Q i
    have hi : i = rank p B A := by
      unfold i
      rw [Nat.padicValNat_def]
      rfl
    rw [hi]
    split
    · rename_i he
      exact elementary hG h ((pp_eq p B A).mp he)
    · rename_i he
      exact vanishes hG h (mt (pp_eq p B A).mpr he)
  · intro t
    have ht : t = rank p (powerPart p (⊤ : Subgroup G)) ⊤ := by
      unfold t rank
      rw [Nat.padicValNat_def,pp_index]
    rw [ht]
    refine ⟨?_,full_sum hG,uniform_bound _ (by exact_mod_cast hp.out.two_le) _⟩
    rw [← pp_index, index_pow hG]
