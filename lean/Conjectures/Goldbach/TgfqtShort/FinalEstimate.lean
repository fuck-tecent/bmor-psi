import Conjectures.Goldbach.TgfqtShort.Counting
import Conjectures.Goldbach.TgfqtShort.TraceMass

/-
The progression estimate for a squarefree modulus.

Slice at a fresh point. Use the torus estimate on all regular slices, induction
on the remaining dimension on exceptional unit slices, and a direct bound at
zero. This controls the difference in every extension, with a constant that
may depend on n. The coefficient bound and pole argument remove this dependence
at time one. Averaging introduces a separate term from the excluded factors.
-/

noncomputable section
namespace TgfqtShortProof

section
open Dwork Finset Filter
open scoped Classical Topology BigOperators
section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

namespace ProductFiber

variable {K : Type} [Field K] {g a b : K[X]} {u v : K} {n : ℕ}

def extendG (g : K[X]) (u : K) := g * (X - C u)

def extendA (g a : K[X]) (u v : K) :=
  a + g * C ((v - a.eval u) / g.eval u)

theorem extendG_monic (hg : g.Monic) (u : K) : (extendG g u).Monic :=
  hg.mul (monic_X_sub_C u)

theorem extendG_degree (hg : g.Monic) (u : K) :
    (extendG g u).natDegree = g.natDegree + 1 := by
  rw [extendG,natDegree_mul hg.ne_zero (monic_X_sub_C _).ne_zero, natDegree_X_sub_C]

theorem linear_unit (hu : g.eval u ≠ 0) : IsCoprime g (X - C u) :=
  ((irreducible_X_sub_C u).coprime_iff_not_dvd.mpr fun h => hu (dvd_iff_isRoot.mp h)).symm

theorem extendG_square (hs : Squarefree g) (hu : g.eval u ≠ 0) :
    Squarefree (extendG g u) :=
  squarefree_mul_iff.mpr ⟨(linear_unit hu).isRelPrime,hs,(irreducible_X_sub_C u).squarefree⟩

theorem extendA_value (a : K[X]) (hu : g.eval u ≠ 0) (v : K) :
    (extendA g a u v).eval u = v := by
  rw [extendA,eval_add,eval_mul,eval_C,mul_div_cancel₀ _ hu]
  ring

theorem extendA_unit (ha : IsCoprime a g) (hu : g.eval u ≠ 0) (hv : v ≠ 0) :
    IsCoprime (extendA g a u v) (extendG g u) :=
  (ha.add_mul_left_left _).mul_right (linear_unit (g:=extendA g a u v) (by rwa [extendA_value _ hu]))

theorem extend_dvd (hu : g.eval u ≠ 0) (a f : K[X]) (v : K) :
    extendG g u ∣ f - extendA g a u v ↔ g ∣ f - a ∧ f.eval u = v := by
  have hg : g ∣ f - extendA g a u v ↔ g ∣ f - a := by
    rw [extendA, ← sub_sub, dvd_sub_left (dvd_mul_right _ _)]
  have hv : (X - C u) ∣ f - extendA g a u v ↔ f.eval u = v := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,sub_eq_zero,extendA_value _ hu]
  rw [← hg,← hv]
  exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
    fun h => (linear_unit hu).mul_dvd h.1 h.2⟩

variable [Fintype K] [DecidableEq K]

theorem extend_sum (hu : g.eval u ≠ 0) (a : K[X]) (n : ℕ) :
    ap n g a = ∑ v, ap n (extendG g u) (extendA g a u v) := by
  change (∑ f ∈ progression n g a, Λ f) =
    ∑ v, ∑ f ∈ progression n (extendG g u) (extendA g a u v), Λ f
  rw [← sum_fiberwise (progression n g a) (fun f => f.eval u)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ fun f _ => rfl
  ext f
  rw [mem_filter, mem_progression,mem_progression,extend_dvd hu,and_assoc]

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

namespace ProductFiber

variable {K : Type} [Field K] {g a b : K[X]} {u v : K} {n : ℕ}

theorem only_power [Fintype K] [DecidableEq K] {f : K[X]} (hd : f.natDegree = n) (he : f.eval u = 0) (hw : Λ f ≠ 0) :
    f = (X - C u)^n := by
  obtain ⟨P,hP,hI,k,_,rfl⟩ := not_not.mp (mt lambda_eq_zero_of_not_prime_pow hw)
  have h := irreducible_X_sub_C u
  have hv : X - C u ∣ P := h.prime.dvd_of_dvd_pow (dvd_iff_isRoot.mpr he)
  rw [← eq_of_monic_of_associated (monic_X_sub_C _) hP (h.associated_of_dvd hI hv)]
  rw [← eq_of_monic_of_associated (monic_X_sub_C _) hP (h.associated_of_dvd hI hv),
    natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  rw [hd]

variable [Fintype K] [DecidableEq K]

theorem at_zero (hu : g.eval u ≠ 0) (a : K[X]) (hn : 1 ≤ n) :
    0 ≤ ap n (extendG g u) (extendA g a u 0) ∧
    ap n (extendG g u) (extendA g a u 0) ≤ 1 := by
  let S := progression n (extendG g u) (extendA g a u 0)
  change 0 ≤ S.sum Λ ∧ S.sum Λ ≤ 1
  refine ⟨Finset.sum_nonneg fun f hf => (weight_range (mem_progression.mp hf).1.1).1, ?_⟩
  calc
    _ ≤ ∑ f ∈ S, if f = (X - C u)^n then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro f hf
      split
      · next h => rw [h,lambda_pow (monic_X_sub_C _) (irreducible_X_sub_C _) hn,
          natDegree_X_sub_C,Nat.cast_one]
      · next h =>
          have he := (extend_dvd hu a f 0).mp (mem_progression.mp hf).2
          exact (of_not_not fun h' => h (only_power (mem_progression.mp hf).1.2 he.2 h') :
            Λ f = 0).le
    _ ≤ 1 := by rw [sum_ite_eq']; split <;> norm_num

omit [DecidableEq K] in
theorem fresh (hg : g.Monic) (hq : g.natDegree < Fintype.card K) :
    ∃ u : K, g.eval u ≠ 0 :=
  not_forall.mp fun h => hg.ne_zero
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero g Function.injective_id h hq)

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

namespace ProductFiber

variable {K : Type} [Field K] {g a b : K[X]} {u v : K} {n : ℕ}

section
variable [Fintype K]

omit [Fintype K] in
theorem sum_over_bad {U : Type} [Fintype U] {B : Finset U} {H : ℕ} (hB : B.card ≤ H)
    (F : U → ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hb : ∀ v ∈ B, |F v| ≤ A) (hg : ∀ v ∉ B, |F v| ≤ T) :
    |∑ v, F v| ≤ (H:ℝ)*A + (Fintype.card U:ℝ)*T := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ B)]
  refine add_le_add ?_ ?_
  · have he : univ.filter (fun v => v ∈ B) = B := by ext; simp
    rw [he]
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hA
  · refine (Finset.sum_le_card_nsmul _ _ T (fun v hv => hg v (mem_filter.mp hv).2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) hT

theorem scale_split {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {B : Finset K} {H : ℕ}
    (hB : B.card ≤ H) (F : K → ℝ) {d : ℕ}
    (hb : ∀ v ∈ B, |F v| ≤ (A+1)*Real.sqrt (Fintype.card K)^(d+1))
    (hg : ∀ v ∉ B, |F v| ≤ C*Real.sqrt (Fintype.card K)^d) :
    |∑ v, F v| ≤ ((H:ℝ)*(A+1)+C)*Real.sqrt (Fintype.card K)^(d+2) := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos (α:=K)
  have hw : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq
  refine (sum_over_bad hB F (by positivity) (by positivity) hb hg).trans ?_
  rw [add_mul _ C, mul_assoc (H:ℝ)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hw (by omega)) (by positivity)) (by positivity)) ?_
  rw [pow_add,Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card K : ℝ))]
  exact le_of_eq (by ring)

end

end ProductFiber

end

end

section
open Finset
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

/- Parametrize a twisted word by its first coordinate. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
open scoped Fin.CommRing in

theorem rotate_reaches (n : ℕ) [NeZero n] : reaches (finRotate n) := by
  intro i j
  have h (k : ℕ) : (finRotate n ^ k) i = i + (k : Fin n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,ih,Nat.cast_succ,add_assoc]
  refine ⟨(j-i).val,?_⟩
  rw [h,Fin.cast_val_eq_self,add_sub_cancel]

variable [NeZero n] [Algebra K E] [Algebra K (Bar p)]
variable (f : E →ₐ[K] Bar p) (hc : Fintype.card K = p^d) (hn : finrank K E = n)

include hn hc in
theorem image_fixed (x : E) :
    invariant (finRotate n) (p^d) (f ∘ orderedWord K n x) := by
  have he : cyclic K (orderedWord K n x) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      exact ordered_cyclic K (by rw [← hn,Module.card_eq_pow_finrank (K:=K)]) _
  intro i
  rw [Function.comp_apply,Function.comp_apply,finRotate_apply,he i,map_pow,hc]

def image (hc : Fintype.card K = p^d) (hn : finrank K E = n) (x : E) :
    V (finRotate n) p d := ⟨_,image_fixed f hc hn x⟩

theorem image_bij [NeZero d] :
    Function.Bijective (image f hc hn) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    have he := congrFun (congrArg Subtype.val h) 0
    apply f.injective
    simpa [image,orderedWord] using he
  rw [card_V,Fintype.card_fin,Module.card_eq_pow_finrank (K:=K),hc,hn]
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [NeZero n] [Algebra K E] [Algebra K (Bar p)]
variable (f : E →ₐ[K] Bar p) (hc : Fintype.card K = p^d) (hn : finrank K E = n)

include hn hc in
theorem orbit_eval (x : E) (z : Bar p) :
    aeval z (orbitPoly K x) =
      ∏ i, (z - (image f hc hn x).val i) := by
  have hmap : f.toRingHom.comp (algebraMap K E) = algebraMap K (Bar p) :=
    RingHom.ext fun u => f.commutes u
  have h := congrArg (Polynomial.map f.toRingHom) (ordered_product K hn x)
  rw [Polynomial.map_map,hmap,Polynomial.map_prod] at h
  rw [aeval_def,← eval_map,← h,eval_prod]
  exact prod_congr rfl fun i _ => by rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C];rfl

def valAt (n : ℕ) (a : K[X]) (z : Bar p) := (-1:Bar p)^n * aeval z a

include hn hc in
theorem oriented (x : E) (z : Bar p) :
    aeval z (orbitPoly K x) = aeval z a ↔
      (∏ i, ((image f hc hn x).val i - z)) = valAt n a z := by
  rw [orbit_eval f hc hn]
  have h : (∏ i, ((image f hc hn x).val i - z)) =
      (-1:Bar p)^n * ∏ i, (z - (image f hc hn x).val i) := by
    rw [show (-1:Bar p)^n = ∏ _i : Fin n, (-1:Bar p) by simp,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [h,valAt,mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

include hn hc in
theorem orbit_dvd {α : J → Bar p} (ha : ∀ j, α j ∈ splitRoots (Bar p) g)
    (he : ∀ z ∈ splitRoots (Bar p) g, ∃ j, α j = z)
    (hg : g.Monic) (hs : Squarefree g) (x : E) :
    g ∣ orbitPoly K x - a ↔
      ∀ j, (∏ i, ((image f hc hn x).val i - α j)) = valAt n a (α j) := by
  constructor
  · intro hd j
    apply (oriented f hc hn x _).mp
    obtain ⟨u,hu⟩ := hd
    have h := congrArg (aeval (α j)) hu
    rw [map_sub,map_mul,(splitRoots_mem.mp (ha j)).2,zero_mul] at h
    exact sub_eq_zero.mp h
  intro hr
  apply AdjoinRoot.mk_eq_mk.mp
  refine mk_eq_by_roots (E:=Bar p) hg hs (IsAlgClosed.splits _) ?_
  intro z hz
  obtain ⟨j,rfl⟩ := he z hz
  exact (oriented f hc hn x _).mpr (hr j)
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [NeZero n] [NeZero d] [Algebra K (Bar p)] [CharP K p] [DecidableEq K]
variable (hc : Fintype.card K = p^d)

include hc in
theorem ap_words [Fintype J] {α : J → Bar p} (ha : ∀ j, α j ∈ splitRoots (Bar p) g)
    (he : ∀ z ∈ splitRoots (Bar p) g, ∃ j, α j = z)
    (hg : g.Monic) (hs : Squarefree g) (a : K[X]) :
    ap n g a = ((words (finRotate n) d α (valAt n a ∘ α)).card:ℝ) := by
  let E := FiniteField.Extension K p n
  let _ := Fintype.ofFinite E
  let f : E →ₐ[K] Bar p := IsAlgClosed.lift
  have hn : finrank K E = n := FiniteField.finrank_extension K p n
  rw [ap_as_roots K E hn]
  apply congrArg (Nat.cast : ℕ → ℝ)
  have hu := image_bij f hc hn
  apply card_bij (fun x _ => image f hc hn x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(orbit_dvd f hc hn ha he hg hs x).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => hu.1 h
  intro y hy
  obtain ⟨x,rfl⟩ := hu.2 y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(orbit_dvd f hc hn ha he hg hs x).mpr
    (mem_filter.mp hy).2⟩,rfl⟩
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)]
variable (hc : Fintype.card K = p^d)

include hc in
theorem eval_turn (z : Bar p) (a : K[X]) :
    aeval (z ^ (p^d)) a = (aeval z a)^(p^d) := by
  let f : Bar p →ₐ[K] Bar p := {
    toRingHom := iterateFrobenius (Bar p) p d
    commutes' u := by
      change (algebraMap K (Bar p) u)^(p^d) = algebraMap K (Bar p) u
      rw [← map_pow,← hc,FiniteField.pow_card] }
  exact aeval_algHom_apply f _ _

include hc in
theorem values_turn {α : J → Bar p} {τ : Equiv.Perm J} (ha : invariant τ (p^d) α)
    (n : ℕ) (a : K[X]) : invariant τ (p^d) (valAt n a ∘ α) := by
  intro j
  simp only [Function.comp_apply,ha j,valAt,eval_turn hc,mul_pow]
  have he : (-1:Bar p)^(p^d) = -1 := (map_neg (iterateFrobenius (Bar p) p d) 1).trans
    (congrArg Neg.neg (map_one (iterateFrobenius (Bar p) p d)))
  rw [← pow_mul,Nat.mul_comm,pow_mul,he]

include hc in
theorem roots_turn [Fintype J] {α : J → Bar p} (ha : ∀ j, α j ∈ splitRoots (Bar p) g)
    (he : ∀ z ∈ splitRoots (Bar p) g, ∃ j, α j = z)
    (hi : Function.Injective α) :
    ∃ τ : Equiv.Perm J, invariant τ (p^d) α := by
  have ht (j) : α j ^ (p^d) ∈ splitRoots (Bar p) g := by
    obtain ⟨h₁,h₂⟩ := splitRoots_mem.mp (ha j)
    rw [splitRoots_mem,eval_turn hc,h₂,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    exact ⟨h₁,rfl⟩
  choose f hf using fun j => he _ (ht j)
  have hf' : Function.Injective f := by
    intro i j e
    apply hi
    apply (iterateFrobenius (Bar p) p d).injective
    change α i ^ (p^d) = α j ^ (p^d)
    rw [← hf,← hf,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf'),hf⟩

omit [Fintype K] in
theorem val_ne (n : ℕ) (ha : IsCoprime a g) {z : Bar p} (hz : z ∈ splitRoots (Bar p) g) :
    valAt n a z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (eval_ne_of_unit (mk_unit_iff.mpr ha) hz)
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)] {u : K} (hu : g.eval u ≠ 0)

omit [Fintype K] in
theorem mem_extend (hg : g.Monic) (z : Bar p) :
    z ∈ splitRoots (Bar p) (extendG g u) ↔
      z ∈ splitRoots (Bar p) g ∨ z = algebraMap K (Bar p) u := by
  have he : extendG g u ≠ 0 := (extendG_monic hg u).ne_zero
  rw [splitRoots_mem,splitRoots_mem,and_iff_right he,and_iff_right hg.ne_zero]
  simp [extendG,mul_eq_zero,sub_eq_zero]

include hu in
theorem labels (hg : g.Monic) (hs : Squarefree g) (hm : g.natDegree = m) :
    ∃ α : Option (Fin m) → Bar p, Function.Injective α ∧ α none = algebraMap K (Bar p) u ∧
      (∀ j, α j ∈ splitRoots (Bar p) (extendG g u)) ∧
      (∀ z ∈ splitRoots (Bar p) (extendG g u), ∃ j, α j = z) := by
  have he : Fintype.card (Fin m) = Fintype.card ↥(splitRoots (Bar p) g) := by
    rw [Fintype.card_fin,Fintype.card_coe,splitRoots_card hs (IsAlgClosed.splits _),hm]
  let e := Fintype.equivOfCardEq he
  let v := algebraMap K (Bar p) u
  have hv : v ∉ splitRoots (Bar p) g := by
    intro h
    have hh := (splitRoots_mem.mp h).2
    rw [show v = algebraMap K (Bar p) u from rfl,aeval_algebraMap_apply_eq_algebraMap_eval] at hh
    exact hu ((map_eq_zero _).mp hh)
  let α : Option (Fin m) → Bar p := fun i => i.elim v (fun j => (e j).val)
  refine ⟨α,?_,rfl,?_,?_⟩
  · rintro (_|i) (_|j) h
    · rfl
    · exact (hv ((show v = (e j).val from h).symm ▸ (e j).property)).elim
    · exact (hv ((show (e i).val = v from h) ▸ (e i).property)).elim
    exact congrArg some (e.injective (Subtype.ext h))
  · rintro (_|i)
    · exact (mem_extend (u:=u) hg _).mpr (Or.inr rfl)
    exact (mem_extend (u:=u) hg _).mpr (Or.inl (e i).property)
  intro z hz
  rcases (mem_extend (u:=u) hg _).mp hz with hz|rfl
  · obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact ⟨some i,congrArg Subtype.val hi⟩
  exact ⟨none,rfl⟩
end Count

end

/- Adjoin one new evaluation point to the roots of the modulus. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)] {u : K} (hu : g.eval u ≠ 0)
variable {α : Option (Fin m) → Bar p} (hi : Function.Injective α)
    (h0 : α none = algebraMap K (Bar p) u)
    (ha : ∀ j, α j ∈ splitRoots (Bar p) (extendG g u))

include h0 hi in
theorem fixes_extra {τ : Equiv.Perm (Option (Fin m))} (hc : Fintype.card K = p^d)
    (ht : invariant τ (p^d) α) : τ none = none := by
  apply hi
  rw [ht,h0,← map_pow,← hc,FiniteField.pow_card]

def newValue (p n : ℕ) [Fact p.Prime] [Algebra K (Bar p)] (x : K) :=
  (-1:Bar p)^n * algebraMap K (Bar p) x

omit [Fintype K] in
theorem newValue_inj (p n : ℕ) [Fact p.Prime] [Algebra K (Bar p)] :
    Function.Injective (newValue (K:=K) p n) := by
  intro x y he
  exact (algebraMap K (Bar p)).injective
    (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he)

omit [Fintype K] in
include hu h0 hi ha in
theorem changed (hg : g.Monic) (n : ℕ) (a : K[X]) (v : K) :
    valAt n (extendA g a u v) ∘ α = Table.extend none (valAt n (extendA g a u 1) ∘ α)
      (newValue p n v) := by
  funext j
  by_cases hj : j = none
  · subst j
    simp only [Function.comp_apply,valAt,h0,aeval_algebraMap_apply_eq_algebraMap_eval,
      extendA_value _ hu,Table.extend,ite_true,newValue]
  have hn : α j ≠ algebraMap K (Bar p) u := by rw [← h0];exact hi.ne hj
  have hz := (splitRoots_mem.mp (((mem_extend (u:=u) hg _).mp (ha j)).resolve_right hn)).2
  simp only [Function.comp_apply,Table.extend,ite_eq_right hj,valAt,extendA,
    map_add,map_mul,hz,zero_mul,add_zero]
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)] {u : K} (hu : g.eval u ≠ 0)
variable {α : Option (Fin m) → Bar p} (hi : Function.Injective α)
    (h0 : α none = algebraMap K (Bar p) u)
    (ha : ∀ j, α j ∈ splitRoots (Bar p) (extendG g u))
variable (hc : Fintype.card K = p^d) {τ : Equiv.Perm (Option (Fin m))}
    (ht : invariant τ (p^d) α)
variable {H : ℕ} [NeZero d] [NeZero n]
    (hH : ExcludedBound (Fin m) (padicResidueLift p) (finRotate n) (none : Option (Fin m)) H)

def excluded (n d : ℕ) (τ : Equiv.Perm (Option (Fin m))) (α : Option (Fin m) → Bar p)
    (g a : K[X]) (u : K) : Finset K :=
  univ.filter fun v => v ≠ 0 ∧ ¬ Eligible (Fin m) (padicResidueLift p)
    (finRotate n) τ (p^d) α (valAt n (extendA g a u v) ∘ α)

omit [NeZero n] in
include hu hi h0 ha hc ht hH in
theorem excluded_card (hg : g.Monic) (hu₁ : IsCoprime a g) :
    (excluded n d τ α g a u).card ≤ H := by
  let U := excluded n d τ α g a u
  let b := valAt n (extendA g a u 1) ∘ α
  have hb (j) : b j ≠ 0 := val_ne _ (extendA_unit hu₁ hu one_ne_zero) (ha j)
  have hi' := newValue_inj (K:=K) p n
  have he : ∀ v ∈ U.image (newValue p n), v ≠ 0 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      ((algebraMap K (Bar p)).injective.ne (mem_filter.mp hx).2.1 |>.trans_eq (map_zero _))
  have hq : (U.image (newValue p n)).card ≤ p^d := by
    rw [card_image_of_injective _ hi',← hc]
    exact card_le_univ _
  rw [← card_image_of_injective U hi']
  apply hH d (NeZero.pos d) τ (fixes_extra hi h0 hc ht) α b hi ht hb _ hq he
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  unfold b
  rw [← changed hu hi h0 ha hg n a x]
  exact (mem_filter.mp hx).2.2
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [NeZero n] [NeZero d] [Algebra K (Bar p)] [CharP K p] [DecidableEq K] {u : K}
variable (hc : Fintype.card K = p^d) (ho : Odd p)
    (hg : g.Monic) (hm : g.natDegree = m) (hs : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g) (hu : g.eval u ≠ 0)

def amplitude (n m : ℕ) [NeZero n] : ℝ :=
  2 * (budget (0:Fin n) (Fin m) (Option (Fin m)) : ℝ)

variable {α : Option (Fin m) → Bar p} {τ : Equiv.Perm (Option (Fin m))}
    (ht : invariant τ (p^d) α)
    (hα : ∀ j, α j ∈ splitRoots (Bar p) (extendG g u))
    (he : ∀ z ∈ splitRoots (Bar p) (extendG g u), ∃ j, α j = z)

include hc ho hg hs ha hb hu ht hα he in
theorem small_slice [Nontrivial (Fin n)] (v : K) (hv : v ≠ 0)
    (ha' : v ∉ excluded n d τ α g a u) (hb' : v ∉ excluded n d τ α g b u) :
    |ap n (extendG g u) (extendA g a u v) - ap n (extendG g u) (extendA g b u v)| ≤
      amplitude n m * Real.sqrt (Fintype.card K) ^ (n - (m+1)) := by
  have hG := extendG_monic hg u
  have hS := extendG_square hs hu
  rw [ap_words hc hα he hG hS, ap_words hc hα he hG hS, hc]
  simp only [excluded,mem_filter,mem_univ,not_and,true_and,not_not] at ha' hb'
  have hex := estimate_words (p:=p) (d:=d) (0:Fin n) (finRotate n) τ
    (fun j => val_ne n (extendA_unit ha hu hv) (hα j)) (rotate_reaches n) (Fin m) ho none
    (by simp) ht (values_turn hc ht n (extendA g a u v))
    (fun j => val_ne n (extendA_unit hb hu hv) (hα j))
    (values_turn hc ht n (extendA g b u v)) (ha' hv) (hb' hv)
  rw [Fintype.card_fin,Fintype.card_option,Fintype.card_fin] at hex
  exact hex
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [NeZero n] [NeZero d] [Algebra K (Bar p)] [CharP K p] [DecidableEq K] {u : K}
variable (hc : Fintype.card K = p^d) (ho : Odd p)
    (hg : g.Monic) (hm : g.natDegree = m) (hs : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g) (hu : g.eval u ≠ 0)
variable {H : ℕ} (hH : ExcludedBound (Fin m) (padicResidueLift p)
  (finRotate n) (none : Option (Fin m)) H)

include hc ho hg hm hs ha hb hu hH in
theorem pair_slices [Nontrivial (Fin n)] :
    ∃ T : Finset K, T.card ≤ 1 + (H + H) ∧ 0 ∈ T ∧ ∀ v ∉ T,
      |ap n (extendG g u) (extendA g a u v) - ap n (extendG g u) (extendA g b u v)| ≤
        amplitude n m * Real.sqrt (Fintype.card K) ^ (n - (m+1)) := by
  obtain ⟨α,hi,h₀,hα,he⟩ := labels (p:=p) hu hg hs hm
  obtain ⟨τ,ht⟩ := roots_turn hc hα he hi
  let S := excluded n d τ α g a u
  let R := excluded n d τ α g b u
  have hS : S.card ≤ H := excluded_card hu hi h₀ hα hc ht hH hg ha
  have hR : R.card ≤ H := excluded_card hu hi h₀ hα hc ht hH hg hb
  refine ⟨insert 0 (S ∪ R),?_,mem_insert_self _ _,?_⟩
  · rw [add_comm 1]
    exact (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hS hR)) _)
  intro v hv
  rw [mem_insert,mem_union,not_or,not_or] at hv
  exact small_slice hc ho hg hs ha hb hu ht hα he v hv.1 hv.2.1 hv.2.2

def SliceBound (p n m H : ℕ) (C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    (g a b : K[X]) (u : K), g.Monic → g.natDegree = m → Squarefree g →
    IsCoprime a g → IsCoprime b g → g.eval u ≠ 0 →
    ∃ T : Finset K, T.card ≤ H ∧ 0 ∈ T ∧ ∀ v ∉ T,
      |ap n (extendG g u) (extendA g a u v) - ap n (extendG g u) (extendA g b u v)| ≤
        C * Real.sqrt (Fintype.card K) ^ (n - (m+1))

omit [NeZero n] in
include ho in
theorem uniform_slices (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ SliceBound p n m N C := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin];exact hn)
  obtain ⟨H,hH⟩ := few_excluded (Fin m) (none : Option (Fin m))
    (by rw [Fintype.card_option,Fintype.card_fin];omega) (by simp)
    (padicResidueLift p) (finRotate n)
  refine ⟨1+(H+H),amplitude n m,by unfold amplitude; positivity,?_⟩
  intro F _ _ _ _ G A B u hG hM hS hA hB hU
  obtain ⟨e,_,he⟩ := FiniteField.card F p
  let f := FiniteField.ringEquivOfCardEq (K:=F) (K':=Ext p e 1)
    (he.trans (std_card _ e.pos).symm)
  let _ : Algebra F (Bar p) := ((FqSubfield p e 1).subtype.comp f.toRingHom).toAlgebra
  exact pair_slices he ho hG hM hS hA hB hU hH
end Count

end

/- Sum all slices and induct on the remaining dimension. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial FqtBezoutUnitsAndProgressionAvgAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
def broad (p n d : ℕ) (A : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [CharP E p] (g a b : E[X]),
    g.Monic → 1 ≤ g.natDegree → g.natDegree+d=n → Squarefree g →
    IsCoprime a g → IsCoprime b g →
    |ap n g a - ap n g b| ≤ A * Real.sqrt (Fintype.card E)^(d+1)

variable [DecidableEq K] [CharP K p] {u : K}

omit [Fact p.Prime] in
theorem sum_slices {C A : ℝ} {H : ℕ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hreg : SliceBound p n m H C) (hprev : broad p n d A)
    (hg : g.Monic) (hs : Squarefree g) (hm : 1 ≤ g.natDegree)
    (he : g.natDegree = m) (hd : m + (d+1) = n) (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hu : g.eval u ≠ 0) :
    |ap n g a - ap n g b| ≤
      ((H:ℝ)*(A+1)+C) * Real.sqrt (Fintype.card K)^(d+2) := by
  obtain ⟨T,hT,_,ht⟩ := hreg K g a b u hg he hs ha hb hu
  rw [extend_sum hu a n,extend_sum hu b n,← Finset.sum_sub_distrib]
  apply scale_split hA hC hT
  · intro v _
    have hq : 1 ≤ Real.sqrt (Fintype.card K) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=K))
    rw [add_mul,one_mul]
    by_cases hv : v = 0
    · subst v
      have hx := at_zero (n:=n) hu a (by omega)
      have hy := at_zero (n:=n) hu b (by omega)
      refine le_trans ?_ ((one_le_pow₀ hq (n:=d+1)).trans
        (le_add_of_nonneg_left (by positivity)))
      rw [abs_le]
      constructor <;> linarith only [hx,hy]
    · have hx := extendG_degree hg u
      exact (hprev K _ _ _ (extendG_monic hg u) (by omega) (by omega) (extendG_square hs hu)
        (extendA_unit ha hu hv) (extendA_unit hb hu hv)).trans (le_add_of_nonneg_right (by positivity))
  · intro v hv
    have h := ht v hv
    rwa [show n-(m+1)=d by omega] at h

theorem global_bound (ho : Odd p) (hn : 2 ≤ n) (d : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ broad p n d A := by
  induction d with
  | zero =>
    refine ⟨n,Nat.cast_nonneg _,?_⟩
    intro F _ _ _ _ g a b hg _ hd _ _ _
    have h := ap_pair_trivial (n:=n) hg (by omega) a b
    rw [show n-g.natDegree=0 by omega,pow_zero,mul_one] at h
    have hq : 1 ≤ Real.sqrt (Fintype.card F) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=F))
    exact h.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hq))
  | succ d ih =>
    by_cases hd : 1 ≤ n-(d+1)
    · obtain ⟨A,hA,hprev⟩ := ih
      obtain ⟨H,C,hC,hreg⟩ := uniform_slices ho hn hd
      let M := (H:ℝ)*(A+1)+C
      have hM : 0 ≤ M := by unfold M; positivity
      refine ⟨(n:ℝ)*n^(d+1)+M,by positivity,?_⟩
      intro F _ _ _ _ g a b hg hm hdeg hs ha hb
      by_cases hq : g.natDegree < Fintype.card F
      · obtain ⟨u,hu⟩ := fresh hg hq
        have h := sum_slices hC hA hreg hprev hg hs hm (by omega) (by omega) ha hb hu
        exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (by positivity))
      have h := ap_pair_trivial (n:=n) hg (by omega) a b
      rw [show n-g.natDegree=d+1 by omega] at h
      have hq' : 1 ≤ Real.sqrt (Fintype.card F) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=F))
      exact h.trans (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (show (Fintype.card F:ℝ) ≤ n by exact_mod_cast (show Fintype.card F ≤ n by omega)) _)
        (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right hM)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq')))
    refine ⟨0,le_rfl,?_⟩
    intro F _ _ _ _ g a b hg hm hdeg
    omega
end Count

end

end Toric

end

section
open Dwork Finset Filter
open scoped Classical Topology BigOperators

/- Apply the difference bound over every finite extension and average over units. -/

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial FqtBezoutUnitsAndProgressionAvgAux

namespace ProductFiber

variable {K : Type} [Field K] {g a b : K[X]} {u v : K} {n : ℕ}

variable [Fintype K] [CharP K p]

theorem weak_unconditional (p : ℕ) [Fact p.Prime] [CharP K p] (ho : Odd p)
    (hn2 : 2 ≤ n) (hg : g.Monic) (hs : Squarefree g)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n) (ha : IsCoprime a g) (hb : IsCoprime b g) :
    weakInput p n g a b := by
  obtain ⟨A,hA,h⟩ := Toric.Count.global_bound ho hn2 (n-g.natDegree)
  refine ⟨A,hA,?_⟩
  intro s h1
  let _ : NeZero s := ⟨by omega⟩
  let E := FiniteField.Extension K p s
  let _ := Fintype.ofFinite E
  let i := algebraMap K E
  let _ : CharP E p := charP_of_injective_ringHom i.injective p
  have hs' : Squarefree (g.map i) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hs).map
  have h' := h E _ (a.map i) (b.map i) (hg.map i) (by rwa [natDegree_map])
    (by rw [natDegree_map]; omega) hs' (ha.map (mapRingHom i)) (hb.map (mapRingHom i))
  have he : (Fintype.card E:ℝ) = (Fintype.card K:ℝ)^s := by
    rw [Module.card_eq_pow_finrank (K:=K),FiniteField.finrank_extension K p s,Nat.cast_pow]
  have he' : Real.sqrt (Fintype.card E) = Real.sqrt (Fintype.card K)^s := by
    rw [he,show (Fintype.card K:ℝ)^s = (Real.sqrt (Fintype.card K)^s)^2 by
      rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (by positivity)
  rw [liftedAP_pos,liftedAP_pos,radius_eq (by positivity), ← pow_succ',← pow_mul,Nat.mul_comm,
    pow_mul, ← he']
  exact h'

theorem uniform_pair (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq K]
    (ho : Odd p) (hq : (600*Real.exp 1*p : ℝ)^2 < Fintype.card K)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ 101*n/200) (hg : g.Monic)
    (hs : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g) :
    |ap n g a - ap n g b| ≤ 75000000 * Real.sqrt (Fintype.card K) *
      (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-g.natDegree:ℕ):ℝ)) := by
  obtain ⟨hn2,hlt,_,_,_⟩ := degree_window hm hn
  exact pair_of_growth p ho hq hm hn hg hs ha hb
    (weak_unconditional p ho hn2 hg hs hm hlt.le ha hb)

theorem uniform_ap (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq K]
    (ho : Odd p) (hq : (600*Real.exp 1*p : ℝ)^2 < Fintype.card K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n m : ℕ) (g a : K[X]), 1 ≤ m → m ≤ 101*n/200 →
      (g.Monic ∧ g.natDegree = m) → Squarefree g → IsCoprime a g →
      |original n g a - (Fintype.card K:ℝ)^n / phi g| ≤ B *
        (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-m:ℕ):ℝ)) := by
  refine ⟨75000000 * Real.sqrt (Fintype.card K) + 24,by positivity,?_⟩
  rintro n m g a hm hn ⟨hg,rfl⟩ hs ha
  have he (b) (hb : b ∈ reps g) := uniform_pair p ho hq hm hn hg hs
    ((rep_coprime g a).mpr ha) ((mem_reps hg).mp hb).2
  rw [add_mul]
  exact (error_le_of_pair (by omega) hg ha he).trans
    (add_le_add le_rfl (absorb_loss Fact.out ho hq hn))

end ProductFiber

end

end TgfqtShortProof
