import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part2DoubleFrobenius
import Mathlib

-- Adapted for this bundle from CappuChira Parts 17b, 18b2, 19a, 22a1 and 22a2. See entry for licenses and changes.
namespace Char2Chowla.Part17b
open Polynomial
set_option maxHeartbeats 4000000 in
lemma add_eq_zero_iff_eq {E : Type*} [Field E] [CharP E 2] (a b : E) : a + b = 0 ↔ a = b := by
  rw [← eq_neg_iff_add_eq_zero, CharTwo.neg_eq]
set_option maxHeartbeats 4000000 in
theorem charP_adjoinRoot_zmod2 (P : (ZMod 2)[X]) (hIrr : Irreducible P) :
    CharP (AdjoinRoot P) 2 := by
  have hdeg0 : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hIrr.ne_zero]
    intro h
    exact (Irreducible.natDegree_pos hIrr).ne' (WithBot.coe_eq_zero.mp h)
  have hinj : Function.Injective (AdjoinRoot.of P) :=
    AdjoinRoot.of.injective_of_degree_ne_zero hdeg0
  refine ⟨fun x => ?_⟩
  have hx : (x : AdjoinRoot P) = AdjoinRoot.of P (x : ZMod 2) :=
    (map_natCast (AdjoinRoot.of P) x).symm
  rw [hx, ← map_zero (AdjoinRoot.of P), hinj.eq_iff]
  exact CharP.cast_eq_zero_iff (ZMod 2) 2 x

end Char2Chowla.Part17b
namespace Char2Chowla.Part19a
variable {E : Type*} [Field E] [CharP E 2] [Fintype E]
set_option maxHeartbeats 4000000 in
noncomputable def rt2 (x : E) : E :=
  (Char2Chowla.Part2.frobEquiv E).symm x
set_option maxHeartbeats 4000000 in
theorem rt2_sq (x : E) : (rt2 x) ^ 2 = x :=
  Char2Chowla.Part2.frobEquiv_symm_sq x
end Char2Chowla.Part19a
namespace Char2Chowla.Part18b2

open Finset Polynomial

section WalshToDefectBridge

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
private lemma eq_of_add_zero {a b : E} (h : a + b = 0) : a = b :=
  (Char2Chowla.Part17b.add_eq_zero_iff_eq a b).mp h

set_option maxHeartbeats 4000000 in
private lemma rt2_ne_zero {z : E} (hz : z ≠ 0) : (Part2.frobEquiv E).symm z ≠ 0 := by
  intro h0
  apply hz
  rw [← Part2.frobEquiv_symm_sq z, h0]
  ring

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
private lemma artin_schreier_eq_iff (z γ : E) :
    z ^ 2 + z = γ ^ 2 + γ ↔ z = γ ∨ z = γ + 1 := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hfac : (z + γ) * (z + γ + 1) = (z ^ 2 + z) + (γ ^ 2 + γ) := by
    calc (z + γ) * (z + γ + 1)
        = (z ^ 2 + z) + (γ ^ 2 + γ) + 2 * (z * γ) := by ring
      _ = (z ^ 2 + z) + (γ ^ 2 + γ) := by rw [h2E, zero_mul, add_zero]
  constructor
  · intro hz
    have h0 : (z + γ) * (z + γ + 1) = 0 := by
      rw [hfac, hz, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; exact eq_of_add_zero h1
    · right
      have h2' : z + (γ + 1) = 0 := by linear_combination h2
      exact eq_of_add_zero h2'
  · rintro (rfl | rfl)
    · rfl
    · calc (γ + 1) ^ 2 + (γ + 1) = γ ^ 2 + γ + 2 * (γ + 1) := by ring
        _ = γ ^ 2 + γ := by rw [h2E, zero_mul, add_zero]

omit [CharP E 2] in
set_option maxHeartbeats 4000000 in
lemma two_mul_card_ker_tr (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) :
    2 * (Finset.univ.filter (fun y : E => tr y = 0)).card = Fintype.card E := by
  set A := Finset.univ.filter (fun y : E => tr y = 0)
  set B := Finset.univ.filter (fun y : E => ¬ (tr y = 0))
  have htot : A.card + B.card = Fintype.card E := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun y : E => tr y = 0)
    rwa [Finset.card_univ] at h
  have hsign : (A.card : ℤ) = (B.card : ℤ) := by
    have hsum0 : (∑ y : E, Part2.signZ2 (tr (1 * y))) = 0 := by
      rw [Part2.sum_signZ2_mul tr htr_ne 1]
      simp
    simp only [one_mul] at hsum0
    have hsp : (∑ y : E, Part2.signZ2 (tr y)) =
        (∑ y : E, (if tr y = 0 then (1 : ℤ) else 0)) +
          (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold Part2.signZ2
      by_cases h : tr y = 0 <;> simp [h]
    have hA' : (∑ y : E, (if tr y = 0 then (1 : ℤ) else 0)) = (A.card : ℤ) := by
      rw [Finset.sum_boole]
    have hB' : (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) = -(B.card : ℤ) := by
      have h1 : (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) =
          -∑ y : E, (if ¬ (tr y = 0) then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> ring
      rw [h1, Finset.sum_boole]
    rw [hsp, hA', hB'] at hsum0
    linarith
  have hAB : A.card = B.card := Int.ofNat.inj hsign
  omega

set_option maxHeartbeats 4000000 in
theorem artin_schreier_surj_ker_tr (tr : E →+ ZMod 2)
    (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0) (y : E) :
    tr y = 0 ↔ ∃ γ : E, γ ^ 2 + γ = y := by
  constructor
  · intro hy
    set K := Finset.univ.filter (fun z : E => tr z = 0)
    set Im := Finset.univ.image (fun γ : E => γ ^ 2 + γ)
    have hsub : Im ⊆ K := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Part2.tr_artin_schreier_zero tr htr_sq γ⟩
    have hfib : ∀ z ∈ Im, (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = z)).card = 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ₀, _, rfl⟩
      have hset : Finset.univ.filter (fun γ : E => γ ^ 2 + γ = γ₀ ^ 2 + γ₀) = {γ₀, γ₀ + 1} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact artin_schreier_eq_iff γ γ₀
      have hne : γ₀ ≠ γ₀ + 1 := by
        intro h
        have h1 : (1 : E) = 0 := add_left_cancel (show γ₀ + 1 = γ₀ + 0 by simpa using h.symm)
        exact one_ne_zero h1
      rw [hset, Finset.card_pair hne]
    have hcard_im : 2 * Im.card = Fintype.card E := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun γ : E => γ ^ 2 + γ) (s := (Finset.univ : Finset E)) (t := Im)
        (fun γ _ => Finset.mem_image_of_mem _ (Finset.mem_univ γ))
      rw [Finset.card_univ] at h
      have h2 : (∑ z ∈ Im, (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = z)).card) =
          Im.card * 2 := by
        rw [Finset.sum_congr rfl (fun z hz => hfib z hz), Finset.sum_const, smul_eq_mul]
      omega
    have hcard_eq : Im.card = K.card := by
      have hK : 2 * K.card = Fintype.card E := two_mul_card_ker_tr tr htr_ne
      omega
    have hEq : Im = K := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hyK : y ∈ Im := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rcases Finset.mem_image.mp hyK with ⟨γ, _, hγ⟩
    exact ⟨γ, hγ⟩
  · rintro ⟨γ, rfl⟩
    exact Part2.tr_artin_schreier_zero tr htr_sq γ

end WalshToDefectBridge
end Char2Chowla.Part18b2
namespace Char2Chowla.Part22a1

open Polynomial Finset

section IteratedFrobenius

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem two_eq_zero_E : (2 : E) = 0 := by
  exact_mod_cast CharP.cast_eq_zero E 2

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem add_self_E (x : E) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem add_eq_zero_iff_E (a b : E) : a + b = 0 ↔ a = b :=
  Char2Chowla.Part17b.add_eq_zero_iff_eq a b

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem add_pow_two_pow (k : ℕ) (a b : E) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

omit [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem sum_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → E) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

set_option maxHeartbeats 4000000 in
noncomputable def rt2Pow : ℕ → E → E
  | 0, x => x
  | k + 1, x => Char2Chowla.Part19a.rt2 (rt2Pow k x)

set_option maxHeartbeats 4000000 in
theorem rt2Pow_zero (x : E) : rt2Pow 0 x = x := rfl

set_option maxHeartbeats 4000000 in
theorem rt2Pow_succ (k : ℕ) (x : E) :
    rt2Pow (k + 1) x = Char2Chowla.Part19a.rt2 (rt2Pow k x) := rfl

set_option maxHeartbeats 4000000 in
theorem rt2Pow_pow_two_pow (k : ℕ) (x : E) : (rt2Pow k x) ^ (2 ^ k) = x := by
  induction k with
  | zero => simp [rt2Pow]
  | succ k ih =>
    rw [rt2Pow_succ, pow_succ', pow_mul, Char2Chowla.Part19a.rt2_sq, ih]

set_option maxHeartbeats 4000000 in
theorem pow_two_pow_injective (k : ℕ) : Function.Injective (fun x : E => x ^ (2 ^ k)) := by
  intro a b h
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply (Char2Chowla.Part2.frobEquiv E).injective
    change (a ^ (2 ^ k)) ^ 2 = (b ^ (2 ^ k)) ^ 2
    rw [← pow_mul, ← pow_mul, ← pow_succ]
    exact h

set_option maxHeartbeats 4000000 in
theorem rt2Pow_of_pow_two_pow (k : ℕ) (x : E) : rt2Pow k (x ^ (2 ^ k)) = x :=
  pow_two_pow_injective k (rt2Pow_pow_two_pow k (x ^ (2 ^ k)))

set_option maxHeartbeats 4000000 in
theorem rt2Pow_add (k : ℕ) (a b : E) : rt2Pow k (a + b) = rt2Pow k a + rt2Pow k b := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, add_pow_two_pow, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

set_option maxHeartbeats 4000000 in
theorem rt2Pow_mul (k : ℕ) (a b : E) : rt2Pow k (a * b) = rt2Pow k a * rt2Pow k b := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, mul_pow, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

set_option maxHeartbeats 4000000 in
theorem rt2Pow_zero_arg (k : ℕ) : rt2Pow k (0 : E) = 0 := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]

set_option maxHeartbeats 4000000 in
theorem rt2Pow_ne_zero {k : ℕ} {x : E} (hx : x ≠ 0) : rt2Pow k x ≠ 0 := fun h => by
  have h1 := rt2Pow_pow_two_pow k x
  rw [h, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))] at h1
  exact hx h1.symm

set_option maxHeartbeats 4000000 in
theorem rt2Pow_add_idx (a b : ℕ) (x : E) : rt2Pow (a + b) x = rt2Pow a (rt2Pow b x) := by
  apply pow_two_pow_injective (a + b)
  dsimp only
  rw [rt2Pow_pow_two_pow, pow_add, pow_mul, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

omit [CharP E 2] [Fintype E] in
set_option maxHeartbeats 4000000 in
theorem tr_pow_two_pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (x : E) : tr (x ^ (2 ^ k)) = tr x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, htr_sq, ih]

set_option maxHeartbeats 4000000 in
theorem tr_rt2Pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (x : E) : tr (rt2Pow k x) = tr x := by
  rw [← tr_pow_two_pow tr htr_sq k (rt2Pow k x), rt2Pow_pow_two_pow]

set_option maxHeartbeats 4000000 in
theorem tr_mul_pow_two_pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (a x : E) : tr (a * x ^ (2 ^ k)) = tr (rt2Pow k a * x) := by
  rw [← tr_pow_two_pow tr htr_sq k (rt2Pow k a * x), mul_pow, rt2Pow_pow_two_pow]

set_option maxHeartbeats 4000000 in
noncomputable def powTwoPowEquiv (k : ℕ) : E ≃ E where
  toFun x := x ^ (2 ^ k)
  invFun := rt2Pow k
  left_inv := rt2Pow_of_pow_two_pow k
  right_inv := rt2Pow_pow_two_pow k

end IteratedFrobenius

section AbstractHypercubeChar

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]
set_option maxHeartbeats 4000000 in
noncomputable def subspaceFinset (V : Submodule (ZMod 2) E) : Finset E :=
  Finset.univ.filter (· ∈ V)

omit [CharP E 2] in
set_option maxHeartbeats 4000000 in
theorem mem_subspaceFinset (V : Submodule (ZMod 2) E) (x : E) :
    x ∈ subspaceFinset V ↔ x ∈ V := by
  simp [subspaceFinset]

omit [CharP E 2] in

set_option maxHeartbeats 4000000 in
theorem card_subspaceFinset (V : Submodule (ZMod 2) E) :
    (subspaceFinset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  have hcard : (subspaceFinset V).card = Fintype.card V := by
    rw [subspaceFinset, ← Fintype.card_subtype]
  rw [hcard]
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end AbstractHypercubeChar
end Char2Chowla.Part22a1
namespace Char2Chowla.Part22a2

open Polynomial Finset
open Char2Chowla.Part22a1

section SubspacePolynomial

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

set_option maxHeartbeats 4000000 in
noncomputable def subspacePoly (V : Submodule (ZMod 2) E) : E[X] :=
  ∏ η ∈ subspaceFinset V, (Polynomial.X + Polynomial.C η)

set_option maxHeartbeats 4000000 in
noncomputable def linPolyOfCoeffs (d : ℕ) (ℓ : ℕ → E) : E[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (ℓ j) * Polynomial.X ^ (2 ^ j)

set_option maxHeartbeats 4000000 in
def linEval (n : ℕ) (c : ℕ → E) (x : E) : E :=
  ∑ i ∈ Finset.range n, c i * x ^ (2 ^ i)

set_option maxHeartbeats 4000000 in
noncomputable def linAdjEval (n : ℕ) (c : ℕ → E) (Y : E) : E :=
  ∑ i ∈ Finset.range n, rt2Pow i (c i * Y)

omit [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
theorem linEval_add (n : ℕ) (c : ℕ → E) (a b : E) :
    linEval n c (a + b) = linEval n c a + linEval n c b := by
  unfold linEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_pow_two_pow, mul_add]

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
theorem linEval_zero (n : ℕ) (c : ℕ → E) : linEval n c 0 = 0 := by
  unfold linEval
  exact Finset.sum_eq_zero (fun i _ => by rw [zero_pow (pow_ne_zero i (by decide : 2 ≠ 0)), mul_zero])

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → E[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → E[X]) (x : E) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma deriv_finset_prod {ι : Type*} (s : Finset ι) (f : ι → E[X]) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma natDegree_sum_lt {ι : Type*} (s : Finset ι) (f : ι → E[X]) {n : ℕ}
    (hn : 0 < n) (h : ∀ i ∈ s, (f i).natDegree < n) : (∑ i ∈ s, f i).natDegree < n := by
  induction s using Finset.induction_on with
  | empty => simpa using hn
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
theorem eval_linPolyOfCoeffs (d : ℕ) (ℓ : ℕ → E) (x : E) :
    (linPolyOfCoeffs d ℓ).eval x = linEval (d + 1) ℓ x := by
  unfold linPolyOfCoeffs linEval
  rw [eval_sum_finset]
  refine Finset.sum_congr rfl (fun j _ => by simp)

omit [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma poly_add_pow_two_pow (k : ℕ) (p q : E[X]) :
    (p + q) ^ (2 ^ k) = p ^ (2 ^ k) + q ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

omit [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma linPolyOfCoeffs_comp_X_add_C (d : ℕ) (ℓ : ℕ → E) (δ : E) :
    (linPolyOfCoeffs d ℓ).comp (Polynomial.X + Polynomial.C δ) =
      linPolyOfCoeffs d ℓ + Polynomial.C ((linPolyOfCoeffs d ℓ).eval δ) := by
  unfold linPolyOfCoeffs
  rw [Polynomial.sum_comp, eval_sum_finset, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    poly_add_pow_two_pow, mul_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]

omit [Fintype E] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private lemma linPolyOfCoeffs_sq_add_mul (d : ℕ) (ℓ' : ℕ → E) (γ : E) :
    let ℓ : ℕ → E := fun j =>
      match j with
      | 0 => γ * ℓ' 0
      | k + 1 => (ℓ' k) ^ 2 + (if k < d then γ * ℓ' (k + 1) else 0)
    (linPolyOfCoeffs d ℓ') ^ 2 + Polynomial.C γ * linPolyOfCoeffs d ℓ' =
      linPolyOfCoeffs (d + 1) ℓ := by
  intro ℓ
  have hsq : (linPolyOfCoeffs d ℓ') ^ 2 =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C ((ℓ' j) ^ 2) * Polynomial.X ^ (2 ^ (j + 1)) := by
    unfold linPolyOfCoeffs
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → E[X]), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, CharTwo.add_sq, ih, Finset.sum_insert ha]
    rw [hsum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
  rw [hsq]
  unfold linPolyOfCoeffs
  conv_rhs => rw [Finset.sum_range_succ']
  have hsplit : ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (ℓ (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) =
      (∑ k ∈ Finset.range (d + 1), Polynomial.C ((ℓ' k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) +
      ∑ k ∈ Finset.range d, Polynomial.C (γ * ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) := by
    rw [Finset.sum_range_succ (fun k => Polynomial.C ((ℓ' k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) d,
      Finset.sum_range_succ (fun k => Polynomial.C (ℓ (k + 1)) * Polynomial.X ^ (2 ^ (k + 1))) d]
    have hlast : Polynomial.C (ℓ (d + 1)) * Polynomial.X ^ (2 ^ (d + 1)) =
        Polynomial.C ((ℓ' d) ^ 2) * Polynomial.X ^ (2 ^ (d + 1)) := by
      simp [ℓ]
    rw [hlast]
    have hbody : ∑ k ∈ Finset.range d, Polynomial.C (ℓ (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) =
        (∑ k ∈ Finset.range d, Polynomial.C ((ℓ' k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) +
        ∑ k ∈ Finset.range d, Polynomial.C (γ * ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hlt : k < d := Finset.mem_range.mp hk
      simp [ℓ, hlt, add_mul]
    rw [hbody]; ring
  rw [hsplit, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_range_succ' (fun j => Polynomial.C γ * (Polynomial.C (ℓ' j) * Polynomial.X ^ (2 ^ j))) d]
  have h0 : Polynomial.C (ℓ 0) * Polynomial.X ^ (2 ^ 0) =
      Polynomial.C γ * (Polynomial.C (ℓ' 0) * Polynomial.X ^ (2 ^ 0)) := by
    simp [ℓ, mul_assoc]
  have hrest : ∑ k ∈ Finset.range d, Polynomial.C γ * (Polynomial.C (ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1))) =
      ∑ k ∈ Finset.range d, Polynomial.C (γ * ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) :=
    Finset.sum_congr rfl (fun k _ => by rw [← mul_assoc, ← map_mul])
  rw [h0, hrest]; ring

set_option maxHeartbeats 4000000 in
theorem exists_subspace_codim_one {d : ℕ} (V : Submodule (ZMod 2) E)
    (hdim : Module.finrank (ZMod 2) V = d + 1) :
    ∃ (δ : E) (V' : Submodule (ZMod 2) E),
      δ ∈ V ∧ δ ≠ 0 ∧ V' ≤ V ∧ δ ∉ V' ∧ Module.finrank (ZMod 2) V' = d ∧
      subspaceFinset V = subspaceFinset V' ∪ (subspaceFinset V').image (· + δ) ∧
      Disjoint (subspaceFinset V') ((subspaceFinset V').image (· + δ)) := by
  have hcard : 2 ≤ (subspaceFinset V).card := by
    rw [card_subspaceFinset, hdim]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hne : ((subspaceFinset V).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_subspaceFinset V 0).mpr V.zero_mem)]
    omega
  obtain ⟨δ, hδer⟩ := hne
  have hδ0 : δ ≠ 0 := (Finset.mem_erase.mp hδer).1
  have hδV : δ ∈ V := (mem_subspaceFinset V δ).mp (Finset.mem_erase.mp hδer).2
  let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {⟨δ, hδV⟩}
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
  let V' : Submodule (ZMod 2) E := W.map V.subtype
  have hV'le : V' ≤ V := fun x hx => by obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx; exact hy
  have hδnot : δ ∉ V' := fun hmem => by
    obtain ⟨⟨y, hy⟩, hyW, hyEq⟩ := hmem
    have hL : (⟨δ, hδV⟩ : V) ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have heqV : (⟨y, hy⟩ : V) = ⟨δ, hδV⟩ := Subtype.ext hyEq
    have hW : (⟨δ, hδV⟩ : V) ∈ W := heqV ▸ hyW
    have hbot : (⟨δ, hδV⟩ : V) ∈ (⊥ : Submodule (ZMod 2) V) := hcompl.inf_eq_bot ▸ ⟨hL, hW⟩
    have h0 : (⟨δ, hδV⟩ : V) = 0 := by simpa using hbot
    exact hδ0 (congrArg Subtype.val h0)
  have hsplit : ∀ x, x ∈ V ↔ x ∈ V' ∨ x + δ ∈ V' := by
    intro x; constructor
    · intro hx
      have htop : (⟨x, hx⟩ : V) ∈ L ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, haL, b, hbW, hab⟩ := Submodule.mem_sup.mp htop
      rw [Submodule.mem_span_singleton] at haL
      obtain ⟨c, rfl⟩ := haL
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c) with rfl | rfl
      · left; rw [zero_smul, zero_add] at hab
        exact ⟨b, hbW, congrArg Subtype.val hab⟩
      · right; rw [one_smul] at hab
        have h1 : δ + b.1 = x := congrArg Subtype.val hab
        have h2 : x + δ = b.1 := by rw [← h1, add_comm δ b.1, add_assoc, add_self_E, add_zero]
        exact ⟨b, hbW, h2.symm⟩
    · rintro (h | h)
      · exact hV'le h
      · have h1 := V.add_mem (hV'le h) hδV
        rwa [add_assoc, add_self_E, add_zero] at h1
  have hun : subspaceFinset V = subspaceFinset V' ∪ (subspaceFinset V').image (· + δ) := by
    ext x
    rw [mem_subspaceFinset, hsplit, Finset.mem_union, mem_subspaceFinset, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨x + δ, (mem_subspaceFinset V' _).mpr h, by rw [add_assoc, add_self_E, add_zero]⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inl h
      · right; rw [add_assoc, add_self_E, add_zero]; exact (mem_subspaceFinset V' y).mp hy
  have hdisj : Disjoint (subspaceFinset V') ((subspaceFinset V').image (· + δ)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
    have h3 := V'.add_mem ((mem_subspaceFinset V' _).mp hx1) ((mem_subspaceFinset V' y).mp hy)
    have h4 : y + δ + y = δ := by rw [add_comm y δ, add_assoc, add_self_E, add_zero]
    rw [h4] at h3; exact hδnot h3
  have hdimV' : Module.finrank (ZMod 2) V' = d := by
    have hc : 2 ^ (d + 1) = 2 * 2 ^ Module.finrank (ZMod 2) V' := by
      have h1 := card_subspaceFinset V
      rw [hdim, hun, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => add_right_cancel h),
        card_subspaceFinset] at h1
      omega
    rw [pow_succ'] at hc
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc)).symm
  exact ⟨δ, V', hδV, hδ0, hV'le, hδnot, hdimV', hun, hdisj⟩

set_option maxHeartbeats 4000000 in
theorem exists_subspacePoly_linearized :
    ∀ (d : ℕ) (V : Submodule (ZMod 2) E), Module.finrank (ZMod 2) V = d →
      ∃ ℓ : ℕ → E, subspacePoly V = linPolyOfCoeffs d ℓ ∧ ℓ d = 1 ∧ ℓ 0 ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro V hdim
    have hset : subspaceFinset V = {0} := by
      have h0 : (0 : E) ∈ subspaceFinset V := (mem_subspaceFinset V 0).mpr V.zero_mem
      have hc : (subspaceFinset V).card = 1 := by rw [card_subspaceFinset, hdim]; simp
      exact Finset.card_eq_one.mp hc |>.elim (fun a ha => by
        rw [ha] at h0; rw [ha, Finset.mem_singleton.mp h0])
    refine ⟨fun _ => 1, ?_, rfl, one_ne_zero⟩
    unfold subspacePoly linPolyOfCoeffs
    rw [hset]; simp
  | succ d ih =>
    intro V hdim
    obtain ⟨δ, V', hδV, _, _, hδnot, hdimV', hun, hdisj⟩ := exists_subspace_codim_one V hdim
    obtain ⟨ℓ', hL', hℓ'd, hℓ'0⟩ := ih V' hdimV'
    set γ : E := (subspacePoly V').eval δ
    have hγ0 : γ ≠ 0 := by
      dsimp only [γ, subspacePoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr (fun η hη h0 => ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
      rw [add_eq_zero_iff_E] at h0
      exact hδnot (h0 ▸ (mem_subspaceFinset V' η).mp hη)
    have hprod : subspacePoly V = (subspacePoly V') ^ 2 + Polynomial.C γ * subspacePoly V' := by
      have h1 : subspacePoly V = subspacePoly V' * ∏ η ∈ subspaceFinset V', (Polynomial.X + Polynomial.C (η + δ)) := by
        unfold subspacePoly
        rw [hun, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => add_right_cancel h)]
      have hshift : ∏ η ∈ subspaceFinset V', (Polynomial.X + Polynomial.C (η + δ)) =
          (subspacePoly V').comp (Polynomial.X + Polynomial.C δ) := by
        unfold subspacePoly
        rw [Polynomial.prod_comp]
        refine Finset.prod_congr rfl (fun η _ => ?_)
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]; ring
      rw [h1, hshift, hL', linPolyOfCoeffs_comp_X_add_C, ← hL']
      ring
    let ℓ : ℕ → E := fun j =>
      match j with
      | 0 => γ * ℓ' 0
      | k + 1 => (ℓ' k) ^ 2 + (if k < d then γ * ℓ' (k + 1) else 0)
    refine ⟨ℓ, ?_, ?_, ?_⟩
    · rw [hprod, hL']; exact linPolyOfCoeffs_sq_add_mul d ℓ' γ
    · simp [ℓ, hℓ'd]
    · exact mul_ne_zero hγ0 hℓ'0

set_option maxHeartbeats 4000000 in
noncomputable def subspaceCoeffs (V : Submodule (ZMod 2) E) : ℕ → E :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose

set_option maxHeartbeats 4000000 in
theorem subspacePoly_eq_linPoly (V : Submodule (ZMod 2) E) :
    subspacePoly V = linPolyOfCoeffs (Module.finrank (ZMod 2) V) (subspaceCoeffs V) :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose_spec.1

set_option maxHeartbeats 4000000 in
theorem subspaceCoeffs_top (V : Submodule (ZMod 2) E) :
    subspaceCoeffs V (Module.finrank (ZMod 2) V) = 1 :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose_spec.2.1

set_option maxHeartbeats 4000000 in
theorem subspaceCoeffs_zero_ne_zero (V : Submodule (ZMod 2) E) :
    subspaceCoeffs V 0 ≠ 0 :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose_spec.2.2

set_option maxHeartbeats 4000000 in
theorem subspacePoly_eval_eq_linEval (V : Submodule (ZMod 2) E) (x : E) :
    (subspacePoly V).eval x = linEval (Module.finrank (ZMod 2) V + 1) (subspaceCoeffs V) x := by
  rw [subspacePoly_eq_linPoly, eval_linPolyOfCoeffs]

set_option maxHeartbeats 4000000 in
theorem subspacePoly_eval_add (V : Submodule (ZMod 2) E) (a b : E) :
    (subspacePoly V).eval (a + b) = (subspacePoly V).eval a + (subspacePoly V).eval b := by
  rw [subspacePoly_eval_eq_linEval, subspacePoly_eval_eq_linEval, subspacePoly_eval_eq_linEval]
  exact linEval_add _ _ a b

set_option maxHeartbeats 4000000 in
theorem subspacePoly_eval_eq_zero_iff (V : Submodule (ZMod 2) E) (x : E) :
    (subspacePoly V).eval x = 0 ↔ x ∈ V := by
  unfold subspacePoly
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    (add_eq_zero_iff_E), mem_subspaceFinset]
  exact ⟨fun ⟨η, hη, hx⟩ => hx ▸ hη, fun hx => ⟨x, hx, rfl⟩⟩

set_option maxHeartbeats 4000000 in
theorem derivative_subspacePoly (V : Submodule (ZMod 2) E) :
    Polynomial.derivative (subspacePoly V) = Polynomial.C (subspaceCoeffs V 0) := by
  rw [subspacePoly_eq_linPoly]
  unfold linPolyOfCoeffs
  rw [map_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (Module.finrank (ZMod 2) V),
      Polynomial.derivative (Polynomial.C (subspaceCoeffs V (k + 1)) * Polynomial.X ^ (2 ^ (k + 1))) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have h2 : ((2 ^ (k + 1) : ℕ) : E) = 0 := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, two_eq_zero_E, mul_zero]
    rw [h2, map_zero, zero_mul, mul_zero]
  rw [hrest, zero_add]
  simp

set_option maxHeartbeats 4000000 in
theorem sum_inv_subspace_coset (V : Submodule (ZMod 2) E) {x : E} (hx : x ∉ V) :
    ∑ η ∈ subspaceFinset V, (x + η)⁻¹ = subspaceCoeffs V 0 / (subspacePoly V).eval x := by
  have hLx : (subspacePoly V).eval x ≠ 0 := fun h => hx ((subspacePoly_eval_eq_zero_iff V x).mp h)
  have hderiv : (Polynomial.derivative (subspacePoly V)).eval x = subspaceCoeffs V 0 := by
    rw [derivative_subspacePoly, Polynomial.eval_C]
  have hprod_deriv : (Polynomial.derivative (subspacePoly V)).eval x =
      ∑ η ∈ subspaceFinset V, ∏ ζ ∈ (subspaceFinset V).erase η, (x + ζ) := by
    unfold subspacePoly
    rw [deriv_finset_prod, eval_sum_finset]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hd : (Polynomial.derivative (Polynomial.X + Polynomial.C η)).eval x = 1 := by simp
    rw [hd, one_mul]
    refine Finset.prod_congr rfl (fun ζ _ => by simp)
  have hterm : ∀ η ∈ subspaceFinset V,
      (x + η)⁻¹ * (subspacePoly V).eval x = ∏ ζ ∈ (subspaceFinset V).erase η, (x + ζ) := by
    intro η hη
    have hxη : x + η ≠ 0 := fun h => hx ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
    unfold subspacePoly
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase (subspaceFinset V) _ hη]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← mul_assoc, inv_mul_cancel₀ hxη, one_mul]
  rw [eq_div_iff hLx, Finset.sum_mul]
  calc ∑ η ∈ subspaceFinset V, (x + η)⁻¹ * (subspacePoly V).eval x
      = ∑ η ∈ subspaceFinset V, ∏ ζ ∈ (subspaceFinset V).erase η, (x + ζ) :=
        Finset.sum_congr rfl hterm
    _ = subspaceCoeffs V 0 := by rw [← hprod_deriv, hderiv]

end SubspacePolynomial
end Char2Chowla.Part22a2
