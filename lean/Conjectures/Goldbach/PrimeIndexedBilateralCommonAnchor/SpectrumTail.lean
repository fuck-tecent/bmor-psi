import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumJoint
import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLocal

open Finset
namespace BilateralAnchor

/-- A normalized law of two coordinates. Only the first reference marginal
is needed, since the construction applies to each ordered pair. -/
def specFiniteModel {X : Type} (A : (X → ℝ) → ℝ) (J : (X → X → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (K : finiteKernel U V) (d : U → ℝ) (x : U → X) (y : V → X),
    K.Contracts (2/1000) ∧ (∀ u, 0 ≤ d u) ∧ (∑ u, d u) = 1 ∧
    (∀ S : Finset U, |(∑ u ∈ S, K.a u) - (∑ u ∈ S, d u)| ≤ ε) ∧
    (∀ f, A f = ∑ u, d u * f (x u)) ∧
    (∀ f, J f = ∑ u, ∑ v, K.a u * K.T u v * f (x u) (y v))

def specFor (a b : specForbidden) (i : Fin 3) : specForbidden := if i = 2 then b else a

noncomputable def specSingleAvg (a : specForbidden) (q : ℕ) [NeZero q] (f : ZMod q → ℝ) : ℝ :=
  (∑ r : ZMod q, specLocalProd (specSingle a) q r * f r) / (q:ℝ)

noncomputable def specDoubleAvg (a b : specForbidden) (q : ℕ) [NeZero q]
    (f : ZMod q → ZMod q → ℝ) : ℝ :=
  specFactorTest a b (fun _ => true) q f / specFactorMass a b (fun _ => true) q

noncomputable def specOrientedAvg (a b : specForbidden) (i j : Fin 3) (q : ℕ) [NeZero q]
    (f : ZMod q → ZMod q → ℝ) : ℝ :=
  specDoubleAvg a b q (fun r s => f (specRouteMod i r s) (specRouteMod j r s))

def specTailModel (a b : specForbidden) (i j : Fin 3) (q : ℕ) [NeZero q] : Prop :=
  specFiniteModel (specSingleAvg (specFor a b i) q) (specOrientedAvg a b i j q)
    (∑ p ∈ q.primeFactors, 12 / (p:ℝ)^2)

end BilateralAnchor

open Filter

namespace BilateralAnchor

/-- Specify the modulus by its value so that modular projections never need
to evaluate the factorial during type inference. -/
private theorem specLow_exists (k : ℕ) : ∃ n : ℕ, n = (Nat.factorial 10000) ^ (k+1) :=
  ⟨_,rfl⟩

noncomputable def specLow (k : ℕ) : ℕ := (specLow_exists k).choose

theorem specLow_eq (k : ℕ) : specLow k = (Nat.factorial 10000) ^ (k+1) :=
  (specLow_exists k).choose_spec

/-- The part of (k+1)! supported on primes above 10000, with full multiplicities. -/
noncomputable def specTailMod (k : ℕ) : ℕ :=
  ((Nat.factorial (k + 1)).factorization.filter (10000 < ·)).prod (· ^ ·)

noncomputable def specFine (k : ℕ) : ℕ := specLow k * specTailMod k

private theorem specTail_filter_le (k : ℕ) :
    (Nat.factorial (k + 1)).factorization.filter (10000 < ·) ≤
      (Nat.factorial (k + 1)).factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem specTail_factorization (k p : ℕ) :
    (specTailMod k).factorization p =
      if 10000 < p then (Nat.factorial (k + 1)).factorization p else 0 := by
  unfold specTailMod
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (specTail_filter_le k)]
  exact Finsupp.filter_apply _ _ _

theorem specTail_dvd_factorial (k : ℕ) : specTailMod k ∣ Nat.factorial (k + 1) :=
  Nat.prod_pow_dvd_of_le_factorization (specTail_filter_le k)

instance specLow_neZero (k : ℕ) : NeZero (specLow k) :=
  ⟨by rw [specLow_eq]; exact pow_ne_zero _ (Nat.factorial_ne_zero _)⟩

instance specTail_neZero (k : ℕ) : NeZero (specTailMod k) :=
  ⟨(Nat.pos_of_dvd_of_pos (specTail_dvd_factorial k) (Nat.factorial_pos _)).ne'⟩

instance specFine_neZero (k : ℕ) : NeZero (specFine k) :=
  ⟨mul_ne_zero (NeZero.ne (specLow k)) (NeZero.ne (specTailMod k))⟩

theorem specLow_dvd {i j : ℕ} (h : i ≤ j) : specLow i ∣ specLow j :=
  by rw [specLow_eq,specLow_eq]; exact pow_dvd_pow _ (Nat.succ_le_succ h)

theorem specTail_dvd {i j : ℕ} (h : i ≤ j) : specTailMod i ∣ specTailMod j := by
  apply (Nat.factorization_le_iff_dvd (NeZero.ne _) (NeZero.ne _)).mp
  intro p
  rw [specTail_factorization, specTail_factorization]
  split
  · exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (Nat.succ_le_succ h)) p
  · exact le_rfl

theorem specFine_dvd {i j : ℕ} (h : i ≤ j) : specFine i ∣ specFine j :=
  mul_dvd_mul (specLow_dvd h) (specTail_dvd h)

theorem specLow_prime {p : ℕ} (hp : p.Prime) (k : ℕ) : p ∣ specLow k ↔ p ≤ 10000 := by
  rw [specLow_eq]
  constructor
  · exact fun h => hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)
  · exact fun h => dvd_pow (hp.dvd_factorial.mpr h) (Nat.succ_ne_zero k)

theorem specTail_prime {p : ℕ} (hp : p.Prime) (k : ℕ) (h : p ∣ specTailMod k) :
    10000 < p := by
  have hp' := hp.factorization_pos_of_dvd (NeZero.ne _) h
  by_contra hn
  rw [specTail_factorization, ite_eq_right hn] at hp'
  exact (lt_irrefl _ hp')

theorem specLow_coprime (k l : ℕ) : Nat.Coprime (specLow k) (specTailMod l) := by
  by_contra h
  obtain ⟨p,hp,hk,hl⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact not_lt_of_ge ((specLow_prime hp k).mp hk) (specTail_prime hp l hl)

theorem specFine_dvd_of_le {q k : ℕ} [NeZero q] (h : q ≤ k + 1) : q ∣ specFine k := by
  apply (Nat.factorization_prime_le_iff_dvd (NeZero.ne _) (NeZero.ne _)).mp
  intro p hp
  rw [specFine, Nat.factorization_mul (NeZero.ne _) (NeZero.ne _), Finsupp.add_apply]
  by_cases hl : 10000 < p
  · apply le_add_left
    rw [specTail_factorization, ite_eq_left hl]
    exact (Nat.factorization_le_iff_dvd (NeZero.ne _) (Nat.factorial_ne_zero _)).mpr
      (Nat.dvd_factorial (NeZero.pos q) h) p
  · apply le_add_right
    have hp' := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _)
      (hp.dvd_factorial.mpr (le_of_not_gt hl))
    rw [specLow_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact (Nat.factorization_lt p (NeZero.ne q)).le.trans
      (h.trans (Nat.le_mul_of_pos_right _ hp'))

theorem specFine_eventually (q : ℕ) [NeZero q] : ∀ᶠ k : ℕ in atTop, q ∣ specFine k := by
  filter_upwards [eventually_ge_atTop q] with k hk
  exact specFine_dvd_of_le (hk.trans (Nat.le_succ k))

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- The independent product of two finite models, pushed forward by the same
map on the two coordinates. -/
theorem specFiniteModel.combine {X Y Z : Type}
    {A : (X → ℝ) → ℝ} {B : (Y → ℝ) → ℝ}
    {J : (X → X → ℝ) → ℝ} {L : (Y → Y → ℝ) → ℝ} {ε δ : ℝ}
    (h₁ : specFiniteModel A J ε) (h₂ : specFiniteModel B L δ) (r : X → Y → Z) :
    specFiniteModel (fun f => A (fun x => B (fun y => f (r x y))))
      (fun f => J (fun x x' => L (fun y y' => f (r x y) (r x' y')))) (ε + δ) := by
  obtain ⟨U, V, _, _, K, d, x, x', hK, hd, hs, ht, hA, hJ⟩ := h₁
  obtain ⟨W, T, _, _, M, e, y, y', hM, he, hu, hv, hB, hL⟩ := h₂
  refine ⟨U × W, V × T, inferInstance, inferInstance, K.prod M,
    fun p => d p.1 * e p.2, fun p => r (x p.1) (y p.2), fun p => r (x' p.1) (y' p.2),
    hK.prod hM, fun p => mul_nonneg (hd _) (he _), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hs, hu, one_mul]
  · exact tail_tv_prod K.a d M.a e ε δ hd hs M.a_nonneg M.a_sum ht hv
  · intro f
    simp only [hA, hB, Fintype.sum_prod_type, mul_sum, mul_assoc]
  · intro f
    simp only [hJ, hL, Fintype.sum_prod_type, finiteKernel.prod, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v _ =>
      sum_congr rfl fun t _ => by ring

/-- The uniform pair of independent coordinates has zero marginal error. -/
theorem specFiniteModel.uniform (X : Type) [Fintype X] [Nonempty X] :
    specFiniteModel (fun f : X → ℝ => (∑ x, f x) / (Fintype.card X : ℝ))
      (fun f => (∑ x, ∑ y, f x y) / (Fintype.card X : ℝ)^2) 0 := by
  let c := (Fintype.card X : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : ∑ _ : X, c = 1 := by
    simp [c, Fintype.card_ne_zero]
  let K : finiteKernel X X := {
    a := fun _ => c
    b := fun _ => c
    T := fun _ _ => c
    a_nonneg := fun _ => hc
    b_nonneg := fun _ => hc
    T_nonneg := fun _ _ => hc
    a_sum := hs
    b_sum := hs
    T_sum := fun _ => hs
    marginal := fun _ => by rw [← sum_mul, hs, one_mul] }
  refine ⟨X, X, inferInstance, inferInstance, K, fun _ => c, id, id, ?_,
    fun _ => hc, hs, ?_, ?_, ?_⟩
  · intro f hf
    have hzero (x : X) : K.op f x = 0 := hf
    simp only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => mul_nonneg hc (sq_nonneg _))
  · intro S
    simp [K]
  · intro f
    simp only [id, ← mul_sum, c, div_eq_inv_mul]
  · intro f
    simp only [K, id, ← mul_sum, c, div_eq_inv_mul, ← mul_inv, sq]

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {X : Type}

noncomputable def specMark (S : Set X) (x : X) : ℝ := S.indicator (fun _ => 1) x

namespace specFiniteModel

variable {A : (X → ℝ) → ℝ} {J : (X → X → ℝ) → ℝ} {ε : ℝ}

theorem single_le (h : specFiniteModel A J ε) (f g : X → ℝ)
    (hfg : ∀ x, f x ≤ g x) : A f ≤ A g := by
  obtain ⟨U, V, _, _, K, d, x, y, _, hd, _, _, hA, _⟩ := h
  rw [hA, hA]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hfg _) (hd u)

theorem single_const (h : specFiniteModel A J ε) (c : ℝ) : A (fun _ => c) = c := by
  obtain ⟨U, V, _, _, K, d, x, y, _, _, hs, _, hA, _⟩ := h
  rw [hA, ← sum_mul, hs, one_mul]

theorem single (h : specFiniteModel A J ε) : A (fun _ => 1) = 1 :=
  h.single_const 1

theorem mass (h : specFiniteModel A J ε) : J (fun _ _ => 1) = 1 := by
  obtain ⟨U, V, _, _, K, d, x, y, _, _, _, _, _, hJ⟩ := h
  simp only [hJ, mul_one, ← mul_sum, K.T_sum, K.a_sum]

open scoped Classical in
private theorem mark_sum {U : Type} [Fintype U] (d : U → ℝ) (x : U → X) (S : Set X) :
    ∑ u, d u * specMark S (x u) = ∑ u ∈ univ.filter (fun u => x u ∈ S), d u := by
  rw [sum_filter]
  exact sum_congr rfl fun u _ => by
    by_cases hu : x u ∈ S <;> simp [specMark, hu]

theorem close (h : specFiniteModel A J ε) (S : Set X) :
    |J (fun x _ => specMark S x) - A (specMark S)| ≤ ε := by
  classical
  obtain ⟨U, V, _, _, K, d, x, y, _, _, _, ht, hA, hJ⟩ := h
  simp only [hJ, hA, ← sum_mul, ← mul_sum, K.T_sum, mul_one, mark_sum]
  exact ht _

theorem mix (h : specFiniteModel A J ε) (S T : Set X) :
    J (fun x y => specMark S x * specMark T y) ≤
      J (fun x _ => specMark S x) * J (fun _ y => specMark T y) + 2/1000 := by
  classical
  obtain ⟨U, V, _, _, K, d, x, y, hk, _, _, _, _, hJ⟩ := h
  let F := univ.filter fun u => x u ∈ S
  let G := univ.filter fun v => y v ∈ T
  have h₁ : J (fun x _ => specMark S x) = ∑ u ∈ F, K.a u := by
    simp only [hJ, ← sum_mul, ← mul_sum, K.T_sum, mul_one, mark_sum, F]
  have h₂ : J (fun _ y => specMark T y) = ∑ v ∈ G, K.b v := by
    rw [hJ, sum_comm]
    simp only [← sum_mul, K.marginal, mark_sum, G]
  have h₃ : J (fun x y => specMark S x * specMark T y) =
      ∑ u ∈ F, K.a u * ∑ v ∈ G, K.T u v := by
    rw [hJ]
    calc
      _ = ∑ u, (K.a u * (∑ v, K.T u v * specMark T (y v))) * specMark S (x u) := by
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = _ := by simp only [mark_sum, F, G]
  rw [h₁, h₂, h₃]
  have hb := tail_events K.a K.b K.T (2/1000) K.a_nonneg K.b_nonneg K.a_sum K.b_sum
    K.T_sum (by norm_num) hk F G
  linarith only [(abs_le.mp hb).2]

end specFiniteModel

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {q Q : ℕ} [NeZero q] [NeZero Q]

noncomputable def specJoin (h : Nat.Coprime q Q) (x : ZMod q) (y : ZMod Q) :
    ZMod (q * Q) := (ZMod.chineseRemainder h).symm (x,y)

private theorem spec_crt_proj (h : Nat.Coprime q Q) (z : ZMod (q * Q)) :
    ZMod.chineseRemainder h z =
      (ZMod.castHom (dvd_mul_right q Q) (ZMod q) z,
       ZMod.castHom (dvd_mul_left Q q) (ZMod Q) z) := by
  rw [← ZMod.natCast_zmod_val z]
  simp only [map_natCast]
  rfl

theorem specJoin_left (h : Nat.Coprime q Q) (x : ZMod q) (y : ZMod Q) :
    ZMod.castHom (dvd_mul_right q Q) (ZMod q) (specJoin h x y) = x := by
  have he := spec_crt_proj h (specJoin h x y)
  rw [specJoin, RingEquiv.apply_symm_apply] at he
  exact congrArg Prod.fst he.symm

theorem specJoin_right (h : Nat.Coprime q Q) (x : ZMod q) (y : ZMod Q) :
    ZMod.castHom (dvd_mul_left Q q) (ZMod Q) (specJoin h x y) = y := by
  have he := spec_crt_proj h (specJoin h x y)
  rw [specJoin, RingEquiv.apply_symm_apply] at he
  exact congrArg Prod.snd he.symm

theorem specRouteMod_join (i : Fin 3) (h : Nat.Coprime q Q)
    (r s : ZMod q) (u v : ZMod Q) :
    specRouteMod i (specJoin h r u) (specJoin h s v) =
      specJoin h (specRouteMod i r s) (specRouteMod i u v) := by
  apply (ZMod.chineseRemainder h).injective
  simp only [spec_crt_proj, specRouteMod, map_add, map_mul, specSlope_cast,
    specJoin_left, specJoin_right]
  rfl

theorem specLocalProd_join (F : ∀ p : ℕ, ZMod p → ℝ)
    (h : Nat.Coprime q Q) (x : ZMod q) (y : ZMod Q) :
    specLocalProd F (q * Q) (specJoin h x y) =
      specLocalProd F q x * specLocalProd F Q y := by
  have he (z : ZMod (q * Q)) :
      specLocalProd F (q * Q) z =
        specLocalProd F q (ZMod.castHom (dvd_mul_right q Q) (ZMod q) z) *
        specLocalProd F Q (ZMod.castHom (dvd_mul_left Q q) (ZMod Q) z) := by
    rw [← ZMod.natCast_zmod_val z]
    simp only [map_natCast, specLocalProd_natCast, h.primeFactors_mul,
      prod_union h.disjoint_primeFactors]
  rw [he, specJoin_left, specJoin_right]

theorem specLocalPair_join (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ)
    (h : Nat.Coprime q Q) (r s : ZMod q) (u v : ZMod Q) :
    specLocalPair F (q * Q) (specJoin h r u) (specJoin h s v) =
      specLocalPair F q r s * specLocalPair F Q u v := by
  have he (x y : ZMod (q * Q)) :
      specLocalPair F (q * Q) x y =
        specLocalPair F q (ZMod.castHom (dvd_mul_right q Q) (ZMod q) x)
          (ZMod.castHom (dvd_mul_right q Q) (ZMod q) y) *
        specLocalPair F Q (ZMod.castHom (dvd_mul_left Q q) (ZMod Q) x)
          (ZMod.castHom (dvd_mul_left Q q) (ZMod Q) y) := by
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
    simp only [map_natCast, specLocalPair_natCast, h.primeFactors_mul,
      prod_union h.disjoint_primeFactors]
  simp only [he, specJoin_left, specJoin_right]

omit [NeZero q] [NeZero Q] in
theorem specFactorMass_crt (a b : specForbidden) (c : ℕ → Bool) (h : Nat.Coprime q Q) :
    specFactorMass a b c (q * Q) = specFactorMass a b c q * specFactorMass a b c Q := by
  unfold specFactorMass
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors]

theorem spec_crt_sum (h : Nat.Coprime q Q) (f : ZMod (q * Q) → ℝ) :
    (∑ z, f z) = ∑ x : ZMod q, ∑ y : ZMod Q, f (specJoin h x y) := by
  rw [← (ZMod.chineseRemainder h).symm.toEquiv.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem spec_crt_pair_sum (h : Nat.Coprime q Q) (f : ZMod (q * Q) → ZMod (q * Q) → ℝ) :
    (∑ x, ∑ y, f x y) =
      ∑ r : ZMod q, ∑ s : ZMod q, ∑ u : ZMod Q, ∑ v : ZMod Q, f (specJoin h r u) (specJoin h s v) := by
  rw [spec_crt_sum h (fun x => ∑ y, f x y)]
  simp_rw [spec_crt_sum h (f _)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem specSingleAvg_crt (a : specForbidden) (h : Nat.Coprime q Q) (f : ZMod (q * Q) → ℝ) :
    specSingleAvg a (q * Q) f =
      specSingleAvg a q (fun x => specSingleAvg a Q (fun y => f (specJoin h x y))) := by
  unfold specSingleAvg
  rw [spec_crt_sum h, Nat.cast_mul]
  simp only [specLocalProd_join, ← mul_div_assoc, ← sum_div, mul_sum, mul_assoc, div_div]
  rw [mul_comm (q : ℝ) (Q : ℝ)]

theorem specDoubleAvg_crt (a b : specForbidden) (h : Nat.Coprime q Q)
    (f : ZMod (q * Q) → ZMod (q * Q) → ℝ) :
    specDoubleAvg a b (q * Q) f =
      specDoubleAvg a b q (fun r s => specDoubleAvg a b Q
        (fun u v => f (specJoin h r u) (specJoin h s v))) := by
  unfold specDoubleAvg specFactorTest
  rw [spec_crt_pair_sum h, Nat.cast_mul, specFactorMass_crt a b _ h]
  simp only [specLocalPair_join, ← mul_div_assoc, ← sum_div, mul_sum, mul_assoc, div_div]
  congr 1
  ring

theorem specOrientedAvg_crt (a b : specForbidden) (i j : Fin 3) (h : Nat.Coprime q Q)
    (f : ZMod (q * Q) → ZMod (q * Q) → ℝ) :
    specOrientedAvg a b i j (q * Q) f =
      specOrientedAvg a b i j q (fun r s => specOrientedAvg a b i j Q
        (fun u v => f (specJoin h r u) (specJoin h s v))) := by
  unfold specOrientedAvg
  rw [specDoubleAvg_crt a b h]
  simp only [specRouteMod_join]

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specTailModel.mul {a b : specForbidden} {i j : Fin 3}
    {q Q : ℕ} [NeZero q] [NeZero Q] (h : Nat.Coprime q Q)
    (hq : specTailModel a b i j q) (hQ : specTailModel a b i j Q) :
    specTailModel a b i j (q * Q) := by
  unfold specTailModel
  rw [funext (specSingleAvg_crt (specFor a b i) h), funext (specOrientedAvg_crt a b i j h),
    h.primeFactors_mul, sum_union h.disjoint_primeFactors]
  exact specFiniteModel.combine hq hQ (specJoin h)

theorem specTailModel.one (a b : specForbidden) (i j : Fin 3) : specTailModel a b i j 1 := by
  have he (f : ZMod 1 → ℝ) : specSingleAvg (specFor a b i) 1 f =
      (∑ x, f x) / (Fintype.card (ZMod 1) : ℝ) := by
    have h0 (x : ZMod 1) : specLocalProd (specSingle (specFor a b i)) 1 x = 1 := by
      rw [← ZMod.natCast_zmod_val x, specLocalProd_natCast, Nat.primeFactors_one, prod_empty]
    simp only [specSingleAvg, h0, one_mul, ZMod.card]
  have ht (f : ZMod 1 → ZMod 1 → ℝ) : specOrientedAvg a b i j 1 f =
      (∑ x, ∑ y, f x y) / (Fintype.card (ZMod 1) : ℝ)^2 := by
    have hi (x y : ZMod 1) : specRouteMod i x y = x := Subsingleton.elim _ _
    have hj (x y : ZMod 1) : specRouteMod j x y = y := Subsingleton.elim _ _
    have h0 (x y : ZMod 1) : specLocalPair (specJointWeight a b (fun _ => true)) 1 x y = 1 := by
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, specLocalPair_natCast,
        Nat.primeFactors_one, prod_empty]
    simp only [specOrientedAvg, specDoubleAvg, specFactorTest, specFactorMass, h0,
      Nat.primeFactors_one, prod_empty, one_mul, div_one, hi, hj, ZMod.card]
  unfold specTailModel
  rw [funext he, funext ht, Nat.primeFactors_one, sum_empty]
  exact specFiniteModel.uniform (ZMod 1)

def specRad (Q : ℕ) : ℕ := ∏ p ∈ Q.primeFactors, p

theorem specRad_dvd (Q : ℕ) : specRad Q ∣ Q := Nat.prod_primeFactors_dvd Q

instance specRad_neZero (Q : ℕ) [NeZero Q] : NeZero (specRad Q) :=
  ⟨(Nat.pos_of_dvd_of_pos (specRad_dvd Q) (NeZero.pos Q)).ne'⟩

theorem specRad_primes (Q : ℕ) : (specRad Q).primeFactors = Q.primeFactors :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors hp

theorem specTailModel.radical {a b : specForbidden} {i j : Fin 3} (Q : ℕ) [NeZero Q]
    (hp : ∀ (p : ℕ) [Fact p.Prime], p ∣ Q → specTailModel a b i j p) :
    specTailModel a b i j (specRad Q) := by
  suffices h : ∀ S ⊆ Q.primeFactors, ∀ (R : ℕ) [NeZero R],
      R = ∏ p ∈ S, p → specTailModel a b i j R from h _ (Subset.refl _) _ rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _ R _ he
      rw [prod_empty] at he
      subst R
      exact specTailModel.one a b i j
  | @insert p S hps ih =>
      intro hS R _ he
      have hpQ := hS (mem_insert_self p S)
      have hP := Nat.prime_of_mem_primeFactors hpQ
      have hs : S ⊆ Q.primeFactors := fun _ ht => hS (mem_insert_of_mem ht)
      let : Fact p.Prime := ⟨hP⟩
      let : NeZero (∏ r ∈ S, r) :=
        ⟨prod_ne_zero_iff.mpr fun _ hr => (Nat.prime_of_mem_primeFactors (hs hr)).ne_zero⟩
      have hc : Nat.Coprime p (∏ r ∈ S, r) := by
        refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
        exact (Nat.coprime_primes hP (Nat.prime_of_mem_primeFactors (hs hr))).mpr
          (fun h => hps (h.symm ▸ hr))
      rw [prod_insert hps] at he
      subst R
      exact specTailModel.mul hc (hp p (Nat.dvd_of_mem_primeFactors hpQ)) (ih hs _ rfl)

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem spec_drop_forbidden {X : Type} [Fintype X] [DecidableEq X]
    (x : X) (f : X → ℝ) (hf : f x = 0) :
    (∑ u, f u) = ∑ u : {u : X // u ≠ x}, f u.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => u ≠ x) f, add_eq_left]
  exact sum_eq_zero fun u _ => (congrArg f (not_ne_iff.mp u.property)).trans hf

variable {p : ℕ} [Fact p.Prime]

private theorem spec_single_prime (a : specForbidden) (f : ZMod p → ℝ) :
    specSingleAvg a p f =
      ∑ u : {u : ZMod p // u ≠ a p}, (1 / (p - 1 : ℝ)) * f u.val := by
  have he (u : ZMod p) : specLocalProd (specSingle a) p u = specUnit (a p) u := by
    rw [← ZMod.natCast_zmod_val u, specLocalProd_natCast, (Fact.out : p.Prime).primeFactors,
      prod_singleton]
    rfl
  rw [specSingleAvg]
  simp_rw [he]
  rw [spec_drop_forbidden (a p) _ (by simp [specUnit]), sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [specUnit, ite_eq_right u.property]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

private theorem spec_pair_prime (a b : specForbidden) (r s : ZMod p) :
    specLocalPair (specJointWeight a b (fun _ => true)) p r s =
      specLocalTriple (a p) (b p) true r s := by
  rw [← ZMod.natCast_zmod_val r, ← ZMod.natCast_zmod_val s, specLocalPair_natCast,
    (Fact.out : p.Prime).primeFactors, prod_singleton]
  rfl

private theorem spec_slope_ne (hp : 3 < p) {i j : Fin 3} (h : i ≠ j) :
    (specSlope i : ZMod p) ≠ specSlope j := by
  obtain ⟨h₀,h₁,h₂⟩ := affine_six_distinct p hp
  fin_cases i <;> fin_cases j <;>
    simp [specSlope, h₀, h₁, h₂, h₀.symm, h₁.symm, h₂.symm] at h ⊢

private theorem spec_routes_allowed (a b : specForbidden) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r s : ZMod p) :
    specAllows (a p) (b p) r s ↔
      specRouteMod i r s ≠ specFor a b i p ∧ specRouteMod j r s ≠ specFor a b j p ∧
      specRouteMod k r s ≠ specFor a b k p := by
  have hall : specAllows (a p) (b p) r s ↔
      ∀ t : Fin 3, specRouteMod t r s ≠ specFor a b t p := by
    simp [specAllows, Fin.forall_fin_succ, specRouteMod, specSlope, specFor, sub_eq_add_neg]
  rw [hall]
  refine ⟨fun h => ⟨h i, h j, h k⟩, ?_⟩
  rintro ⟨hi,hj,hk⟩ t
  rcases (show t = i ∨ t = j ∨ t = k by omega) with rfl | rfl | rfl <;> assumption

private theorem spec_triple_indicator (a b r s : ZMod p) :
    specLocalTriple a b true r s = if specAllows a b r s ∧ s ≠ 0 then
        ((p:ℝ)/(p-1:ℝ))^4 else 0 := by
  by_cases h₀ : r - 6*s = a
  · simp [specLocalTriple, specUnit, specAllows, h₀]
  by_cases h₁ : r + 6*s = a
  · simp [specLocalTriple, specUnit, specAllows, h₁]
  by_cases h₂ : r = b
  · simp [specLocalTriple, specUnit, specAllows, h₂]
  by_cases h₃ : s = 0
  · simp [specLocalTriple, specUnit, specAllows, h₃]
  · simp [specLocalTriple, specUnit, specAllows, h₀, h₁, h₂, h₃, pow_succ]

private theorem spec_affine_sum (P Q : ZMod p) (hPQ : P ≠ Q) (g : ZMod p → ZMod p → ℝ) :
    (∑ u, ∑ v, g u v) = ∑ r, ∑ s, g (r + P * s) (r + Q * s) := by
  let e := Equiv.ofBijective (affinePair P Q) (affinePair_bijective P Q hPQ)
  have he := e.sum_comp (fun w => g w.1 w.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  exact he.symm

/-- Extend the kernel density by zero at the two forbidden residues. After
the affine change of variables its support is the support of the local
triple. Testing the resulting identity at the constant one fixes the scale. -/
private theorem spec_tail_oriented (a b : specForbidden) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hPQ : (specSlope i : ZMod p) ≠ specSlope j)
    (hPR : (specSlope i : ZMod p) ≠ specSlope k)
    (hQR : (specSlope j : ZMod p) ≠ specSlope k)
    (K : finiteKernel {u : ZMod p // u ≠ specFor a b i p} {v : ZMod p // v ≠ specFor a b j p})
    (D : ℝ) (hK : ∀ u v, K.a u * K.T u v =
      if tailPrimeEdge (specSlope i) (specSlope j) (specSlope k)
        (specFor a b i p) (specFor a b j p) (specFor a b k p) hPR hQR u v then D else 0) :
    ∀ f, specOrientedAvg a b i j p f =
      ∑ u, ∑ v, K.a u * K.T u v * f u.val v.val := by
  let M := affineForbidden (specSlope i) (specSlope j) (specSlope k) (specFor a b k p) hPR hQR
  let W (u v : ZMod p) : ℝ :=
    if u ≠ specFor a b i p ∧ v ≠ specFor a b j p ∧ v ≠ u ∧ v ≠ M u then D else 0
  let C := ((p:ℝ)/(p-1:ℝ))^4
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hp
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hC : C ≠ 0 := by unfold C; positivity
  have hw (r s : ZMod p) :
      W (specRouteMod i r s) (specRouteMod j r s) =
        (D / C) * specLocalTriple (a p) (b p) true r s := by
    have he :
        (specRouteMod i r s ≠ specFor a b i p ∧ specRouteMod j r s ≠ specFor a b j p ∧
          specRouteMod j r s ≠ specRouteMod i r s ∧ specRouteMod j r s ≠ M (specRouteMod i r s)) ↔
        specAllows (a p) (b p) r s ∧ s ≠ 0 := by
      rw [spec_routes_allowed a b i j k hij hik hjk]
      unfold specRouteMod M
      rw [← affineForbidden_iff _ _ _ _ hPQ hPR hQR]
      exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.2⟩,h.2.2.1⟩,
        fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩⟩
    unfold W
    rw [spec_triple_indicator]
    simp only [he]
    split
    · exact (div_mul_cancel₀ D hC).symm
    · exact (mul_zero _).symm
  have hsum (f : ZMod p → ZMod p → ℝ) :
      (∑ u, ∑ v, K.a u * K.T u v * f u.val v.val) =
        ∑ u, ∑ v, W u v * f u v := by
    symm
    rw [spec_drop_forbidden (specFor a b i p) _ (by simp [W])]
    refine sum_congr rfl fun u _ => ?_
    rw [spec_drop_forbidden (specFor a b j p) _ (by simp [W])]
    refine sum_congr rfl fun v _ => ?_
    rw [hK]
    unfold W
    split
    · rename_i h
      rw [ite_eq_left (show tailPrimeEdge _ _ _ _ _ _ hPR hQR u v from h.2.2)]
    · rename_i h
      rw [ite_eq_right (show ¬ tailPrimeEdge _ _ _ _ _ (specFor a b k p) hPR hQR u v
        from fun huv => h ⟨u.property, v.property, huv⟩)]
  let L := D / C * (p : ℝ)^2
  have ht (f : ZMod p → ZMod p → ℝ) :
      (∑ u, ∑ v, K.a u * K.T u v * f u.val v.val) =
        L * specFactorTest a b (fun _ => true) p
          (fun r s => f (specRouteMod i r s) (specRouteMod j r s)) := by
    rw [hsum, spec_affine_sum _ _ hPQ, specFactorTest]
    unfold L
    rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hp0.ne'), mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [spec_pair_prime, ← mul_assoc, ← hw]
    rfl
  have hunit : L * specFactorMass a b (fun _ => true) p = 1 := by
    have h := ht (fun _ _ => 1)
    simp only [mul_one, ← mul_sum, K.T_sum, K.a_sum, specFactorTest, spec_pair_average_prod] at h
    exact h.symm
  intro f
  rw [ht, specOrientedAvg, specDoubleAvg, div_eq_mul_inv, mul_comm,
    eq_inv_of_mul_eq_one_left hunit]

theorem specTailModel.prime (a b : specForbidden) (i j : Fin 3) (hij : i ≠ j)
    (p : ℕ) [Fact p.Prime] (hp : 10000 < p) : specTailModel a b i j p := by
  obtain ⟨k, hik, hjk⟩ :=
    (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k) i j hij
  have h3 : 3 < p := by omega
  have hPQ := spec_slope_ne h3 hij
  have hPR := spec_slope_ne h3 hik
  have hQR := spec_slope_ne h3 hjk
  obtain ⟨K, hc, ha, _, hK⟩ := tail_prime p hp (specSlope i) (specSlope j) (specSlope k)
    (specFor a b i p) (specFor a b j p) (specFor a b k p) hPQ hPR hQR
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨{u : ZMod p // u ≠ specFor a b i p}, {v : ZMod p // v ≠ specFor a b j p},
    inferInstance, inferInstance, K, (fun _ => 1 / (p-1:ℝ)), Subtype.val, Subtype.val,
    hc, (fun _ => by positivity), ?_, ?_, spec_single_prime (specFor a b i),
    spec_tail_oriented a b i j k hij hik hjk hPQ hPR hQR K _ hK⟩
  · rw [sum_const, nsmul_eq_mul, card_univ, edge_card _ p (ZMod.card p),
      Nat.cast_sub (by omega), Nat.cast_one, mul_one_div, div_self hp1.ne']
  · intro S
    rw [sum_const, nsmul_eq_mul, mul_one_div, (Fact.out : p.Prime).primeFactors, sum_singleton]
    exact ha S

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {q Q : ℕ} [NeZero q] [NeZero Q]

def specNoise (x : ZMod q) (u : ZMod Q) : ZMod Q := (x.val : ZMod Q) + (q:ZMod Q)*u

omit [NeZero q] in
theorem specNoise_start (h : q ∣ Q) (x : ZMod Q) :
    ∃ u : ZMod Q, x = specNoise (ZMod.castHom h (ZMod q) x) u := by
  refine ⟨(↑(x.val / q) : ZMod Q),?_⟩
  have he : (ZMod.castHom h (ZMod q) x).val = x.val % q := by
    rw [ZMod.castHom_apply,← ZMod.natCast_val,ZMod.val_natCast]
  rw [specNoise,he,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

omit [NeZero q] in
theorem specNoise_sum (h : q ∣ Q) (x : ZMod Q) (f : ZMod Q → ℝ) :
    (∑ u, f (x + (q:ZMod Q)*u)) =
      ∑ u, f (specNoise (ZMod.castHom h (ZMod q) x) u) := by
  obtain ⟨v,hv⟩ := specNoise_start h x
  have he (u : ZMod Q) :
      x + (q:ZMod Q)*u = specNoise (ZMod.castHom h (ZMod q) x) (v+u) := by
    rw [specNoise,mul_add,← add_assoc]
    exact congrArg (· + (q:ZMod Q)*u) hv
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addLeft v) (fun u => f (specNoise (ZMod.castHom h (ZMod q) x) u))

omit [NeZero q] [NeZero Q] in
theorem specNoise_cast (h : q ∣ Q) (x u : ZMod Q) :
    ZMod.castHom h (ZMod q) (x + (q:ZMod Q)*u) = ZMod.castHom h (ZMod q) x := by
  rw [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero]

theorem specNoise_local (h : q ∣ Q) (hs : q.primeFactors = Q.primeFactors)
    (a : specForbidden) (x : ZMod Q) :
    specLocalProd (specSingle a) Q x =
      specLocalProd (specSingle a) q (ZMod.castHom h (ZMod q) x) := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,specLocalProd_natCast,specLocalProd_natCast,hs]

theorem specNoise_pair (h : q ∣ Q) (hs : q.primeFactors = Q.primeFactors)
    (F : ∀ p : ℕ, ZMod p → ZMod p → ℝ) (x y : ZMod Q) :
    specLocalPair F Q x y =
      specLocalPair F q (ZMod.castHom h (ZMod q) x) (ZMod.castHom h (ZMod q) y) := by
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,map_natCast,map_natCast,
    specLocalPair_natCast,specLocalPair_natCast,hs]

omit [NeZero Q] in
theorem specNoise_solve (i j : Fin 3) (hij : i ≠ j)
    (h₂ : ¬ 2 ∣ Q) (h₃ : ¬ 3 ∣ Q) (u v : ZMod Q) :
    ∃ r s, specRouteMod i r s = u ∧ specRouteMod j r s = v := by
  have h2 : IsUnit (2:ZMod Q) := by
    simpa using (ZMod.isUnit_prime_iff_not_dvd (n := Q) Nat.prime_two).mpr h₂
  have h3 : IsUnit (3:ZMod Q) := by
    simpa using (ZMod.isUnit_prime_iff_not_dvd (n := Q) Nat.prime_three).mpr h₃
  have h6 : IsUnit (6:ZMod Q) := by convert h2.mul h3 using 1; norm_num
  have h12 : IsUnit (12:ZMod Q) := by convert h2.mul h6 using 1; norm_num
  have hu : IsUnit ((specSlope j : ZMod Q) - specSlope i) := by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      simp [specSlope]
      first | exact h6
            | convert h12 using 1; ring1
            | convert h12.neg using 1; ring1
  let s := (↑hu.unit⁻¹ : ZMod Q) * (v-u)
  have hs : (specSlope j - specSlope i) * s = v-u := by
    unfold s
    rw [← mul_assoc,show (specSlope j - specSlope i : ZMod Q) * ↑hu.unit⁻¹ = 1 from
      hu.unit.val_inv,one_mul]
  refine ⟨u - specSlope i*s,s, sub_add_cancel _ _, ?_⟩
  unfold specRouteMod
  linear_combination hs

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {q Q : ℕ} [NeZero q] [NeZero Q]

theorem specSingleAvg_lift (a : specForbidden) (h : q ∣ Q)
    (hs : q.primeFactors = Q.primeFactors) (f : ZMod Q → ℝ) :
    specSingleAvg a Q f =
      specSingleAvg a q (fun x => (∑ u : ZMod Q, f (specNoise x u))/(Q:ℝ)) := by
  let w := specLocalProd (specSingle a) q
  let π := ZMod.castHom h (ZMod q)
  have he (u : ZMod Q) :
      (∑ r : ZMod Q, w (π r) * f (r + (q:ZMod Q)*u)) = ∑ r : ZMod Q, w (π r) * f r := by
    simpa only [Equiv.coe_addRight,π,specNoise_cast] using
      Equiv.sum_comp (Equiv.addRight ((q:ZMod Q)*u)) (fun r => w (π r) * f r)
  unfold specSingleAvg
  rw [← spec_average_cast h (fun x => w x * ((∑ u : ZMod Q, f (specNoise x u))/(Q:ℝ)))]
  simp_rw [specNoise_local h hs,← specNoise_sum h,← mul_div_assoc,mul_sum]
  rw [← Finset.sum_div,sum_comm]
  have hQ : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  unfold π w at he
  unfold w
  simp_rw [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel_left₀ _ hQ]

omit [NeZero q] in
theorem specOriented_shift (i j : Fin 3) (hij : i ≠ j)
    (h₂ : ¬ 2 ∣ Q) (h₃ : ¬ 3 ∣ Q) (h : q ∣ Q)
    (w : ZMod q → ZMod q → ℝ) (f : ZMod Q → ZMod Q → ℝ) (u v : ZMod Q) :
    let π := ZMod.castHom h (ZMod q)
    (∑ r : ZMod Q, ∑ s : ZMod Q, w (π r) (π s) *
      f (specRouteMod i r s + (q:ZMod Q)*u) (specRouteMod j r s + (q:ZMod Q)*v)) =
    ∑ r : ZMod Q, ∑ s : ZMod Q, w (π r) (π s) * f (specRouteMod i r s) (specRouteMod j r s) := by
  dsimp only
  obtain ⟨t,z,rfl,rfl⟩ := specNoise_solve i j hij h₂ h₃ u v
  have hg (k : Fin 3) (r s : ZMod Q) :
      specRouteMod k r s + (q:ZMod Q) * specRouteMod k t z =
        specRouteMod k (r+(q:ZMod Q)*t) (s+(q:ZMod Q)*z) := by unfold specRouteMod; ring
  let π := ZMod.castHom h (ZMod q)
  let F (p : ZMod Q × ZMod Q) :=
    w (π p.1) (π p.2) * f (specRouteMod i p.1 p.2) (specRouteMod j p.1 p.2)
  simp_rw [hg]
  simpa only [Fintype.sum_prod_type,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,F,π,
    specNoise_cast] using Equiv.sum_comp (Equiv.addRight ((q:ZMod Q)*t,(q:ZMod Q)*z)) F

end BilateralAnchor

open Finset
namespace BilateralAnchor

private theorem spec_noise_swap {X : Type} [Fintype X] (F : X → X → X → X → ℝ) :
    (∑ r, ∑ s, ∑ u, ∑ v, F r s u v) = ∑ u, ∑ v, ∑ r, ∑ s, F r s u v := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (X × X))) (t := (univ : Finset (X × X)))
      (f := fun p z => F p.1 p.2 z.1 z.2))

variable {q Q : ℕ} [NeZero q] [NeZero Q]

omit [NeZero q] [NeZero Q] in
theorem specNoise_route (h : q ∣ Q) (i : Fin 3) (r s : ZMod Q) :
    specRouteMod i (ZMod.castHom h (ZMod q) r) (ZMod.castHom h (ZMod q) s) =
      ZMod.castHom h (ZMod q) (specRouteMod i r s) := by
  rw [specRouteMod,specRouteMod,map_add,map_mul,specSlope_cast]

omit [NeZero q] in
theorem specNoise_double (h : q ∣ Q) (x y : ZMod Q) (f : ZMod Q → ZMod Q → ℝ) :
    (∑ u, ∑ v, f (specNoise (ZMod.castHom h (ZMod q) x) (u : ZMod Q))
      (specNoise (ZMod.castHom h (ZMod q) y) (v : ZMod Q))) =
      ∑ u, ∑ v, f (x + (q:ZMod Q)*u) (y + (q:ZMod Q)*v) := by
  simp_rw [specNoise_sum h y]
  exact (specNoise_sum h x (fun z => ∑ v, f z
    (specNoise (ZMod.castHom h (ZMod q) y) (v : ZMod Q)))).symm

theorem specNoise_oriented (i j : Fin 3) (hij : i ≠ j)
    (h₂ : ¬ 2 ∣ Q) (h₃ : ¬ 3 ∣ Q) (h : q ∣ Q)
    (w : ZMod q → ZMod q → ℝ) (f : ZMod Q → ZMod Q → ℝ) :
    let π := ZMod.castHom h (ZMod q)
    (∑ r : ZMod Q, ∑ s : ZMod Q, w (π r) (π s) *
      f (specRouteMod i r s) (specRouteMod j r s)) / (Q:ℝ)^2 =
    (∑ r : ZMod q, ∑ s : ZMod q, w r s *
      ((∑ u : ZMod Q, ∑ v : ZMod Q,
        f (specNoise (specRouteMod i r s) u) (specNoise (specRouteMod j r s) v))/(Q:ℝ)^2))
      / (q:ℝ)^2 := by
  dsimp only
  rw [← spec_pair_average_cast h (fun r s => w r s *
    ((∑ u : ZMod Q, ∑ v : ZMod Q, f (specNoise (specRouteMod i r s) u)
      (specNoise (specRouteMod j r s) v))/(Q:ℝ)^2))]
  simp_rw [specNoise_route h,specNoise_double h,← mul_div_assoc,mul_sum]
  simp_rw [← Finset.sum_div]
  rw [spec_noise_swap]
  have hQ : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  simp_rw [specOriented_shift i j hij h₂ h₃ h w f,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp

theorem specOrientedAvg_lift (a b : specForbidden) (i j : Fin 3) (hij : i ≠ j)
    (h₂ : ¬ 2 ∣ Q) (h₃ : ¬ 3 ∣ Q) (h : q ∣ Q)
    (hs : q.primeFactors = Q.primeFactors) (f : ZMod Q → ZMod Q → ℝ) :
    specOrientedAvg a b i j Q f = specOrientedAvg a b i j q (fun x y =>
      (∑ u : ZMod Q, ∑ v : ZMod Q, f (specNoise x u) (specNoise y v))/(Q:ℝ)^2) := by
  unfold specOrientedAvg specDoubleAvg specFactorTest specFactorMass
  simp_rw [specNoise_pair h hs,hs]
  exact congrArg (· / _) (specNoise_oriented i j hij h₂ h₃ h _ f)

theorem specTailModel.lift {a b : specForbidden} {i j : Fin 3}
    (hq : specTailModel a b i j q) (hij : i ≠ j)
    (h₂ : ¬ 2 ∣ Q) (h₃ : ¬ 3 ∣ Q) (h : q ∣ Q) (hs : q.primeFactors = Q.primeFactors) :
    specTailModel a b i j Q := by
  have ht := specFiniteModel.combine hq (specFiniteModel.uniform (ZMod Q)) specNoise
  unfold specTailModel
  rw [show specSingleAvg (specFor a b i) Q = _ from funext (specSingleAvg_lift _ h hs),
    show specOrientedAvg a b i j Q = _ from funext (specOrientedAvg_lift a b i j hij h₂ h₃ h hs)]
  simpa only [ZMod.card, add_zero, hs] using ht

end BilateralAnchor

open Finset
namespace BilateralAnchor

theorem spec_tail_model (a b : specForbidden) (i j : Fin 3) (hij : i ≠ j) (k : ℕ) :
    specFiniteModel (specSingleAvg (specFor a b i) (specTailMod k))
      (specOrientedAvg a b i j (specTailMod k)) (2/1000) := by
  have h₂ : ¬ 2 ∣ specTailMod k := fun h => (by decide : ¬ 10000 < 2)
    (specTail_prime Nat.prime_two k h)
  have h₃ : ¬ 3 ∣ specTailMod k := fun h => (by decide : ¬ 10000 < 3)
    (specTail_prime Nat.prime_three k h)
  have hrad := specTailModel.radical (specTailMod k) (fun p hp h =>
    specTailModel.prime a b i j hij p (specTail_prime hp.out k h))
  obtain ⟨U,V,hu,hv,K,d,x,y,hK,hd,hs,ht,hA,hJ⟩ :=
    hrad.lift hij h₂ h₃ (specRad_dvd _) (specRad_primes _)
  exact ⟨U,V,hu,hv,K,d,x,y,hK,hd,hs,fun S => (ht S).trans (tail_tv_sum _
    (fun p hp => specTail_prime (Nat.prime_of_mem_primeFactors hp) k
      (Nat.dvd_of_mem_primeFactors hp))),hA,hJ⟩

theorem spec_tail_close (a b : specForbidden) (i : Fin 3) (k : ℕ) (S : Set (ZMod (specTailMod k))) :
    |specDoubleAvg a b (specTailMod k) (fun r s => specMark S (specRouteMod i r s)) -
      specSingleAvg (specFor a b i) (specTailMod k) (specMark S)| ≤ 2/1000 := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact (spec_tail_model a b i j hj.symm k).close S

theorem spec_tail_mix (a b : specForbidden) (i j : Fin 3) (hij : i ≠ j)
    (k : ℕ) (S T : Set (ZMod (specTailMod k))) :
    specDoubleAvg a b (specTailMod k) (fun r s =>
      specMark S (specRouteMod i r s) * specMark T (specRouteMod j r s)) ≤
      specDoubleAvg a b (specTailMod k) (fun r s => specMark S (specRouteMod i r s)) *
      specDoubleAvg a b (specTailMod k) (fun r s => specMark T (specRouteMod j r s)) + 2/1000 :=
  (spec_tail_model a b i j hij k).mix S T

theorem spec_tail_mass (a b : specForbidden) (k : ℕ) :
    specDoubleAvg a b (specTailMod k) (fun _ _ => 1) = 1 :=
  (spec_tail_model a b 0 1 (by decide) k).mass

theorem spec_tail_single (a : specForbidden) (k : ℕ) :
    specSingleAvg a (specTailMod k) (fun _ => 1) = 1 :=
  (spec_tail_model a a 0 1 (by decide) k).single

end BilateralAnchor
