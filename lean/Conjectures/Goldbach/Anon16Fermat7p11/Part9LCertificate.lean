import Conjectures.Goldbach.Anon16Fermat7p11.Part9HRelation
import Conjectures.Goldbach.Anon16Fermat7p11.Part9JClass
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QExact

/- The local tests use Part7QReduced and the independent binary products
of Part5ZCertificate. The known D4 class accounts for one dimension. -/
noncomputable section
namespace F711.D4
open Polynomial
open Descent (sc sc_sq sc_mul)
open D0 (reduce_v reduced_pair)
open scoped nonZeroDivisors

theorem global_card : Nat.card (D0.Global K L) = Nat.card (D0.ClTwo L) * 32768 := by
  refine le_antisymm global_bound ?_
  let := global_finite
  obtain ⟨f⟩ := D0.reverse_embedding relative_degree
  have h := Nat.card_le_card_of_injective f f.injective
  rwa [Nat.card_prod,relative_unit_classes] at h

theorem pair_image {u v : K[X]} (hu : u.Monic) (hc : IsCoprime d4 u) (hv : u ∣ d4-v^2) :
    δ (Descent.cls (D0.pairIdeal d4 u v)) = sc (candidate u) :=
  Descent.delta_pair odd hu hc hv

section
variable {B : Type} [CommGroup B] (χ : D0.SC Lˣ →* B)

/-- Only closed points of degree at most five need be tested. -/
def Vanishes : Prop :=
  ∀ u v : K[X], u.Monic → Irreducible u → u.natDegree ≤ 5 → v.degree < u.degree →
    u ∣ d4-v^2 → χ (sc (candidate u)).toMul = 1

theorem test_small (hχ : Vanishes χ) {u v : K[X]} (hu : u.Monic) (hb : u.natDegree ≤ 5)
    (hc : IsCoprime d4 u) (hv : u ∣ d4-v^2) : χ (sc (candidate u)).toMul = 1 := by
  induction u using (measure natDegree).wf.induction with
  | h u ih =>
    by_cases h : u = 1
    · subst u
      have he : candidate 1 = (1:L)^2 := by simp [candidate,Descent.adjust]
      rw [he,sc_sq,toMul_zero,map_one]
    by_cases hi : Irreducible u
    · exact hχ _ _ hu hi hb (degree_modByMonic_lt v hu) (reduce_v hv).1
    rw [hu.irreducible_iff_natDegree, and_iff_right h] at hi
    push Not at hi
    obtain ⟨a,b,ha,hb',rfl,hna,hnb⟩ := hi
    rw [natDegree_mul ha.ne_zero hb'.ne_zero] at hb
    have hca := hc.of_isCoprime_of_dvd_right (dvd_mul_right a b)
    have hcb := hc.of_isCoprime_of_dvd_right (dvd_mul_left b a)
    have he : candidate (a*b) = candidate a * candidate b := by
      rw [candidate,candidate,candidate,Descent.adjust_mul ha.ne_zero hb'.ne_zero,map_mul]
    rw [he,sc_mul (candidate_ne ha hca) (candidate_ne hb' hcb),toMul_add,map_mul,
      ih _ (by change _ < (a*b).natDegree; rw [natDegree_mul ha.ne_zero hb'.ne_zero]; omega) ha (by omega) hca ((dvd_mul_right _ _).trans hv),
      ih _ (by change _ < (a*b).natDegree; rw [natDegree_mul ha.ne_zero hb'.ne_zero]; omega) hb' (by omega) hcb ((dvd_mul_left _ _).trans hv),one_mul]

theorem test_all (hχ : Vanishes χ) (P : Jac d4) : χ (δ P).toMul = 1 := by
  obtain ⟨u,v,hu,hb,_,hc,hv,he⟩ := reduced_pair Descent.d4_irreducible degree P
  have ht := test_small χ hχ hu hb hc hv
  rcases he with e|e
  · rwa [e,pair_image hu hc hv]
  rw [e,map_neg,pair_image hu hc hv,toMul_neg,map_inv,ht,inv_one]

end

section
variable {n : ℕ} (basis : Fin n → D0.Global K L)

def combine (b : Fin n → Bool) : D0.Global K L :=
  ⟨∏ i, if b i then (basis i).val else 1, by
    constructor
    · rw [map_prod]
      apply Finset.prod_eq_one
      intro i _
      split
      · exact (basis i).prop.1
      · exact map_one _
    · rw [map_prod]
      apply Finset.prod_eq_one
      intro i _
      split
      · exact (basis i).prop.2
      · exact map_one _⟩

variable {B : Type} [CommGroup B] (test : Fin n → D0.SC Lˣ →* B)
  (dual : ∀ i j, test i (basis j).val = 1 ↔ i ≠ j)

include dual in
theorem combine_test (i : Fin n) (b : Fin n → Bool) :
    test i (combine basis b).val = 1 ↔ b i = false := by
  change test i (∏ j, if b j then (basis j).val else 1) = 1 ↔ _
  rw [map_prod, Finset.prod_eq_single i]
  · cases hi : b i <;> simp [dual]
  · intro j _ hji
    split
    · exact (dual i j).mpr hji.symm
    · exact map_one _
  · simp

include dual in
theorem combine_injective : Function.Injective (fun b => fun i => test i (combine basis b).val) := by
  intro a b h
  funext i
  have he : a i = false ↔ b i = false := by
    rw [← combine_test basis test dual, ← combine_test basis test dual]
    exact iff_of_eq (congrArg (fun a : B => a = 1) (congrFun h i))
  exact Bool.eq_iff_iff.mpr (by simpa using not_congr he)

include dual in
theorem card_of_basis (hc : Nat.card (D0.ClTwo L) * 16384 ≤ 2^n)
    (hv : ∀ i, Vanishes (test i)) : Nat.card M = 2 := by
  let f : D0.SC Lˣ →* (Fin n → B) := MonoidHom.pi test
  have ht (A V : K[X]) (ha : A.Monic) (hp : IsCoprime d4 A) (h : A ∣ d4-V^2) :
      f (sc (candidate A)).toMul = 1 := by
    funext i
    have hx := test_all (test i) (hv i) (Descent.cls (D0.pairIdeal d4 A V))
    rwa [pair_image ha hp h] at hx
  have h := local_bound (combine basis) f (combine_injective basis test dual) ht
  rw [Nat.card_fun,Nat.card_fin,show Nat.card Bool = 2 by simp] at h
  have h' := Nat.mul_le_mul_right 2 hc
  rw [mul_assoc,show 16384*2 = (32768:ℕ) by decide] at h'
  exact le_antisymm (Nat.le_of_mul_le_mul_left (h.trans h') (by positivity)) lower_bound

end

structure Certificate (B : Type) [CommGroup B] where
  n : ℕ
  H : Subgroup ClModTwo
  cover : ∀ I : (Ideal O)⁰, I.val.IsPrime → (22:O) ∉ I.val →
    Ideal.absNorm I.val ≤ cutoff → cls2 I ∈ H
  bound : Nat.card H * 16384 ≤ 2^n
  basis : Fin n → D0.Global K L
  test : Fin n → D0.SC Lˣ →* B
  dual : ∀ i j, test i (basis j).val = 1 ↔ i ≠ j
  vanish : ∀ i, Vanishes (test i)

variable {B : Type} [CommGroup B]

theorem Certificate.card (c : Certificate B) : Nat.card M = 2 := by
  apply card_of_basis c.basis c.test c.dual _ c.vanish
  rw [class_two_card c.H c.cover]
  exact c.bound

theorem rankD4_of_certificate (c : Certificate B) (hg : Growth)
    {A : Type} [AddCommGroup A] (red : Jac d4 →+ A)
    (order : Nat.card A = 7^5+1) (C : KernelCharts red) (P Q : Jac d4) :
    ∃ a b : ℤ, (¬ (7 : ℤ) ∣ a ∨ ¬ (7 : ℤ) ∣ b) ∧ a • P + b • Q = 0 :=
  from_reduction red order C c.card.le hg P Q

end F711.D4
end
