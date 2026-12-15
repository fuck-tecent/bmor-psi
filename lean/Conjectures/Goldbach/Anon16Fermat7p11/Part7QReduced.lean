import Conjectures.Goldbach.Anon16Fermat7p11.Part7QDescent

noncomputable section
namespace F711.D0
open Polynomial Descent

theorem reduce_v {p u v : K[X]} (h : u ∣ p-v^2) :
    u ∣ p-(v %ₘ u)^2 ∧ pairIdeal p u (v %ₘ u) = pairIdeal p u v := by
  rw [modByMonic_eq_sub_mul_div]
  constructor
  · obtain ⟨g,hg⟩ := h
    refine ⟨g+2*v*(v /ₘ u)-u*(v /ₘ u)^2, ?_⟩
    linear_combination hg
  · have he : sectionY p (v-u*(v /ₘ u)) =
        sectionY p v + embed p u * embed p (v /ₘ u) := by
      apply QuadraticAlgebra.ext
      · change -(v-u*(v /ₘ u)) = -v+(u*(v /ₘ u)+p*0*0)
        ring
      · change (1:K[X]) = 1+(u*0+0*(v /ₘ u)+0*0*0)
        ring
    rw [pairIdeal,pairIdeal,he,Ideal.span_pair_add_left_mul]

theorem swap_no_branch_condition {p u v g : K[X]} (hp : Irreducible p)
    (he : v^2 - p = u*g) :
    cls (pairIdeal p u v) = -cls (pairIdeal p g v) := by
  rw [eq_neg_iff_add_eq_zero, ← cls_mul (pair_ne _ _ _) (pair_ne _ _ _)]
  by_cases h : p ∣ g
  · have hv : p ∣ v := hp.prime.dvd_of_dvd_pow
      (show p ∣ v^2 by rw [← sub_add_cancel (v^2) p,he]; exact dvd_add (dvd_mul_of_dvd_right h _) dvd_rfl)
    have hu : ¬ p ∣ u := by
      intro ha
      have hh := dvd_sub (pow_dvd_pow_of_dvd hv 2)
        (show p^2 ∣ u*g by rw [sq]; exact mul_dvd_mul ha h)
      rw [← he,sub_sub_cancel,sq] at hh
      exact hp.not_isUnit (hp.squarefree p hh)
    rw [mul_comm, pair_swap (he.trans (mul_comm _ _)) (hp.coprime_iff_not_dvd.mpr hu),
      cls_principal]
  · rw [pair_swap he (hp.coprime_iff_not_dvd.mpr h),cls_principal]

/-- Reduction of a divisor on any of the three genus-five curves. The sign
is immaterial in the quotient by doubling. -/
theorem reduced_pair {p : K[X]} (hp : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    ∃ u v : K[X], u.Monic ∧ u.natDegree ≤ 5 ∧ v.degree < u.degree ∧
      IsCoprime p u ∧ u ∣ p-v^2 ∧
      (P = cls (pairIdeal p u v) ∨ P = -cls (pairIdeal p u v)) := by
  classical
  let : IsDomain (Coord p) := coord_domain (by rw [hd]; decide)
  let R (n : ℕ) := ∃ u v : K[X], u.Monic ∧ u.natDegree = n ∧ u ∣ p-v^2 ∧
    (P = cls (pairIdeal p u v) ∨ P = -cls (pairIdeal p u v))
  have hex : ∃ n, R n := by
    obtain ⟨u,v,hu,_,hv,he⟩ := represent_pair hp hd P
    exact ⟨_,u,v,hu,rfl,hv,he⟩
  obtain ⟨u,v,hu,hd',hv,he⟩ := Nat.find_spec hex
  obtain ⟨hv',he'⟩ := reduce_v hv
  rw [← he'] at he
  have hsmall : u.natDegree ≤ 5 := by
    by_contra! hb
    obtain ⟨g,hg⟩ := dvd_sub_comm.mp hv'
    have hg0 : g ≠ 0 := by
      intro h
      rw [h,mul_zero] at hg
      exact notFSquare hd _ (sub_eq_zero.mpr (sub_eq_zero.mp hg).symm)
    have hm : R (normalize g).natDegree := by
      refine ⟨normalize g, v %ₘ u, monic_normalize hg0, rfl, normalize_dvd_iff.mpr
        (dvd_sub_comm.mp (by rw [hg]; exact dvd_mul_left _ _)), ?_⟩
      rw [normalize_pair p _ g]
      rw [swap_no_branch_condition hp hg,neg_neg] at he
      exact he.symm
    have hmin := Nat.find_min' hex hm
    rw [natDegree_normalize, ← hd'] at hmin
    have hvd := natDegree_modByMonic_lt v hu (by intro h; simp [h] at hb)
    have hb' := natDegree_sub_le ((v %ₘ u)^2) p
    rw [hg,natDegree_mul hu.ne_zero hg0,natDegree_pow,hd] at hb'
    omega
  have hc : IsCoprime p u := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := natDegree_le_of_dvd h hu.ne_zero
    omega)
  exact ⟨u,_,hu,hsmall,degree_modByMonic_lt _ hu,hc,hv',he⟩

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

variable {B : Type} [CommGroup B] (χ : D0.SC Lˣ →* B)

/-- Only closed points of degree at most five need be tested. -/
def Vanishes : Prop :=
  ∀ u v : K[X], u.Monic → Irreducible u → u.natDegree ≤ 5 → v.degree < u.degree →
    u ∣ d0-v^2 → χ (sc (signed u)).toMul = 1

theorem test_small (hχ : Vanishes χ) {u v : K[X]} (hu : u.Monic) (hb : u.natDegree ≤ 5)
    (hc : IsCoprime d0 u) (hv : u ∣ d0-v^2) : χ (sc (signed u)).toMul = 1 := by
  induction u using (measure natDegree).wf.induction with
  | h u ih =>
    by_cases h : u = 1
    · subst u
      have he : signed 1 = (1:L)^2 := by simp [signed]
      rw [he,sc_sq,toMul_zero,map_one]
    by_cases hi : Irreducible u
    · exact hχ _ _ hu hi hb (degree_modByMonic_lt v hu) (reduce_v hv).1
    rw [hu.irreducible_iff_natDegree, and_iff_right h] at hi
    push Not at hi
    obtain ⟨a,b,ha,hb',rfl,hna,hnb⟩ := hi
    rw [natDegree_mul ha.ne_zero hb'.ne_zero] at hb
    have hca := hc.of_isCoprime_of_dvd_right (dvd_mul_right a b)
    have hcb := hc.of_isCoprime_of_dvd_right (dvd_mul_left b a)
    have he : signed (a*b) = signed a * signed b := by
      rw [signed,signed,signed,natDegree_mul ha.ne_zero hb'.ne_zero,pow_add,← map_mul]
      congr 1
      ring
    rw [he,sc_mul (signed_ne hca) (signed_ne hcb),toMul_add,map_mul,
      ih _ (by change _ < (a*b).natDegree; rw [natDegree_mul ha.ne_zero hb'.ne_zero]; omega) ha (by omega) hca ((dvd_mul_right _ _).trans hv),
      ih _ (by change _ < (a*b).natDegree; rw [natDegree_mul ha.ne_zero hb'.ne_zero]; omega) hb' (by omega) hcb ((dvd_mul_left _ _).trans hv),one_mul]

theorem test_all (hχ : Vanishes χ) (P : Jac d0) : χ (δ P).toMul = 1 := by
  obtain ⟨u,v,hu,hb,_,hc,hv,he⟩ := reduced_pair Descent.d0_irreducible d0_degree P
  have ht := test_small χ hχ hu hb hc hv
  rcases he with e|e
  · rwa [e,pair_image hu hc hv]
  rw [e,map_neg,pair_image hu hc hv,toMul_neg,map_inv,ht,inv_one]

end F711.D0
end
