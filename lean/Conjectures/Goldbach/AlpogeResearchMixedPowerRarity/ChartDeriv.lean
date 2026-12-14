import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- ChartDeriv -/
section

/-! Implicit differentiation of regular polynomial charts, including a
change of ambient field. The chain rule argument adapts the multiplication
step of OpenAI's Vojta.Geometry.Boundary.chain_rule (openai/math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0, incorporated in
Conjectures.Goldbach.PolynomialTripleCollisions.GeoCharts). The coefficient
hypothesis here allows any constants of the given derivation. -/

namespace MixPow
open MvPolynomial Finset
noncomputable section

variable {ι K E B : Type} [Field K] [Field E] [Field B]

theorem ins_map (σ : K →+* E) (z : K) (t : ι → K) :
    ins (σ z) (σ ∘ t) = σ ∘ ins z t := by
  funext i
  cases i <;> rfl

variable {f : Eqns ι K} {t : ι → K} {z : Col → K}

theorem Regular.map (h : Regular f t z) (σ : K →+* E) :
    Regular (fun j => MvPolynomial.map σ (f j)) (σ ∘ t) (σ ∘ z) := by
  constructor
  · intro j
    rw [Function.comp_apply, ins_map, ← MvPolynomial.map_eval, h.zero, map_zero]
  · intro j
    rw [Function.comp_apply, ins_map, pderiv_map, ← MvPolynomial.map_eval]
    exact (map_ne_zero σ).mpr (h.nz j)

theorem tangent_map (σ : K →+* E) (f : Eqns ι K) (t : ι → K) (z : Col → K) :
    tangent (fun j => MvPolynomial.map σ (f j)) (σ ∘ t) (σ ∘ z) =
      (tangent f t z).map σ := by
  ext k j
  simp only [tangent, Matrix.of_apply, Matrix.map_apply, Function.comp_apply,
    ins_map, pderiv_map, ← MvPolynomial.map_eval, map_div₀, map_neg]

theorem Normal.map {a b u : Slot → K} {Z : Matrix ι Col K}
    (h : Normal a b u Z) (σ : K →+* E) :
    Normal (σ ∘ a) (σ ∘ b) (σ ∘ u) (Z.map σ) := by
  intro k
  simpa only [Function.comp_apply, Matrix.map_apply, map_sum, map_mul,
    map_ofNat, map_sub, map_zero] using congrArg σ (h k)

theorem chain_eval {I : Type} [Fintype I] [Algebra B K]
    (d : Derivation B K K) (x : I → K) (p : MvPolynomial I K)
    (hc : ∀ m, d (p.coeff m) = 0) :
    d (eval x p) = ∑ i, eval x (pderiv i p) * d (x i) := by
  classical
  induction p using MvPolynomial.induction_on'' with
  | C c =>
    have hd : d c = 0 := by simpa using hc 0
    simp [hd]
  | monomial_add m c p hm _ hp hg =>
    have hz : p.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hd : d c = 0 := by simpa [hz] using hc m
    have hc' (i) : d ((monomial m c).coeff i) = 0 := by
      rw [coeff_monomial]
      split <;> simp [hd]
    have hp' (i) : d (p.coeff i) = 0 := by
      have ht : d ((monomial m c).coeff i + p.coeff i) = 0 := hc i
      rwa [map_add, hc', zero_add] at ht
    simp only [map_add, hg hc', hp hp', add_mul, sum_add_distrib]
  | mul_X p j hp =>
    have hp' (i) : d (p.coeff i) = 0 := by
      rw [← MvPolynomial.coeff_mul_X i j p]
      exact hc _
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, hp hp',
      mul_assoc, add_mul, sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]

variable [Fintype ι]

theorem Regular.deriv [Algebra B K] (h : Regular f t z)
    (d : Derivation B K K) (hc : ∀ j m, d ((f j).coeff m) = 0) (j : Col) :
    d (z j) = ∑ k, tangent f t z k j * d (t k) := by
  have hd := chain_eval d (ins (z j) t) (f j) (hc j)
  rw [h.zero j, map_zero, Fintype.sum_option] at hd
  change 0 = eval (ins (z j) t) (pderiv none (f j)) * d (z j) +
    ∑ k, eval (ins (z j) t) (pderiv (some k) (f j)) * d (t k) at hd
  apply mul_left_cancel₀ (h.nz j)
  rw [eq_neg_of_add_eq_zero_left hd.symm, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tangent, Matrix.of_apply]
  field_simp [h.nz j]

theorem Regular.deriv_map [Algebra B E] (h : Regular f t z)
    (σ : K →+* E) (d : Derivation B E E) (hc : ∀ j m, d (σ ((f j).coeff m)) = 0)
    (j : Col) : d (σ (z j)) = ∑ k, σ (tangent f t z k j) * d (σ (t k)) := by
  have he := (h.map σ).deriv d (fun j m => by rw [coeff_map, hc]) j
  rw [tangent_map] at he
  exact he

variable {a b u : Slot → K}

theorem Normal.on_combination {Z : Matrix ι Col K} (h : Normal a b u Z) (v : ι → K) :
    (∑ i, u i * (2 * b i * (∑ k, Z k (.inl i) * v k) -
      3 * a i * (∑ k, Z k (.inr i) * v k))) = 0 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  calc
    _ = (∑ i, u i * (2 * b i * Z k (.inl i) - 3 * a i * Z k (.inr i))) * v k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 0 := by rw [h k, zero_mul]

theorem Regular.normal_deriv [Algebra B K] (h : Regular f t (Sum.elim a b))
    (d : Derivation B K K) (hc : ∀ j m, d ((f j).coeff m) = 0)
    (hn : Normal a b u (tangent f t (Sum.elim a b))) :
    (∑ i, u i * (2 * b i * d (a i) - 3 * a i * d (b i))) = 0 := by
  have ha (i : Slot) : d (a i) = ∑ k, tangent f t (Sum.elim a b) k (.inl i) * d (t k) :=
    h.deriv d hc (.inl i)
  have hb (i : Slot) : d (b i) = ∑ k, tangent f t (Sum.elim a b) k (.inr i) * d (t k) :=
    h.deriv d hc (.inr i)
  simp only [ha,hb]
  exact hn.on_combination (fun k => d (t k))

theorem Normal.deriv [Algebra B K] (hn : Normal a b u (tangent f t (Sum.elim a b)))
    (h : Regular f t (Sum.elim a b)) (d : Derivation B K K)
    (hc : ∀ j m, d ((f j).coeff m) = 0) :
    (∑ i, u i * (2 * b i * d (a i) - 3 * a i * d (b i))) = 0 :=
  h.normal_deriv d hc hn

theorem Regular.normal_deriv_map [Algebra B E] (h : Regular f t (Sum.elim a b))
    (σ : K →+* E) (d : Derivation B E E) (hc : ∀ j m, d (σ ((f j).coeff m)) = 0)
    (hn : Normal a b u (tangent f t (Sum.elim a b))) :
    (∑ i, σ (u i) * (2 * σ (b i) * d (σ (a i)) - 3 * σ (a i) * d (σ (b i)))) = 0 := by
  have ha (i : Slot) : d (σ (a i)) =
      ∑ k, σ (tangent f t (Sum.elim a b) k (.inl i)) * d (σ (t k)) :=
    h.deriv_map σ d hc (.inl i)
  have hb (i : Slot) : d (σ (b i)) =
      ∑ k, σ (tangent f t (Sum.elim a b) k (.inr i)) * d (σ (t k)) :=
    h.deriv_map σ d hc (.inr i)
  simp only [ha,hb]
  exact (hn.map σ).on_combination (fun k => d (σ (t k)))

end
end MixPow

end
