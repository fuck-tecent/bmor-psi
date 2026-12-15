import Mathlib
import Conjectures.TwinPrimes.F3ConicCubicBoxPoissonCrt

namespace SG
open Polynomial Finset
open scoped Classical
abbrev P := Polynomial (ZMod 3)
abbrev Vec (k : ℕ) := Fin k → ZMod 3
noncomputable def poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
noncomputable def monicPoly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly k c
noncomputable def QstarOf : ℕ → Polynomial (ZMod 3) := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → ZMod 3)).lcm (fun c => (monicPoly d c) ^ 3))
def G1 : Prop :=
  (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [Fintype H] (F₀ F₁ : G → ℝ),
    (∀ u : G, F₀ u = 0 ∨ F₀ u = 1) →
    let α : ℝ := (∑ u : G, F₀ u) / (Fintype.card G : ℝ);
    let Z : H → ℝ := fun w => (∑ u : G, F₀ u * F₁ (u + (w : G))) / (Fintype.card G : ℝ);
    let meanZ : ℝ := (∑ w : H, Z w) / (Fintype.card H : ℝ);
    let F₁hat0 : G → ℝ := fun c => (∑ y : H, F₁ (c + (y : G))) / (Fintype.card H : ℝ);
    ((meanZ - α) ^ 2 ≤ α * ((∑ c : G, (F₁hat0 c - 1) ^ 2) / (Fintype.card G : ℝ))) ∧
    (∀ (M : ℝ), 0 ≤ M →
      (∀ γ : H → ℂ, γ 0 = 1 → (∀ x y : H, γ (x + y) = γ x * γ y) → (∀ x : H, ‖γ x‖ = 1) →
        (∃ x : H, γ x ≠ 1) →
        ((∑ c : G, ‖((Fintype.card H : ℂ)⁻¹ * ∑ y : H, (F₁ (c + (y : G)) : ℂ) * star (γ y))‖ ^ 2) /
          (Fintype.card G : ℝ)) ≤ M) →
      ((∑ w : H, (Z w - meanZ) ^ 2) / (Fintype.card H : ℝ)) ≤ α * M))

def G2 : Prop :=
  (∀ (L_r : ℕ) (h : Polynomial (ZMod 3)), h ≠ 0 →
    3 ^ (L_r - (L_r + 2) / 3) ≤
      (@Finset.image (Fin L_r → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
        (fun p => Polynomial.derivative (poly L_r p * h)) Finset.univ).card)

def G3 : Prop :=
  (∀ (C K_gap : ℕ) (h : Polynomial (ZMod 3)), 1 ≤ C → h ≠ 0 →
    ∃ (c₂ A₂ : ℝ) (n₀ : ℕ), 0 < c₂ ∧ 0 < A₂ ∧
      ∀ (n r : ℕ), n₀ ≤ n →
        (r = n / (10 ^ 32 * (C + 1)) ∨ r = n / (10 ^ 32 * (C + 1)) + 1) →
        ¬(3 ∣ n + r) →
        ∀ (k₁ k₂ : ℕ) (U₀ : Polynomial (ZMod 3)),
          let N : ℕ := n + r - 1;
          let Qstar : Polynomial (ZMod 3) := QstarOf C;
          let isV : Polynomial (ZMod 3) → Prop :=
            fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
          let isA : Polynomial (ZMod 3) → Prop :=
            fun U => isV (U - Polynomial.derivative (Polynomial.X ^ (n + r)));
          (2 * (n + r)) / 3 ≤ k₁ + k₂ + K_gap →
          k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
          isA U₀ → 3 * Qstar.natDegree + 3 * max k₁ k₂ ≤ N →
          let delta : ℝ := (1 : ℝ) / ((10 ^ 30 * (C + 1) : ℕ) : ℝ);
          let p₁ : ℝ :=
            ∑ d ∈ Finset.range (N + 1),
              if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
                (((@Finset.filter (Fin d → ZMod 3)
                  (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ).card : ℝ) *
                  (3 : ℝ) ^ (-(d : ℤ)))
              else 0;
          let f₁ : Polynomial (ZMod 3) → ℝ := fun V =>
            (1 / p₁) * ∑ d ∈ Finset.range (N + 1),
              if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
                ((@Finset.filter (Fin d → ZMod 3)
                  (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V)
                  (Classical.decPred _) Finset.univ).card : ℝ)
              else 0;
          ∀ (f₀ : Polynomial (ZMod 3) → ℝ),
            (∀ X : Fin k₁ → ZMod 3, ∀ Y : Fin k₂ → ZMod 3,
              let U := U₀ + Qstar ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
              f₀ U = 0 ∨ f₀ U = 1) →
            let α : ℝ :=
              (∑ xy : (Fin k₁ → ZMod 3) × (Fin k₂ → ZMod 3),
                f₀ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3))) /
                ((3 : ℝ) ^ (k₁ + k₂));
            (7 / 10000 : ℝ) ≤ α →
            let Omega : Finset (Fin r → ZMod 3) :=
              @Finset.filter (Fin r → ZMod 3) (fun c => Squarefree (monicPoly r c))
                (Classical.decPred _) Finset.univ;
            (((@Finset.filter (Fin r → ZMod 3)
                (fun πc =>
                  let bπ : Polynomial (ZMod 3) := Polynomial.derivative (monicPoly r πc * h);
                  let Zπ : ℝ :=
                    (∑ xy : (Fin k₁ → ZMod 3) × (Fin k₂ → ZMod 3),
                      let U := U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
                      f₀ U * f₁ (U + bπ)) / ((3 : ℝ) ^ (k₁ + k₂));
                  Zπ < (3 / 4 : ℝ) * α)
                (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ))
              ≤ A₂ * (3 : ℝ) ^ (-c₂ * (n : ℝ)) / α)


noncomputable def ir (d : ℕ) : Finset (Vec d) :=
  @Finset.filter (Vec d) (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ
noncomputable def sq (r : ℕ) : Finset (Vec r) :=
  @Finset.filter (Vec r) (fun c => Squarefree (monicPoly r c)) (Classical.decPred _) Finset.univ
noncomputable def wt (d : ℕ) : ℝ := ((ir d).card : ℝ) * (3 : ℝ) ^ (-(d : ℤ))
noncomputable def ct (d : ℕ) (v : P) : ℝ :=
  ((@Finset.filter (Vec d) (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ v)
     (Classical.decPred _) Finset.univ).card : ℝ)
noncomputable def shift (r : ℕ) (h : P) (p : Vec r) : P := derivative (monicPoly r p * h)
noncomputable def U (k l : ℕ) (Q W : P) (x : Vec k × Vec l) : P :=
  W + Q ^ 3 * (poly k x.1 ^ 3 - X * poly l x.2 ^ 3)
noncomputable def den (k l : ℕ) : ℝ := (3:ℝ)^(k+l)
noncomputable def band (D n N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun d =>
    (1/3 - 2*(1/(D:ℝ)))*(n:ℝ) ≤ (d:ℝ) ∧ (d:ℝ) ≤ (1/3 - 1/(D:ℝ))*(n:ℝ))
noncomputable def mass (J : Finset ℕ) := ∑ d ∈ J, wt d
noncomputable def row (J : Finset ℕ) (v : P) := (1 / mass J) * ∑ d ∈ J, ct d v
end SG

namespace SG
open Finset
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A] [Fintype A]

private noncomputable def fhat (f : A → ℝ) (ψ : AddChar A ℂ) : ℂ :=
  𝔼 x, (f x : ℂ) * conj (ψ x)

omit [AddCommGroup A] in
private lemma conjAvg (f : A → ℂ) :
    conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

private lemma conjHat (f : A → ℝ) (ψ : AddChar A ℂ) :
    conj (fhat f ψ) = 𝔼 x, (f x : ℂ) * ψ x := by
  simp only [fhat, conjAvg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

private lemma synthHat (f : A → ℝ) (x : A) :
    ∑ ψ : AddChar A ℂ, fhat f ψ * ψ x = (f x : ℂ) := by
  classical
  have h (y : A) : ∑ ψ : AddChar A ℂ, conj (ψ y) * ψ x =
      if x = y then (Fintype.card A : ℂ) else 0 := by
    simp_rw [mul_comm (conj _), ← AddChar.inv_apply_eq_conj, ← div_eq_mul_inv,
      ← AddChar.map_sub_eq_div, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp only [fhat, expect_mul, mul_assoc]
  rw [← expect_sum_comm]
  simp_rw [← mul_sum, h, mul_comm (↑(f _) : ℂ)]
  exact expect_boole_mul (fun y => (f y : ℂ)) x

private lemma parsevalHat (f : A → ℝ) :
    ∑ ψ : AddChar A ℂ, ‖fhat f ψ‖ ^ 2 = 𝔼 x, (f x) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.ofReal_pow,
    ← Complex.mul_conj', conjHat, mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (fhat f _) (↑(f x) : ℂ), ← mul_sum, synthHat, pow_two]

omit [AddCommGroup A] in
private lemma normCS (f g : A → ℂ) :
    ‖𝔼 x, conj (f x) * g x‖ ^ 2 ≤ (𝔼 x, ‖f x‖ ^ 2) * (𝔼 x, ‖g x‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact expect_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun x => ‖g x‖)

private lemma shiftHat (f : A → ℝ) (y : A) (ψ : AddChar A ℂ) :
    fhat (fun x => f (y + x)) ψ = ψ y * fhat f ψ := by
  rw [fhat, fhat, mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
  have hu : ψ y * conj (ψ y) = 1 := by
    rw [Complex.mul_conj', AddChar.norm_apply, Complex.ofReal_one, one_pow]
  change (f (y+x) : ℂ) * conj (ψ x) = ψ y * ((f (y+x) : ℂ) * conj (ψ (y+x)))
  rw [AddChar.map_add_eq_mul, map_mul, mul_left_comm (ψ y), ← mul_assoc (ψ y), hu, one_mul]

private lemma centerHat (f : A → ℝ) (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) :
    fhat (fun w => f w - 𝔼 x, f x) ψ = fhat f ψ := by
  simp only [fhat, Complex.ofReal_sub, sub_mul, expect_sub_distrib, ← mul_expect,
    ← conjAvg, AddChar.expect_eq_zero_iff_ne_zero.mpr hψ, map_zero, mul_zero, sub_zero]

private lemma centerHatZero (f : A → ℝ) :
    fhat (fun w => f w - 𝔼 x, f x) 0 = 0 := by
  simp only [fhat, AddChar.zero_apply, map_one, mul_one, ← Complex.ofReal_expect,
    expect_sub_distrib, Fintype.expect_const, sub_self, Complex.ofReal_zero]

variable (H : AddSubgroup A) [Fintype H]

private noncomputable def sliceHat (f : A → ℝ) (ψ : AddChar H ℂ) (c : A) : ℂ :=
  fhat (fun x : H => f (c + x)) ψ

private noncomputable def pairAvg (f g : A → ℝ) (w : H) : ℝ :=
  𝔼 c, f c * g (c + w)

omit [Fintype A] in
private lemma sliceShift (g : A → ℝ) (ψ : AddChar H ℂ) (c : A) (y : H) :
    sliceHat H g ψ (c + y) = ψ y * sliceHat H g ψ c := by
  simp only [sliceHat, add_assoc]
  exact shiftHat (fun x : H => g (c + x)) y ψ

private lemma pairHat (f g : A → ℝ) (ψ : AddChar H ℂ) :
    fhat (pairAvg H f g) ψ = 𝔼 c, conj (sliceHat H f ψ c) * sliceHat H g ψ c := by
  have h : fhat (pairAvg H f g) ψ = 𝔼 c, (f c : ℂ) * sliceHat H g ψ c := by
    simp only [sliceHat, fhat, pairAvg, Complex.ofReal_expect, Complex.ofReal_mul,
      expect_mul, mul_assoc, mul_expect]
    rw [expect_comm]
  have hs (c : A) : conj (sliceHat H f ψ c) * sliceHat H g ψ c =
      𝔼 y : H, (f (c + y) : ℂ) * sliceHat H g ψ (c + y) := by
    rw [sliceHat, conjHat, expect_mul]
    simp only [mul_assoc, sliceShift]
  simp_rw [h, hs]
  rw [expect_comm univ univ (fun (c : A) (y : H) =>
    (f (c + y) : ℂ) * sliceHat H g ψ (c + y))]
  symm
  calc
    _ = 𝔼 _ : H, 𝔼 c, (f c : ℂ) * sliceHat H g ψ c := by
      refine expect_congr rfl fun y _ => ?_
      exact Fintype.expect_equiv (Equiv.addRight (y : A)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

omit [AddCommGroup A] [Fintype A] in
private lemma indicatorSq (f : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) (u : A) :
    f u ^ 2 = f u := by
  rcases hf u with h|h <;> rw [h] <;> norm_num

private lemma sliceEnergy (f : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) :
    (∑ ψ : AddChar H ℂ, 𝔼 c, ‖sliceHat H f ψ c‖ ^ 2) = 𝔼 c, f c := by
  rw [← expect_sum_comm]
  simp only [sliceHat, parsevalHat, indicatorSq f hf]
  rw [expect_comm]
  calc
    _ = 𝔼 _ : H, 𝔼 c, f c := by
      refine expect_congr rfl fun y _ => ?_
      exact Fintype.expect_equiv (Equiv.addRight (y : A)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

private lemma pairVariance (f g : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ ψ : AddChar H ℂ, ψ ≠ 0 → (𝔼 c, ‖sliceHat H g ψ c‖ ^ 2) ≤ M) :
    (𝔼 w, (pairAvg H f g w - 𝔼 x, pairAvg H f g x) ^ 2) ≤ (𝔼 c, f c) * M := by
  rw [← parsevalHat (fun w => pairAvg H f g w - 𝔼 x, pairAvg H f g x),
    ← sliceEnergy H f hf, sum_mul]
  refine sum_le_sum fun ψ _ => ?_
  have he : 0 ≤ 𝔼 c, ‖sliceHat H f ψ c‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  by_cases hψ : ψ = 0
  · rw [hψ, centerHatZero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    subst ψ
    exact mul_nonneg he hM
  · rw [centerHat _ ψ hψ, pairHat]
    exact (normCS _ _).trans (mul_le_mul_of_nonneg_left (hbound ψ hψ) he)

private lemma pairBias (f g : A → ℝ) (hf : ∀ u, f u = 0 ∨ f u = 1) :
    ((𝔼 w, pairAvg H f g w) - 𝔼 c, f c) ^ 2 ≤
      (𝔼 c, f c) * (𝔼 c, ((𝔼 w : H, g (c + w)) - 1) ^ 2) := by
  have h : (𝔼 w, pairAvg H f g w) - 𝔼 c, f c =
      𝔼 c, f c * ((𝔼 w : H, g (c + w)) - 1) := by
    unfold pairAvg
    rw [expect_comm]
    simp only [mul_sub, mul_one, expect_sub_distrib, mul_expect]
  rw [h]
  simpa only [indicatorSq f hf] using
    expect_mul_sq_le_sq_mul_sq univ f (fun c => (𝔼 w : H, g (c + w)) - 1)

theorem g1 : G1 := by
  intro G _ _ _ H _ f g hf
  simp only [← Fintype.expect_eq_sum_div_card]
  refine ⟨pairBias H f g hf, ?_⟩
  intro M hM hm
  refine pairVariance H f g hf M hM fun ψ hψ => ?_
  have hx : ∃ x : H, ψ x ≠ 1 := by
    by_contra! h
    exact hψ (AddChar.ext _ _ h)
  simpa only [sliceHat, fhat, Complex.star_def, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul] using hm ψ ψ.map_zero_eq_one ψ.map_add_eq_mul ψ.norm_apply hx

end SG

namespace SG
open Polynomial Finset

lemma shpoly_coeff (k : ℕ) (x : Vec k) (i : ℕ) :
    (poly k x).coeff i = if h : i < k then x ⟨i,h⟩ else 0 := by
  let f : P →+ ZMod 3 := ⟨⟨fun a => a.coeff i,coeff_zero _⟩,fun a b => coeff_add _ _ _⟩
  change f (poly k x) = _
  unfold poly
  rw [map_sum]
  change (∑ j : Fin k, (C (x j) * X ^ (j:ℕ)).coeff i) = _
  by_cases hi : i < k
  · rw [dite_eq_left hi, sum_eq_single (⟨i,hi⟩ : Fin k)]
    · simp
    · intro j _ hn
      have hne : (j:ℕ) ≠ i := fun he => hn (Fin.ext he)
      simp [Ne.symm hne]
    · simp
  · rw [dite_eq_right hi]
    apply sum_eq_zero
    intro j _
    have hne : (j:ℕ) ≠ i := by omega
    simp [Ne.symm hne]

lemma shpoly_inj (k : ℕ) : Function.Injective (poly k) := by
  intro a b he
  funext i
  have := congrArg (fun p : P => p.coeff i) he
  simpa [shpoly_coeff] using this

lemma shpoly_small (k : ℕ) (x : Vec k) : poly k x = 0 ∨ (poly k x).natDegree < k := by
  by_cases h : poly k x = 0
  · exact Or.inl h
  right
  by_contra! hn
  have hne := leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree, shpoly_coeff, dite_eq_right (not_lt.mpr hn)] at hne
  exact hne rfl

lemma shdegree {f : P} (hf : f ≠ 0) (hd : derivative f = 0) : 3 ∣ f.natDegree := by
  by_cases h : f.natDegree = 0
  · rw [h]
    exact dvd_zero _
  have hc := coeff_derivative f (f.natDegree - 1)
  rw [hd, coeff_zero, ← Nat.cast_one (R := ZMod 3), ← Nat.cast_add, Nat.sub_add_cancel (by omega), coeff_natDegree] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero_iff_left (leadingCoeff_ne_zero.mpr hf)).mp hc.symm)

noncomputable def shproj (r d : ℕ) (p : Vec r) : Vec ((r+2)/3) :=
  fun i => (poly r p).coeff (3 * (i : ℕ) + (3 - d % 3) % 3)

lemma shbound (r : ℕ) (h : P) (hh : h ≠ 0) (T : Finset (Vec r))
    (ht : ∀ p ∈ T, ∀ q ∈ T, derivative ((poly r p - poly r q) * h) = 0) :
    T.card ≤ 3 ^ ((r+2)/3) := by
  have hi : Set.InjOn (shproj r h.natDegree) T := by
    intro p hp q hq he
    apply shpoly_inj r
    by_contra hn
    let f := poly r p - poly r q
    have hf : f ≠ 0 := sub_ne_zero.mpr hn
    have hc : f.coeff f.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hf
    have hlt : f.natDegree < r := by
      by_contra! hge
      apply hc
      simp [f, shpoly_coeff, not_lt.mpr hge]
    have hd := shdegree (mul_ne_zero hf hh) (ht p hp q hq)
    rw [natDegree_mul hf hh] at hd
    let i : Fin ((r+2)/3) := ⟨f.natDegree / 3, by omega⟩
    have hi : 3 * (i : ℕ) + (3 - h.natDegree % 3) % 3 = f.natDegree := by
      dsimp [i]
      omega
    have heq := congrFun he i
    unfold shproj at heq
    rw [hi] at heq
    exact hc ((coeff_sub _ _ _).trans (sub_eq_zero.mpr heq))
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (by simp [Vec, ZMod.card])

lemma shsub (r : ℕ) (h : P) (p q : Vec r) :
    shift r h p - shift r h q = derivative ((poly r p - poly r q) * h) := by
  rw [shift, shift, ← map_sub, ← sub_mul, monicPoly, monicPoly, add_sub_add_left_eq_sub]

theorem fibre (r : ℕ) (h : P) (hh : h ≠ 0) (v : P) (S : Finset (Vec r)) :
    (S.filter (fun p => shift r h p = v)).card ≤ 3 ^ ((r+2)/3) := by
  apply shbound r h hh
  intro p hp q hq
  rw [← shsub, (mem_filter.mp hp).2, (mem_filter.mp hq).2, sub_self]

theorem shift_small (r : ℕ) (h : P) (p q : Vec r) :
    (shift r h p - shift r h q).natDegree ≤ r + h.natDegree := by
  have hs (v : Vec r) : (poly r v).natDegree ≤ r := by
    rcases shpoly_small r v with h | h
    · rw [h, natDegree_zero]
      exact Nat.zero_le _
    exact h.le
  rw [shsub]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
    (natDegree_mul_le.trans (Nat.add_le_add_right
      ((natDegree_sub_le _ _).trans (max_le (hs p) (hs q))) _)))

theorem g2 : G2 := by
  intro r h hh
  let : DecidableEq P := Classical.decEq _
  let F : Vec r → P := fun p => derivative (poly r p * h)
  change 3 ^ (r - (r+2)/3) ≤ (univ.image F).card
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3 ^ ((r+2)/3))
  rw [Nat.pow_sub_mul_pow _ (by omega)]
  calc
    3 ^ r = (univ : Finset (Vec r)).card := by simp [Vec, ZMod.card]
    _ = ∑ v ∈ univ.image F, (univ.filter (fun p => F p = v)).card :=
      card_eq_sum_card_image F univ
    _ ≤ ∑ _v ∈ univ.image F, 3 ^ ((r+2)/3) := by
      apply sum_le_sum
      intro v _
      apply shbound r h hh
      intro p hp q hq
      rw [sub_mul, map_sub]
      exact sub_eq_zero.mpr (((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm)
    _ = _ := by rw [sum_const, smul_eq_mul]
end SG

namespace SG
open Polynomial Finset
open scoped Classical

lemma ir_repr (d : ℕ) (p : P) (hp : p.Monic) (he : p.natDegree = d) :
    p = monicPoly d (fun i => p.coeff i) := by
  have h := hp.as_sum
  rw [he, Finset.sum_range] at h
  exact h

lemma ir_deg_le (d : ℕ) (c : Vec d) : (monicPoly d c).natDegree ≤ d := by
  unfold monicPoly poly
  refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow d).le ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le

theorem ir_lb (d : ℕ) (hd : 4 ≤ d) : (3:ℝ)^d ≤ 2 * (d:ℝ) * ((ir d).card:ℝ) := by
  have h0 : d ≠ 0 := by omega
  let F := GaloisField 3 d
  have : Fintype F := Fintype.ofFinite _
  have h3 : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hF : (univ : Finset F).card = 3^d := by
    rw [card_univ, Fintype.card_eq_nat_card, GaloisField.card 3 d h0]
  let R (p : P) := (p.aroots F).toFinset
  let B (i : ℕ) := R (X^(3^i) - X)
  let D (c : Vec d) := R (monicPoly d c)
  have hr (p : P) : (R p).card ≤ p.natDegree :=
    (p.aroots F).toFinset_card_le.trans ((card_roots' _).trans natDegree_map_le)
  have cover : (univ : Finset F) ⊆ (range d).biUnion B ∪ (ir d).biUnion D := by
    intro x _
    let p := minpoly (ZMod 3) x
    have hx := IsIntegral.of_finite (ZMod 3) x
    have hi : Irreducible p := minpoly.irreducible hx
    have hl : p.natDegree ≤ d := (minpoly.natDegree_le x).trans_eq
      (GaloisField.finrank 3 h0)
    rcases hl.eq_or_lt with he | hl
    · let c : Vec d := fun i => p.coeff i
      have hc : p = monicPoly d c := ir_repr d p (minpoly.monic hx) he
      apply mem_union_right
      refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc ▸ hi⟩, ?_⟩
      unfold D R
      rw [← hc, Multiset.mem_toFinset, mem_aroots]
      exact ⟨hi.ne_zero, minpoly.aeval _ _⟩
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨p.natDegree, mem_range.mpr hl, ?_⟩
      have hm := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
      rw [h3] at hm
      exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
        ⟨X_pow_sub_X_ne_zero (Nat.one_lt_pow hi.natDegree_pos.ne' (by decide)),
          minpoly.dvd_iff.mp hm⟩)
  have hb : ((range d).biUnion B).card ≤ ∑ i ∈ range d, 3^i := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => (hr _).trans ?_)
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_X_pow, natDegree_X]
    exact max_le le_rfl (show 0 < 3^i by positivity)
  have ht : ((ir d).biUnion D).card ≤ (ir d).card * d := by
    refine card_biUnion_le.trans ?_
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := ir d) (f := fun c => (D c).card) (g := fun _ => d)
        fun c _ => (hr _).trans (ir_deg_le d c))
  have hcount := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hb ht))
  rw [hF] at hcount
  have hg : (∑ i ∈ range d, 3^i) * 2 + 1 = 3^d := geom_sum_mul_add (2:ℕ) d
  have hnat : 3^d ≤ 2 * d * (ir d).card := by
    rw [mul_assoc, mul_comm d]
    omega
  exact_mod_cast hnat

theorem sq_lb (d : ℕ) (hd : 4 ≤ d) : (3:ℝ)^d ≤ 2 * (d:ℝ) * ((sq d).card:ℝ) := by
  have sub : ir d ⊆ sq d := fun _ hc =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.squarefree⟩
  exact (ir_lb d hd).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity))

end SG

namespace SG
open Polynomial Finset
open scoped Classical

lemma crtCoeff (k : ℕ) (x : Vec k) (i : ℕ) :
    (poly k x).coeff i = if h : i < k then x ⟨i,h⟩ else 0 := by
  let f : P →+ ZMod 3 := ⟨⟨fun a => a.coeff i,coeff_zero _⟩,fun a b => coeff_add _ _ _⟩
  change f (poly k x) = _
  unfold poly
  rw [map_sum]
  change (∑ j : Fin k, (C (x j) * X ^ (j:ℕ)).coeff i) = _
  by_cases hi : i < k
  · rw [dite_eq_left hi, sum_eq_single (⟨i,hi⟩ : Fin k)]
    · simp
    · intro j _ hn
      have hne : (j:ℕ) ≠ i := fun he => hn (Fin.ext he)
      simp [Ne.symm hne]
    · simp
  · rw [dite_eq_right hi]
    apply sum_eq_zero
    intro j _
    have hne : (j:ℕ) ≠ i := by omega
    simp [Ne.symm hne]

lemma crtInj (k : ℕ) : Function.Injective (poly k) := by
  intro a b he
  funext i
  have := congrArg (fun p : P => p.coeff i) he
  simpa [crtCoeff] using this

lemma crtSmall (k : ℕ) (x : Vec k) : poly k x = 0 ∨ (poly k x).natDegree < k := by
  by_cases h : poly k x = 0
  · exact Or.inl h
  right
  by_contra! hn
  have hne := leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree, crtCoeff, dite_eq_right (not_lt.mpr hn)] at hne
  exact hne rfl

lemma crtMonic (d : ℕ) (c : Vec d) : (monicPoly d c).Monic := by
  unfold monicPoly
  rcases crtSmall d c with h | h
  · rw [h, add_zero]
    exact monic_X_pow _
  apply Monic.add_of_left (monic_X_pow d)
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)

lemma crtDeg (d : ℕ) (c : Vec d) : (monicPoly d c).natDegree = d := by
  unfold monicPoly
  rcases crtSmall d c with h | h
  · simp [h]
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using h), natDegree_X_pow]

lemma crtPrime {d : ℕ} {c : Vec d} (hc : c ∈ ir d) : Irreducible (monicPoly d c) :=
  (mem_filter.mp hc).2

lemma crtCop {d : ℕ} {c : Vec d} {Q : P} (hc : c ∈ ir d) (hq : Q ≠ 0)
    (hd : Q.natDegree < d) : IsCoprime (monicPoly d c) Q := by
  apply (crtPrime hc).coprime_iff_not_dvd.mpr
  intro h
  exact hd.not_ge (by simpa [crtDeg] using natDegree_le_of_dvd h hq)

noncomputable def crtN (k l : ℕ) (Q W b p q : P) : ℕ :=
  (@Finset.filter (Vec k × Vec l) (fun x => p ∣ U k l Q W x ∧ q ∣ (U k l Q W x + b))
    (Classical.decPred _) univ).card

lemma crtNsum (k l : ℕ) (Q W b p q : P) :
    (crtN k l Q W b p q : ℝ) = ∑ x : Vec k × Vec l,
      if p ∣ U k l Q W x ∧ q ∣ (U k l Q W x + b) then (1:ℝ) else 0 := by
  rw [sum_boole]
  unfold crtN
  congr 2
  ext
  simp

lemma crtOne (k l d : ℕ) (Q W : P) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (hk : 2 * d + 2 < 3 * min k l) (c : Vec d) (hc : c ∈ ir d) :
    (crtN k l Q W 0 (monicPoly d c) 1 : ℝ) / den k l = (3 : ℝ) ^ (-(d : ℤ)) := by
  have h : (crtN k l Q W 0 (monicPoly d c) 1 : ℝ) =
      (3 : ℝ) ^ ((k : ℤ) + (l : ℤ) - ((monicPoly d c * 1).natDegree : ℤ)) :=
    Conjectures.TwinPrimes.F3ConicCubicBoxPoissonCrt.2.1 k l Q W 0 (monicPoly d c) 1
      (crtMonic d c) monic_one (by rw [mul_one]; exact (crtPrime hc).squarefree)
      isCoprime_one_right (by rw [mul_one]; exact crtCop hc hq hd)
      (by rw [mul_one, crtDeg]; exact hk)
  rw [h, mul_one, crtDeg, den, sub_eq_add_neg, ← Nat.cast_add, zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),
    zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]

lemma crtCt (d : ℕ) (v : P) :
    ct d v = ∑ c ∈ ir d, if monicPoly d c ∣ v then (1:ℝ) else 0 := by
  rw [sum_boole, ir, filter_filter]
  unfold ct
  congr 2
  ext
  simp

lemma first (k l d : ℕ) (Q W : P) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (hk : 2 * d + 2 < 3 * min k l) :
    (∑ x : Vec k × Vec l, ct d (U k l Q W x)) / den k l = wt d := by
  simp only [crtCt]
  rw [sum_comm, sum_div, wt, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  simpa only [crtNsum, one_dvd, and_true] using crtOne k l d Q W hq hd hk c hc


noncomputable def crtV (k l : ℕ) (Q W b : P) {d e : ℕ} (a : Vec d × Vec e) : ℝ :=
  (crtN k l Q W b (monicPoly d a.1) (monicPoly e a.2) : ℝ) / den k l

def crtGood (Q : P) {d e : ℕ} (a : Vec d × Vec e) : Prop :=
  let p := monicPoly d a.1
  let q := monicPoly e a.2
  Squarefree (p * q) ∧ IsCoprime p q ∧ IsCoprime (p * q) Q

lemma crtExpand (k l d e : ℕ) (Q W b : P) :
    (∑ x : Vec k × Vec l, ct d (U k l Q W x) * ct e (U k l Q W x + b)) / den k l =
    ∑ a ∈ ir d ×ˢ ir e, crtV k l Q W b a := by
  unfold crtV
  rw [← sum_div]
  simp only [crtNsum]
  rw [sum_comm (s := ir d ×ˢ ir e)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [crtCt, crtCt, sum_product, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : monicPoly d c ∣ U k l Q W x <;> simp [h]

lemma crtGoodOfNe (d e : ℕ) (Q : P) (hq : Q ≠ 0) (hd : Q.natDegree < d) (he : Q.natDegree < e)
    (c : Vec d) (t : Vec e) (hc : c ∈ ir d) (ht : t ∈ ir e)
    (hne : monicPoly d c ≠ monicPoly e t) : crtGood Q (c,t) := by
  have hp := crtPrime hc
  have hr := crtPrime ht
  have hcop : IsCoprime (monicPoly d c) (monicPoly e t) := by
    refine hp.coprime_iff_not_dvd.mpr fun h => hne ?_
    have hh := hp.associated_of_dvd hr h
    exact (crtMonic d c).normalize_eq_self.symm.trans
      ((normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hh)).trans
        (crtMonic e t).normalize_eq_self)
  exact ⟨squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hp.squarefree, hr.squarefree⟩,
    hcop, (crtCop hc hq hd).mul_left (crtCop ht hq he)⟩

lemma crtEqPair (k l d : ℕ) (Q W b : P) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (hk : 2 * d + 2 < 3 * min k l) (hb : b.natDegree < d) (c : Vec d) (hc : c ∈ ir d) :
    (crtN k l Q W b (monicPoly d c) (monicPoly d c) : ℝ) / den k l =
    if b = 0 then (3:ℝ) ^ (-(d:ℤ)) else 0 := by
  by_cases h : b = 0
  · subst b
    simpa only [ite_true, crtNsum, add_zero, one_dvd, and_true, and_self] using
      crtOne k l d Q W hq hd hk c hc
  rw [ite_eq_right h, crtNsum, sum_eq_zero, zero_div]
  intro x _
  refine ite_eq_right fun hpair => ?_
  exact ((crtPrime hc).coprime_iff_not_dvd.mp (crtCop hc h hb))
    ((dvd_add_right hpair.1).mp hpair.2)

noncomputable def crtDiag (b : P) {d e : ℕ} (a : Vec d × Vec e) : ℝ :=
  if b = 0 ∧ monicPoly d a.1 = monicPoly e a.2 then (3 : ℝ) ^ (-(d : ℤ)) else 0

lemma crtSumDiag (d e : ℕ) (b : P) :
    (∑ a ∈ ir d ×ˢ ir e, crtDiag b a) = if b = 0 ∧ d = e then wt d else 0 := by
  by_cases h : b = 0 ∧ d = e
  · rw [ite_eq_left h]
    obtain ⟨rfl,rfl⟩ := h
    have hi : Function.Injective (monicPoly d) :=
      fun _ _ h => crtInj d (add_left_cancel h)
    rw [sum_product, wt, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun c hc => ?_
    simp only [crtDiag, true_and, hi.eq_iff, sum_ite_eq, ite_eq_left hc]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro a _
  refine ite_eq_right fun hh => h ⟨hh.1, ?_⟩
  exact (crtDeg d a.1).symm.trans ((congrArg natDegree hh.2).trans (crtDeg e a.2))

lemma crtSumMain (d e : ℕ) :
    (∑ _a ∈ ir d ×ˢ ir e, (3 : ℝ) ^ (-((d + e : ℕ) : ℤ))) = wt d * wt e := by
  rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, Nat.cast_add, neg_add,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), wt, wt]
  ring

lemma crtPoint (k l d e : ℕ) (Q W b : P) (hq : Q ≠ 0) (hd : Q.natDegree < d)
    (he : Q.natDegree < e) (hk : 2 * d + 2 < 3 * min k l) (hb : b.natDegree < d)
    (a : Vec d × Vec e) (ha : a ∈ ir d ×ˢ ir e) :
    crtV k l Q W b a ≤ (3:ℝ)^(-((d+e:ℕ):ℤ)) +
      (if crtGood Q a then |crtV k l Q W b a - (3:ℝ)^(-((d+e:ℕ):ℤ))| else 0) + crtDiag b a := by
  obtain ⟨c,t⟩ := a
  obtain ⟨hc,ht⟩ := mem_product.mp ha
  by_cases hn : monicPoly d c = monicPoly e t
  · have h : crtV k l Q W b (c,t) = crtDiag b (c,t) := by
      simp only [crtV, crtDiag, ← hn, and_true, crtEqPair k l d Q W b hq hd hk hb c hc]
    refine h.le.trans (le_add_of_nonneg_left (add_nonneg (by positivity) ?_))
    split <;> positivity
  rw [ite_eq_left (crtGoodOfNe d e Q hq hd he c t hc ht hn)]
  refine (sub_le_iff_le_add'.mp (le_abs_self _)).trans (le_add_of_nonneg_right ?_)
  unfold crtDiag
  split <;> positivity

lemma second (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k l d e : ℕ) (Q W b : P),
    Q ≠ 0 → Q.natDegree < d → Q.natDegree < e → 2 * d + 2 < 3 * min k l → b.natDegree < d →
    (∑ x : Vec k × Vec l, ct d (U k l Q W x) * ct e (U k l Q W x + b)) / den k l ≤
    wt d * wt e + L * (3:ℝ)^(((-((d+e):ℤ) + ((d+e-k:ℕ):ℤ) + ((d+e-l:ℕ):ℤ)):ℝ) + ε * ((d+e:ℕ):ℝ))
      + (if b = 0 ∧ d = e then wt d else 0) := by
  obtain ⟨L, hL, hcrt⟩ := Conjectures.TwinPrimes.F3ConicCubicBoxPoissonCrt.2.2 ε he
  refine ⟨L, hL, ?_⟩
  intro k l d e Q W b hq hd ht hk hb
  rw [crtExpand]
  refine (sum_le_sum (crtPoint k l d e Q W b hq hd ht hk hb)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, crtSumDiag, crtSumMain, ← sum_filter]
  refine add_le_add_left ?_ _
  refine add_le_add_right ?_ _
  refine (sum_le_sum_of_subset_of_nonneg (t := univ.filter (crtGood Q))
    (filter_subset_filter _ (subset_univ _)) (fun _ _ _ => abs_nonneg _)).trans ?_
  exact hcrt k l d e Q W b

end SG

namespace SG
open Polynomial Finset
open scoped Classical

lemma qstar_ne (C : ℕ) : QstarOf C ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro d _
  apply Finset.lcm_ne_zero_iff.mpr
  intro x _
  apply pow_ne_zero
  have hz : (poly d x).coeff d = 0 := by
    let f : P →+ ZMod 3 := ⟨⟨fun a => a.coeff d, coeff_zero _⟩,fun a b => coeff_add _ _ _⟩
    change f (poly d x) = _
    unfold poly
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change (Polynomial.C (x i) * X^(i:ℕ)).coeff d = 0
    simp [show d ≠ (i:ℕ) by omega]
  intro hm
  have h := congrArg (fun p : P => p.coeff d) hm
  simp [monicPoly,hz] at h

def expo (ε : ℝ) (k l d e : ℕ) : ℝ :=
  (((-((d+e):ℤ) + ((d+e-k:ℕ):ℤ) + ((d+e-l:ℕ):ℤ)):ℝ) + ε * ((d+e:ℕ):ℝ))

lemma band_params (D n N r k l K q h : ℕ)
    (hD : 100 ≤ D) (hn : 100 * D * (K+q+h+10) ≤ n)
    (hr : r = n / (100*D) ∨ r = n / (100*D) + 1)
    (hN : N = n + r - 1)
    (hs : 2 * (n+r) / 3 ≤ k+l+K)
    (ht : k ≤ l + K) (hu : l ≤ k + K)
    (hm : 3 * max k l ≤ N) :
    4 ≤ r ∧ r ≤ n ∧
    (band D n N).card ≤ 2*n ∧
    (∃ d ∈ band D n N, 4 ≤ d ∧ d ≤ n) ∧
    (∀ d ∈ band D n N, q < d ∧ r + h < d ∧ 2*d + 2 < 3 * min k l) ∧
    ∀ d ∈ band D n N, ∀ e ∈ band D n N,
      expo (1 / (4*(D:ℝ))) k l d e ≤ -(1/(D:ℝ))*(n:ℝ) := by
  have hd : 0 < 100*D := by omega
  have hx : K+q+h+10 ≤ n/(100*D) := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  have hy := Nat.div_mul_le_self n (100*D)
  have hz : n/(100*D)*100 ≤ n := le_trans (Nat.mul_le_mul_left _ (by omega : 100 ≤ 100*D)) hy
  have hr4 : 4 ≤ r := by omega
  have hrn : r ≤ n := by omega
  have mn : 100 ≤ n := by omega
  have ha : (1 / (D:ℝ))*n ≤ (n:ℝ)/100 := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hD)
  have hb : (2:ℝ)*((K:ℝ)+q+h+10) ≤ (1 / (D:ℝ))*n := by
    have hh : D*(2*(K+q+h+10)) ≤ n := by
      rw [← mul_assoc, mul_comm D]
      exact le_trans (Nat.mul_le_mul_right _ (by omega : 2*D ≤ 100*D)) hn
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hh
  have hy' : (100:ℝ) ≤ n := by exact_mod_cast mn
  let t := (1/3 - 1/(D:ℝ))*(n:ℝ)
  have htp : 0 ≤ t := by unfold t; linarith
  have htl := Nat.floor_le htp
  have htg := Nat.lt_floor_add_one t
  have ht4 : 4 ≤ ⌊t⌋₊ := Nat.le_floor (by unfold t; push_cast; linarith)
  have htn : ⌊t⌋₊ ≤ n := by
    have hle : t ≤ n := by unfold t; linarith [(show (0 : ℝ) ≤ K by positivity),
      (show (0 : ℝ) ≤ q by positivity),(show (0 : ℝ) ≤ h by positivity)]
    exact_mod_cast htl.trans hle
  have hmem : ⌊t⌋₊ ∈ band D n N := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,htl⟩
    unfold t at htg
    linarith [(show (0 : ℝ) ≤ K by positivity),
      (show (0 : ℝ) ≤ q by positivity),(show (0 : ℝ) ≤ h by positivity)]
  have hc : (band D n N).card ≤ 2*n := by
    apply le_trans (card_filter_le _ _)
    rw [card_range]
    omega
  have hdb (d : ℕ) (hh : d ∈ band D n N) : 3*n ≤ 10*d ∧
      3*d + 3*(K+q+h+10) ≤ n ∧ (d:ℝ) ≤ t := by
    have hL := (mem_filter.mp hh).2.1
    have hU := (mem_filter.mp hh).2.2
    refine ⟨?_,?_,hU⟩
    · have : 3*(n:ℝ) ≤ 10*d := by linarith
      exact_mod_cast this
    · have : 3*(d:ℝ)+3*((K:ℝ)+q+h+10) ≤ n := by linarith [show (0:ℝ) ≤ K by positivity,show (0:ℝ) ≤ q by positivity, show (0:ℝ) ≤ h by positivity]
      exact_mod_cast this
  refine ⟨hr4,hrn,hc,⟨_,hmem,ht4,htn⟩,?_,?_⟩
  · intro d hh
    obtain ⟨hl,hi,_⟩ := hdb d hh
    exact ⟨by omega,by omega, by omega⟩
  intro d hd' e he
  obtain ⟨hld,hud,hdt⟩ := hdb d hd'
  obtain ⟨hle,hue,het⟩ := hdb e he
  have hkl : k ≤ d+e := by omega
  have hll : l ≤ d+e := by omega
  have hkll : 2*(n:ℝ) ≤ 3*((k:ℝ)+l+K)+2 := by
    exact_mod_cast (show 2*n ≤ 3*(k+l+K)+2 by omega)
  have hd0 : (0:ℝ) < D := by positivity
  have heq : 1/(4*(D:ℝ)) = (1 / (D:ℝ))/4 := by ring
  have hsum : (d:ℝ)+e ≤ n := by exact_mod_cast (show d+e ≤ n by omega)
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (D:ℝ) by positivity)
  unfold expo
  rw [heq]
  push_cast [hkl,hll]
  unfold t at hdt het
  linarith [(show (0 : ℝ) ≤ K by positivity),
    (show (0 : ℝ) ≤ q by positivity),(show (0 : ℝ) ≤ h by positivity)]

end SG

namespace SG
open Filter

private theorem decay_three {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (B : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, B * (n:ℝ)^k * (3:ℝ)^(-a * (n:ℝ)) ≤ ε := by
  have ht : (3:ℝ)^(-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity) ht).const_mul B
  rw [mul_zero] at h
  simpa only [← mul_assoc, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    using h.eventually_le_const hε

theorem absorb (D : ℕ) (hD : 0 < D) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (16 * (n:ℝ)^4 * L * (3:ℝ)^(-(1/(D:ℝ)) * (n:ℝ)) ≤ 1/100000) ∧
      (∀ r : ℕ, n / (100 * D) ≤ r → r ≤ n →
        128 * (n:ℝ)^2 * (3:ℝ)^((r+2)/3:ℕ) ≤ (3:ℝ)^r * (3:ℝ)^(-c * (n:ℝ))) := by
  let c := 1 / (1000 * (D:ℝ))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, eventually_atTop.mp ?_⟩
  have h₁ := decay_three (by positivity : 0 < 1/(D:ℝ))
    (by positivity : 0 < 1/100000/L) 16 4
  have h₂ := decay_three hc (by norm_num : (0:ℝ) < 1) 128 2
  filter_upwards [h₁, h₂, eventually_ge_atTop (2000 * D)] with n hl hq hn
  constructor
  · rw [mul_right_comm _ L]
    exact (le_div_iff₀ hL).mp hl
  intro r hr _
  rw [neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul] at hq
  have hgap : c * n + (↑((r+2)/3:ℕ) : ℝ) ≤ (r:ℝ) + -c * n := by
    have hr' : (n:ℝ) < (r+1:ℝ) * (100 * D) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 100 * D)).mp
        (Nat.lt_succ_of_le hr)
    have hn' : 2000 * (D:ℝ) ≤ n := by exact_mod_cast hn
    have hd : (D:ℝ) * (3 * (↑((r+2)/3:ℕ) : ℝ)) ≤ (D:ℝ) * (r+2) := by
      exact_mod_cast Nat.mul_le_mul_left D (Nat.mul_div_le (r+2) 3)
    unfold c
    field_simp
    linarith only [hn', hr', hd]
  apply (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (3:ℝ)^((r+2)/3:ℕ))).trans
  rw [← Real.rpow_natCast _ r, ← Real.rpow_natCast _ ((r+2)/3:ℕ),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 3), ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap

end SG

namespace SG

open Finset
open scoped Classical

set_option maxHeartbeats 800000 in
theorem variance {ι κ β : Type} [Fintype ι] (f : ι → ℝ) (g : κ → ι → ℝ)
    (tag : κ → β) (S : Finset κ) (a b D : ℝ) (hD : D = (Fintype.card ι : ℝ))
    (hpos : 0 < D) (hb : 0 ≤ b) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (ha : (∑ x, f x) / D = a) (ha0 : 7 / 10000 ≤ a)
    (hbad : ∀ u ∈ S, (∑ x, f x * g u x) / D < 3 / 4 * a)
    (hmean : ∀ u ∈ S, (∑ x, g u x) / D = 1)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, (∑ x, g u x * g v x) / D ≤
      1 + 1 / 100000 + (if tag u = tag v then b else 0))
    (B : ℕ) (hB : ∀ u ∈ S, (S.filter (fun v => tag u = tag v)).card ≤ B) :
    (S.card : ℝ) * a ≤ 32 * b * (B : ℝ) := by
  have hap : 0 < a := by linarith only [ha0]
  have hs : (∑ x, f x) = a * D := (div_eq_iff hpos.ne').mp ha
  let F (x : ι) := ∑ u ∈ S, (1 - g u x)
  have hlow : (S.card : ℝ) * (a * D / 4) ≤ ∑ x, f x * F x := by
    simp only [F, mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u hu => ?_
    simp only [mul_sub, mul_one, sum_sub_distrib, hs]
    linarith only [(div_lt_iff₀ hpos).mp (hbad u hu)]
  have hcov (u : κ) (hu : u ∈ S) (v : κ) (hv : v ∈ S) :
      ∑ x, (1 - g u x) * (1 - g v x) ≤
        (1 / 100000 + (if tag u = tag v then b else 0)) * D := by
    have he (x : ι) : (1 - g u x) * (1 - g v x) = g u x * g v x - g u x - g v x + 1 := by
      ring
    simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← hD, (div_eq_iff hpos.ne').mp (hmean u hu), (div_eq_iff hpos.ne').mp (hmean v hv)]
    linarith only [(div_le_iff₀ hpos).mp (hpair u hu v hv)]
  have hupper : (∑ x, F x ^ 2) ≤
      (S.card : ℝ) * (((S.card : ℝ) * (1 / 100000) + (B : ℝ) * b) * D) := by
    simp only [F, pow_two, sum_mul_sum]
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu => ?_
    rw [sum_comm]
    refine (sum_le_sum (hcov u hu)).trans ?_
    rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB u hu)) hb) _) hpos.le
  have hf2 : (∑ x, f x ^ 2) = a * D := by
    rw [← hs]
    refine sum_congr rfl fun x _ => ?_
    rcases hf x with h | h <;> simp only [h] <;> norm_num
  have hcs := sum_mul_sq_le_sq_mul_sq univ f F
  rw [hf2] at hcs
  by_cases hz : S.card = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    positivity
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hbound : (S.card : ℝ) * a / 16 ≤ (S.card : ℝ) * (1 / 100000) + (B : ℝ) * b := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos hN hap) (sq_pos_of_pos hpos))
    calc
      _ = ((S.card : ℝ) * (a * D / 4)) ^ 2 := by ring
      _ ≤ (∑ x, f x * F x) ^ 2 :=
        pow_le_pow_left₀ (mul_pos hN (div_pos (mul_pos hap hpos) (by norm_num))).le hlow _
      _ ≤ a * D * ∑ x, F x ^ 2 := hcs
      _ ≤ _ := (mul_le_mul_of_nonneg_left hupper (mul_pos hap hpos).le).trans_eq (by ring)
  linarith only [hbound, mul_le_mul_of_nonneg_left ha0 hN.le]

end SG

namespace SG
open Polynomial Finset
open scoped Classical

lemma mass_lb (n : ℕ) (J : Finset ℕ)
    (hw : ∃ d ∈ J, 4 ≤ d ∧ d ≤ n) : 1 ≤ 2*(n:ℝ)*mass J := by
  obtain ⟨d,hd,h4,hdn⟩ := hw
  have pos (i : ℕ) : 0 ≤ wt i := by unfold wt; positivity
  have hm : wt d ≤ mass J := single_le_sum (fun i _ => pos i) hd
  calc
    (1:ℝ) ≤ 2*d*wt d := by
      unfold wt
      rw [zpow_neg, zpow_natCast, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact ir_lb d h4
    _ ≤ 2*n*mass J := mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hdn) (by norm_num))
        hm (pos _) (by positivity)

lemma row_first {ι : Type} [Fintype ι] (V : ι → P) (J : Finset ℕ) (D : ℝ)
    (hm : 0 < mass J) (hf : ∀ d ∈ J, (∑ x, ct d (V x)) / D = wt d) :
    (∑ x, row J (V x)) / D = 1 := by
  unfold row
  rw [← mul_sum,sum_comm,mul_div_assoc, Finset.sum_div]
  rw [sum_congr rfl hf]
  exact one_div_mul_cancel hm.ne'

lemma row_second {ι : Type} [Fintype ι] (V W : ι → P) (J : Finset ℕ)
    (D E : ℝ) (b : Prop) (hm : 0 < mass J)
    (hsize : (J.card:ℝ)^2 * E ≤ (mass J)^2 / 100000)
    (hf : ∀ d ∈ J, ∀ e ∈ J,
     (∑ x, ct d (V x) * ct e (W x)) / D ≤ wt d * wt e + E + (if b ∧ d=e then wt d else 0)) :
    (∑ x, row J (V x) * row J (W x)) / D ≤
      1 + 1 / 100000 + (if b then 1 / mass J else 0) := by
  let T (d e : ℕ) := (∑ x, ct d (V x) * ct e (W x)) / D
  have hmul (x : ι) : row J (V x) * row J (W x) =
      (∑ d ∈ J, ∑ e ∈ J, ct d (V x) * ct e (W x)) / (mass J)^2 := by
    unfold row
    rw [← sum_mul_sum]
    ring
  have heq : (∑ x, row J (V x) * row J (W x)) / D =
      (∑ d ∈ J, ∑ e ∈ J, T d e) / (mass J)^2 := by
    simp_rw [hmul]
    rw [← sum_div,div_right_comm,sum_comm]
    simp only [T,Finset.sum_div]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
  rw [heq,div_le_iff₀ (by positivity)]
  have he : ∑ d ∈ J, ∑ e ∈ J, (if b ∧ d=e then wt d else 0) =
      if b then mass J else 0 := by
    by_cases hb : b
    · rw [ite_eq_left hb]
      unfold mass
      apply sum_congr rfl
      intro d hd
      simp [hb,hd]
    · simp [hb]
  have ht : (∑ d ∈ J, ∑ e ∈ J, T d e) ≤
      ∑ d ∈ J, ∑ e ∈ J, (wt d * wt e + E + (if b ∧ d=e then wt d else 0)) :=
    sum_le_sum fun d hd => sum_le_sum fun e he => hf d hd e he
  apply ht.trans
  simp only [sum_add_distrib,he,← sum_mul_sum,sum_const,nsmul_eq_mul]
  change mass J * mass J + ↑J.card * (↑J.card * E) + _ ≤ _
  by_cases hb : b
  · rw [ite_eq_left hb,ite_eq_left hb]
    have hi : 1 / mass J * (mass J)^2 = mass J := by field_simp
    linarith
  · rw [ite_eq_right hb,ite_eq_right hb]
    linarith

lemma small_total (n : ℕ) (J : Finset ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hJ : J.card ≤ 2*n) (hm : 1 ≤ 2*(n:ℝ)*mass J)
    (he : 16*(n:ℝ)^4*E ≤ 1/100000) :
    (J.card:ℝ)^2 * E ≤ (mass J)^2 / 100000 := by
  have hn : 0 < (n:ℝ) := by
    by_contra! hz
    have : (n:ℝ) = 0 := le_antisymm hz (by positivity)
    simp [this] at hm
    linarith
  have hl : (J.card:ℝ) ≤ 2*n := by exact_mod_cast hJ
  apply le_of_mul_le_mul_left _ (show 0 < (2*(n:ℝ))^2 by positivity)
  calc
    _ ≤ (2*(n:ℝ))^2*((2*n)^2*E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hl 2) hE) (by positivity)
    _ = 16*(n:ℝ)^4*E := by ring
    _ ≤ 1/100000 := he
    _ ≤ _ := by nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 2*(n:ℝ)*mass J) |>.mpr hm]

end SG

namespace SG

open Finset Polynomial
open scoped Classical

lemma Uplus (k l : ℕ) (Q W a : P) (x : Vec k × Vec l) :
    U k l Q W x + a = U k l Q (W+a) x := add_right_comm _ _ _

lemma Udiff (k l : ℕ) (Q W a b : P) (x : Vec k × Vec l) :
    U k l Q W x + b = U k l Q (W+a) x + (b-a) := by
  unfold U
  abel

lemma row_mean (k l : ℕ) (Q W a : P) (J : Finset ℕ) (hq : Q ≠ 0)
    (hh : ∀ d ∈ J, Q.natDegree < d ∧ 2*d+2 < 3*min k l)
    (hm : 0 < mass J) :
    (∑ x, row J (U k l Q W x + a)) / den k l = 1 := by
  apply row_first _ _ _ hm
  intro d hd
  simp_rw [Uplus]
  exact first k l d Q (W+a) hq (hh d hd).1 (hh d hd).2

def Off (ε L : ℝ) : Prop :=
    ∀ (k l d e : ℕ) (Q W b : P),
    Q ≠ 0 → Q.natDegree < d → Q.natDegree < e → 2 * d + 2 < 3 * min k l → b.natDegree < d →
    (∑ x : Vec k × Vec l, ct d (U k l Q W x) * ct e (U k l Q W x + b)) / den k l ≤
    wt d * wt e + L * (3:ℝ)^(expo ε k l d e) + (if b = 0 ∧ d = e then wt d else 0)

lemma lift_error (T w L u v z : ℝ) (p q : Prop) [Decidable p] [Decidable q]
    (he : p ↔ q) (hT : T ≤ w + L * (3:ℝ)^u + (if p then z else 0))
    (hL : 0 < L) (huv : u ≤ v) : T ≤ w + L * (3:ℝ)^v + (if q then z else 0) := by
  have hz : (if p then z else (0:ℝ)) = (if q then z else 0) := by
    by_cases h : p
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]
  rw [hz] at hT
  exact hT.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) huv) hL.le)
    _) _)

set_option maxHeartbeats 500000 in
lemma row_pair (k l : ℕ) (Q W a b : P) (J : Finset ℕ) (hq : Q ≠ 0)
    (L ε E : ℝ) (hL : 0 < L) (hoff : Off ε L)
    (hh : ∀ d ∈ J, Q.natDegree < d ∧ (b-a).natDegree < d ∧ 2*d+2 < 3*min k l)
    (hm : 0 < mass J) (hsize : (J.card:ℝ)^2*(L*(3:ℝ)^E) ≤ (mass J)^2/100000)
    (hex : ∀ d ∈ J, ∀ e ∈ J, expo ε k l d e ≤ E) :
    (∑ x, row J (U k l Q W x + a) * row J (U k l Q W x + b)) / den k l ≤
      1 + 1/100000 + (@ite ℝ (a=b) (Classical.propDecidable _) (1 / mass J) 0) := by
  refine row_second (fun x => U k l Q W x + a) (fun x => U k l Q W x + b)
    J (den k l) _ (a=b) hm hsize ?_
  intro d hd e he
  have ht := hoff k l d e Q (W+a) (b-a) hq (hh d hd).1 (hh e he).1
    (hh d hd).2.2 (hh d hd).2.1
  have hi : (b-a = 0) ↔ a=b := sub_eq_zero.trans eq_comm
  have ht' : (∑ x, ct d (U k l Q W x + a) * ct e (U k l Q W x + b)) / den k l =
      (∑ x, ct d (U k l Q (W+a) x) * ct e (U k l Q (W+a) x + (b-a))) / den k l := by
    apply congrArg (· / den k l)
    refine sum_congr rfl (fun x _ => congrArg₂ (· * ·)
      (congrArg (ct d) (Uplus k l Q W a x)) (congrArg (ct e) (Udiff k l Q W a b x)))
  refine le_of_eq_of_le ht' ?_
  refine @lift_error _ (wt d * wt e) L (expo ε k l d e) E (wt d) (b-a = 0 ∧ d=e) (a=b ∧ d=e) inferInstance
    (@instDecidableAnd (a=b) (d=e) (Classical.propDecidable _) inferInstance)
    (and_congr_left' hi) ht hL (hex d hd e he)

lemma row_finish (n r : ℕ) (S : Finset (Vec r)) (J : Finset ℕ) (a c : ℝ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (ha : 7/10000 ≤ a) (hm : 1 ≤ 2*(n:ℝ)*mass J)
    (hs : (S.card:ℝ)*a ≤ 32*(1/mass J)*((3 ^ ((r+2)/3):ℕ):ℝ))
    (he : 128*(n:ℝ)^2 * (3:ℝ)^((r+2)/3:ℕ) ≤ (3:ℝ)^r * (3:ℝ)^(-c * (n:ℝ))) :
    (S.card:ℝ) / ((sq r).card:ℝ) ≤ 1 * (3:ℝ)^(-c*(n:ℝ)) / a := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm' : 0 < mass J := pos_of_mul_pos_right (by linarith only [hm] : 0 < 2*(n:ℝ)*mass J)
    (by positivity)
  have hs' := sq_lb r hr
  have hg : (0:ℝ) < (sq r).card := pos_of_mul_pos_right ((by positivity : 0 < (3:ℝ)^r).trans_le hs') (by positivity)
  have ha' : 0 < a := by linarith
  have hq : 1/mass J ≤ 2*n := (div_le_iff₀ hm').mpr hm
  have hu : (3:ℝ)^r ≤ (2*n)*((sq r).card:ℝ) := hs'.trans (by gcongr)
  push_cast at hs
  rw [one_mul,div_le_div_iff₀ hg ha']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(n:ℝ))
  calc
    _ ≤ 2*(n:ℝ) * (32*(2*n)*(3:ℝ)^((r+2)/3:ℕ)) := by
      apply mul_le_mul_of_nonneg_left (hs.trans _) (by positivity)
      gcongr
    _ = 128*(n:ℝ)^2 * (3:ℝ)^((r+2)/3:ℕ) := by ring
    _ ≤ _ := he
    _ ≤ 2*(n:ℝ)*((sq r).card:ℝ) * (3:ℝ)^(-c*(n:ℝ)) := by gcongr
    _ = _ := by ring
end SG

namespace SG
open Finset Polynomial
open scoped Classical

lemma evaluate (k l r : ℕ) (h Q W : P) (J : Finset ℕ) (f : Vec k × Vec l → ℝ) (a : ℝ)
    (S : Finset (Vec r)) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (ha : (∑ x, f x)/den k l=a) (ha0 : 7/10000 ≤ a)
    (hbad : ∀ u ∈ S, (∑ x, f x * row J (U k l Q W x + shift r h u))/den k l < 3/4*a)
    (hq : Q ≠ 0) (hh : h ≠ 0)
    (hB : ∀ d ∈ J, Q.natDegree < d ∧ r+h.natDegree < d ∧ 2*d+2 < 3*min k l)
    (ε L E : ℝ) (hl : 0 < L) (hoff : Off ε L)
    (hex : ∀ d ∈ J, ∀ e ∈ J, expo ε k l d e ≤ E)
    (hsize : (J.card:ℝ)^2*(L*3^E) ≤ (mass J)^2/100000) (hm : 0 < mass J) :
    (S.card:ℝ)*a ≤ 32*(1/mass J)*((3 ^ ((r+2)/3):ℕ):ℝ) := by
  let g := fun u x => row J (U k l Q W x + shift r h u)
  have hden : den k l = (Fintype.card (Vec k × Vec l):ℝ) := by
    simp [den,Vec,ZMod.card,pow_add]
  refine variance f g (shift r h) S a (1/mass J) (den k l) hden (by unfold den;positivity)
    (by positivity) hf ha ha0 hbad ?_ ?_ (3^((r+2)/3)) ?_
  · intro u _
    exact row_mean k l Q W (shift r h u) J hq (fun d hd => ⟨(hB d hd).1,(hB d hd).2.2⟩) hm
  · intro u _ v _
    exact row_pair k l Q W (shift r h u) (shift r h v) J hq L ε E hl hoff
      (fun d hd => ⟨(hB d hd).1, (shift_small r h v u).trans_lt ((hB d hd).2.1), (hB d hd).2.2⟩)
      hm hsize hex
  · intro u _
    refine le_trans (Finset.card_le_card ?_) (fibre r h hh (shift r h u) S)
    intro v hv
    simp only [mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.symm⟩

set_option maxHeartbeats 2000000 in
theorem g3 : G3 := by
  intro C K h _ hh
  let D := 10^30*(C+1)
  have hd : 100 ≤ D := by unfold D; omega
  have hdp : (0:ℝ)<D := by exact_mod_cast (by omega : 0 < D)
  let ε := 1 / (4*(D:ℝ))
  obtain ⟨L,hL,hOff⟩ := second ε (by unfold ε; positivity)
  obtain ⟨c,hc,n₀,habs⟩ := absorb D (by omega) L hL
  refine ⟨c,1,max n₀ (100*D*(K+(QstarOf C).natDegree+h.natDegree+10)),hc,by norm_num,?_⟩
  intro n r hn hr _ k l W N Q isV isA hs ht hu _ hmax delta p1 f1 f0 hf a ha Omega
  have heq : 10^32*(C+1)=100*D := by unfold D; ring
  rw [heq] at hr
  obtain ⟨hr4,hrn,hcard,hmem,hB,hx⟩ :=
    band_params D n N r k l K Q.natDegree h.natDegree hd
      (le_of_max_le_right hn) hr rfl hs ht hu (by omega)
  let J := band D n N
  have hm : 1 ≤ 2*(n:ℝ)*mass J := mass_lb n J hmem
  have hp : 0 < mass J := pos_of_mul_pos_right
    (by linarith only [hm] : 0 < 2*(n:ℝ)*mass J) (by positivity)
  obtain ⟨he,hend⟩ := habs n (le_of_max_le_left hn)
  let E : ℝ := -(1/(D:ℝ))*(n:ℝ)
  have hsize := small_total n J (L*(3:ℝ)^E) (by positivity) hcard hm
    (by rw [← mul_assoc]; exact he)
  have hmp : p1 = mass J := by
    unfold mass J band
    rw [Finset.sum_filter]
    rfl
  have hrow (v : P) : f1 v = row J v := by
    unfold f1
    rw [hmp]
    unfold row J band
    rw [Finset.sum_filter]
    rfl
  let f := fun x : Vec k × Vec l => f0 (U k l Q W x)
  let S := @Finset.filter (Vec r)
    (fun u => (∑ x, f x * f1 (U k l Q W x + shift r h u)) / den k l < 3/4*a)
    (Classical.decPred _) Omega
  have hb : ∀ u ∈ S, (∑ x, f x * row J (U k l Q W x + shift r h u))/den k l < 3/4*a := by
    intro u hu'
    simp only [S, Finset.mem_filter] at hu'
    simp_rw [← hrow]
    exact hu'.2
  have hx' := evaluate k l r h Q W J f a S (fun x => hf x.1 x.2)
    rfl ha hb (qstar_ne C) hh hB ε L E hL hOff hx hsize hp
  exact row_finish n r S J a c hr4 hrn ha hm hx' (hend r (by omega) hrn)

end SG


theorem Conjectures.TwinPrimes.F3ConicSubgroupParsevalPairing : ((
  let poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial (ZMod 3) := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → ZMod 3)).lcm (fun c => (monicPoly d c) ^ 3));
  (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) [Fintype H] (F₀ F₁ : G → ℝ),
    (∀ u : G, F₀ u = 0 ∨ F₀ u = 1) →
    let α : ℝ := (∑ u : G, F₀ u) / (Fintype.card G : ℝ);
    let Z : H → ℝ := fun w => (∑ u : G, F₀ u * F₁ (u + (w : G))) / (Fintype.card G : ℝ);
    let meanZ : ℝ := (∑ w : H, Z w) / (Fintype.card H : ℝ);
    let F₁hat0 : G → ℝ := fun c => (∑ y : H, F₁ (c + (y : G))) / (Fintype.card H : ℝ);
    ((meanZ - α) ^ 2 ≤ α * ((∑ c : G, (F₁hat0 c - 1) ^ 2) / (Fintype.card G : ℝ))) ∧
    (∀ (M : ℝ), 0 ≤ M →
      (∀ γ : H → ℂ, γ 0 = 1 → (∀ x y : H, γ (x + y) = γ x * γ y) → (∀ x : H, ‖γ x‖ = 1) →
        (∃ x : H, γ x ≠ 1) →
        ((∑ c : G, ‖((Fintype.card H : ℂ)⁻¹ * ∑ y : H, (F₁ (c + (y : G)) : ℂ) * star (γ y))‖ ^ 2) /
          (Fintype.card G : ℝ)) ≤ M) →
      ((∑ w : H, (Z w - meanZ) ^ 2) / (Fintype.card H : ℝ)) ≤ α * M)) ∧
  (∀ (L_r : ℕ) (h : Polynomial (ZMod 3)), h ≠ 0 →
    3 ^ (L_r - (L_r + 2) / 3) ≤
      (@Finset.image (Fin L_r → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _)
        (fun p => Polynomial.derivative (poly L_r p * h)) Finset.univ).card) ∧
  (∀ (C K_gap : ℕ) (h : Polynomial (ZMod 3)), 1 ≤ C → h ≠ 0 →
    ∃ (c₂ A₂ : ℝ) (n₀ : ℕ), 0 < c₂ ∧ 0 < A₂ ∧
      ∀ (n r : ℕ), n₀ ≤ n →
        (r = n / (10 ^ 32 * (C + 1)) ∨ r = n / (10 ^ 32 * (C + 1)) + 1) →
        ¬(3 ∣ n + r) →
        ∀ (k₁ k₂ : ℕ) (U₀ : Polynomial (ZMod 3)),
          let N : ℕ := n + r - 1;
          let Qstar : Polynomial (ZMod 3) := QstarOf C;
          let isV : Polynomial (ZMod 3) → Prop :=
            fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
          let isA : Polynomial (ZMod 3) → Prop :=
            fun U => isV (U - Polynomial.derivative (Polynomial.X ^ (n + r)));
          (2 * (n + r)) / 3 ≤ k₁ + k₂ + K_gap →
          k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
          isA U₀ → 3 * Qstar.natDegree + 3 * max k₁ k₂ ≤ N →
          let delta : ℝ := (1 : ℝ) / ((10 ^ 30 * (C + 1) : ℕ) : ℝ);
          let p₁ : ℝ :=
            ∑ d ∈ Finset.range (N + 1),
              if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
                (((@Finset.filter (Fin d → ZMod 3)
                  (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ).card : ℝ) *
                  (3 : ℝ) ^ (-(d : ℤ)))
              else 0;
          let f₁ : Polynomial (ZMod 3) → ℝ := fun V =>
            (1 / p₁) * ∑ d ∈ Finset.range (N + 1),
              if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
                ((@Finset.filter (Fin d → ZMod 3)
                  (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V)
                  (Classical.decPred _) Finset.univ).card : ℝ)
              else 0;
          ∀ (f₀ : Polynomial (ZMod 3) → ℝ),
            (∀ X : Fin k₁ → ZMod 3, ∀ Y : Fin k₂ → ZMod 3,
              let U := U₀ + Qstar ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
              f₀ U = 0 ∨ f₀ U = 1) →
            let α : ℝ :=
              (∑ xy : (Fin k₁ → ZMod 3) × (Fin k₂ → ZMod 3),
                f₀ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3))) /
                ((3 : ℝ) ^ (k₁ + k₂));
            (7 / 10000 : ℝ) ≤ α →
            let Omega : Finset (Fin r → ZMod 3) :=
              @Finset.filter (Fin r → ZMod 3) (fun c => Squarefree (monicPoly r c))
                (Classical.decPred _) Finset.univ;
            (((@Finset.filter (Fin r → ZMod 3)
                (fun πc =>
                  let bπ : Polynomial (ZMod 3) := Polynomial.derivative (monicPoly r πc * h);
                  let Zπ : ℝ :=
                    (∑ xy : (Fin k₁ → ZMod 3) × (Fin k₂ → ZMod 3),
                      let U := U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
                      f₀ U * f₁ (U + bπ)) / ((3 : ℝ) ^ (k₁ + k₂));
                  Zπ < (3 / 4 : ℝ) * α)
                (Classical.decPred _) Omega).card : ℝ) / (Omega.card : ℝ))
              ≤ A₂ * (3 : ℝ) ^ (-c₂ * (n : ℝ)) / α)
)) := by
  exact ⟨SG.g1,SG.g2,SG.g3⟩
