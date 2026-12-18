import Mathlib

open Polynomial Finset

namespace AxisDensity
section
variable {K : Type} [Field K]

noncomputable def poly (k : ℕ) (c : Fin k → K) : K[X] :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

noncomputable def monicPoly (k : ℕ) (c : Fin k → K) : K[X] :=
  Polynomial.X ^ k + poly k c

theorem poly_coeff (k : ℕ) (c : Fin k → K) (i : Fin k) :
    (poly k c).coeff (i:ℕ) = c i := by
  unfold poly
  change lcoeff K (i:ℕ) _ = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, Fin.val_inj]
  simp

theorem poly_deg (k : ℕ) (c : Fin k → K) : (poly k c).degree < ↑k := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  unfold poly
  change lcoeff K j _ = _
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  rw [lcoeff_apply, coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem poly_of_deg {k : ℕ} {p : K[X]} (h : p.degree < ↑k) :
    poly k (fun i => p.coeff (i:ℕ)) = p := by
  ext i
  by_cases hi : i < k
  · exact poly_coeff k (fun i => p.coeff (i:ℕ)) ⟨i,hi⟩
  · rw [(degree_lt_iff_coeff_zero _ _).mp (poly_deg k _) i (by omega),
      (degree_lt_iff_coeff_zero _ _).mp h i (by omega)]

theorem poly_injective (k : ℕ) : Function.Injective (poly (K := K) k) := by
  intro u v h
  funext i
  rw [← poly_coeff k u i, ← poly_coeff k v i, h]

theorem monicPoly_injective (k : ℕ) : Function.Injective (monicPoly (K := K) k) := by
  intro u v h
  exact poly_injective k (add_left_cancel h)

theorem monic_pair {d : ℕ} {p : K[X]} :
    (∃ c : Fin d → K, monicPoly d c = p) ↔ p.Monic ∧ p.natDegree = d := by
  constructor
  · rintro ⟨c,rfl⟩
    have hd : (poly d c).degree < ((X:K[X])^d).degree := by
      rw [degree_X_pow]; exact poly_deg _ _
    exact ⟨(monic_X_pow d).add_of_left hd, natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt hd).trans (degree_X_pow _))⟩
  · rintro ⟨hm,hdeg⟩
    have hd : p.degree = (d : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero,hdeg]
    have hu : (p-X^d).degree < ↑d := (degree_sub_lt_left
      (hd.trans (degree_X_pow d).symm) hm.ne_zero (hm.trans (monic_X_pow d).symm)).trans_eq hd
    exact ⟨fun i => (p-X^d).coeff (i:ℕ), by rw [monicPoly, poly_of_deg hu, add_sub_cancel]⟩

end

noncomputable def monics (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) : Finset (Polynomial K) := univ.image (monicPoly d)

noncomputable def irreds (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) : Finset (Polynomial K) := by
  classical
  exact (monics K d).filter Irreducible

theorem mem_monics {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} {p : Polynomial K} :
    p ∈ monics K d ↔ p.Monic ∧ p.natDegree = d := by
  simp only [monics, mem_image, mem_univ, true_and, monic_pair]

theorem mem_irreds {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} {p : Polynomial K} :
    p ∈ irreds K d ↔ p.Monic ∧ p.natDegree = d ∧ Irreducible p := by
  classical
  simp only [irreds, mem_filter, mem_monics, and_assoc]

theorem card_monics (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    (monics K d).card = Fintype.card K ^ d := by
  rw [monics, card_image_of_injective _ (monicPoly_injective d), card_univ, Fintype.card_fun,
    Fintype.card_fin]

end AxisDensity


open Polynomial Finset
namespace AxisDensity

section
variable {K : Type} [Field K] [CharP K 3]

theorem cube_der (p : K[X]) : derivative (p^3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero (R := K) 3]
  simp

theorem blocked_der (p : K[X]) (i : ℕ) (hi : i % 3 = 2) :
    (derivative p).coeff i = 0 := by
  rw [coeff_derivative, ← Nat.cast_add_one, (CharP.cast_eq_zero_iff K 3 _).mpr (by omega), mul_zero]

theorem blocked_box (p q : K[X]) (i : ℕ) (hi : i % 3 = 2) :
    (p^3 - X * q^3).coeff i = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 := by exact ⟨i-1,by omega⟩
  rw [coeff_sub, coeff_X_mul, ← map_frobenius_expand 3 p, ← map_frobenius_expand 3 q,
    coeff_map, coeff_map, coeff_expand (by decide : (0:ℕ) < 3), coeff_expand (by decide : (0:ℕ) < 3),
    ite_eq_right (by omega), ite_eq_right (by omega), map_zero, sub_self]

theorem as_cube [Fintype K] {p : K[X]} (h : derivative p = 0) :
    ∃ z : K[X], p = z^3 := by
  have hs := Finite.surjective_of_injective (frobenius K 3).injective
  obtain ⟨z,hz⟩ := Polynomial.map_surjective _ hs (contract 3 p)
  exact ⟨z,by rw [← map_frobenius_expand 3, map_expand, hz, expand_contract 3 h (by decide)]⟩

theorem antideriv {p : K[X]} {a : ℕ} (h : p.degree < ↑a)
    (hz : ∀ i : ℕ, i % 3 = 2 → p.coeff i = 0) :
    ∃ g : K[X], g.degree < ↑(a+1) ∧ derivative g = p := by
  let x : Fin (a+1) → K := fun i => p.coeff ((i:ℕ)-1) / (i.val:K)
  refine ⟨poly (a+1) x, poly_deg _ _, ?_⟩
  ext i
  rw [coeff_derivative]
  by_cases hi : i < a
  · have he := poly_coeff (a+1) x ⟨i+1,by omega⟩
    change (poly (a+1) x).coeff (i+1) = p.coeff (i+1-1) / ((i+1:ℕ):K) at he
    rw [he, Nat.add_sub_cancel, ← Nat.cast_add_one]
    by_cases hne : (((i+1:ℕ):K)) = 0
    · have hi3 := (CharP.cast_eq_zero_iff K 3 (i+1)).mp hne
      rw [hne,mul_zero,hz i (by omega)]
    · exact div_mul_cancel₀ _ hne
  · rw [(degree_lt_iff_coeff_zero _ _).mp (poly_deg _ x) _ (by omega), zero_mul,
      (degree_lt_iff_coeff_zero _ _).mp h _ (by omega)]

omit [CharP K 3] in
theorem rem_sub_dvd (g b : K[X]) : b ∣ g - g % b := by
  exact ⟨g / b,by rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]⟩

theorem cube_residue [Fintype K] (b : K[X]) (hb : b ≠ 0) (hs : Squarefree b) (p : K[X]) :
    ∃ z : K[X], z.degree < b.degree ∧ b ∣ p-z^3 := by
  let R := {q : K[X] // q.degree < b.degree}
  let z := fun c : Fin b.natDegree → K => poly b.natDegree c
  let f : R → (Fin b.natDegree → K) := fun q i => q.val.coeff (i:ℕ)
  have he (q : R) : z (f q) = q.val := by
    apply poly_of_deg
    rw [← degree_eq_natDegree hb]
    exact q.property
  have hi : Function.Injective f := by
    intro q r hqr
    exact Subtype.ext ((he q).symm.trans ((congrArg z hqr).trans (he r)))
  have : Finite R := Finite.of_injective f hi
  let F : R → R := fun q => ⟨q.val ^ 3 % b, degree_mod_lt _ hb⟩
  have hin : Function.Injective F := by
    intro q r hqr
    have hh : q.val^3 % b = r.val^3 % b := congrArg Subtype.val hqr
    have h₀ := rem_sub_dvd (q.val^3) b
    rw [hh] at h₀
    have h₁ : b ∣ q.val^3-r.val^3 := by
      convert dvd_sub h₀ (rem_sub_dvd (r.val^3) b) using 1
      ring
    have hd : b ∣ q.val - r.val := by
      rw [← hs.dvd_pow_iff_dvd (by decide : (3:ℕ) ≠ 0), sub_pow_char]
      exact h₁
    apply Subtype.ext
    by_contra hne
    have hle := degree_le_of_dvd hd (sub_ne_zero.mpr hne)
    exact (not_le_of_gt ((degree_sub_le _ _).trans_lt (max_lt q.property r.property))) hle
  obtain ⟨q,hq⟩ := Finite.surjective_of_injective hin (⟨p % b,degree_mod_lt _ hb⟩ : R)
  have hh : q.val^3 % b = p % b := congrArg Subtype.val hq
  have hq' := rem_sub_dvd (q.val^3) b
  rw [hh] at hq'
  exact ⟨q.val,q.property, by convert dvd_sub (rem_sub_dvd p b) hq' using 1; ring⟩


theorem ker_div [Fintype K] (n d r : ℕ) (b : K[X]) (hb : b ≠ 0) (hb' : b.natDegree = r+d)
    (hs : Squarefree b) (hn : 3*d+2*r<n) (G : K[X]) (hG : G = 0 ∨ G.natDegree < n-d) :
    derivative (b*G) = 0 ↔ ∃ x : Fin ((n-3*d-2*r+2)/3) → K,
      G = b^2 * poly _ x ^ 3 := by
  let m := (n-3*d-2*r+2)/3
  constructor
  · intro h
    obtain ⟨y,hy⟩ := as_cube h
    have hdiv : b ∣ y^3 := hy ▸ dvd_mul_right b G
    obtain ⟨z,rfl⟩ := (hs.dvd_pow_iff_dvd (by decide : (3:ℕ) ≠ 0)).mp hdiv
    have he : G = b^2 * z^3 := by
      apply mul_left_cancel₀ hb
      rw [hy]
      ring
    have hz : z.degree < ↑m := by
      by_cases h0 : z = 0
      · simp [h0]
      have hg : G ≠ 0 := by rw [he]; exact mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ h0)
      have hg' := hG.resolve_left hg
      rw [he, natDegree_mul (pow_ne_zero _ hb) (pow_ne_zero _ h0), natDegree_pow, natDegree_pow,
        hb'] at hg'
      exact (natDegree_lt_iff_degree_lt h0).mp (by unfold m; omega)
    exact ⟨fun i => z.coeff (i:ℕ), by rw [poly_of_deg hz, he]⟩
  · rintro ⟨x,rfl⟩
    rw [show b * (b^2 * poly _ x ^ 3) = (b * poly _ x)^3 by ring, cube_der]

theorem solve_axis [Fintype K] (n d r : ℕ) (b : K[X]) (hb : b ≠ 0)
    (hb' : b.natDegree = r+d) (hs : Squarefree b) (hn : 3*d+2*r<n)
    (p : K[X]) (hp : p.Monic) (hd : p.natDegree = n+r) (U : K[X])
    (hU : let V := U - derivative (X^(n+r) : K[X])
          (V = 0 ∨ V.natDegree < n+r-1) ∧ (∀ i : ℕ, i % 3=2 → V.coeff i = 0)) :
    ∃ x : Fin (n-d) → K, derivative (p + b * poly _ x) = U := by
  let N := n+r-1
  have hn1 : N+1 = n+r := by unfold N; omega
  have hd1 : p.degree = ↑(n+r) := by rw [degree_eq_natDegree hp.ne_zero, hd]
  have hpd : (p-X^(n+r)).degree < ↑(n+r) := (degree_sub_lt_left
    (hd1.trans (degree_X_pow _).symm) hp.ne_zero (hp.trans (monic_X_pow _).symm)).trans_eq hd1
  have hD : (derivative (p-X^(n+r))).degree < ↑N := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_derivative, (degree_lt_iff_coeff_zero _ _).mp hpd _ (by omega),zero_mul]
  have hU' : (U-derivative (X^(n+r))).degree < ↑N := by
    rcases hU.1 with h|h
    · rw [h,degree_zero]; exact WithBot.bot_lt_coe _
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
  have hv : (U - derivative p).degree < ↑N := by
    have ht := (degree_sub_le _ _).trans_lt (max_lt hU' hD)
    rw [map_sub, sub_sub_sub_cancel_right] at ht
    exact ht
  have hz (i : ℕ) (hi : i % 3 = 2) : (U - derivative p).coeff i = 0 := by
    have ht := hU.2 i hi
    rw [coeff_sub, blocked_der _ _ hi,sub_zero] at ht
    rw [coeff_sub,blocked_der _ _ hi,sub_zero,ht]
  obtain ⟨H,hH,hHd⟩ := antideriv hv hz
  rw [hn1] at hH
  obtain ⟨z,hz,hdiv⟩ := cube_residue b hb hs H
  have hzd : (z^3).degree < ↑(n+r) := by
    by_cases h0 : z = 0
    · simp [h0]
    rw [degree_eq_natDegree hb,hb'] at hz
    have ht := (natDegree_lt_iff_degree_lt h0).mpr hz
    apply degree_le_natDegree.trans_lt
    rw [natDegree_pow]
    exact_mod_cast (show 3 * z.natDegree < n+r by omega)
  have hfit := (degree_sub_le _ _).trans_lt (max_lt hH hzd)
  obtain ⟨G,hg⟩ := hdiv
  have hgd : G.degree < ↑(n-d) := by
    by_cases h0 : G = 0
    · simp [h0]
    rw [hg, degree_eq_natDegree (mul_ne_zero hb h0),natDegree_mul hb h0,hb'] at hfit
    have hfit' : r+d + G.natDegree < n+r := by exact_mod_cast hfit
    exact (natDegree_lt_iff_degree_lt h0).mp (by omega)
  refine ⟨fun i => G.coeff (i:ℕ), ?_⟩
  rw [poly_of_deg hgd, ← hg, map_add, map_sub, cube_der, sub_zero, hHd, add_sub_cancel]



end
end AxisDensity


open Polynomial Finset

namespace AxisDensity
set_option maxHeartbeats 600000 in
theorem part1 (K : Type) [Field K] [Fintype K] [CharP K 3] : (∀ (n r d : ℕ) (D π A : Polynomial K),
    D.Monic → D.natDegree = d → Squarefree D →
    π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
    3 * d + 2 * r < n → ¬(3 ∣ n + r) →
    let N : ℕ := n + r - 1;
    let mD : ℕ := (n - 3 * d - 2 * r + 2) / 3;
    let isV : Polynomial K → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial K → Prop :=
      fun U => isV (U - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (n + r)));
    let A₀ : Polynomial K := Polynomial.X ^ n + (A - Polynomial.X ^ n) % D;
    (A₀.Monic ∧ A₀.natDegree = n ∧ D ∣ (A₀ - A)) ∧
    (∀ G : Polynomial K, (G = 0 ∨ G.natDegree < n - d) →
      (Polynomial.derivative (π * D * G) = 0 ↔
        ∃ x : (Fin mD → K), G = π ^ 2 * D ^ 2 * poly mD x ^ 3)) ∧
    (∀ U : Polynomial K, isA U →
      ∃ g : Fin (n - d) → K, Polynomial.derivative (π * (A₀ + D * poly (n - d) g)) = U) ∧
    (∀ x : Fin mD → K,
      D ^ 2 ∣ (π ^ 2 * D ^ 3 * poly mD x ^ 3) ∧
      Polynomial.derivative (π * (π ^ 2 * D ^ 3 * poly mD x ^ 3)) = 0)) := by
  intro n r d D π A hd hde hds hp hpe hps hcop hn _ N mD isV isA A₀
  have hq : ((A-X^n) % D).degree < (X^n : K[X]).degree := by
    rw [degree_X_pow]
    apply (degree_mod_lt _ hd.ne_zero).trans
    rw [degree_eq_natDegree hd.ne_zero, hde]
    exact_mod_cast (show d < n by omega)
  have hm : A₀.Monic := (monic_X_pow n).add_of_left hq
  have hg : A₀.natDegree = n := natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt hq).trans (degree_X_pow n))
  have hz : π * D ≠ 0 := mul_ne_zero hp.ne_zero hd.ne_zero
  have hs : Squarefree (π*D) := squarefree_mul_iff.mpr ⟨hcop.isRelPrime,hps,hds⟩
  have he : (π*D).natDegree = r+d := by rw [natDegree_mul hp.ne_zero hd.ne_zero,hpe,hde]
  refine ⟨⟨hm,hg,?_⟩,?_,?_,?_⟩
  · refine ⟨-((A-X^n)/D), ?_⟩
    unfold A₀
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring
  · intro G hG
    have h := ker_div n d r (π*D) hz he hs hn G hG
    simpa only [mul_pow, mD] using h
  · intro U hu
    have hdeg : (π*A₀).natDegree = n+r := by
      rw [natDegree_mul hp.ne_zero hm.ne_zero,hpe,hg,Nat.add_comm]
    obtain ⟨x,hx⟩ := solve_axis n d r (π*D) hz he hs hn (π*A₀) (hp.mul hm) hdeg U hu
    exact ⟨x,by rw [mul_add, ← mul_assoc π D, hx]⟩
  · intro x
    constructor
    · exact ⟨π^2*D*poly mD x^3,by ring⟩
    · rw [show π * (π^2*D^3*poly mD x^3) = (π*D*poly mD x)^3 by ring, cube_der]

theorem part2 (K : Type) [Field K] [CharP K 3] : (let D : Polynomial K := Polynomial.X;
   let π : Polynomial K := Polynomial.X;
   let G : Polynomial K := Polynomial.X;
   Polynomial.derivative (π * D * G) = 0 ∧ (G = 0 ∨ G.natDegree < 3) ∧
   ¬(∃ x : Polynomial K, G = π ^ 2 * D ^ 2 * x ^ 3)) := by
  intro D π G
  refine ⟨?_, Or.inr ?_, ?_⟩
  · rw [show π*D*G = (X:K[X])^3 by unfold π D G; ring, cube_der]
  · unfold G
    rw [natDegree_X]
    decide
  · rintro ⟨x,hx⟩
    unfold π D G at hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hx
      simp at hx
    have h := congrArg natDegree hx
    rw [natDegree_X, natDegree_mul (by simp) (pow_ne_zero _ hx0),
      natDegree_mul (by simp) (by simp),natDegree_pow,natDegree_pow,natDegree_X] at h
    omega

set_option maxHeartbeats 600000 in
theorem part3 (K : Type) [Field K] [CharP K 3] : (∀ (n r d cTop : ℕ) (D π Qstar τ : Polynomial K),
    D.Monic → D.natDegree = d → Squarefree D →
    π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
    3 * d + 2 * r < n → ¬(3 ∣ n + r) → Qstar ≠ 0 →
    let u : ℕ := n - 3 * d;
    let mD : ℕ := (u - 2 * r + 2) / 3;
    ∀ (ξ : Polynomial K →ₗ[K] K),
      let ξD : Polynomial K →ₗ[K] K := ξ.comp (LinearMap.mulLeft K (D ^ 3));
      (∀ Z : Polynomial K, ξ (Polynomial.derivative (π * (D ^ 3 * Z))) = ξD (Polynomial.derivative (π * Z))) ∧
      ((∀ x : Fin mD → K,
          ξ (Polynomial.derivative (π * D * (τ ^ 2 * D ^ 2 * poly mD x ^ 3))) = 0) ↔
        (∀ x : Fin mD → K,
          ξD (Polynomial.derivative (π * (τ ^ 2 * poly mD x ^ 3))) = 0)) ∧
      ((∀ W : Polynomial K,
          (W = 0 ∨ W.natDegree < u + r - 1) →
          (∀ i : ℕ, i % 3 = 2 → W.coeff i = 0) →
          Qstar ∣ W →
          (W = 0 ∨ W.natDegree + cTop ≤ u + r - 1) →
          ξD W = 0) →
        ∀ (k₁ k₂ : ℕ) (X : Fin k₁ → K) (Y : Fin k₂ → K),
          let U : Polynomial K := (D * Qstar) ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
          (U = 0 ∨ (U.natDegree < n + r - 1 ∧ U.natDegree + cTop ≤ n + r - 1)) → ξ U = 0)) := by
  intro n r d cTop D π Qstar τ hd hde _ _ _ _ _ hn _ _ u mD ξ ξD
  have hmul (Z : K[X]) : ξ (derivative (π * (D^3 * Z))) = ξD (derivative (π * Z)) := by
    change _ = ξ (D^3*derivative (π*Z))
    rw [show π * (D^3 * Z) = D^3 * (π*Z) by ring, derivative_mul, cube_der, zero_mul, zero_add]
  refine ⟨hmul,?_,?_⟩
  · apply forall_congr'
    intro x
    rw [show π*D*(τ^2*D^2*poly mD x^3) = π*(D^3*(τ^2*poly mD x^3)) by ring,hmul]
  · intro hh k₁ k₂ x y U hU
    rcases hU with h0|⟨h1,h2⟩
    · rw [h0,map_zero]
    let W := Qstar^3 * (poly k₁ x^3-X*poly k₂ y^3)
    have he : U = D^3 * W := by unfold U W; ring
    by_cases hw : W = 0
    · rw [he,hw,mul_zero,map_zero]
    rw [he,natDegree_mul (pow_ne_zero _ hd.ne_zero) hw,natDegree_pow,hde] at h1 h2
    rw [he]
    apply hh W
    · exact Or.inr (by unfold u; omega)
    · rw [show W = (Qstar*poly k₁ x)^3 - X * (Qstar*poly k₂ y)^3 by unfold W; ring]
      exact blocked_box _ _
    · exact ⟨Qstar^2*(poly k₁ x^3-X*poly k₂ y^3),by unfold W;ring⟩
    · exact Or.inr (by unfold u; omega)
end AxisDensity



open Polynomial Finset
namespace AxisDensity

set_option maxHeartbeats 800000 in
theorem cutoff (n r : ℕ) (hn : 10^100 ≤ n) (hr : r = n / 10^42 ∨ r = n / 10^42 + 1) :
    let B := ⌈40 * Real.log (n:ℝ)⌉₊
    10 ≤ n ∧ 1 ≤ B ∧ (n+1)^8 ≤ 2^B ∧ B < r ∧ r ≤ n ∧
      (1/320 : ℝ) / (1+Real.log n) ≤ 1 / (8*(B:ℝ)) := by
  intro B
  have hn' : 10 ≤ n := by omega
  have h1 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by linarith
  have hl : 1/2 ≤ Real.log n := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<2) h1]
  have hB : 40 * Real.log n ≤ (B:ℝ) := Nat.le_ceil _
  have hB' : (B:ℝ) < 40 * Real.log n + 1 :=
    Nat.ceil_lt_add_one (by linarith : 0 ≤ 40 * Real.log (n:ℝ))
  have hB1 : 1 ≤ B := by exact_mod_cast (show 1 ≤ (B:ℝ) by linarith)
  refine ⟨hn',hB1,?_,?_,?_,?_⟩
  · have he : ((n:ℝ)+1)^8 ≤ (2:ℝ)^B := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      have hu := Real.log_le_log (by positivity : (0:ℝ)<n+1)
        (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
      rw [Real.log_pow] at hu
      rw [Real.log_pow, Real.log_pow]
      norm_num at hu ⊢
      nlinarith [Real.log_two_gt_d9, mul_nonneg (show (0:ℝ) ≤ B by positivity)
        (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
    exact_mod_cast he
  · have hs : (10:ℝ)^50 ≤ Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) hp.le).mpr
      rw [← pow_mul]
      exact_mod_cast hn
    have hsq := Real.sq_sqrt hp.le
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at hlog
    have he : ((B:ℝ)+1)*10^42 ≤ (n:ℝ) := by
      nlinarith [mul_nonneg (show 0 ≤ Real.sqrt n by positivity) (sub_nonneg.mpr hs)]
    have he' : (B+1)*10^42 ≤ n := by exact_mod_cast he
    have hb := (Nat.le_div_iff_mul_le (by norm_num : (0:ℕ)<10^42)).mpr he'
    omega
  · omega
  · have hz : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith

end AxisDensity

open Polynomial
namespace AxisDensity

/-- Count all elements of the degree-d extension by their minimal polynomials.
Proper divisors of d are at most d/2; each such k costs at most q^k elements. -/
theorem irred_card (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (d : ℕ) (hd : 0 < d) (S : Finset (Polynomial K))
    (hS : ∀ P, P ∈ S ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P) :
    Fintype.card K ^ d ≤ d * S.card + d * Fintype.card K ^ (d/2) := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let E := FiniteField.Extension K 3 d
  let : Fintype E := Fintype.ofFinite E
  have hE : Fintype.card E = Nat.card K ^ d :=
    Fintype.card_eq_nat_card.trans (FiniteField.natCard_extension K 3 d)
  let A (P : K[X]) : Finset E := (P.aroots E).toFinset
  have cardA (P : K[X]) : (A P).card ≤ P.natDegree := by
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' (P.map (algebraMap K E))).trans (natDegree_map_le))
  let F (k : ℕ) : K[X] := X ^ (Nat.card K ^ k) - X
  have hpow {k : ℕ} (hk : 0 < k) : 1 < Nat.card K ^ k :=
    Nat.one_lt_pow hk.ne' Finite.one_lt_card
  let R := Finset.Icc 1 (d/2)
  have hcover : (Finset.univ : Finset E) ⊆ S.biUnion A ∪ R.biUnion (fun k => A (F k)) := by
    intro x _
    have hx := IsIntegral.of_finite K x
    have hi := minpoly.irreducible hx
    have he : aeval x (F d) = 0 := by
      simp only [F, map_sub, map_pow, aeval_X, ← hE, FiniteField.pow_card, sub_self]
    have hdiv := hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (minpoly.dvd K x he)
    by_cases h : (minpoly K x).natDegree = d
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr
        ⟨minpoly K x, (hS _).mpr ⟨minpoly.monic hx,h,hi⟩, ?_⟩
      exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hi.ne_zero,minpoly.aeval K x⟩)
    · have hk := minpoly.natDegree_pos hx
      have hsmall : (minpoly K x).natDegree ≤ d/2 := by
        obtain ⟨m, hm⟩ := hdiv
        have hm2 : 2 ≤ m := by
          by_contra! hp
          interval_cases m
          · rw [mul_zero] at hm
            exact hd.ne' hm
          · rw [mul_one] at hm
            exact h hm.symm
        have := Nat.mul_le_mul_left (minpoly K x).natDegree hm2
        omega
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr
        ⟨(minpoly K x).natDegree, Finset.mem_Icc.mpr ⟨hk,hsmall⟩, ?_⟩
      exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
        ⟨X_pow_sub_X_ne_zero (hpow hk), aeval_eq_zero_of_dvd_aeval_eq_zero
          (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl) (minpoly.aeval K x)⟩)
  have hSbound : (S.biUnion A).card ≤ d * S.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _P ∈ S, d := Finset.sum_le_sum fun P hP =>
        (cardA P).trans_eq ((hS P).mp hP).2.1
      _ = _ := by simp [mul_comm]
  have hRbound : (R.biUnion (fun k => A (F k))).card ≤ d * Nat.card K ^ (d/2) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _k ∈ R, Nat.card K ^ (d/2) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
        apply (cardA (F k)).trans
        rw [show (F k).natDegree = Nat.card K ^ k from natDegree_X_pow_sub_X (hpow hk1)]
        exact Nat.pow_le_pow_right Nat.card_pos hk2
      _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        simp only [R, Nat.card_Icc]
        omega
  rw [← Nat.card_eq_fintype_card, ← hE, ← Finset.card_univ]
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hSbound hRbound))

end AxisDensity

open Polynomial Finset
open scoped Classical
noncomputable section
namespace AxisDensity

lemma irred_weight {n B d q I : ℕ} (hn : 10 ≤ n) (hpow : (n+1)^8 ≤ 2^B)
    (hd : B < d) (hdn : d ≤ n) (hq : 2 ≤ q)
    (hi : q^d ≤ d * I + d * q^(d/2)) :
    (1-1/(n:ℝ))*(q:ℝ)^d ≤ (d:ℝ)*(I:ℝ) := by
  have hm : (n*d)^2 ≤ (q^(d-d/2))^2 := by
    rw [← pow_mul]
    calc
      _ ≤ (n*n)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left n hdn) _
      _ = n^4 := by ring
      _ ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2^B := hpow
      _ ≤ q^B := Nat.pow_le_pow_left hq _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hm' : n*d ≤ q^(d-d/2) := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hm
  have he : n * (d*q^(d/2)) ≤ q^d := by
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ hm').trans_eq ?_
    rw [← pow_add,Nat.sub_add_cancel (show d/2 ≤ d by omega)]
  have hc : (n:ℝ) * ((d:ℝ)*(q:ℝ)^(d/2)) ≤ (q:ℝ)^d := by exact_mod_cast he
  have hi' : (q:ℝ)^d ≤ d*(I:ℝ) + (d:ℝ)*(q:ℝ)^(d/2) := by exact_mod_cast hi
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hi' hn'.le]

lemma density_lower {n B : ℕ} (hn : 10 ≤ n) (hb : 1 ≤ B)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (h0 : 1 ≤ f 0)
    (hrec : ∀ k, B < k → k ≤ n →
      (1 - 1/(n:ℝ)) * (∑ d ∈ Ioc B k, f (k-d)) ≤ (k:ℝ)*f k) :
    ∀ k, B < k → k ≤ n → 1/(6*(B:ℝ)) ≤ f k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkn
    let T := Ioo B (k-B)
    have hsub : T ⊆ (Ioc B k).erase k := by
      intro d hd
      obtain ⟨h1,h2⟩ := mem_Ioo.mp hd
      exact mem_erase.mpr ⟨by omega,mem_Ioc.mpr ⟨h1,by omega⟩⟩
    have htot : 1 + (T.card:ℝ) * (1/(6*(B:ℝ))) ≤ ∑ d ∈ Ioc B k, f (k-d) := by
      rw [← add_sum_erase _ _ (show k ∈ Ioc B k from mem_Ioc.mpr ⟨hk,le_rfl⟩), Nat.sub_self]
      apply add_le_add h0
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hf (k-d)))
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,h2⟩ := mem_Ioo.mp hd
      exact ih _ (by omega) (by omega) (by omega)
    have hc : k+3 ≤ 6*B + T.card := by unfold T; rw [Nat.card_Ioo]; omega
    have hc' : (k:ℝ)+3 ≤ 6*(B:ℝ) + (T.card:ℝ) := by exact_mod_cast hc
    have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hbp : 0 < (B:ℝ) := by positivity
    have hnp : 0 < (n:ℝ) := by positivity
    have ha : 0 ≤ 1-1/(n:ℝ) := by rw [sub_nonneg,div_le_iff₀ hnp]; linarith
    apply le_of_mul_le_mul_left _ hkp
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left htot ha).trans (hrec k hk hkn))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hc' (show 0 ≤ (n:ℝ)-1 by linarith)]

lemma small_loss {n B r q : ℕ} (hn : 10 ≤ n) (hb : 1 ≤ B) (hpow : (n+1)^8 ≤ 2^B)
    (hr : B < r) (hrn : r ≤ n) (hq : 2 ≤ q) :
    2*(n:ℝ)*(q:ℝ)^(r-B) / (q:ℝ)^r ≤ 1 / (24*(B:ℝ)) := by
  have hmain : 48*n*B ≤ q^B := by
    calc
      _ ≤ 48*n*n := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n^2*n^2 := by nlinarith [Nat.mul_le_mul_right (n^2) (show 48 ≤ n^2 by nlinarith)]
      _ = n^4 := by ring
      _ ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2^B := hpow
      _ ≤ q^B := Nat.pow_le_pow_left hq _
  have h' : 48*(n:ℝ)*(B:ℝ) ≤ (q:ℝ)^B := by exact_mod_cast hmain
  have he : (q:ℝ)^(r-B) * (q:ℝ)^B = (q:ℝ)^r := by rw [← pow_add,Nat.sub_add_cancel hr.le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ (q:ℝ)^(r-B) by positivity)]


variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def rough (K : Type) [Field K] [Fintype K] [DecidableEq K] (B k : ℕ) : Finset K[X] :=
  (monics K k).filter (fun f => ∀ p : K[X], p.Monic → Irreducible p → p ∣ f → B < p.natDegree)

lemma mem_rough {B k : ℕ} {f : K[X]} :
    f ∈ rough K B k ↔ (f.Monic ∧ f.natDegree = k) ∧
      ∀ p : K[X], p.Monic → Irreducible p → p ∣ f → B < p.natDegree := by
  rw [rough,mem_filter,mem_monics]

omit [Fintype K] [DecidableEq K] in
lemma rel_prime {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hi : Irreducible p) (hj : Irreducible q) (hne : p ≠ q) : IsCoprime p q := by
  apply hi.coprime_iff_not_dvd.mpr
  intro hd
  exact hne (eq_of_monic_of_associated hp hq (hi.associated_of_dvd hj hd))

omit [Fintype K] [DecidableEq K] in
lemma sum_divisors (T : Finset K[X]) (f : K[X]) (hf : f ≠ 0)
    (ht : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p ∣ f) :
    ∑ p ∈ T, p.natDegree ≤ f.natDegree := by
  have hd : (∏ p ∈ T, p) ∣ f := by
    apply prod_dvd_of_coprime _ (fun p hp => (ht p hp).2.2)
    intro p hp q hq hne
    exact rel_prime (ht p hp).1 (ht q hq).1 (ht p hp).2.1 (ht q hq).2.1 hne
  rw [← natDegree_prod_of_monic T (fun p => p) (fun p hp => (ht p hp).1)]
  exact natDegree_le_of_dvd hd hf

lemma rough_mul {B k d : ℕ} {p g : K[X]} (hd : d ∈ Ioc B k) (hp : p ∈ irreds K d)
    (hg : g ∈ rough K B (k-d)) : p*g ∈ rough K B k := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
  obtain ⟨hm,hdeg,hi⟩ := mem_irreds.mp hp
  obtain ⟨⟨hm',hd'⟩,hg'⟩ := mem_rough.mp hg
  refine mem_rough.mpr ⟨⟨hm.mul hm',?_⟩,?_⟩
  · rw [natDegree_mul hm.ne_zero hm'.ne_zero,hdeg,hd',Nat.add_sub_of_le h2]
  · intro q hq hqi hq'
    rcases hqi.prime.dvd_or_dvd hq' with h|h
    · have he := eq_of_monic_of_associated hq hm (hqi.associated_of_dvd hi h)
      rwa [he,hdeg]
    · exact hg' q hq hqi h

def prime_list (K : Type) [Field K] [Fintype K] [DecidableEq K] (B k : ℕ) :=
  (Ioc B k).biUnion (irreds K)

lemma prime_list_mem {B k : ℕ} {p : K[X]} :
    p ∈ prime_list K B k ↔ B < p.natDegree ∧ p.natDegree ≤ k ∧ p.Monic ∧ Irreducible p := by
  unfold prime_list
  rw [mem_biUnion]
  constructor
  · rintro ⟨d,hd,hp⟩
    obtain ⟨hm,hdeg,hi⟩ := mem_irreds.mp hp
    rw [hdeg]
    exact ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2,hm,hi⟩
  · rintro ⟨hl,hu,hm,hi⟩
    exact ⟨_,mem_Ioc.mpr ⟨hl,hu⟩,mem_irreds.mpr ⟨hm,rfl,hi⟩⟩

lemma prime_list_disjoint (K : Type) [Field K] [Fintype K] [DecidableEq K] (B k : ℕ) :
    (↑(Ioc B k) : Set ℕ).PairwiseDisjoint (irreds K) := by
  intro d _ e _ hne
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact hne (((mem_irreds.mp hp).2.1).symm.trans (mem_irreds.mp hq).2.1)


lemma weighted_rough (K : Type) [Field K] [Fintype K] [DecidableEq K] (B k : ℕ) :
    ∑ d ∈ Ioc B k, d * (irreds K d).card * (rough K B (k-d)).card ≤
      k * (rough K B k).card := by
  let T := rough K B k
  let F := fun (p f : K[X]) => if p ∣ f then p.natDegree else 0
  calc
    _ ≤ ∑ d ∈ Ioc B k, ∑ p ∈ irreds K d, ∑ f ∈ T, F p f := by
      apply sum_le_sum
      intro d hd
      have he : d * (irreds K d).card * (rough K B (k-d)).card =
          ∑ _p ∈ irreds K d, (rough K B (k-d)).card * d := by
        rw [sum_const,smul_eq_mul]
        ring
      rw [he]
      apply sum_le_sum
      intro p hp
      have hi := mem_irreds.mp hp
      have hle : (rough K B (k-d)).card ≤ (T.filter (fun f => p ∣ f)).card := by
        apply card_le_card_of_injOn (fun g => p*g)
        · intro g hg
          exact mem_filter.mpr ⟨rough_mul hd hp hg,dvd_mul_right _ _⟩
        · intro g _ g' _ he'
          exact mul_left_cancel₀ hi.1.ne_zero he'
      unfold F
      rw [← sum_filter,sum_const,smul_eq_mul,hi.2.1]
      exact Nat.mul_le_mul_right _ hle
    _ = ∑ f ∈ T, ∑ p ∈ prime_list K B k, F p f := by
      rw [sum_comm (s:=T),prime_list,sum_biUnion (prime_list_disjoint K B k)]
    _ ≤ ∑ _f ∈ T, k := by
      apply sum_le_sum
      intro f hf
      obtain ⟨⟨hm,hdeg⟩,_⟩ := mem_rough.mp hf
      unfold F
      rw [← sum_filter,← hdeg]
      apply sum_divisors _ f hm.ne_zero
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      have hh := prime_list_mem.mp hp
      exact ⟨hh.2.2.1,hh.2.2.2,hd⟩
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

def density (K : Type) [Field K] [Fintype K] [DecidableEq K] (B k : ℕ) : ℝ :=
  ((rough K B k).card:ℝ) / (Fintype.card K:ℝ)^k

lemma density_zero (K : Type) [Field K] [Fintype K] [DecidableEq K] (B : ℕ) :
    1 ≤ density K B 0 := by
  have h1 : (1:K[X]) ∈ rough K B 0 := by
    refine mem_rough.mpr ⟨⟨monic_one,natDegree_one⟩,?_⟩
    intro p _ hi hd
    exact (hi.not_isUnit (isUnit_of_dvd_one hd)).elim
  unfold density
  rw [pow_zero,div_one]
  exact_mod_cast (show 1 ≤ (rough K B 0).card from card_pos.mpr ⟨_,h1⟩)

lemma density_rec (K : Type) [Field K] [Fintype K] [DecidableEq K] (n B k : ℕ)
    (hn : 10 ≤ n) (hpow : (n+1)^8 ≤ 2^B) (hkn : k ≤ n)
    (hi : ∀ d : ℕ, 0 < d → Fintype.card K^d ≤
      d * (irreds K d).card + d * Fintype.card K^(d/2)) :
    (1 - 1/(n:ℝ)) * ∑ d ∈ Ioc B k, density K B (k-d) ≤
      (k:ℝ)*density K B k := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq0 : 0 < q := by unfold q; positivity
  have hw : (∑ d ∈ Ioc B k, (d:ℝ)*((irreds K d).card:ℝ)*
      ((rough K B (k-d)).card:ℝ)) ≤ (k:ℝ)*((rough K B k).card:ℝ) := by
    exact_mod_cast weighted_rough K B k
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ Ioc B k, (d:ℝ)*((irreds K d).card:ℝ)*
        ((rough K B (k-d)).card:ℝ)/q^k := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
      have h := irred_weight hn hpow hl (hu.trans hkn) hq (hi d (by omega))
      have he : q^k = q^d * q^(k-d) := by rw [← pow_add, Nat.add_sub_of_le hu]
      rw [he]
      change (1-1/(n:ℝ)) * (((rough K B (k-d)).card:ℝ)/q^(k-d)) ≤ _
      change (1-1/(n:ℝ))*q^d ≤ _ at h
      field_simp at h ⊢
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (rough K B (k-d)).card)]
    _ ≤ _ := by
      rw [← sum_div, density, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hw (by positivity)


def multiples (p : K[X]) (k : ℕ) :=
  (monics K k).filter (fun f => p ∣ f)

lemma count_multiples {p : K[X]} (hp : p.Monic) (k : ℕ) :
    (multiples p k).card ≤ Fintype.card K ^ (k-p.natDegree) := by
  have hsub : multiples p k ⊆ (monics K (k-p.natDegree)).image (fun g => p*g) := by
    intro f hf
    obtain ⟨hmono,g,rfl⟩ := mem_filter.mp hf
    obtain ⟨hm,hdeg⟩ := mem_monics.mp hmono
    have hg := hp.of_mul_monic_left hm
    rw [natDegree_mul hp.ne_zero hg.ne_zero] at hdeg
    exact mem_image.mpr ⟨g,mem_monics.mpr ⟨hg,by omega⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_monics K _))

def repeated (K : Type) [Field K] [Fintype K] [DecidableEq K] (B r : ℕ) : Finset K[X] :=
  (Ioc B (r/2)).biUnion (fun d => (irreds K d).biUnion (fun p => multiples (p*p) r))

def commonBad (D : K[X]) (B r : ℕ) : Finset K[X] :=
  ((prime_list K B r).filter (fun p => p ∣ D)).biUnion (fun p => multiples p r)

lemma repeat_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] (B r : ℕ) :
    (repeated K B r).card ≤ r * Fintype.card K ^ (r-B) := by
  unfold repeated
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _d ∈ Ioc B (r/2), Fintype.card K ^ (r-B) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
      refine card_biUnion_le.trans ?_
      have hc : (irreds K d).card ≤ Fintype.card K ^ d := by
        rw [← card_monics K]
        exact card_le_card (filter_subset _ _)
      calc
        _ ≤ ∑ _p ∈ irreds K d, Fintype.card K ^ (r-(d+d)) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hm,hdeg,_⟩ := mem_irreds.mp hp
          have h := count_multiples (hm.mul hm) r
          rwa [natDegree_mul hm.ne_zero hm.ne_zero,hdeg] at h
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul]
          refine (Nat.mul_le_mul_right _ hc).trans ?_
          rw [← pow_add]
          exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.card_Ioc]
      exact Nat.mul_le_mul_right _ (by omega)

lemma common_bound {D : K[X]} (hm : D.Monic) (B r : ℕ) :
    (commonBad D B r).card ≤ D.natDegree * Fintype.card K ^ (r-B) := by
  let T := (prime_list K B r).filter (fun p => p ∣ D)
  have ht (p : K[X]) (hp : p ∈ T) : p.Monic ∧ Irreducible p ∧ p ∣ D := by
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    have h := prime_list_mem.mp hp
    exact ⟨h.2.2.1,h.2.2.2,hd⟩
  have hsize : T.card ≤ D.natDegree := by
    refine le_trans ?_ (sum_divisors T D hm.ne_zero ht)
    have hi : (∑ _p ∈ T, (1:ℕ)) = T.card := by simp
    rw [← hi]
    exact sum_le_sum (fun p hp => (ht p hp).2.1.natDegree_pos)
  unfold commonBad
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ T, Fintype.card K ^ (r-B) := by
      apply sum_le_sum
      intro p hp
      have hl := (prime_list_mem.mp (mem_filter.mp hp).1).1
      exact (count_multiples (ht p hp).1 r).trans
        (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hsize

lemma clean {f D : K[X]} {B r : ℕ} (hf : f ∈ rough K B r)
    (h1 : f ∉ repeated K B r) (h2 : f ∉ commonBad D B r) :
    Squarefree f ∧ IsCoprime f D := by
  obtain ⟨⟨hm,hdeg⟩,hrough⟩ := mem_rough.mp hf
  constructor
  · intro x hx
    by_contra h
    obtain ⟨p,hp,hi,hd⟩ := exists_monic_irreducible_factor x h
    have hpp := (mul_dvd_mul hd hd).trans hx
    have hl := hrough p hp hi ((dvd_mul_right p p).trans hpp)
    have hu := natDegree_le_of_dvd hpp hm.ne_zero
    rw [natDegree_mul hp.ne_zero hp.ne_zero,hdeg] at hu
    apply h1
    exact mem_biUnion.mpr ⟨p.natDegree,mem_Ioc.mpr ⟨hl,by omega⟩,
      mem_biUnion.mpr ⟨p,mem_irreds.mpr ⟨hp,rfl,hi⟩,
        mem_filter.mpr ⟨mem_monics.mpr ⟨hm,hdeg⟩,hpp⟩⟩⟩
  · apply IsRelPrime.isCoprime
    intro x hx hy
    by_contra h
    obtain ⟨p,hp,hi,hd⟩ := exists_monic_irreducible_factor x h
    have hpf := hd.trans hx
    have hl := hrough p hp hi hpf
    have hu := (natDegree_le_of_dvd hpf hm.ne_zero).trans_eq hdeg
    apply h2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨prime_list_mem.mpr ⟨hl,hu,hp,hi⟩,hd.trans hy⟩,
      mem_filter.mpr ⟨mem_monics.mpr ⟨hm,hdeg⟩,hpf⟩⟩


theorem rough_density (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (n B r : ℕ) (D : Polynomial K) (hn : 10 ≤ n) (hB : 1 ≤ B)
    (hpow : (n+1)^8 ≤ 2^B) (hr : B < r) (hrn : r ≤ n)
    (hD : D.Monic) (hDn : D.natDegree ≤ n)
    (hi : ∀ d : ℕ, 0 < d → Fintype.card K ^ d ≤
      d * (irreds K d).card + d * Fintype.card K ^ (d/2)) :
    1 / (8*(B:ℝ)) ≤ (((@Finset.filter (Polynomial K)
      (fun p => Squarefree p ∧ IsCoprime p D) (Classical.decPred _) (monics K r)).card:ℝ) /
      (Fintype.card K:ℝ)^r) := by
  let : DecidablePred (fun p : Polynomial K => Squarefree p ∧ IsCoprime p D) := Classical.decPred _
  let good := @Finset.filter (Polynomial K) (fun p => Squarefree p ∧ IsCoprime p D)
    (Classical.decPred _) (monics K r)
  have hsub : rough K B r ⊆ good ∪ (repeated K B r ∪ commonBad D B r) := by
    intro f hf
    by_cases hrep : f ∈ repeated K B r
    · exact mem_union_right _ (mem_union_left _ hrep)
    by_cases hcommon : f ∈ commonBad D B r
    · exact mem_union_right _ (mem_union_right _ hcommon)
    apply mem_union_left
    unfold good
    exact (@Finset.mem_filter _ _ _ _ _).mpr ⟨mem_monics.mpr (mem_rough.mp hf).1,clean hf hrep hcommon⟩
  have ht : (rough K B r).card ≤ good.card + 2*n*Fintype.card K^(r-B) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine (card_union_le _ _).trans ((Nat.add_le_add (repeat_bound K B r) (common_bound hD B r)).trans ?_)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht' : ((rough K B r).card:ℝ) ≤ (good.card:ℝ) + 2*(n:ℝ)*(Fintype.card K:ℝ)^(r-B) := by
    exact_mod_cast ht
  have he := density_lower hn hB (density K B) (fun _ => by unfold density; positivity)
    (density_zero K B) (fun k _ hkn => density_rec K n B k hn hpow hkn hi) r hr hrn
  unfold density at he
  have hu := he.trans (div_le_div_of_nonneg_right ht' (by positivity))
  rw [add_div] at hu
  have hl := small_loss hn hB hpow hr hrn (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hb : 0 < (B:ℝ) := by positivity
  have hfrac : 1 / (8*(B:ℝ)) + 1 / (24*(B:ℝ)) = 1 / (6*(B:ℝ)) := by field_simp; ring
  change _ ≤ (good.card:ℝ) / (Fintype.card K:ℝ)^r
  linarith
end AxisDensity
end


open AxisDensity

set_option maxHeartbeats 600000 in
theorem Conjectures.TwinPrimes.FqChar3ConicApPullbackAndAxisDensityV2 : (
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  (∀ (n r d : ℕ) (D π A : Polynomial K),
    D.Monic → D.natDegree = d → Squarefree D →
    π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
    3 * d + 2 * r < n → ¬(3 ∣ n + r) →
    let N : ℕ := n + r - 1;
    let mD : ℕ := (n - 3 * d - 2 * r + 2) / 3;
    let isV : Polynomial K → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial K → Prop :=
      fun U => isV (U - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (n + r)));
    let A₀ : Polynomial K := Polynomial.X ^ n + (A - Polynomial.X ^ n) % D;
    (A₀.Monic ∧ A₀.natDegree = n ∧ D ∣ (A₀ - A)) ∧
    (∀ G : Polynomial K, (G = 0 ∨ G.natDegree < n - d) →
      (Polynomial.derivative (π * D * G) = 0 ↔
        ∃ x : (Fin mD → K), G = π ^ 2 * D ^ 2 * poly mD x ^ 3)) ∧
    (∀ U : Polynomial K, isA U →
      ∃ g : Fin (n - d) → K, Polynomial.derivative (π * (A₀ + D * poly (n - d) g)) = U) ∧
    (∀ x : Fin mD → K,
      D ^ 2 ∣ (π ^ 2 * D ^ 3 * poly mD x ^ 3) ∧
      Polynomial.derivative (π * (π ^ 2 * D ^ 3 * poly mD x ^ 3)) = 0)) ∧
  (let D : Polynomial K := Polynomial.X;
   let π : Polynomial K := Polynomial.X;
   let G : Polynomial K := Polynomial.X;
   Polynomial.derivative (π * D * G) = 0 ∧ (G = 0 ∨ G.natDegree < 3) ∧
   ¬(∃ x : Polynomial K, G = π ^ 2 * D ^ 2 * x ^ 3)) ∧
  (∀ (n r d cTop : ℕ) (D π Qstar τ : Polynomial K),
    D.Monic → D.natDegree = d → Squarefree D →
    π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
    3 * d + 2 * r < n → ¬(3 ∣ n + r) → Qstar ≠ 0 →
    let u : ℕ := n - 3 * d;
    let mD : ℕ := (u - 2 * r + 2) / 3;
    ∀ (ξ : Polynomial K →ₗ[K] K),
      let ξD : Polynomial K →ₗ[K] K := ξ.comp (LinearMap.mulLeft K (D ^ 3));
      (∀ Z : Polynomial K, ξ (Polynomial.derivative (π * (D ^ 3 * Z))) = ξD (Polynomial.derivative (π * Z))) ∧
      ((∀ x : Fin mD → K,
          ξ (Polynomial.derivative (π * D * (τ ^ 2 * D ^ 2 * poly mD x ^ 3))) = 0) ↔
        (∀ x : Fin mD → K,
          ξD (Polynomial.derivative (π * (τ ^ 2 * poly mD x ^ 3))) = 0)) ∧
      ((∀ W : Polynomial K,
          (W = 0 ∨ W.natDegree < u + r - 1) →
          (∀ i : ℕ, i % 3 = 2 → W.coeff i = 0) →
          Qstar ∣ W →
          (W = 0 ∨ W.natDegree + cTop ≤ u + r - 1) →
          ξD W = 0) →
        ∀ (k₁ k₂ : ℕ) (X : Fin k₁ → K) (Y : Fin k₂ → K),
          let U : Polynomial K := (D * Qstar) ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3);
          (U = 0 ∨ (U.natDegree < n + r - 1 ∧ U.natDegree + cTop ≤ n + r - 1)) → ξ U = 0)) ∧
  (∃ (c_ax : ℝ) (n₀ : ℕ), 0 < c_ax ∧
    ∀ (n r : ℕ) (D : Polynomial K), n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) →
      D.Monic → Squarefree D → D.natDegree ≤ n →
      (((@Finset.filter (Fin r → K)
          (fun πc => Squarefree (monicPoly r πc) ∧ IsCoprime (monicPoly r πc) D)
          (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ r))
        ≥ c_ax / (1 + Real.log (n : ℝ)))
) := by
  intro K _ _ _ _ q f fm
  refine ⟨part1 K,part2 K,part3 K,1/320,10^100,by norm_num,?_⟩
  intro n r D hn hr hm _ hd
  obtain ⟨hn',hB,hpow,hBr,hrn,hc⟩ := cutoff n r hn hr
  have hi (d : ℕ) (h : 0 < d) : Fintype.card K ^ d ≤
      d * (irreds K d).card + d * Fintype.card K ^ (d/2) :=
    irred_card K d h (irreds K d) (fun _ => mem_irreds)
  have ha := rough_density K n _ r D hn' hB hpow hBr hrn hm hd hi
  let : DecidablePred (fun p : Polynomial K => Squarefree p ∧ IsCoprime p D) := Classical.decPred _
  rw [monics, Finset.filter_image, Finset.card_image_of_injective _ (monicPoly_injective r)] at ha
  exact hc.trans ha

