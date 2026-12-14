import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.ClaimA
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.Gauss
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.CritValue
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.Residue
import Mathlib.FieldTheory.AlgebraicClosure

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/Vert2L.lean
-/

open Polynomial

namespace RationalFibre

open RationalFibre.C2

section Rescale

variable {K : Type*} [Field K]

 
noncomputable def euler (n : ℕ) (p : K[X]) : K[X] := X * derivative p - C (n : K) * p

 
noncomputable def rescale (p : K[X]) (a b : K) : K[X] := C a * p.comp (C b * X)

lemma coeff_rescale (p : K[X]) (a b : K) (j : ℕ) : (rescale p a b).coeff j = a * (p.coeff j * b ^ j) := by
  rw [rescale, coeff_C_mul, comp_C_mul_X_coeff]

lemma aeval_rescale {E : Type*} [CommRing E] [Algebra K E] (p : K[X]) (a b : K) (z : E) :
    aeval z (rescale p a b) = algebraMap K E a * aeval (algebraMap K E b * z) p := by
  rw [rescale, map_mul, aeval_C, aeval_comp, map_mul, aeval_C, aeval_X]

lemma euler_rescale (n : ℕ) (p : K[X]) (a b : K) :
    euler n (rescale p a b) = rescale (euler n p) a b := by
  simp only [euler, rescale, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
    derivative_X, mul_one, sub_comp, mul_comp, X_comp, C_comp]
  ring

lemma coeff_euler (n : ℕ) (p : K[X]) (j : ℕ) : (euler n p).coeff j = ((j : K) - n) * p.coeff j :=
  coeff_X_mul_derivative_sub p n j

end Rescale

variable {k : Type*} [Field k]


variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 1000000 in
 
theorem false_of_vertical {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} (ht0 : t ≠ 0)
    {n : ℕ} {p : (baseField F)[X]} (hn : 1 ≤ n) (hnd : n < p.natDegree) (hp0 : p.coeff 0 ≠ 0)
    (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) {H Cp : Poly2 k} {c : k} (hC : Prime Cp) (hCH : Cp ∣ H)
    (hCF : Cp ∣ F - MvPolynomial.C c)
    (hJ : (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval t (euler n p))
    (hCV : ∀ 𝒪 : ValuationSubring (AlgebraicClosure (baseField F)),
      (∀ c : k, algebraMap (baseField F) (AlgebraicClosure (baseField F)) (algebraMap k (baseField F) c) ∈ 𝒪) →
      algebraMap (baseField F) (AlgebraicClosure (baseField F)) (Fk F) ∈ 𝒪 →
      ∀ θ : AlgebraicClosure (baseField F), θ ≠ 0 → aeval θ (euler n p) = 0 → aeval θ p / θ ^ n ∈ 𝒪) :
    False := by
  classical
  set β := algebraMap (baseField F) (FunField k) with hβdef
  set f := algebraMap (baseField F) (AlgebraicClosure (baseField F)) with hfdef
  have hind := algebraicIndependent_of_isKeller hK
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  set P := vertPlace hK hFtr hC hCF with hPdef
  set V := P.V with hVdef
  have hVC : V = vertVal hC := rfl
  set v := V.valuation with hvdef
  set π := P.π with hπdef
  set γ := v π with hγdef
  have hγpos : 0 < γ := P.vπ_pos
  have hγ0 : γ ≠ 0 := hγpos.ne'
  have hγ1 : γ < 1 := P.π_lt
  have hπ0 : π ≠ 0 := P.π_ne
  set πK : (baseField F) := ⟨π, P.π_mem⟩ with hπKdef
  have hβπ : β πK = π := rfl
  have hπK0 : πK ≠ 0 := fun h => hπ0 (congrArg Subtype.val h)
  have hβne : ∀ x : (baseField F), x ≠ 0 → β x ≠ 0 := fun x hx => (map_ne_zero β).2 hx
  have hfne : ∀ x : (baseField F), x ≠ 0 → f x ≠ 0 := fun x hx => (map_ne_zero f).2 hx
  have hmemV : ∀ z, v z ≤ 1 ↔ z ∈ V := fun z => V.valuation_le_one_iff z
  
  obtain ⟨m, hm⟩ := P.discrete t ht0
  set τ := t / π ^ m with hτdef
  have hπm0 : π ^ m ≠ 0 := zpow_ne_zero _ hπ0
  have hτv : v τ = 1 := by
    rw [hτdef, map_div₀, map_zpow₀, ← hγdef, hm, div_self (zpow_ne_zero _ hγ0)]
  have hτ0 : τ ≠ 0 := div_ne_zero ht0 hπm0
  have hτV : τ ∈ V := (hmemV τ).1 hτv.le
  
  set b : (baseField F) := πK ^ m with hbdef
  set a : (baseField F) := (b ^ n)⁻¹ with hadef
  have hb0 : b ≠ 0 := zpow_ne_zero _ hπK0
  have ha0 : a ≠ 0 := inv_ne_zero (pow_ne_zero _ hb0)
  have hβb : β b = π ^ m := by rw [hbdef, map_zpow₀, hβπ]
  have hβbτ : β b * τ = t := by rw [hβb, hτdef]; field_simp
  set q := rescale p a b with hqdef
  have hqτ : aeval τ q = β a * aeval t p := by rw [hqdef, aeval_rescale, hβbτ]
  have hβa : β a * t ^ n = τ ^ n := by
    rw [← hβbτ, hadef, map_inv₀, map_pow, mul_pow]
    have : β b ^ n ≠ 0 := pow_ne_zero _ (hβne b hb0)
    field_simp
  have hGτ : (algebraMap (Poly2 k) (FunField k)) G * τ ^ n = aeval τ q := by
    rw [hqτ, ← hG, ← hβa]; ring
  have hEτ : aeval τ (euler n q) = β a * aeval t (euler n p) := by
    rw [hqdef, euler_rescale, aeval_rescale, hβbτ]
  have hJτ : (algebraMap (Poly2 k) (FunField k)) (jac F G) * τ ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval τ (euler n q) := by
    rw [hEτ, ← hβa]
    calc (algebraMap (Poly2 k) (FunField k)) (jac F G) * (β a * t ^ n) = β a * ((algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n) := by ring
      _ = β a * ((algebraMap (Poly2 k) (FunField k)) H * aeval t (euler n p)) := by rw [hJ]
      _ = (algebraMap (Poly2 k) (FunField k)) H * (β a * aeval t (euler n p)) := by ring
  
  have hqne : ∀ j, q.coeff j ≠ 0 → β (q.coeff j) ≠ 0 := fun j hj => hβne _ hj
  let ν : ℕ → ℤ := fun j => if h : q.coeff j = 0 then 0 else Classical.choose (P.discrete _ (hqne j h))
  have hνV : ∀ j, q.coeff j ≠ 0 → v (β (q.coeff j)) = γ ^ ν j := by
    intro j hj
    simp only [ν, hj, dite_false]
    exact Classical.choose_spec (P.discrete _ (hqne j hj))
  
  let O : ValuationSubring (baseField F) := V.comap β
  have hO : ∀ x : (baseField F), x ∈ O ↔ β x ∈ V := fun x => Iff.rfl
  obtain ⟨𝒪, h𝒪⟩ := RationalFibre.IC.exists_comap_eq f O
  have hk𝒪 : ∀ c : k, f (algebraMap k (baseField F) c) ∈ 𝒪 := fun c => by
    rw [h𝒪, hO, ← IsScalarTower.algebraMap_apply]; exact P.k_mem c
  have hF𝒪 : f (Fk F) ∈ 𝒪 := by
    rw [h𝒪, hO]; show (algebraMap (Poly2 k) (FunField k)) F ∈ V; rw [hVC, mem_vertVal]; exact Mq_poly hC F
  haveI := RationalFibre.OnePole.charZero_residueField 𝒪 (f.comp (algebraMap k (baseField F))) hk𝒪
  set w := 𝒪.valuation with hwdef
  
  have htrans : ∀ x : (baseField F), x ≠ 0 → ∀ e : ℤ, v (β x) = γ ^ e → w (f x) = w (f πK) ^ e := by
    intro x hx e he
    set u := x / πK ^ e with hudef
    have hu0 : u ≠ 0 := div_ne_zero hx (zpow_ne_zero _ hπK0)
    have hvu : v (β u) = 1 := by
      rw [hudef, map_div₀, map_zpow₀, hβπ, map_div₀, map_zpow₀, he, div_self (zpow_ne_zero _ hγ0)]
    have huO : u ∈ O := (hO u).2 ((hmemV _).1 hvu.le)
    have huO' : u⁻¹ ∈ O := (hO _).2 ((hmemV _).1 (by rw [map_inv₀, map_inv₀, hvu, inv_one]))
    have hwu : w (f u) = 1 :=
      RationalFibre.IC.valuation_eq_one_of_mem_of_inv_mem 𝒪 (hfne u hu0) ((h𝒪 u).2 huO)
        (by rw [← map_inv₀]; exact (h𝒪 _).2 huO')
    have hx' : x = u * πK ^ e := by rw [hudef]; field_simp
    rw [hx', map_mul, map_mul, hwu, one_mul, map_zpow₀, map_zpow₀]
  set π' := f πK with hπ'def
  have hπ'0 : π' ≠ 0 := hfne πK hπK0
  have hπ'1 : w π' < 1 := by
    have hle : w π' ≤ 1 := by
      rw [𝒪.valuation_le_one_iff, h𝒪, hO, hβπ]; exact (hmemV π).1 hγ1.le
    refine lt_of_le_of_ne hle (fun h1 => ?_)
    have hinv : π'⁻¹ ∈ 𝒪 := by rw [← 𝒪.valuation_le_one_iff, map_inv₀, h1, inv_one]
    rw [hπ'def, ← map_inv₀, h𝒪, hO, map_inv₀, hβπ, ← hmemV, map_inv₀] at hinv
    exact absurd hinv (not_le.2 (one_lt_inv_iff₀.2 ⟨hγpos, hγ1⟩))
  
  set qΩ := q.map f with hqΩdef
  have hqΩc : ∀ j, qΩ.coeff j ≠ 0 ↔ q.coeff j ≠ 0 := fun j => by
    rw [hqΩdef, coeff_map]; exact map_ne_zero f
  have heulerΩ : X * derivative qΩ - C (n : (AlgebraicClosure (baseField F))) * qΩ = (euler n q).map f := by
    rw [hqΩdef, euler, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X,
      Polynomial.derivative_map, Polynomial.map_C, map_natCast]
    simp only [map_natCast, C_eq_natCast]
  have hqcoeff : ∀ j, q.coeff j = a * (p.coeff j * b ^ j) := fun j => coeff_rescale p a b j
  have hA := claimA 𝒪 qΩ n hπ'0 hπ'1 ν
    (fun j hj => by
      have hj' := (hqΩc j).1 hj
      rw [hqΩdef, coeff_map]; exact htrans _ hj' _ (hνV j hj'))
    (fun θ hθ0 hθ => by
      rw [heulerΩ, eval_map_algebraMap, hqdef, euler_rescale, aeval_rescale] at hθ
      have hθ' : f b * θ ≠ 0 := mul_ne_zero (hfne b hb0) hθ0
      have hcrit : aeval (f b * θ) (euler n p) = 0 :=
        (mul_eq_zero.1 hθ).resolve_left (hfne a ha0)
      have hmem := hCV 𝒪 hk𝒪 hF𝒪 _ hθ' hcrit
      have e : qΩ.eval θ / θ ^ n = aeval (f b * θ) p / (f b * θ) ^ n := by
        rw [hqΩdef, eval_map_algebraMap, hqdef, aeval_rescale, hadef, map_inv₀, map_pow, mul_pow]
        have key : ∀ B y T : AlgebraicClosure (baseField F), B ≠ 0 → T ≠ 0 → B⁻¹ * y / T = y / (B * T) := by
          intro B y T hB hT; field_simp
        exact key _ _ _ (pow_ne_zero _ (hfne b hb0)) (pow_ne_zero _ hθ0)
      rw [e]; exact (𝒪.valuation_le_one_iff _).2 hmem)
    ⟨0, (hqΩc 0).2 (by rw [hqcoeff, pow_zero, mul_one]; exact mul_ne_zero ha0 hp0), by omega⟩
    ⟨p.natDegree, (hqΩc _).2 (by
      rw [hqcoeff]
      exact mul_ne_zero ha0 (mul_ne_zero (leadingCoeff_ne_zero.2 (by rintro rfl; simp at hnd))
        (pow_ne_zero _ hb0))), hnd⟩
  
  obtain ⟨j0, hj00, hj0⟩ := (isKeller_iff F G).1 hK
  have hJv : v ((algebraMap (Poly2 k) (FunField k)) (jac F G)) = 1 := by
    rw [hj0]
    have : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C j0) = (algebraMap k (FunField k)) j0 := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [this]; exact P.valuation_k_eq_one hj00
  have hHv : v ((algebraMap (Poly2 k) (FunField k)) H) < 1 := by
    rw [hvdef, hVC]; exact (valuation_lt_one_iff_mq hC _).2 (mq_poly hC hCH)
  have hτn : v (τ ^ n) = 1 := by rw [map_pow, hτv, one_pow]
  have hsumV : ∀ r : (baseField F)[X], (∀ j, β (r.coeff j) ∈ V) → aeval τ r ∈ V := by
    intro r hr
    rw [aeval_eq_sum_range]
    refine sum_mem (fun i _ => ?_)
    rw [Algebra.smul_def]
    exact mul_mem (hr i) (pow_mem hτV i)
  rcases hA with hall | ⟨j0', hj0'ne, hνj0, huniq⟩
  · 
    have hqV : ∀ j, β (q.coeff j) ∈ V := by
      intro j
      by_cases hj : q.coeff j = 0
      · rw [hj, map_zero]; exact V.zero_mem
      · rw [← hmemV, hνV j hj]
        exact (zpow_le_one_iff_right_of_lt_one₀ hγpos hγ1).2 (hall j ((hqΩc j).2 hj))
    have hEV : aeval τ (euler n q) ∈ V := by
      refine hsumV _ (fun j => ?_)
      rw [coeff_euler, map_mul]
      refine mul_mem ?_ (hqV j)
      rw [map_sub, map_natCast, map_natCast]
      exact sub_mem (natCast_mem' V j) (natCast_mem' V n)
    have h1 := congrArg v hJτ
    rw [map_mul, map_mul, hτn, mul_one, hJv] at h1
    have : v ((algebraMap (Poly2 k) (FunField k)) H) * v (aeval τ (euler n q)) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((hmemV _).2 hEV)) hHv
    rw [← h1] at this
    exact lt_irrefl _ this
  · 
    have hj0q : q.coeff j0' ≠ 0 := (hqΩc j0').1 hj0'ne
    set N := q.natDegree + 1
    have hj0N : j0' ∈ Finset.range N := Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hj0q))
    have hsum := aeval_eq_sum_range (p := q) τ
    rw [← Finset.add_sum_erase _ _ hj0N] at hsum
    set g := γ ^ ν j0' with hgdef
    have hmain : v (q.coeff j0' • τ ^ j0') = g := by
      rw [Algebra.smul_def, map_mul, map_pow, hτv, one_pow, mul_one]; exact hνV j0' hj0q
    have hrest : v (∑ i ∈ (Finset.range N).erase j0', q.coeff i • τ ^ i) < g := by
      refine Valuation.map_sum_lt _ (zpow_ne_zero _ hγ0) (fun i hi => ?_)
      have hij : i ≠ j0' := Finset.ne_of_mem_erase hi
      rw [Algebra.smul_def, map_mul, map_pow, hτv, one_pow, mul_one]
      by_cases hi0 : q.coeff i = 0
      · rw [hi0, map_zero, map_zero]; exact zpow_pos hγpos _
      · rw [hνV i hi0, hgdef]
        exact (zpow_lt_zpow_iff_right_of_lt_one₀ hγpos hγ1).2 (huniq i ((hqΩc i).2 hi0) hij)
    have hvq : v (aeval τ q) = g := by
      rw [hsum, Valuation.map_add_eq_of_lt_left _ (by rw [hmain]; exact hrest), hmain]
    have hqV : aeval τ q ∈ V := by
      rw [← hGτ]; exact mul_mem P.G_mem (pow_mem hτV n)
    rw [← hmemV, hvq, hgdef] at hqV
    exact absurd hqV (not_le.2 ((one_lt_zpow_iff_right_of_lt_one₀ hγpos hγ1).2 hνj0))

end RationalFibre
