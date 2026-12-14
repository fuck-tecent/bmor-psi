import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilStepanov
import Conjectures.Goldbach.TgfqtShort.Progressions

/-
A coarse estimate valid in every extension field.

Fourier inversion on the units reduces the estimate to logarithmic derivatives
of polynomials. After the modulus splits, a Stepanov estimate for the induced
character over further extensions suffices to bound all reciprocal roots.
-/

noncomputable section
namespace TgfqtShortProof

section

/- Adapted from Goldbach-Proofs, PostgrhPolyaVinogradovBurgessShortChars/WeilStepanov.lean,
   Git blob cb2308de666326401eae9036a6e6dfe31ac4a43a, Apache-2.0.
   The roots now range over the whole finite field, and the exponent can be
   any divisor of the order of its unit group. -/

namespace Stepanov

open Polynomial Finset Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open scoped Classical

theorem poly_pow_card_comp {q k : ℕ} [Fact q.Prime] {K : Type} [Field K]
    [Fintype K] [CharP K q] (hcard : Fintype.card K = q ^ (2*k))
    (A : Finset K) (e'' : K → ℕ) :
    let Q := q ^ (2 * k)
    let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
    f ^ Q = f.comp (X ^ Q) := by
  intro Q f
  have hsub : ∀ α : K, (X - C α : K[X]) ^ Q = X ^ Q - C (α ^ Q) := by
    intro α
    have hadd : (X : K[X]) ^ Q = (X - C α + C α) ^ Q := by simp
    rw [add_pow_char_pow] at hadd
    rw [C_pow]
    linear_combination -hadd
  have hf_comp : f.comp ((X : K[X]) ^ Q) =
      ∏ a ∈ A, ((X : K[X]) ^ Q - C a) ^ e'' a := by
    dsimp [f]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [pow_comp, sub_comp]
  rw [hf_comp]
  dsimp [f]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul, mul_comm (e'' a) Q, pow_mul, hsub, ← show Fintype.card K = Q from hcard, FiniteField.pow_card]

theorem radical_irreducible {K : Type} [Field K] [Fintype K] (d' : ℕ)
    (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ Fintype.card K - 1)
    (A : Finset K) (e'' : K → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1) :
    let L := FractionRing K[X]
    let F₁ := FractionRing L[X]
    let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
    let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C a)) ^ e'' a
    let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
    let φ₁ : K[X] →+* L := algebraMap K[X] L
    let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
    let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
    Irreducible ((X : F₁[X]) ^ d' - C (φ₃ (φ₂ c₀))) := by
  intro L F₁ f f_Z c₀ φ₁ φ₂ φ₃
  have hf_monic : f.Monic := by
    refine monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hφ₁_inj : Function.Injective φ₁ := IsFractionRing.injective K[X] L
  have hφ₁_f : φ₁ f ≠ 0 := fun h => hf_ne0 (hφ₁_inj (h.trans (map_zero φ₁).symm))
  let α : K → L := fun a => φ₁ (C a)
  have hα_inj : Function.Injective α := fun a b hab =>
    C_injective (hφ₁_inj hab)
  let c₀L : L[X] := φ₂ c₀
  have hc₀L_eq : c₀L = C (φ₁ (f ^ (d' - 1))) * ∏ a ∈ A, (X - C (α a)) ^ e'' a := by
    dsimp [c₀L, c₀, φ₂, f_Z]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [Polynomial.map_pow, Polynomial.map_sub, α]
  have hc₀L_ne0 : c₀L ≠ 0 := by
    rw [hc₀L_eq]
    refine mul_ne_zero ?_ ?_
    · rw [C_ne_zero, map_pow]
      exact pow_ne_zero _ hφ₁_f
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hφ₃_inj : Function.Injective φ₃ := IsFractionRing.injective L[X] F₁
  have hc₀F_ne0 : φ₃ c₀L ≠ 0 := fun h => hc₀L_ne0 (hφ₃_inj (h.trans (map_zero φ₃).symm))
  have hrootMult_c₀ : ∀ a ∈ A, c₀L.rootMultiplicity (α a) = e'' a := by
    intro a ha
    rw [hc₀L_eq, rootMultiplicity_C_mul (by rw [map_pow]; exact pow_ne_zero _ hφ₁_f)]
    rw [← Finset.mul_prod_erase A _ ha]
    have h1_ne : (X - C (α a)) ^ e'' a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    have h2_ne : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [rootMultiplicity_mul (mul_ne_zero h1_ne h2_ne), rootMultiplicity_X_sub_C_pow]
    have hzero : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b).rootMultiplicity (α a) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      rw [IsRoot.def, eval_prod] at hroot
      have hne0 : (∏ b ∈ A.erase a, eval (α a) ((X - C (α b)) ^ e'' b)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        rw [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (hα_inj h.symm))
      exact hne0 hroot
    rw [hzero, add_zero]
  obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_gZ : orderOf gZ = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgZ, Nat.card_eq_fintype_card,
      Fintype.card_units]
  let m₁ := (Fintype.card K - 1) / d'
  have hm₁_mul : m₁ * d' = Fintype.card K - 1 := Nat.div_mul_cancel hd'_dvd
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hm₁_mul; have := Fintype.one_lt_card (α:=K); omega
  let ζ₀ : Kˣ := gZ ^ m₁
  have hord_ζ₀ : orderOf ζ₀ = d' := by
    dsimp [ζ₀]
    rw [orderOf_pow, hord_gZ, ← hm₁_mul, Nat.gcd_eq_right (dvd_mul_right m₁ d'),
      Nat.mul_div_cancel_left _ hm₁_pos]
  let embedKF₁ : K →+* F₁ := φ₃.comp (C.comp (φ₁.comp C))
  have hembed_inj : Function.Injective embedKF₁ :=
    hφ₃_inj.comp (C_injective.comp (hφ₁_inj.comp C_injective))
  let ζF : F₁ := embedKF₁ (algebraMap K K (ζ₀ : K))
  have hζF_ne0 : ζF ≠ 0 := by
    dsimp [ζF]
    intro h0
    have h1 : algebraMap K K (ζ₀ : K) = 0 :=
      hembed_inj (h0.trans (map_zero embedKF₁).symm)
    have hz : ((ζ₀ : Kˣ) : K) = 0 :=
      (algebraMap K K).injective (h1.trans (map_zero (algebraMap K K)).symm)
    exact Units.ne_zero ζ₀ hz
  have hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have hpowZ : embedKF₁ (algebraMap K K ((ζ₀ ^ (s₁ : ℕ) : Kˣ) : K)) =
        embedKF₁ (algebraMap K K ((ζ₀ ^ (s₂ : ℕ) : Kˣ) : K)) := by
      simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using hs
    have hvalZ : (ζ₀ ^ (s₁ : ℕ) : Kˣ) = (ζ₀ ^ (s₂ : ℕ) : Kˣ) := Units.ext <|
      (algebraMap K K).injective (hembed_inj hpowZ)
    exact Fin.ext ((pow_injOn_Iio_orderOf (x := ζ₀)) (by simp [hord_ζ₀])
      (by simp [hord_ζ₀]) hvalZ)
  have hζF_pow : ζF ^ d' = 1 := by
    have h1 : ζ₀ ^ d' = 1 := by rw [← hord_ζ₀]; exact pow_orderOf_eq_one ζ₀
    have : ((ζ₀ ^ d' : Kˣ) : K) = 1 := by rw [h1, Units.val_one]
    simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using
      congrArg (embedKF₁ ∘ algebraMap K K) this
  by_contra hred
  obtain ⟨m, hm_ge2, hm_dvd_d', y, hy_pow_m⟩ :=
    kummer_div_factor_root_in_base hd'2 hc₀F_ne0 hζF_ne0 hζF_inj hζF_pow hred
  obtain ⟨⟨u_L, v_L⟩, hv_L⟩ := IsLocalization.surj (nonZeroDivisors L[X]) y
  have hv_ne0 : v_L.1 ≠ 0 := nonZeroDivisors.ne_zero v_L.2
  have huv_eq : u_L ^ m = c₀L * v_L.1 ^ m := by
    apply hφ₃_inj
    have h1 : y * φ₃ v_L.1 = φ₃ u_L := hv_L
    calc
      φ₃ (u_L ^ m) = (φ₃ u_L) ^ m := map_pow _ _ _
      _ = (y * φ₃ v_L.1) ^ m := by rw [← h1]
      _ = y ^ m * (φ₃ v_L.1) ^ m := mul_pow _ _ _
      _ = φ₃ c₀L * φ₃ (v_L.1 ^ m) := by rw [hy_pow_m, map_pow]
      _ = φ₃ (c₀L * v_L.1 ^ m) := (map_mul _ _ _).symm
  have hu_ne0 : u_L ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at huv_eq
    exact mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0) huv_eq.symm
  have hrm_pow : ∀ (p : L[X]) (_hp : p ≠ 0) (n : ℕ) (a : L),
      (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
    intro p hp n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
      ring
  have hm_dvd_e : ∀ a ∈ A, m ∣ e'' a := by
    intro a ha
    have hmult := congrArg (fun p : L[X] => p.rootMultiplicity (α a)) huv_eq
    rw [hrm_pow u_L hu_ne0 m,
      rootMultiplicity_mul (mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0)),
      hrm_pow v_L.1 hv_ne0 m, hrootMult_c₀ a ha] at hmult
    have hdiff : m * u_L.rootMultiplicity (α a) = e'' a + m * v_L.1.rootMultiplicity (α a) := hmult
    have h1 : m ∣ m * u_L.rootMultiplicity (α a) := dvd_mul_right _ _
    rw [hdiff] at h1
    exact (Nat.dvd_add_left (dvd_mul_right m _)).mp h1
  have hm_dvd_gcd : m ∣ Nat.gcd d' (A.gcd e'') :=
    Nat.dvd_gcd hm_dvd_d' (Finset.dvd_gcd hm_dvd_e)
  rw [hgcd] at hm_dvd_gcd
  have : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hm_dvd_gcd
  omega

end Stepanov

end

namespace Stepanov

open Polynomial Finset Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open scoped Classical

theorem auxiliary_nonzero {K : Type} [Field K] [Fintype K]
    {q k : ℕ} [CharP K q] (hq : Nat.Prime q) [Fact q.Prime] (hcard : Fintype.card K = q ^ (2*k))
    (d' J D_g N : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q ^ (2*k) - 1)
    (A : Finset K) (e'' : K → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1)
    (hNd' : N * d' = q ^ (2 * k) - 1)
    (hdeg_lt : d' * (D_g + (d' - 1) * (∏ a ∈ A, (X - C a) ^ e'' a).natDegree) <
      q ^ (2 * k))
    (g : Fin d' → Fin J → K[X])
    (hg_ne0 : ∃ i j, g i j ≠ 0) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    stepanovPhi d' J (q ^ (2 * k)) N
      (∏ a ∈ A, (X - C a) ^ e'' a) g ≠ 0 := by
  let Q := q ^ (2 * k)
  let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
  let E := f.natDegree
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  let B : Fin d' → (K[X])[X] := fun i => ∑ j : Fin J, C (g i j) * X ^ (j : ℕ)
  let C_poly : Fin d' → (K[X])[X] := fun i => B i * C (f ^ (d' - 1 - (i : ℕ)))
  let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C a)) ^ e'' a
  let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
  let M' : Matrix (Fin d') (Fin d') (K[X])[X] := Matrix.of fun r j =>
    if h : (j : ℕ) ≤ (r : ℕ) then C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else c₀ * C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  have hB_deg : ∀ i : Fin d', degX (B i) ≤ D_g - 1 := by
    intro i
    refine (degX_sum_le Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (degX_mul_le _ _).trans ?_
    rw [degX_C, degX_X_pow, add_zero]
    have := hg_deg i j
    omega
  have hC_deg : ∀ i : Fin d', degX (C_poly i) + (i : ℕ) * E ≤ D_g + (d' - 1) * E := by
    intro i
    dsimp [C_poly]
    have h1 := degX_mul_le (B i) (C (f ^ (d' - 1 - (i : ℕ))))
    rw [degX_C] at h1
    have h2 : (f ^ (d' - 1 - (i : ℕ))).natDegree ≤ (d' - 1 - (i : ℕ)) * E := natDegree_pow_le
    have h3 := hB_deg i
    have hi : (i : ℕ) ≤ d' - 1 := by omega
    have hD_g : 0 < D_g := by obtain ⟨i₀, j₀, _⟩ := hg_ne0; have := hg_deg i₀ j₀; omega
    calc
      degX (B i * C (f ^ (d' - 1 - (i : ℕ)))) + (i : ℕ) * E
        ≤ (D_g - 1 + (d' - 1 - (i : ℕ)) * E) + (i : ℕ) * E := by gcongr; exact h1.trans (Nat.add_le_add h3 h2)
      _ = (D_g - 1) + ((d' - 1 - (i : ℕ)) + (i : ℕ)) * E := by ring
      _ = (D_g - 1) + (d' - 1) * E := by rw [Nat.sub_add_cancel hi]
      _ ≤ D_g + (d' - 1) * E := by omega
  have hdegX_fZ : degX f_Z = 0 := by
    dsimp [f_Z]
    have hle := degX_prod_le A fun a => (X - C (C a) : (K[X])[X]) ^ e'' a
    have hterm : ∀ a ∈ A, degX ((X - C (C a) : (K[X])[X]) ^ e'' a) = 0 := by
      intro a _
      induction e'' a with
      | zero => rw [pow_zero, ← C_1, degX_C, natDegree_one]
      | succ n ih =>
        rw [pow_succ]
        have := degX_mul_le ((X - C (C a) : (K[X])[X]) ^ n)
          (X - C (C a))
        rw [ih, degX_X_sub_C] at this
        omega
    have hsum0 : ∑ a ∈ A, degX ((X - C (C a) : (K[X])[X]) ^ e'' a) = 0 :=
      Finset.sum_eq_zero fun a ha => hterm a ha
    omega
  have hc₀_deg : degX c₀ ≤ (d' - 1) * E := by
    dsimp [c₀]
    have h1 := degX_mul_le (C (f ^ (d' - 1))) f_Z
    rw [degX_C, hdegX_fZ, add_zero] at h1
    exact h1.trans natDegree_pow_le
  have hM'_deg : ∀ r j : Fin d', degX (M' r j) + (r : ℕ) * E ≤ D_g + (d' - 1) * E + (j : ℕ) * E := by
    intro r j
    dsimp [M']
    split_ifs with hjr
    · let idx : Fin d' := ⟨(r : ℕ) - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have hidx : (idx : ℕ) + (j : ℕ) = (r : ℕ) := by dsimp [idx]; omega
      calc
        degX (C_poly idx) + (r : ℕ) * E
          = degX (C_poly idx) + (idx : ℕ) * E + (j : ℕ) * E := by rw [← hidx]; ring
        _ ≤ D_g + (d' - 1) * E + (j : ℕ) * E := Nat.add_le_add_right hi _
    · let idx : Fin d' := ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have h1 := degX_mul_le c₀ (C_poly idx)
      have hC_sub : degX (C_poly idx) ≤ D_g + (d' - 1) * E - (idx : ℕ) * E := by omega
      have hmul : degX c₀ + degX (C_poly idx) + (r : ℕ) * E ≤
          ((d' - 1) * E) + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E := by gcongr
      have hfin : (d' - 1) * E + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E ≤
          D_g + (d' - 1) * E + (j : ℕ) * E := by
        have hidx_eq : (idx : ℕ) + (j : ℕ) = (r : ℕ) + d' := by dsimp [idx]; omega
        have hle_i : (idx : ℕ) * E ≤ (d' - 1) * E := Nat.mul_le_mul_right E (by omega)
        have hsum1 : (d' - 1) * E + (r : ℕ) * E + E = (idx : ℕ) * E + (j : ℕ) * E := by
          calc
            (d' - 1) * E + (r : ℕ) * E + E = ((d' - 1) + 1 + (r : ℕ)) * E := by ring
            _ = ((r : ℕ) + d') * E := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d'), add_comm]
            _ = ((idx : ℕ) + (j : ℕ)) * E := by rw [← hidx_eq]
            _ = (idx : ℕ) * E + (j : ℕ) * E := by ring
        omega
      exact (Nat.add_le_add_right h1 _).trans (hmul.trans hfin)
  have hdet_deg : degX M'.det < Q := by
    rw [Matrix.det_apply]
    refine (degX_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (pow_pos hq.pos (2 * k))]
    intro σ _
    refine (degX_smul_int _ _).trans_lt ?_
    have hprod_le : degX (∏ r : Fin d', M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by
      have h1 := degX_prod_le (Finset.univ : Finset (Fin d')) fun r => M' (σ r) r
      have h2 : ∑ r : Fin d', (degX (M' (σ r) r) + (σ r : ℕ) * E) ≤
          ∑ r : Fin d', (D_g + (d' - 1) * E + (r : ℕ) * E) :=
        Finset.sum_le_sum fun r _ => hM'_deg (σ r) r
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
      have hperm : ∑ r : Fin d', ((σ r : ℕ) * E) = ∑ r : Fin d', ((r : ℕ) * E) :=
        Equiv.sum_comp σ (fun r : Fin d' => (r : ℕ) * E)
      rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have hsum_deg : ∑ r : Fin d', degX (M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by omega
      exact h1.trans hsum_deg
    exact hprod_le.trans_lt hdeg_lt
  intro hPhi0
  have hev_c₀ : evQ Q c₀ = (f * f ^ N) ^ d' := by
    dsimp [c₀]
    rw [map_mul]
    have h1 : evQ Q (C (f ^ (d' - 1))) = f ^ (d' - 1) := by simp [evQ]
    have h2 : evQ Q f_Z = f ^ Q := by
      have hcomp : evQ Q f_Z = f.comp (X ^ Q) := by
        dsimp [f_Z, f]
        rw [map_prod, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [map_pow, map_sub, pow_comp, sub_comp]
        simp [evQ, coe_eval₂RingHom]
      rw [hcomp]
      exact (poly_pow_card_comp hcard A e'').symm
    rw [h1, h2, ← pow_add]
    have hexp : (d' - 1) + Q = (1 + N) * d' := by
      have hQ1 : 1 ≤ Q := Nat.one_le_pow (2 * k) q hq.pos
      have hmul : (1 + N) * d' = d' + N * d' := by ring
      omega
    rw [hexp, mul_comm (1 + N) d', pow_mul, pow_add, pow_one, mul_pow, ← pow_mul, mul_comm d' N, pow_mul]
  let w : K[X] := f * f ^ N
  have hw_pow : w ^ d' = evQ Q c₀ := hev_c₀.symm
  have hlin : ∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) = 0 := by
    have hterm : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) =
        f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
      intro i
      dsimp [C_poly, B, w]
      rw [map_mul, map_sum]
      have hC : evQ Q (C (f ^ (d' - 1 - (i : ℕ)))) = f ^ (d' - 1 - (i : ℕ)) := by
        simp [evQ, coe_eval₂RingHom]
      have hterm_j : ∀ j : Fin J, evQ Q (C (g i j) * X ^ (j : ℕ)) = g i j * X ^ ((j : ℕ) * Q) := by
        intro j
        rw [map_mul, map_pow]
        simp [evQ, coe_eval₂RingHom, ← pow_mul, mul_comm Q (j : ℕ)]
      simp_rw [hterm_j, hC]
      rw [mul_pow, ← pow_mul f N (i : ℕ), mul_comm N (i : ℕ)]
      have hi_le : (i : ℕ) ≤ d' - 1 := by omega
      calc
        (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ (d' - 1 - (i : ℕ)) *
            (f ^ (i : ℕ) * f ^ ((i : ℕ) * N))
          = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              ((f ^ (d' - 1 - (i : ℕ)) * f ^ (i : ℕ)) * f ^ ((i : ℕ) * N)) := by ring
        _ = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              (f ^ (d' - 1) * f ^ ((i : ℕ) * N)) := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
        _ = f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hPhi_rew : (∑ i : Fin d', (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) =
        stepanovPhi d' J Q N f g := by
      unfold stepanovPhi
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hPhi_rew, hPhi0, mul_zero]
  let v : Fin d' → K[X] := fun r => w ^ (r : ℕ)
  have hM'_ev_v : ((evQ Q).mapMatrix M'.transpose).mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Pi.zero_apply, v]
    have hmul_j : (∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ)) * w ^ (j : ℕ) = 0 := by
      rw [hlin, zero_mul]
    rw [Finset.sum_mul] at hmul_j
    let termFn : Fin d' → K[X] := fun i =>
      if (i : ℕ) + (j : ℕ) < d' then evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ))
      else evQ Q c₀ * evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ) - d')
    have hterm_eq : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) * w ^ (j : ℕ) = termFn i := by
      intro i
      dsimp [termFn]
      split_ifs with hlt
      · rw [mul_assoc, ← pow_add]
      · have hexp : (i : ℕ) + (j : ℕ) = d' + ((i : ℕ) + (j : ℕ) - d') := by omega
        conv_lhs => rw [mul_assoc, ← pow_add, hexp, pow_add, hw_pow]
        ring
    simp_rw [hterm_eq] at hmul_j
    have hsum_rot : ∑ r : Fin d', evQ Q (M' r j) * w ^ (r : ℕ) = ∑ i : Fin d', termFn i := by
      refine Fintype.sum_equiv (finRot d' j).symm _ _ fun r => ?_
      dsimp only [finRot, Equiv.coe_fn_symm_mk, M', Matrix.of_apply, termFn]
      by_cases h1 : (j : ℕ) ≤ (r : ℕ)
      · have heq : (r : ℕ) - (j : ℕ) + (j : ℕ) = (r : ℕ) := Nat.sub_add_cancel h1
        simp only [h1, dite_true, Fin.val_mk, heq, r.2, ite_true]
      · have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
        have heq : (r : ℕ) + d' - (j : ℕ) + (j : ℕ) - d' = (r : ℕ) := by omega
        simp only [h1, dite_false, Fin.val_mk]
        simp only [h2, ite_false, heq, map_mul, mul_assoc]
    rw [hsum_rot, hmul_j]
  have hdet_ev0 : evQ Q M'.det = 0 := by
    have hdetT : ((evQ Q).mapMatrix M'.transpose).det = 0 := by
      have hadj := Matrix.adjugate_mul ((evQ Q).mapMatrix M'.transpose)
      have hmul := congrArg (fun M => (M.mulVec v) ⟨0, by omega⟩) hadj
      rw [← Matrix.mulVec_mulVec, hM'_ev_v, Matrix.mulVec_zero, Pi.zero_apply] at hmul
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, v, pow_zero,
        mul_one] using hmul.symm
    have hmap_det : ((evQ Q).mapMatrix M'.transpose).det = evQ Q M'.det := by
      rw [← RingHom.map_det, Matrix.det_transpose]
    exact hmap_det.symm.trans hdetT
  have hH0 : M'.det = 0 := evQ_eq_zero_imp (pow_pos hq.pos (2 * k)) hdet_deg hdet_ev0
  let L := FractionRing K[X]
  let F₁ := FractionRing L[X]
  let φ₁ : K[X] →+* L := algebraMap K[X] L
  let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
  let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
  let φ : (K[X])[X] →+* F₁ := φ₃.comp φ₂
  have hdet_F₁ : (φ.mapMatrix M').det = 0 := by
    rw [← RingHom.map_det, hH0, map_zero]
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_F₁
  obtain ⟨u, hu_ne0, hu_mul⟩ := hdet_F₁
  have hC_ne0 : ∃ i : Fin d', φ (C_poly i) ≠ 0 := by
    obtain ⟨i₀, j₀, hg_ne⟩ := hg_ne0
    have hφ_inj : Function.Injective φ := (IsFractionRing.injective L[X] F₁).comp
      (Polynomial.map_injective φ₁ (IsFractionRing.injective K[X] L))
    refine ⟨i₀, fun h0 => ?_⟩
    have hC0 : C_poly i₀ = 0 := hφ_inj (h0.trans (map_zero φ).symm)
    have hB0 : B i₀ = 0 := by
      dsimp [C_poly] at hC0
      have hfpow : (C (f ^ (d' - 1 - (i₀ : ℕ))) : (K[X])[X]) ≠ 0 := by
        rw [C_ne_zero]; exact pow_ne_zero _ hf_ne0
      exact (mul_eq_zero.mp hC0).resolve_right hfpow
    have hcoeff := congrArg (fun p : (K[X])[X] => p.coeff (j₀ : ℕ)) hB0
    dsimp [B] at hcoeff
    rw [coeff_finset_sum', Finset.sum_eq_single j₀] at hcoeff
    · simp only [coeff_C_mul_X_pow, ite_true] at hcoeff
      exact hg_ne hcoeff
    · intro j _ hjj₀
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hjj₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hM_eq : φ.mapMatrix M' = Matrix.of fun r j : Fin d' =>
      if h : (j : ℕ) ≤ (r : ℕ) then φ (C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩)
      else φ c₀ * φ (C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩) := by
    ext r j
    dsimp [M']
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_true]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_false, map_mul]
  rw [hM_eq] at hu_mul
  obtain ⟨Q_C, Q_U, hQC_ne0, hQU_ne0, hQC_deg, hQU_deg, hdvd_PW⟩ :=
    circulant_matrix_det_zero_dvd hd'2 (φ c₀) (fun i => φ (C_poly i)) hC_ne0 u hu_ne0 hu_mul
  have hPW_irr : Irreducible ((X : F₁[X]) ^ d' - C (φ c₀)) :=
    radical_irreducible d' hd'2 (hcard.symm ▸ hd'_dvd) A e'' hgcd
  have hPW_prime : Prime ((X : F₁[X]) ^ d' - C (φ c₀)) := hPW_irr.prime
  rcases hPW_prime.dvd_or_dvd hdvd_PW with hdiv1 | hdiv2
  · have hle := natDegree_le_of_dvd hdiv1 hQC_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega
  · have hle := natDegree_le_of_dvd hdiv2 hQU_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega

theorem finite_coset_bound {K : Type} [Field K] [Fintype K]
    {q k : ℕ} [CharP K q] (hq : Nat.Prime q) (hk : 1 ≤ k) [Fact q.Prime]
    (hcard : Fintype.card K = q ^ (2*k)) (d' : ℕ) (hd'2 : 2 ≤ d')
    (hd'_dvd : d' ∣ q ^ (2*k) - 1) (A : Finset K) (e'' : K → ℕ)
    (he''_le : ∀ a ∈ A, e'' a ≤ d')
    (hgcd : Nat.gcd (d') (A.gcd e'') = 1)
    (hk_big : 100 * (A.card * d' + 2) ^ 2 * (d') ^ 2 ≤ q ^ k)
    (c : K) :
    ((Finset.univ.filter fun x : K =>
      (∏ a ∈ A, (x - a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - a) ^ e'' a) ^
        ((q ^ (2 * k) - 1) / d') = c).card : ℝ) ≤
      (q ^ (2 * k) : ℝ) / (d' : ℝ) +
        (8 * (A.card * d' + 2) ^ 2 * d' + A.card * d' + 2 : ℕ) *
          (q : ℝ) ^ k := by
  let Q := q ^ (2 * k)
  let R := q ^ k
  let N := (Q - 1) / d'
  let f : K[X] := ∏ a ∈ A, (X - C (a)) ^ e'' a
  let E := f.natDegree
  have hE_le : E ≤ A.card * d' := by
    dsimp [E, f]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      ∑ a ∈ A, ((X - C (a) : K[X]) ^ e'' a).natDegree
        ≤ ∑ a ∈ A, e'' a := Finset.sum_le_sum fun a _ =>
            (natDegree_pow_le).trans (by simp)
      _ ≤ ∑ _a ∈ A, d' := Finset.sum_le_sum fun a ha => he''_le a ha
      _ = A.card * d' := by simp
  have hQ_eq : Q = R * R := by dsimp [Q, R]; rw [two_mul, pow_add]
  have hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R := by
    have hE' : E + 2 ≤ A.card * d' + 2 := by omega
    calc
      100 * (E + 2) ^ 2 * d' ^ 2 ≤ 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 := by gcongr
      _ ≤ R := hk_big
  let M := R
  let K₁ := 8 * (E + 2) ^ 2 * d'
  let J := M / d' + K₁
  let D_g := Q / (4 * d' * (E + 2))
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd
  have hNd' : N * d' = Q - 1 := Nat.div_mul_cancel hd_dvd_Q
  have hM_ge1 : 1 ≤ M := Nat.one_le_pow k q hq.pos
  have hparams := stepanov_param_ineqs (E := E) (d' := d') (R := R) hd'2 hR_big
  have hD_g_pos : 0 < D_g := by dsimp [D_g]; rw [hQ_eq]; exact hparams.1
  have hJ_pos : 0 < J := hparams.2.1
  have hdim_lt : M * (D_g + M * E + J) < d' * J * D_g := by
    dsimp [D_g, M, J, K₁]; rw [hQ_eq]; exact hparams.2.2.1
  obtain ⟨g, hg_ne0, hg_deg, hg_zero⟩ :=
    exists_nonzero_stepanov_coeff hd'2 hM_ge1 hD_g_pos hJ_pos f c hdim_lt
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    dsimp [D_g]; rw [hQ_eq]; exact hparams.2.2.2
  have hPhi_ne0 : stepanovPhi d' J Q N f g ≠ 0 :=
    auxiliary_nonzero hq hcard d' J D_g N hd'2 hd'_dvd A e'' hgcd hNd' hdeg_lt g hg_ne0 hg_deg
  have hQ_pow : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m := ⟨2 * k, by omega, rfl⟩
  have hMN : M ≤ N := by
    have hd'_lt_R : d' ≤ R - 1 := by
      have ha : 1 ≤ (E+2)^2 := Nat.one_le_pow _ _ (by omega)
      have hd : d' ≤ d'^2 := Nat.le_self_pow (by decide) d'
      have hb : 100 * d' ≤ 100 * (E+2)^2 * d'^2 := by
        calc
          100 * d' ≤ 100 * 1 * d'^2 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hd
          _ ≤ _ := by gcongr
      omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [hQ_eq]
    have hRd : R * d' ≤ R * (R - 1) := Nat.mul_le_mul_left R hd'_lt_R
    have hR1 : R * (R - 1) = R * R - R := Nat.mul_sub_one R R
    dsimp [M]
    omega
  let S_c := Finset.univ.filter fun x : K => f.eval x ≠ 0 ∧ (f.eval x) ^ N = c
  have hS_eq : S_c = Finset.univ.filter fun x : K =>
      (∏ a ∈ A, (x - a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - a) ^ e'' a) ^ ((q ^ (2 * k) - 1) / d') = c := by
    ext x
    simp [S_c, f, N, Q, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  rw [← hS_eq]
  let Φ := stepanovPhi d' J Q N f g
  have hroot_mult : ∀ x ∈ S_c, M ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hfx_ne0 : f.eval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
    have hfc : (f.eval x) ^ N = c := (Finset.mem_filter.mp hx).2.2
    have hxQ : x ^ Q = x := by
      have hc : Fintype.card K = Q := hcard
      rw [← hc]
      exact FiniteField.pow_card x
    have hderiv0 : ∀ b < M, (hasseDeriv b Φ).eval x = 0 := by
      intro b hb
      have hMQ : M < Q := by
        have h2R : 2 ≤ R := hq.two_le.trans (Nat.le_self_pow (by omega) q)
        have hlt : R * 1 < R * R := Nat.mul_lt_mul_of_pos_left (by omega) hM_ge1
        dsimp [M]; rw [hQ_eq]; omega
      have hid := stepanovP_eval_eq q hQ_pow (hb.trans hMQ) (hb.le.trans hMN) f c g hxQ hfc
      rw [hg_zero b hb, eval_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero b hfx_ne0)
    have hdvd_M : (X - C x) ^ M ∣ Φ := dvd_pow_of_hasseDeriv_eq_zero hderiv0
    exact (le_rootMultiplicity_iff hPhi_ne0).mpr hdvd_M
  have hsum_mult : M * S_c.card ≤ Φ.roots.card := by
    have hcount_le : ∀ (m : Multiset K) (T : Finset K), ∑ x ∈ T, m.count x ≤ m.card := by
      intro m T
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
        rw [Multiset.card_cons]
        have hsplit : ∑ x ∈ T, (a ::ₘ m).count x =
            (if a ∈ T then 1 else 0) + ∑ x ∈ T, m.count x := by
          have hterm : ∀ x ∈ T, (a ::ₘ m).count x =
              (if x = a then 1 else 0) + m.count x := by
            intro x _
            by_cases hxa : x = a
            · subst hxa; simp [Multiset.count_cons_self]; omega
            · simp [Multiset.count_cons_of_ne hxa, hxa]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hsplit]
        split_ifs <;> omega
    calc
      M * S_c.card = ∑ _x ∈ S_c, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S_c, Φ.rootMultiplicity x := Finset.sum_le_sum fun x hx => hroot_mult x hx
      _ = ∑ x ∈ S_c, Φ.roots.count x := by simp [Polynomial.count_roots]
      _ ≤ Φ.roots.card := hcount_le Φ.roots S_c
  have hPhi_deg : Φ.natDegree ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by
    unfold Φ stepanovPhi
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    have hg1 : (g i j).natDegree ≤ D_g := (hg_deg i j).le
    have hf1 : (f ^ ((i : ℕ) * N)).natDegree ≤ (d' - 1) * N * E := by
      refine natDegree_pow_le.trans ?_
      have hi : (i : ℕ) ≤ d' - 1 := by omega
      exact Nat.mul_le_mul_right E (Nat.mul_le_mul_right N hi)
    have hx1 : ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree ≤ (J - 1) * Q := by
      refine (natDegree_X_pow_le _).trans ?_
      have hj : (j : ℕ) ≤ J - 1 := by omega
      exact Nat.mul_le_mul_right Q hj
    calc
      (g i j * f ^ ((i : ℕ) * N) * X ^ ((j : ℕ) * Q)).natDegree
        ≤ (g i j * f ^ ((i : ℕ) * N)).natDegree + ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
            natDegree_mul_le
      _ ≤ (g i j).natDegree + (f ^ ((i : ℕ) * N)).natDegree +
            ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by gcongr
  have hM_mul_le : R * S_c.card ≤ D_g + (d' - 1) * N * E + (J - 1) * Q :=
    hsum_mult.trans ((Polynomial.card_roots' Φ).trans hPhi_deg)
  simpa [Q, R, Nat.cast_pow] using
    stepanov_final_real_bound hQ_eq hd'2 hM_ge1 hE_le rfl rfl (Nat.div_le_self Q _) hNd' hM_mul_le

end Stepanov

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate

/- Character sums and coefficients of their logarithmic derivatives. -/

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : Polynomial K}

theorem tw_mul_row (χ : MulChar (AdjoinRoot g) ℂ) {n k : ℕ} (hk : k ≤ n)
    {d : Polynomial K} (hd : d ∈ mon k) :
    (∑ f ∈ sel (mon n) (fun f => d ∣ f), χ (AdjoinRoot.mk g f)) =
      χ (AdjoinRoot.mk g d) * charCoeff χ (n-k) := by
  obtain ⟨hm, hdeg⟩ := mem_mon_iff.mp hd
  rw [charCoeff, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun b _ => d*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, hbd⟩ := mem_mon_iff.mp hb
    rw [mem_sel, mem_mon_iff]
    refine ⟨⟨hm.mul hb, ?_⟩, dvd_mul_right d b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero, hdeg, hbd, Nat.add_sub_of_le hk]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro f hf
    rw [mem_sel, mem_mon_iff] at hf
    obtain ⟨⟨hf, hn⟩, b, rfl⟩ := hf
    have hb := hm.of_mul_monic_left hf
    rw [natDegree_mul hm.ne_zero hb.ne_zero, hdeg] at hn
    exact ⟨b, mem_mon_iff.mpr ⟨hb, by omega⟩, rfl⟩
  · intro b _
    rw [map_mul, map_mul]

theorem tw_divisor_row (χ : MulChar (AdjoinRoot g) ℂ) {n k : ℕ} (hk : k ≤ n) :
    (∑ f ∈ mon n, (((sel (mon k) (fun d => d ∣ f)).sum Λ : ℝ) : ℂ) * χ (AdjoinRoot.mk g f)) =
      psi χ k * charCoeff χ (n-k) := by
  simp only [sel, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter,
    apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm, psi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, mul_assoc, ← tw_mul_row χ hk hd]
  rfl

theorem tw_log_derivative (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, psi χ k * charCoeff χ (n-k)) = n * charCoeff χ n := by
  have he (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :=
    (tw_divisor_row χ (Finset.mem_Icc.mp hk).2).symm
  rw [Finset.sum_congr rfl he, Finset.sum_comm, charCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hdeg : (∑ k ∈ Finset.Icc 1 n, (sel (mon k) (fun d => d ∣ f)).sum Λ) = n := by
    obtain ⟨hm, hn⟩ := mem_mon_iff.mp hf
    rw [← hn]
    exact sum_lambda_monic_divisors hm
  rw [hdeg, Complex.ofReal_natCast]

end

section

section FixedNorm

variable {G : Type} [Group G] [Fintype G] {E : Type} [Field E] [Fintype E]
  [MulSemiringAction G E] [FaithfulSMul G E]

theorem fixed_norm_surjective {x : E} (hx : ∀ g : G, g • x = x) :
    ∃ y : E, ∏ g : G, g • y = x := by
  let F := FixedPoints.subfield G E
  have hx' : x ∈ F := hx
  let _ : Module.Finite F E := .of_finite
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective F E ⟨x, hx'⟩
  refine ⟨y, ?_⟩
  calc
    _ = ∏ σ : Gal(E/F), σ y :=
      Fintype.prod_equiv (IsGaloisGroup.mulEquivAlgEquiv G F E).toEquiv _ _ (fun _ => rfl)
    _ = x := by rw [← Algebra.norm_eq_prod_automorphisms, hy]; rfl

end FixedNorm

variable (K : Type) [Field K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E]

def spike (a z : E) : E[X] :=
  1 + C (z-1) * (1 - (X - C a)^(Fintype.card E - 1))

theorem spike_eval (a z b : E) : (spike a z).eval b = if b = a then z else 1 := by
  have ht : Fintype.card E - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  by_cases h : b = a
  · simp [spike, h, zero_pow ht]
  · simp [spike, h, FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h)]

def spikeOrbit (a z : E) : E[X] := ∏ σ : Gal(E/K), spike (σ a) (σ z)

omit [Module.Finite K E] in
theorem spike_map (a z : E) (σ : Gal(E/K)) :
    (spike a z).map σ.toRingEquiv.toRingHom = spike (σ a) (σ z) := by
  simp [spike, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

theorem spikeOrbit_lift (a z : E) :
    ∃ f : K[X], f.map (algebraMap K E) = spikeOrbit K a z := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro i
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  have he : (spikeOrbit K a z).map τ.toRingEquiv.toRingHom = spikeOrbit K a z := by
    rw [spikeOrbit, Polynomial.map_prod]
    refine Fintype.prod_bijective _ (Group.mulLeft_bijective τ) _ _ fun σ => ?_
    rw [spike_map, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have hh := congrArg (fun P : E[X] => P.coeff i) he
  rw [Polynomial.coeff_map] at hh
  exact hh

def spikeNorm (a z : E) : K[X] := (spikeOrbit_lift K a z).choose

theorem spikeNorm_eval (a z b : E) :
    aeval b (spikeNorm K a z) = ∏ σ : Gal(E/K), if b = σ a then σ z else 1 := by
  rw [aeval_def, ← Polynomial.eval_map, spikeNorm, (spikeOrbit_lift K a z).choose_spec, spikeOrbit, eval_prod]
  simp only [spike_eval]

theorem spikeNorm_mul (a z w b : E) :
    aeval b (spikeNorm K a (z*w)) = aeval b (spikeNorm K a z * spikeNorm K a w) := by
  rw [map_mul, spikeNorm_eval, spikeNorm_eval, spikeNorm_eval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  split <;> simp

theorem spikeNorm_diag (a z : E) :
    aeval a (spikeNorm K a z) =
      ∏ τ : MulAction.stabilizer Gal(E/K) a, (τ.val z) := by
  rw [spikeNorm_eval, ← Finset.prod_filter]
  refine Finset.prod_subtype _ (p := fun σ => σ ∈ MulAction.stabilizer Gal(E/K) a) ?_
    (fun σ : Gal(E/K) => σ z)
  intro σ
  rw [mem_filter, MulAction.mem_stabilizer_iff, and_iff_right (mem_univ _)]
  exact eq_comm

theorem spikeNorm_surjective (a x : E) (h : ∀ σ : Gal(E/K), σ a = a → σ x = x) :
    ∃ z : E, aeval a (spikeNorm K a z) = x := by
  let H := MulAction.stabilizer Gal(E/K) a
  have he : ∀ σ : H, σ • x = x := fun σ => h σ.val σ.property
  obtain ⟨z, hz⟩ := fixed_norm_surjective he
  exact ⟨z, (spikeNorm_diag K a z).trans hz⟩

end

/- Decompose the character after extending the ground field. -/

section

variable {K : Type} [Field K] [Fintype K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

def piece (χ : MulChar (AdjoinRoot g) ℂ) (a z : E) : ℂ :=
  χ (AdjoinRoot.mk g (spikeNorm K a z))

theorem piece_one (χ : MulChar (AdjoinRoot g) ℂ)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits) (a : E) :
    piece χ a 1 = 1 := by
  have ht : AdjoinRoot.mk g (spikeNorm K a 1) = AdjoinRoot.mk g 1 := by
    apply mk_eq_by_roots hg hs he
    intro x _
    simp [spikeNorm_eval]
  rw [piece, ht, map_one, map_one]

theorem piece_mul (χ : MulChar (AdjoinRoot g) ℂ)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    (a z w : E) : piece χ a (z*w) = piece χ a z * piece χ a w := by
  have ht := mk_eq_by_roots hg hs he (fun b _ => spikeNorm_mul K a z w b)
  rw [piece, ht, map_mul, map_mul]
  rfl

omit [Fintype K] in
theorem piece_zero (χ : MulChar (AdjoinRoot g) ℂ) {a : E} (ha : a ∈ splitRoots E g) :
    piece χ a 0 = 0 := by
  apply MulChar.map_nonunit
  intro hu
  apply eval_ne_of_unit hu ha
  rw [spikeNorm_eval]
  exact Finset.prod_eq_zero (mem_univ 1) (by simp)

theorem piece_ne_zero (χ : MulChar (AdjoinRoot g) ℂ)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    (a : E) {z : E} (hz : z ≠ 0) : piece χ a z ≠ 0 := by
  intro h
  have ht := piece_mul χ hg hs he a z z⁻¹
  rw [mul_inv_cancel₀ hz, piece_one χ hg hs he, h, zero_mul] at ht
  exact one_ne_zero ht

theorem piece_decomp (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic)
    (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits) (x : E) :
    χ (AdjoinRoot.mk g (orbitPoly K x)) = ∏ a ∈ splitRoots E g, piece χ a (a-x) := by
  unfold piece
  rw [← map_prod, ← map_prod]
  refine congrArg χ (mk_eq_by_roots hg hs he fun y hy => ?_)
  rw [map_prod, aeval_def, ← Polynomial.eval_map, orbitPoly_map, eval_prod]
  simp only [spikeNorm_eval]
  rw [Finset.prod_comm (s:=splitRoots E g) (t:=univ)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have heq (a : E) : (y = σ a) ↔ a = σ⁻¹ y := by
    constructor
    · rintro rfl
      rw [← AlgEquiv.mul_apply, inv_mul_cancel]
      rfl
    · rintro rfl
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]
      rfl
  simp_rw [heq]
  rw [Finset.prod_ite_eq', ite_eq_left (sigma_splitRoots hy σ⁻¹), map_sub,
    ← AlgEquiv.mul_apply, mul_inv_cancel, eval_sub, eval_X, eval_C]
  rfl

end

section

variable {K : Type} [Field K] [Fintype K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

omit [Fintype K] in
theorem inverse_value (a : E) (f : K[X]) :
    ∃ z : E, aeval a (spikeNorm K a z) = (aeval a f)⁻¹ := by
  apply spikeNorm_surjective
  intro σ hσ
  rw [map_inv₀, ← sigma_eval, hσ]

omit [Fintype K] in
theorem spike_off {a b : E} (f : K[X]) {z : E}
    (hz : aeval a (spikeNorm K a z) = (aeval a f)⁻¹)
    (hb : aeval b f = 1) : aeval b (spikeNorm K a z) = 1 := by
  by_cases h : ∃ σ : Gal(E/K), σ a = b
  · obtain ⟨σ, rfl⟩ := h
    rw [sigma_eval, hz, map_inv₀, ← sigma_eval, hb, inv_one]
  · rw [spikeNorm_eval]
    exact Finset.prod_eq_one fun σ _ => ite_eq_right fun he => h ⟨σ, he.symm⟩

theorem support_induction (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic)
    (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    (ht : ∀ a ∈ splitRoots E g, ∀ z : E, z ≠ 0 → piece χ a z = 1)
    (S : Finset E) (hS : S ⊆ splitRoots E g) (f : K[X])
    (hf : χ (AdjoinRoot.mk g f) ≠ 0)
    (houtside : ∀ x ∈ splitRoots E g, x ∉ S → aeval x f = 1) :
    χ (AdjoinRoot.mk g f) = 1 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hu : AdjoinRoot.mk g f = AdjoinRoot.mk g 1 := by
      refine mk_eq_by_roots hg hs he (fun x hx => ?_)
      rw [houtside x hx (notMem_empty x), map_one]
    rw [hu, map_one, map_one]
  | @insert a S ha ih =>
    have hsa := hS (mem_insert_self a S)
    have hunit : IsUnit (AdjoinRoot.mk g f) := by
      by_contra hc
      exact hf (MulChar.map_nonunit χ hc)
    have hf0 := eval_ne_of_unit hunit hsa
    obtain ⟨z, hz⟩ := inverse_value a f
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, spikeNorm_eval, Finset.prod_eq_zero (mem_univ 1) (by simp)] at hz
      exact (inv_ne_zero hf0) hz.symm
    have hc : χ (AdjoinRoot.mk g (f * spikeNorm K a z)) = χ (AdjoinRoot.mk g f) := by
      rw [map_mul, map_mul, show χ (AdjoinRoot.mk g (spikeNorm K a z)) = 1 from ht a hsa z hz0,
        mul_one]
    rw [← hc]
    refine ih (fun b hb => hS (mem_insert_of_mem hb)) _ (hc ▸ hf) ?_
    intro b hb hbs
    rw [map_mul]
    by_cases h : b = a
    · rw [h, hz, mul_inv_cancel₀ hf0]
    have hb1 := houtside b hb (by simp [h, hbs])
    rw [hb1, spike_off f hz hb1, one_mul]

theorem piece_nontrivial (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits)
    {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    ∃ a ∈ splitRoots E g, ∃ z : E, z ≠ 0 ∧ piece χ a z ≠ 1 := by
  by_contra! h
  apply hχ
  ext u
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot g)
  have hu : χ (AdjoinRoot.mk g f) ≠ 0 := by
    rw [hf]
    exact (u.isUnit.map χ).ne_zero
  rw [MulChar.one_apply u.isUnit, ← hf]
  exact support_induction χ hg hs he h _ (Finset.Subset.refl _) f hu
    fun x hx hh => (hh hx).elim

end

section

section Order
variable {ι : Type} {A : Finset ι} {y : ι → ℂ}

theorem common_order {B : ℕ} (hB : 0 < B)
    (hpow : ∀ i ∈ A, y i ^ B = 1) (hne : ∃ i ∈ A, y i ≠ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧ (∀ i ∈ A, y i ^ d = 1) ∧
      ∀ N : ℕ, (∀ i ∈ A, y i ^ N = 1) → d ∣ N := by
  let P := fun d : ℕ => 0 < d ∧ ∀ i ∈ A, y i ^ d = 1
  have ex : ∃ d, P d := ⟨B, hB, hpow⟩
  let d := Nat.find ex
  have hd : P d := Nat.find_spec ex
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hd1 : d = 1 := Nat.le_antisymm (by omega) hd.1
    obtain ⟨i, hi, hy⟩ := hne
    have hi' := hd.2 i hi
    rw [hd1, pow_one] at hi'
    exact hy hi'
  refine ⟨d, hd2, Nat.find_min' ex ⟨hB, hpow⟩, hd.2, ?_⟩
  intro N hN
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra h
  apply Nat.find_min ex (Nat.mod_lt N hd.1)
  refine ⟨Nat.pos_of_ne_zero h, ?_⟩
  intro i hi
  have hh := hN i hi
  nth_rw 1 [← Nat.mod_add_div N d] at hh
  rwa [pow_add, pow_mul, hd.2 i hi, one_pow, mul_one] at hh

theorem phase_vector {B N : ℕ} (hB : 0 < B)
    (hpow : ∀ i ∈ A, y i ^ B = 1) (hN : ∀ i ∈ A, y i ^ N = 1)
    (hne : ∃ i ∈ A, y i ≠ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧ d ∣ N ∧ ∃ (ζ : ℂ) (e : ι → ℕ),
      IsPrimitiveRoot ζ d ∧ Nat.gcd d (A.gcd e) = 1 ∧
      ∀ a ∈ A, 1 ≤ e a ∧ e a ≤ d ∧ y a = ζ ^ e a := by
  obtain ⟨d, hd, hb, hy, hmin⟩ := common_order hB hpow hne
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ d
  have hc (a : ι) : ∃ j : ℕ, a ∈ A → 1 ≤ j ∧ j ≤ d ∧ y a = ζ^j := by
    by_cases ha : a ∈ A
    · obtain ⟨j, hj, hj'⟩ := hζ.eq_pow_of_pow_eq_one (hy a ha)
      by_cases hz : j = 0
      · rw [hz, pow_zero] at hj'
        exact ⟨d, fun _ => ⟨by omega, le_rfl, hj'.symm.trans hζ.pow_eq_one.symm⟩⟩
      · exact ⟨j, fun _ => ⟨by omega, hj.le, hj'.symm⟩⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose e he using hc
  refine ⟨d, hd, hb, hmin _ hN, ζ, e, hζ, ?_, he⟩
  let t := Nat.gcd d (A.gcd e)
  have htd : t ∣ d := Nat.gcd_dvd_left _ _
  have ht := Nat.pos_of_dvd_of_pos htd (show 0 < d by omega)
  have hdiv : d ∣ d / t := by
    apply hmin
    intro a ha
    have hta : t ∣ e a := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd ha)
    obtain ⟨l, hl⟩ := hta
    have hid : e a * (d / t) = d*l := by
      rw [hl, mul_right_comm, Nat.mul_div_cancel' htd]
    rw [(he a ha).2.2, ← pow_mul, hid, pow_mul, hζ.pow_eq_one, one_pow]
  have htd' : t = 1 := by
    have hed := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) htd) ht) hdiv
    have hdt := (Nat.le_div_iff_mul_le ht).mp hed
    have hle : t ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hdt) (by omega : 0 < d)
    omega
  exact htd'

end Order

end

section

variable {K : Type} [Field K] [Fintype K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

omit [Fintype K] [Algebra K E] [Module.Finite K E] in
theorem cyclic_base (E : Type) [Field E] [Fintype E] :
    ∃ u : E, IsPrimitiveRoot u (Fintype.card E - 1) ∧
      ∀ z : E, z ≠ 0 → ∃ j : ℕ, u^j = z := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α:=Eˣ)
  refine ⟨u, IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_), ?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units]
  · intro z hz
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 z hz)))
    exact ⟨k, by rw [← Units.val_pow_eq_pow_val, hk]; rfl⟩

theorem piece_pow (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) (a z : E) (n : ℕ) :
    piece χ a (z^n) = piece χ a z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, piece_one χ hg hs he]
  | succ n ih => rw [pow_succ, piece_mul χ hg hs he, ih, pow_succ]

theorem piece_uniform (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) (a : E) {z : E} (hz : z ≠ 0)
    [Fintype (AdjoinRoot g)] :
    piece χ a z ^ (Fintype.card (AdjoinRoot g)ˣ) = 1 := by
  have hu : IsUnit (AdjoinRoot.mk g (spikeNorm K a z)) := by
    by_contra h
    exact piece_ne_zero χ hg hs he a hz (MulChar.map_nonunit χ h)
  obtain ⟨u, hu⟩ := hu
  rw [piece, ← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]

theorem piece_phases [Fintype (AdjoinRoot g)] {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    {u : E} (hu : IsPrimitiveRoot u (Fintype.card E - 1))
    (hgen : ∀ z : E, z ≠ 0 → ∃ j : ℕ, u^j = z) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ Fintype.card (AdjoinRoot g)ˣ ∧ d ∣ Fintype.card E - 1 ∧
      ∃ (ζ : ℂ) (e : E → ℕ), IsPrimitiveRoot ζ d ∧ Nat.gcd d ((splitRoots E g).gcd e) = 1 ∧
        ∀ a ∈ splitRoots E g, 1 ≤ e a ∧ e a ≤ d ∧ piece χ a u = ζ ^ e a := by
  have hu0 := hu.ne_zero (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)
  refine phase_vector (y:=fun a => piece χ a u) Fintype.card_pos
    (fun i _ => piece_uniform χ hg hs he i hu0) ?_ ?_
  · intro a _
    rw [← piece_pow χ hg hs he, hu.pow_eq_one, piece_one χ hg hs he]
  · obtain ⟨a, ha, z, hz, hc⟩ := piece_nontrivial hg hs he hχ
    obtain ⟨j, rfl⟩ := hgen z hz
    refine ⟨a, ha, ?_⟩
    intro h
    rw [piece_pow χ hg hs he, h, one_pow] at hc
    exact hc rfl

def evalFactors (A : Finset E) (e : E → ℕ) (x : E) := ∏ a ∈ A, (x-a) ^ e a

def evaluateChars (χ : MulChar (AdjoinRoot g) ℂ) (x : E) :=
  ∏ a ∈ splitRoots E g, piece χ a (x-a)

omit [Fintype E] in
theorem evalFactors_nonzero {A : Finset E} {e : E → ℕ} (he : ∀ a ∈ A, 1 ≤ e a) (x : E) :
    evalFactors A e x ≠ 0 ↔ x ∉ A := by
  constructor
  · exact fun hn hx => hn (Finset.prod_eq_zero hx (by rw [sub_self, zero_pow
      (show e x ≠ 0 from Nat.one_le_iff_ne_zero.mp (he x hx))]))
  · intro hx
    exact Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr
      (fun h => hx (h ▸ ha)))

theorem phases_at (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) {u : E}
    (hgen : ∀ z : E, z ≠ 0 → ∃ j : ℕ, u^j = z)
    {ζ : ℂ} {e : E → ℕ} (hv : ∀ a ∈ splitRoots E g, piece χ a u = ζ ^ e a)
    {x : E} (hx : x ∉ splitRoots E g) :
    ∃ t : ℕ, evalFactors (splitRoots E g) e x = u^t ∧ evaluateChars χ x = ζ^t := by
  have hp (a : E) : ∃ i : ℕ, a ∈ splitRoots E g → u^i = x-a := by
    by_cases ha : a ∈ splitRoots E g
    · obtain ⟨i, hi⟩ := hgen (x-a) (sub_ne_zero.mpr (fun h => hx (h ▸ ha)))
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose j hj using hp
  refine ⟨∑ a ∈ splitRoots E g, j a * e a, ?_, ?_⟩
  · rw [evalFactors, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun a ha => by rw [pow_mul, hj a ha]
  · rw [evaluateChars, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← hj a ha, piece_pow χ hg hs he, hv a ha, mul_comm, pow_mul]

omit [Fintype K] in
theorem evaluateChars_zero (χ : MulChar (AdjoinRoot g) ℂ) {x : E} (hx : x ∈ splitRoots E g) :
    evaluateChars χ x = 0 := by
  exact Finset.prod_eq_zero hx (by rw [sub_self, piece_zero χ hx])

theorem orbit_norm_sum (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) :
    ‖∑ x : E, χ (AdjoinRoot.mk g (orbitPoly K x))‖ = ‖∑ x : E, evaluateChars χ x‖ := by
  let c := ∏ a ∈ splitRoots E g, piece χ a (-1)
  have hc : c^2 = 1 := by
    unfold c
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun a _ => by
      rw [← piece_pow χ hg hs he, neg_one_sq, piece_one χ hg hs he]
  have h (x : E) :
      χ (AdjoinRoot.mk g (orbitPoly K x)) = c * evaluateChars χ x := by
    rw [piece_decomp χ hg hs he, evaluateChars, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [← piece_mul χ hg hs he, neg_one_mul, neg_sub]
  simp_rw [h]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_eq_one_of_pow_eq_one hc (by decide), one_mul]

end

section

section

variable {E : Type} [Field E] [Fintype E] {d : ℕ}

omit [Fintype E] in
theorem power_class {w : E} {ζ : ℂ} (hw : IsPrimitiveRoot w d)
    (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (t : ℕ) :
    ∃ i < d, w^t = w^i ∧ ζ^t = ζ^i := by
  have hw' := IsPrimitiveRoot.iff_orderOf.mp hw
  have hζ' := IsPrimitiveRoot.iff_orderOf.mp hζ
  refine ⟨t % d, Nat.mod_lt t hd, ?_, ?_⟩
  · rw [← hw', pow_mod_orderOf]
  · rw [← hζ', pow_mod_orderOf]

def powerCoset (F : E → E) (N : ℕ) (c : E) : Finset E :=
  Finset.univ.filter fun x => F x ≠ 0 ∧ (F x)^N = c

theorem coset_indicator {F : E → E} {N : ℕ} {w : E} (hw : IsPrimitiveRoot w d)
    {x : E} (hx : F x ≠ 0) {j : ℕ} (hj : j < d) (hc : F x ^ N = w ^ j)
    {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ i ∈ range d, if x ∈ powerCoset F N (w^i) then f i else 0) = f j := by
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
  · exact ite_eq_left (mem_filter.mpr ⟨mem_univ _, hx, hc⟩)
  · intro i hi hne
    apply ite_eq_right
    intro hm
    have h := (mem_filter.mp hm).2.2
    exact hne (hw.pow_inj (mem_range.mp hi) hj (h.symm.trans hc))

theorem coset_grouping {F : E → E} {N : ℕ} {w : E} (hw : IsPrimitiveRoot w d)
    (A : Finset E) (hf : ∀ x, F x ≠ 0 ↔ x ∉ A)
    (Y : E → ℂ) (hzero : ∀ x ∈ A, Y x = 0) (ζ : ℂ)
    (ht : ∀ x ∉ A, ∃ i < d, F x ^ N = w^i ∧ Y x = ζ^i) :
    let counts := fun i : ℕ => (powerCoset F N (w^i)).card
    (∑ i ∈ range d, counts i) + A.card = Fintype.card E ∧
      ∑ x : E, Y x = ∑ i ∈ range d, (counts i : ℂ) * ζ^i := by
  intro counts
  have htotal (x : E) :
      (∑ i ∈ range d, if x ∈ powerCoset F N (w^i) then 1 else 0) + (if x ∈ A then 1 else 0) =
        (1:ℕ) := by
    by_cases hx : x ∈ A
    · simp [powerCoset, hf, hx]
    · obtain ⟨i, hi, hc, _⟩ := ht x hx
      rw [coset_indicator hw ((hf x).mpr hx) hi hc (fun _ => (1:ℕ)), ite_eq_right hx, add_zero]
  have hex (x : E) :
      (∑ i ∈ range d, if x ∈ powerCoset F N (w^i) then ζ^i else 0) = Y x := by
    by_cases hx : x ∈ A
    · simp [powerCoset, hf, hx, hzero x hx]
    · obtain ⟨i, hi, hc, he⟩ := ht x hx
      rw [coset_indicator hw ((hf x).mpr hx) hi hc (fun i => ζ^i), he]
  constructor
  · have hb := Finset.sum_congr (s₁ := univ) rfl (fun x _ => htotal x)
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hb
    simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, counts] using hb
  · simp_rw [← hex]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]

end

theorem coset_sum_bound {d m Q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (hd : 2 ≤ d)
    (counts : ℕ → ℕ) (htotal : (∑ i ∈ range d, counts i) + m = Q)
    {H : ℝ} (hu : ∀ i ∈ range d, (counts i : ℝ) ≤ (Q:ℝ)/d + H) :
    ‖∑ i ∈ range d, (counts i : ℂ) * ζ^i‖ ≤ d * H + m := by
  let B := (Q:ℝ)/d + H
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have he : (∑ i ∈ range d, (counts i : ℂ) * ζ^i) =
      ∑ i ∈ range d, ((counts i : ℂ) - B) * ζ^i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hζ.geom_sum_eq_zero hd, mul_zero, sub_zero]
  have ht : (∑ i ∈ range d, (counts i:ℝ)) + m = Q := by exact_mod_cast htotal
  rw [he]
  calc
    _ ≤ ∑ i ∈ range d, ‖((counts i : ℂ) - B) * ζ^i‖ := norm_sum_le _ _
    _ = ∑ i ∈ range d, (B - counts i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_mul, norm_pow, hn, one_pow, mul_one, norm_sub_rev,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hu i hi))]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      unfold B
      rw [mul_add, mul_div_cancel₀ _ hd0]
      linarith only [ht]

def stepLimit (m B : ℕ) : ℕ := 100 * (m*B+2)^2 * B^2

def stepError (m B : ℕ) : ℕ := 8 * (m*B+2)^2 * B + m*B + 2

def stepCost (m B : ℕ) : ℝ := B * (stepError m B : ℝ) + m

theorem stepCost_nonneg (m B : ℕ) : 0 ≤ stepCost m B := by
  unfold stepCost
  positivity

theorem bound_directed {E : Type} [Field E] [Fintype E] {p k : ℕ} [CharP E p]
    (hp : p.Prime) (hk : 1 ≤ k) (hc : Fintype.card E = p^(2*k))
    (A : Finset E) {B d : ℕ} (hbd : stepLimit A.card B ≤ p^k)
    (hd : 2 ≤ d) (hB : d ≤ B) (hdN : d ∣ Fintype.card E - 1)
    {u : E} (hu : IsPrimitiveRoot u (Fintype.card E - 1))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    {e : E → ℕ} (hgcd : Nat.gcd d (A.gcd e) = 1) (he : ∀ a ∈ A, 1 ≤ e a ∧ e a ≤ d)
    (Y : E → ℂ) (hzero : ∀ x ∈ A, Y x = 0)
    (ht : ∀ x ∉ A, ∃ t : ℕ, evalFactors A e x = u^t ∧ Y x = ζ^t) :
    ‖∑ x : E, Y x‖ ≤ stepCost A.card B * (p:ℝ)^k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let N := (Fintype.card E - 1) / d
  let w := u ^ N
  have hw : IsPrimitiveRoot w d :=
    hu.pow (Nat.sub_pos_of_lt Fintype.one_lt_card) (Nat.div_mul_cancel hdN).symm
  have hclass (x : E) (hx : x ∉ A) :
      ∃ i < d, evalFactors A e x ^ N = w^i ∧ Y x = ζ^i := by
    obtain ⟨t, htx, hty⟩ := ht x hx
    rw [htx, hty, ← pow_mul, Nat.mul_comm, pow_mul]
    exact power_class hw hζ (by omega) t
  have hh := coset_grouping (N:=N) hw A (evalFactors_nonzero (e:=e)
    (fun a ha => (he a ha).1)) Y hzero ζ hclass
  dsimp only at hh
  rw [hh.2]
  let T := stepError A.card B
  have hcap (i : ℕ) (_ : i ∈ range d) :
      ((powerCoset (evalFactors A e) N (w^i)).card : ℝ) ≤
      (Fintype.card E : ℝ)/d + (T : ℝ) * (p:ℝ)^k := by
    have hD : stepLimit A.card d ≤ stepLimit A.card B := by unfold stepLimit; gcongr
    have hT : stepError A.card d ≤ T := by unfold T stepError; gcongr
    have ha := Stepanov.finite_coset_bound hp hk hc d hd (by rwa [← hc])
      A e (fun a ha => (he a ha).2) hgcd (hD.trans hbd) (w^i)
    unfold powerCoset evalFactors N
    rw [hc, Nat.cast_pow]
    apply ha.trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (by positivity))
  refine (coset_sum_bound hζ hd _ hh.1 hcap).trans ?_
  unfold stepCost
  rw [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by positivity))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hp.pos : 1 ≤ (p:ℝ))))

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

theorem psi_orbit (χ : MulChar (AdjoinRoot g) ℂ) {s : ℕ} (hr : Module.finrank K E = s) :
    psi χ s = ∑ x : E, χ (AdjoinRoot.mk g (orbitPoly K x)) := by
  subst s
  rw [← Finset.sum_fiberwise_of_maps_to' (s:=univ (α:=E)) (g:=orbitPoly K)
    (t:=mon (Module.finrank K E)) (fun x _ => orbit_mem K x) (fun f => χ (AdjoinRoot.mk g f))]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← orbitFiber_eq K E _ hf, Complex.ofReal_natCast]
  rfl

theorem psi_split_bound [Fintype (AdjoinRoot g)] {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    {s : ℕ} (hr : Module.finrank K E = s)
    {p k : ℕ} [CharP E p] (hp : p.Prime) (hk : 1 ≤ k) (hc : Fintype.card E = p^(2*k))
    (hbd : stepLimit g.natDegree (Fintype.card (AdjoinRoot g)ˣ) ≤ p^k) :
    ‖psi χ s‖ ≤ stepCost g.natDegree (Fintype.card (AdjoinRoot g)ˣ) * (p:ℝ)^k := by
  rw [psi_orbit χ hr, orbit_norm_sum χ hg hs he]
  obtain ⟨u, hu, hgen⟩ := cyclic_base E
  obtain ⟨d, hd, hb, hdN, ζ, e, hζ, hgcd, hval⟩ := piece_phases hχ hg hs he hu hgen
  have hA := splitRoots_card hs he
  rw [← hA] at hbd ⊢
  exact bound_directed hp hk hc (splitRoots E g) hbd hd hb hdN hu hζ hgcd
    (fun a ha => ⟨(hval a ha).1, (hval a ha).2.1⟩) _
    (fun _ => evaluateChars_zero χ)
    (fun _ => phases_at χ hg hs he hgen (fun a ha => (hval a ha).2.2))

theorem psi_on_multiples [Fintype (AdjoinRoot g)] {χ : MulChar (AdjoinRoot g) ℂ}
    (hχ : χ ≠ 1) (hg : g.Monic) (hs : Squarefree g) {r : ℕ}
    (hr : 0 < r) (hrg : Module.finrank K g.SplittingField ∣ 2*r)
    (hrb : stepLimit g.natDegree (Fintype.card (AdjoinRoot g)ˣ) ≤ r) :
    ‖psi χ (2*r)‖ ≤ stepCost g.natDegree (Fintype.card (AdjoinRoot g)ˣ) *
      Real.sqrt (Fintype.card K)^(2*r) := by
  obtain ⟨p, hchar, b, hp, hq⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (2*r) := ⟨by omega⟩
  let L := FiniteField.Extension K p (2*r)
  let _ := Fintype.ofFinite L
  let _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hL : Module.finrank K L = 2*r := FiniteField.finrank_extension K p _
  have hsplit : (g.map (algebraMap K L)).Splits := by
    obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
      (show Module.finrank K g.SplittingField ∣ Module.finrank K L from by rwa [hL])
    exact (SplittingField.splits g).of_algHom i
  let k := (b : ℕ)*r
  have hk : 1 ≤ k := Nat.mul_pos b.2 hr
  have hc : Fintype.card L = p^(2*k) := by
    rw [Module.card_eq_pow_finrank (K:=K), hL, hq, ← pow_mul]
    congr 1
    unfold k
    ring
  have hk' : r ≤ k := Nat.le_mul_of_pos_left _ b.2
  have hb := hrb.trans (hk'.trans (Nat.lt_pow_self hp.one_lt).le)
  have hh := psi_split_bound hχ hg hs hsplit hL hp hk hc hb
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), hq, Nat.cast_pow, ← pow_mul]
  exact hh

theorem psi_ray {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) (hg : g.Monic)
    (hs : Squarefree g) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℕ, 1 ≤ s → ‖psi χ (d*s)‖ ≤ C * Real.sqrt (Fintype.card K)^(d*s) := by
  let _ := quotientFintype hg
  let B := Fintype.card (AdjoinRoot g)ˣ
  let t := Module.finrank K g.SplittingField
  let H := stepLimit g.natDegree B
  have ht : 0 < t := Module.finrank_pos
  let L := (H+1) * t
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) ht
  refine ⟨2*L, by omega, stepCost g.natDegree B, stepCost_nonneg _ _, ?_⟩
  intro s hs'
  rw [mul_assoc 2 L s]
  apply psi_on_multiples hχ hg hs (Nat.mul_pos hL hs')
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left t _) s) _
  · exact (Nat.le_succ H).trans ((Nat.le_mul_of_pos_right _ ht).trans
      (Nat.le_mul_of_pos_right _ hs'))

end

/- Use the estimate along a ray to bound every power sum. -/

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}

def twistPoly (χ : MulChar (AdjoinRoot g) ℂ) : ℂ[X] :=
  ∑ k ∈ range g.natDegree, C (charCoeff χ k) * X^k

theorem twist_coeff (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) (k : ℕ) :
    (twistPoly χ).coeff k = charCoeff χ k := by
  simp only [twistPoly, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range]
  split
  · rfl
  · exact (coeff_vanish hg hχ (by omega)).symm

theorem psi_powers (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    ∃ r ≤ g.natDegree - 1, ∃ α : Fin r → ℂ,
      ∀ n : ℕ, 1 ≤ n → psi χ n = powers α n := by
  have h0 : (twistPoly χ).coeff 0 = 1 := (twist_coeff hg hχ 0).trans (coeff_zero χ)
  obtain ⟨r, hr, α, hα⟩ := factor_polynomial h0
  have hb : r ≤ g.natDegree - 1 := by
    rw [hr, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [twist_coeff hg hχ, coeff_vanish hg hχ (by omega)]
  refine ⟨r, hb, α, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n =>
      have hm := newton_identity hα n
      simp only [twist_coeff hg hχ] at hm
      rw [← tw_log_derivative, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Nat.sub_self, coeff_zero, mul_one, mul_one] at hm
      have ht (k : ℕ) (hk : k ∈ Icc 1 n) :
          psi χ k * charCoeff χ (n+1-k) = powers α k * charCoeff χ (n+1-k) := by
        rw [mem_Icc] at hk
        rw [ih k (by omega) hk.1]
      rw [Finset.sum_congr rfl ht] at hm
      exact (add_left_cancel hm).symm

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}

theorem psi_of_ray (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℕ, 1 ≤ s → ‖psi χ (d*s)‖ ≤ C * Real.sqrt (Fintype.card K)^(d*s))
    (n : ℕ) (hn : 1 ≤ n) :
    ‖psi χ n‖ ≤ ((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n := by
  obtain ⟨r, hr, α, hα⟩ := psi_powers hg hχ
  have hh (s : ℕ) (hs : 1 ≤ s) : ‖powers α (d*s)‖ ≤ C * Real.sqrt (Fintype.card K)^(d*s) :=
    (hα _ (Nat.mul_pos hd hs)) ▸ h s hs
  have he := ray_poles hd hC (by positivity) hh
  rw [hα _ hn]
  exact (bound_powers he _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a b : K[X]}

theorem weil_psi (hg : g.Monic) (hs : Squarefree g) {χ : MulChar (AdjoinRoot g) ℂ}
    (hχ : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖psi χ n‖ ≤ ((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n := by
  obtain ⟨d, hd, C, hC, h⟩ := psi_ray hχ hg hs
  exact psi_of_ray hg hχ hd hC h n hn

theorem weil_pair (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g) {n : ℕ} (hn : 1 ≤ n) :
    |ap n g a - ap n g b| ≤ 2 * (((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n) :=
  pair_of_psi hg ha hb n (by positivity) (fun _ hχ => weil_psi hg hs hχ hn)

end

end

end TgfqtShortProof
