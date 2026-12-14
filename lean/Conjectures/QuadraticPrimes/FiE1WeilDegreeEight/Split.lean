import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilStepanov

-- Adapted from Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.WeilStepanov at af2b374ea3939cb0481e82509b46377a45d2a37a.
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset BigOperators
open scoped Classical
local instance instGFSplit (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) := Fintype.ofFinite _
lemma poly_pow_Q_eq_compExt {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (_hk : 1 ≤ k) [Fact q.Prime]
    (A : Finset (GaloisField q (2 * k))) (e'' : GaloisField q (2 * k) → ℕ) :
    let K := GaloisField q (2 * k)
    let Q := q ^ (2 * k)
    let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
    f ^ Q = f.comp (X ^ Q) := by
  intro K Q f
  have hchar : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp (ZMod.charP q)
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
  rw [← pow_mul, mul_comm (e'' a) Q, pow_mul, hsub, show a ^ Q = a from by
    have hh : Fintype.card K = Q := by
      rw [Fintype.card_eq_nat_card]
      exact GaloisField.card q _ (by omega)
    rw [← hh, FiniteField.pow_card]]

lemma poly_W_pow_sub_C_irreducibleExt {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (_hk : 1 ≤ k)
    [Fact q.Prime] (d' : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q - 1)
    (A : Finset (GaloisField q (2 * k))) (e'' : GaloisField q (2 * k) → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1) :
    let K := GaloisField q (2 * k)
    let L := FractionRing K[X]
    let F₁ := FractionRing L[X]
    let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
    let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C a)) ^ e'' a
    let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
    let φ₁ : K[X] →+* L := algebraMap K[X] L
    let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
    let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
    Irreducible ((X : F₁[X]) ^ d' - C (φ₃ (φ₂ c₀))) := by
  intro K L F₁ f f_Z c₀ φ₁ φ₂ φ₃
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
  obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_gZ : orderOf gZ = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgZ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  let m₁ := (q - 1) / d'
  have hm₁_mul : m₁ * d' = q - 1 := Nat.div_mul_cancel hd'_dvd
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hm₁_mul; have := hq.two_le; omega
  let ζ₀ : (ZMod q)ˣ := gZ ^ m₁
  have hord_ζ₀ : orderOf ζ₀ = d' := by
    dsimp [ζ₀]
    rw [orderOf_pow, hord_gZ, ← hm₁_mul, Nat.gcd_eq_right (dvd_mul_right m₁ d'),
      Nat.mul_div_cancel_left _ hm₁_pos]
  let embedKF₁ : K →+* F₁ := φ₃.comp (C.comp (φ₁.comp C))
  have hembed_inj : Function.Injective embedKF₁ :=
    hφ₃_inj.comp (C_injective.comp (hφ₁_inj.comp C_injective))
  let ζF : F₁ := embedKF₁ (algebraMap (ZMod q) K (ζ₀ : ZMod q))
  have hζF_ne0 : ζF ≠ 0 := by
    dsimp [ζF]
    intro h0
    have h1 : algebraMap (ZMod q) K (ζ₀ : ZMod q) = 0 :=
      hembed_inj (h0.trans (map_zero embedKF₁).symm)
    have hz : ((ζ₀ : (ZMod q)ˣ) : ZMod q) = 0 :=
      (algebraMap (ZMod q) K).injective (h1.trans (map_zero (algebraMap (ZMod q) K)).symm)
    exact Units.ne_zero ζ₀ hz
  have hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have hpowZ : embedKF₁ (algebraMap (ZMod q) K ((ζ₀ ^ (s₁ : ℕ) : (ZMod q)ˣ) : ZMod q)) =
        embedKF₁ (algebraMap (ZMod q) K ((ζ₀ ^ (s₂ : ℕ) : (ZMod q)ˣ) : ZMod q)) := by
      simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using hs
    have hvalZ : (ζ₀ ^ (s₁ : ℕ) : (ZMod q)ˣ) = (ζ₀ ^ (s₂ : ℕ) : (ZMod q)ˣ) := Units.ext <|
      (algebraMap (ZMod q) K).injective (hembed_inj hpowZ)
    exact Fin.ext ((pow_injOn_Iio_orderOf (x := ζ₀)) (by simp [hord_ζ₀])
      (by simp [hord_ζ₀]) hvalZ)
  have hζF_pow : ζF ^ d' = 1 := by
    have h1 : ζ₀ ^ d' = 1 := by rw [← hord_ζ₀]; exact pow_orderOf_eq_one ζ₀
    have : ((ζ₀ ^ d' : (ZMod q)ˣ) : ZMod q) = 1 := by rw [h1, Units.val_one]
    simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using
      congrArg (embedKF₁ ∘ algebraMap (ZMod q) K) this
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

lemma stepanovPhi_ne_zeroExt {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k) [Fact q.Prime]
    (d' J D_g N : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q - 1)
    (A : Finset (GaloisField q (2 * k))) (e'' : GaloisField q (2 * k) → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1)
    (hNd' : N * d' = q ^ (2 * k) - 1)
    (hdeg_lt : d' * (D_g + (d' - 1) * (∏ a ∈ A, (X - C a) ^ e'' a).natDegree) <
      q ^ (2 * k))
    (g : Fin d' → Fin J → (GaloisField q (2 * k))[X])
    (hg_ne0 : ∃ i j, g i j ≠ 0) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    stepanovPhi d' J (q ^ (2 * k)) N
      (∏ a ∈ A, (X - C a) ^ e'' a) g ≠ 0 := by
  let K := GaloisField q (2 * k)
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
      exact (poly_pow_Q_eq_compExt hq hk A e'').symm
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
    poly_W_pow_sub_C_irreducibleExt hq hk d' hd'2 hd'_dvd A e'' hgcd
  have hPW_prime : Prime ((X : F₁[X]) ^ d' - C (φ c₀)) := hPW_irr.prime
  rcases hPW_prime.dvd_or_dvd hdvd_PW with hdiv1 | hdiv2
  · have hle := natDegree_le_of_dvd hdiv1 hQC_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega
  · have hle := natDegree_le_of_dvd hdiv2 hQU_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega


lemma coset_card_upper_of_stepanovExt {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (hd'2 : 2 ≤ orderOf χ')
    (hd'_dvd : orderOf χ' ∣ q - 1) (A : Finset (GaloisField q (2 * k))) (e'' : GaloisField q (2 * k) → ℕ)
    (he''_le : ∀ a ∈ A, e'' a ≤ orderOf χ')
    (hgcd : Nat.gcd (orderOf χ') (A.gcd e'') = 1)
    (hk_big : 100 * (A.card * orderOf χ' + 2) ^ 2 * (orderOf χ') ^ 2 ≤ q ^ k)
    (c : GaloisField q (2 * k)) :
    ((Finset.univ.filter fun x : GaloisField q (2 * k) =>
      (∏ a ∈ A, (x - a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - a) ^ e'' a) ^
        ((q ^ (2 * k) - 1) / orderOf χ') = c).card : ℝ) ≤
      (q ^ (2 * k) : ℝ) / (orderOf χ' : ℝ) +
        (8 * (A.card * orderOf χ' + 2) ^ 2 * orderOf χ' + A.card * orderOf χ' + 2 : ℕ) *
          (q : ℝ) ^ k := by
  let K := GaloisField q (2 * k)
  let Q := q ^ (2 * k)
  let R := q ^ k
  let d' := orderOf χ'
  let N := (Q - 1) / d'
  let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
  let E := f.natDegree
  have hE_le : E ≤ A.card * d' := by
    dsimp [E, f]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      ∑ a ∈ A, ((X - C a : K[X]) ^ e'' a).natDegree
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
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd.trans (sub_dvd_pow_sub_one_nat q (2 * k) hq.pos)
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
    stepanovPhi_ne_zeroExt hq hk d' J D_g N hd'2 hd'_dvd A e'' hgcd hNd' hdeg_lt g hg_ne0 hg_deg
  have hcharK : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp (ZMod.charP q)
  have hQ_pow : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m := ⟨2 * k, by omega, rfl⟩
  have hMN : M ≤ N := by
    have hq_ge3 : 3 ≤ q := by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd'_dvd
      omega
    have hq_le_R : q ≤ R := Nat.le_self_pow (by omega) q
    have hd'_lt_R : d' ≤ R - 1 := by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd'_dvd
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
      (∏ a ∈ A, (x - a) ^ e'' a) ^ ((q ^ (2 * k) - 1) / orderOf χ') = c := by
    ext x
    simp [S_c, f, N, Q, d', eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  rw [← hS_eq]
  let Φ := stepanovPhi d' J Q N f g
  have hroot_mult : ∀ x ∈ S_c, M ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hfx_ne0 : f.eval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
    have hfc : (f.eval x) ^ N = c := (Finset.mem_filter.mp hx).2.2
    have hxQ : x ^ Q = x := by
      have hc : Fintype.card K = Q := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q (2 * k) (by omega)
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
  simpa [Q, R, d', Nat.cast_pow] using
    stepanov_final_real_bound hQ_eq hd'2 hM_ge1 hE_le rfl rfl (Nat.div_le_self Q _) hNd' hM_mul_le


end
end FiWeil
