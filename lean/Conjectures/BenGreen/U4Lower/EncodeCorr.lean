import Mathlib
import Conjectures.BenGreen.U4Lower.Ball
import Conjectures.BenGreen.U4Lower.PolyDeg
import Conjectures.BenGreen.U4Lower.RegularFactor
import Conjectures.BenGreen.U4Lower.BiasRank
import Conjectures.BenGreen.U4Lower.EncodeNorm
import Conjectures.BenGreen.U4Lower.EncodeBias

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 4: Helper Lemmas and Main Correlation Bound for `s ≥ 3` -/

/-- Any `d`-multilinear form on `∀ j : Fin d, U j` is a polynomial of degree `≤ d`. -/
private lemma isPolyDeg_of_isMultilinear {p d : ℕ} [Fact p.Prime]
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)]
    (M : (∀ j : Fin d, U j) → ZMod p) (hM : IsMultilinear M) :
    IsPolyDeg d M := by
  let U_prod := ∀ j : Fin d, U j
  have hgen : ∀ (k : ℕ) (S : Finset (Fin d)), S.card = k → ∀ (w : U_prod),
      IsPolyDeg k (fun u : U_prod => M (fun j => if j ∈ S then u j else w j)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro S hS w
        have hSe : S = ∅ := Finset.card_eq_zero.mp hS
        subst hSe; simpa using isPolyDeg_const 0 (M w)
      | succ k =>
        intro S hS w h_dir u
        change diff1 (h_dir 0) (diffFin (k + 1) (fun j => h_dir j.succ)
          (fun z => M (fun j => if j ∈ S then z j else w j))) u = 0
        have hcomm : ∀ (m : ℕ) (v : U_prod) (g' : Fin m → U_prod) (f : U_prod → ZMod p),
            diff1 v (diffFin m g' f) = diffFin m g' (diff1 v f) := by
          intro m v; induction m with
          | zero => intro _ _; rfl
          | succ m ihm => intro g' f; simp only [diffFin]; rw [diff1_comm v (g' 0), ihm]
        rw [congrFun (hcomm (k + 1) (h_dir 0) (fun j => h_dir j.succ) _) u]
        have hexp : ∀ (L : Finset (Fin d)) (z1 z2 w0 : U_prod),
            M (fun j => if j ∈ L then z1 j + z2 j else w0 j) =
              ∑ A ∈ L.powerset, M (fun j => if j ∈ A then z1 j else if j ∈ L then z2 j else w0 j) := by
          intro L
          induction L using Finset.induction_on with
          | empty => intro _ _ _; simp
          | insert j0 L hj0 ihL =>
            intro z1 z2 w0
            let base : U_prod := fun j => if j ∈ L then z1 j + z2 j else w0 j
            have hL : (fun j => if j ∈ insert j0 L then z1 j + z2 j else w0 j) =
                Function.update base j0 (z1 j0 + z2 j0) := by
              ext j; by_cases hj : j = j0
              · subst hj; simp [base]
              · simp [base, hj]
            have h1 : (fun j => if j ∈ L then z1 j + z2 j else Function.update w0 j0 (z1 j0) j) =
                Function.update base j0 (z1 j0) := by
              ext j; by_cases hj : j = j0
              · subst hj; simp [base, hj0]
              · simp [base, hj]
            have h2 : (fun j => if j ∈ L then z1 j + z2 j else Function.update w0 j0 (z2 j0) j) =
                Function.update base j0 (z2 j0) := by
              ext j; by_cases hj : j = j0
              · subst hj; simp [base, hj0]
              · simp [base, hj]
            rw [hL, (hM base j0).map_add (z1 j0) (z2 j0), ← h1, ← h2, ihL, ihL,
              Finset.powerset_insert, Finset.sum_union]
            · rw [add_comm]
              congr 1
              · refine Finset.sum_congr rfl fun A hA => ?_
                have hjA : j0 ∉ A := fun h' => hj0 (Finset.mem_powerset.mp hA h')
                congr 1; ext j; by_cases hj : j = j0
                · subst hj; simp [hjA, hj0]
                · simp [hj]
              · rw [Finset.sum_image (fun A1 h1 A2 h2 heq => by
                  have hj1 : j0 ∉ A1 := fun h' => hj0 (Finset.mem_powerset.mp h1 h')
                  have hj2 : j0 ∉ A2 := fun h' => hj0 (Finset.mem_powerset.mp h2 h')
                  have := congrArg (fun s : Finset (Fin d) => s.erase j0) heq
                  simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this)]
                refine Finset.sum_congr rfl fun A _ => ?_
                congr 1; ext j; by_cases hj : j = j0
                · subst hj; simp [hj0]
                · simp [hj]
            · rw [Finset.disjoint_left]; intro A hA1 hA2
              obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
              exact hj0 (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self j0 B))
        have hdiff1 : diff1 (h_dir 0) (fun z : U_prod => M (fun j => if j ∈ S then z j else w j)) =
            fun z => ∑ A ∈ S.powerset.erase S,
              M (fun j => if j ∈ A then z j else if j ∈ S then h_dir 0 j else w j) := by
          ext z
          change M (fun j => if j ∈ S then z j + h_dir 0 j else w j) -
              M (fun j => if j ∈ S then z j else w j) = _
          rw [hexp S z (h_dir 0) w]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S))]
          have hself : M (fun j => if j ∈ S then z j else if j ∈ S then h_dir 0 j else w j) =
              M (fun j => if j ∈ S then z j else w j) := by
            congr 1; ext j; by_cases hj : j ∈ S <;> simp [hj]
          rw [hself, add_sub_cancel_left]
        rw [hdiff1]
        have hdeg_sum : IsPolyDeg k (fun z : U_prod => ∑ A ∈ S.powerset.erase S,
            M (fun j => if j ∈ A then z j else if j ∈ S then h_dir 0 j else w j)) := by
          refine isPolyDeg_sum _ _ fun A hA => ?_
          have hlt : A.card < S.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA),
              Finset.ne_of_mem_erase hA⟩)
          exact isPolyDeg_mono (by omega : A.card ≤ k)
            (ih A.card (by omega) A rfl (fun j => if j ∈ S then h_dir 0 j else w j))
        exact hdeg_sum (fun j => h_dir j.succ) u
  simpa using hgen d Finset.univ (by simp) (fun _ => 0)

/-- Fourier decoupling of `eChar (-(∑ k < D2, P k * Q k))` into `p^(2 * D2)` linear combinations. -/
private lemma fourier_prod_decouple {p D2 : ℕ} [Fact p.Prime] (P Q : Fin D2 → ZMod p) :
    eChar (-(∑ k : Fin D2, P k * Q k)) =
      ((p : ℂ) ^ D2)⁻¹ * ∑ ab : (Fin D2 → ZMod p) × (Fin D2 → ZMod p),
        eChar (∑ k : Fin D2, ab.1 k * ab.2 k) *
        eChar (∑ k : Fin D2, (ab.1 k * P k + ab.2 k * Q k)) := by
  rw [← Finset.sum_neg_distrib, eChar_sum]
  simp_rw [fourier_neg_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
  congr 1
  have h1 : ∏ k : Fin D2, ∑ α : ZMod p, ∑ β : ZMod p,
        eChar (α * β) * eChar (α * P k + β * Q k) =
      ∏ k : Fin D2, ∑ ab : ZMod p × ZMod p,
        eChar (ab.1 * ab.2) * eChar (ab.1 * P k + ab.2 * Q k) :=
    Finset.prod_congr rfl fun k _ =>
      (Fintype.sum_prod_type (fun ab : ZMod p × ZMod p =>
        eChar (ab.1 * ab.2) * eChar (ab.1 * P k + ab.2 * Q k))).symm
  rw [h1, Fintype.prod_sum]
  let eAB : (Fin D2 → ZMod p × ZMod p) ≃ (Fin D2 → ZMod p) × (Fin D2 → ZMod p) :=
    { toFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      invFun := fun ab k => (ab.1 k, ab.2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eAB.symm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Finset.prod_mul_distrib, eChar_sum, eChar_sum]
  rfl

/-- Index-cast helper for `diffFin`. -/
private lemma diffFin_cast {V R : Type*} [AddCommGroup V] [AddCommGroup R]
    {k1 k2 : ℕ} (hk : k1 = k2) (h : Fin k2 → V) (f : V → R) (x : V) :
    diffFin k2 h f x = diffFin k1 (fun j => h (finCongr hk j)) f x := by
  subst hk; rfl

/-- For any `d`-multilinear form `M` (`d ≥ 1`), `(mbias M)^(2^d) ≤ polyBias d M`. -/
private lemma mbias_pow_le_polyBias {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)] [∀ j, Fintype (U j)]
    (M : (∀ j : Fin d, U j) → ZMod p) (hM : IsMultilinear M) (hM_deg : IsPolyDeg d M) :
    (mbias M) ^ (2 ^ d) ≤ polyBias d M := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
  let U_prod := ∀ j : Fin (d' + 1), U j
  have hweyl := weyl_iterated d' (G := U_prod) (W := fun _ : Fin (d' + 1) => U_prod)
    (fun _ => AddMonoidHom.id U_prod) M
  simp only [AddMonoidHom.id_apply] at hweyl
  have hmb_real := mbias_eq_ofReal (by omega : 1 ≤ d' + 1) M hM
  have hnorm : ‖(Fintype.card U_prod : ℂ)⁻¹ * ∑ u : U_prod, eChar (M u)‖ = mbias M := by
    rw [hmb_real.1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmb_real.2.1]
  rw [hnorm] at hweyl
  have hrhs : ((Fintype.card (Fin (d' + 1) → U_prod) : ℂ)⁻¹ *
      ∑ h : Fin (d' + 1) → U_prod, (Fintype.card U_prod : ℂ)⁻¹ *
        ∑ u : U_prod, eChar (diffFin (d' + 1) (fun j => h j) M u)).re =
      polyBias (d' + 1) M := by
    have hU_ne : (Fintype.card U_prod : ℂ) ≠ 0 := by
      have : Nonempty U_prod := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_ne_zero
    have hconst : ∀ h : Fin (d' + 1) → U_prod,
        (Fintype.card U_prod : ℂ)⁻¹ * ∑ u : U_prod, eChar (diffFin (d' + 1) h M u) =
        eChar (polyPolar (d' + 1) M h) := by
      intro h
      simp_rw [diffFin_eq_polyPolar hM_deg h]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hU_ne, one_mul]
    simp_rw [hconst]
    have hcard : Fintype.card (Fin (d' + 1) → U_prod) = Fintype.card U_prod ^ (d' + 1) := by
      simp [Fintype.card_fin]
    rw [hcard, Nat.cast_pow]
    rfl
  rwa [hrhs] at hweyl

/-- Iterated Weyl bound when `diffFin d (fun j => ι j (u j)) φ w = M u` is constant in `w`. -/
private lemma weyl_iterated_const_mbias {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G] [Fintype G]
    {U : Fin d → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Fintype (U j)]
    (ι : ∀ j : Fin d, U j →+ G) (φ : G → ZMod p) (M : (∀ j : Fin d, U j) → ZMod p)
    (hdiff : ∀ (u : ∀ j : Fin d, U j) (w : G), diffFin d (fun j => ι j (u j)) φ w = M u) :
    ‖(Fintype.card G : ℂ)⁻¹ * ∑ w : G, eChar (φ w)‖ ^ (2 ^ d) ≤ mbias M := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
  have h := weyl_iterated d' (G := G) (W := U) ι φ
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_ne_zero
  have hinner : ∀ u : ∀ j : Fin (d' + 1), U j, (Fintype.card G : ℂ)⁻¹ *
      ∑ w : G, eChar (diffFin (d' + 1) (fun j => ι j (u j)) φ w) = eChar (M u) := by
    intro u
    simp_rw [hdiff u]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul]
  simpa [hinner, mbias] using h

/-- Iterated Weyl bound when `diffFin s u F y = -polyPolar s P u` is constant in `y`. -/
private lemma weyl_iterated_const_neg_polyBias {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {Z : Type*} [AddCommGroup Z] [Fintype Z]
    (F P : Z → ZMod p)
    (hdiff : ∀ (u : Fin s → Z) (y : Z), diffFin s u F y = -polyPolar s P u) :
    ‖(Fintype.card Z : ℂ)⁻¹ * ∑ y : Z, eChar (F y)‖ ^ (2 ^ s) ≤ polyBias s P := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨s', rfl⟩
  have hweyl := weyl_iterated s' (G := Z) (W := fun _ : Fin (s' + 1) => Z)
    (fun _ => AddMonoidHom.id Z) F
  simp only [AddMonoidHom.id_apply] at hweyl
  have hZ_ne : (Fintype.card Z : ℂ) ≠ 0 := by
    have : Nonempty Z := ⟨0⟩; exact_mod_cast Fintype.card_ne_zero
  have hrhs : ((Fintype.card (Fin (s' + 1) → Z) : ℂ)⁻¹ *
      ∑ u : Fin (s' + 1) → Z, (Fintype.card Z : ℂ)⁻¹ *
        ∑ y : Z, eChar (diffFin (s' + 1) (fun j => u j) F y)).re =
      polyBias (s' + 1) P := by
    have hconst : ∀ u : Fin (s' + 1) → Z,
        (Fintype.card Z : ℂ)⁻¹ * ∑ y : Z, eChar (diffFin (s' + 1) u F y) =
        star (eChar (polyPolar (s' + 1) P u)) := by
      intro u
      simp_rw [hdiff u, eChar_neg]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hZ_ne, one_mul]
    simp_rw [hconst]
    have hcard : (Fintype.card (Fin (s' + 1) → Z) : ℂ) = (Fintype.card Z : ℂ) ^ (s' + 1) := by simp
    rw [hcard]
    have hcast : ((Fintype.card Z : ℂ) ^ (s' + 1))⁻¹ =
        ((((Fintype.card Z : ℝ) ^ (s' + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [polyBias, formBias]
    rw [hcast, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
    congr 1
  rwa [hrhs] at hweyl

/-- Abstract rank-nullity bound for quotienting the codomain of `Λ` by `range φ`. -/
private lemma finrank_ker_quot_comp_le {K V1 V2 V3 : Type*} [Field K]
    [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
    [AddCommGroup V2] [Module K V2] [Module.Finite K V2]
    [AddCommGroup V3] [Module K V3] [Module.Finite K V3]
    (Λ : V1 →ₗ[K] V2) (φ : V3 →ₗ[K] V2) {m : ℕ}
    (hΛ : m ≤ Module.finrank K (LinearMap.range Λ)) :
    Module.finrank K (LinearMap.ker ((LinearMap.range φ).mkQ.comp Λ)) ≤
      Module.finrank K V1 - m + Module.finrank K (LinearMap.range φ) := by
  let πB := (LinearMap.range φ).mkQ
  let f_res := πB.comp (LinearMap.range Λ).subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f_res
  have hrg_eq : LinearMap.range f_res = LinearMap.range (πB.comp Λ) := by
    ext y; simp [f_res, LinearMap.mem_range]
  have hker_le : Module.finrank K (LinearMap.ker f_res) ≤ Module.finrank K (LinearMap.range φ) := by
    have hinj : Function.Injective ((LinearMap.range Λ).subtype.comp (LinearMap.ker f_res).subtype) :=
      (Submodule.subtype_injective _).comp (Submodule.subtype_injective _)
    have hsub : LinearMap.range ((LinearMap.range Λ).subtype.comp (LinearMap.ker f_res).subtype) ≤
        LinearMap.range φ := by
      rintro y ⟨⟨⟨v, hv⟩, hv_ker⟩, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp hv_ker
    have h1 := Submodule.finrank_mono hsub
    rwa [LinearMap.finrank_range_of_inj hinj] at h1
  have hrg_dim : Module.finrank K (LinearMap.range f_res) = Module.finrank K (LinearMap.range (πB.comp Λ)) := by
    rw [hrg_eq]
  have hrn_all := LinearMap.finrank_range_add_finrank_ker (πB.comp Λ)
  have hle_V1 : m ≤ Module.finrank K V1 := by
    have := LinearMap.finrank_range_add_finrank_ker Λ
    omega
  change Module.finrank K (LinearMap.ker (πB.comp Λ)) ≤ Module.finrank K V1 - m + Module.finrank K (LinearMap.range φ)
  omega

/-- Step 6 aggregation helper: given coset sums `J_c x c` that are `< p^{-n}` whenever
`Λ_q (x, g x) - φ_B c ≠ m0`, with `z ↦ Λ_q (0, z)` injective, bound total correlation by
`(4 / √p)^n + 2 / p^n`. Abstracting `V_quot` keeps `finrank` proofs fast and clean. -/
private lemma encFun_corr_s_ge3_aggregate {p s n R r : ℕ} [Fact p.Prime]
    {V_quot : Type*} [AddCommGroup V_quot] [Module (ZMod p) V_quot] [Module.Finite (ZMod p) V_quot]
    (A : Finset (EncX p n)) (g : EncX p n → EncX p n)
    (hinter : ∀ (m : ℕ), m ≤ n →
      ∀ (v0 : EncX p n × EncX p n)
        (W : Submodule (ZMod p) (EncX p n × EncX p n)),
        Module.finrank (ZMod p) W ≤ n + m →
        ((A.filter fun x => (x, g x) - v0 ∈ W).card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m))
    (ψ : EncX p n × EncZ p s n R → ZMod p)
    (K_L : Submodule (ZMod p) (EncZ p s n R))
    (y_rep : (Fin r → ZMod p) → EncZ p s n R)
    (eCoset : EncZ p s n R ≃ (Fin r → ZMod p) × K_L)
    (heCoset_symm : ∀ (c : Fin r → ZMod p) (w : K_L), eCoset.symm (c, w) = y_rep c + w.1)
    (Λ_q : (EncX p n × EncX p n) →ₗ[ZMod p] V_quot)
    (φ_B : (Fin r → ZMod p) →ₗ[ZMod p] V_quot)
    (m0 : V_quot)
    (hJc_small : ∀ (x : EncX p n) (c : Fin r → ZMod p),
      Λ_q (x, g x) - φ_B c ≠ m0 →
      ‖(Fintype.card K_L : ℂ)⁻¹ *
        ∑ w : K_L, eChar ((∑ i : Fin n, g x i * psiPoly p s n R i (y_rep c + w.1)) - ψ (x, y_rep c + w.1))‖ <
      ((p : ℝ) ^ n)⁻¹)
    (hinj_z : Function.Injective (Λ_q.comp (LinearMap.inr (ZMod p) (EncX p n) (EncX p n)))) :
    ‖(Fintype.card (EncX p n × EncZ p s n R) : ℂ)⁻¹ *
      ∑ xy : EncX p n × EncZ p s n R, encFun s n R A g xy * eChar (-(ψ xy))‖ ≤
      (4 / Real.sqrt (p : ℝ)) ^ n + 2 / (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hX_card : Fintype.card (EncX p n) = p ^ n := by simp [EncX, ZMod.card]
  have hX_pos : (0 : ℝ) < (Fintype.card (EncX p n) : ℝ) := by rw [hX_card, Nat.cast_pow]; positivity
  let J_c : EncX p n → (Fin r → ZMod p) → ℂ := fun x c =>
    (Fintype.card K_L : ℂ)⁻¹ *
      ∑ w : K_L, eChar ((∑ i : Fin n, g x i * psiPoly p s n R i (y_rep c + w.1)) - ψ (x, y_rep c + w.1))
  let r_B : ℕ := Module.finrank (ZMod p) (LinearMap.range φ_B)
  have hrB_le_r : r_B ≤ r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ_B
    have hdim : Module.finrank (ZMod p) (Fin r → ZMod p) = r := by simp
    omega
  have hker_B_card : Fintype.card (LinearMap.ker φ_B) = p ^ (r - r_B) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ_B
    have hdim : Module.finrank (ZMod p) (Fin r → ZMod p) = r := by simp
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker φ_B)
    rw [ZMod.card] at hcard
    have hkdim : Module.finrank (ZMod p) (LinearMap.ker φ_B) = r - r_B := by omega
    rwa [hkdim] at hcard
  let J : EncX p n → ℂ := fun x => (Fintype.card (EncZ p s n R) : ℂ)⁻¹ *
    ∑ y : EncZ p s n R, eChar ((∑ i : Fin n, g x i * psiPoly p s n R i y) - ψ (x, y))
  have hJ_avg : ∀ x : EncX p n, J x = ((p : ℂ) ^ r)⁻¹ * ∑ c : Fin r → ZMod p, J_c x c := by
    intro x
    simp only [J, J_c]
    have hcardZ : Fintype.card (EncZ p s n R) = p ^ r * Fintype.card K_L := by
      have h1 : Fintype.card (Fin r → ZMod p) = p ^ r := by simp [ZMod.card]
      rw [← h1, ← Fintype.card_prod]
      exact Fintype.card_congr eCoset
    rw [hcardZ, Nat.cast_mul, Nat.cast_pow, mul_inv, ← Equiv.sum_comp eCoset.symm, Fintype.sum_prod_type]
    rw [mul_assoc, Finset.mul_sum]
    refine congrArg (((p : ℂ) ^ r)⁻¹ * ·) (Finset.sum_congr rfl fun c _ => ?_)
    refine congrArg ((Fintype.card K_L : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun w _ => ?_)
    rw [heCoset_symm c w]
  let πB : V_quot →ₗ[ZMod p] (V_quot ⧸ LinearMap.range φ_B) := (LinearMap.range φ_B).mkQ
  let W_proj : Submodule (ZMod p) (EncX p n × EncX p n) := LinearMap.ker (πB.comp Λ_q)
  let b_target := πB m0
  have hJ_bound : ∀ x : EncX p n,
      ‖J x‖ ≤ (if πB (Λ_q (x, g x)) = b_target then ((p : ℝ) ^ r_B)⁻¹ else 0) + ((p : ℝ) ^ n)⁻¹ := by
    intro x
    rw [hJ_avg x, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    let C_hit := Finset.univ.filter fun c : Fin r → ZMod p => Λ_q (x, g x) - φ_B c = m0
    have hJc_le1 : ∀ c : Fin r → ZMod p, ‖J_c x c‖ ≤ 1 := by
      intro c; simp only [J_c]
      have hKL_pos : (0 : ℝ) < (Fintype.card K_L : ℝ) := by
        have : Nonempty K_L := ⟨0⟩; exact_mod_cast Fintype.card_pos
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (Fintype.card K_L : ℝ)⁻¹ * ‖∑ w : K_L, _‖
          ≤ (Fintype.card K_L : ℝ)⁻¹ * ∑ _w : K_L, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => (norm_eChar _).le)) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hKL_pos.ne']
    have hsum_le : ‖∑ c : Fin r → ZMod p, J_c x c‖ ≤
        (C_hit.card : ℝ) + (p : ℝ) ^ r * ((p : ℝ) ^ n)⁻¹ := by
      calc ‖∑ c : Fin r → ZMod p, J_c x c‖
          ≤ ∑ c : Fin r → ZMod p, ‖J_c x c‖ := norm_sum_le _ _
        _ ≤ ∑ c : Fin r → ZMod p, ((if c ∈ C_hit then (1 : ℝ) else 0) + ((p : ℝ) ^ n)⁻¹) := by
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hc : c ∈ C_hit
            · simp only [hc, ↓reduceIte]; linarith [hJc_le1 c, show (0 : ℝ) ≤ ((p : ℝ) ^ n)⁻¹ by positivity]
            · simp only [hc, ↓reduceIte, zero_add]
              have hne : Λ_q (x, g x) - φ_B c ≠ m0 := fun h =>
                hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              exact (hJc_small x c hne).le
        _ = (C_hit.card : ℝ) + (p : ℝ) ^ r * ((p : ℝ) ^ n)⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
            simp
    have hChit_le : (C_hit.card : ℝ) ≤
        if πB (Λ_q (x, g x)) = b_target then (p : ℝ) ^ (r - r_B) else 0 := by
      by_cases hhit : πB (Λ_q (x, g x)) = b_target
      · simp only [hhit, ↓reduceIte]
        by_cases hne : C_hit.Nonempty
        · obtain ⟨c0, hc0⟩ := hne
          have hc0_eq : Λ_q (x, g x) - φ_B c0 = m0 := (Finset.mem_filter.mp hc0).2
          have hcard : C_hit.card ≤ Fintype.card (LinearMap.ker φ_B) := by
            have hmem_ker : ∀ c ∈ C_hit, c - c0 ∈ LinearMap.ker φ_B := by
              intro c hc
              have hc_eq : Λ_q (x, g x) - φ_B c = m0 := (Finset.mem_filter.mp hc).2
              rw [LinearMap.mem_ker, map_sub]
              have h1 : φ_B c = φ_B c0 := sub_right_inj.mp (hc_eq.trans hc0_eq.symm)
              exact sub_eq_zero.mpr h1
            refine Finset.card_le_card_of_injOn
              (fun c => if h : c - c0 ∈ LinearMap.ker φ_B then (⟨c - c0, h⟩ : LinearMap.ker φ_B) else 0)
              (fun _ _ => Finset.mem_univ _) ?_
            intro c1 hc1 c2 hc2 heq
            have h1 := hmem_ker c1 (Finset.mem_coe.mp hc1)
            have h2 := hmem_ker c2 (Finset.mem_coe.mp hc2)
            have he1 : (if h : c1 - c0 ∈ LinearMap.ker φ_B then (⟨c1 - c0, h⟩ : LinearMap.ker φ_B) else 0) = ⟨c1 - c0, h1⟩ := by
              split_ifs; rfl
            have he2 : (if h : c2 - c0 ∈ LinearMap.ker φ_B then (⟨c2 - c0, h⟩ : LinearMap.ker φ_B) else 0) = ⟨c2 - c0, h2⟩ := by
              split_ifs; rfl
            dsimp only at heq
            rw [he1, he2] at heq
            exact sub_left_inj.mp (congrArg Subtype.val heq)
          rw [hker_B_card] at hcard
          exact_mod_cast hcard
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
      · simp only [hhit, ↓reduceIte]
        have hemp : C_hit = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hc_eq : Λ_q (x, g x) - φ_B c = m0 := (Finset.mem_filter.mp hc).2
          apply hhit
          have hmem : Λ_q (x, g x) - m0 ∈ LinearMap.range φ_B :=
            ⟨c, by rw [← hc_eq]; abel⟩
          have h0 : πB (Λ_q (x, g x) - m0) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr hmem
          rw [map_sub] at h0
          exact sub_eq_zero.mp h0
        rw [hemp, Finset.card_empty, Nat.cast_zero]
    calc ((p : ℝ) ^ r)⁻¹ * ‖∑ c : Fin r → ZMod p, J_c x c‖
        ≤ ((p : ℝ) ^ r)⁻¹ * ((C_hit.card : ℝ) + (p : ℝ) ^ r * ((p : ℝ) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((p : ℝ) ^ r)⁻¹ * (C_hit.card : ℝ) + ((p : ℝ) ^ n)⁻¹ := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hp_pos.ne'), one_mul]
      _ ≤ (if πB (Λ_q (x, g x)) = b_target then ((p : ℝ) ^ r_B)⁻¹ else 0) + ((p : ℝ) ^ n)⁻¹ := by
          refine add_le_add ?_ le_rfl
          by_cases hhit : πB (Λ_q (x, g x)) = b_target
          · simp only [hhit, ↓reduceIte] at hChit_le ⊢
            calc ((p : ℝ) ^ r)⁻¹ * (C_hit.card : ℝ)
                ≤ ((p : ℝ) ^ r)⁻¹ * (p : ℝ) ^ (r - r_B) := mul_le_mul_of_nonneg_left hChit_le (by positivity)
              _ = ((p : ℝ) ^ r_B)⁻¹ := by
                  have hadd : r_B + (r - r_B) = r := by omega
                  conv_lhs => rw [← hadd, pow_add]
                  field_simp [hp_pos.ne']
                  congr 1; omega
          · simp only [hhit, ↓reduceIte] at hChit_le ⊢
            have h0 : (C_hit.card : ℝ) = 0 := le_antisymm hChit_le (Nat.cast_nonneg _)
            rw [h0, mul_zero]
  have hI_eq : (Fintype.card (EncX p n × EncZ p s n R) : ℂ)⁻¹ *
        ∑ xy : EncX p n × EncZ p s n R, encFun s n R A g xy * eChar (-(ψ xy)) =
      (Fintype.card (EncX p n) : ℂ)⁻¹ * ∑ x ∈ A, J x := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc]
    refine congrArg ((Fintype.card (EncX p n) : ℂ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    have hsplit : ∑ x : EncX p n, (Fintype.card (EncZ p s n R) : ℂ)⁻¹ *
          ∑ y : EncZ p s n R, encFun s n R A g (x, y) * eChar (-(ψ (x, y))) =
        ∑ x ∈ A, (Fintype.card (EncZ p s n R) : ℂ)⁻¹ *
          ∑ y : EncZ p s n R, encFun s n R A g (x, y) * eChar (-(ψ (x, y))) := by
      symm; refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => by simp [encFun, hx]
    rw [hsplit]
    refine Finset.sum_congr rfl fun x hx => ?_
    refine congrArg ((Fintype.card (EncZ p s n R) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ => ?_)
    simp only [encFun, hx, ↓reduceIte, ← eChar_add, sub_eq_add_neg]
  rw [hI_eq, norm_mul, norm_inv, Complex.norm_natCast]
  by_cases hrB_big : n ≤ r_B
  · have hJ_all : ∀ x ∈ A, ‖J x‖ ≤ 2 * ((p : ℝ) ^ n)⁻¹ := by
      intro x _
      have h1 := hJ_bound x
      have h2 : (if πB (Λ_q (x, g x)) = b_target then ((p : ℝ) ^ r_B)⁻¹ else 0) ≤ ((p : ℝ) ^ n)⁻¹ := by
        split_ifs
        · exact inv_anti₀ (pow_pos hp_pos n) (pow_le_pow_right₀ hp1 hrB_big)
        · positivity
      linarith
    have hA_le : (A.card : ℝ) ≤ (Fintype.card (EncX p n) : ℝ) := by exact_mod_cast Finset.card_le_univ A
    calc (Fintype.card (EncX p n) : ℝ)⁻¹ * ‖∑ x ∈ A, J x‖
        ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ∑ x ∈ A, ‖J x‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ((A.card : ℝ) * (2 * ((p : ℝ) ^ n)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ x ∈ A, ‖J x‖ ≤ ∑ _x ∈ A, (2 * ((p : ℝ) ^ n)⁻¹) := Finset.sum_le_sum hJ_all
            _ = (A.card : ℝ) * (2 * ((p : ℝ) ^ n)⁻¹) := by simp
      _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ((Fintype.card (EncX p n) : ℝ) * (2 * ((p : ℝ) ^ n)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le (by positivity)) (by positivity)
      _ = 2 / (p : ℝ) ^ n := by rw [← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul, div_eq_mul_inv]
      _ ≤ (4 / Real.sqrt (p : ℝ)) ^ n + 2 / (p : ℝ) ^ n := by linarith [show (0 : ℝ) ≤ (4 / Real.sqrt (p : ℝ)) ^ n by positivity]
  · have hrB_le_n : r_B ≤ n := by omega
    have hW_dim : Module.finrank (ZMod p) W_proj ≤ n + r_B := by
      let ι_z : EncX p n →ₗ[ZMod p] (EncX p n × EncX p n) := LinearMap.inr (ZMod p) (EncX p n) (EncX p n)
      have hdim_rangeΛ : n ≤ Module.finrank (ZMod p) (LinearMap.range Λ_q) := by
        have h1 : LinearMap.range (Λ_q.comp ι_z) ≤ LinearMap.range Λ_q := LinearMap.range_comp_le_range _ _
        have h2 : Module.finrank (ZMod p) (LinearMap.range (Λ_q.comp ι_z)) = n := by
          rw [LinearMap.finrank_range_of_inj hinj_z]
          simp [EncX]
        exact le_of_eq_of_le h2.symm (Submodule.finrank_mono h1)
      have hW_abs := finrank_ker_quot_comp_le Λ_q φ_B hdim_rangeΛ
      have hdimXX : Module.finrank (ZMod p) (EncX p n × EncX p n) = 2 * n := by
        rw [Module.finrank_prod]
        have : Module.finrank (ZMod p) (EncX p n) = n := by simp [EncX]
        omega
      rw [hdimXX] at hW_abs
      exact le_trans hW_abs (by omega)
    let S_hit := A.filter fun x => πB (Λ_q (x, g x)) = b_target
    have hShit_card : (S_hit.card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + r_B) := by
      by_cases hne : S_hit.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_eq : πB (Λ_q (x0, g x0)) = b_target := (Finset.mem_filter.mp hx0).2
        have hsub : S_hit = A.filter fun x => (x, g x) - (x0, g x0) ∈ W_proj := by
          ext x
          simp only [S_hit, W_proj, Finset.mem_filter, LinearMap.mem_ker, LinearMap.comp_apply,
            map_sub, sub_eq_zero, hx0_eq]
        rw [hsub]
        exact hinter r_B hrB_le_n (x0, g x0) W_proj hW_dim
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hA_le : (A.card : ℝ) ≤ (Fintype.card (EncX p n) : ℝ) := by exact_mod_cast Finset.card_le_univ A
    calc (Fintype.card (EncX p n) : ℝ)⁻¹ * ‖∑ x ∈ A, J x‖
        ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ∑ x ∈ A, ‖J x‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ∑ x ∈ A, ((if πB (Λ_q (x, g x)) = b_target then ((p : ℝ) ^ r_B)⁻¹ else 0) + ((p : ℝ) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hJ_bound x) (by positivity)
      _ = (Fintype.card (EncX p n) : ℝ)⁻¹ * ((S_hit.card : ℝ) * ((p : ℝ) ^ r_B)⁻¹ + (A.card : ℝ) * ((p : ℝ) ^ n)⁻¹) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ((2 * Real.sqrt (p : ℝ)) ^ (n + r_B) * ((p : ℝ) ^ r_B)⁻¹ + (Fintype.card (EncX p n) : ℝ) * ((p : ℝ) ^ n)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_right hShit_card (by positivity)
          · exact mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = ((p : ℝ) ^ n)⁻¹ * ((2 * Real.sqrt (p : ℝ)) ^ (n + r_B) * ((p : ℝ) ^ r_B)⁻¹) + ((p : ℝ) ^ n)⁻¹ := by
          rw [mul_add, inv_mul_cancel_left₀ hX_pos.ne', hX_card, Nat.cast_pow]
      _ ≤ (4 / Real.sqrt (p : ℝ)) ^ n + 2 / (p : ℝ) ^ n := by
          have h1 : ((p : ℝ) ^ n)⁻¹ * ((2 * Real.sqrt (p : ℝ)) ^ (n + r_B) * ((p : ℝ) ^ r_B)⁻¹) ≤ (4 / Real.sqrt (p : ℝ)) ^ n := by
            have h2pow : (2 : ℝ) ^ (n + r_B) ≤ (4 : ℝ) ^ n := by
              calc (2 : ℝ) ^ (n + r_B) ≤ (2 : ℝ) ^ (n + n) := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hrB_le_n n)
                _ = (2 : ℝ) ^ (2 * n) := by congr 1; omega
                _ = ((2 : ℝ) ^ 2) ^ n := pow_mul 2 2 n
                _ = (4 : ℝ) ^ n := by norm_num
            have hsqrt_le : (Real.sqrt (p : ℝ)) ^ r_B * ((p : ℝ) ^ r_B)⁻¹ ≤ 1 := by
              have hle : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
                have h1' : (Real.sqrt (p : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
                  rw [Real.sq_sqrt hp_pos.le]; nlinarith
                nlinarith [Real.sqrt_nonneg (p : ℝ)]
              rw [← div_eq_mul_inv, div_le_one (by positivity)]
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle r_B
            have hsqrt_div : ((p : ℝ) ^ n)⁻¹ * (Real.sqrt (p : ℝ)) ^ n = ((Real.sqrt (p : ℝ)) ^ n)⁻¹ := by
              have hp_sq : (p : ℝ) ^ n = (Real.sqrt (p : ℝ)) ^ n * (Real.sqrt (p : ℝ)) ^ n := by
                rw [← mul_pow, Real.mul_self_sqrt hp_pos.le]
              rw [hp_sq]; field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
            rw [mul_pow, pow_add (Real.sqrt (p : ℝ)) n r_B]
            calc ((p : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (n + r_B) * (Real.sqrt (p : ℝ) ^ n * Real.sqrt (p : ℝ) ^ r_B) * ((p : ℝ) ^ r_B)⁻¹)
                = ((2 : ℝ) ^ (n + r_B) * (((p : ℝ) ^ n)⁻¹ * Real.sqrt (p : ℝ) ^ n)) *
                    (Real.sqrt (p : ℝ) ^ r_B * ((p : ℝ) ^ r_B)⁻¹) := by ring
              _ ≤ ((2 : ℝ) ^ (n + r_B) * ((Real.sqrt (p : ℝ)) ^ n)⁻¹) * 1 := by
                  rw [hsqrt_div]
                  exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
              _ = (2 : ℝ) ^ (n + r_B) * ((Real.sqrt (p : ℝ)) ^ n)⁻¹ := mul_one _
              _ ≤ (4 : ℝ) ^ n * ((Real.sqrt (p : ℝ)) ^ n)⁻¹ := mul_le_mul_of_nonneg_right h2pow (by positivity)
              _ = (4 / Real.sqrt (p : ℝ)) ^ n := by rw [div_pow, div_eq_mul_inv]
          have h2 : ((p : ℝ) ^ n)⁻¹ ≤ 2 / (p : ℝ) ^ n := by
            rw [div_eq_mul_inv]; linarith [show (0 : ℝ) < ((p : ℝ) ^ n)⁻¹ by positivity]
          linarith

/-- Helper for Case 2 of `encFun_corr_s_ge3`: given `ψ_Z` decomposed with `HasSchmidtRank s R0 ψ_Z`,
and `R` large enough relative to `R0, R1`, bound the correlation by `(4 / √p)^n + 2 / p^n`. -/
private lemma encFun_corr_s_ge3_case2 {p s n R0 R1 R : ℕ} [Fact p.Prime]
    (hs : 3 ≤ s) (_hsp : s < p) (_hn : 1 ≤ n)
    (hR1 : ∀ {U : Fin (s - 1) → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module (ZMod p) (U j)]
        [∀ j, Fintype (U j)] (P : (∀ j : Fin (s - 1), U j) → ZMod p),
      IsPolyDeg (s - 1) P →
      (((p : ℝ) ^ (2 ^ (s - 1) * (n + R0)))⁻¹) ^ (2 ^ (s - 1)) ≤ polyBias (s - 1) P →
      HasSchmidtRank (s - 1) R1 P)
    (hR_big : (p : ℝ) ^ ((s - 1) * R0) * (((s - 2 : ℕ) : ℝ) / (p : ℝ)) ^ R <
      ((p : ℝ)⁻¹) ^ ((2 * n + R0 + 1) * (R1 * 2 ^ (s - 1))))
    (A : Finset (EncX p n)) (g : EncX p n → EncX p n)
    (hinter : ∀ (m : ℕ), m ≤ n →
      ∀ (v0 : EncX p n × EncX p n)
        (W : Submodule (ZMod p) (EncX p n × EncX p n)),
        Module.finrank (ZMod p) W ≤ n + m →
        ((A.filter fun x => (x, g x) - v0 ∈ W).card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m))
    (ψ : EncX p n × EncZ p s n R → ZMod p)
    (hψ : IsPolyDeg s ψ)
    (hsch_Z : HasSchmidtRank s R0 (fun y => ψ (0, y))) :
    ‖(Fintype.card (EncX p n × EncZ p s n R) : ℂ)⁻¹ *
      ∑ xy : EncX p n × EncZ p s n R, encFun s n R A g xy * eChar (-(ψ xy))‖ ≤
      (4 / Real.sqrt (p : ℝ)) ^ n + 2 / (p : ℝ) ^ n := by
  let d : ℕ := s - 1
  have hd : 2 ≤ d := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hX_card : Fintype.card (EncX p n) = p ^ n := by simp [EncX, ZMod.card]
  have hX_pos : (0 : ℝ) < (Fintype.card (EncX p n) : ℝ) := by rw [hX_card, Nat.cast_pow]; positivity
  have hZ_pos : (0 : ℝ) < (Fintype.card (EncZ p s n R) : ℝ) := by
    have : Nonempty (EncZ p s n R) := ⟨fun _ _ _ => 0⟩; exact_mod_cast Fintype.card_pos
  -- Step 1: Split `HasSchmidtRank s R0 (fun y => ψ (0, y))` into `(1, s-1)` terms and `(≥2, ≥2)` terms!
  obtain ⟨Af, Bf, af, bf, ψlow, hψlow, hdeg_ab, hψZ_eq⟩ := hsch_Z
  -- Normalize each term `k : Fin R0` so if `af k = 1` or `bf k = 1`, the degree-1 factor comes first.
  let isLin : Fin R0 → Prop := fun k => af k = 1 ∨ bf k = 1
  let S1 := Finset.univ.filter isLin
  let S2 := Finset.univ.filter fun k => ¬ isLin k
  let D1 := S1.card
  let D2 := S2.card
  have hD1_le : D1 ≤ R0 := by simpa [D1] using Finset.card_le_univ S1
  have hD2_le : D2 ≤ R0 := by simpa [D2] using Finset.card_le_univ S2
  let e1 : Fin D1 ≃ S1 := (Fintype.equivFinOfCardEq (Fintype.card_coe S1)).symm
  let e2 : Fin D2 ≃ S2 := (Fintype.equivFinOfCardEq (Fintype.card_coe S2)).symm
  let L_aff : Fin D1 → (EncZ p s n R) → ZMod p := fun k =>
    if af (e1 k).1 = 1 then Af (e1 k).1 else Bf (e1 k).1
  let B_deg : Fin D1 → (EncZ p s n R) → ZMod p := fun k =>
    if af (e1 k).1 = 1 then Bf (e1 k).1 else Af (e1 k).1
  have hL_deg1 : ∀ k : Fin D1, IsPolyDeg 1 (L_aff k) := by
    intro k
    have hmem := (Finset.mem_filter.mp (e1 k).2).2
    have hd_k := hdeg_ab (e1 k).1
    by_cases ha : af (e1 k).1 = 1
    · simp only [L_aff, ha, ↓reduceIte]; exact isPolyDeg_mono (by omega) hd_k.2.2.2.1
    · have hb : bf (e1 k).1 = 1 := hmem.resolve_left ha
      simp only [L_aff, ha, ↓reduceIte]; exact isPolyDeg_mono (by omega) hd_k.2.2.2.2
  have hB_degd : ∀ k : Fin D1, IsPolyDeg d (B_deg k) := by
    intro k
    have hmem := (Finset.mem_filter.mp (e1 k).2).2
    have hd_k := hdeg_ab (e1 k).1
    by_cases ha : af (e1 k).1 = 1
    · have hb : bf (e1 k).1 = d := by omega
      simp only [B_deg, ha, ↓reduceIte]; exact isPolyDeg_mono (by omega) hd_k.2.2.2.2
    · have hb : bf (e1 k).1 = 1 := hmem.resolve_left ha
      have ha' : af (e1 k).1 = d := by omega
      simp only [B_deg, ha, ↓reduceIte]; exact isPolyDeg_mono (by omega) hd_k.2.2.2.1
  let P_hi : Fin D2 → (EncZ p s n R) → ZMod p := fun k => Af (e2 k).1
  let Q_hi : Fin D2 → (EncZ p s n R) → ZMod p := fun k => Bf (e2 k).1
  have hPQ_deg : ∀ k : Fin D2, IsPolyDeg (d - 1) (P_hi k) ∧ IsPolyDeg (d - 1) (Q_hi k) := by
    intro k
    have hnot := (Finset.mem_filter.mp (e2 k).2).2
    have hd_k := hdeg_ab (e2 k).1
    simp only [isLin, not_or] at hnot
    exact ⟨isPolyDeg_mono (by omega) hd_k.2.2.2.1, isPolyDeg_mono (by omega) hd_k.2.2.2.2⟩
  -- Separate linear part `ℓ k : (EncZ p s n R) →ₗ ZMod p` and constant part `L_aff k 0`.
  let ℓ : Fin D1 → ((EncZ p s n R) →ₗ[ZMod p] ZMod p) := fun k =>
    { toFun := fun y => L_aff k y - L_aff k 0
      map_add' := fun y1 y2 => by
        have h := polyPolar_add_coord (hL_deg1 k) (fun _ : Fin 1 => (0 : (EncZ p s n R))) 0 y1 y2
        have hupd : ∀ w : (EncZ p s n R), Function.update (fun _ : Fin 1 => (0 : (EncZ p s n R))) 0 w = fun _ => w := by
          intro w; ext i; rw [Fin.eq_zero i]; simp
        simpa [hupd, polyPolar, diffFin, diff1] using h
      map_smul' := fun c y => by
        have h := polyPolar_smul_coord (hL_deg1 k) (fun _ : Fin 1 => (0 : (EncZ p s n R))) 0 c y
        have hupd : ∀ w : (EncZ p s n R), Function.update (fun _ : Fin 1 => (0 : (EncZ p s n R))) 0 w = fun _ => w := by
          intro w; ext i; rw [Fin.eq_zero i]; simp
        simpa [hupd, polyPolar, diffFin, diff1, smul_eq_mul] using h }
  -- Extract linearly independent basis `L' : Fin r → ((EncZ p s n R) →ₗ ZMod p)` (`r ≤ D1 ≤ R0`).
  obtain ⟨r, hr_leD1, L', coeff, hΦ_surj, hℓ_eq⟩ := extract_linindep_forms ℓ
  have hr_le : r ≤ R0 := le_trans hr_leD1 hD1_le
  let B' : Fin r → (EncZ p s n R) → ZMod p := fun a y => ∑ k : Fin D1, coeff k a * B_deg k y
  have hB'_deg : ∀ a : Fin r, IsPolyDeg d (B' a) := fun a =>
    isPolyDeg_sum Finset.univ _ fun k _ => isPolyDeg_smul _ (hB_degd k)
  let ψ_rem : (EncZ p s n R) → ZMod p := fun y => ψlow y + ∑ k : Fin D1, L_aff k 0 * B_deg k y
  have hψrem_deg : IsPolyDeg d ψ_rem :=
    isPolyDeg_add hψlow (isPolyDeg_sum Finset.univ _ fun k _ => isPolyDeg_smul _ (hB_degd k))
  have hψZ_decomp : ∀ y : (EncZ p s n R),
      ψ (0, y) = (∑ a : Fin r, L' a y * B' a y) + (∑ k : Fin D2, P_hi k y * Q_hi k y) + ψ_rem y := by
    intro y
    dsimp only at hψZ_eq
    rw [hψZ_eq y]
    have hpart : ∑ k : Fin R0, Af k y * Bf k y =
        (∑ k : Fin D1, L_aff k y * B_deg k y) + ∑ k : Fin D2, P_hi k y * Q_hi k y := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isLin]
      congr 1
      · rw [← Finset.sum_coe_sort S1 (fun k => Af k y * Bf k y), ← Equiv.sum_comp e1]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases ha : af (e1 k).1 = 1
        · simp [L_aff, B_deg, ha]
        · simp [L_aff, B_deg, ha, mul_comm]
      · rw [← Finset.sum_coe_sort S2 (fun k => Af k y * Bf k y), ← Equiv.sum_comp e2]
    have hL_sum : ∑ k : Fin D1, L_aff k y * B_deg k y =
        (∑ a : Fin r, L' a y * B' a y) + ∑ k : Fin D1, L_aff k 0 * B_deg k y := by
      have h1 : ∀ k : Fin D1, L_aff k y * B_deg k y =
          (∑ a : Fin r, L' a y * (coeff k a * B_deg k y)) + L_aff k 0 * B_deg k y := by
        intro k
        have hlin : L_aff k y = ℓ k y + L_aff k 0 := by simp [ℓ]
        rw [hlin, hℓ_eq k y, add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by simp only [B', Finset.mul_sum]
    rw [hpart, hL_sum]
    simp only [ψ_rem]; ring
  -- Step 2: Coset decomposition of `(EncZ p s n R)` along `Φ_L : (EncZ p s n R) →ₗ (Fin r → ZMod p)` and block subspaces `U j`.
  let Φ_L : (EncZ p s n R) →ₗ[ZMod p] (Fin r → ZMod p) := LinearMap.pi L'
  let K_L : Submodule (ZMod p) (EncZ p s n R) := LinearMap.ker Φ_L
  choose y_rep hy_rep using hΦ_surj
  let eCoset : (EncZ p s n R) ≃ (Fin r → ZMod p) × K_L :=
    { toFun := fun y => (Φ_L y, ⟨y - y_rep (Φ_L y), by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        ext a; exact (congrFun (hy_rep (Φ_L y)) a).symm⟩)
      invFun := fun cw => y_rep cw.1 + cw.2.1
      left_inv := fun y => by simp
      right_inv := fun ⟨c, w⟩ => by
        have hΦ : Φ_L (y_rep c + w.1) = c := by
          rw [map_add, LinearMap.mem_ker.mp w.2, add_zero]
          ext a; exact congrFun (hy_rep c) a
        refine Prod.ext hΦ ?_
        apply Subtype.ext; dsimp only; rw [hΦ]; abel }
  let Z_j := Fin n → Fin R → ZMod p
  let ι_block : ∀ j : Fin d, Z_j →ₗ[ZMod p] (EncZ p s n R) := fun j => LinearMap.single (R := ZMod p) (φ := fun _ : Fin d => Z_j) j
  let U : Fin d → Submodule (ZMod p) Z_j := fun j => LinearMap.ker (Φ_L.comp (ι_block j))
  have hU_in_KL : ∀ (j : Fin d) (u : U j), ι_block j u.1 ∈ K_L := fun j u => u.2
  have hU_index : (Fintype.card (∀ j : Fin d, Z_j) : ℝ) / (Fintype.card (∀ j : Fin d, U j) : ℝ) ≤
      (p : ℝ) ^ (d * R0) := by
    have hcoord : ∀ j : Fin d, (Fintype.card Z_j : ℝ) / (Fintype.card (U j) : ℝ) ≤ (p : ℝ) ^ R0 := by
      intro j
      have hrn := LinearMap.finrank_range_add_finrank_ker (Φ_L.comp (ι_block j))
      have hrg : Module.finrank (ZMod p) (LinearMap.range (Φ_L.comp (ι_block j))) ≤ r := by
        calc Module.finrank (ZMod p) (LinearMap.range (Φ_L.comp (ι_block j)))
            ≤ Module.finrank (ZMod p) (Fin r → ZMod p) := Submodule.finrank_le _
          _ = r := by simp
      have hcardZ : Fintype.card Z_j = p ^ Module.finrank (ZMod p) Z_j := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := Z_j)
      have hcardU : Fintype.card (U j) = p ^ Module.finrank (ZMod p) (U j) := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := U j)
      have hU_le : Module.finrank (ZMod p) (U j) ≤ Module.finrank (ZMod p) Z_j := Submodule.finrank_le _
      rw [hcardZ, hcardU, Nat.cast_pow, Nat.cast_pow]
      have hsub : Module.finrank (ZMod p) Z_j = Module.finrank (ZMod p) (U j) +
          (Module.finrank (ZMod p) Z_j - Module.finrank (ZMod p) (U j)) := by omega
      rw [hsub, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hp_pos.ne')]
      exact pow_le_pow_right₀ hp1 (by change Module.finrank (ZMod p) Z_j - Module.finrank (ZMod p) (LinearMap.ker _) ≤ R0; omega)
    have hprod_eq : (Fintype.card (∀ j : Fin d, Z_j) : ℝ) / (Fintype.card (∀ j : Fin d, U j) : ℝ) =
        ∏ j : Fin d, ((Fintype.card Z_j : ℝ) / (Fintype.card (U j) : ℝ)) := by
      simp only [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
    rw [hprod_eq]
    have hprod_le : ∀ (s0 : Finset (Fin d)) (f g0 : Fin d → ℝ),
        (∀ j ∈ s0, 0 ≤ f j) → (∀ j ∈ s0, f j ≤ g0 j) → ∏ j ∈ s0, f j ≤ ∏ j ∈ s0, g0 j := by
      intro s0 f g0 hf hfg
      induction s0 using Finset.induction_on with
      | empty => simp
      | insert a s0 ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s0))
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (le_trans (hf a (Finset.mem_insert_self a s0)) (hfg a (Finset.mem_insert_self a s0)))
    calc ∏ j : Fin d, ((Fintype.card Z_j : ℝ) / (Fintype.card (U j) : ℝ))
        ≤ ∏ _j : Fin d, (p : ℝ) ^ R0 := hprod_le Finset.univ _ _ (fun _ _ => by positivity) (fun j _ => hcoord j)
      _ = (p : ℝ) ^ (d * R0) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  -- Step 3: Build the multilinear forms on `U_prod := ∀ j : Fin d, U j` and subspace `E_tot`, `K_low`.
  let U_prod := ∀ j : Fin d, U j
  let embU : U_prod → (EncZ p s n R) := fun u j => (u j).1
  let M_Ψ : Fin n → U_prod → ZMod p := fun i u => psiPoly p s n R i (embU u)
  let M_T : Fin n → U_prod → ZMod p := fun b u =>
    polyPolar (d + 1) ψ (Fin.cons ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R))) (fun j : Fin d => ((0 : (EncX p n)), ι_block j (u j).1)))
  let M_B : Fin r → U_prod → ZMod p := fun a u =>
    polyPolar d (B' a) (fun j : Fin d => ι_block j (u j).1)
  let M_0 : U_prod → ZMod p := fun u =>
    polyPolar d ψ_rem (fun j : Fin d => ι_block j (u j).1)
  -- Verify `IsMultilinear` for `M_Ψ`, `M_T`, `M_B`, `M_0`.
  have hM_Ψ_ml : ∀ i : Fin n, IsMultilinear (M_Ψ i) := by
    intro i u j0
    have hrew : ∀ v : U j0, M_Ψ i (Function.update u j0 v) =
        ∑ rr : Fin R, (∏ j ∈ Finset.univ.erase j0, (u j).1 i rr) * v.1 i rr := by
      intro v; simp only [M_Ψ, psiPoly, embU]
      refine Finset.sum_congr rfl fun rr _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), Function.update_self, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact {
      map_add := fun x y => by
        rw [hrew (x + y), hrew x, hrew y, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rr _ => ?_
        change (∏ j ∈ Finset.univ.erase j0, (u j).1 i rr) * (x.1 i rr + y.1 i rr) = _; ring
      map_smul := fun c x => by
        rw [hrew (c • x), hrew x, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rr _ => ?_
        change (∏ j ∈ Finset.univ.erase j0, (u j).1 i rr) * (c * x.1 i rr) = _; ring }
  have hM_B_ml : ∀ a : Fin r, IsMultilinear (M_B a) := by
    intro a u j0
    have hupd : ∀ v : U j0, (fun j : Fin d => ι_block j (Function.update u j0 v j).1) =
        Function.update (fun j : Fin d => ι_block j (u j).1) j0 (ι_block j0 v.1) := by
      intro v; ext j; by_cases hj : j = j0
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    exact {
      map_add := fun x y => by
        simp only [M_B, hupd]
        have hadd : ι_block j0 (x + y).1 = ι_block j0 x.1 + ι_block j0 y.1 := map_add (ι_block j0) x.1 y.1
        rw [hadd]
        exact polyPolar_add_coord (hB'_deg a) _ j0 _ _
      map_smul := fun c x => by
        simp only [M_B, hupd, smul_eq_mul]
        have hsm : ι_block j0 (c • x).1 = c • ι_block j0 x.1 := map_smul (ι_block j0) c x.1
        rw [hsm]
        exact polyPolar_smul_coord (hB'_deg a) _ j0 c _ }
  have hM_0_ml : IsMultilinear M_0 := by
    intro u j0
    have hupd : ∀ v : U j0, (fun j : Fin d => ι_block j (Function.update u j0 v j).1) =
        Function.update (fun j : Fin d => ι_block j (u j).1) j0 (ι_block j0 v.1) := by
      intro v; ext j; by_cases hj : j = j0
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    exact {
      map_add := fun x y => by
        simp only [M_0, hupd]
        have hadd : ι_block j0 (x + y).1 = ι_block j0 x.1 + ι_block j0 y.1 := map_add (ι_block j0) x.1 y.1
        rw [hadd]
        exact polyPolar_add_coord hψrem_deg _ j0 _ _
      map_smul := fun c x => by
        simp only [M_0, hupd, smul_eq_mul]
        have hsm : ι_block j0 (c • x).1 = c • ι_block j0 x.1 := map_smul (ι_block j0) c x.1
        rw [hsm]
        exact polyPolar_smul_coord hψrem_deg _ j0 c _ }
  have hψ' : IsPolyDeg (d + 1) ψ := (by omega : d + 1 = s).symm ▸ hψ
  have hM_T_ml : ∀ b : Fin n, IsMultilinear (M_T b) := by
    intro b u j0
    have hupd : ∀ v : U j0,
        Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
          ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R))) (fun j : Fin d => ((0 : (EncX p n)), ι_block j (Function.update u j0 v j).1)) =
        Function.update (Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
          ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R))) (fun j : Fin d => ((0 : (EncX p n)), ι_block j (u j).1)))
          j0.succ ((0 : (EncX p n)), ι_block j0 v.1) := by
      intro v; ext k
      · have h0ne : (0 : Fin (d + 1)) ≠ j0.succ := (Fin.succ_ne_zero j0).symm
        refine Fin.cases (by simp [Function.update_of_ne h0ne]) (fun j => ?_) k
        by_cases hj : j = j0
        · subst hj; simp
        · have hne : j.succ ≠ j0.succ := fun h => hj (Fin.succ_injective d h)
          simp [Function.update_of_ne hne]
      · have h0ne : (0 : Fin (d + 1)) ≠ j0.succ := (Fin.succ_ne_zero j0).symm
        refine Fin.cases (by simp [Function.update_of_ne h0ne]) (fun j => ?_) k
        by_cases hj : j = j0
        · subst hj; simp
        · have hne : j.succ ≠ j0.succ := fun h => hj (Fin.succ_injective d h)
          simp [Function.update_of_ne hne, Function.update_of_ne hj]
    exact {
      map_add := fun x y => by
        simp only [M_T]
        have hadd : ((0 : (EncX p n)), ι_block j0 (x + y).1) = ((0 : (EncX p n)), ι_block j0 x.1) + ((0 : (EncX p n)), ι_block j0 y.1) := by
          ext <;> simp [map_add]
        have h1 := polyPolar_add_coord hψ' (Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
          ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R)))
          (fun j : Fin d => ((0 : (EncX p n)), ι_block j (u j).1))) j0.succ ((0 : (EncX p n)), ι_block j0 x.1) ((0 : (EncX p n)), ι_block j0 y.1)
        simpa [hupd, hadd] using h1
      map_smul := fun c x => by
        simp only [M_T, smul_eq_mul]
        have hsm : ((0 : (EncX p n)), ι_block j0 (c • x).1) = c • ((0 : (EncX p n)), ι_block j0 x.1) := by
          ext <;> simp [map_smul]
        have h1 := polyPolar_smul_coord hψ' (Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
          ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R)))
          (fun j : Fin d => ((0 : (EncX p n)), ι_block j (u j).1))) j0.succ c ((0 : (EncX p n)), ι_block j0 x.1)
        simpa [hupd, hsm] using h1 }
  -- Define finite-dimensional span `E_tot` (`dim ≤ 2 * n + r + 1 ≤ 2 * n + R0 + 1`) and `K_low`.
  let gens : Finset (U_prod → ZMod p) :=
    (Finset.univ.image M_Ψ) ∪ (Finset.univ.image M_T) ∪ (Finset.univ.image M_B) ∪ {M_0}
  let E_tot : Submodule (ZMod p) (U_prod → ZMod p) := Submodule.span (ZMod p) (gens : Set _)
  have hE_fin : Module.Finite (ZMod p) E_tot := Module.Finite.span_of_finite (ZMod p) gens.finite_toSet
  have hE_dim : Module.finrank (ZMod p) E_tot ≤ 2 * n + R0 + 1 := by
    have hle_card : Module.finrank (ZMod p) E_tot ≤ gens.card := by
      have h1 := finrank_span_le_card (R := ZMod p) (s := (gens : Set (U_prod → ZMod p)))
      simpa only [Finset.toFinset_coe] using h1
    have hgens_le : gens.card ≤ 2 * n + R0 + 1 := by
      calc gens.card ≤ ((Finset.univ.image M_Ψ) ∪ (Finset.univ.image M_T) ∪ (Finset.univ.image M_B)).card + ({M_0} : Finset _).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.univ.image M_Ψ) ∪ (Finset.univ.image M_T)).card + (Finset.univ.image M_B).card + 1 := by
            have := Finset.card_union_le ((Finset.univ.image M_Ψ) ∪ (Finset.univ.image M_T)) (Finset.univ.image M_B)
            simp only [Finset.card_singleton]; omega
        _ ≤ (Finset.univ.image M_Ψ).card + (Finset.univ.image M_T).card + (Finset.univ.image M_B).card + 1 := by
            have := Finset.card_union_le (Finset.univ.image M_Ψ) (Finset.univ.image M_T); omega
        _ ≤ n + n + r + 1 := by
            have h1 : (Finset.univ.image M_Ψ).card ≤ n := le_trans Finset.card_image_le (by simp)
            have h2 : (Finset.univ.image M_T).card ≤ n := le_trans Finset.card_image_le (by simp)
            have h3 : (Finset.univ.image M_B).card ≤ r := le_trans Finset.card_image_le (by simp)
            omega
        _ ≤ 2 * n + R0 + 1 := by omega
    exact le_trans hle_card hgens_le
  let B_pr : ℕ := R1 * 2 ^ d
  let K_low : Submodule (ZMod p) E_tot :=
    Submodule.comap E_tot.subtype (Submodule.span (ZMod p) {T : U_prod → ZMod p | T ∈ E_tot ∧ HasPRank B_pr T})
  -- Every `T ∈ K_low` has `mbias T ≥ p^{-((2 n + R0 + 1) * B_pr)}` by `prank_of_mem_span` + Lovett!
  have hKlow_mbias : ∀ T : E_tot, T ∈ K_low →
      ((p : ℝ)⁻¹) ^ ((2 * n + R0 + 1) * B_pr) ≤ mbias T.1 := by
    intro T hT
    have hpr : HasPRank ((2 * n + R0 + 1) * B_pr) T.1 :=
      prank_of_mem_span E_tot hE_dim hT
    exact mbias_ge_of_hasPRank (by omega : 1 ≤ d) hpr
  -- Meanwhile, for EVERY `z ≠ 0`, `∑ i, z i • M_Ψ i ∉ K_low`!
  let liftE : ∀ f : U_prod → ZMod p, f ∈ E_tot → E_tot := fun f hf => ⟨f, hf⟩
  have hMΨ_mem : ∀ i : Fin n, M_Ψ i ∈ E_tot := fun i =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))))
  have hMT_mem : ∀ b : Fin n, M_T b ∈ E_tot := fun b =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)))))
  have hMB_mem : ∀ a : Fin r, M_B a ∈ E_tot := fun a =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))))
  have hM0_mem : M_0 ∈ E_tot :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self M_0)))
  have hΨ_disj_Klow : ∀ z : (EncX p n), z ≠ 0 →
      (∑ i : Fin n, z i • (⟨M_Ψ i, hMΨ_mem i⟩ : E_tot)) ∉ K_low := by
    intro z hz hmem
    have hlb := hKlow_mbias _ hmem
    -- Compare with `mbias_restrict_subspaces_le` + `mbias_psi_lincomb_le`!
    let Mfull : (∀ _ : Fin d, Z_j) → ZMod p := fun u =>
      ∑ i : Fin n, z i * ∑ rr : Fin R, ∏ j : Fin d, u j i rr
    have hMfull_ml : IsMultilinear Mfull := by
      intro u j0
      have hrew : ∀ v : Z_j, Mfull (Function.update u j0 v) =
          ∑ i : Fin n, z i * ∑ rr : Fin R, (∏ j ∈ Finset.univ.erase j0, u j i rr) * v i rr := by
        intro v; simp only [Mfull]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; refine Finset.sum_congr rfl fun rr _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), Function.update_self, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact {
        map_add := fun x y => by
          rw [hrew (x + y), hrew x, hrew y, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun rr _ => ?_
          change (∏ j ∈ Finset.univ.erase j0, u j i rr) * (x i rr + y i rr) = _; ring
        map_smul := fun c x => by
          rw [hrew (c • x), hrew x, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun rr _ => ?_
          change (∏ j ∈ Finset.univ.erase j0, u j i rr) * (c * x i rr) = _; ring }
    have hval_eq : (∑ i : Fin n, z i • (⟨M_Ψ i, hMΨ_mem i⟩ : E_tot)).1 =
        fun u : U_prod => Mfull (fun j => (u j).1) := by
      ext u
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, M_Ψ, psiPoly, embU, Mfull]
      rfl
    rw [hval_eq] at hlb
    have hub1 := mbias_restrict_subspaces_le hd U Mfull hMfull_ml
    have hub2 := mbias_psi_lincomb_le (p := p) (d := d) (n := n) (R := R) hd z hz
    have hub : mbias (fun u : U_prod => Mfull (fun j => (u j).1)) ≤
        (p : ℝ) ^ (d * R0) * (((s - 2 : ℕ) : ℝ) / (p : ℝ)) ^ R := by
      have hmb_nn : 0 ≤ mbias Mfull := (mbias_eq_ofReal (by omega : 1 ≤ d) Mfull hMfull_ml).2.1
      have hsd : d - 1 = s - 2 := by omega
      rw [hsd] at hub2
      exact le_trans hub1 (mul_le_mul hU_index hub2 hmb_nn (by positivity))
    linarith
  -- Step 4: Quotient linear maps `Λ_xz : (EncX p n) × (EncX p n) →ₗ (E_tot ⧸ K_low)` and `φ_B : (Fin r → ZMod p) →ₗ (E_tot ⧸ K_low)`.
  let qK : E_tot →ₗ[ZMod p] (E_tot ⧸ K_low) := K_low.mkQ
  let Λ_E : ((EncX p n) × (EncX p n)) →ₗ[ZMod p] E_tot :=
    { toFun := fun xz => (∑ i : Fin n, xz.2 i • (⟨M_Ψ i, hMΨ_mem i⟩ : E_tot)) -
        ∑ b : Fin n, xz.1 b • (⟨M_T b, hMT_mem b⟩ : E_tot)
      map_add' := fun p1 p2 => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p1 => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← smul_smul, ← Finset.smul_sum, smul_sub] }
  let φ_B_E : (Fin r → ZMod p) →ₗ[ZMod p] E_tot :=
    { toFun := fun c => ∑ a : Fin r, c a • (⟨M_B a, hMB_mem a⟩ : E_tot)
      map_add' := fun c1 c2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum] }
  let Λ_q : ((EncX p n) × (EncX p n)) →ₗ[ZMod p] (E_tot ⧸ K_low) := qK.comp Λ_E
  let φ_B : (Fin r → ZMod p) →ₗ[ZMod p] (E_tot ⧸ K_low) := qK.comp φ_B_E
  -- Key Step 5: For every `(x, c)` with `Λ_q (x, g x) - φ_B c ≠ qK ⟨M_0, hM0_mem⟩`, the coset sum
  -- `J_c(x)` has norm `< (p : ℝ) ^ (-n)`!
  let J_c : (EncX p n) → (Fin r → ZMod p) → ℂ := fun x c =>
    (Fintype.card K_L : ℂ)⁻¹ *
      ∑ w : K_L, eChar ((∑ i : Fin n, g x i * psiPoly p s n R i (y_rep c + w.1)) - ψ (x, y_rep c + w.1))
  have hJc_small : ∀ (x : (EncX p n)) (c : Fin r → ZMod p),
      Λ_q (x, g x) - φ_B c ≠ qK ⟨M_0, hM0_mem⟩ → ‖J_c x c‖ < ((p : ℝ) ^ n)⁻¹ := by
    intro x c hne
    -- Define the combined multilinear form `M_xc := Λ_E (x, g x) - φ_B_E c - M_0 ∈ E_tot \ K_low`.
    let M_xc_E : E_tot := Λ_E (x, g x) - φ_B_E c - ⟨M_0, hM0_mem⟩
    have hMxc_notK : M_xc_E ∉ K_low := by
      intro hmem
      apply hne
      have h0 : qK M_xc_E = 0 := (Submodule.Quotient.mk_eq_zero K_low).mpr hmem
      simp only [M_xc_E, map_sub] at h0
      exact sub_eq_zero.mp h0
    have hMxc_not_prank : ¬ HasPRank B_pr M_xc_E.1 := fun hpr =>
      hMxc_notK (Submodule.subset_span ⟨M_xc_E.2, hpr⟩)
    -- `M_xc_E.1` is multilinear on `U_prod`, hence `IsPolyDeg d M_xc_E.1`.
    have hMxc_ml : IsMultilinear M_xc_E.1 := by
      have hval : M_xc_E.1 = fun u : U_prod =>
          ((∑ i : Fin n, g x i * M_Ψ i u) - (∑ b : Fin n, x b * M_T b u)) -
            (∑ a : Fin r, c a * M_B a u) - M_0 u := by
        ext u
        simp only [M_xc_E, Λ_E, φ_B_E, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub,
          Submodule.coe_sum, SetLike.val_smul, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
      rw [hval]
      intro u j0
      exact {
        map_add := fun v1 v2 => by
          simp_rw [fun i => (hM_Ψ_ml i u j0).map_add v1 v2, fun b => (hM_T_ml b u j0).map_add v1 v2,
            fun a => (hM_B_ml a u j0).map_add v1 v2, (hM_0_ml u j0).map_add v1 v2,
            mul_add, Finset.sum_add_distrib]
          ring
        map_smul := fun t v => by
          simp_rw [fun i => (hM_Ψ_ml i u j0).map_smul t v, fun b => (hM_T_ml b u j0).map_smul t v,
            fun a => (hM_B_ml a u j0).map_smul t v, (hM_0_ml u j0).map_smul t v, smul_eq_mul]
          have h1 : ∀ {ι : Type} [Fintype ι] (f : ι → ZMod p) (w : ι → ZMod p),
              ∑ k : ι, f k * (t * w k) = t * ∑ k : ι, f k * w k := fun f w => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          rw [h1, h1, h1]; ring }
    have hMxc_deg : IsPolyDeg d M_xc_E.1 := isPolyDeg_of_isMultilinear M_xc_E.1 hMxc_ml
    -- Therefore `mbias M_xc_E.1 < ((p : ℝ) ^ (2^d * (n + R0)))⁻¹`!
    have hmb_lt : mbias M_xc_E.1 < ((p : ℝ) ^ (2 ^ d * (n + R0)))⁻¹ := by
      by_contra hge; push Not at hge
      have hbias_ge : (mbias M_xc_E.1) ^ (2 ^ d) ≤ polyBias d M_xc_E.1 :=
        mbias_pow_le_polyBias (by omega : 1 ≤ d) M_xc_E.1 hMxc_ml hMxc_deg
      have hpb_ge : (((p : ℝ) ^ (2 ^ d * (n + R0)))⁻¹) ^ (2 ^ d) ≤ polyBias d M_xc_E.1 :=
        le_trans (pow_le_pow_left₀ (by positivity) hge (2 ^ d)) hbias_ge
      have hsch_M := hR1 M_xc_E.1 hMxc_deg hpb_ge
      exact hMxc_not_prank (schmidtRank_to_prank hd hMxc_ml hsch_M)
    -- Now contradict `((p : ℝ) ^ n)⁻¹ ≤ ‖J_c x c‖` via Fourier decoupling of `P_hi * Q_hi` + `weyl_iterated (d - 1)`!
    by_contra hJc_ge; push Not at hJc_ge
    -- On `y_rep c + w.1` (`w ∈ K_L`), `L' a (y_rep c + w.1) = c a` is constant!
    have hL'_coset : ∀ (w : K_L) (a : Fin r), L' a (y_rep c + w.1) = c a := by
      intro w a
      rw [map_add]
      have hw0 : L' a w.1 = 0 := congrFun (LinearMap.mem_ker.mp w.2) a
      have hc0 : L' a (y_rep c) = c a := congrFun (hy_rep c) a
      rw [hw0, hc0, add_zero]
    -- Write `eChar (-(∑ k : Fin D2, P_hi k y * Q_hi k y))` as Fourier sum over `(α, β) : (Fin D2 → ZMod p) × (Fin D2 → ZMod p)`.
    let AB := (Fin D2 → ZMod p) × (Fin D2 → ZMod p)
    have hfourier_prod : ∀ y : (EncZ p s n R),
        eChar (-(∑ k : Fin D2, P_hi k y * Q_hi k y)) =
          ((p : ℂ) ^ D2)⁻¹ * ∑ ab : AB, eChar (∑ k : Fin D2, ab.1 k * ab.2 k) *
            eChar (∑ k : Fin D2, (ab.1 k * P_hi k y + ab.2 k * Q_hi k y)) :=
      fun y => fourier_prod_decouple (fun k => P_hi k y) (fun k => Q_hi k y)
    -- Define the degree-`≤ d` phase `φ_base : K_L → ZMod p` without the `P_hi * Q_hi` terms.
    let φ_base : K_L → ZMod p := fun w =>
      (∑ i : Fin n, g x i * psiPoly p s n R i (y_rep c + w.1)) -
        (ψ (x, y_rep c + w.1) - ψ (0, y_rep c + w.1)) -
        (∑ a : Fin r, c a * B' a (y_rep c + w.1)) - ψ_rem (y_rep c + w.1)
    have hJc_expand : J_c x c = ((p : ℂ) ^ D2)⁻¹ * ∑ ab : AB, eChar (∑ k : Fin D2, ab.1 k * ab.2 k) *
        ((Fintype.card K_L : ℂ)⁻¹ * ∑ w : K_L,
          eChar (φ_base w + ∑ k : Fin D2, (ab.1 k * P_hi k (y_rep c + w.1) + ab.2 k * Q_hi k (y_rep c + w.1)))) := by
      simp only [J_c]
      have hterm : ∀ w : K_L,
          eChar ((∑ i : Fin n, g x i * psiPoly p s n R i (y_rep c + w.1)) - ψ (x, y_rep c + w.1)) =
          eChar (φ_base w) * eChar (-(∑ k : Fin D2, P_hi k (y_rep c + w.1) * Q_hi k (y_rep c + w.1))) := by
        intro w; rw [← eChar_add]; congr 1
        have hdec := hψZ_decomp (y_rep c + w.1)
        have hL_eq : ∑ a : Fin r, L' a (y_rep c + w.1) * B' a (y_rep c + w.1) =
            ∑ a : Fin r, c a * B' a (y_rep c + w.1) :=
          Finset.sum_congr rfl fun a _ => by rw [hL'_coset w a]
        rw [hL_eq] at hdec
        simp only [φ_base]
        linear_combination -hdec
      have hterm2 : ∀ w : K_L,
          eChar (φ_base w) * (((p : ℂ) ^ D2)⁻¹ * ∑ ab : AB, eChar (∑ k : Fin D2, ab.1 k * ab.2 k) *
            eChar (∑ k : Fin D2, (ab.1 k * P_hi k (y_rep c + w.1) + ab.2 k * Q_hi k (y_rep c + w.1)))) =
          ((p : ℂ) ^ D2)⁻¹ * (eChar (φ_base w) * ∑ ab : AB, eChar (∑ k : Fin D2, ab.1 k * ab.2 k) *
            eChar (∑ k : Fin D2, (ab.1 k * P_hi k (y_rep c + w.1) + ab.2 k * Q_hi k (y_rep c + w.1)))) :=
        fun w => by ring
      simp_rw [hterm, hfourier_prod, hterm2, ← Finset.mul_sum]
      rw [mul_left_comm]; congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun w _ => ?_
      rw [eChar_add]; ring
    -- Pigeonhole over `ab : AB` (`|AB| = p^(2 * D2)`): there exists `ab0` with norm `≥ p^{-(n + D2)} ≥ p^{-(n + R0)}`.
    obtain ⟨ab0, hab0⟩ : ∃ ab0 : AB,
        ((p : ℝ) ^ (n + R0))⁻¹ ≤
          ‖(Fintype.card K_L : ℂ)⁻¹ * ∑ w : K_L,
            eChar (φ_base w + ∑ k : Fin D2, (ab0.1 k * P_hi k (y_rep c + w.1) + ab0.2 k * Q_hi k (y_rep c + w.1)))‖ := by
      by_contra hall; push Not at hall
      have hAB_card : Fintype.card AB = p ^ (2 * D2) := by
        simp [AB, Fintype.card_prod, ZMod.card, two_mul, pow_add]
      have hnorm_lt : ‖J_c x c‖ < ((p : ℝ) ^ n)⁻¹ := by
        rw [hJc_expand, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        have hsum_lt : ‖∑ ab : AB, eChar (∑ k : Fin D2, ab.1 k * ab.2 k) *
              ((Fintype.card K_L : ℂ)⁻¹ * ∑ w : K_L,
                eChar (φ_base w + ∑ k : Fin D2, (ab.1 k * P_hi k (y_rep c + w.1) + ab.2 k * Q_hi k (y_rep c + w.1))))‖ <
            (Fintype.card AB : ℝ) * ((p : ℝ) ^ (n + R0))⁻¹ := by
          have hne_AB : (Finset.univ : Finset AB).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
          calc ‖∑ ab : AB, _‖ ≤ ∑ ab : AB, ‖eChar (∑ k : Fin D2, ab.1 k * ab.2 k) * _‖ := norm_sum_le _ _
            _ < ∑ _ab : AB, ((p : ℝ) ^ (n + R0))⁻¹ := Finset.sum_lt_sum_of_nonempty hne_AB fun ab _ => by
                rw [norm_mul, norm_eChar, one_mul]; exact hall ab
            _ = (Fintype.card AB : ℝ) * ((p : ℝ) ^ (n + R0))⁻¹ := by simp
        calc ((p : ℝ) ^ D2)⁻¹ * ‖∑ ab : AB, _‖
            < ((p : ℝ) ^ D2)⁻¹ * ((Fintype.card AB : ℝ) * ((p : ℝ) ^ (n + R0))⁻¹) :=
              mul_lt_mul_of_pos_left hsum_lt (by positivity)
          _ ≤ ((p : ℝ) ^ n)⁻¹ := by
              rw [hAB_card, Nat.cast_pow, two_mul, pow_add, pow_add, mul_inv]
              have hD2_pow : (p : ℝ) ^ D2 ≤ (p : ℝ) ^ R0 := pow_le_pow_right₀ hp1 hD2_le
              have h1 : ((p : ℝ) ^ D2)⁻¹ * ((p : ℝ) ^ D2 * (p : ℝ) ^ D2 * (((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ R0)⁻¹)) =
                  ((p : ℝ) ^ D2 * ((p : ℝ) ^ R0)⁻¹) * ((p : ℝ) ^ n)⁻¹ := by
                field_simp [hp_pos.ne']
              rw [h1]
              have hle1 : (p : ℝ) ^ D2 * ((p : ℝ) ^ R0)⁻¹ ≤ 1 := by
                rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hD2_pow
              nlinarith [show (0 : ℝ) < ((p : ℝ) ^ n)⁻¹ by positivity]
      linarith
    -- Apply `weyl_iterated (d - 1)` on `K_L` along `ι_K j : U j →+ K_L`!
    let ι_K : ∀ j : Fin d, U j →+ K_L := fun j =>
      { toFun := fun u => ⟨ι_block j u.1, hU_in_KL j u⟩
        map_zero' := by apply Subtype.ext; simp [ι_block]
        map_add' := fun u1 u2 => by apply Subtype.ext; simp [ι_block, map_add] }
    let φ_ab : K_L → ZMod p := fun w =>
      φ_base w + ∑ k : Fin D2, (ab0.1 k * P_hi k (y_rep c + w.1) + ab0.2 k * Q_hi k (y_rep c + w.1))
    -- Compute `diffFin d (fun j => ι_K j (u j)) φ_ab w = M_xc_E.1 u` (INDEPENDENT of `w`!)!
    have hdiff_ab : ∀ (u : U_prod) (w : K_L),
        diffFin d (fun j => ι_K j (u j)) φ_ab w = M_xc_E.1 u := by
      intro u w
      -- Helper: lifting `diffFin` along `w ↦ F (y_rep c + w.1)` equals `diffFin` on `(EncZ p s n R)` at `y_rep c + w.1`.
      have hlift : ∀ (k : ℕ) (h : Fin k → K_L) (F : (EncZ p s n R) → ZMod p) (w0 : K_L),
          diffFin k h (fun w' : K_L => F (y_rep c + w'.1)) w0 =
            diffFin k (fun j => (h j).1) F (y_rep c + w0.1) := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ k ih =>
          intro h F w0
          simp only [diffFin, diff1]
          rw [ih (fun j => h j.succ) F (w0 + h 0), ih (fun j => h j.succ) F w0]
          have hadd : y_rep c + (w0 + h 0).1 = (y_rep c + w0.1) + (h 0).1 := by
            change y_rep c + (w0.1 + (h 0).1) = _; abel
          rw [hadd]
      have hPQ0 : diffFin d (fun j => ι_K j (u j))
          (fun w' : K_L => ∑ k : Fin D2, (ab0.1 k * P_hi k (y_rep c + w'.1) + ab0.2 k * Q_hi k (y_rep c + w'.1))) w = 0 := by
        rw [hlift d _ (fun y => ∑ k : Fin D2, (ab0.1 k * P_hi k y + ab0.2 k * Q_hi k y)) w]
        have hdeg_pq : IsPolyDeg (d - 1) (fun y : (EncZ p s n R) => ∑ k : Fin D2, (ab0.1 k * P_hi k y + ab0.2 k * Q_hi k y)) :=
          isPolyDeg_sum Finset.univ _ fun k _ =>
            isPolyDeg_add (isPolyDeg_smul _ (hPQ_deg k).1) (isPolyDeg_smul _ (hPQ_deg k).2)
        rw [diffFin_cast (by omega : d - 1 + 1 = d)]
        exact hdeg_pq _ _
      have hPsi_diff : ∀ i : Fin n,
          diffFin d (fun j => ι_K j (u j)) (fun w' : K_L => psiPoly p s n R i (y_rep c + w'.1)) w = M_Ψ i u := by
        intro i
        rw [hlift d _ (psiPoly p s n R i) w]
        change diffFin d (fun j => ι_block j (u j).1) (psiPoly p s n R i) (y_rep c + w.1) = M_Ψ i u
        -- `psiPoly` is `d`-linear on `(EncZ p s n R) = Fin d → Z_j`, so its `diffFin d` along `(ι_block j (u j))` equals `psiPoly ... (embU u)`!
        have hpsi_deg : IsPolyDeg d (psiPoly p s n R i) := by
          refine isPolyDeg_sum Finset.univ _ fun rr _ => ?_
          have hprod : ∀ L : Finset (Fin d), IsPolyDeg L.card (fun y : (EncZ p s n R) => ∏ j ∈ L, y j i rr) := by
            intro L; induction L using Finset.induction_on with
            | empty => simpa using isPolyDeg_const 0 (1 : ZMod p)
            | insert j L hj ih =>
              rw [Finset.card_insert_of_notMem hj]
              have hlin : IsPolyDeg 1 (fun y : (EncZ p s n R) => y j i rr) :=
                isPolyDeg_linear ((LinearMap.proj (R := ZMod p) (φ := fun _ : Fin R => ZMod p) rr).comp
                  ((LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n => Fin R → ZMod p) i).comp
                    (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin d => Fin n → Fin R → ZMod p) j)))
              have hmul := isPolyDeg_mul (L.card + 1) (by omega) hlin ih
              rw [add_comm 1 L.card] at hmul
              simpa [Finset.prod_insert hj] using hmul
          simpa using hprod Finset.univ
        rw [diffFin_eq_polyPolar hpsi_deg, polyPolar, diffFin_eq_sum_subsets]
        rw [Finset.sum_eq_single Finset.univ]
        · simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul, zero_add, M_Ψ, embU]
          congr 1; ext j i' rr'
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
          · simp [ι_block, LinearMap.single_apply]
          · intro k _ hk; simp [ι_block, LinearMap.single_apply, Pi.single_eq_of_ne hk.symm]; rfl
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro S _ hSne
          obtain ⟨j0, hj0⟩ : ∃ j0 : Fin d, j0 ∉ S := by
            by_contra hall; push Not at hall; exact hSne (Finset.eq_univ_iff_forall.mpr hall)
          have h0 : psiPoly p s n R i (0 + ∑ j ∈ S, ι_block j (u j).1) = 0 := by
            refine Finset.sum_eq_zero fun rr _ => Finset.prod_eq_zero (Finset.mem_univ j0) ?_
            rw [zero_add, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne : j0 ≠ j := fun h => hj0 (h ▸ hj)
            simp [ι_block, LinearMap.single_apply, Pi.single_eq_of_ne hne]; rfl
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ Finset.univ) h
      have hDelta_diff : diffFin d (fun j => ι_K j (u j))
          (fun w' : K_L => ψ (x, y_rep c + w'.1) - ψ (0, y_rep c + w'.1)) w =
          ∑ b : Fin n, x b * M_T b u := by
        rw [hlift d _ (fun y => ψ (x, y) - ψ (0, y)) w]
        change diffFin d (fun j => ι_block j (u j).1) (fun y => ψ (x, y) - ψ (0, y)) (y_rep c + w.1) = _
        have hstep : diffFin d (fun j => ι_block j (u j).1) (fun y => ψ (x, y) - ψ (0, y)) (y_rep c + w.1) =
            polyPolar (d + 1) ψ (Fin.cons (x, (0 : (EncZ p s n R))) (fun j => ((0 : (EncX p n)), ι_block j (u j).1))) := by
          have h1 : ∀ (k : ℕ) (h : Fin k → (EncZ p s n R)) (F : (EncX p n) × (EncZ p s n R) → ZMod p) (x0 : (EncX p n)) (y0 : (EncZ p s n R)),
              diffFin k h (fun y => F (x0, y)) y0 = diffFin k (fun j => ((0 : (EncX p n)), h j)) F (x0, y0) := by
            intro k; induction k with
            | zero => intro _ _ _ _; rfl
            | succ k ih =>
              intro h F x0 y0; simp only [diffFin, diff1]
              rw [ih (fun j => h j.succ) F x0 (y0 + h 0), ih (fun j => h j.succ) F x0 y0]
              simp [Prod.mk_add_mk]
          have h2 : diffFin d (fun j => ι_block j (u j).1) (fun y => ψ (x, y) - ψ (0, y)) (y_rep c + w.1) =
              diffFin (d + 1) (Fin.cons (x, (0 : (EncZ p s n R))) (fun j => ((0 : (EncX p n)), ι_block j (u j).1))) ψ (0, y_rep c + w.1) := by
            rw [diffFin_sub]
            dsimp only
            rw [h1, h1]
            simp only [diffFin, diff1, Fin.cons_zero, Fin.cons_succ, Prod.mk_add_mk, zero_add, add_zero]
          rw [h2, diffFin_eq_polyPolar hψ']
        rw [hstep]
        -- Expand `x = ∑ b, x b • Pi.single b 1` using multilinearity of `polyPolar (d + 1) ψ` in slot `0`!
        have hx_exp : (x, (0 : (EncZ p s n R))) = ∑ b : Fin n, x b • ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R))) := by
          ext b
          · simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [Pi.single_eq_of_ne hb'.symm]
            · intro h; exact absurd (Finset.mem_univ b) h
          · simp [Prod.snd_sum]
        have hlin0 : ∀ (L : Finset (Fin n)),
            polyPolar (d + 1) ψ (Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
              (∑ b ∈ L, x b • ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R))))
              (fun j => ((0 : (EncX p n)), ι_block j (u j).1))) =
            ∑ b ∈ L, x b * polyPolar (d + 1) ψ (Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
              ((Pi.single b 1 : (EncX p n)), (0 : (EncZ p s n R)))
              (fun j => ((0 : (EncX p n)), ι_block j (u j).1))) := by
          intro L
          induction L using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            simp only [polyPolar]
            exact congrFun (diffFin_eq_zero_of_zero (d + 1) _ 0 (by simp) ψ) 0
          | insert b L hb ih =>
            rw [Finset.sum_insert hb, Finset.sum_insert hb]
            have hupd : ∀ v : (EncX p n) × (EncZ p s n R),
                Fin.cons (α := fun _ => EncX p n × EncZ p s n R) v (fun j : Fin d => ((0 : (EncX p n)), ι_block j (u j).1)) =
                Function.update (Fin.cons (α := fun _ => EncX p n × EncZ p s n R)
                  (0 : (EncX p n) × (EncZ p s n R)) (fun j : Fin d => ((0 : (EncX p n)), ι_block j (u j).1))) 0 v := by
              intro v; ext k <;> refine Fin.cases (by simp) (fun j => by simp) k
            rw [hupd, polyPolar_add_coord hψ', ← hupd, ← hupd, ih, hupd, polyPolar_smul_coord hψ', ← hupd]
        rw [hx_exp, hlin0 Finset.univ]
      -- Assemble all terms of `φ_ab = φ_base + PQ`!
      have hB_diff : ∀ a : Fin r, diffFin d (fun j => ι_K j (u j)) (fun w' : K_L => B' a (y_rep c + w'.1)) w = M_B a u := by
        intro a; rw [hlift d _ (B' a) w, diffFin_eq_polyPolar (hB'_deg a)]; rfl
      have hrem_diff : diffFin d (fun j => ι_K j (u j)) (fun w' : K_L => ψ_rem (y_rep c + w'.1)) w = M_0 u := by
        rw [hlift d _ ψ_rem w, diffFin_eq_polyPolar hψrem_deg]; rfl
      change diffFin d (fun j => ι_K j (u j))
        (fun w' => φ_base w' + ∑ k : Fin D2, (ab0.1 k * P_hi k (y_rep c + w'.1) + ab0.2 k * Q_hi k (y_rep c + w'.1))) w = _
      rw [diffFin_add]
      dsimp only
      rw [hPQ0, add_zero]
      change diffFin d (fun j => ι_K j (u j))
        (fun w' => ((∑ i : Fin n, g x i * psiPoly p s n R i (y_rep c + w'.1)) -
          (ψ (x, y_rep c + w'.1) - ψ (0, y_rep c + w'.1))) -
          (∑ a : Fin r, c a * B' a (y_rep c + w'.1)) - ψ_rem (y_rep c + w'.1)) w = _
      rw [diffFin_sub]
      dsimp only
      rw [diffFin_sub]
      dsimp only
      rw [diffFin_sub]
      dsimp only
      rw [hDelta_diff, hrem_diff, diffFin_sum, diffFin_sum]
      dsimp only
      simp_rw [diffFin_smul, hPsi_diff, hB_diff]
      simp only [M_xc_E, Λ_E, φ_B_E, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub,
        Submodule.coe_sum, SetLike.val_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    -- Apply `weyl_iterated (d - 1)` to `φ_ab` on `K_L` along `ι_K`!
    have hweyl_KL : ‖(Fintype.card K_L : ℂ)⁻¹ * ∑ w : K_L, eChar (φ_ab w)‖ ^ (2 ^ d) ≤ mbias M_xc_E.1 :=
      weyl_iterated_const_mbias (by omega : 1 ≤ d) ι_K φ_ab M_xc_E.1 hdiff_ab
    have hpow_ge : ((p : ℝ) ^ (2 ^ d * (n + R0)))⁻¹ ≤ ‖(Fintype.card K_L : ℂ)⁻¹ * ∑ w : K_L, eChar (φ_ab w)‖ ^ (2 ^ d) := by
      have h1 := pow_le_pow_left₀ (by positivity) hab0 (2 ^ d)
      rwa [inv_pow, ← pow_mul, mul_comm (n + R0)] at h1
    linarith
  -- Step 6: Aggregate via `encFun_corr_s_ge3_aggregate`!
  have hinj_z : Function.Injective (Λ_q.comp (LinearMap.inr (ZMod p) (EncX p n) (EncX p n))) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hzne
    have hmem : (∑ i : Fin n, z i • (⟨M_Ψ i, hMΨ_mem i⟩ : E_tot)) ∈ K_low := by
      have h0 : qK (Λ_E (0, z)) = 0 := hz
      have h1 := (Submodule.Quotient.mk_eq_zero K_low).mp h0
      have hzero : ∑ b : Fin n, (0 : (EncX p n)) b • (⟨M_T b, hMT_mem b⟩ : E_tot) = 0 :=
        Finset.sum_eq_zero fun b _ => zero_smul _ _
      simp only [Λ_E, LinearMap.coe_mk, AddHom.coe_mk, hzero, sub_zero] at h1
      exact h1
    exact hΨ_disj_Klow z hzne hmem
  exact encFun_corr_s_ge3_aggregate A g hinter ψ K_L y_rep eCoset (fun _ _ => rfl)
    Λ_q φ_B (qK ⟨M_0, hM0_mem⟩) hJc_small hinj_z

/-- Main exported theorem of Module 2 for `s ≥ 3`: for every `s ≥ 3`, prime `p > s`, and `n ≥ 1`,
there exists `R ≥ 1` such that for every `(A, g)` with the affine-subspace intersection bound and
every degree-`≤ s` polynomial `ψ`, `encFun s n R A g` correlates with `e(-ψ)` by at most
`(4 / √p)^n + 2 / p^n`. -/
theorem encFun_corr_s_ge3 {p s n : ℕ} [Fact p.Prime] (hs : 3 ≤ s) (hsp : s < p) (hn : 1 ≤ n) :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ (A : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → (Fin n → ZMod p)),
        (∀ (m : ℕ), m ≤ n →
          ∀ (v0 : (Fin n → ZMod p) × (Fin n → ZMod p))
            (W : Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p))),
            Module.finrank (ZMod p) W ≤ n + m →
            ((A.filter fun x => (x, g x) - v0 ∈ W).card : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (n + m)) →
        ∀ (ψ : (Fin n → ZMod p) × (Fin (s - 1) → Fin n → Fin R → ZMod p) → ZMod p),
          IsPolyDeg s ψ →
          ‖(Fintype.card ((Fin n → ZMod p) × (Fin (s - 1) → Fin n → Fin R → ZMod p)) : ℂ)⁻¹ *
            ∑ xy, encFun s n R A g xy * eChar (-(ψ xy))‖ ≤
            (4 / Real.sqrt (p : ℝ)) ^ n + 2 / (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  -- Step 1: Choose `R0` (independent of `R`) from `bias_implies_schmidtRank s p` at threshold `p^{-(2^s * n)}`.
  obtain ⟨R0, hR0⟩ := bias_implies_schmidtRank s p (by omega) hsp
    (((p : ℝ) ^ (2 ^ s * n))⁻¹) (by positivity)
  -- Step 2: Choose `R1` (independent of `R`) from `bias_implies_schmidtRank (s - 1) p`.
  obtain ⟨R1, hR1⟩ := bias_implies_schmidtRank (s - 1) p (by omega) (by omega)
    ((((p : ℝ) ^ (2 ^ (s - 1) * (n + R0)))⁻¹) ^ (2 ^ (s - 1))) (by positivity)
  -- Step 3: Choose `R ≥ 1` large enough that `p^((s - 1) * R0) * ((s - 2) / p)^R < p^{-((2 n + R0 + 1) * R1 * 2^(s - 1))}`.
  have hratio_lt1 : ((s - 2 : ℕ) : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp_pos]; exact_mod_cast (by omega : s - 2 < p)
  have htend : Filter.Tendsto
      (fun R : ℕ => (p : ℝ) ^ ((s - 1) * R0) * (((s - 2 : ℕ) : ℝ) / (p : ℝ)) ^ R)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1).const_mul ((p : ℝ) ^ ((s - 1) * R0))
  have htarget_pos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ ((2 * n + R0 + 1) * (R1 * 2 ^ (s - 1))) := by positivity
  have hev := (htend.eventually (Iio_mem_nhds htarget_pos)).and (Filter.eventually_ge_atTop 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR_spec⟩ := hev
  obtain ⟨hR_big, hR_ge1⟩ := hR_spec R le_rfl
  refine ⟨R, hR_ge1, fun A g hinter ψ hψ => ?_⟩
  -- Case split on `polyBias s (fun y => ψ (0, y))`!
  by_cases hbias : ((p : ℝ) ^ (2 ^ s * n))⁻¹ ≤ polyBias s (fun y : (EncZ p s n R) => ψ (0, y))
  · -- Case 2: high bias on `(EncZ p s n R)` ⇒ Schmidt rank `R0`, apply `encFun_corr_s_ge3_case2`!
    have hψZ_deg : IsPolyDeg s (fun y : (EncZ p s n R) => ψ (0, y)) :=
      isPolyDeg_comp_linear (LinearMap.inr (ZMod p) (EncX p n) (EncZ p s n R)) hψ
    have hsch_Z : HasSchmidtRank s R0 (fun y : (EncZ p s n R) => ψ (0, y)) := hR0 _ hψZ_deg hbias
    exact encFun_corr_s_ge3_case2 hs hsp hn (fun P hP hpb => hR1 P hP hpb) hR_big A g hinter ψ hψ hsch_Z
  · -- Case 1: low bias on `(EncZ p s n R)` ⇒ `s`-fold `weyl_iterated` on `(EncZ p s n R)` gives `‖J x‖ < p^{-n}` for every `x`!
    push Not at hbias
    let J : (EncX p n) → ℂ := fun x => (Fintype.card (EncZ p s n R) : ℂ)⁻¹ *
      ∑ y : (EncZ p s n R), eChar ((∑ i : Fin n, g x i * psiPoly p s n R i y) - ψ (x, y))
    have hJ_lt : ∀ x : (EncX p n), ‖J x‖ < ((p : ℝ) ^ n)⁻¹ := by
      intro x
      let F : (EncZ p s n R) → ZMod p := fun y => (∑ i : Fin n, g x i * psiPoly p s n R i y) - ψ (x, y)
      have hdiff_F : ∀ (u : Fin s → (EncZ p s n R)) (y : (EncZ p s n R)),
          diffFin s u F y = -polyPolar s (fun z : (EncZ p s n R) => ψ (0, z)) u := by
        intro u y
        have hpsi_deg : IsPolyDeg (s - 1) (fun z : (EncZ p s n R) => ∑ i : Fin n, g x i * psiPoly p s n R i z) := by
          refine isPolyDeg_sum Finset.univ _ fun i _ => isPolyDeg_smul _ ?_
          refine isPolyDeg_sum Finset.univ _ fun rr _ => ?_
          have hprod : ∀ L : Finset (Fin (s - 1)), IsPolyDeg L.card (fun z : (EncZ p s n R) => ∏ j ∈ L, z j i rr) := by
            intro L; induction L using Finset.induction_on with
            | empty => simpa using isPolyDeg_const 0 (1 : ZMod p)
            | insert j L hj ih =>
              rw [Finset.card_insert_of_notMem hj]
              have hlin : IsPolyDeg 1 (fun z : (EncZ p s n R) => z j i rr) :=
                isPolyDeg_linear ((LinearMap.proj (R := ZMod p) (φ := fun _ : Fin R => ZMod p) rr).comp
                  ((LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n => Fin R → ZMod p) i).comp
                    (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (s - 1) => Fin n → Fin R → ZMod p) j)))
              have hmul := isPolyDeg_mul (L.card + 1) (by omega) hlin ih
              rw [add_comm 1 L.card] at hmul
              simpa [Finset.prod_insert hj] using hmul
          simpa using hprod Finset.univ
        have hpsi0 : diffFin s u (fun z : (EncZ p s n R) => ∑ i : Fin n, g x i * psiPoly p s n R i z) y = 0 := by
          rw [diffFin_cast (by omega : s - 1 + 1 = s)]
          exact hpsi_deg _ y
        have hψ_diff : diffFin s u (fun z : (EncZ p s n R) => ψ (x, z)) y = polyPolar s (fun z : (EncZ p s n R) => ψ (0, z)) u := by
          have h1 : ∀ (k : ℕ) (h : Fin k → (EncZ p s n R)) (x0 : (EncX p n)) (z0 : (EncZ p s n R)),
              diffFin k h (fun z => ψ (x0, z)) z0 = diffFin k (fun j => ((0 : (EncX p n)), h j)) ψ (x0, z0) := by
            intro k; induction k with
            | zero => intro _ _ _; rfl
            | succ k ih =>
              intro h x0 z0; simp only [diffFin, diff1]
              rw [ih (fun j => h j.succ) x0 (z0 + h 0), ih (fun j => h j.succ) x0 z0]
              simp [Prod.mk_add_mk]
          rw [h1 s u x y, diffFin_eq_polyPolar hψ]
          have h2 : polyPolar s (fun z : (EncZ p s n R) => ψ (0, z)) u = polyPolar s ψ (fun j => ((0 : (EncX p n)), u j)) := by
            simp only [polyPolar, h1 s u 0 0]; rfl
          rw [h2]
        simp only [F, diffFin_sub]
        rw [hpsi0, hψ_diff, zero_sub]
      have hpow_le : ‖J x‖ ^ (2 ^ s) ≤ polyBias s (fun z : (EncZ p s n R) => ψ (0, z)) :=
        weyl_iterated_const_neg_polyBias (by omega : 1 ≤ s) F (fun z => ψ (0, z)) hdiff_F
      have hpow_lt : ‖J x‖ ^ (2 ^ s) < (((p : ℝ) ^ n)⁻¹) ^ (2 ^ s) := by
        rw [inv_pow, ← pow_mul, mul_comm n]
        exact lt_of_le_of_lt hpow_le hbias
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge (2 ^ s)
      linarith
    have hI_eq : (Fintype.card ((EncX p n) × (EncZ p s n R)) : ℂ)⁻¹ * ∑ xy : (EncX p n) × (EncZ p s n R), encFun s n R A g xy * eChar (-(ψ xy)) =
        (Fintype.card (EncX p n) : ℂ)⁻¹ * ∑ x ∈ A, J x := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc]
      congr 1; rw [Finset.mul_sum]
      have hsplit : ∑ x : (EncX p n), (Fintype.card (EncZ p s n R) : ℂ)⁻¹ * ∑ y : (EncZ p s n R), encFun s n R A g (x, y) * eChar (-(ψ (x, y))) =
          ∑ x ∈ A, (Fintype.card (EncZ p s n R) : ℂ)⁻¹ * ∑ y : (EncZ p s n R), encFun s n R A g (x, y) * eChar (-(ψ (x, y))) := by
        symm; refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => by simp [encFun, hx]
      rw [hsplit]
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1; refine Finset.sum_congr rfl fun y _ => by
        simp only [encFun, hx, ↓reduceIte, ← eChar_add, sub_eq_add_neg]
    have hX_pos : (0 : ℝ) < (Fintype.card (EncX p n) : ℝ) := by
      have : Nonempty (EncX p n) := ⟨0⟩; exact_mod_cast Fintype.card_pos
    have hA_le : (A.card : ℝ) ≤ (Fintype.card (EncX p n) : ℝ) := by exact_mod_cast Finset.card_le_univ A
    rw [hI_eq, norm_mul, norm_inv, Complex.norm_natCast]
    calc (Fintype.card (EncX p n) : ℝ)⁻¹ * ‖∑ x ∈ A, J x‖
        ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ∑ x ∈ A, ‖J x‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ((A.card : ℝ) * ((p : ℝ) ^ n)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ x ∈ A, ‖J x‖ ≤ ∑ _x ∈ A, ((p : ℝ) ^ n)⁻¹ := Finset.sum_le_sum fun x _ => (hJ_lt x).le
            _ = (A.card : ℝ) * ((p : ℝ) ^ n)⁻¹ := by simp
      _ ≤ (Fintype.card (EncX p n) : ℝ)⁻¹ * ((Fintype.card (EncX p n) : ℝ) * ((p : ℝ) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le (by positivity)) (by positivity)
      _ = ((p : ℝ) ^ n)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul]
      _ ≤ (4 / Real.sqrt (p : ℝ)) ^ n + 2 / (p : ℝ) ^ n := by
          rw [show (2 : ℝ) / (p : ℝ) ^ n = 2 * ((p : ℝ) ^ n)⁻¹ from div_eq_mul_inv _ _]
          linarith [show (0 : ℝ) ≤ (4 / Real.sqrt (p : ℝ)) ^ n by positivity,
            show (0 : ℝ) ≤ ((p : ℝ) ^ n)⁻¹ by positivity]

end
end Conjectures.BenGreen.U4Lower
