import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIISuperBoxCore

/-!
# Type II `a`-Side Replacement (`convDeg1Weight` → `zStarModelNormWeight`) via Super-Boxes

Proves `typeII_aSide_replace_conv_by_zStarModel` by combining:
1. Exact squarefree bijection between `aIdealWeight N Y (m * d)` and lifted pairs `(β, γ)` with
   `β * γ = ofPair x y`, plus non-coprime and non-squarefree excision (`CubicTypeIILift`,
   `CubicTypeIISuperBoxCore`).
2. Partition of `V_c ⊆ fundDomainIoc D D` into 5 dyadic `vec3InfNorm` shells covering
   `[(1/4) * D^(1/3), 8 * D^(1/3)]`.
3. On each shell, super-box partition (`K_s = ⌈L^25⌉₊`) decoupling `1 ≤ (β * γ).a, (β * γ).b ≤ N`
   via `mul_coords_sub_le_of_mem_t2ShortBox3` and `card_collar_pairs_le`, and bounding each
   super-box by `CubicIdealComparisonBridgeTypeIISW.norm_typeII_sw_hb_regime` (`E = 100`) fed
   with `shell_superbox_discrepancy_le` + `short_box_conv_sub_zStarModel_discrepancy`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: `revVec` Inversion, 3D Box Cardinality, & Non-Primitive Excision -/

/-- Inverse of `revVec : CubicInt → Vec3Z`, mapping `(c, b, a)` back to `⟨a, b, c⟩`. -/
def revVecToCubic (a : Vec3Z) : CubicInt := ⟨a.2.2, a.2.1, a.1⟩

@[simp] lemma revVec_revVecToCubic (a : Vec3Z) : revVec (revVecToCubic a) = a := by
  rcases a with ⟨c, b, a'⟩; rfl

@[simp] lemma revVecToCubic_revVec (β : CubicInt) : revVecToCubic (revVec β) = β := by
  cases β; rfl

lemma revVec_injective : Function.Injective revVec :=
  Function.LeftInverse.injective revVecToCubic_revVec

lemma revVecToCubic_injective : Function.Injective revVecToCubic :=
  Function.LeftInverse.injective revVec_revVecToCubic

/-- Integer 3D box `[-B, B]^3 ⊆ Vec3Z`. -/
def vec3Box (B : ℕ) : Finset Vec3Z :=
  Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ))

lemma mem_vec3Box_iff {B : ℕ} {a : Vec3Z} :
    a ∈ vec3Box B ↔ vec3InfNorm a ≤ B := by
  rcases a with ⟨x, y, z⟩
  unfold vec3Box vec3InfNorm
  simp only [Finset.mem_product, Finset.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

lemma card_vec3Box (B : ℕ) : (vec3Box B).card = (2 * B + 1) ^ 3 := by
  unfold vec3Box
  rw [Finset.card_product, Finset.card_product, Int.card_Icc]
  have h : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [h]; ring

lemma sum_t2ShortBox3_partition {G h K : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (g : Vec3Z → ℝ) :
    ∑ idx ∈ t2ShortBoxIdx K, ∑ b ∈ t2ShortBox3 G h idx V, g b = ∑ b ∈ V, g b := by
  rw [← Finset.sum_biUnion (fun idx₁ h1 idx₂ h2 hne => t2ShortBox3_pairwiseDisjoint G h K hh V h1 h2 hne)]
  congr 1
  ext b
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨idx, _, hb⟩; exact t2ShortBox3_subset G h idx V hb
  · intro hb; exact ⟨t2ShortBoxIdxOf G h b, mem_t2ShortBox3_idxOf hh hcov hV_box hb⟩

/-- If `γ ≠ 0` is not primitive (`¬ isPrimitive3 (cubicToVec3 γ)`), then some prime `q`
    satisfies `q^2 ∣ γ.norm.natAbs` (in fact `q^3 ∣ γ.norm`). -/
lemma exists_prime_sq_dvd_norm_of_not_isPrimitive3 {γ : CubicInt} (hnp : ¬ isPrimitive3 (cubicToVec3 γ)) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ γ.norm.natAbs := by
  unfold isPrimitive3 cubicToVec3 at hnp
  set g : ℕ := Nat.gcd γ.a.natAbs (Nat.gcd γ.b.natAbs γ.c.natAbs)
  have hg_ne1 : g ≠ 1 := hnp
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg_ne1
  have hqa : (q : ℤ) ∣ γ.a := Int.natCast_dvd.mpr (dvd_trans hqg (Nat.gcd_dvd_left _ _))
  have hqb : (q : ℤ) ∣ γ.b := Int.natCast_dvd.mpr (dvd_trans hqg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hqc : (q : ℤ) ∣ γ.c := Int.natCast_dvd.mpr (dvd_trans hqg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  rcases hqa with ⟨a', ha'⟩
  rcases hqb with ⟨b', hb'⟩
  rcases hqc with ⟨c', hc'⟩
  have hnorm_dvd : ((q : ℤ) ^ 2) ∣ γ.norm := by
    refine ⟨(q : ℤ) * (a' ^ 3 + 2 * b' ^ 3 + 4 * c' ^ 3 - 6 * a' * b' * c'), ?_⟩
    unfold CubicInt.norm
    rw [ha', hb', hc']
    ring
  refine ⟨q, hq, ?_⟩
  have hcast : ((q ^ 2 : ℕ) : ℤ) ∣ γ.norm := by push_cast; exact hnorm_dvd
  exact Int.natCast_dvd.mp hcast

/-- Bounds the non-primitive discrepancy sum over `fundDomainIoc D D` via `card_fundDomainFinset_sq_prime_dvd_le`. -/
lemma sum_abs_not_isPrimitive3_le {D Mf C_sq : ℝ} {A0 : Finset CubicInt}
    (hD1 : 1 ≤ D) (hz2 : 2 ≤ zStar D) (hMf : 0 ≤ Mf)
    (hvanish : ∀ γ ∈ fundDomainIoc D D, ¬ zStarRoughPred D γ →
      convDeg1Weight A0 γ - zStarModelWeight A0 D γ = 0)
    (hf_bd : ∀ γ ∈ fundDomainIoc D D, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤ Mf)
    (hCsq : ∀ {X : ℝ} {L : ℕ}, 1 ≤ X → 1 ≤ L →
      (((fundDomainFinset X).filter (fun z =>
          ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ z.norm.natAbs)).card : ℝ) ≤ C_sq * X / (L : ℝ)) :
    ∑ γ ∈ (fundDomainIoc D D).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
      |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤
      Mf * (C_sq * (2 * D) / ((zStar D - 1 : ℕ) : ℝ)) := by
  set L_exc : ℕ := zStar D - 1
  have hLexc1 : 1 ≤ L_exc := by omega
  set S_np := ((fundDomainIoc D D).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ))).filter
      (fun γ => zStarRoughPred D γ)
  have hdrop : ∑ γ ∈ (fundDomainIoc D D).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| =
      ∑ γ ∈ S_np, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot => ?_
    have hnr : ¬ zStarRoughPred D γ := fun hr => hnot (Finset.mem_filter.mpr ⟨hγ, hr⟩)
    rw [hvanish γ (Finset.mem_filter.mp hγ).1 hnr, abs_zero]
  rw [hdrop]
  have hsub : S_np ⊆ (fundDomainFinset (2 * D)).filter (fun z =>
      ∃ q : ℕ, q.Prime ∧ L_exc < q ∧ q ^ 2 ∣ z.norm.natAbs) := by
    intro γ hγ
    have ⟨hγ1, hrough⟩ := Finset.mem_filter.mp hγ
    have ⟨hγ_ioc, hnp⟩ := Finset.mem_filter.mp hγ1
    have ⟨hdom, _, hhi⟩ := mem_fundDomainIoc_iff.mp hγ_ioc
    obtain ⟨q, hq, hq2⟩ := exists_prime_sq_dvd_norm_of_not_isPrimitive3 hnp
    have hq_ge : zStar D ≤ q := by
      by_contra hlt; push Not at hlt
      exact hrough q hq hlt (dvd_trans ⟨q, by ring⟩ hq2)
    exact Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hdom, by linarith⟩, ⟨q, hq, by omega, hq2⟩⟩
  calc ∑ γ ∈ S_np, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ|
      ≤ ∑ _γ ∈ S_np, Mf := Finset.sum_le_sum fun γ hγ =>
        hf_bd γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
    _ = (S_np.card : ℝ) * Mf := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = Mf * (S_np.card : ℝ) := mul_comm _ _
    _ ≤ Mf * (C_sq * (2 * D) / (L_exc : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (le_trans (by exact_mod_cast Finset.card_le_card hsub) (hCsq (by linarith) hLexc1)) hMf

/-! ## Section 2: Single Dyadic Shell Super-Box Decoupling & SW Bilinear Bound -/

set_option maxHeartbeats 800000 in
/-- Decouples the `[1, N]^2` coordinate box condition on a primitive dyadic shell `V_shell`
    into super-boxes `t2ShortBox3 G h_s idx_s V_shell`, bounding the boundary-collar discrepancy
    by `Mf * (2^⌊1/(2*τ)⌋₊ * 3^r) * (4 * N * (2 * W + 2))`. -/
lemma shell_collar_decouple_bound
    {N r U_lo P_hi B G K_s h_s : ℕ} {τ Mf : ℝ}
    (hN : 1 ≤ N) (hτ0 : 0 < τ) (hU : ((3 * N ^ 3 : ℕ) : ℝ) ^ (2 * τ) ≤ (U_lo : ℝ))
    (hh_s : 1 ≤ h_s) (hcov : 2 * G < K_s * h_s) (hMf : 0 ≤ Mf)
    (U_vec V_shell : Finset Vec3Z)
    (hU_box : ∀ a ∈ U_vec, vec3InfNorm a ≤ B)
    (hU_mem : ∀ a ∈ U_vec, (revVecToCubic a).norm.natAbs ∈ primeProdSet r U_lo P_hi)
    (hV_box : ∀ b ∈ V_shell, vec3InfNorm b ≤ G)
    (hV_dom : ∀ b ∈ V_shell, inFundDomain (vec3ToCubic b))
    (f_real : CubicInt → ℝ) (hf_bd : ∀ b ∈ V_shell, |f_real (vec3ToCubic b)| ≤ Mf) :
    let W : ℕ := 5 * B * h_s
    let c_s : ((ℕ × ℕ) × ℕ) → Vec3Z → ℝ := fun idx_s a =>
      let β := revVecToCubic a
      let γ_s := vec3ToCubic (t2ShortBoxCorner G h_s idx_s)
      if (1 + (W : ℤ) < (β * γ_s).a ∧ (β * γ_s).a < (N : ℤ) - (W : ℤ)) ∧
         (1 + (W : ℤ) < (β * γ_s).b ∧ (β * γ_s).b < (N : ℤ) - (W : ℤ)) then 1 else 0
    |(∑ a ∈ U_vec, ∑ b ∈ V_shell.filter (fun b => dot3 a b = 0),
        let β := revVecToCubic a
        let γ := vec3ToCubic b
        (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
          f_real γ) -
     (∑ idx_s ∈ t2ShortBoxIdx K_s, ∑ a ∈ U_vec, c_s idx_s a *
        ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
          f_real (vec3ToCubic b))| ≤
      Mf * ((2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ * (3 : ℝ) ^ r) * (4 * (N : ℝ) * (2 * (W : ℝ) + 2)) := by
  intro W c_s
  set boxInd : Vec3Z → Vec3Z → ℝ := fun a b =>
    let β := revVecToCubic a
    let γ := vec3ToCubic b
    if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then 1 else 0
  -- Rewrite LHS sum by partitioning `V_shell` over `idx_s ∈ t2ShortBoxIdx K_s`.
  have hLHS_part :
      (∑ a ∈ U_vec, ∑ b ∈ V_shell.filter (fun b => dot3 a b = 0), boxInd a b * f_real (vec3ToCubic b)) =
      ∑ idx_s ∈ t2ShortBoxIdx K_s, ∑ a ∈ U_vec,
        ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
          boxInd a b * f_real (vec3ToCubic b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hV' : ∀ b ∈ V_shell.filter (fun b => dot3 a b = 0), vec3InfNorm b ≤ G := fun b hb =>
      hV_box b (Finset.mem_filter.mp hb).1
    rw [← sum_t2ShortBox3_partition hh_s hcov hV' (fun b => boxInd a b * f_real (vec3ToCubic b))]
    refine Finset.sum_congr rfl fun idx_s _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; unfold t2ShortBox3; simp only [Finset.mem_filter]; tauto
  rw [hLHS_part, ← Finset.sum_sub_distrib]
  have hdiff_eq :
      (∑ idx_s ∈ t2ShortBoxIdx K_s,
        ((∑ a ∈ U_vec, ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
            boxInd a b * f_real (vec3ToCubic b)) -
         (∑ a ∈ U_vec, c_s idx_s a *
            ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
              f_real (vec3ToCubic b)))) =
      ∑ a ∈ U_vec, ∑ idx_s ∈ t2ShortBoxIdx K_s,
        ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
          (boxInd a b - c_s idx_s a) * f_real (vec3ToCubic b) := by
    have h1 : ∀ idx_s ∈ t2ShortBoxIdx K_s,
        (∑ a ∈ U_vec, ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
            boxInd a b * f_real (vec3ToCubic b)) -
        (∑ a ∈ U_vec, c_s idx_s a *
            ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
              f_real (vec3ToCubic b)) =
        ∑ a ∈ U_vec, ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
          (boxInd a b - c_s idx_s a) * f_real (vec3ToCubic b) := fun idx_s _ => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hdiff_eq]
  -- Define the collar pair set `CollarPairs ⊆ U_c ×ˢ V_c`.
  set U_c : Finset CubicInt := U_vec.image revVecToCubic
  set V_c : Finset CubicInt := V_shell.image vec3ToCubic
  set CollarXY := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ =>
    p.1 ≤ 1 + 2 * W ∨ N ≤ p.1 + 2 * W ∨ p.2 ≤ 1 + 2 * W ∨ N ≤ p.2 + 2 * W)
  set BadPairs := (U_c ×ˢ V_c).filter (fun p => ∃ xy ∈ CollarXY, p.1 * p.2 = ofPair xy.1 xy.2)
  -- For every `(a, idx_s, b)`, `|boxInd a b - c_s idx_s a|` is `0` unless `(revVecToCubic a, vec3ToCubic b) ∈ BadPairs`,
  -- in which case it is `≤ 1`!
  have hpt : ∀ a ∈ U_vec, ∀ idx_s ∈ t2ShortBoxIdx K_s,
      ∀ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
      |(boxInd a b - c_s idx_s a) * f_real (vec3ToCubic b)| ≤
        if (revVecToCubic a, vec3ToCubic b) ∈ BadPairs then Mf else 0 := by
    intro a ha idx_s _ b hb
    have ⟨hb_box, hdot⟩ := Finset.mem_filter.mp hb
    have hb_V : b ∈ V_shell := t2ShortBox3_subset G h_s idx_s V_shell hb_box
    set β := revVecToCubic a
    set γ := vec3ToCubic b
    set γ_s := vec3ToCubic (t2ShortBoxCorner G h_s idx_s)
    have hβ_box : vec3InfNorm (revVec β) ≤ B := by rw [revVec_revVecToCubic]; exact hU_box a ha
    have ⟨hdiff_a, hdiff_b⟩ := mul_coords_sub_le_of_mem_t2ShortBox3 hβ_box hb_box
    have hWcast : 5 * (B : ℤ) * (h_s : ℤ) = (W : ℤ) := by dsimp only [W]; push_cast; ring
    rw [hWcast] at hdiff_a hdiff_b
    have hda_lo : (β * γ_s).a - (W : ℤ) ≤ (β * γ).a := by linarith [(abs_le.mp hdiff_a).1]
    have hda_hi : (β * γ).a ≤ (β * γ_s).a + (W : ℤ) := by linarith [(abs_le.mp hdiff_a).2]
    have hdb_lo : (β * γ_s).b - (W : ℤ) ≤ (β * γ).b := by linarith [(abs_le.mp hdiff_b).1]
    have hdb_hi : (β * γ).b ≤ (β * γ_s).b + (W : ℤ) := by linarith [(abs_le.mp hdiff_b).2]
    by_cases hc : (1 + (W : ℤ) < (β * γ_s).a ∧ (β * γ_s).a < (N : ℤ) - (W : ℤ)) ∧
        (1 + (W : ℤ) < (β * γ_s).b ∧ (β * γ_s).b < (N : ℤ) - (W : ℤ))
    · have hbox1 : 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) :=
        ⟨by linarith, by linarith, by linarith, by linarith⟩
      have heq0 : boxInd a b - c_s idx_s a = 0 := by
        dsimp only [boxInd, c_s]; simp only [β, γ, γ_s, hc, hbox1, and_self, ↓reduceIte, sub_self]
      rw [heq0, zero_mul, abs_zero]; split_ifs <;> linarith
    · have hc0 : c_s idx_s a = 0 := by dsimp only [c_s]; rw [if_neg hc]
      by_cases hbox1 : 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ)
      · have hmem_bad : (β, γ) ∈ BadPairs := by
          set x : ℕ := (β * γ).a.toNat
          set y : ℕ := (β * γ).b.toNat
          have hx_cast : (x : ℤ) = (β * γ).a := Int.toNat_of_nonneg (by linarith)
          have hy_cast : (y : ℤ) = (β * γ).b := Int.toNat_of_nonneg (by linarith)
          have hxI : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hyI : y ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hcol : x ≤ 1 + 2 * W ∨ N ≤ x + 2 * W ∨ y ≤ 1 + 2 * W ∨ N ≤ y + 2 * W := by
            by_contra hnot; push Not at hnot
            apply hc
            omega
          have hmul_c : (β * γ).c = 0 := by
            have := dot3_revVec_cubicToVec3_eq_c β γ
            rw [revVec_revVecToCubic, cubicToVec3_vec3ToCubic] at this
            linarith
          have hofPair : β * γ = ofPair x y := CubicInt.ext hx_cast.symm hy_cast.symm hmul_c
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb_V, rfl⟩⟩,
            ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxI, hyI⟩, hcol⟩, hofPair⟩⟩
        rw [if_pos hmem_bad, hc0, sub_zero]
        have hbi : boxInd a b = 1 := by dsimp only [boxInd]; rw [if_pos hbox1]
        rw [hbi, one_mul]
        exact hf_bd b hb_V
      · have hbi : boxInd a b = 0 := by dsimp only [boxInd]; rw [if_neg hbox1]
        rw [hbi, hc0, sub_self, zero_mul, abs_zero]; split_ifs <;> linarith
  -- Sum `hpt` over `b`, `idx_s`, `a`, collapsing `idx_s` back to `V_shell`!
  have hsum_le :
      |∑ a ∈ U_vec, ∑ idx_s ∈ t2ShortBoxIdx K_s,
          ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
            (boxInd a b - c_s idx_s a) * f_real (vec3ToCubic b)| ≤
      Mf * (BadPairs.card : ℝ) := by
    calc |∑ a ∈ U_vec, ∑ idx_s ∈ t2ShortBoxIdx K_s,
            ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
              (boxInd a b - c_s idx_s a) * f_real (vec3ToCubic b)|
        ≤ ∑ a ∈ U_vec, ∑ idx_s ∈ t2ShortBoxIdx K_s,
            ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
              |(boxInd a b - c_s idx_s a) * f_real (vec3ToCubic b)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun idx_s _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a ∈ U_vec, ∑ idx_s ∈ t2ShortBoxIdx K_s,
            ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
              (if (revVecToCubic a, vec3ToCubic b) ∈ BadPairs then Mf else 0) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun idx_s hidx =>
            Finset.sum_le_sum fun b hb => hpt a ha idx_s hidx b hb
      _ ≤ ∑ a ∈ U_vec, ∑ idx_s ∈ t2ShortBoxIdx K_s,
            ∑ b ∈ t2ShortBox3 G h_s idx_s V_shell,
              (if (revVecToCubic a, vec3ToCubic b) ∈ BadPairs then Mf else 0) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun idx_s _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by split_ifs <;> linarith
      _ = ∑ a ∈ U_vec, ∑ b ∈ V_shell, (if (revVecToCubic a, vec3ToCubic b) ∈ BadPairs then Mf else 0) :=
          Finset.sum_congr rfl fun a _ => sum_t2ShortBox3_partition hh_s hcov hV_box _
      _ = ∑ β ∈ U_c, ∑ γ ∈ V_c, (if (β, γ) ∈ BadPairs then Mf else 0) := by
          rw [Finset.sum_image (fun _ _ _ _ h => revVecToCubic_injective h)]
          refine Finset.sum_congr rfl fun a _ =>
            (Finset.sum_image (f := fun γ => if (revVecToCubic a, γ) ∈ BadPairs then Mf else 0)
              (fun _ _ _ _ h => (Function.LeftInverse.injective cubicToVec3_vec3ToCubic) h)).symm
      _ = ∑ p ∈ U_c ×ˢ V_c, (if p ∈ BadPairs then Mf else 0) :=
          (Finset.sum_product U_c V_c (fun p => if p ∈ BadPairs then Mf else 0)).symm
      _ = ∑ _p ∈ BadPairs, Mf := by
          rw [← Finset.sum_filter]
          have hfeq : (U_c ×ˢ V_c).filter (fun p => p ∈ BadPairs) = BadPairs := by
            ext p; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨Finset.filter_subset _ _ h, h⟩⟩
          rw [hfeq]
      _ = Mf * (BadPairs.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound `BadPairs.card` using `card_lifted_pairs_ofPair_le` + `card_collar_pairs_le`.
  have hUc_mem : ∀ β ∈ U_c, β.norm.natAbs ∈ primeProdSet r U_lo P_hi := by
    intro β hβ; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hβ; exact hU_mem a ha
  have hVc_dom : ∀ γ ∈ V_c, inFundDomain γ := by
    intro γ hγ; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hγ; exact hV_dom b hb
  have hBad_card : (BadPairs.card : ℝ) ≤
      ((2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ * (3 : ℝ) ^ r) * (4 * (N : ℝ) * (2 * (W : ℝ) + 2)) := by
    have hsub_biU : BadPairs ⊆ CollarXY.biUnion (fun xy => (U_c ×ˢ V_c).filter (fun p => p.1 * p.2 = ofPair xy.1 xy.2)) := by
      intro p hp
      obtain ⟨hpU, xy, hxy, hmul⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨xy, hxy, Finset.mem_filter.mpr ⟨hpU, hmul⟩⟩
    have hnat : BadPairs.card ≤ (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) * CollarXY.card := by
      calc BadPairs.card
          ≤ ∑ xy ∈ CollarXY, ((U_c ×ˢ V_c).filter (fun p => p.1 * p.2 = ofPair xy.1 xy.2)).card :=
            le_trans (Finset.card_le_card hsub_biU) Finset.card_biUnion_le
        _ ≤ ∑ _xy ∈ CollarXY, (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) := Finset.sum_le_sum fun xy hxy => by
            have hxy_box := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
            have hx := Finset.mem_Icc.mp hxy_box.1
            have hy := Finset.mem_Icc.mp hxy_box.2
            exact card_lifted_pairs_ofPair_le hN hτ0 hU hUc_mem hVc_dom hx.1 hx.2 hy.1 hy.2
        _ = (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) * CollarXY.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcol_bd := card_collar_pairs_le N (2 * W)
    have hcast_col : (4 * (N : ℝ) * (((2 * W : ℕ) : ℝ) + 2)) = 4 * (N : ℝ) * (2 * (W : ℝ) + 2) := by
      push_cast; ring
    rw [hcast_col] at hcol_bd
    have hR : (BadPairs.card : ℝ) ≤ ((2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ * (3 : ℝ) ^ r) * (CollarXY.card : ℝ) := by
      exact_mod_cast hnat
    exact le_trans hR (mul_le_mul_of_nonneg_left hcol_bd (by positivity))
  have hmul_fin := mul_le_mul_of_nonneg_left hBad_card hMf
  linarith [hsum_le, hmul_fin]

/-- Applies `norm_typeII_sw_hb_regime` across all `K_s^3` super-boxes of a primitive dyadic shell. -/
lemma shell_superboxes_sw_bound
    {N_sw B G G0 K_s h_s E : ℕ} {D_r Mf E_box E_np : ℝ} {A0 : Finset CubicInt}
    (hNsw : 1 ≤ N_sw) (hB : 1 ≤ B) (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G)
    (hMf : 0 ≤ Mf) (include_lo : Bool)
    (U_vec V_shell : Finset Vec3Z)
    (hU_box : ∀ a ∈ U_vec, vec3InfNorm a ≤ B)
    (hV_def : V_shell = ((fundDomainIoc D_r D_r).filter (fun γ =>
        isPrimitive3 (cubicToVec3 γ) ∧
        (if include_lo then G0 ≤ vec3InfNorm (cubicToVec3 γ) else G0 < vec3InfNorm (cubicToVec3 γ)) ∧
        vec3InfNorm (cubicToVec3 γ) ≤ G)).image cubicToVec3)
    (hf_bd : ∀ γ ∈ fundDomainIoc D_r D_r, |convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ| ≤ Mf)
    (h_np_bd : ∑ γ ∈ (fundDomainIoc D_r D_r).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        |convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ| ≤ E_np)
    (h_box_bd : ∀ (M : ℕ), 1 ≤ M → M ≤ ⌈(Real.log (N_sw : ℝ) + 1) ^ swTypeIIExpQ E⌉₊ →
        ∀ (r1 r2 r3 : ℕ), r1 < M → r2 < M → r3 < M →
        ∀ (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ),
          |∑ γ ∈ (fundDomainIoc D_r D_r).filter (fun γ =>
              inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧
              cubicCongr M γ ⟨(r1 : ℤ), (r2 : ℤ), (r3 : ℤ)⟩),
            (convDeg1Weight A0 γ - zStarModelWeight A0 D_r γ)| ≤ E_box)
    (hE_disc : 2 * E_box + E_np ≤ (G : ℝ) ^ 3 / (Real.log (N_sw : ℝ) + 1) ^ swTypeIIExpD E)
    (hsw_inst : ∀ (V : Finset Vec3Z) (c f : Vec3Z → ℂ),
        (∀ b ∈ V, isPrimitive3 b) → (∀ b ∈ V, vec3InfNorm b ≤ G) → (∀ b ∈ V, G0 ≤ vec3InfNorm b) →
        (∀ b ∈ V, ‖f b‖ ≤ Mf) →
        let L_sw : ℝ := Real.log (N_sw : ℝ) + 1
        let K : ℕ := ⌈L_sw ^ swTypeIIExpK E⌉₊
        let Q0 : ℕ := ⌈L_sw ^ swTypeIIExpQ E⌉₊
        let h : ℕ := 2 * G / K + 1
        let DeltaBox : ℝ := (G : ℝ) ^ 3 / L_sw ^ swTypeIIExpD E
        (∀ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖ ≤ DeltaBox) →
        (∀ idx ∈ t2ShortBoxIdx K,
          ∀ d ∈ Finset.Icc 2 Q0,
          ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
            ‖∑ b ∈ (t2ShortBox3 G h idx V).filter (fun b =>
                (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧ (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧ (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤
              DeltaBox) →
        ‖∑ a ∈ U_vec, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ≤
          (1 / L_sw ^ E) *
            (Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖c a‖ ^ 2) *
               Real.sqrt (∑ b ∈ V, ‖f b‖ ^ 2) +
             (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖c a‖ ^ 2) *
               (G : ℝ) ^ ((3 : ℝ) / 2)))
    (c_s : ((ℕ × ℕ) × ℕ) → Vec3Z → ℝ)
    (hc_bd : ∀ idx_s ∈ t2ShortBoxIdx K_s, ∀ a ∈ U_vec, |c_s idx_s a| ≤ 1) :
    let L_sw : ℝ := Real.log (N_sw : ℝ) + 1
    |∑ idx_s ∈ t2ShortBoxIdx K_s, ∑ a ∈ U_vec, c_s idx_s a *
        ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
          (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b))| ≤
      ((K_s : ℝ) ^ 3 / L_sw ^ E) * (60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2) := by
  intro L_sw
  set fC : Vec3Z → ℂ := fun b =>
    ((convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b) : ℝ) : ℂ)
  have hLsw_ge1 : 1 ≤ L_sw := by
    dsimp only [L_sw]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N_sw : ℝ) by exact_mod_cast hNsw)]
  have hLsw_pos : 0 < L_sw := by linarith
  have hQ0_ge1 : 1 ≤ ⌈L_sw ^ swTypeIIExpQ E⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hceil := Nat.le_ceil (L_sw ^ swTypeIIExpQ E)
      rw [h0, Nat.cast_zero] at hceil
      have h1 : (1 : ℝ) ≤ L_sw ^ swTypeIIExpQ E := one_le_pow₀ hLsw_ge1
      linarith)
  have hV_props : ∀ b ∈ V_shell, isPrimitive3 b ∧ G0 ≤ vec3InfNorm b ∧ vec3InfNorm b ≤ G ∧
      vec3ToCubic b ∈ fundDomainIoc D_r D_r := by
    intro b hb
    rw [hV_def] at hb
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
    have ⟨hγ_ioc, hprim, hlo, hhi⟩ := Finset.mem_filter.mp hγ
    refine ⟨hprim, ?_, hhi, by rw [vec3ToCubic_cubicToVec3]; exact hγ_ioc⟩
    cases include_lo
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlo; omega
    · simpa only [↓reduceIte] using hlo
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (le_trans hG0 hG0_le)
  have hU_card : (U_vec.card : ℝ) ≤ (3 * (B : ℝ)) ^ 3 := by
    have hsub : U_vec ⊆ vec3Box B := fun a ha => mem_vec3Box_iff.mpr (hU_box a ha)
    have hnat : U_vec.card ≤ (2 * B + 1) ^ 3 := le_trans (Finset.card_le_card hsub) (le_of_eq (card_vec3Box B))
    have h1 : (U_vec.card : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hnat
    have h2 : ((2 * B + 1 : ℕ) : ℝ) ≤ 3 * (B : ℝ) := by
      push_cast
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith
    exact le_trans h1 (pow_le_pow_left₀ (by positivity) h2 3)
  have hV_card : ∀ idx_s, ((t2ShortBox3 G h_s idx_s V_shell).card : ℝ) ≤ (3 * (G : ℝ)) ^ 3 := fun idx_s => by
    have hsub : t2ShortBox3 G h_s idx_s V_shell ⊆ vec3Box G := fun b hb =>
      mem_vec3Box_iff.mpr (hV_props b (t2ShortBox3_subset G h_s idx_s V_shell hb)).2.2.1
    have hnat : (t2ShortBox3 G h_s idx_s V_shell).card ≤ (2 * G + 1) ^ 3 :=
      le_trans (Finset.card_le_card hsub) (le_of_eq (card_vec3Box G))
    have h1 : ((t2ShortBox3 G h_s idx_s V_shell).card : ℝ) ≤ ((2 * G + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hnat
    have h2 : ((2 * G + 1 : ℕ) : ℝ) ≤ 3 * (G : ℝ) := by
      push_cast
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (le_trans hG0 hG0_le)
      linarith
    exact le_trans h1 (pow_le_pow_left₀ (by positivity) h2 3)
  have hper_box : ∀ idx_s ∈ t2ShortBoxIdx K_s,
      |∑ a ∈ U_vec, c_s idx_s a *
          ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
            (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b))| ≤
        (1 / L_sw ^ E) * (60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2) := by
    intro idx_s hidx_s
    set V_s := t2ShortBox3 G h_s idx_s V_shell
    set cC : Vec3Z → ℂ := fun a => ((c_s idx_s a : ℝ) : ℂ)
    have heq_norm :
        |∑ a ∈ U_vec, c_s idx_s a *
            ∑ b ∈ V_s.filter (fun b => dot3 a b = 0),
              (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b))| =
        ‖∑ a ∈ U_vec, cC a * ∑ b ∈ V_s.filter (fun b => dot3 a b = 0), fC b‖ := by
      have hcast : ((∑ a ∈ U_vec, c_s idx_s a *
            ∑ b ∈ V_s.filter (fun b => dot3 a b = 0),
              (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b)) : ℝ) : ℂ) =
          ∑ a ∈ U_vec, cC a * ∑ b ∈ V_s.filter (fun b => dot3 a b = 0), fC b := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [heq_norm]
    have hsw := hsw_inst V_s cC fC
      (fun b hb => (hV_props b (t2ShortBox3_subset G h_s idx_s V_shell hb)).1)
      (fun b hb => (hV_props b (t2ShortBox3_subset G h_s idx_s V_shell hb)).2.2.1)
      (fun b hb => (hV_props b (t2ShortBox3_subset G h_s idx_s V_shell hb)).2.1)
      (fun b hb => by
        dsimp only [fC]; rw [Complex.norm_real, Real.norm_eq_abs]
        exact hf_bd _ (hV_props b (t2ShortBox3_subset G h_s idx_s V_shell hb)).2.2.2)
      (fun idx _ => by
        have h1 := shell_superbox_discrepancy_le (D := 0) (G0 := G0) (G := G)
          (h := 2 * G / ⌈L_sw ^ swTypeIIExpK E⌉₊ + 1) (h_s := h_s) (M := 1) hG0_le le_rfl 0 0 0
          zero_lt_one zero_lt_one zero_lt_one idx_s idx include_lo V_shell hV_def
          (h_box_bd 1 le_rfl hQ0_ge1 0 0 0 zero_lt_one zero_lt_one zero_lt_one) h_np_bd
        have hfilt : (t2ShortBox3 G (2 * G / ⌈L_sw ^ swTypeIIExpK E⌉₊ + 1) idx V_s).filter (fun b =>
            ((1 : ℕ) : ℤ) ∣ (b.1 - ((0 : ℕ) : ℤ)) ∧ ((1 : ℕ) : ℤ) ∣ (b.2.1 - ((0 : ℕ) : ℤ)) ∧
            ((1 : ℕ) : ℤ) ∣ (b.2.2 - ((0 : ℕ) : ℤ))) =
            t2ShortBox3 G (2 * G / ⌈L_sw ^ swTypeIIExpK E⌉₊ + 1) idx V_s := by
          ext b; simp
        dsimp only at h1
        dsimp only [V_s] at hfilt ⊢
        rw [hfilt] at h1
        exact le_trans h1 hE_disc)
      (fun idx _ d hd r1 hr1 r2 hr2 r3 hr3 => by
        have ⟨hd2, hdQ⟩ := Finset.mem_Icc.mp hd
        have h1 := shell_superbox_discrepancy_le (D := 0) (G0 := G0) (G := G)
          (h := 2 * G / ⌈L_sw ^ swTypeIIExpK E⌉₊ + 1) (h_s := h_s) (M := d) hG0_le (by omega) r1 r2 r3
          (Finset.mem_range.mp hr1) (Finset.mem_range.mp hr2) (Finset.mem_range.mp hr3)
          idx_s idx include_lo V_shell hV_def
          (h_box_bd d (by omega) hdQ r1 r2 r3
            (Finset.mem_range.mp hr1) (Finset.mem_range.mp hr2) (Finset.mem_range.mp hr3))
          h_np_bd
        exact le_trans h1 hE_disc)
    have hsum_c : Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) ≤ 6 * (B : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : ∑ a ∈ U_vec, ‖cC a‖ ^ 2 ≤ (3 * (B : ℝ)) ^ 3 := by
        calc ∑ a ∈ U_vec, ‖cC a‖ ^ 2
            ≤ ∑ _a ∈ U_vec, (1 : ℝ) := Finset.sum_le_sum fun a ha => by
              dsimp only [cC]; rw [Complex.norm_real, Real.norm_eq_abs]
              have := hc_bd idx_s hidx_s a ha; nlinarith [abs_nonneg (c_s idx_s a)]
          _ = (U_vec.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (3 * (B : ℝ)) ^ 3 := hU_card
      have hsq2 : (3 * (B : ℝ)) ^ 3 ≤ (6 * (B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        have h2 : (6 * (B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 36 * (B : ℝ) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hBpos.le]
          norm_num
        rw [h2]; nlinarith [pow_nonneg hBpos.le 3]
      calc Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2)
          ≤ Real.sqrt ((3 * (B : ℝ)) ^ 3) := Real.sqrt_le_sqrt hsq
        _ ≤ Real.sqrt ((6 * (B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) := Real.sqrt_le_sqrt hsq2
        _ = 6 * (B : ℝ) ^ ((3 : ℝ) / 2) := Real.sqrt_sq (by positivity)
    have hsum_f : Real.sqrt (∑ b ∈ V_s, ‖fC b‖ ^ 2) ≤ 6 * Mf * (G : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : ∑ b ∈ V_s, ‖fC b‖ ^ 2 ≤ Mf ^ 2 * (3 * (G : ℝ)) ^ 3 := by
        calc ∑ b ∈ V_s, ‖fC b‖ ^ 2
            ≤ ∑ _b ∈ V_s, Mf ^ 2 := Finset.sum_le_sum fun b hb => by
              dsimp only [fC]; rw [Complex.norm_real, Real.norm_eq_abs]
              have := hf_bd _ (hV_props b (t2ShortBox3_subset G h_s idx_s V_shell hb)).2.2.2
              nlinarith [abs_nonneg (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b))]
          _ = (V_s.card : ℝ) * Mf ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = Mf ^ 2 * (V_s.card : ℝ) := mul_comm _ _
          _ ≤ Mf ^ 2 * (3 * (G : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left (hV_card idx_s) (sq_nonneg Mf)
      have hsq2 : Mf ^ 2 * (3 * (G : ℝ)) ^ 3 ≤ (6 * Mf * (G : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        have h2 : (6 * Mf * (G : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 36 * Mf ^ 2 * (G : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((G : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hGpos.le]
          norm_num
        rw [h2]; nlinarith [mul_nonneg (sq_nonneg Mf) (pow_nonneg hGpos.le 3)]
      calc Real.sqrt (∑ b ∈ V_s, ‖fC b‖ ^ 2)
          ≤ Real.sqrt (Mf ^ 2 * (3 * (G : ℝ)) ^ 3) := Real.sqrt_le_sqrt hsq
        _ ≤ Real.sqrt ((6 * Mf * (G : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) := Real.sqrt_le_sqrt hsq2
        _ = 6 * Mf * (G : ℝ) ^ ((3 : ℝ) / 2) := Real.sqrt_sq (by positivity)
    have hBG_eq : Real.sqrt ((B : ℝ) * (G : ℝ)) * (B : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ ((3 : ℝ) / 2) =
        ((B : ℝ) * (G : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hBpos.le hGpos.le]
      calc (B : ℝ) ^ ((1 : ℝ) / 2) * (G : ℝ) ^ ((1 : ℝ) / 2) * (B : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ ((3 : ℝ) / 2)
          = ((B : ℝ) ^ ((1 : ℝ) / 2) * (B : ℝ) ^ ((3 : ℝ) / 2)) *
            ((G : ℝ) ^ ((1 : ℝ) / 2) * (G : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ = (B : ℝ) ^ (2 : ℝ) * (G : ℝ) ^ (2 : ℝ) := by
            rw [← Real.rpow_add hBpos, ← Real.rpow_add hGpos]; norm_num
        _ = ((B : ℝ) * (G : ℝ)) ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring
    have hinner :
        Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) * Real.sqrt (∑ b ∈ V_s, ‖fC b‖ ^ 2) +
        (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) * (G : ℝ) ^ ((3 : ℝ) / 2) ≤
        60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2 := by
      have ht1 : Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) *
            Real.sqrt (∑ b ∈ V_s, ‖fC b‖ ^ 2) ≤
          36 * Mf * ((B : ℝ) * (G : ℝ)) ^ 2 := by
        calc Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) *
              Real.sqrt (∑ b ∈ V_s, ‖fC b‖ ^ 2)
            ≤ Real.sqrt ((B : ℝ) * (G : ℝ)) * (6 * (B : ℝ) ^ ((3 : ℝ) / 2)) *
              (6 * Mf * (G : ℝ) ^ ((3 : ℝ) / 2)) := by
              have h1 := mul_le_mul_of_nonneg_left hsum_c (Real.sqrt_nonneg ((B : ℝ) * (G : ℝ)))
              exact mul_le_mul h1 hsum_f (Real.sqrt_nonneg _) (by positivity)
          _ = 36 * Mf * (Real.sqrt ((B : ℝ) * (G : ℝ)) * (B : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ ((3 : ℝ) / 2)) := by ring
          _ = 36 * Mf * ((B : ℝ) * (G : ℝ)) ^ 2 := by rw [hBG_eq]
      have ht2 : (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) *
            (G : ℝ) ^ ((3 : ℝ) / 2) ≤
          6 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2 := by
        calc (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) * Real.sqrt (∑ a ∈ U_vec, ‖cC a‖ ^ 2) *
              (G : ℝ) ^ ((3 : ℝ) / 2)
            ≤ (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) * (6 * (B : ℝ) ^ ((3 : ℝ) / 2)) *
              (G : ℝ) ^ ((3 : ℝ) / 2) := by
              have h1 := mul_le_mul_of_nonneg_left hsum_c (show 0 ≤ (Mf + 1) * Real.sqrt ((B : ℝ) * (G : ℝ)) by positivity)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 6 * (Mf + 1) * (Real.sqrt ((B : ℝ) * (G : ℝ)) * (B : ℝ) ^ ((3 : ℝ) / 2) * (G : ℝ) ^ ((3 : ℝ) / 2)) := by ring
          _ = 6 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2 := by rw [hBG_eq]
      nlinarith [sq_nonneg ((B : ℝ) * (G : ℝ))]
    exact le_trans hsw (mul_le_mul_of_nonneg_left hinner (by positivity))
  calc |∑ idx_s ∈ t2ShortBoxIdx K_s, _|
      ≤ ∑ idx_s ∈ t2ShortBoxIdx K_s, |∑ a ∈ U_vec, c_s idx_s a *
          ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
            (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D_r (vec3ToCubic b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx_s ∈ t2ShortBoxIdx K_s, ((1 / L_sw ^ E) * (60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hper_box
    _ = ((t2ShortBoxIdx K_s).card : ℝ) * ((1 / L_sw ^ E) * (60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((K_s : ℝ) ^ 3 / L_sw ^ E) * (60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2) := by
        rw [card_t2ShortBoxIdx]; push_cast; ring

/-! ## Section 3: `a`-Side Integer-to-Lifted Bijection & Non-Squarefree / Non-Coprime Excision -/

set_option maxHeartbeats 1200000 in
/-- Reduces the integer `aIdealWeight` difference sum to the primitive lifted bilinear sum over
    `U_vec × V_c`, excising non-squarefree coprime pairs and non-coprime rough pairs. -/
lemma aSide_int_sub_lifted_bound
    {N r U_lo P_hi Y B_tot : ℕ} {τ D Mf : ℝ} {S_prev : Finset ℕ}
    (hN : 1 ≤ N) (hτ0 : 0 < τ) (hDpos : 0 < D) (hMf : 0 ≤ Mf)
    (hUlo : ((3 * N ^ 3 : ℕ) : ℝ) ^ (2 * τ) ≤ (U_lo : ℝ))
    (hzst_gt_Y : Y + 1 ≤ zStar D) (hzst_le_U : zStar D ≤ U_lo) (hzst_ge6 : 6 ≤ zStar D)
    (hB_tot : 6 * (N : ℝ) / D ^ ((1 : ℝ) / 3) ≤ (B_tot : ℝ))
    (hS_prev : ∀ u ∈ S_prev, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
      (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧
      (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)))
    (A0 : Finset CubicInt)
    (hA0_eq : A0 = (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev))
    (hvanish : ∀ γ ∈ fundDomainIoc D D, ¬ zStarRoughPred D γ →
      convDeg1Weight A0 γ - zStarModelWeight A0 D γ = 0)
    (hf_γ_bd : ∀ γ ∈ fundDomainIoc D D, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤ Mf)
    (hf_d_bd : ∀ d : ℕ, D < (d : ℝ) →
      |(if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0) -
        zStarModelNormWeight A0 D d| ≤ Mf) :
    let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let M_sub := (primeProdSet r U_lo P_hi).filter (fun m : ℕ => (m : ℝ) ≤ X / D)
    let U_vec := (vec3Box B_tot).filter (fun a => isPrimitive3 a ∧ (revVecToCubic a).norm.natAbs ∈ M_sub)
    let V_c := (fundDomainIoc D D).filter (fun γ => isPrimitive3 (cubicToVec3 γ))
    let f_int : ℕ → ℝ := fun d =>
      (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0) - zStarModelNormWeight A0 D d
    let C_mult : ℝ := (2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ * (3 : ℝ) ^ r
    let L_exc : ℕ := zStar D - 1
    |(∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        aIdealWeight N Y (m * d) * f_int d) -
     (∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
        let β := revVecToCubic a
        (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ))| ≤
      2 * Mf * C_mult *
        (12 * (N : ℝ) ^ 2 / (L_exc : ℝ) + 72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
          3 * (Nat.sqrt (3 * N ^ 3) : ℝ) + (N : ℝ) ^ 2 / (L_exc : ℝ)) := by
  intro X M_sub U_vec V_c f_int C_mult L_exc
  have hX1 : 1 ≤ X := by
    dsimp only [X]; exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have := one_le_pow₀ hN (n := 3); omega)
  have hLexc5 : 5 ≤ L_exc := by omega
  have hLexc1 : 1 ≤ L_exc := by omega
  set BadCop := (coprimeBox N).filter (fun p => ∃ q : ℕ, q.Prime ∧ L_exc < q ∧ q ^ 2 ∣ p.1 ^ 3 + 2 * p.2 ^ 3)
  set BadNonCop := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ =>
    ¬ Nat.Coprime p.1 p.2 ∧ ∀ q : ℕ, q.Prime → q ≤ L_exc → ¬ q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)
  set boxCond : CubicInt → CubicInt → Prop := fun β γ =>
    1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ)
  set LiftAll := (U_vec ×ˢ V_c).filter (fun p => dot3 p.1 (cubicToVec3 p.2) = 0 ∧
    boxCond (revVecToCubic p.1) p.2 ∧ zStarRoughPred D p.2)
  set LiftGood := LiftAll.filter (fun p =>
    Nat.Coprime (revVecToCubic p.1 * p.2).a.toNat (revVecToCubic p.1 * p.2).b.toNat ∧
    Squarefree ((revVecToCubic p.1).norm.natAbs * p.2.norm.natAbs))
  -- Rewrite the lifted sum as `∑ p ∈ LiftAll, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)`.
  have hLift_rew :
      (∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
        (if boxCond (revVecToCubic a) γ then (1 : ℝ) else 0) *
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) =
      ∑ p ∈ LiftAll, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2) := by
    have h1 : ∀ a ∈ U_vec,
        (∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
          (if boxCond (revVecToCubic a) γ then (1 : ℝ) else 0) *
            (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) =
        ∑ γ ∈ V_c, if dot3 a (cubicToVec3 γ) = 0 ∧ boxCond (revVecToCubic a) γ ∧ zStarRoughPred D γ then
            convDeg1Weight A0 γ - zStarModelWeight A0 D γ else 0 := fun a _ => by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      by_cases hdot : dot3 a (cubicToVec3 γ) = 0
      · by_cases hbox : boxCond (revVecToCubic a) γ
        · by_cases hr : zStarRoughPred D γ
          · simp [hdot, hbox, hr]
          · simp only [hdot, hbox, hr, and_false, ↓reduceIte, one_mul]
            exact hvanish γ (Finset.mem_filter.mp hγ).1 hr
        · simp [hdot, hbox]
      · simp [hdot]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product', ← Finset.sum_filter]
  -- Exact agreement of the squarefree integer sum and `LiftGood`.
  have hsq_agree :
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d) =
      ∑ p ∈ LiftGood, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2) := by
    -- Expand `aIdealWeight N Y (m * d)` as a sum over `(x, y) ∈ siftedCubicBox N Y` with `x^3+2y^3 = m*d`.
    set IntGood := (M_sub.sigma fun m =>
        ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d))).sigma
        fun md => (siftedCubicBox N Y).filter (fun xy => xy.1 ^ 3 + 2 * xy.2 ^ 3 = md.1 * md.2)
    have hLHS_sig :
        (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d) =
        ∑ t ∈ IntGood, f_int t.1.2 := by
      have h1 : ∀ m ∈ M_sub, ∀ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d =
          ∑ _xy ∈ (siftedCubicBox N Y).filter (fun xy => xy.1 ^ 3 + 2 * xy.2 ^ 3 = m * d), f_int d := fun m _ d _ => by
        unfold aIdealWeight; rw [Finset.sum_const, nsmul_eq_mul]
      symm
      dsimp only [IntGood]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun d hd => ?_
      exact (h1 m hm d hd).symm
    rw [hLHS_sig]
    symm
    -- Bijection `LiftGood → IntGood` sending `(a, γ)` to `⟨⟨β.norm.natAbs, γ.norm.natAbs⟩, (x, y)⟩`.
    refine Finset.sum_bij
      (fun (p : Vec3Z × CubicInt) _ =>
        ⟨⟨(revVecToCubic p.1).norm.natAbs, p.2.norm.natAbs⟩,
         ((revVecToCubic p.1 * p.2).a.toNat, (revVecToCubic p.1 * p.2).b.toNat)⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨a, γ⟩ hp
      have ⟨hp_all, hcop_xy, hsq_md⟩ := Finset.mem_filter.mp hp
      have ⟨hp_prod, hdot, hbox, hrough⟩ := Finset.mem_filter.mp hp_all
      have ⟨haU, hγV⟩ := Finset.mem_product.mp hp_prod
      have hm_sub : (revVecToCubic a).norm.natAbs ∈ M_sub := (Finset.mem_filter.mp haU).2.2
      have hγ_ioc := (Finset.mem_filter.mp hγV).1
      have ⟨hγdom, hγlo, hγhi⟩ := mem_fundDomainIoc_iff.mp hγ_ioc
      have hcast := norm_natAbs_cast_eq_of_inFundDomain hγdom
      set β := revVecToCubic a
      set x := (β * γ).a.toNat
      set y := (β * γ).b.toNat
      have hx_cast : (x : ℤ) = (β * γ).a := Int.toNat_of_nonneg (by linarith [hbox.1])
      have hy_cast : (y : ℤ) = (β * γ).b := Int.toNat_of_nonneg (by linarith [hbox.2.2.1])
      have hmul_c : (β * γ).c = 0 := by
        have := dot3_revVec_cubicToVec3_eq_c β γ
        rw [revVec_revVecToCubic] at this; linarith
      have hofPair : β * γ = ofPair x y := CubicInt.ext hx_cast.symm hy_cast.symm hmul_c
      have hnorm_xy : x ^ 3 + 2 * y ^ 3 = β.norm.natAbs * γ.norm.natAbs := by
        have h1 : (ofPair x y).norm.natAbs = x ^ 3 + 2 * y ^ 3 := by
          rw [norm_ofPair]
          have : ((x ^ 3 + 2 * y ^ 3 : ℕ) : ℤ) = (x : ℤ) ^ 3 + 2 * (y : ℤ) ^ 3 := by push_cast; rfl
          rw [← this, Int.natAbs_natCast]
        rw [← h1, ← hofPair, CubicInt.norm_mul, Int.natAbs_mul]
      dsimp only [boxCond] at hbox
      have hxI : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyI : y ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hxy_copBox : (x, y) ∈ coprimeBox N := by
        unfold coprimeBox; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxI, hyI⟩, hcop_xy⟩
      have hxy_le : x ^ 3 + 2 * y ^ 3 ≤ 3 * N ^ 3 := (Finset.mem_Icc.mp (cubic_val_mem_Icc_of_mem_coprimeBox hxy_copBox)).2
      have hm_pos : 0 < β.norm.natAbs := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1).1
      have hd_pos : 1 ≤ γ.norm.natAbs := Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hγdom).ne'
      have hd_div : γ.norm.natAbs ≤ 3 * N ^ 3 / β.norm.natAbs :=
        (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm, ← hnorm_xy]; exact hxy_le)
      have hle_Y_of_dvd : ∀ p : ℕ, p.Prime → p ∣ primorial Y → p ≤ Y := by
        intro p hp hpP
        unfold primorial at hpP
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpP
        have hq' := Finset.mem_filter.mp hq
        have heq := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
        have := (Finset.mem_Icc.mp hq'.1).2; omega
      have hcop_Y : Nat.Coprime (x ^ 3 + 2 * y ^ 3) (primorial Y) := by
        rw [hnorm_xy]
        refine Nat.Coprime.mul_left ?_ ?_
        · exact Nat.coprime_of_dvd fun p hp hpm hpP => by
            have ⟨_, _, _, _, hm_pf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1
            have h1 := (hm_pf p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)).1
            have h2 := hle_Y_of_dvd p hp hpP
            omega
        · exact Nat.coprime_of_dvd fun p hp hpd hpP => by
            have h2 := hle_Y_of_dvd p hp hpP
            exact hrough p hp (by omega) hpd
      have hxy_sift : (x, y) ∈ siftedCubicBox N Y :=
        Finset.mem_filter.mpr ⟨hxy_copBox, hcop_Y⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨hm_sub,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_harmanSiftSet_iff.mpr ⟨hd_pos, hd_div, hrough⟩,
          hcast.symm ▸ hγlo, by rw [hcast]; linarith⟩, hsq_md⟩⟩,
        Finset.mem_filter.mpr ⟨hxy_sift, hnorm_xy⟩⟩
    · rintro ⟨a₁, γ₁⟩ hp₁ ⟨a₂, γ₂⟩ hp₂ heq
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      dsimp only at hfst hsnd
      have hd_eq : γ₁.norm.natAbs = γ₂.norm.natAbs := congrArg Sigma.snd hfst
      have hm_eq : (revVecToCubic a₁).norm.natAbs = (revVecToCubic a₂).norm.natAbs := congrArg Sigma.fst hfst
      have hx_eq : (revVecToCubic a₁ * γ₁).a.toNat = (revVecToCubic a₂ * γ₂).a.toNat := congrArg Prod.fst hsnd
      have hy_eq : (revVecToCubic a₁ * γ₁).b.toNat = (revVecToCubic a₂ * γ₂).b.toNat := congrArg Prod.snd hsnd
      have ⟨hp1_all, _, hsq1⟩ := Finset.mem_filter.mp hp₁
      have ⟨hp2_all, _, _⟩ := Finset.mem_filter.mp hp₂
      have ⟨hp1_prod, hdot1, hbox1, _⟩ := Finset.mem_filter.mp hp1_all
      have ⟨hp2_prod, hdot2, hbox2, _⟩ := Finset.mem_filter.mp hp2_all
      have hγ1_dom := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1_prod).2).1).1
      have hγ2_dom := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2_prod).2).1).1
      have hprod_eq : revVecToCubic a₁ * γ₁ = revVecToCubic a₂ * γ₂ := by
        have hc1 : (revVecToCubic a₁ * γ₁).c = 0 := by
          have := dot3_revVec_cubicToVec3_eq_c (revVecToCubic a₁) γ₁
          rw [revVec_revVecToCubic] at this; linarith
        have hc2 : (revVecToCubic a₂ * γ₂).c = 0 := by
          have := dot3_revVec_cubicToVec3_eq_c (revVecToCubic a₂) γ₂
          rw [revVec_revVecToCubic] at this; linarith
        refine CubicInt.ext ?_ ?_ (by linarith)
        · have ha1 : ((revVecToCubic a₁ * γ₁).a.toNat : ℤ) = (revVecToCubic a₁ * γ₁).a := Int.toNat_of_nonneg (by linarith [hbox1.1])
          have ha2 : ((revVecToCubic a₂ * γ₂).a.toNat : ℤ) = (revVecToCubic a₂ * γ₂).a := Int.toNat_of_nonneg (by linarith [hbox2.1])
          rw [← ha1, ← ha2, hx_eq]
        · have hb1 : ((revVecToCubic a₁ * γ₁).b.toNat : ℤ) = (revVecToCubic a₁ * γ₁).b := Int.toNat_of_nonneg (by linarith [hbox1.2.2.1])
          have hb2 : ((revVecToCubic a₂ * γ₂).b.toNat : ℤ) = (revVecToCubic a₂ * γ₂).b := Int.toNat_of_nonneg (by linarith [hbox2.2.2.1])
          rw [← hb1, ← hb2, hy_eq]
      set z := revVecToCubic a₁ * γ₁
      have hz_ne : z ≠ 0 := fun h0 => by
        have : z.a = 0 := by rw [h0]; rfl
        linarith [hbox1.1]
      have hz_norm : z.norm.natAbs = (revVecToCubic a₁).norm.natAbs * γ₁.norm.natAbs := by
        dsimp only [z]; rw [CubicInt.norm_mul, Int.natAbs_mul]
      have hγ_eq : γ₁ = γ₂ :=
        (existsUnique_canonDivisor_of_squarefree_norm hz_ne hz_norm hsq1).unique
          ⟨hγ1_dom, dvd_mul_left γ₁ _, rfl⟩
          ⟨hγ2_dom, by rw [show z = revVecToCubic a₂ * γ₂ from hprod_eq]; exact dvd_mul_left γ₂ _, hd_eq.symm⟩
      subst hγ_eq
      have hβ_eq : revVecToCubic a₁ = revVecToCubic a₂ :=
        mul_right_cancel₀ (ne_zero_of_inFundDomain hγ1_dom) hprod_eq
      exact Prod.ext (revVecToCubic_injective hβ_eq) rfl
    · rintro ⟨⟨m, d⟩, ⟨x, y⟩⟩ ht
      have ⟨hmd_sig, hxy_f⟩ := Finset.mem_sigma.mp ht
      have ⟨hm_sub, hd_f⟩ := Finset.mem_sigma.mp hmd_sig
      have ⟨hd_1, hsq_md⟩ := Finset.mem_filter.mp hd_f
      have ⟨hd_hs, hd_lo, hd_hi⟩ := Finset.mem_filter.mp hd_1
      have ⟨hd_pos, _, hd_rough⟩ := mem_harmanSiftSet_iff.mp hd_hs
      have ⟨hxy_sift, hxy_norm⟩ := Finset.mem_filter.mp hxy_f
      have hxy_cop := (Finset.mem_filter.mp hxy_sift).1
      have ⟨hxy_box, hcop_xy⟩ := Finset.mem_filter.mp hxy_cop
      have ⟨hxI, hyI⟩ := Finset.mem_product.mp hxy_box
      have ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxI
      have ⟨hy1, hyN⟩ := Finset.mem_Icc.mp hyI
      have hofP_norm : (ofPair x y).norm.natAbs = m * d := by
        rw [norm_ofPair]
        have : ((x ^ 3 + 2 * y ^ 3 : ℕ) : ℤ) = (x : ℤ) ^ 3 + 2 * (y : ℤ) ^ 3 := by push_cast; rfl
        rw [← this, Int.natAbs_natCast, hxy_norm]
      have hofP_ne : ofPair x y ≠ 0 := fun h0 => by
        have ha0 : (ofPair x y).a = 0 := by rw [h0]; rfl
        have hx0 : (x : ℤ) = 0 := ha0
        have hx0_nat : x = 0 := by exact_mod_cast hx0
        dsimp only at hx1
        omega
      obtain ⟨γ, ⟨hγ_dom, ⟨β, hβ_eq⟩, hγ_norm⟩, _⟩ :=
        existsUnique_canonDivisor_of_squarefree_norm hofP_ne hofP_norm hsq_md
      have hmul : β * γ = ofPair x y := by rw [mul_comm, ← hβ_eq]
      have hβ_norm : β.norm.natAbs = m := by
        have h1 : β.norm.natAbs * d = m * d := by
          rw [← hγ_norm, ← Int.natAbs_mul, ← CubicInt.norm_mul, hmul, hofP_norm, hγ_norm]
        exact Nat.eq_of_mul_eq_mul_right hd_pos h1
      have ⟨hprim_β, hprim_γ⟩ := isPrimitive3_of_mul_eq_ofPair hcop_xy hmul
      have hγ_cast := norm_natAbs_cast_eq_of_inFundDomain hγ_dom
      have hγ_ioc : γ ∈ fundDomainIoc D D :=
        mem_fundDomainIoc_iff.mpr ⟨hγ_dom, by rw [← hγ_cast, hγ_norm]; exact hd_lo,
          by rw [← hγ_cast, hγ_norm]; linarith⟩
      have hβ_inf_R := vec3InfNorm_beta_le_of_mul_eq_ofPair hDpos hxN hyN hγ_dom
        (by rw [← hγ_cast, hγ_norm]; exact hd_lo.le) hmul
      have hβ_inf : vec3InfNorm (revVec β) ≤ B_tot := by exact_mod_cast le_trans hβ_inf_R hB_tot
      have ha_mem : revVec β ∈ U_vec :=
        Finset.mem_filter.mpr ⟨mem_vec3Box_iff.mpr hβ_inf, hprim_β, by rw [revVecToCubic_revVec, hβ_norm]; exact hm_sub⟩
      have hγ_mem : γ ∈ V_c := Finset.mem_filter.mpr ⟨hγ_ioc, hprim_γ⟩
      have hdot : dot3 (revVec β) (cubicToVec3 γ) = 0 := by
        rw [dot3_revVec_cubicToVec3_eq_c, hmul]; rfl
      have hbox_xy : boxCond β γ := by
        dsimp only [boxCond]; rw [hmul]
        refine ⟨?_, ?_, ?_, ?_⟩
        · change (1 : ℤ) ≤ (x : ℤ); exact_mod_cast hx1
        · change (x : ℤ) ≤ (N : ℤ); exact_mod_cast hxN
        · change (1 : ℤ) ≤ (y : ℤ); exact_mod_cast hy1
        · change (y : ℤ) ≤ (N : ℤ); exact_mod_cast hyN
      have hrough_γ : zStarRoughPred D γ := by
        unfold zStarRoughPred; rwa [hγ_norm]
      have hp_mem : (revVec β, γ) ∈ LiftGood := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_mem, hγ_mem⟩,
          hdot, by rwa [revVecToCubic_revVec], hrough_γ⟩, ?_, ?_⟩
        · rw [revVecToCubic_revVec, hmul]
          change Nat.Coprime ((x : ℤ).toNat) ((y : ℤ).toNat)
          simpa using hcop_xy
        · rw [revVecToCubic_revVec, hβ_norm, hγ_norm]; exact hsq_md
      refine ⟨(revVec β, γ), hp_mem, ?_⟩
      dsimp only
      rw [revVecToCubic_revVec, hβ_norm, hγ_norm, hmul]
      change (⟨⟨m, d⟩, ((x : ℤ).toNat, (y : ℤ).toNat)⟩ : Σ _ : Σ _ : ℕ, ℕ, ℕ × ℕ) = ⟨⟨m, d⟩, (x, y)⟩
      simp
    · rintro ⟨a, γ⟩ hp
      have ⟨hp_all, _, hsq_md⟩ := Finset.mem_filter.mp hp
      have ⟨hp_prod, _, _, hrough⟩ := Finset.mem_filter.mp hp_all
      have hγ_ioc := (Finset.mem_filter.mp (Finset.mem_product.mp hp_prod).2).1
      have hsq_γ : Squarefree γ.norm.natAbs := Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hsq_md
      have hconv_eq := convDeg1Weight_eq_indicator_of_squarefree hDpos S_prev
        (fun u hu => (hS_prev u hu).2.1) (fun u hu => ⟨(hS_prev u hu).1, (hS_prev u hu).2.2.2⟩)
      rw [← hA0_eq] at hconv_eq
      rw [hconv_eq γ hγ_ioc hsq_γ]
      have hz_eq : zStarModelWeight A0 D γ = zStarModelNormWeight A0 D γ.norm.natAbs := by
        unfold zStarModelWeight zStarModelNormWeight zStarModelRealWeight
        rw [if_pos hrough, norm_natAbs_cast_eq_of_inFundDomain (mem_fundDomainIoc_iff.mp hγ_ioc).1]
      dsimp only [f_int]
      rw [hz_eq]
  -- Helper: any non-squarefree `m * d` with `m ∈ M_sub` and `zStar D`-rough `d` has a prime `q > L_exc` with `q^2 ∣ m * d`.
  have hsq_of_rough : ∀ {m d : ℕ}, m ∈ M_sub → (∀ p : ℕ, p.Prime → p < zStar D → ¬ p ∣ d) →
      ¬ Squarefree (m * d) → ∃ q : ℕ, q.Prime ∧ L_exc < q ∧ q ^ 2 ∣ m * d := by
    intro m d hm hd_r hnsq
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨q, hq, hq2⟩ := hnsq
    have hq_ge : zStar D ≤ q := by
      by_contra hlt; push Not at hlt
      rcases hq.dvd_mul.mp (dvd_trans ⟨q, rfl⟩ hq2) with hqm | hqd
      · have ⟨hm1, _, _, _, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1
        have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1; omega
      · exact hd_r q hq hlt hqd
    exact ⟨q, hq, by omega, by simpa [sq] using hq2⟩
  -- Non-squarefree integer remainder bound.
  have hrem_int :
      |∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d| ≤
      Mf * C_mult * (BadCop.card : ℝ) := by
    have h1 : |∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d| ≤
        Mf * ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          aIdealWeight N Y (m * d) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
      rw [Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
      rw [abs_mul, abs_of_nonneg (aIdealWeight_nonneg N Y (m * d)), mul_comm]
      have hd_lo := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1
      exact mul_le_mul_of_nonneg_right (hf_d_bd d hd_lo) (aIdealWeight_nonneg N Y (m * d))
    have h2 : ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          aIdealWeight N Y (m * d) ≤ C_mult * (BadCop.card : ℝ) := by
      have hper_m : ∀ m ∈ M_sub,
          ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
            ((siftedCubicBox N Y).filter (fun xy => xy.1 ^ 3 + 2 * xy.2 ^ 3 = m * d)).card ≤
          (BadCop.filter (fun xy => m ∣ xy.1 ^ 3 + 2 * xy.2 ^ 3)).card := by
        intro m hm
        have hm_pos : 0 < m := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1
        set S_d := ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d))
        rw [← Finset.card_biUnion (fun d₁ _ d₂ _ hne => Finset.disjoint_left.mpr fun xy h1 h2 =>
          hne (Nat.eq_of_mul_eq_mul_left hm_pos ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
        refine Finset.card_le_card fun xy hxy => ?_
        obtain ⟨d, hd, hxy_f⟩ := Finset.mem_biUnion.mp hxy
        have ⟨hxy_sift, hxy_eq⟩ := Finset.mem_filter.mp hxy_f
        have hxy_cop := (Finset.mem_filter.mp hxy_sift).1
        have ⟨hd1, hnsq⟩ := Finset.mem_filter.mp hd
        have hd_rough := (mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hd1).1).2.2
        obtain ⟨q, hq, hLq, hq2⟩ := hsq_of_rough hm hd_rough hnsq
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxy_cop, ⟨q, hq, hLq, hxy_eq.symm ▸ hq2⟩⟩, ⟨d, hxy_eq⟩⟩
      have hnat : ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
            ((siftedCubicBox N Y).filter (fun xy => xy.1 ^ 3 + 2 * xy.2 ^ 3 = m * d)).card ≤
          2 ^ ⌊1 / (2 * τ)⌋₊ * BadCop.card := by
        calc _ ≤ ∑ m ∈ M_sub, (BadCop.filter (fun xy => m ∣ xy.1 ^ 3 + 2 * xy.2 ^ 3)).card := Finset.sum_le_sum hper_m
          _ = ∑ xy ∈ BadCop, (M_sub.filter (fun m => m ∣ xy.1 ^ 3 + 2 * xy.2 ^ 3)).card := by
              simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          _ ≤ ∑ _xy ∈ BadCop, 2 ^ ⌊1 / (2 * τ)⌋₊ := Finset.sum_le_sum fun xy hxy => by
              have hxy_mem := cubic_val_mem_Icc_of_mem_coprimeBox (Finset.mem_filter.mp hxy).1
              have hpos := (Finset.mem_Icc.mp hxy_mem).1
              have hle : ((xy.1 ^ 3 + 2 * xy.2 ^ 3 : ℕ) : ℝ) ≤ X := by
                dsimp only [X]; exact_mod_cast (Finset.mem_Icc.mp hxy_mem).2
              exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
                (card_primeProdSet_divisors_le hX1 hτ0 hUlo hpos hle)
          _ = 2 ^ ⌊1 / (2 * τ)⌋₊ * BadCop.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcast : ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
            aIdealWeight N Y (m * d) ≤ (2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ * (BadCop.card : ℝ) := by
        unfold aIdealWeight; exact_mod_cast hnat
      have h2_le : (2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ ≤ C_mult := by
        dsimp only [C_mult]
        have : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ⌊1 / (2 * τ)⌋₊]
      exact le_trans hcast (mul_le_mul_of_nonneg_right h2_le (Nat.cast_nonneg _))
    have h12 := mul_le_mul_of_nonneg_left h2 hMf
    linarith [h1, h12]
  -- Non-coprime + non-squarefree lifted remainder bound.
  have hrem_lift :
      |∑ p ∈ LiftAll.filter (fun p => ¬ (Nat.Coprime (revVecToCubic p.1 * p.2).a.toNat (revVecToCubic p.1 * p.2).b.toNat ∧
          Squarefree ((revVecToCubic p.1).norm.natAbs * p.2.norm.natAbs))),
        (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)| ≤
      Mf * C_mult * ((BadCop.card : ℝ) + (BadNonCop.card : ℝ)) := by
    set LiftBad := LiftAll.filter (fun p => ¬ (Nat.Coprime (revVecToCubic p.1 * p.2).a.toNat (revVecToCubic p.1 * p.2).b.toNat ∧
      Squarefree ((revVecToCubic p.1).norm.natAbs * p.2.norm.natAbs)))
    have h1 : |∑ p ∈ LiftBad, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)| ≤
        Mf * (LiftBad.card : ℝ) := by
      calc |∑ p ∈ LiftBad, _|
          ≤ ∑ p ∈ LiftBad, |convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ LiftBad, Mf := Finset.sum_le_sum fun p hp =>
            hf_γ_bd p.2 (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2).1
        _ = Mf * (LiftBad.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    set U_c := U_vec.image revVecToCubic
    have hUc_mem : ∀ β ∈ U_c, β.norm.natAbs ∈ primeProdSet r U_lo P_hi := by
      intro β hβ; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hβ
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2.2).1
    have hVc_dom : ∀ γ ∈ V_c, inFundDomain γ := fun γ hγ => (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ).1).1
    have hLiftBad_img : (LiftBad.image (fun p => (revVecToCubic p.1, p.2))) ⊆
        (BadCop ∪ BadNonCop).biUnion (fun xy => (U_c ×ˢ V_c).filter (fun q => q.1 * q.2 = ofPair xy.1 xy.2)) := by
      intro q hq
      obtain ⟨⟨a, γ⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      have ⟨hp_all, hnot_good⟩ := Finset.mem_filter.mp hp
      have ⟨hp_prod, hdot, hbox, hrough⟩ := Finset.mem_filter.mp hp_all
      have ⟨haU, hγV⟩ := Finset.mem_product.mp hp_prod
      set β := revVecToCubic a
      set x := (β * γ).a.toNat
      set y := (β * γ).b.toNat
      have hx_cast : (x : ℤ) = (β * γ).a := Int.toNat_of_nonneg (by linarith [hbox.1])
      have hy_cast : (y : ℤ) = (β * γ).b := Int.toNat_of_nonneg (by linarith [hbox.2.2.1])
      have hmul_c : (β * γ).c = 0 := by
        have := dot3_revVec_cubicToVec3_eq_c β γ
        rw [revVec_revVecToCubic] at this; linarith
      have hofP : β * γ = ofPair x y := CubicInt.ext hx_cast.symm hy_cast.symm hmul_c
      have hnorm_xy : x ^ 3 + 2 * y ^ 3 = β.norm.natAbs * γ.norm.natAbs := by
        have h1 : (ofPair x y).norm.natAbs = x ^ 3 + 2 * y ^ 3 := by
          rw [norm_ofPair]
          have : ((x ^ 3 + 2 * y ^ 3 : ℕ) : ℤ) = (x : ℤ) ^ 3 + 2 * (y : ℤ) ^ 3 := by push_cast; rfl
          rw [← this, Int.natAbs_natCast]
        rw [← h1, ← hofP, CubicInt.norm_mul, Int.natAbs_mul]
      dsimp only [boxCond] at hbox
      have hxI : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyI : y ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm_sub : β.norm.natAbs ∈ M_sub := (Finset.mem_filter.mp haU).2.2
      have hxy_in_union : (x, y) ∈ BadCop ∪ BadNonCop := by
        by_cases hcop : Nat.Coprime x y
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hxI, hyI⟩, hcop⟩, ?_⟩)
          have hnsq : ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs) := fun hsq => hnot_good ⟨hcop, hsq⟩
          obtain ⟨q, hq, hLq, hq2⟩ := hsq_of_rough hm_sub hrough hnsq
          exact ⟨q, hq, hLq, hnorm_xy.symm ▸ hq2⟩
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxI, hyI⟩, hcop, ?_⟩)
          intro q hq hqL hqd
          rw [hnorm_xy] at hqd
          rcases hq.dvd_mul.mp hqd with hqm | hqg
          · have ⟨hm1, _, _, _, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm_sub).1
            have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1; omega
          · exact hrough q hq (by omega) hqg
      exact Finset.mem_biUnion.mpr ⟨(x, y), hxy_in_union, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, haU, rfl⟩, hγV⟩, hofP⟩⟩
    have hinj_img : Set.InjOn (fun p : Vec3Z × CubicInt => (revVecToCubic p.1, p.2)) (LiftBad : Set _) := by
      rintro ⟨a₁, γ₁⟩ _ ⟨a₂, γ₂⟩ _ heq
      dsimp only at heq
      exact Prod.ext (revVecToCubic_injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
    have hcard_nat : LiftBad.card ≤ (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) * (BadCop.card + BadNonCop.card) := by
      calc LiftBad.card
          = (LiftBad.image (fun p => (revVecToCubic p.1, p.2))).card := (Finset.card_image_of_injOn hinj_img).symm
        _ ≤ ∑ xy ∈ BadCop ∪ BadNonCop, ((U_c ×ˢ V_c).filter (fun q => q.1 * q.2 = ofPair xy.1 xy.2)).card :=
            le_trans (Finset.card_le_card hLiftBad_img) Finset.card_biUnion_le
        _ ≤ ∑ _xy ∈ BadCop ∪ BadNonCop, (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) := Finset.sum_le_sum fun xy hxy => by
            have hxy_box : xy ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
              rcases Finset.mem_union.mp hxy with hc | hnc
              · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
              · exact (Finset.mem_filter.mp hnc).1
            have hx := Finset.mem_Icc.mp (Finset.mem_product.mp hxy_box).1
            have hy := Finset.mem_Icc.mp (Finset.mem_product.mp hxy_box).2
            exact card_lifted_pairs_ofPair_le hN hτ0 hUlo hUc_mem hVc_dom hx.1 hx.2 hy.1 hy.2
        _ = (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) * (BadCop ∪ BadNonCop).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (2 ^ ⌊1 / (2 * τ)⌋₊ * 3 ^ r) * (BadCop.card + BadNonCop.card) :=
            Nat.mul_le_mul_left _ (Finset.card_union_le BadCop BadNonCop)
    have hcard_R : (LiftBad.card : ℝ) ≤ C_mult * ((BadCop.card : ℝ) + (BadNonCop.card : ℝ)) := by
      dsimp only [C_mult]; exact_mod_cast hcard_nat
    exact le_trans h1 (by nlinarith [mul_le_mul_of_nonneg_left hcard_R hMf])
  -- Combine `hLift_rew`, `hsq_agree`, `hrem_int`, `hrem_lift`, and the two cardinality bounds!
  rw [hLift_rew]
  have hsplit_int :
      (∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * f_int d) =
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d) +
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  have hsplit_lift :
      (∑ p ∈ LiftAll, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)) =
      (∑ p ∈ LiftGood, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)) +
      (∑ p ∈ LiftAll.filter (fun p => ¬ (Nat.Coprime (revVecToCubic p.1 * p.2).a.toNat (revVecToCubic p.1 * p.2).b.toNat ∧
          Squarefree ((revVecToCubic p.1).norm.natAbs * p.2.norm.natAbs))),
        (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)) :=
    (Finset.sum_filter_add_sum_filter_not LiftAll _ _).symm
  have hdiff_eq :
      (∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * f_int d) -
      (∑ p ∈ LiftAll, (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)) =
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          aIdealWeight N Y (m * d) * f_int d) -
      (∑ p ∈ LiftAll.filter (fun p => ¬ (Nat.Coprime (revVecToCubic p.1 * p.2).a.toNat (revVecToCubic p.1 * p.2).b.toNat ∧
          Squarefree ((revVecToCubic p.1).norm.natAbs * p.2.norm.natAbs))),
        (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2)) := by
    linarith [hsplit_int, hsplit_lift, hsq_agree]
  rw [hdiff_eq]
  have htri := abs_sub
    (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
      aIdealWeight N Y (m * d) * f_int d)
    (∑ p ∈ LiftAll.filter (fun p => ¬ (Nat.Coprime (revVecToCubic p.1 * p.2).a.toNat (revVecToCubic p.1 * p.2).b.toNat ∧
        Squarefree ((revVecToCubic p.1).norm.natAbs * p.2.norm.natAbs))),
      (convDeg1Weight A0 p.2 - zStarModelWeight A0 D p.2))
  have hBadCop_bd := card_coprimeBox_sq_prime_dvd_le hN hLexc5
  have hBadNonCop_bd := card_noncoprime_rough_pairs_le (N := N) hLexc1
  have hCmult_nn : 0 ≤ C_mult := by dsimp only [C_mult]; positivity
  have hcomb : Mf * C_mult * (BadCop.card : ℝ) + Mf * C_mult * ((BadCop.card : ℝ) + (BadNonCop.card : ℝ)) ≤
      2 * Mf * C_mult * ((BadCop.card : ℝ) + (BadNonCop.card : ℝ)) := by
    nlinarith [mul_nonneg hMf hCmult_nn, Nat.cast_nonneg (α := ℝ) BadCop.card, Nat.cast_nonneg (α := ℝ) BadNonCop.card]
  have hsum_cards : (BadCop.card : ℝ) + (BadNonCop.card : ℝ) ≤
      12 * (N : ℝ) ^ 2 / (L_exc : ℝ) + 72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
        3 * (Nat.sqrt (3 * N ^ 3) : ℝ) + (N : ℝ) ^ 2 / (L_exc : ℝ) := by
    linarith [hBadCop_bd, hBadNonCop_bd]
  have hfinal := mul_le_mul_of_nonneg_left hsum_cards (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMf) hCmult_nn)
  linarith


end

end HeathBrown2001
