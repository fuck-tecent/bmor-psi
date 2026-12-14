import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionLattice

/-!
# Clearing Denominators for Locally Quadratic Bilinear Forms (Leng Lemma 7.5)

Given a pointwise rational bilinear bound `∃ q ≤ Q₄, torusDist(q * quadBracket φ a b) ≤ M₄ * ‖a‖ * ‖b‖`
on `BohrSet S' r₄`, uses `bohr_lattice_basis_decomp` to clear denominators to a single uniform
modulus `1 ≤ Q_* ≤ Q₄^(|S'|^2)` and explicit shrunk radius `r₅`.
-/

namespace MrtTt2018

open Finset

noncomputable section

set_option maxHeartbeats 600000 in
/-- Leng Lemma 7.5 (Clearing Denominators): given a pointwise rational bilinear bound
`∃ q ≤ Q₄, torusDist(q * quadBracket φ a b) ≤ M₄ * ‖a‖_{S'} * ‖b‖_{S'}` on `BohrSet S' r₄`,
extracts a single uniform denominator `1 ≤ Q_* ≤ Q₄^(|S'|^2)` and explicit shrunk radius `r₅`
so that `torusDist(Q_* * quadBracket φ u z) ≤ ε` for all `u ∈ B(S', 2 r₅)`, `z ∈ B(S', r₅ / Q_*)`. -/
theorem clearing_denominators_locQuad {P : ℕ} [NeZero P] (hP : 2 ≤ P)
    (S' : Finset (ZMod P)) (h1S : (1 : ZMod P) ∈ S')
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S' ρ φ)
    {r₄ Q₄ M₄ ε : ℝ} (hr₄ : 0 < r₄) (hr₄_ρ : r₄ ≤ 20 * ρ) (hr₄_le : r₄ ≤ 1 / 4) (hQ₄ : 1 ≤ Q₄) (hM₄ : 0 < M₄) (hε : 0 < ε)
    (hbil : ∀ a ∈ BohrSet S' r₄, ∀ b ∈ BohrSet S' r₄,
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₄ ∧
        torusDist ((q : ℝ) * quadBracket φ a b) ≤ M₄ * bohrNorm S' a * bohrNorm S' b) :
    let d' := S'.card
    let C_L := latConst d'
    let r₅ := min (min (r₄ / (4 * (d' : ℝ) * C_L)) (10 * ρ / (4 * (d' : ℝ) * C_L)))
      (min (ρ / 2) (Real.sqrt (ε / (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄))))
    0 < r₅ ∧ r₅ ≤ ρ ∧ r₅ ≤ 1 / 8 ∧
    ∃ Q_star : ℕ, 1 ≤ Q_star ∧ (Q_star : ℝ) ≤ Q₄ ^ (d' ^ 2) ∧
      ∀ u ∈ BohrSet S' (2 * r₅), ∀ z ∈ BohrSet S' (r₅ / (Q_star : ℝ)),
        torusDist ((Q_star : ℝ) * quadBracket φ u z) ≤ ε := by
  classical
  intro d' C_L r₅
  have hd'1 : 1 ≤ d' := Finset.card_pos.mpr ⟨1, h1S⟩
  have hCL_pos : 0 < C_L := latConst_pos hd'1
  have hCL1 : 1 ≤ C_L := latConst_ge_one hd'1
  have hd'R : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'1
  have hr₅_pos : 0 < r₅ := by
    dsimp only [r₅]; refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hr₅_le_r4 : r₅ ≤ r₄ / (4 * (d' : ℝ) * C_L) := (min_le_left _ _).trans (min_le_left _ _)
  have hr₅_le_10ρ : r₅ ≤ 10 * ρ / (4 * (d' : ℝ) * C_L) := (min_le_left _ _).trans (min_le_right _ _)
  have hr₅_le_ρ2 : r₅ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₅_le_sqrt : r₅ ≤ Real.sqrt (ε / (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hr₅_le_8 : r₅ ≤ 1 / 8 := by
    have h4 : (4 : ℝ) ≤ 4 * (d' : ℝ) * C_L := by nlinarith
    have hdiv : r₄ / (4 * (d' : ℝ) * C_L) ≤ r₄ / 4 := div_le_div_of_nonneg_left hr₄.le (by norm_num) h4
    linarith
  refine ⟨hr₅_pos, by linarith, hr₅_le_8, ?_⟩
  obtain ⟨g, nv, hnv_pos, hbohr_g, hdecomp⟩ := bohr_lattice_basis_decomp hP S' h1S
  set I_short : Finset (Fin d') := Finset.univ.filter (fun i => nv i ≤ r₄)
  have hshort_mem : ∀ i ∈ I_short, g i ∈ BohrSet S' r₄ := fun i hi =>
    (bohrNorm_le_iff_mem_bohrSet S' hr₄.le _).mp ((hbohr_g i).trans (Finset.mem_filter.mp hi).2)
  let q_mat : Fin d' → Fin d' → ℕ := fun i j =>
    if h : i ∈ I_short ∧ j ∈ I_short then
      (hbil (g i) (hshort_mem i h.1) (g j) (hshort_mem j h.2)).choose
    else 1
  have hq_spec : ∀ i ∈ I_short, ∀ j ∈ I_short,
      1 ≤ q_mat i j ∧ (q_mat i j : ℝ) ≤ Q₄ ∧
      torusDist ((q_mat i j : ℝ) * quadBracket φ (g i) (g j)) ≤ M₄ * nv i * nv j := by
    intro i hi j hj
    have hs := (hbil (g i) (hshort_mem i hi) (g j) (hshort_mem j hj)).choose_spec
    have heq : q_mat i j = (hbil (g i) (hshort_mem i hi) (g j) (hshort_mem j hj)).choose := by
      simp [q_mat, hi, hj]
    rw [heq]
    refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hbohr_g i) hM₄.le) (hbohr_g j)
      (bohrNorm_nonneg _ _) (mul_nonneg hM₄.le (hnv_pos i).le)
  let Q_star : ℕ := ∏ p ∈ I_short ×ˢ I_short, q_mat p.1 p.2
  have hQ_pos : 1 ≤ Q_star :=
    Finset.one_le_prod fun p hp => (hq_spec p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2).1
  have hQ_le : (Q_star : ℝ) ≤ Q₄ ^ (d' ^ 2) := by
    have hcard_le : (I_short ×ˢ I_short).card ≤ d' ^ 2 := by
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul ((Finset.card_filter_le _ _).trans (by simp))
        ((Finset.card_filter_le _ _).trans (by simp))
    calc (Q_star : ℝ) = ∏ p ∈ I_short ×ˢ I_short, (q_mat p.1 p.2 : ℝ) := by push_cast [Q_star]; rfl
      _ ≤ ∏ _p ∈ I_short ×ˢ I_short, Q₄ := by
            gcongr with p hp
            exact (hq_spec p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2).2.1
      _ = Q₄ ^ (I_short ×ˢ I_short).card := by simp
      _ ≤ Q₄ ^ (d' ^ 2) := pow_le_pow_right₀ hQ₄ hcard_le
  refine ⟨Q_star, hQ_pos, hQ_le, fun u hu z hz => ?_⟩
  have hQ_Rpos : (0 : ℝ) < (Q_star : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ_Rge1 : (1 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQ_pos
  have h2r5_half : 2 * r₅ < 1 / 2 := by linarith
  have hu_bn : bohrNorm S' u ≤ 2 * r₅ := (bohrNorm_le_iff_mem_bohrSet S' (by positivity) u).mpr hu
  have hz_bn : bohrNorm S' z ≤ r₅ / (Q_star : ℝ) := (bohrNorm_le_iff_mem_bohrSet S' (by positivity) z).mpr hz
  have hz_lt_half : bohrNorm S' z < 1 / 2 :=
    lt_of_le_of_lt (hz_bn.trans (div_le_self hr₅_pos.le hQ_Rge1)) (by linarith)
  obtain ⟨cu, hcu_eq, hcu_bd⟩ := hdecomp u (lt_of_le_of_lt hu_bn h2r5_half)
  obtain ⟨cz, hcz_eq, hcz_bd⟩ := hdecomp z hz_lt_half
  have h2CLr5_lt : C_L * (2 * r₅) < r₄ := by
    have h1 : r₅ * (4 * (d' : ℝ) * C_L) ≤ r₄ := (le_div_iff₀ (by positivity)).mp hr₅_le_r4
    nlinarith
  have hlong_zero : ∀ (c : Fin d' → ℤ) (v_x : ZMod P),
      bohrNorm S' v_x ≤ 2 * r₅ → (∀ i, |(c i : ℝ)| * nv i ≤ C_L * bohrNorm S' v_x) →
      ∀ i, i ∉ I_short → c i = 0 := by
    intro c v_x hvx hcb i hi
    have hgt : r₄ < nv i := by simpa [I_short] using hi
    have hlt1 : |(c i : ℝ)| < 1 := by
      have h1 : |(c i : ℝ)| * nv i ≤ C_L * (2 * r₅) :=
        (hcb i).trans (mul_le_mul_of_nonneg_left hvx hCL_pos.le)
      have h2 : |(c i : ℝ)| * r₄ ≤ |(c i : ℝ)| * nv i :=
        mul_le_mul_of_nonneg_left hgt.le (abs_nonneg _)
      nlinarith
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |(c i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  have hcu_short : u = ∑ i ∈ I_short, (cu i : ZMod P) * g i := by
    rw [hcu_eq]; symm
    refine Finset.sum_subset (Finset.subset_univ I_short) fun i _ hi => ?_
    rw [hlong_zero cu u hu_bn hcu_bd i hi]; simp
  have hcz_short : z = ∑ j ∈ I_short, (cz j : ZMod P) * g j := by
    rw [hcz_eq]; symm
    refine Finset.sum_subset (Finset.subset_univ I_short) fun j _ hj => ?_
    rw [hlong_zero cz z (hz_bn.trans ((div_le_self hr₅_pos.le hQ_Rge1).trans (by linarith))) hcz_bd j hj]; simp
  have h2dCLr5 : (d' : ℝ) * (C_L * (2 * r₅)) ≤ 10 * ρ := by
    have h1 : r₅ * (4 * (d' : ℝ) * C_L) ≤ 10 * ρ := (le_div_iff₀ (by positivity)).mp hr₅_le_10ρ
    nlinarith
  have hstay_sum : ∀ (c : Fin d' → ℤ) (v_x : ZMod P),
      bohrNorm S' v_x ≤ 2 * r₅ → (∀ i, |(c i : ℝ)| * nv i ≤ C_L * bohrNorm S' v_x) →
      ∀ s ⊆ I_short, (∑ i ∈ s, (c i : ZMod P) * g i) ∈ BohrSet S' (20 * ρ) := by
    intro c v_x hvx hcb s _
    rw [← bohrNorm_le_iff_mem_bohrSet S' (by positivity)]
    have hsub : ∀ t : Finset (Fin d'),
        bohrNorm S' (∑ i ∈ t, (c i : ZMod P) * g i) ≤ ∑ i ∈ t, bohrNorm S' ((c i : ZMod P) * g i) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp [bohrNorm_zero]
      | insert a t' hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        exact (bohrNorm_add_le S' _ _).trans (add_le_add le_rfl ih)
    calc bohrNorm S' (∑ i ∈ s, (c i : ZMod P) * g i)
        ≤ ∑ i ∈ s, bohrNorm S' ((c i : ZMod P) * g i) := hsub s
      _ ≤ ∑ _i ∈ s, (C_L * (2 * r₅)) := Finset.sum_le_sum fun i _ => by
          calc bohrNorm S' ((c i : ZMod P) * g i)
              ≤ ((|c i| : ℤ) : ℝ) * bohrNorm S' (g i) := bohrNorm_int_mul_le S' (c i) (g i)
            _ ≤ |(c i : ℝ)| * nv i := by
                rw [Int.cast_abs]; exact mul_le_mul_of_nonneg_left (hbohr_g i) (abs_nonneg _)
            _ ≤ C_L * (2 * r₅) := (hcb i).trans (mul_le_mul_of_nonneg_left hvx hCL_pos.le)
      _ = (s.card : ℝ) * (C_L * (2 * r₅)) := by simp
      _ ≤ (d' : ℝ) * (C_L * (2 * r₅)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ s).trans (by simp [d'])) (by positivity)
      _ ≤ 20 * ρ := by linarith
  have hstay_mul : ∀ (c : Fin d' → ℤ) (v_x : ZMod P),
      bohrNorm S' v_x ≤ 2 * r₅ → (∀ i, |(c i : ℝ)| * nv i ≤ C_L * bohrNorm S' v_x) →
      ∀ i ∈ I_short, ∀ k : ℕ, k ≤ (c i).natAbs → (k : ZMod P) * g i ∈ BohrSet S' (20 * ρ) := by
    intro c v_x hvx hcb i _ k hk
    rw [← bohrNorm_le_iff_mem_bohrSet S' (by positivity)]
    have hkR : (k : ℝ) ≤ |(c i : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hk
    calc bohrNorm S' ((k : ZMod P) * g i)
        ≤ (k : ℝ) * bohrNorm S' (g i) := bohrNorm_nat_mul_le S' k (g i)
      _ ≤ |(c i : ℝ)| * nv i := mul_le_mul hkR (hbohr_g i) (bohrNorm_nonneg _ _) (abs_nonneg _)
      _ ≤ C_L * (2 * r₅) := (hcb i).trans (mul_le_mul_of_nonneg_left hvx hCL_pos.le)
      _ ≤ 20 * ρ := by nlinarith
  have hz_20ρ : z ∈ BohrSet S' (20 * ρ) :=
    bohrSet_mono S' (by linarith [div_le_self hr₅_pos.le hQ_Rge1]) hz
  have hsum_eR : ∀ (t : Finset (Fin d')) (f₁ f₂ : Fin d' → ℝ),
      (∀ x ∈ t, eR (f₁ x) = eR (f₂ x)) → eR (∑ x ∈ t, f₁ x) = eR (∑ x ∈ t, f₂ x) := by
    intro t f₁ f₂ hfg
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, eR_add, eR_add,
        hfg a (Finset.mem_insert_self a s), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
  have hbil_eR : eR (quadBracket φ u z) =
      eR (∑ i ∈ I_short, ∑ j ∈ I_short, (cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j)) := by
    conv_lhs => rw [hcu_short]
    rw [eR_quadBracket_sum_left hρ hφ I_short (fun i => (cu i : ZMod P) * g i) hz_20ρ
      (hstay_sum cu u hu_bn hcu_bd)]
    refine hsum_eR I_short _ _ fun i hi => ?_
    have hgi_mem : (cu i : ZMod P) * g i ∈ BohrSet S' (20 * ρ) := by
      simpa using hstay_sum cu u hu_bn hcu_bd {i} (Finset.singleton_subset_iff.mpr hi)
    conv_lhs => rw [hcz_short]
    rw [eR_quadBracket_sum_right hρ hφ I_short (fun j => (cz j : ZMod P) * g j) hgi_mem
      (hstay_sum cz z (hz_bn.trans ((div_le_self hr₅_pos.le hQ_Rge1).trans (by linarith))) hcz_bd)]
    refine hsum_eR I_short _ _ fun j hj => ?_
    have hcj_mem : (cz j : ZMod P) * g j ∈ BohrSet S' (20 * ρ) := by
      simpa using hstay_sum cz z (hz_bn.trans ((div_le_self hr₅_pos.le hQ_Rge1).trans (by linarith)))
        hcz_bd {j} (Finset.singleton_subset_iff.mpr hj)
    rw [eR_quadBracket_int_mul_left hρ hφ hcj_mem (cu i) (hstay_mul cu u hu_bn hcu_bd i hi)]
    have hgi : g i ∈ BohrSet S' (20 * ρ) :=
      bohrSet_mono S' hr₄_ρ (hshort_mem i hi)
    have hrhs := eR_quadBracket_int_mul_right hρ hφ hgi (cz j)
      (hstay_mul cz z (hz_bn.trans ((div_le_self hr₅_pos.le hQ_Rge1).trans (by linarith))) hcz_bd j hj)
    have hpow : ∀ (k : ℤ) (s t : ℝ), eR s = eR t → eR ((k : ℝ) * s) = eR ((k : ℝ) * t) := by
      intro k s t hst
      have h1 : eR (s - t) = 1 := by
        rw [sub_eq_add_neg, eR_add, eR_neg, hst, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := (eR_eq_one_iff _).mp h1
      rw [show (k : ℝ) * s = (k : ℝ) * t + ((k * m : ℤ) : ℝ) by
        push_cast; linear_combination (k : ℝ) * hm, eR_add_int]
    rw [hpow (cu i) _ _ hrhs]; congr 1; ring
  have hQ_eR : eR ((Q_star : ℝ) * quadBracket φ u z) =
      eR (∑ i ∈ I_short, ∑ j ∈ I_short,
        (Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j))) := by
    have h1 : eR (quadBracket φ u z -
        ∑ i ∈ I_short, ∑ j ∈ I_short, (cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j)) = 1 := by
      rw [sub_eq_add_neg, eR_add, eR_neg, hbil_eR,
        mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := (eR_eq_one_iff _).mp h1
    rw [show (Q_star : ℝ) * quadBracket φ u z =
        (∑ i ∈ I_short, ∑ j ∈ I_short, (Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j))) +
        (((Q_star : ℤ) * m : ℤ) : ℝ) by
      simp_rw [← Finset.mul_sum]; push_cast; linear_combination (Q_star : ℝ) * hm, eR_add_int]
  rw [torusDist_eq_of_eR_eq hQ_eR]
  have hterm_td : ∀ i ∈ I_short, ∀ j ∈ I_short,
      torusDist ((Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j))) ≤
        2 * C_L ^ 2 * M₄ * r₅ ^ 2 := by
    intro i hi j hj
    have hdvd : q_mat i j ∣ Q_star :=
      Finset.dvd_prod_of_mem (f := fun p : Fin d' × Fin d' => q_mat p.1 p.2) (a := (i, j))
        (Finset.mem_product.mpr ⟨hi, hj⟩)
    obtain ⟨m_ij, hm_ij⟩ := hdvd
    have hq_sp := hq_spec i hi j hj
    have hm_le : (m_ij : ℝ) ≤ (Q_star : ℝ) := by
      have h1 : m_ij ≤ Q_star := by
        have hq1 := hq_sp.1
        rw [hm_ij]; exact Nat.le_mul_of_pos_left m_ij hq1
      exact_mod_cast h1
    have hrew : (Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j)) =
        (((m_ij : ℤ) * cu i * cz j : ℤ) : ℝ) * ((q_mat i j : ℝ) * quadBracket φ (g i) (g j)) := by
      rw [hm_ij]; push_cast; ring
    rw [hrew]
    calc torusDist ((((m_ij : ℤ) * cu i * cz j : ℤ) : ℝ) * ((q_mat i j : ℝ) * quadBracket φ (g i) (g j)))
        ≤ ((|(m_ij : ℤ) * cu i * cz j| : ℤ) : ℝ) * torusDist ((q_mat i j : ℝ) * quadBracket φ (g i) (g j)) :=
          torusDist_int_mul_le _ _
      _ ≤ ((m_ij : ℝ) * |(cu i : ℝ)| * |(cz j : ℝ)|) * (M₄ * nv i * nv j) := by
          rw [Int.cast_abs]; push_cast; rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m_ij)]
          exact mul_le_mul_of_nonneg_left hq_sp.2.2 (by positivity)
      _ = (m_ij : ℝ) * M₄ * (|(cu i : ℝ)| * nv i) * (|(cz j : ℝ)| * nv j) := by ring
      _ ≤ (Q_star : ℝ) * M₄ * (C_L * (2 * r₅)) * (C_L * (r₅ / (Q_star : ℝ))) := by
          have h1 : |(cu i : ℝ)| * nv i ≤ C_L * (2 * r₅) :=
            (hcu_bd i).trans (mul_le_mul_of_nonneg_left hu_bn hCL_pos.le)
          have h2 : |(cz j : ℝ)| * nv j ≤ C_L * (r₅ / (Q_star : ℝ)) :=
            (hcz_bd j).trans (mul_le_mul_of_nonneg_left hz_bn hCL_pos.le)
          have h3 : (m_ij : ℝ) * M₄ ≤ (Q_star : ℝ) * M₄ := mul_le_mul_of_nonneg_right hm_le hM₄.le
          have h4 : (m_ij : ℝ) * M₄ * (|(cu i : ℝ)| * nv i) ≤ (Q_star : ℝ) * M₄ * (C_L * (2 * r₅)) :=
            mul_le_mul h3 h1 (mul_nonneg (abs_nonneg _) (hnv_pos i).le) (mul_nonneg hQ_Rpos.le hM₄.le)
          exact mul_le_mul h4 h2 (mul_nonneg (abs_nonneg _) (hnv_pos j).le)
            (mul_nonneg (mul_nonneg hQ_Rpos.le hM₄.le) (mul_nonneg hCL_pos.le (by linarith)))
      _ = 2 * C_L ^ 2 * M₄ * r₅ ^ 2 := by
          have hcancel : (Q_star : ℝ) * (r₅ / (Q_star : ℝ)) = r₅ := mul_div_cancel₀ r₅ hQ_Rpos.ne'
          linear_combination 2 * C_L ^ 2 * M₄ * r₅ * hcancel
  have hden_pos : 0 < 2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄ :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith : (0 : ℝ) < (d' : ℝ))))
      (sq_pos_of_pos hCL_pos)) hM₄
  calc torusDist (∑ i ∈ I_short, ∑ j ∈ I_short,
          (Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j)))
      ≤ ∑ i ∈ I_short, torusDist (∑ j ∈ I_short,
          (Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j))) := torusDist_sum_le _ _
    _ ≤ ∑ i ∈ I_short, ∑ j ∈ I_short,
          torusDist ((Q_star : ℝ) * ((cu i : ℝ) * (cz j : ℝ) * quadBracket φ (g i) (g j))) :=
        Finset.sum_le_sum fun _ _ => torusDist_sum_le _ _
    _ ≤ ∑ _i ∈ I_short, ∑ _j ∈ I_short, (2 * C_L ^ 2 * M₄ * r₅ ^ 2) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm_td i hi j hj
    _ = ((I_short.card : ℝ) ^ 2) * (2 * C_L ^ 2 * M₄ * r₅ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((d' : ℝ) ^ 2) * (2 * C_L ^ 2 * M₄ * r₅ ^ 2) := by
        have hc : (I_short.card : ℝ) ≤ (d' : ℝ) := by
          exact_mod_cast (Finset.card_le_univ I_short).trans (by simp [d'])
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_L)) hM₄.le) (sq_nonneg r₅))
    _ = (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄) * r₅ ^ 2 := by ring
    _ ≤ (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄) * (ε / (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄)) := by
        refine mul_le_mul_of_nonneg_left ?_ hden_pos.le
        calc r₅ ^ 2 ≤ (Real.sqrt (ε / (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄))) ^ 2 :=
              pow_le_pow_left₀ hr₅_pos.le hr₅_le_sqrt 2
          _ = ε / (2 * ((d' : ℝ) ^ 2) * C_L ^ 2 * M₄) := Real.sq_sqrt (div_nonneg hε.le hden_pos.le)
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

end

end MrtTt2018