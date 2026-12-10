import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30b4AssemblyFq

-- Step 1 (Direct Fibre Good-Row O(1 / m^3)) for boundary-degree shifts (deg h_j <= n).

namespace GoldbachF2tExp2MovingShiftAux.Part30e

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C
open GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29b
open GoldbachF2tExp2CorrAux.Part29c1
open GoldbachF2tExp2CorrAux.Part29d
open GoldbachF2tExp2BdhAux.Part30a
open GoldbachF2tExp2BdhAux.Part30b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Boundary-Degree Frobenius Splitting & DegreeLT Sub-Box Partition -/

/-- Exact Frobenius splitting degree bounds for `p.natDegree ≤ 2 * m` (`1 ≤ m`):
`(split0K p).natDegree ≤ m` and `(split1K p).natDegree < m`. -/
theorem splitK_natDegree_le_of_even {m : ℕ} (hm : 1 ≤ m) {p : K[X]} (hp : p.natDegree ≤ 2 * m) :
    (split0K p).natDegree ≤ m ∧ (split1K p).natDegree < m := by
  set u := split0K p; set v := split1K p
  have hsp : p = u ^ 2 + Polynomial.X * v ^ 2 := frobenius_split_exists_K p
  by_cases hu : u = 0
  · refine ⟨by rw [hu, Polynomial.natDegree_zero]; omega, ?_⟩
    by_cases hv : v = 0
    · rw [hv, Polynomial.natDegree_zero]; omega
    · rw [hu, zero_pow (by decide), zero_add] at hsp
      have hd : p.natDegree = 2 * v.natDegree + 1 := by
        rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      omega
  · by_cases hv : v = 0
    · refine ⟨?_, by rw [hv, Polynomial.natDegree_zero]; omega⟩
      rw [hv, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hd : p.natDegree = 2 * u.natDegree := by
        rw [hsp, Polynomial.natDegree_pow]
      omega
    · have hd0 : (u ^ 2).natDegree = 2 * u.natDegree := Polynomial.natDegree_pow u 2
      have hd1 : (Polynomial.X * v ^ 2).natDegree = 2 * v.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      have hdeg_p : p.natDegree = max (2 * u.natDegree) (2 * v.natDegree + 1) := by
        rw [hsp]
        by_cases hlt : 2 * u.natDegree < 2 * v.natDegree + 1
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hd1, max_eq_right (by omega)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd0, max_eq_left (by omega)]
      omega

/-- Exact Frobenius splitting degree bounds for `p.natDegree ≤ 2 * m + 1` (`1 ≤ m`):
`(split0K p).natDegree ≤ m` and `(split1K p).natDegree ≤ m`. -/
theorem splitK_natDegree_le_of_odd {m : ℕ} (hm : 1 ≤ m) {p : K[X]} (hp : p.natDegree ≤ 2 * m + 1) :
    (split0K p).natDegree ≤ m ∧ (split1K p).natDegree ≤ m := by
  set u := split0K p; set v := split1K p
  have hsp : p = u ^ 2 + Polynomial.X * v ^ 2 := frobenius_split_exists_K p
  by_cases hu : u = 0
  · refine ⟨by rw [hu, Polynomial.natDegree_zero]; omega, ?_⟩
    by_cases hv : v = 0
    · rw [hv, Polynomial.natDegree_zero]; omega
    · rw [hu, zero_pow (by decide), zero_add] at hsp
      have hd : p.natDegree = 2 * v.natDegree + 1 := by
        rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      omega
  · by_cases hv : v = 0
    · refine ⟨?_, by rw [hv, Polynomial.natDegree_zero]; omega⟩
      rw [hv, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hd : p.natDegree = 2 * u.natDegree := by
        rw [hsp, Polynomial.natDegree_pow]
      omega
    · have hd0 : (u ^ 2).natDegree = 2 * u.natDegree := Polynomial.natDegree_pow u 2
      have hd1 : (Polynomial.X * v ^ 2).natDegree = 2 * v.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      have hdeg_p : p.natDegree = max (2 * u.natDegree) (2 * v.natDegree + 1) := by
        rw [hsp]
        by_cases hlt : 2 * u.natDegree < 2 * v.natDegree + 1
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hd1, max_eq_right (by omega)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd0, max_eq_left (by omega)]
      omega

/-- Exact partition of `Polynomial.degreeLT K (D_top + 1 + m_box)` into
`top ∈ degreeLT K D_top`, constant term `a₀ ∈ K`, and `X * frobNormMapK x` over `subBoxK`. -/
theorem sum_degreeLT_eq_sum_top_const_subBoxK {D_top m_box : ℕ} (g : K[X] → ℤ) :
    letI : Fintype (Polynomial.degreeLT K (D_top + 1 + m_box)) := fintypeDegreeLTK K (D_top + 1 + m_box)
    letI : Fintype (Polynomial.degreeLT K D_top) := fintypeDegreeLTK K D_top
    (∑ F : Polynomial.degreeLT K (D_top + 1 + m_box), g F.1) =
      ∑ top : Polynomial.degreeLT K D_top, ∑ a₀ : K,
        ∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
          g (top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀ + Polynomial.X * frobNormMapK x) := by
  let _ : Fintype (Polynomial.degreeLT K (D_top + 1 + m_box)) := fintypeDegreeLTK K (D_top + 1 + m_box)
  let _ : Fintype (Polynomial.degreeLT K D_top) := fintypeDegreeLTK K D_top
  let _ : Fintype (Polynomial.degreeLT K (m_box + 1)) := fintypeDegreeLTK K (m_box + 1)
  have hstep1 : (∑ F : Polynomial.degreeLT K (D_top + 1 + m_box), g F.1) =
      ∑ top : Polynomial.degreeLT K D_top, ∑ low : Polynomial.degreeLT K (m_box + 1),
        g (top.1 * Polynomial.X ^ (m_box + 1) + low.1) := by
    rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun (p : Polynomial.degreeLT K D_top × Polynomial.degreeLT K (m_box + 1)) _ =>
        ⟨p.1.1 * Polynomial.X ^ (m_box + 1) + p.2.1, by
          refine Submodule.add_mem _ ?_ ?_
          · by_cases h0 : p.1.1 = 0
            · rw [h0, zero_mul]; exact Submodule.zero_mem _
            · exact mem_degreeLTK_of_natDegree_lt (by
                rw [Polynomial.natDegree_mul h0 (pow_ne_zero _ Polynomial.X_ne_zero),
                  Polynomial.natDegree_X_pow]
                have := natDegree_lt_of_mem_degreeLTK p.1.2 h0; omega)
          · by_cases h0 : p.2.1 = 0
            · rw [h0]; exact Submodule.zero_mem _
            · exact mem_degreeLTK_of_natDegree_lt (by
                have := natDegree_lt_of_mem_degreeLTK p.2.2 h0; omega)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨t₁, l₁⟩ _ ⟨t₂, l₂⟩ _ heq
      have hval : t₁.1 * Polynomial.X ^ (m_box + 1) + l₁.1 = t₂.1 * Polynomial.X ^ (m_box + 1) + l₂.1 :=
        congrArg Subtype.val heq
      have hmod : ∀ (t : K[X]) (l : Polynomial.degreeLT K (m_box + 1)),
          (t * Polynomial.X ^ (m_box + 1) + l.1) %ₘ Polynomial.X ^ (m_box + 1) = l.1 := fun t l => by
        rw [Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_left _ _),
          zero_add, (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr
            (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp l.2)]
      have hl : l₁.1 = l₂.1 := by rw [← hmod t₁.1 l₁, ← hmod t₂.1 l₂, hval]
      have ht : t₁.1 = t₂.1 := mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
        (by rw [hl] at hval; exact add_right_cancel hval)
      exact Prod.ext (Subtype.ext ht) (Subtype.ext hl)
    · intro F _
      set t := F.1 /ₘ Polynomial.X ^ (m_box + 1); set l := F.1 %ₘ Polynomial.X ^ (m_box + 1)
      have hdiv : l + Polynomial.X ^ (m_box + 1) * t = F.1 :=
        Polynomial.modByMonic_add_div F.1 (Polynomial.X ^ (m_box + 1))
      have hlm : l ∈ Polynomial.degreeLT K (m_box + 1) := by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F.1 (Polynomial.monic_X_pow (m_box + 1))
        rwa [Polynomial.degree_X_pow] at this
      have htm : t ∈ Polynomial.degreeLT K D_top := by
        by_cases ht0 : t = 0
        · rw [ht0]; exact Submodule.zero_mem _
        · have hF0 : F.1 ≠ 0 := fun h0 => ht0 (by
            dsimp only [t]; rw [h0, Polynomial.zero_divByMonic])
          have hlt_lt : l.degree < (Polynomial.X ^ (m_box + 1) * t).degree := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
              Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
            exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hlm) (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
          have hFd : F.1.natDegree = (m_box + 1) + t.natDegree := by
            rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt_lt),
              Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
          have hFlt := natDegree_lt_of_mem_degreeLTK F.2 hF0
          exact mem_degreeLTK_of_natDegree_lt (by omega)
      refine ⟨(⟨t, htm⟩, ⟨l, hlm⟩), Finset.mem_univ _, Subtype.ext ?_⟩
      change t * Polynomial.X ^ (m_box + 1) + l = F.1
      rw [mul_comm, add_comm]; exact hdiv
  rw [hstep1]
  refine Finset.sum_congr rfl (fun top _ => ?_)
  have hlow := sum_degreeLT_eq_sum_const_subBoxK (K := K) (m := m_box + 1) (by omega)
    (fun low => g (top.1 * Polynomial.X ^ (m_box + 1) + low))
  simpa only [Nat.add_sub_cancel, add_assoc] using hlow

/-! ## §2. Unified Step-1 Single-Factor CRT Split (Arbitrary `deg A ≤ m`, `m - κ₀ ≤ deg G ≤ m`) -/

/-- Unified infinity sign for Step-1 (and T-dual Step-2) single-factor CRT splits:
selects `evenInfSignK` when `A ≠ 0 ∧ G.natDegree < A.natDegree` and `oddInfSignK` otherwise. -/
noncomputable def step1InfSignK (A G : K[X]) : ℤ :=
  if A ≠ 0 ∧ G.natDegree < A.natDegree then
    evenInfSignK (monicizePolyK A) (Polynomial.C A.leadingCoeff⁻¹ * G)
  else
    oddInfSignK K G.natDegree

theorem abs_step1InfSignK (A G : K[X]) : |step1InfSignK A G| = 1 := by
  unfold step1InfSignK; split_ifs
  · exact abs_evenInfSignK _ _
  · exact abs_oddInfSignK _

/-- Unified single-factor CRT split for Step 1 on `F₀(x) = F₀_base + X * frobNormMapK x`:
works for ANY `F₀_base.natDegree ≤ m`, `u.natDegree ≤ m`, `G ≠ 0`, `m - κ₀ ≤ G.natDegree ≤ m`,
covering both `lc(N) ≠ 1` and `lc(N) = 1` without any dropped sub-boxes. -/
theorem step1_general_single_crt_K {m κ₀ : ℕ} (hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    {F₀_base G u : K[X]} (hF0d : F₀_base.natDegree ≤ m)
    (hGne : G ≠ 0) (hGge : m - κ₀ ≤ G.natDegree) (_hGle : G.natDegree ≤ m)
    (hud : u.natDegree ≤ m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀)) :
    let c := G.leadingCoeff
    let M := monicizePolyK G
    let y := tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₀_base true) x
    let w := tdualShiftK c true u
    muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2) =
      step1InfSignK (F₀_base + u) G * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set c := G.leadingCoeff
  set M := monicizePolyK G
  set y := tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₀_base true) x
  set w := tdualShiftK c true u
  set A := F₀_base + u
  set δ := Polynomial.X * frobNormMapK x
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGne
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hcinv
  have hMm : M.Monic := monicizePolyK_monic hGne
  have hMd : M.natDegree = G.natDegree := monicizePolyK_natDegree hGne
  have hAdeg : A.natDegree ≤ m := (Polynomial.natDegree_add_le _ _).trans (max_le hF0d hud)
  have hδ_deg : δ.natDegree ≤ m - 2 * κ₀ := by
    by_cases h0 : frobNormMapK x = 0
    · dsimp only [δ]; rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · dsimp only [δ]; rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hpb : frobNormMapK y + w = Polynomial.C c⁻¹ * (A + δ) := by
    have h1 := frobNormMapK_tdualAffineK_add_shift c F₀_base u true x
    rw [ite_eq_left rfl] at h1
    dsimp only [y, w, A, δ]; rw [h1]; ring
  have hmu_eq : muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2) =
      muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) := by
    rw [← muK_C_mul hcinv2 ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2)]
    congr 1; rw [hpb, mul_pow, Polynomial.C_pow]
    dsimp only [M, A, δ, c]; unfold monicizePolyK
    rw [mul_pow]; ring
  rw [hmu_eq]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    unfold step1InfSignK
    by_cases hcase : A ≠ 0 ∧ G.natDegree < A.natDegree
    · rw [if_pos hcase]
      set c₀ := A.leadingCoeff
      have hc0 : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcase.1
      set c' := c₀⁻¹ * c
      have hc' : c' ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hc
      set A_mon := monicizePolyK A
      set δ' := Polynomial.C c₀⁻¹ * δ
      have hAmon : A_mon.Monic := monicizePolyK_monic hcase.1
      have hAmd : A_mon.natDegree = A.natDegree := monicizePolyK_natDegree hcase.1
      have hδ'_deg : δ'.natDegree ≤ m - 2 * κ₀ :=
        (Polynomial.natDegree_C_mul_le _ _).trans hδ_deg
      have hG'_eq : Polynomial.C c' * M = Polynomial.C c₀⁻¹ * G := by
        dsimp only [c', M]; unfold monicizePolyK
        rw [map_mul, mul_assoc, ← mul_assoc (Polynomial.C c), ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      have hpb' : Polynomial.C c'⁻¹ * (A_mon + δ') = frobNormMapK y + w := by
        have hc'inv : c'⁻¹ = c⁻¹ * c₀ := by dsimp only [c']; rw [mul_inv_rev, inv_inv]
        have hc0_cancel : Polynomial.C c₀ * Polynomial.C c₀⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        rw [hpb, hc'inv]
        dsimp only [A_mon, δ']; unfold monicizePolyK
        rw [map_mul, mul_add]
        linear_combination (Polynomial.C c⁻¹ * A + Polynomial.C c⁻¹ * δ) * hc0_cancel
      have hcop' : IsCoprime (A_mon + δ') M := by
        have hsc : A_mon + δ' = Polynomial.C c' * (frobNormMapK y + w) := by
          rw [← hpb', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc', map_one, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc').mul_left hcop
      have hmu' : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((A_mon + δ') ^ 2 + Polynomial.X * (Polynomial.C c' * M) ^ 2) := by
        rw [← muK_C_mul (pow_ne_zero 2 (inv_ne_zero hc'))
          ((A_mon + δ') ^ 2 + Polynomial.X * (Polynomial.C c' * M) ^ 2)]
        congr 1; rw [← hpb', mul_pow, mul_pow, Polynomial.C_pow]
        have hcc' : Polynomial.C (c'⁻¹ ^ 2) * Polynomial.C c' ^ 2 = 1 := by
          rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc', one_pow, map_one]
        rw [Polynomial.C_pow] at hcc'
        linear_combination -(Polynomial.X * M ^ 2) * hcc'
      rw [hmu', ← hG'_eq]; rw [← hpb'] at hW ⊢
      exact muK_frob_single_even hAmon hAmd hc' hMm hMd rfl hcase.2 (by omega) hcop' hW
    · rw [if_neg hcase]
      have hAle : A.natDegree ≤ G.natDegree := by
        by_cases hA0 : A = 0
        · rw [hA0, Polynomial.natDegree_zero]; omega
        · push Not at hcase; exact hcase hA0
      have hMpos : 1 ≤ M.natDegree := by rw [hMd]; omega
      have hdeg_le : (frobNormMapK y + w).natDegree ≤ M.natDegree := by
        rw [hpb, hMd]
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_add_le _ _).trans (max_le hAle (by omega)))
      rw [← hMd]
      exact muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

/-! ## §3. Unified Step-1 Sub-Box VdC Bound & Split Builder -/

private noncomputable def step1EvenFrobSqHom30e : (K[X] × K[X]) →+ K[X] where
  toFun x := (Polynomial.X * frobNormMapK x) ^ 2
  map_zero' := by simp [frobNormMapK_zero]
  map_add' x y := by rw [frobNormMapK_add, mul_add, CharTwo.add_sq]

omit [Fintype K] in
theorem quad_step1_even_pullback_anf2_30e {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ)
    (F₀_base F₁ : K[X]) :
    ANFDegreeLeK 2 (fun x : K[X] × K[X] =>
      Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) := by
  have hcomp := anf_comp_addHom (step1EvenFrobSqHom30e (K := K))
    (anf_comp_add_const ((hasANFDegLeTwoK_iff_anfDegreeLeK Φ).mp hΦ) (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2))
  have heq : (fun x : K[X] × K[X] =>
      Φ (step1EvenFrobSqHom30e x + (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2))) =
      (fun x : K[X] × K[X] =>
        Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) := by
    funext x; congr 1
    dsimp only [step1EvenFrobSqHom30e, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [CharTwo.add_sq]; ring
  rwa [← heq]

private noncomputable def step1DegLeMultiFibreRK {L : ℕ} (h : Fin L → K[X]) (F₁ F₀_base R : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ v ∈ fibreShiftsK h,
    let c := (F₁ + v).leadingCoeff
    let M := monicizePolyK (F₁ + v)
    let γ := sqrtK c⁻¹
    let c_aff := tdualCaffK c F₀_base true
    (∏ u ∈ uShiftsAtK h v,
      chiSingleHcanK M (tdualShiftK c true u) (tdualAffineK γ true c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ true c_aff M ((uShiftsAtK h v).image (tdualShiftK c true)) P x)

private theorem abs_step1DegLeMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (F₁ F₀_base R : K[X])
    (x : K[X] × K[X]) : |step1DegLeMultiFibreRK h F₁ F₀_base R x| ≤ 1 := by
  unfold step1DegLeMultiFibreRK; dsimp only
  refine abs_finset_prod_le_one_int_30b (fibreShiftsK h) _ (fun v _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem step1DegLeMultiFibreRK_inv {L : ℕ} {h : Fin L → K[X]} {F₁ F₀_base R : K[X]}
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    step1DegLeMultiFibreRK h F₁ F₀_base R (x.1 + R * t₁, x.2 + R * t₂) =
      step1DegLeMultiFibreRK h F₁ F₀_base R x := by
  unfold step1DegLeMultiFibreRK; dsimp only
  refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·)
    (Finset.prod_congr rfl (fun u _ => by
      rw [tdualAffineK_add_smul]
      exact chiSingleHcanK_periodic (hsqfR v hv) _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)))
    (Finset.prod_congr rfl (fun P hP => by
      have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
      have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      unfold chiMultiPK_tdual
      exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
        (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂)))

/-- Unified Step-1 sub-box VdC bound: for ANY `F₀_base` with `F₀_base.natDegree ≤ m` and ANY good
`F₁` with `∀ v ∈ fibreShiftsK h, F₁ + v ≠ 0 ∧ m - κ₀ ≤ (F₁ + v).natDegree ≤ m`, the sub-box sum
of size `m_box = m - 2 * κ₀` is bounded by `unifStep1EvenVdCRhsK S * q^{m_box}`. -/
theorem step1_deg_le_subBox_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κ₀ j₀ : ℕ} (hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    (hdeg_u : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m)
    {F₁ F₀_base : K[X]} (hF0d : F₀_base.natDegree ≤ m)
    (hF1_good : ∀ v ∈ fibreShiftsK h, F₁ + v ≠ 0 ∧ m - κ₀ ≤ (F₁ + v).natDegree ∧ (F₁ + v).natDegree ≤ m)
    (S : UnifStep1EvenSplitK h F₁ (m - 2 * κ₀) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    let m_box := m - 2 * κ₀
    |((∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
      (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
      signZ2 (Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) : ℤ) : ℝ)| ≤
      unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let m_box := m - 2 * κ₀
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
  have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
  have hPnb_of_mem : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ badShiftPolyK h) := by
    intro P hP hd
    obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
    have hPpr := prime_of_mem_irredSuppK hP
    have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (S.hbadR v hv P hPmem hd))
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁ + v₁ → P ∣ F₁ + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by
      calc v₁ + v₂ = (F₁ + F₁) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))
    then Classical.choose hex else 0
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (monicizePolyK (F₁ + v₁)))).filter (fun P => ¬ (P ∣ S.R)))
               ((irredSuppK (sqfreePartK (monicizePolyK (F₁ + v₂)))).filter (fun P => ¬ (P ∣ S.R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hP1 := Finset.mem_filter.mp h1; have hP2 := Finset.mem_filter.mp h2
    have hPpr := prime_of_mem_irredSuppK hP1.1; have hPmon := monic_of_mem_irredSuppK hP1.1
    have hM1 := monicizePolyK_monic (hF1_good v₁ hv₁).1
    have hM2 := monicizePolyK_monic (hF1_good v₂ hv₂).1
    have hd1 : P ∣ F₁ + v₁ := (monicizePolyK_dvd_iff (hF1_good v₁ hv₁).1).mp
      ((dvd_iff_multK_pos hPmon hPpr hM1.ne_zero).mpr (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP1.1).1))
    have hd2 : P ∣ F₁ + v₂ := (monicizePolyK_dvd_iff (hF1_good v₂ hv₂).1).mp
      ((dvd_iff_multK_pos hPmon hPpr hM2.ne_zero).mpr (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP2.1).1))
    exact hne (hv_uniq P (fun hdb => hP1.2 (S.hbadR v₁ hv₁ P hP1.1 hdb)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => ¬ (P ∣ S.R))) =
      irredSuppK (S.Bs.prod * S.Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ S.Bs.prod * S.Qstar := by
        rcases S.hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP; obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter
      (fun P => ¬ (P ∣ S.R)), vOf P = v := by
    intro v hv P hP; have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + w))) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; rw [dite_eq_left hex]]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (S.hbadR v hv P hm.1 hdb)) (Classical.choose hex) hspec.1 v hv
      ((monicizePolyK_dvd_iff (hF1_good _ hspec.1).1).mp
        ((dvd_iff_multK_pos hPmon hPpr (monicizePolyK_monic (hF1_good _ hspec.1).1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1)))
      ((monicizePolyK_dvd_iff (hF1_good v hv).1).mp
        ((dvd_iff_multK_pos hPmon hPpr (monicizePolyK_monic (hF1_good v hv).1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1)))
  let compγ : K[X] → K := fun P => sqrtK (F₁ + vOf P).leadingCoeff⁻¹
  let compIsTdiv : K[X] → Bool := fun _ => true
  let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK (F₁ + vOf P).leadingCoeff F₀_base true
  let compM : K[X] → K[X] := fun P => monicizePolyK (F₁ + vOf P)
  let compU : K[X] → Finset K[X] := fun P => (uShiftsAtK h (vOf P)).image (tdualShiftK (F₁ + vOf P).leadingCoeff true)
  have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
      compγ P ≠ 0 ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
      (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
    intro P hP
    have hex := S.hsub P hP
    have hspec : vOf P ∈ fibreShiftsK h ∧ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + vOf P))) := by
      dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hne := (hF1_good (vOf P) hspec.1).1
    have hc : (F₁ + vOf P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hcinv : (F₁ + vOf P).leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hc
    have hMm := monicizePolyK_monic hne
    have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
    have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
    refine ⟨fun h0 => hcinv ((sqrtK_eq_zero_iff _).mp h0),
      (dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
      fun hsq => by
        have hm1 : multK (compM P) P = 1 := hmem.2
        have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
        omega,
      Finset.Nonempty.image (Finset.card_pos.mp (uShiftsAtK_card_pos hspec.1)) _,
      Finset.card_image_le.trans (uShiftsAtK_card_le h (vOf P)),
      fun w₁ hw₁ w₂ hw₂ hne' hd => ?_⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
    have hune : u₁ ≠ u₂ := fun h' => hne' (by rw [h'])
    simp only [tdualShiftK, ↓reduceIte] at hd
    rw [← mul_add] at hd
    have hdu : P ∣ u₁ + u₂ := (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
    exact hPnb_of_mem P hP (dvd_trans hdu (dvd_badShiftPolyK_of_ne_uShift hspec.1 hu₁ hu₂ hune))
  let ε : ℤ := ∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, step1InfSignK (F₀_base + u) (F₁ + v)
  have hε1 : |ε| = 1 := by
    unfold ε; rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun v _ => by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => abs_step1InfSignK _ _))
  have hpt : ∀ x ∈ subBoxK α β 0,
      (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
        ε * (step1DegLeMultiFibreRK h F₁ F₀_base S.R x *
          (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
    intro x hx
    have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
      have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
    rw [prod_muK_eq_prod_fibres hinj]
    have hfib_eq : ∀ v ∈ fibreShiftsK h,
        (∏ u ∈ uShiftsAtK h v, muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2)) =
        (∏ u ∈ uShiftsAtK h v, step1InfSignK (F₀_base + u) (F₁ + v)) *
        ((∏ u ∈ uShiftsAtK h v,
            chiSingleHcanK (monicizePolyK (F₁ + v)) (tdualShiftK (F₁ + v).leadingCoeff true u)
              (tdualAffineK (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true) x)) *
         (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => P ∣ S.R),
            chiMultiPK_tdual (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true)
              (monicizePolyK (F₁ + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁ + v).leadingCoeff true)) P x)) *
        (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => ¬ (P ∣ S.R)),
            chiMultiPK_tdual (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true)
              (monicizePolyK (F₁ + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁ + v).leadingCoeff true)) P x) := by
      intro v hv
      have hne := (hF1_good v hv).1
      have hc : (F₁ + v).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      have hsingle : ∀ u ∈ uShiftsAtK h v,
          muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
          step1InfSignK (F₀_base + u) (F₁ + v) *
            chiSingleHcanK (monicizePolyK (F₁ + v)) (tdualShiftK (F₁ + v).leadingCoeff true u)
              (tdualAffineK (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true) x) *
            ∏ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v))),
              chiMultiPK (monicizePolyK (F₁ + v)) {tdualShiftK (F₁ + v).leadingCoeff true u} P
                (tdualAffineK (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true) x) := by
        intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        exact step1_general_single_crt_K hκ1 h2κ hF0d hne
          (hF1_good v hv).2.1 (hF1_good v hv).2.2 (hdeg_u j) hfx
      have hinj_sh : Function.Injective (tdualShiftK (F₁ + v).leadingCoeff true) := fun a b hab => by
        simp only [tdualShiftK, ↓reduceIte] at hab
        exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hab
      have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v))),
          (∏ u ∈ uShiftsAtK h v,
            chiMultiPK (monicizePolyK (F₁ + v)) {tdualShiftK (F₁ + v).leadingCoeff true u} P
              (tdualAffineK (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true) x)) =
          chiMultiPK_tdual (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true)
            (monicizePolyK (F₁ + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁ + v).leadingCoeff true)) P x := fun P _ => by
        unfold chiMultiPK_tdual
        rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (uShiftsAtK_card_pos hv)) _),
          Finset.prod_image (fun a _ b _ hab => hinj_sh hab)]
      rw [Finset.prod_congr rfl hsingle, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_comm, Finset.prod_congr rfl hmerge,
        ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))) (fun P => P ∣ S.R)]
      simp only [mul_assoc]
    have hnonR : (∏ v ∈ fibreShiftsK h,
        ∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => ¬ (P ∣ S.R)),
          chiMultiPK_tdual (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true)
            (monicizePolyK (F₁ + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁ + v).leadingCoeff true)) P x) =
        (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
        chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
      have h1 : (∏ v ∈ fibreShiftsK h,
          ∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => ¬ (P ∣ S.R)),
            chiMultiPK_tdual (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true)
              (monicizePolyK (F₁ + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁ + v).leadingCoeff true)) P x) =
          chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
        unfold chiProdK_tdual; rw [← hunion, Finset.prod_biUnion hdisj]
        exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
          dsimp only [compγ, compIsTdiv, compCaff, compM, compU]; rw [hv_eq v hv P hP]))
      rw [h1, chiProdK_tdual_mul_30b _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
        (list_prod_isCoprime_30b S.hBsQ), chiProdK_tdual_list_prod_30b _ _ _ _ _ x S.hBs_mon S.hBs_pw]
      have hlist : (S.Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod =
          ∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x := by
        rw [← List.prod_ofFn]; congr 1
        exact List.ext_getElem (by simp) (fun i _ _ => by simp)
      rw [hlist]
    rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR]
    have hε_def : (∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, step1InfSignK (F₀_base + u) (F₁ + v)) = ε := rfl
    have hR_def : (∏ v ∈ fibreShiftsK h,
        ((∏ u ∈ uShiftsAtK h v,
            chiSingleHcanK (monicizePolyK (F₁ + v)) (tdualShiftK (F₁ + v).leadingCoeff true u)
              (tdualAffineK (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true) x)) *
         (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => P ∣ S.R),
            chiMultiPK_tdual (sqrtK (F₁ + v).leadingCoeff⁻¹) true (tdualCaffK (F₁ + v).leadingCoeff F₀_base true)
              (monicizePolyK (F₁ + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁ + v).leadingCoeff true)) P x))) =
        step1DegLeMultiFibreRK h F₁ F₀_base S.R x := rfl
    rw [hε_def, hR_def]; ring
  let data : TDualFibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
    fR := step1DegLeMultiFibreRK h F₁ F₀_base S.R,
    compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff, compM := compM, compU := compU,
    hRm := S.hRm, hXR := S.hXR,
    hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := abs_step1DegLeMultiFibreRK_le_one h F₁ F₀_base S.R,
    hfR_inv := step1DegLeMultiFibreRK_inv S.hsqfR,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_γ := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)).1,
    hB_γ := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).1,
    hQ_good := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      obtain ⟨_, h1, h2, h3, h4, h5⟩ := hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)
      exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).2.2.2.2.1 }
  let Ψ : (K[X] × K[X]) → ZMod 2 := fun x =>
    Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)
  have hΨ := quad_step1_even_pullback_anf2_30e hΦ F₀_base F₁
  have hsum_abs : |∑ x ∈ subBoxK α β 0,
      (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
      signZ2 (Ψ x)| = |subBoxTwistedSumK_tdual data Ψ| := by
    have hsum_eq : (∑ x ∈ subBoxK α β 0,
        (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
        signZ2 (Ψ x)) = ε * subBoxTwistedSumK_tdual data Ψ := by
      unfold subBoxTwistedSumK_tdual; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hpt x hx]; dsimp only [data]; ring
    rw [hsum_eq, abs_mul, hε1, one_mul]
  have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
  have hmBox : data.mBox = m_box := hαβ
  dsimp only
  rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
  rw [← Int.cast_abs] at havg
  have havg' : ((|subBoxTwistedSumK_tdual data Ψ| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
  refine havg'.trans_eq ?_
  unfold unifStep1EvenVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
    TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
    TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
  simp only [hmBox]; rfl

/-- Unified Step-1 split builder: constructs `S : UnifStep1EvenSplitK h F₁ (m - 2 * κ₀) j₁` with
`unifStep1EvenVdCRhsK S ≤ vdcPowConst (2 * L) L L / m^A` for ANY good `F₁` (even or odd). -/
theorem build_unifStep1EvenSplit_and_bound {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj1_1 : 1 ≤ j₁) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : 1 + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : K[X]}
    (hF1_good : ∀ v ∈ fibreShiftsK h, F₁ + v ≠ 0 ∧ m - κ₀ ≤ (F₁ + v).natDegree ∧ (F₁ + v).natDegree ≤ m)
    (hsqf0 : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁ + v)).natDegree ≤ hstar)
    (hsm0 : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁ + v)).natDegree ≤ D₀)
    (hnotop : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (F₁ + v),
      ¬ (m - (2 * κ₀ + K_gap) ≤ P.natDegree ∧ P.natDegree ≤ m))
    (hnomid : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (F₁ + v),
      ¬ ((m - (2 * κ₀ + K_gap)) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 1) / 2))
    (hnobad : ¬ HasLargeBadShiftPrimeStep1K h j₁ F₁) :
    ∃ S : UnifStep1EvenSplitK h F₁ (m - 2 * κ₀) j₁,
      unifStep1EvenVdCRhsK S ≤ vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold HasLargeBadShiftPrimeStep1K at hnobad; push Not at hnobad
  have hM_props : ∀ v ∈ fibreShiftsK h,
      (monicizePolyK (F₁ + v)).Monic ∧
      m - κ₀ ≤ (monicizePolyK (F₁ + v)).natDegree ∧
      (monicizePolyK (F₁ + v)).natDegree ≤ m := fun v hv =>
    ⟨monicizePolyK_monic (hF1_good v hv).1,
     by rw [monicizePolyK_natDegree (hF1_good v hv).1]; exact (hF1_good v hv).2.1,
     by rw [monicizePolyK_natDegree (hF1_good v hv).1]; exact (hF1_good v hv).2.2⟩
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (monicizePolyK (F₁ + v))).natDegree ≤ hstar :=
    fun v hv => by rw [sqfullPartK_monicizePolyK (hF1_good v hv).1]; exact hsqf0 v hv
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (monicizePolyK (F₁ + v))).natDegree ≤ D₀ :=
    fun v hv => by rw [j0SmoothSqfK_monicizePolyK j₁ (hF1_good v hv).1]; exact hsm0 v hv
  set mBox := m - 2 * κ₀
  set S_lp := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => j₁ < P.natDegree))
  set U_sm := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => P.natDegree ≤ j₁))
  set R := Polynomial.X * (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v))) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ 1 + L * hstar + L * D₀ := by
    have h1 : (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v))).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _v ∈ fibreShiftsK h, hstar := Finset.sum_le_sum hsqf
        _ = (fibreShiftsK h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter
              (fun P => P.natDegree ≤ j₁), P.natDegree :=
            sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ fibreShiftsK h, D₀ := Finset.sum_le_sum (fun v hv => by
            have hdeg_sm : (j0SmoothSqfK j₁ (monicizePolyK (F₁ + v))).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm]; exact hsm v hv)
        _ = (fibreShiftsK h).card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    calc R.natDegree ≤ (Polynomial.X * ∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Polynomial.natDegree_mul_le
      _ ≤ Polynomial.X.natDegree + (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ 1 + L * hstar + L * D₀ := by rw [Polynomial.natDegree_X]; omega
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨v₁, hv₁, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with h1 | hsm'
    · rcases hPpr.dvd_or_dvd h1 with hX | hsq
      · have hPX : P = Polynomial.X :=
          monic_prime_dvd_prime_eq hPmon Polynomial.monic_X hPpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X) hX
        rw [hPX, Polynomial.natDegree_X] at hPgt; omega
      · obtain ⟨v₂, hv₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
        have hM2 := monicizePolyK_monic (hF1_good v₂ hv₂).1
        have hPw2 : P ^ 2 ∣ monicizePolyK (F₁ + v₂) := by
          unfold sqfullPartK at hPw
          obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
            hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
          subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mpr hQf.2
        by_cases hveq : v₁ = v₂
        · subst hveq
          have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
          have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mp hPw2
          omega
        · have hd1 : P ∣ F₁ + v₁ := (monicizePolyK_dvd_iff (hF1_good v₁ hv₁).1).mp
            ((mem_irredSuppK_iff (monicizePolyK_monic (hF1_good v₁ hv₁).1).ne_zero).mp
              (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
          have hd2 : P ∣ F₁ + v₂ := (monicizePolyK_dvd_iff (hF1_good v₂ hv₂).1).mp (dvd_trans ⟨P, sq P⟩ hPw2)
          have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by
            calc v₁ + v₂ = (F₁ + F₁) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
              _ = _ := by ring
          have hPb : P ∣ badShiftPolyK h := dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hveq)
          have hPin : P ∈ irredSuppK (F₁ + v₁) := by
            rw [← irredSuppK_monicizePolyK (hF1_good v₁ hv₁).1]; exact (mem_irredSuppK_sqfreePartK.mp hPsf).1
          exact hnobad v₁ hv₁ P hPin hPgt hPb
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₁ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact (Polynomial.natDegree_le_of_dvd
      ((mem_irredSuppK_iff (hM_props v hv).1.ne_zero).mp hPsf).2.2 (hM_props v hv).1.ne_zero).trans (hM_props v hv).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf : P ∈ irredSuppK (F₁ + v) := by
      rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact hnotop v hv P hPsf ⟨by dsimp only [mBox] at h1; omega, h2⟩
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf : P ∈ irredSuppK (F₁ + v) := by
        rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]
        exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      exact hnomid v hv P hPsf ⟨by dsimp only [mBox] at h1; omega, by dsimp only [mBox] at h2; omega⟩
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))).filter
            (fun P => j₁ < P.natDegree), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ fibreShiftsK h, m := Finset.sum_le_sum (fun v hv => by
          set M := monicizePolyK (F₁ + v); set Ssf := irredSuppK (sqfreePartK M)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK M).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ M.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK (hM_props v hv).1⟩ (hM_props v hv).1.ne_zero
            _ ≤ m := (hM_props v hv).2.2)
      _ = (fibreShiftsK h).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul_right m (fibreShiftsK_card_le h)
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
    set M := monicizePolyK (F₁ + v₀)
    set Ssf := irredSuppK (sqfreePartK M)
    set S₁ := Ssf.filter (fun P => j₁ < P.natDegree)
    have htot : M.natDegree = (sqfullPartK M).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 : M = sqfreePartK M * sqfullPartK M := monic_eq_sqfreePartK_mul_sqfullPartK (hM_props v₀ hv₀).1
      have h2 : M.natDegree = (sqfreePartK M).natDegree + (sqfullPartK M).natDegree := by
        conv_lhs => rw [h1]
        exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK M).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      omega
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₁ M).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm]; exact hsm v₀ hv₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₁) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega⟩)
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₁)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩)
    have hsqM : (sqfullPartK M).natDegree ≤ hstar := hsqf v₀ hv₀
    have hMd : m - κ₀ ≤ M.natDegree := (hM_props v₀ hv₀).2.1
    have hLh : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
    have hLD : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
    dsimp only [mBox] at hR_sum ⊢; omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by dsimp only [mBox]; omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (mBox - j₁) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifStep1EvenSplitK h F₁ mBox j₁ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon, hXR := dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    hRdeg := by dsimp only [mBox]; omega,
    hbadR := fun v hv P hP hPb => by
      have hPin : P ∈ irredSuppK (F₁ + v) := by
        rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]; exact (mem_irredSuppK_sqfreePartK.mp hP).1
      have hle : P.natDegree ≤ j₁ := by
        by_contra hgt; push Not at hgt; exact hnobad v hv P hPin hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hsqfR := fun v hv => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      dsimp only [mBox] at hle ⊢; omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩
        by_cases hPT : P ∈ T
        · right; right; exact Finset.dvd_prod_of_mem _ hPT
        · right; left; rw [greedyBinPackK_prod]
          exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩)),
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := list_prod_monic_30b (greedyBinPackK_monic hPs_mon)
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ S_lp := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨W, hW, hPW⟩ := ih h2; exact ⟨W, List.mem_cons_of_mem Q hW, hPW⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hS_mon Q (hTsub hQT)) hPpr (hS_pr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ = 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      rw [hsub]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    change (irredSuppK Qstar).card ≤ L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1
      (by change (m - 2 * κ₀) / 16 ≤ mBox - 2 * R.natDegree; dsimp only [mBox]; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by change mBox / 6 - 1 ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact ⟨S, unifStep1EvenVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
    (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
    (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
    hsumB hωm hqj1 hRterm hbr⟩

/-! ## §4. Boundary-Degree Bad Predicates & Step-1 Even / Odd `O(1 / m^A)` Bounds -/

/-- Single-polynomial bad predicate combining degree drop `< dMin` and sqfull/smooth/prime bands. -/
def isBadPolyDegDropBandsK (j₀ hstar D₀ aTop bTop aMid bMid dMin : ℕ) (G : K[X]) : Prop :=
  (G = 0 ∨ G.natDegree < dMin) ∨
  (hstar < (sqfullPartK G).natDegree ∨
   D₀ < (j0SmoothSqfK j₀ G).natDegree ∨
   (∃ P ∈ irredSuppK G, aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
   (∃ P ∈ irredSuppK G, aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))

/-- Boundary-degree bad row predicate for odd `n = 2m + 1` on `MonicDegK K m`
(allowing `(split1K (h j)).natDegree ≤ m`, including degree drop when `lc = 1`). -/
def isBadRowOddDegLeK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  (∃ v ∈ fibreShiftsK h,
    isBadPolyDegDropBandsK j₁ hstar D₀
      (m - (2 * κ₀ + K_gap)) m ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) (m - κ₀) (F₁ + v)) ∨
  HasLargeBadShiftPrimeStep1K h j₁ F₁

/-- Boundary-degree bad column predicate for even `n = 2m` on `MonicDegK K m`
(allowing `(split0K (h j)).natDegree ≤ m`, with degree-drop floor `m - (κ₀ - 1) = m + 1 - κ₀`). -/
def isBadColEvenDegLeK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  (∃ u ∈ uShiftsK h,
    isBadPolyDegDropBandsK j₂ hstar D₀
      (m - (2 * κ₀ + K_gap)) m ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) (m - (κ₀ - 1)) (F₀ + u)) ∨
  HasLargeBadShiftPrimeStep2K h j₂ F₀

/-- **Step 1 Even (`n = 2m`) Good-Row `O(1 / m^A)` Bound for Boundary-Degree Shifts**
(`∀ j, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m`). -/
theorem good_row_even_deg_le_twisted_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj1_1 : 1 ≤ j₁) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : 1 + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenUnifK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  let _ : Fintype (MonicDegK K (2 * κ₀ - 1)) := fintypeMonicDegK K (2 * κ₀ - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  unfold isBadRowEvenUnifK at hgood; push Not at hgood
  obtain ⟨hgood0, hnobad⟩ := hgood
  unfold isBadShiftsDegLTK at hgood0; push Not at hgood0
  have hF1_good : ∀ v ∈ fibreShiftsK h, F₁.1 + v ≠ 0 ∧ m - κ₀ ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree ≤ m := by
    intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hne := (hgood0 _ hv).1.1
    have hlt := natDegree_lt_of_mem_degreeLTK
      (Submodule.add_mem _ F₁.2 (mem_degreeLTK_of_natDegree_lt (hdeg j).2)) hne
    exact ⟨hne, (hgood0 _ hv).1.2, le_of_lt hlt⟩
  obtain ⟨S, hS_le⟩ := build_unifStep1EvenSplit_and_bound hL hκ1 hj1_1 hm_box48 hK1 hjK hKm hE
    hR_sum hpack_fit hqj1 hqK hW16 hqmb16 hF1_good
    (fun v hv => (hgood0 v hv).2.1)
    (fun v hv => (hgood0 v hv).2.2.1)
    (fun v hv P hP ⟨h1, h2⟩ => by have := (hgood0 v hv).2.2.2.1 P hP h1; omega)
    (fun v hv P hP ⟨h1, h2⟩ => by have := (hgood0 v hv).2.2.2.2 P hP h1; omega)
    hnobad
  refine le_trans ?_ hS_le
  let m_box := m - 2 * κ₀
  let α := (m_box + 1) / 2; let β := m_box / 2
  have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 (by omega : 2 * κ₀ < m)
    (fun F₀ => (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
      signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2)))
  have hevenR : (evenPhaseFibreSumK h m Φ F₁.1 : ℝ) =
      ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K,
        ((∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ) := by
    unfold evenPhaseFibreSumK; rw [hpart, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hevenR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K,
          |((∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
            signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : MonicDegK K (2 * κ₀ - 1), ∑ _a₀ : K, unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₀_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hF0d : F₀_base.natDegree ≤ m := by
          dsimp only [F₀_base]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact Polynomial.natDegree_mul_le.trans (by rw [top.2.2, Polynomial.natDegree_X_pow]; dsimp only [m_box]; omega)
        exact step1_deg_le_subBox_avg_le_vdc hinj hκ1 (by omega) (fun j => (hdeg j).1) hF0d hF1_good S hΦ
    _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_monicDegK]
        change ((qK K ^ (2 * κ₀ - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κ₀), ← pow_add,
            show 2 * κ₀ + m_box = m by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κ₀ - 1) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box))
            = unifStep1EvenVdCRhsK S * ((qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]

/-- **Step 1 Odd (`n = 2m + 1`) Good-Row `O(1 / m^A)` Bound for Boundary-Degree Shifts**
(`∀ j, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m`). -/
theorem good_row_odd_deg_le_twisted_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj1_1 : 1 ≤ j₁) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : 1 + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddDegLeK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  let _ : Fintype (Polynomial.degreeLT K (2 * κ₀)) := fintypeDegreeLTK K (2 * κ₀)
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  unfold isBadRowOddDegLeK at hgood; push Not at hgood
  obtain ⟨hgood0, hnobad⟩ := hgood
  unfold isBadPolyDegDropBandsK at hgood0; push Not at hgood0
  have hF1_good : ∀ v ∈ fibreShiftsK h, F₁.1 + v ≠ 0 ∧ m - κ₀ ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree ≤ m := by
    intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hle : (F₁.1 + split1K (h j)).natDegree ≤ m :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_eq F₁.2.2) (hdeg j).2)
    exact ⟨(hgood0 _ hv).1.1, (hgood0 _ hv).1.2, hle⟩
  obtain ⟨S, hS_le⟩ := build_unifStep1EvenSplit_and_bound hL hκ1 hj1_1 hm_box48 hK1 hjK hKm hE
    hR_sum hpack_fit hqj1 hqK hW16 hqmb16 hF1_good
    (fun v hv => (hgood0 v hv).2.1)
    (fun v hv => (hgood0 v hv).2.2.1)
    (fun v hv P hP ⟨h1, h2⟩ => by have := (hgood0 v hv).2.2.2.1 P hP h1; omega)
    (fun v hv P hP ⟨h1, h2⟩ => by have := (hgood0 v hv).2.2.2.2 P hP h1; omega)
    hnobad
  refine le_trans ?_ hS_le
  let m_box := m - 2 * κ₀
  let α := (m_box + 1) / 2; let β := m_box / 2
  have hdim : 2 * κ₀ + 1 + m_box = m + 1 := by dsimp only [m_box]; omega
  have hpart := sum_degreeLT_eq_sum_top_const_subBoxK (K := K) (D_top := 2 * κ₀) (m_box := m_box)
    (fun F₀ => (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
      signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2)))
  have hodd_eq : oddPhaseFibreSumK h m Φ F₁.1 =
      ∑ top : Polynomial.degreeLT K (2 * κ₀), ∑ a₀ : K,
        ∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
    unfold oddPhaseFibreSumK
    have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (g : K[X] → ℤ),
        (letI : Fintype (Polynomial.degreeLT K d₁) := fintypeDegreeLTK K d₁
         ∑ F : Polynomial.degreeLT K d₁, g F.1) =
        (letI : Fintype (Polynomial.degreeLT K d₂) := fintypeDegreeLTK K d₂
         ∑ F : Polynomial.degreeLT K d₂, g F.1) := by
      intro d₁ d₂ hd g; subst hd; rfl
    exact (hcast (m + 1) (2 * κ₀ + 1 + m_box) hdim.symm
      (fun F₀ => (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
        signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2)))).trans hpart
  have hoddR : (oddPhaseFibreSumK h m Φ F₁.1 : ℝ) =
      ∑ top : Polynomial.degreeLT K (2 * κ₀), ∑ a₀ : K,
        ((∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ) := by
    rw [hodd_eq, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hoddR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ (m + 1))]
  calc _ ≤ ∑ top : Polynomial.degreeLT K (2 * κ₀), ∑ a₀ : K,
          |((∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
            signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : Polynomial.degreeLT K (2 * κ₀), ∑ _a₀ : K, unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₀_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hF0d : F₀_base.natDegree ≤ m := by
          dsimp only [F₀_base]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          by_cases h0 : top.1 = 0
          · rw [h0, zero_mul, Polynomial.natDegree_zero]; omega
          · exact Polynomial.natDegree_mul_le.trans (by
              rw [Polynomial.natDegree_X_pow]
              have := natDegree_lt_of_mem_degreeLTK top.2 h0; dsimp only [m_box]; omega)
        exact step1_deg_le_subBox_avg_le_vdc hinj hκ1 (by omega) (fun j => (hdeg j).1) hF0d hF1_good S hΦ
    _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ (m + 1) := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_degreeLTK]
        change ((qK K ^ (2 * κ₀) : ℕ) : ℝ) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κ₀) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ (m + 1) := by
          rw [← pow_succ, ← pow_add, show 2 * κ₀ + 1 + m_box = m + 1 by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κ₀) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box))
            = unifStep1EvenVdCRhsK S * ((qK K : ℝ) ^ (2 * κ₀) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ (m + 1) := by rw [hpow]

end GeneralChar2Field

end GoldbachF2tExp2MovingShiftAux.Part30e
