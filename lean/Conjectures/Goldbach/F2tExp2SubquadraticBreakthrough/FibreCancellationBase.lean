import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.QuadPhaseVdc

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open scoped Classical

section CosetAndTdualBasics

theorem monic_of_ne_zero_F2 {P : F2Poly} (hP : P ≠ 0) : P.Monic := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [Polynomial.Monic]
  rcases f2_eq_zero_or_one P.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

theorem muK_frob_coset_sign_F2 {F_base M : F2Poly} {m_box : ℕ}
    (hMm : M.Monic) (hMd1 : 1 ≤ M.natDegree) (hmbox_le : m_box ≤ M.natDegree)
    (hdeg_sum : F_base.natDegree + m_box ≤ 2 * M.natDegree) :
    ∃ ε : ℤ, |ε| = 1 ∧ ∀ rem : F2Poly, rem ∈ Polynomial.degreeLT F2 m_box →
      ∀ W : F2Poly, IsCoprime (F_base + rem) M → M ^ 2 ∣ (F_base + rem) * W - 1 →
        muK ((F_base + rem) ^ 2 + Polynomial.X * M ^ 2) =
          ε * Char2Chowla.Part1.signZ2 (trK (phiDFK M (F_base + rem) W)) := by
  by_cases hle : F_base.natDegree ≤ M.natDegree
  · refine ⟨oddInfSignK F2 M.natDegree, ?_, fun rem hrem W hcop hW => ?_⟩
    · unfold oddInfSignK; exact abs_signZ2_K _
    · have hF0 : (F_base + rem).natDegree ≤ M.natDegree := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le hle ?_)
        by_cases h0 : rem = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · exact (natDegree_lt_of_mem_degreeLTK hrem h0).le.trans hmbox_le
      exact muK_frob_single_odd hMd1 hF0 hMm rfl hcop hW
  · have hFb_ne : F_base ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hle; omega
    have hFbm : F_base.Monic := monic_of_ne_zero_F2 hFb_ne
    refine ⟨evenInfSignK F_base M, ?_, fun rem hrem W hcop hW => ?_⟩
    · unfold evenInfSignK; exact abs_signZ2_K _
    · have hrem_le : rem.natDegree ≤ m_box := by
        by_cases h0 : rem = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · exact (natDegree_lt_of_mem_degreeLTK hrem h0).le
      have h1 := muK_frob_single_even (c := (1 : F2)) (F₁ := M) hFbm rfl one_ne_zero hMm rfl
        (by simp) (by omega) (by omega) hcop (by simpa using hW)
      simpa using h1

theorem squarefree_mul_of_isCoprime_F2 {A B : F2Poly} (hcop : IsCoprime A B)
    (hA : Squarefree A) (hB : Squarefree B) : Squarefree (A * B) := by
  intro d hd
  by_contra hnu
  have hd0 : d ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_dvd_iff] at hd
    rcases mul_eq_zero.mp hd with h | h
    · exact hA.ne_zero h
    · exact hB.ne_zero h
  obtain ⟨p, hp_irr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
  have hp_pr : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp2 : p * p ∣ A * B := dvd_trans (mul_dvd_mul hpd hpd) hd
  rcases hp_pr.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpA | hpB
  · have hcop_pB : IsCoprime (p * p) B := by
      have hndB : ¬ p ∣ B := fun hpB => hp_pr.not_isUnit (hcop.isUnit_of_dvd' hpA hpB)
      exact (hp_irr.coprime_iff_not_dvd.mpr hndB).mul_left (hp_irr.coprime_iff_not_dvd.mpr hndB)
    exact hp_irr.not_isUnit (hA p (hcop_pB.dvd_of_dvd_mul_right hp2))
  · have hcop_pA : IsCoprime (p * p) A := by
      have hndA : ¬ p ∣ A := fun hpA => hp_pr.not_isUnit (hcop.isUnit_of_dvd' hpA hpB)
      exact (hp_irr.coprime_iff_not_dvd.mpr hndA).mul_left (hp_irr.coprime_iff_not_dvd.mpr hndA)
    exact hp_irr.not_isUnit (hB p (hcop_pA.dvd_of_dvd_mul_left hp2))

theorem muK_X_mul_eq_neg {F : F2Poly} (hnd : ¬ (Polynomial.X ∣ F)) :
    muK (Polynomial.X * F) = -muK F := by
  have hXirr : Irreducible (Polynomial.X : F2Poly) := Polynomial.irreducible_X
  have hXpr : Prime (Polynomial.X : F2Poly) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hXirr
  have hcop : IsCoprime (Polynomial.X : F2Poly) F := hXirr.coprime_iff_not_dvd.mpr hnd
  have hsf_iff : Squarefree (Polynomial.X * F) ↔ Squarefree F := by
    constructor
    · intro h d hd; exact h d (dvd_mul_of_dvd_right hd _)
    · intro hF; exact squarefree_mul_of_isCoprime_F2 hcop hXpr.squarefree hF
  unfold muK
  by_cases hsf : Squarefree F
  · have hF0 : F ≠ 0 := hsf.ne_zero
    have hsf' : Squarefree (Polynomial.X * F) := hsf_iff.mpr hsf
    rw [ite_eq_left hsf', ite_eq_left hsf]
    have hcard :
        (UniqueFactorizationMonoid.normalizedFactors (Polynomial.X * F)).card =
        (UniqueFactorizationMonoid.normalizedFactors F).card + 1 := by
      have hmul := UniqueFactorizationMonoid.normalizedFactors_mul (x := Polynomial.X) (y := F)
        Polynomial.X_ne_zero hF0
      have hXcard : (UniqueFactorizationMonoid.normalizedFactors (Polynomial.X : F2Poly)).card = 1 := by
        have hrel := UniqueFactorizationMonoid.factors_unique
          (f := UniqueFactorizationMonoid.normalizedFactors (Polynomial.X : F2Poly))
          (g := {(Polynomial.X : F2Poly)})
          (fun q hq => UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq)
          (fun q hq => by rw [Multiset.mem_singleton] at hq; rw [hq]; exact hXirr)
          ((UniqueFactorizationMonoid.prod_normalizedFactors (Polynomial.X_ne_zero : (Polynomial.X : F2Poly) ≠ 0)).trans
            (by simp))
        have hce := multiset_rel_card_eq hrel
        simpa using hce
      rw [hmul, Multiset.card_add, hXcard, add_comm]
    rw [normalizedFactors_card_eq_of_inst _ (inferInstance : NormalizationMonoid F2Poly) (Polynomial.X * F),
      normalizedFactors_card_eq_of_inst _ (inferInstance : NormalizationMonoid F2Poly) F,
      hcard, pow_succ]; ring
  · have hnsf' : ¬ Squarefree (Polynomial.X * F) := fun h => hsf (hsf_iff.mp h)
    rw [ite_eq_right hnsf', ite_eq_right hsf, neg_zero]

theorem muK_tdual_type1 {M G : F2Poly} (hnd : ¬ (Polynomial.X ∣ M)) :
    muK (M ^ 2 + Polynomial.X * G ^ 2) = -muK ((Polynomial.X * G) ^ 2 + Polynomial.X * M ^ 2) := by
  have hndF : ¬ (Polynomial.X ∣ M ^ 2 + Polynomial.X * G ^ 2) := by
    intro hd
    have hM2 : Polynomial.X ∣ M ^ 2 := by
      have hrew : M ^ 2 = (M ^ 2 + Polynomial.X * G ^ 2) - Polynomial.X * G ^ 2 := by ring
      rw [hrew]; exact dvd_sub hd (dvd_mul_right _ _)
    have hXpr : Prime (Polynomial.X : F2Poly) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
    exact hnd (hXpr.dvd_of_dvd_pow hM2)
  have hmul : Polynomial.X * (M ^ 2 + Polynomial.X * G ^ 2) = (Polynomial.X * G) ^ 2 + Polynomial.X * M ^ 2 := by
    ring
  have h := muK_X_mul_eq_neg hndF
  rw [hmul] at h
  linarith

theorem muK_tdual_type2 {M Mt G : F2Poly} (hM : M = Polynomial.X * Mt) :
    muK (M ^ 2 + Polynomial.X * G ^ 2) =
      -(if ¬ (Polynomial.X ∣ G) then (1 : ℤ) else 0) * muK (G ^ 2 + Polynomial.X * Mt ^ 2) := by
  have hfac : M ^ 2 + Polynomial.X * G ^ 2 = Polynomial.X * (G ^ 2 + Polynomial.X * Mt ^ 2) := by
    rw [hM]; ring
  rw [hfac]
  by_cases hXG : Polynomial.X ∣ G
  · rw [ite_eq_right (not_not.mpr hXG), neg_zero, zero_mul]
    obtain ⟨Q, rfl⟩ := hXG
    have hsq : Polynomial.X * Polynomial.X ∣ Polynomial.X * ((Polynomial.X * Q) ^ 2 + Polynomial.X * Mt ^ 2) :=
      ⟨Polynomial.X * Q ^ 2 + Mt ^ 2, by ring⟩
    have hnsf : ¬ Squarefree (Polynomial.X * ((Polynomial.X * Q) ^ 2 + Polynomial.X * Mt ^ 2)) :=
      fun h => Polynomial.irreducible_X.not_isUnit (h Polynomial.X hsq)
    unfold muK; rw [ite_eq_right hnsf]
  · rw [ite_eq_left hXG, neg_mul, one_mul]
    have hnd : ¬ (Polynomial.X ∣ G ^ 2 + Polynomial.X * Mt ^ 2) := by
      intro hd
      have hG2 : Polynomial.X ∣ G ^ 2 := by
        have hrew : G ^ 2 = (G ^ 2 + Polynomial.X * Mt ^ 2) - Polynomial.X * Mt ^ 2 := by ring
        rw [hrew]; exact dvd_sub hd (dvd_mul_right _ _)
      have hXpr : Prime (Polynomial.X : F2Poly) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
      exact hXG (hXpr.dvd_of_dvd_pow hG2)
    exact muK_X_mul_eq_neg hnd

theorem abs_sum_degreeLT_le_subBox_avg {m m_box : ℕ} (hle : m_box ≤ m)
    (g : F2Poly → ℤ) (B : ℝ)
    (hsub : ∀ top : Polynomial.degreeLT F2 (m - m_box),
      (|∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) (splitPairK (top.1 * Polynomial.X ^ m_box)),
          g (frobNormMapK x)| : ℝ) ≤ B * (2 : ℝ) ^ m_box) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (|∑ u : Polynomial.degreeLT F2 m, g u.1| : ℝ) / (2 : ℝ) ^ m ≤ B := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  let _ : Fintype (Polynomial.degreeLT F2 (m - m_box)) := fintypeDegreeLTK F2 (m - m_box)
  set α := (m_box + 1) / 2
  set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  let _ : Fintype (Polynomial.degreeLT F2 m_box) := fintypeDegreeLTK F2 m_box
  let mkU : Polynomial.degreeLT F2 (m - m_box) × Polynomial.degreeLT F2 m_box → Polynomial.degreeLT F2 m :=
    fun p => ⟨p.1.1 * Polynomial.X ^ m_box + p.2.1, by
      rw [Polynomial.mem_degreeLT]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · by_cases h0 : p.1.1 = 0
        · rw [h0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree (mul_ne_zero h0 (pow_ne_zero m_box Polynomial.X_ne_zero)),
            Polynomial.natDegree_mul h0 (pow_ne_zero m_box Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
          have hlt := natDegree_lt_of_mem_degreeLTK p.1.2 h0
          exact WithBot.coe_lt_coe.mpr (show p.1.1.natDegree + m_box < m by omega)
      · exact (Polynomial.mem_degreeLT.mp p.2.2).trans_le (WithBot.coe_le_coe.mpr hle)⟩
  have hbij : (∑ u : Polynomial.degreeLT F2 m, g u.1) =
      ∑ top : Polynomial.degreeLT F2 (m - m_box),
        ∑ rem : Polynomial.degreeLT F2 m_box, g (top.1 * Polynomial.X ^ m_box + rem.1) := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij (fun p _ => mkU p) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨t1, r1⟩ _ ⟨t2, r2⟩ _ heq
      have hv : t1.1 * Polynomial.X ^ m_box + r1.1 = t2.1 * Polynomial.X ^ m_box + r2.1 :=
        congrArg Subtype.val heq
      have hmod : ∀ (t : F2Poly) (r : Polynomial.degreeLT F2 m_box),
          (t * Polynomial.X ^ m_box + r.1) %ₘ Polynomial.X ^ m_box = r.1 := fun t r => by
        rw [Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow m_box)).mpr (dvd_mul_left _ _),
          zero_add, (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow m_box)).mpr
            (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r.2)]
      have hr : r1.1 = r2.1 := by rw [← hmod t1.1 r1, ← hmod t2.1 r2, hv]
      have ht : t1.1 = t2.1 := mul_right_cancel₀ (pow_ne_zero m_box Polynomial.X_ne_zero)
        (by rw [hr] at hv; exact add_right_cancel hv)
      exact Prod.ext (Subtype.ext ht) (Subtype.ext hr)
    · intro u _
      set t := u.1 /ₘ Polynomial.X ^ m_box
      set r := u.1 %ₘ Polynomial.X ^ m_box
      have hdiv := Polynomial.modByMonic_add_div u.1 (Polynomial.X ^ m_box)
      have hrm : r ∈ Polynomial.degreeLT F2 m_box := by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt u.1 (Polynomial.monic_X_pow m_box)
        rwa [Polynomial.degree_X_pow] at this
      have htm : t ∈ Polynomial.degreeLT F2 (m - m_box) := by
        rw [Polynomial.mem_degreeLT]
        by_cases ht0 : t = 0
        · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree ht0]
          have hlt_r : r.degree < (Polynomial.X ^ m_box * t).degree := by
            refine (Polynomial.degree_modByMonic_lt u.1 (Polynomial.monic_X_pow m_box)).trans_le ?_
            rw [Polynomial.degree_X_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero m_box Polynomial.X_ne_zero) ht0),
              Polynomial.natDegree_mul (pow_ne_zero m_box Polynomial.X_ne_zero) ht0,
              Polynomial.natDegree_X_pow]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
          have hu0 : u.1 ≠ 0 := fun h0 => ht0 (by dsimp only [t]; rw [h0, Polynomial.zero_divByMonic])
          have hdu : u.1.natDegree = (Polynomial.X ^ m_box * t).natDegree := by
            have hdeg := Polynomial.degree_add_eq_right_of_degree_lt hlt_r
            rw [hdiv] at hdeg
            exact Polynomial.natDegree_eq_of_degree_eq hdeg
          rw [Polynomial.natDegree_mul (pow_ne_zero m_box Polynomial.X_ne_zero) ht0,
            Polynomial.natDegree_X_pow] at hdu
          have hult := natDegree_lt_of_mem_degreeLTK u.2 hu0
          exact WithBot.coe_lt_coe.mpr (show t.natDegree < m - m_box by omega)
      refine ⟨(⟨t, htm⟩, ⟨r, hrm⟩), Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only [mkU]; rw [mul_comm, add_comm]; exact hdiv
  have hbox_eq : ∀ top : Polynomial.degreeLT F2 (m - m_box),
      (∑ rem : Polynomial.degreeLT F2 m_box, g (top.1 * Polynomial.X ^ m_box + rem.1)) =
        ∑ x ∈ subBoxK α β (splitPairK (top.1 * Polynomial.X ^ m_box)), g (frobNormMapK x) := fun top => by
    refine Finset.sum_bij (fun rem _ => splitPairK (top.1 * Polynomial.X ^ m_box) + splitPairK rem.1)
      ?_ ?_ ?_ ?_
    · intro rem _
      have hmem0 : splitPairK rem.1 ∈ subBoxK α β 0 :=
        (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr (by rw [frobNormMapK_splitPairK, hαβ]; exact rem.2)
      rw [mem_subBoxK_iff] at hmem0 ⊢
      have h1 : (splitPairK (top.1 * Polynomial.X ^ m_box) + splitPairK rem.1).1 +
          (splitPairK (top.1 * Polynomial.X ^ m_box)).1 = (splitPairK rem.1).1 := by
        simp only [Prod.fst_add]
        calc _ = (splitPairK rem.1).1 +
              ((splitPairK (top.1 * Polynomial.X ^ m_box)).1 + (splitPairK (top.1 * Polynomial.X ^ m_box)).1) := by ring
          _ = _ := by rw [add_self_polyK, add_zero]
      have h2 : (splitPairK (top.1 * Polynomial.X ^ m_box) + splitPairK rem.1).2 +
          (splitPairK (top.1 * Polynomial.X ^ m_box)).2 = (splitPairK rem.1).2 := by
        simp only [Prod.snd_add]
        calc _ = (splitPairK rem.1).2 +
              ((splitPairK (top.1 * Polynomial.X ^ m_box)).2 + (splitPairK (top.1 * Polynomial.X ^ m_box)).2) := by ring
          _ = _ := by rw [add_self_polyK, add_zero]
      simpa only [h1, h2, Prod.fst_zero, Prod.snd_zero, add_zero] using hmem0
    · intro r1 _ r2 _ heq
      have hsp := add_left_cancel heq
      exact Subtype.ext (by rw [← frobNormMapK_splitPairK r1.1, ← frobNormMapK_splitPairK r2.1, hsp])
    · intro x hx
      rw [mem_subBoxK_iff] at hx
      set δp : F2Poly × F2Poly := (x.1 + (splitPairK (top.1 * Polynomial.X ^ m_box)).1,
        x.2 + (splitPairK (top.1 * Polynomial.X ^ m_box)).2)
      have hδ0 : δp ∈ subBoxK α β 0 := by rw [mem_subBoxK_iff]; simpa [δp] using hx
      have hrm : frobNormMapK δp ∈ Polynomial.degreeLT F2 m_box := by
        rw [← hαβ]; exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal δp).mp hδ0
      refine ⟨⟨frobNormMapK δp, hrm⟩, Finset.mem_univ _, ?_⟩
      rw [splitPairK_frobNormMapK]
      apply Prod.ext
      · simp only [Prod.fst_add, δp]
        calc _ = x.1 + ((splitPairK (top.1 * Polynomial.X ^ m_box)).1 +
              (splitPairK (top.1 * Polynomial.X ^ m_box)).1) := by ring
          _ = x.1 := by rw [add_self_polyK, add_zero]
      · simp only [Prod.snd_add, δp]
        calc _ = x.2 + ((splitPairK (top.1 * Polynomial.X ^ m_box)).2 +
              (splitPairK (top.1 * Polynomial.X ^ m_box)).2) := by ring
          _ = x.2 := by rw [add_self_polyK, add_zero]
    · intro rem _
      rw [frobNormMapK_add, frobNormMapK_splitPairK, frobNormMapK_splitPairK]
  have hbijR : (∑ u : Polynomial.degreeLT F2 m, (g u.1 : ℝ)) =
      ∑ top : Polynomial.degreeLT F2 (m - m_box),
        ∑ x ∈ subBoxK α β (splitPairK (top.1 * Polynomial.X ^ m_box)), (g (frobNormMapK x) : ℝ) := by
    have hZ : (∑ u : Polynomial.degreeLT F2 m, g u.1) =
        ∑ top : Polynomial.degreeLT F2 (m - m_box),
          ∑ x ∈ subBoxK α β (splitPairK (top.1 * Polynomial.X ^ m_box)), g (frobNormMapK x) := by
      rw [hbij]; exact Finset.sum_congr rfl (fun top _ => hbox_eq top)
    exact_mod_cast hZ
  rw [hbijR, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  calc |∑ top : Polynomial.degreeLT F2 (m - m_box),
          ∑ x ∈ subBoxK α β (splitPairK (top.1 * Polynomial.X ^ m_box)), (g (frobNormMapK x) : ℝ)|
      ≤ ∑ top : Polynomial.degreeLT F2 (m - m_box),
          |∑ x ∈ subBoxK α β (splitPairK (top.1 * Polynomial.X ^ m_box)), (g (frobNormMapK x) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _top : Polynomial.degreeLT F2 (m - m_box), B * (2 : ℝ) ^ m_box :=
        Finset.sum_le_sum (fun top _ => hsub top)
    _ = B * (2 : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul]
        have hq : qK F2 = 2 := by unfold qK; norm_num
        rw [hq, Nat.cast_pow, Nat.cast_ofNat, mul_comm _ (B * _), mul_assoc, ← pow_add,
          Nat.add_sub_of_le hle]

theorem sum_subBoxK_tdual_eq {α β : ℕ} (x0 : F2Poly × F2Poly) (H : (F2Poly × F2Poly) → ℤ) :
    (∑ x ∈ subBoxK α β x0, H (Polynomial.X * x.2, x.1)) =
      ∑ x' ∈ subBoxK (β + 1) α (Polynomial.X * x0.2, x0.1),
        (if Polynomial.X ∣ x'.1 then (1 : ℤ) else 0) * H x' := by
  rw [show (∑ x' ∈ subBoxK (β + 1) α (Polynomial.X * x0.2, x0.1),
      (if Polynomial.X ∣ x'.1 then (1 : ℤ) else 0) * H x') =
      ∑ x' ∈ (subBoxK (β + 1) α (Polynomial.X * x0.2, x0.1)).filter (fun x' => Polynomial.X ∣ x'.1),
        H x' by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun x' _ => by split_ifs <;> simp)]
  refine Finset.sum_bij (fun x _ => (Polynomial.X * x.2, x.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [mem_subBoxK_iff] at hx
    refine Finset.mem_filter.mpr ⟨mem_subBoxK_iff.mpr ⟨?_, hx.1⟩, dvd_mul_right _ _⟩
    have hadd : Polynomial.X * x.2 + Polynomial.X * x0.2 = Polynomial.X * (x.2 + x0.2) := by ring
    rw [hadd, Polynomial.mem_degreeLT]
    by_cases h0 : x.2 + x0.2 = 0
    · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero h0),
        Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have hlt := natDegree_lt_of_mem_degreeLTK hx.2 h0
      exact WithBot.coe_lt_coe.mpr (show 1 + (x.2 + x0.2).natDegree < β + 1 by omega)
  · intro x1 _ x2 _ heq
    have h1 : x1.1 = x2.1 := congrArg Prod.snd heq
    have h2 : x1.2 = x2.2 := mul_left_cancel₀ Polynomial.X_ne_zero (congrArg Prod.fst heq)
    exact Prod.ext h1 h2
  · intro x' hx'
    have hmem := mem_subBoxK_iff.mp (Finset.mem_filter.mp hx').1
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hx').2
    refine ⟨(x'.2, b), mem_subBoxK_iff.mpr ⟨hmem.2, ?_⟩, Prod.ext hb.symm rfl⟩
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : b + x0.2 = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      have hXmul : x'.1 + Polynomial.X * x0.2 = Polynomial.X * (b + x0.2) := by rw [hb]; ring
      have hlt := natDegree_lt_of_mem_degreeLTK (hXmul ▸ hmem.1) (mul_ne_zero Polynomial.X_ne_zero h0)
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X] at hlt
      exact WithBot.coe_lt_coe.mpr (show (b + x0.2).natDegree < β by omega)

theorem exists_qstar_subset (S : Finset F2Poly) {T D : ℕ}
    (hD : ∀ P ∈ S, P.natDegree ≤ D) (hT : T ≤ ∑ P ∈ S, P.natDegree) :
    ∃ Q ⊆ S, T ≤ (∑ P ∈ Q, P.natDegree) ∧ (∑ P ∈ Q, P.natDegree) ≤ T + D := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hT
    exact ⟨∅, Subset.rfl, by simp [hT], by simp⟩
  | insert a s ha ih =>
    have hsum_ins : ∑ P ∈ insert a s, P.natDegree = a.natDegree + ∑ P ∈ s, P.natDegree :=
      Finset.sum_insert ha
    by_cases hsT : T ≤ ∑ P ∈ s, P.natDegree
    · obtain ⟨Q, hQs, hlo, hhi⟩ := ih (fun P hP => hD P (Finset.mem_insert_of_mem hP)) hsT
      exact ⟨Q, hQs.trans (Finset.subset_insert a s), hlo, hhi⟩
    · have haD : a.natDegree ≤ D := hD a (Finset.mem_insert_self a s)
      exact ⟨insert a s, Subset.rfl, hT, by omega⟩

end CosetAndTdualBasics

section UnifiedFibreCancellation

structure GoodFibreTuple (K m J0 : ℕ) (M w : Fin K → F2Poly) : Prop where
  hK1 : 1 ≤ K
  hJ0 : 20 * (61 * K + 5) ≤ J0
  hm : 400 * K * J0 ≤ m
  hM_mon : ∀ k, (M k).Monic
  hM_lo : ∀ k, m - J0 ≤ (M k).natDegree
  hM_hi : ∀ k, (M k).natDegree ≤ m
  hw_deg : ∀ k, (w k).natDegree ≤ m
  hsqf : ∀ k, (sqfullPartK (M k)).natDegree ≤ J0
  hsmooth : ∀ k, (j0SmoothSqfK J0 (M k)).natDegree ≤ m / (40 * K)
  hmaxP : ∀ k, ∀ P ∈ irredSuppK (M k), P.natDegree < m - 4 * J0
  hnoncoll : ∀ k1 k2, M k1 ≠ M k2 → ∀ P, Irreducible P → J0 < P.natDegree → ¬ (P ∣ M k1 ∧ P ∣ M k2)
  hshift : ∀ k1 k2, k1 ≠ k2 → M k1 = M k2 → w k1 ≠ w k2 ∧ (w k1 + w k2).natDegree ≤ J0

noncomputable def commonR {K : ℕ} (J0 : ℕ) (M : Fin K → F2Poly) : F2Poly :=
  Polynomial.X ^ 2 * (∏ k : Fin K, sqfullPartK (M k)) * (∏ k : Fin K, j0SmoothSqfK J0 (M k))

theorem commonR_monic {K : ℕ} (J0 : ℕ) (M : Fin K → F2Poly) :
    (commonR J0 M).Monic := by
  unfold commonR
  refine ((Polynomial.monic_X_pow 2).mul (Polynomial.monic_prod_of_monic _ _ (fun k _ =>
    sqfullPartK_monic (M k)))).mul (Polynomial.monic_prod_of_monic _ _ (fun k _ => ?_))
  unfold j0SmoothSqfK
  exact Polynomial.monic_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)

theorem commonR_deg_le {K m J0 : ℕ} {M w : Fin K → F2Poly} (hg : GoodFibreTuple K m J0 M w) :
    (commonR J0 M).natDegree ≤ m / 30 := by
  have hm1 : (Polynomial.X ^ 2 : F2Poly).Monic := Polynomial.monic_X_pow 2
  have hm2 : (∏ k : Fin K, sqfullPartK (M k)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => sqfullPartK_monic (M k))
  have hjm : ∀ k : Fin K, (j0SmoothSqfK J0 (M k)).Monic := fun k => by
    unfold j0SmoothSqfK
    exact Polynomial.monic_prod_of_monic _ (fun P => P) (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
  have hm3 : (∏ k : Fin K, j0SmoothSqfK J0 (M k)).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ (fun k => j0SmoothSqfK J0 (M k)) (fun k _ => hjm k)
  unfold commonR
  rw [Polynomial.natDegree_mul (hm1.mul hm2).ne_zero hm3.ne_zero,
    Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero,
    Polynomial.natDegree_X_pow,
    Polynomial.natDegree_prod_of_monic Finset.univ (fun k => sqfullPartK (M k)) (fun k _ => sqfullPartK_monic (M k)),
    Polynomial.natDegree_prod_of_monic Finset.univ (fun k => j0SmoothSqfK J0 (M k)) (fun k _ => hjm k)]
  have h1 : (∑ k : Fin K, (sqfullPartK (M k)).natDegree) ≤ K * J0 := by
    calc _ ≤ ∑ _k : Fin K, J0 := Finset.sum_le_sum (fun k _ => hg.hsqf k)
      _ = K * J0 := by simp
  have h2 : (∑ k : Fin K, (j0SmoothSqfK J0 (M k)).natDegree) ≤ K * (m / (40 * K)) := by
    calc _ ≤ ∑ _k : Fin K, (m / (40 * K)) := Finset.sum_le_sum (fun k _ => hg.hsmooth k)
      _ = K * (m / (40 * K)) := by simp
  have h3 : K * (m / (40 * K)) ≤ m / 40 := by
    have h40 : 40 * (K * (m / (40 * K))) ≤ m := by
      have := Nat.mul_div_le m (40 * K); linarith
    omega
  have hK1 := hg.hK1; have hJ0 := hg.hJ0; have hm := hg.hm
  have h400KJ : 400 * (K * J0) ≤ m := by linarith
  have h400J : 400 * J0 ≤ m := le_trans (by nlinarith) hm
  omega

theorem sqfullPartK_dvd_commonR {K : ℕ} (J0 : ℕ) (M : Fin K → F2Poly) (k : Fin K) :
    sqfullPartK (M k) ∣ commonR J0 M := by
  unfold commonR
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _) _

theorem X_sq_dvd_commonR {K : ℕ} (J0 : ℕ) (M : Fin K → F2Poly) :
    Polynomial.X ^ 2 ∣ commonR J0 M := by
  unfold commonR
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem X_mul_sqfullPartK_divX_dvd_commonR {K : ℕ} (J0 : ℕ) (M : Fin K → F2Poly) (k : Fin K)
    {Mt : F2Poly} (hM : M k = Polynomial.X * Mt) (hMtm : Mt.Monic) :
    Polynomial.X * sqfullPartK Mt ∣ commonR J0 M := by
  have hXpr : Prime (Polynomial.X : F2Poly) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
  have hM0 : M k ≠ 0 := by rw [hM]; exact mul_ne_zero Polynomial.X_ne_zero hMtm.ne_zero
  -- Every prime P != X has multK Mt P = multK (M k) P; for P = X, multK (M k) X = multK Mt X + 1.
  -- Split sqfullPartK Mt into X-part and non-X-part:
  set SMt := (irredSuppK Mt).filter (fun P => 2 ≤ multK Mt P)
  set SMt_noX := SMt.filter (fun P => P ≠ Polynomial.X)
  have hnoX_dvd : (∏ P ∈ SMt_noX, P ^ multK Mt P) ∣ sqfullPartK (M k) := by
    have hsub : SMt_noX ⊆ (irredSuppK (M k)).filter (fun P => 2 ≤ multK (M k) P) := by
      intro P hP
      have h1 := Finset.mem_filter.mp hP
      have h2 := Finset.mem_filter.mp h1.1
      have hPm := monic_of_mem_irredSuppK h2.1
      have hPpr := prime_of_mem_irredSuppK h2.1
      have hPMt := (dvd_iff_multK_pos hPm hPpr hMtm.ne_zero).mpr (multK_pos_of_mem_irredSuppK h2.1)
      have hmult_eq : multK (M k) P = multK Mt P := by
        have hle1 : multK Mt P ≤ multK (M k) P := by
          rw [← pow_dvd_iff_multK_le hPm hPpr hM0]
          exact dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero _).mpr le_rfl) (hM ▸ dvd_mul_left Mt _)
        have hle2 : multK (M k) P ≤ multK Mt P := by
          rw [← pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero]
          have hd : P ^ multK (M k) P ∣ Polynomial.X * Mt :=
            hM ▸ (pow_dvd_iff_multK_le hPm hPpr hM0 (multK (M k) P)).mpr le_rfl
          have hcop : IsCoprime (P ^ multK (M k) P) Polynomial.X :=
            (hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hdX =>
              h1.2 (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPpr hXpr hdX))).pow_left
          exact hcop.dvd_of_dvd_mul_left hd
        omega
      exact Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hM0).mpr ⟨hPm, hPpr.irreducible,
        dvd_trans hPMt (hM ▸ dvd_mul_left Mt _)⟩, by omega⟩
    have heq_f : ∀ P ∈ SMt_noX, P ^ multK Mt P = P ^ multK (M k) P := fun P hP => by
      have h1 := Finset.mem_filter.mp hP
      have h2 := Finset.mem_filter.mp h1.1
      have hPm := monic_of_mem_irredSuppK h2.1
      have hPpr := prime_of_mem_irredSuppK h2.1
      have hle1 : multK Mt P ≤ multK (M k) P := by
        rw [← pow_dvd_iff_multK_le hPm hPpr hM0]
        exact dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero _).mpr le_rfl) (hM ▸ dvd_mul_left Mt _)
      have hle2 : multK (M k) P ≤ multK Mt P := by
        rw [← pow_dvd_iff_multK_le hPm hPpr hMtm.ne_zero]
        have hd : P ^ multK (M k) P ∣ Polynomial.X * Mt :=
          hM ▸ (pow_dvd_iff_multK_le hPm hPpr hM0 (multK (M k) P)).mpr le_rfl
        have hcop : IsCoprime (P ^ multK (M k) P) Polynomial.X :=
          (hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hdX =>
            h1.2 (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPpr hXpr hdX))).pow_left
        exact hcop.dvd_of_dvd_mul_left hd
      congr 1; omega
    rw [Finset.prod_congr rfl heq_f]
    unfold sqfullPartK
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  by_cases hXmem : Polynomial.X ∈ SMt
  · -- X^2 ∣ Mt so X^3 ∣ M k, hence X * (X^{multK Mt X}) = X^{multK (M k) X} ∣ sqfullPartK (M k)
    have hXmult : multK (M k) Polynomial.X = multK Mt Polynomial.X + 1 := by
      have hle1 : multK Mt Polynomial.X + 1 ≤ multK (M k) Polynomial.X := by
        rw [← pow_dvd_iff_multK_le Polynomial.monic_X hXpr hM0, pow_succ', hM]
        exact mul_dvd_mul_left _ ((pow_dvd_iff_multK_le Polynomial.monic_X hXpr hMtm.ne_zero _).mpr le_rfl)
      have hle2 : multK (M k) Polynomial.X ≤ multK Mt Polynomial.X + 1 := by
        have hd0 := (pow_dvd_iff_multK_le Polynomial.monic_X hXpr hM0 (multK (M k) Polynomial.X)).mpr le_rfl
        have hpos : 1 ≤ multK (M k) Polynomial.X := by omega
        have hd : Polynomial.X * Polynomial.X ^ (multK (M k) Polynomial.X - 1) ∣ Polynomial.X * Mt := by
          rw [← pow_succ', show (multK (M k) Polynomial.X - 1) + 1 = multK (M k) Polynomial.X by omega, ← hM]
          exact hd0
        have hd' : Polynomial.X ^ (multK (M k) Polynomial.X - 1) ∣ Mt :=
          (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hd
        have := (pow_dvd_iff_multK_le Polynomial.monic_X hXpr hMtm.ne_zero _).mp hd'
        omega
      omega
    have hsq_eq : Polynomial.X * sqfullPartK Mt =
        Polynomial.X ^ multK (M k) Polynomial.X * ∏ P ∈ SMt_noX, P ^ multK Mt P := by
      unfold sqfullPartK
      rw [← Finset.mul_prod_erase SMt (fun P => P ^ multK Mt P) hXmem, ← mul_assoc, ← pow_succ', ← hXmult]
      congr 2; ext P; simp [SMt_noX, Finset.mem_erase, and_comm]
    rw [hsq_eq]
    have hX_in : Polynomial.X ∈ (irredSuppK (M k)).filter (fun P => 2 ≤ multK (M k) P) := by
      have h2 := (Finset.mem_filter.mp hXmem).2
      exact Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hM0).mpr
        ⟨Polynomial.monic_X, Polynomial.irreducible_X, hM ▸ dvd_mul_right _ _⟩, by omega⟩
    have hcop_X : IsCoprime (Polynomial.X ^ multK (M k) Polynomial.X) (∏ P ∈ SMt_noX, P ^ multK Mt P) := by
      refine IsCoprime.prod_right (fun P hP => ?_)
      have h1 := Finset.mem_filter.mp hP
      have h2 := Finset.mem_filter.mp h1.1
      have hPm := monic_of_mem_irredSuppK h2.1
      have hPpr := prime_of_mem_irredSuppK h2.1
      exact ((Polynomial.irreducible_X.coprime_iff_not_dvd.mpr (fun hd =>
        h1.2 (monic_prime_dvd_prime_eq Polynomial.monic_X hPm hXpr hPpr hd).symm)).pow_left).pow_right
    have hdvd_sqf : Polynomial.X ^ multK (M k) Polynomial.X * ∏ P ∈ SMt_noX, P ^ multK Mt P ∣ sqfullPartK (M k) :=
      hcop_X.mul_dvd (Finset.dvd_prod_of_mem (fun P => P ^ multK (M k) P) hX_in) hnoX_dvd
    exact dvd_trans hdvd_sqf (sqfullPartK_dvd_commonR J0 M k)
  · have hSMt_eq : SMt = SMt_noX := by
      ext P; simp only [SMt_noX, Finset.mem_filter, iff_self_and]
      intro hP hPX; exact hXmem (hPX ▸ hP)
    have hsq_eq : sqfullPartK Mt = ∏ P ∈ SMt_noX, P ^ multK Mt P := by
      unfold sqfullPartK; rw [← hSMt_eq]
    rw [hsq_eq]
    unfold commonR
    have h1 : (Polynomial.X : F2Poly) ∣ (Polynomial.X : F2Poly) ^ 2 := ⟨Polynomial.X, sq _⟩
    have h2 : (∏ P ∈ SMt_noX, P ^ multK Mt P) ∣ ∏ j : Fin K, sqfullPartK (M j) :=
      dvd_trans hnoX_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h2) _

theorem prime_gt_J0_of_not_dvd_commonR {K : ℕ} {J0 : ℕ} {M : Fin K → F2Poly}
    {k : Fin K} {P : F2Poly} (hP : P ∈ irredSuppK (sqfreePartK (M k)))
    (hnd : ¬ (P ∣ commonR J0 M)) :
    J0 < P.natDegree ∧ P ≠ Polynomial.X := by
  have hPm := monic_of_mem_irredSuppK hP
  have hPpr := prime_of_mem_irredSuppK hP
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    apply hnd
    unfold commonR
    refine dvd_mul_of_dvd_right (dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))) _
    unfold j0SmoothSqfK
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hP, hle⟩)
  · intro hPX
    apply hnd
    rw [hPX]
    exact dvd_trans ⟨Polynomial.X, sq _⟩ (X_sq_dvd_commonR J0 M)

theorem finset_prod_monic_primes_irredSuppK {S : Finset F2Poly}
    (hmon : ∀ P ∈ S, P.Monic) (hpr : ∀ P ∈ S, Prime P) :
    irredSuppK (∏ P ∈ S, P) = S ∧ Squarefree (∏ P ∈ S, P) := by
  have hprodm : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S (fun P => P) hmon
  have hirr : irredSuppK (∏ P ∈ S, P) = S := by
    ext P; simp only [mem_irredSuppK_iff hprodm.ne_zero]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
      have hex : ∀ s : Finset F2Poly, P ∣ ∏ Q ∈ s, Q → ∃ Q ∈ s, P ∣ Q := fun s => by
        induction s using Finset.induction_on with
        | empty => intro h; exact absurd (isUnit_of_dvd_one h) hPpr.not_isUnit
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]; intro h
          rcases hPpr.dvd_or_dvd h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨Q, hQ, hPQ⟩ := ih h2; exact ⟨Q, Finset.mem_insert_of_mem hQ, hPQ⟩
      obtain ⟨Q, hQ, hPQ⟩ := hex S hdvd
      rw [monic_prime_dvd_prime_eq hPm (hmon Q hQ) hPpr (hpr Q hQ) hPQ]
      exact hQ
    · intro hP
      exact ⟨hmon P hP, (hpr P hP).irreducible, Finset.dvd_prod_of_mem id hP⟩
  have hsf : Squarefree (∏ P ∈ S, P) := by
    clear hprodm hirr
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ham := hmon a (Finset.mem_insert_self a s)
      have hapr := hpr a (Finset.mem_insert_self a s)
      have hsm : ∀ Q ∈ s, Q.Monic := fun Q hQ => hmon Q (Finset.mem_insert_of_mem hQ)
      have hspr : ∀ Q ∈ s, Prime Q := fun Q hQ => hpr Q (Finset.mem_insert_of_mem hQ)
      have hcop : IsCoprime a (∏ Q ∈ s, Q) := IsCoprime.prod_right (fun Q hQ =>
        hapr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
          ha ((monic_prime_dvd_prime_eq ham (hsm Q hQ) hapr (hspr Q hQ) hd) ▸ hQ)))
      exact squarefree_mul_of_isCoprime_F2 hcop hapr.squarefree (ih hsm hspr)
  exact ⟨hirr, hsf⟩

theorem bigP_deg_sum_bounds {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w) :
    let R := commonR J0 M
    let BigP := (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
      (fun P => ¬ (P ∣ R))
    (9 * m / 10 ≤ ∑ P ∈ BigP, P.natDegree) ∧ (∑ P ∈ BigP, P.natDegree ≤ K * m) := by
  intro R BigP
  have hK1 := hg.hK1; have hJ0 := hg.hJ0; have hm := hg.hm
  -- Lower bound from k = 0
  set k0 : Fin K := ⟨0, by omega⟩
  set S0 := (irredSuppK (sqfreePartK (M k0))).filter (fun P => ¬ (P ∣ R))
  have hS0_sub : S0 ⊆ BigP := by
    intro P hP
    have hm1 := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k0, Finset.mem_univ k0, hm1.1⟩, hm1.2⟩
  have hS0_ge : 9 * m / 10 ≤ ∑ P ∈ S0, P.natDegree := by
    have hM0_eq := monic_eq_sqfreePartK_mul_sqfullPartK (hg.hM_mon k0)
    have hdegM0 : (M k0).natDegree = (sqfreePartK (M k0)).natDegree + (sqfullPartK (M k0)).natDegree := by
      rw [← Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero, ← hM0_eq]
    have hsqf_deg : (sqfreePartK (M k0)).natDegree =
        ∑ P ∈ irredSuppK (sqfreePartK (M k0)), P.natDegree := by
      have hprod : sqfreePartK (M k0) = ∏ P ∈ irredSuppK (sqfreePartK (M k0)), P := by
        have hset : (irredSuppK (M k0)).filter (fun P => multK (M k0) P = 1) =
            irredSuppK (sqfreePartK (M k0)) := by
          ext P; simp only [Finset.mem_filter, mem_irredSuppK_sqfreePartK]
        rw [← hset]; rfl
      conv_lhs => rw [hprod]
      exact Polynomial.natDegree_prod_of_monic _ (fun P => P) (fun P hP => monic_of_mem_irredSuppK hP)
    have hsplit := Finset.sum_filter_add_sum_filter_not (irredSuppK (sqfreePartK (M k0)))
      (fun P => P ∣ R) (fun P : F2Poly => P.natDegree)
    have hR_part_le : (∑ P ∈ (irredSuppK (sqfreePartK (M k0))).filter (fun P => P ∣ R), P.natDegree) ≤ R.natDegree := by
      set SR := (irredSuppK (sqfreePartK (M k0))).filter (fun P => P ∣ R)
      have hSRm : ∀ P ∈ SR, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      have hSRpr : ∀ P ∈ SR, Prime P := fun P hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      have hdvd : (∏ P ∈ SR, P) ∣ R :=
        (prod_monic_primes_dvd_iff_K hSRm hSRpr R).mpr (fun P hP => (Finset.mem_filter.mp hP).2)
      rw [← Polynomial.natDegree_prod_of_monic SR (fun P => P) hSRm]
      exact Polynomial.natDegree_le_of_dvd hdvd (commonR_monic J0 M).ne_zero
    have hRdeg : R.natDegree ≤ m / 30 := commonR_deg_le hg
    have hM0lo := hg.hM_lo k0
    have hsqf0 := hg.hsqf k0
    have h400J : 400 * J0 ≤ m := le_trans (by nlinarith) hm
    set a1 := ∑ P ∈ (irredSuppK (sqfreePartK (M k0))).filter (fun P => P ∣ R), P.natDegree
    set a2 := ∑ P ∈ S0, P.natDegree
    have ha12 : a1 + a2 = (sqfreePartK (M k0)).natDegree := by
      rw [hsqf_deg]; exact hsplit
    have ha1 : a1 ≤ R.natDegree := hR_part_le
    omega
  have hlo : 9 * m / 10 ≤ ∑ P ∈ BigP, P.natDegree :=
    hS0_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hS0_sub (fun _ _ _ => Nat.zero_le _))
  -- Upper bound from biUnion over k : Fin K
  have hhi : (∑ P ∈ BigP, P.natDegree) ≤ K * m := by
    have hsub : BigP ⊆ Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k))) :=
      Finset.filter_subset _ _
    have h1 : (∑ P ∈ BigP, P.natDegree) ≤
        ∑ k : Fin K, ∑ P ∈ irredSuppK (sqfreePartK (M k)), P.natDegree := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans ?_
      have hgen : ∀ (s : Finset (Fin K)) (f : Fin K → Finset F2Poly),
          (∑ P ∈ s.biUnion f, P.natDegree) ≤ ∑ k ∈ s, ∑ P ∈ f k, P.natDegree := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hun : (∑ P ∈ f a ∪ s.biUnion f, P.natDegree) ≤
              (∑ P ∈ f a, P.natDegree) + ∑ P ∈ s.biUnion f, P.natDegree := by
            have := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := Polynomial.natDegree)
            omega
          exact hun.trans (Nat.add_le_add_left ih _)
      exact hgen Finset.univ _
    refine h1.trans ?_
    calc (∑ k : Fin K, ∑ P ∈ irredSuppK (sqfreePartK (M k)), P.natDegree)
        ≤ ∑ _k : Fin K, m := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hprod : sqfreePartK (M k) = ∏ P ∈ irredSuppK (sqfreePartK (M k)), P := by
            have hset : (irredSuppK (M k)).filter (fun P => multK (M k) P = 1) =
                irredSuppK (sqfreePartK (M k)) := by
              ext P; simp only [Finset.mem_filter, mem_irredSuppK_sqfreePartK]
            rw [← hset]; rfl
          have hdeg : (∑ P ∈ irredSuppK (sqfreePartK (M k)), P.natDegree) = (sqfreePartK (M k)).natDegree := by
            conv_rhs => rw [hprod]
            exact (Polynomial.natDegree_prod_of_monic _ (fun P => P) (fun P hP => monic_of_mem_irredSuppK hP)).symm
          rw [hdeg]
          have hdvd : sqfreePartK (M k) ∣ M k := ⟨sqfullPartK (M k), monic_eq_sqfreePartK_mul_sqfullPartK (hg.hM_mon k)⟩
          exact (Polynomial.natDegree_le_of_dvd hdvd (hg.hM_mon k).ne_zero).trans (hg.hM_hi k)
      _ = K * m := by simp
  exact ⟨hlo, hhi⟩

theorem choose_qstar_and_bins {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w) :
    let R := commonR J0 M
    let BigP := (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
      (fun P => ¬ (P ∣ R))
    ∃ (m_box : ℕ) (Qstar : F2Poly) (Bs : List F2Poly),
      m / 10 ≤ m_box ∧ m_box ≤ m - 3 * J0 ∧
      1 ≤ Bs.length ∧ Bs.length ≤ 20 * K + 1 ∧
      Qstar.Monic ∧ Squarefree Qstar ∧
      (m_box + 1) / 2 ≤ Qstar.natDegree ∧ m_box / 2 ≤ Qstar.natDegree ∧
      Qstar.natDegree < m_box ∧ 1 ≤ Qstar.natDegree ∧
      IsCoprime R Qstar ∧
      (∀ B ∈ Bs, B.Monic ∧ B.natDegree + J0 ≤ m_box ∧ IsCoprime B Qstar ∧ IsCoprime B R) ∧
      Bs.Pairwise IsCoprime ∧
      irredSuppK (Bs.prod * Qstar) = BigP ∧
      ((irredSuppK Qstar).card = 1 ∧ m_box - Qstar.natDegree = J0 ∨
       m / 4 ≤ m_box - Qstar.natDegree ∧ (irredSuppK Qstar).card * J0 ≤ m) := by
  intro R BigP
  have hK1 := hg.hK1; have hJ0 := hg.hJ0; have hm := hg.hm
  have h400J : 400 * J0 ≤ m := le_trans (by nlinarith) hm
  obtain ⟨hBig_lo, hBig_hi⟩ := bigP_deg_sum_bounds hg
  change 9 * m / 10 ≤ ∑ P ∈ BigP, P.natDegree at hBig_lo
  change (∑ P ∈ BigP, P.natDegree) ≤ K * m at hBig_hi
  have hBig_mon : ∀ P ∈ BigP, P.Monic := fun P hP => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    exact monic_of_mem_irredSuppK hk
  have hBig_pr : ∀ P ∈ BigP, Prime P := fun P hP => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    exact prime_of_mem_irredSuppK hk
  have hBig_gt : ∀ P ∈ BigP, J0 < P.natDegree := fun P hP => by
    have hf := Finset.mem_filter.mp hP
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hf.1
    exact (prime_gt_J0_of_not_dvd_commonR hk hf.2).1
  have hBig_lt : ∀ P ∈ BigP, P.natDegree < m - 4 * J0 := fun P hP => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    exact hg.hmaxP k P (mem_irredSuppK_sqfreePartK.mp hk).1
  have hBig_copR : ∀ P ∈ BigP, IsCoprime P R := fun P hP =>
    (hBig_pr P hP).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hP).2
  have hBig_ne : BigP.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hBig_lo; omega
  set d_max := BigP.sup Polynomial.natDegree
  by_cases hCaseA : m / 10 ≤ d_max
  · -- Case A: pick P* in BigP with natDegree = d_max
    obtain ⟨Pstar, hPstar_mem, hPstar_deg⟩ := Finset.exists_mem_eq_sup BigP hBig_ne Polynomial.natDegree
    have hPstar_d : Pstar.natDegree = d_max := hPstar_deg.symm
    have hPstar_lt : d_max < m - 4 * J0 := hPstar_d ▸ hBig_lt Pstar hPstar_mem
    have hPstar_gt : J0 < d_max := hPstar_d ▸ hBig_gt Pstar hPstar_mem
    set m_box := d_max + J0
    set SQ : Finset F2Poly := {Pstar}
    have hSQ_sub : SQ ⊆ BigP := Finset.singleton_subset_iff.mpr hPstar_mem
    have hSQ_sum : (∑ P ∈ SQ, P.natDegree) = d_max := by simp [SQ, hPstar_d]
    have hQmon_sf := finset_prod_monic_primes_irredSuppK (S := SQ)
      (fun P hP => hBig_mon P (hSQ_sub hP)) (fun P hP => hBig_pr P (hSQ_sub hP))
    set Rest := BigP \ SQ
    set W := d_max
    set Ps := Rest.toList
    have hPs_mem : ∀ P ∈ Ps, P ∈ Rest := fun P hP => Finset.mem_toList.mp hP
    have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hBig_mon P (Finset.sdiff_subset (hPs_mem P hP))
    have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hBig_pr P (Finset.sdiff_subset (hPs_mem P hP))
    have hPs_cap : ∀ P ∈ Ps, P.natDegree ≤ W := fun P hP =>
      Finset.le_sup (f := Polynomial.natDegree) (Finset.sdiff_subset (hPs_mem P hP))
    set rawBs := greedyBinPackK W Ps
    have hraw_len : rawBs.length ≤ 20 * K := by
      have hsum_Ps : (Ps.map Polynomial.natDegree).sum ≤ K * m := by
        have h1 : (Ps.map Polynomial.natDegree).sum = ∑ P ∈ Rest, P.natDegree := by
          dsimp only [Ps]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [h1]
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans hBig_hi
      have hdeg_lt : 2 * (Ps.map Polynomial.natDegree).sum < (2 * (10 * K) + 1) * (W + 1) := by
        have hW : m ≤ 10 * W + 9 := by dsimp only [W]; omega
        have h1 : 2 * (K * m) ≤ 20 * K * W + 18 * K := by nlinarith
        have h2 : 18 * K < W + 1 := by dsimp only [W]; omega
        nlinarith
      simpa [show 2 * (10 * K) = 20 * K by ring] using
        card_greedyBinPackK_le_two_mul_s (s := 10 * K) (by omega) hPs_mon hdeg_lt
    set Bs : List F2Poly := if rawBs = [] then [1] else rawBs
    have hBs_prod : Bs.prod = ∏ P ∈ Rest, P := by
      have hraw_p : rawBs.prod = ∏ P ∈ Rest, P := by
        rw [greedyBinPackK_prod]; dsimp only [Ps]; exact Finset.prod_toList Rest
      dsimp only [Bs]; split_ifs with hnil
      · rw [hnil] at hraw_p; simpa using hraw_p
      · exact hraw_p
    refine ⟨m_box, Pstar, Bs, by dsimp only [m_box]; omega, by dsimp only [m_box]; omega,
      ?_, ?_, hBig_mon Pstar hPstar_mem, (hBig_pr Pstar hPstar_mem).squarefree,
      by dsimp only [m_box]; omega, by dsimp only [m_box]; omega,
      by dsimp only [m_box]; omega, by omega,
      (hBig_copR Pstar hPstar_mem).symm, ?_, ?_, ?_, Or.inl ⟨?_, by dsimp only [m_box]; omega⟩⟩
    · dsimp only [Bs]; split_ifs with hnil
      · simp
      · exact List.length_pos_iff.mpr hnil
    · dsimp only [Bs]; split_ifs
      · simp
      · omega
    · intro B hB
      dsimp only [Bs] at hB; split_ifs at hB
      · simp only [List.mem_singleton] at hB; subst hB
        exact ⟨Polynomial.monic_one, by rw [Polynomial.natDegree_one]; dsimp only [m_box]; omega,
          isCoprime_one_left, isCoprime_one_left⟩
      · refine ⟨greedyBinPackK_monic hPs_mon B hB,
          by have := greedyBinPackK_cap hPs_mon hPs_cap B hB; dsimp only [m_box, W] at *; omega,
          greedyBinPackK_isCoprime_of_all (fun P hP =>
            (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
              (Finset.mem_sdiff.mp (hPs_mem P hP)).2 (Finset.mem_singleton.mpr
                (monic_prime_dvd_prime_eq (hPs_mon P hP) (hBig_mon Pstar hPstar_mem)
                  (hPs_pr P hP) (hBig_pr Pstar hPstar_mem) hd)))) B hB,
          greedyBinPackK_isCoprime_of_all (fun P hP => hBig_copR P (Finset.sdiff_subset (hPs_mem P hP))) B hB⟩
    · dsimp only [Bs]; split_ifs
      · exact List.pairwise_singleton _ _
      · exact greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList Rest)
    · rw [hBs_prod, show Pstar = ∏ P ∈ SQ, P by simp [SQ],
        ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hSQ_sub]
      exact (finset_prod_monic_primes_irredSuppK hBig_mon hBig_pr).1
    · have : irredSuppK Pstar = {Pstar} := by
        simpa [SQ] using hQmon_sf.1
      rw [this, Finset.card_singleton]
  · -- Case B: d_max < m / 10
    push Not at hCaseA
    set m_box := m - 3 * J0
    have hAll_le : ∀ P ∈ BigP, P.natDegree ≤ m / 10 := fun P hP =>
      (Finset.le_sup (f := Polynomial.natDegree) hP).trans hCaseA.le
    obtain ⟨SQ, hSQ_sub, hSQ_lo, hSQ_hi⟩ := exists_qstar_subset BigP (T := m_box / 2 + 1) (D := m / 10)
      hAll_le (by dsimp only [m_box]; omega)
    set Qstar := ∏ P ∈ SQ, P
    have hSQ_mon : ∀ P ∈ SQ, P.Monic := fun P hP => hBig_mon P (hSQ_sub hP)
    have hSQ_pr : ∀ P ∈ SQ, Prime P := fun P hP => hBig_pr P (hSQ_sub hP)
    have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic SQ (fun P => P) hSQ_mon
    have hQdeg : Qstar.natDegree = ∑ P ∈ SQ, P.natDegree :=
      Polynomial.natDegree_prod_of_monic SQ (fun P => P) hSQ_mon
    have hQ_supp_sf := finset_prod_monic_primes_irredSuppK hSQ_mon hSQ_pr
    have hQcard_J0 : (irredSuppK Qstar).card * J0 ≤ m := by
      rw [hQ_supp_sf.1]
      calc SQ.card * J0 = ∑ _P ∈ SQ, J0 := by simp
        _ ≤ ∑ P ∈ SQ, P.natDegree := Finset.sum_le_sum (fun P hP => (hBig_gt P (hSQ_sub hP)).le)
        _ ≤ m := by dsimp only [m_box] at hSQ_hi; omega
    set Rest := BigP \ SQ
    set W := m_box - J0
    set Ps := Rest.toList
    have hPs_mem : ∀ P ∈ Ps, P ∈ Rest := fun P hP => Finset.mem_toList.mp hP
    have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hBig_mon P (Finset.sdiff_subset (hPs_mem P hP))
    have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hBig_pr P (Finset.sdiff_subset (hPs_mem P hP))
    have hPs_cap : ∀ P ∈ Ps, P.natDegree ≤ W := fun P hP => by
      have := hAll_le P (Finset.sdiff_subset (hPs_mem P hP))
      dsimp only [W, m_box]; omega
    set rawBs := greedyBinPackK W Ps
    have hraw_len : rawBs.length ≤ 20 * K := by
      have hsum_Ps : (Ps.map Polynomial.natDegree).sum ≤ K * m := by
        have h1 : (Ps.map Polynomial.natDegree).sum = ∑ P ∈ Rest, P.natDegree := by
          dsimp only [Ps]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [h1]
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans hBig_hi
      have hdeg_lt : 2 * (Ps.map Polynomial.natDegree).sum < (2 * (10 * K) + 1) * (W + 1) := by
        have hW : m / 2 ≤ W := by dsimp only [W, m_box]; omega
        have h2W : m ≤ 2 * W + 1 := by omega
        have h1 : 2 * (K * m) ≤ 4 * K * W + 2 * K := by nlinarith
        have h2 : 2 * K < W + 1 := by omega
        nlinarith
      simpa [show 2 * (10 * K) = 20 * K by ring] using
        card_greedyBinPackK_le_two_mul_s (s := 10 * K) (by omega) hPs_mon hdeg_lt
    set Bs : List F2Poly := if rawBs = [] then [1] else rawBs
    have hBs_prod : Bs.prod = ∏ P ∈ Rest, P := by
      have hraw_p : rawBs.prod = ∏ P ∈ Rest, P := by
        rw [greedyBinPackK_prod]; dsimp only [Ps]; exact Finset.prod_toList Rest
      dsimp only [Bs]; split_ifs with hnil
      · rw [hnil] at hraw_p; simpa using hraw_p
      · exact hraw_p
    refine ⟨m_box, Qstar, Bs, by dsimp only [m_box]; omega, le_rfl,
      ?_, ?_, hQmon, hQ_supp_sf.2,
      by rw [hQdeg]; omega, by rw [hQdeg]; omega,
      by rw [hQdeg]; dsimp only [m_box] at *; omega, by rw [hQdeg]; dsimp only [m_box] at *; omega,
      IsCoprime.prod_right (fun P hP => (hBig_copR P (hSQ_sub hP)).symm),
      ?_, ?_, ?_, Or.inr ⟨by rw [hQdeg]; dsimp only [m_box] at *; omega, hQcard_J0⟩⟩
    · dsimp only [Bs]; split_ifs with hnil
      · simp
      · exact List.length_pos_iff.mpr hnil
    · dsimp only [Bs]; split_ifs
      · simp
      · omega
    · intro B hB
      dsimp only [Bs] at hB; split_ifs at hB
      · simp only [List.mem_singleton] at hB; subst hB
        exact ⟨Polynomial.monic_one, by rw [Polynomial.natDegree_one]; dsimp only [m_box]; omega,
          isCoprime_one_left, isCoprime_one_left⟩
      · refine ⟨greedyBinPackK_monic hPs_mon B hB,
          by have := greedyBinPackK_cap hPs_mon hPs_cap B hB; dsimp only [W, m_box] at *; omega,
          greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ =>
            (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
              (Finset.mem_sdiff.mp (hPs_mem P hP)).2
                ((monic_prime_dvd_prime_eq (hPs_mon P hP) (hSQ_mon Q hQ)
                  (hPs_pr P hP) (hSQ_pr Q hQ) hd) ▸ hQ)))) B hB,
          greedyBinPackK_isCoprime_of_all (fun P hP => hBig_copR P (Finset.sdiff_subset (hPs_mem P hP))) B hB⟩
    · dsimp only [Bs]; split_ifs
      · exact List.pairwise_singleton _ _
      · exact greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList Rest)
    · rw [hBs_prod, ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hSQ_sub]
      exact (finset_prod_monic_primes_irredSuppK hBig_mon hBig_pr).1

set_option maxHeartbeats 600000 in
theorem vdc_error_terms_bound {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w)
    (data : FibreSplitDataK F2)
    (hL : data.L = K) (hj0 : data.j₀ = J0)
    (ht_le : data.t ≤ 20 * K + 1)
    (hmb_lo : m / 10 ≤ data.mBox) (_hmb_hi : data.mBox ≤ m)
    (hRdeg : data.R.natDegree ≤ m / 30)
    (hB_gt : ∀ r, ∀ P ∈ irredSuppK (data.B r), J0 < P.natDegree)
    (hB_cards : (∑ r : Fin data.t, (irredSuppK (data.B r)).card) ≤ K * m)
    (hQcase : (data.omegaStar = 1 ∧ data.mBox - data.Qstar.natDegree = J0) ∨
      (m / 4 ≤ data.mBox - data.Qstar.natDegree ∧ data.omegaStar * J0 ≤ m)) :
    data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) ≤
      (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
  have hK1 := hg.hK1; have hJ0 := hg.hJ0; have hm := hg.hm
  have h400J : 400 * J0 ≤ m := le_trans (by nlinarith) hm
  have hq2 : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
  have hk_le : data.kSteps ≤ 60 * K + 4 := by unfold FibreSplitDataK.kSteps; omega
  have h2k_le : (2 : ℝ) ^ data.kSteps ≤ (2 : ℝ) ^ (60 * K + 4) :=
    pow_le_pow_right₀ (by norm_num) hk_le
  have hpow_anti : ∀ a b : ℕ, a ≤ b → (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) := fun a b hab => by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
  have h2J_le_half : (2 : ℝ) ^ (-(J0 : ℤ)) ≤ (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) :=
    hpow_anti (J0 / 2) J0 (by omega)
  -- 1. Bound E_ind
  have hEind : data.E_ind ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    unfold FibreSplitDataK.E_ind
    simp_rw [hq2, hL]
    have hsum_le : (∑ r : Fin data.t, ∑ P ∈ irredSuppK (data.B r), (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        (K : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
      calc _ ≤ ∑ r : Fin data.t, ∑ _P ∈ irredSuppK (data.B r), (2 : ℝ) ^ (-(J0 : ℤ)) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun P hP => hpow_anti J0 P.natDegree (hB_gt r P hP).le))
        _ = ((∑ r : Fin data.t, (irredSuppK (data.B r)).card : ℕ) : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((K * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hB_cards) (by positivity)
        _ = (K : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by push_cast; ring
    have h2km3 : (2 : ℝ) ^ (data.kSteps - 3) ≤ (2 : ℝ) ^ (60 * K + 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ (data.kSteps - 3) * (K : ℝ) *
          (∑ r : Fin data.t, ∑ P ∈ irredSuppK (data.B r), (2 : ℝ) ^ (-(P.natDegree : ℤ)))
        ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * ((K : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2km3 (by positivity)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by ring
  -- 2. Bound omegaStar <= m
  have homega_le : data.omegaStar ≤ m := by
    rcases hQcase with ⟨h1, _⟩ | ⟨_, h2⟩
    · omega
    · have : 1 ≤ J0 := by omega
      nlinarith
  -- 3. Bound divTerm <= m * 2^(-J0)
  have hdiv : data.divTerm ≤ (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    unfold FibreSplitDataK.divTerm; rw [hq2, hj0]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast homega_le) (by positivity)
  -- 4. Bound maxBinInv <= 2^(-J0)
  have hmaxBin : data.maxBinInv ≤ (2 : ℝ) ^ (-(J0 : ℤ)) := by
    unfold FibreSplitDataK.maxBinInv; simp_rw [hq2]
    have hgen : ∀ s : Finset (Fin data.t),
        s.fold max (0 : ℝ) (fun r => (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ))) ≤ (2 : ℝ) ^ (-(J0 : ℤ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine max_le ?_ ih
        have hBd := data.hBdeg a
        have hsub : (-(data.mBox - (data.B a).natDegree : ℤ)) = -((data.mBox - (data.B a).natDegree : ℕ) : ℤ) := by
          unfold FibreSplitDataK.mBox at *; omega
        rw [hsub]
        exact hpow_anti J0 (data.mBox - (data.B a).natDegree) (by unfold FibreSplitDataK.mBox at *; omega)
    exact hgen Finset.univ
  -- 5. Bound stabTerm <= 3 * 2^(60*K+4) * K * m * 2^(-J0)
  have hstab : data.stabTerm ≤ 3 * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    unfold FibreSplitDataK.stabTerm; rw [hq2, hL, hj0]
    have hRinv : (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(J0 : ℤ)) := by
      have hsub : (-(data.mBox - 2 * data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by omega
      rw [hsub]
      exact hpow_anti J0 (data.mBox - 2 * data.R.natDegree) (by omega)
    have hsum3 : (2 : ℝ) ^ (-(J0 : ℤ)) + (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv ≤
        3 * (2 : ℝ) ^ (-(J0 : ℤ)) := by linarith
    have hpre : (data.omegaStar : ℝ) * (2 : ℝ) ^ data.kSteps * (K : ℝ) ≤
        (m : ℝ) * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast homega_le) h2k_le (by positivity) (by positivity))
        (by positivity)
    calc _ ≤ ((m : ℝ) * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ)) * (3 * (2 : ℝ) ^ (-(J0 : ℤ))) :=
          mul_le_mul hpre hsum3 (add_nonneg (add_nonneg (by positivity) (by positivity)) data.maxBinInv_nonneg)
            (by positivity)
      _ = _ := by ring
  -- 6. Bound diagTerm and walshTerm in Case A and Case B
  have hdiag : data.diagTerm ≤ (2 : ℝ) ^ (-(J0 : ℤ)) := by
    unfold FibreSplitDataK.diagTerm; rw [hq2]
    have hle : data.Qstar.natDegree ≤ data.mBox := le_of_lt data.hQdeg_lt
    have hsub : (-(data.mBox - data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by omega
    rw [hsub]
    rcases hQcase with ⟨_, hA⟩ | ⟨hB, _⟩
    · rw [hA]
    · exact hpow_anti J0 (data.mBox - data.Qstar.natDegree) (by omega)
  have hwalsh : data.walshTerm ≤ (2 : ℝ) ^ (60 * K + 5) * (K : ℝ) * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    unfold FibreSplitDataK.walshTerm; rw [hq2, hL]
    have hle : data.Qstar.natDegree ≤ data.mBox := le_of_lt data.hQdeg_lt
    have hsub : (-(data.mBox - data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by omega
    rw [hsub]
    rcases hQcase with ⟨h1, hJ⟩ | ⟨hB, hOJ⟩
    · rw [h1, pow_one, hJ]
      have h2k1 : (2 : ℝ) ^ (data.kSteps + 1) ≤ (2 : ℝ) ^ (60 * K + 5) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k1 (by positivity)) (by positivity)
    · have hKpow : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        have : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
        exact_mod_cast this
      have hbase : (2 : ℝ) ^ (data.kSteps + 1) * (K : ℝ) ≤ (2 : ℝ) ^ (61 * K + 5) := by
        calc (2 : ℝ) ^ (data.kSteps + 1) * (K : ℝ)
            ≤ (2 : ℝ) ^ (60 * K + 5) * (2 : ℝ) ^ K :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hKpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (61 * K + 5) := by rw [← pow_add]; congr 1; ring
      have hpow_om : ((2 : ℝ) ^ (data.kSteps + 1) * (K : ℝ)) ^ data.omegaStar ≤
          (2 : ℝ) ^ ((61 * K + 5) * data.omegaStar) := by
        calc _ ≤ ((2 : ℝ) ^ (61 * K + 5)) ^ data.omegaStar :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = _ := by rw [← pow_mul]
      have hexp_le : (61 * K + 5) * data.omegaStar ≤ m / 20 := by
        have : 20 * ((61 * K + 5) * data.omegaStar) ≤ data.omegaStar * J0 := by nlinarith
        omega
      have hdiff_ge : J0 ≤ data.mBox - data.Qstar.natDegree - (61 * K + 5) * data.omegaStar := by omega
      have hprod_le : (2 : ℝ) ^ ((61 * K + 5) * data.omegaStar) *
          (2 : ℝ) ^ (-((data.mBox - data.Qstar.natDegree : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(J0 : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) ((61 * K + 5) * data.omegaStar), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hrew : (((61 * K + 5) * data.omegaStar : ℕ) : ℤ) + -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) =
            -((data.mBox - data.Qstar.natDegree - (61 * K + 5) * data.omegaStar : ℕ) : ℤ) := by omega
        rw [hrew]
        exact hpow_anti J0 _ hdiff_ge
      have h1 : ((2 : ℝ) ^ (data.kSteps + 1) * (K : ℝ)) ^ data.omegaStar *
          (2 : ℝ) ^ (-((data.mBox - data.Qstar.natDegree : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(J0 : ℤ)) :=
        (mul_le_mul_of_nonneg_right hpow_om (by positivity)).trans hprod_le
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 5) * (K : ℝ) := by
        have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 5) := one_le_pow₀ (by norm_num)
        nlinarith
      calc _ ≤ 1 * (2 : ℝ) ^ (-(J0 : ℤ)) := by linarith
        _ ≤ ((2 : ℝ) ^ (60 * K + 5) * (K : ℝ)) * (2 : ℝ) ^ (-(J0 : ℤ)) :=
          mul_le_mul_of_nonneg_right hge1 (by positivity)
  -- 7. Combine inside sqrt and conclude
  set A : ℝ := (2 : ℝ) ^ (60 * K + 8) * (K : ℝ) * (m : ℝ)
  have hA_ge1 : (1 : ℝ) ≤ A := by
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 8) := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 8) * (K : ℝ) := by nlinarith
    dsimp only [A]; nlinarith
  have hsum4 : data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm ≤ A * (2 : ℝ) ^ (-(J0 : ℤ)) := by
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2p4 : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 4) := one_le_pow₀ (by norm_num)
    have h2p5 : (2 : ℝ) ^ (60 * K + 5) = 2 * (2 : ℝ) ^ (60 * K + 4) := by rw [pow_succ]; ring
    have h2p8 : (2 : ℝ) ^ (60 * K + 8) = 16 * (2 : ℝ) ^ (60 * K + 4) := by
      rw [show 60 * K + 8 = (60 * K + 4) + 4 by omega, pow_add]; norm_num; ring
    have hcoeff : 1 + (m : ℝ) + 3 * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) +
        (2 : ℝ) ^ (60 * K + 5) * (K : ℝ) ≤ A := by
      dsimp only [A]; rw [h2p5, h2p8]
      have h1 : (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) :=
        le_mul_of_one_le_right (by positivity) hm1R
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) :=
        le_mul_of_one_le_left (by positivity) (by nlinarith)
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) := by nlinarith
      linarith
    calc data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm
        ≤ (1 + (m : ℝ) + 3 * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) +
            (2 : ℝ) ^ (60 * K + 5) * (K : ℝ)) * (2 : ℝ) ^ (-(J0 : ℤ)) := by linarith
      _ ≤ A * (2 : ℝ) ^ (-(J0 : ℤ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hsqrt_le : Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) ≤
      A * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow]
    have hJsq : (2 : ℝ) ^ (-(J0 : ℤ)) ≤ ((2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ))) ^ 2 := by
      rw [← zpow_natCast ((2 : ℝ) ^ _) 2, ← zpow_mul,
        show -((J0 / 2 : ℕ) : ℤ) * (2 : ℕ) = -((2 * (J0 / 2) : ℕ) : ℤ) by push_cast; ring]
      exact hpow_anti (2 * (J0 / 2)) J0 (by omega)
    have hAsq : A ≤ A ^ 2 := by nlinarith
    exact hsum4.trans (mul_le_mul hAsq hJsq (by positivity) (by positivity))
  have hEind_half : data.E_ind ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) :=
    hEind.trans (mul_le_mul_of_nonneg_left h2J_le_half (by positivity))
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h2p8 : (2 : ℝ) ^ (60 * K + 8) = 16 * (2 : ℝ) ^ (60 * K + 4) := by
    rw [show 60 * K + 8 = (60 * K + 4) + 4 by omega, pow_add]; norm_num; ring
  have h2p12 : (2 : ℝ) ^ (60 * K + 12) = 256 * (2 : ℝ) ^ (60 * K + 4) := by
    rw [show 60 * K + 12 = (60 * K + 4) + 8 by omega, pow_add]; norm_num; ring
  have hfin_coeff : (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ^ 2 * (m : ℝ) + A ≤
      (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) := by
    dsimp only [A]; rw [h2p8, h2p12]
    have hKle : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hA_le : 16 * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) * (m : ℝ) ≤
        16 * (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ^ 2 * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hKle (by positivity : (0 : ℝ) ≤ 16 * (2 : ℝ) ^ (60 * K + 4))
      exact mul_le_mul_of_nonneg_right h1 hm_nn
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ^ 2 * (m : ℝ) by positivity]
  calc data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)
      ≤ ((2 : ℝ) ^ (60 * K + 4) * (K : ℝ) ^ 2 * (m : ℝ) + A) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) := by linarith
    _ ≤ (2 : ℝ) ^ (60 * K + 12) * (K : ℝ) ^ 2 * (m : ℝ) * (2 : ℝ) ^ (-((J0 / 2 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hfin_coeff (by positivity)

theorem abs_finset_prod_le_one_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

theorem modByMonic_eq_of_dvd_sub_F2 {P a b : F2Poly} (hPm : P.Monic) (hdvd : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  have h1 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
  rw [Polynomial.sub_modByMonic, sub_eq_zero] at h1
  exact h1

theorem chiProdK_mul_F2 (Mof : F2Poly → F2Poly) (Uof : F2Poly → Finset F2Poly)
    {A B : F2Poly} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : F2Poly × F2Poly) :
    chiProdK Mof Uof (A * B) x = chiProdK Mof Uof A x * chiProdK Mof Uof B x := by
  unfold chiProdK
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

theorem list_map_prod_eq_fin_prod {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map f).prod = ∏ r : Fin l.length, f l[r.1] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun r : Fin (as.length + 1) => f (a :: as)[r.1])

theorem chiProdK_list_prod_F2 (Mof : F2Poly → F2Poly) (Uof : F2Poly → Finset F2Poly)
    (x : F2Poly × F2Poly) {Bs : List F2Poly} (hBs_mon : ∀ B ∈ Bs, B.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK Mof Uof Bs.prod x = ∏ r : Fin Bs.length, chiProdK Mof Uof Bs[r.1] x := by
  rw [← list_map_prod_eq_fin_prod Bs (fun B => chiProdK Mof Uof B x)]
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK]
    have h1 : irredSuppK (1 : F2Poly) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm : rest.prod.Monic := by
      have hgen : ∀ l : List F2Poly, (∀ Q ∈ l, Q.Monic) → l.prod.Monic := fun l => by
        induction l with
        | nil => intro _; exact Polynomial.monic_one
        | cons a as ih2 => intro h; exact (h a List.mem_cons_self).mul (ih2 (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
      exact hgen rest (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod := by
      have hgen : ∀ l : List F2Poly, (∀ Q ∈ l, IsCoprime B Q) → IsCoprime B l.prod := fun l => by
        induction l with
        | nil => intro _; exact isCoprime_one_right
        | cons a as ih2 => intro h; exact (h a List.mem_cons_self).mul_right (ih2 (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
      exact hgen rest hBrest
    rw [List.prod_cons, chiProdK_mul_F2 Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

theorem group_nonR_chiMultiPK {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w) (isTdual : Bool)
    {Qstar : F2Poly} {Bs : List F2Poly}
    (hQmon : Qstar.Monic)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime)
    (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hsupp : irredSuppK (Bs.prod * Qstar) =
      (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
        (fun P => ¬ (P ∣ commonR J0 M)))
    (x : F2Poly × F2Poly) :
    let R := commonR J0 M
    let kOf : F2Poly → Fin K := fun P =>
      if hex : ∃ k : Fin K, P ∈ irredSuppK (sqfreePartK (M k))
      then Classical.choose hex else ⟨0, by have := hg.hK1; omega⟩
    let compM : F2Poly → F2Poly := fun P => M (kOf P)
    let compU : F2Poly → Finset F2Poly := fun P =>
      (Finset.univ.filter (fun j : Fin K => M j = M (kOf P))).image
        (fun j => if isTdual then Polynomial.X * w j else w j)
    let w' : Fin K → F2Poly := fun k => if isTdual then Polynomial.X * w k else w k
    (∏ k : Fin K, ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => ¬ (P ∣ R)),
      chiMultiPK (M k) {w' k} P x) =
      (∏ r : Fin Bs.length, chiProdK compM compU Bs[r.1] x) * chiProdK compM compU Qstar x := by
  intro R kOf compM compU w'
  set valsM := (Finset.univ : Finset (Fin K)).image M
  -- Group product over k : Fin K by fiber v = M k in valsM
  have hgroup : (∏ k : Fin K, ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => ¬ (P ∣ R)),
      chiMultiPK (M k) {w' k} P x) =
      ∏ v ∈ valsM, ∏ P ∈ (irredSuppK (sqfreePartK v)).filter (fun P => ¬ (P ∣ R)),
        chiMultiPK v ((Finset.univ.filter (fun j : Fin K => M j = v)).image w') P x := by
    rw [← Finset.prod_fiberwise_of_maps_to (fun k _ => Finset.mem_image_of_mem M (Finset.mem_univ k))]
    refine Finset.prod_congr rfl (fun v hv => ?_)
    have hcongr1 : (∏ k ∈ Finset.univ.filter (fun k : Fin K => M k = v),
        ∏ P ∈ (irredSuppK (sqfreePartK (M k))).filter (fun P => ¬ (P ∣ R)),
          chiMultiPK (M k) {w' k} P x) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin K => M k = v),
          ∏ P ∈ (irredSuppK (sqfreePartK v)).filter (fun P => ¬ (P ∣ R)),
            chiMultiPK v {w' k} P x :=
      Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
    rw [hcongr1, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    have hinj : Set.InjOn w' (Finset.univ.filter (fun j : Fin K => M j = v) : Set (Fin K)) := by
      intro k1 hk1 k2 hk2 heq
      by_contra hne
      have hM12 : M k1 = M k2 := (Finset.mem_filter.mp hk1).2.trans (Finset.mem_filter.mp hk2).2.symm
      have hwne := (hg.hshift k1 k2 hne hM12).1
      by_cases htd : isTdual <;> simp only [w', htd, ↓reduceIte, Bool.false_eq_true] at heq
      · exact hwne (mul_left_cancel₀ Polynomial.X_ne_zero heq)
      · exact hwne heq
    have hne_fib : ((Finset.univ.filter (fun j : Fin K => M j = v)).image w').Nonempty := by
      obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp hv
      exact ⟨w' k0, Finset.mem_image.mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ k0, hk0⟩, rfl⟩⟩
    rw [← prod_chiMultiPK_singleton v hne_fib P x, Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
  rw [hgroup]
  -- Pairwise disjointness across distinct v in valsM
  have hdisj : ∀ v1 ∈ valsM, ∀ v2 ∈ valsM, v1 ≠ v2 →
      Disjoint ((irredSuppK (sqfreePartK v1)).filter (fun P => ¬ (P ∣ R)))
               ((irredSuppK (sqfreePartK v2)).filter (fun P => ¬ (P ∣ R))) := by
    intro v1 hv1 v2 hv2 hne
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp hv2
    rw [Finset.disjoint_left]; intro P h1 h2
    have hgt := (prime_gt_J0_of_not_dvd_commonR (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2).1
    have hPirr := irreducible_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hPpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hd1 : P ∣ M k1 := (dvd_iff_multK_pos hPm hPpr (hg.hM_mon k1).ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h1).1).1)
    have hd2 : P ∣ M k2 := (dvd_iff_multK_pos hPm hPpr (hg.hM_mon k2).ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h2).1).1)
    exact hg.hnoncoll k1 k2 hne P hPirr hgt ⟨hd1, hd2⟩
  have hunion : valsM.biUnion (fun v => (irredSuppK (sqfreePartK v)).filter (fun P => ¬ (P ∣ R))) =
      irredSuppK (Bs.prod * Qstar) := by
    rw [hsupp]; ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, valsM, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hP1, hP2⟩; exact ⟨⟨k, hP1⟩, hP2⟩
    · rintro ⟨⟨k, hP1⟩, hP2⟩; exact ⟨M k, ⟨k, rfl⟩, hP1, hP2⟩
  have hM_eq : ∀ v ∈ valsM, ∀ P ∈ (irredSuppK (sqfreePartK v)).filter (fun P => ¬ (P ∣ R)),
      M (kOf P) = v := by
    intro v hv P hP
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hv
    have hm1 := Finset.mem_filter.mp hP
    have hex : ∃ k : Fin K, P ∈ irredSuppK (sqfreePartK (M k)) := ⟨k1, hm1.1⟩
    have hspec : P ∈ irredSuppK (sqfreePartK (M (kOf P))) := by
      dsimp only [kOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    by_contra hne
    have hgt := (prime_gt_J0_of_not_dvd_commonR hm1.1 hm1.2).1
    have hPirr := irreducible_of_mem_irredSuppK hm1.1
    have hPpr := prime_of_mem_irredSuppK hm1.1
    have hPm := monic_of_mem_irredSuppK hm1.1
    have hd1 : P ∣ M (kOf P) := (dvd_iff_multK_pos hPm hPpr (hg.hM_mon _).ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec).1)
    have hd2 : P ∣ M k1 := (dvd_iff_multK_pos hPm hPpr (hg.hM_mon k1).ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm1.1).1)
    exact hg.hnoncoll (kOf P) k1 hne P hPirr hgt ⟨hd1, hd2⟩
  have h1 : (∏ v ∈ valsM, ∏ P ∈ (irredSuppK (sqfreePartK v)).filter (fun P => ¬ (P ∣ R)),
      chiMultiPK v ((Finset.univ.filter (fun j : Fin K => M j = v)).image w') P x) =
      chiProdK compM compU (Bs.prod * Qstar) x := by
    unfold chiProdK
    rw [← hunion, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
      dsimp only [compM, compU, w']; rw [hM_eq v hv P hP]))
  have hBpm : Bs.prod.Monic := by
    have hgen : ∀ l : List F2Poly, (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons a as ih => intro h; exact (h a List.mem_cons_self).mul (ih (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
    exact hgen Bs hBs_mon
  have hcopBQ : IsCoprime Bs.prod Qstar := by
    have hgen : ∀ l : List F2Poly, (∀ B ∈ l, IsCoprime B Qstar) → IsCoprime l.prod Qstar := fun l => by
      induction l with
      | nil => intro _; exact isCoprime_one_left
      | cons a as ih => intro h; exact (h a List.mem_cons_self).mul_left (ih (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
    exact hgen Bs hBsQ
  rw [h1, chiProdK_mul_F2 compM compU hBpm.ne_zero hQmon.ne_zero hcopBQ,
    chiProdK_list_prod_F2 compM compU x hBs_mon hBs_pw]

theorem common_bins_sum_cards_le {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w)
    {Qstar : F2Poly} {Bs : List F2Poly}
    (hQmon : Qstar.Monic)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime)
    (hsupp : irredSuppK (Bs.prod * Qstar) =
      (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
        (fun P => ¬ (P ∣ commonR J0 M))) :
    (∑ r : Fin Bs.length, (irredSuppK Bs[r.1]).card) ≤ K * m ∧
    (∀ r : Fin Bs.length, ∀ P ∈ irredSuppK Bs[r.1], J0 < P.natDegree) := by
  obtain ⟨_, hBig_hi⟩ := bigP_deg_sum_bounds hg
  set BigP := (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
    (fun P => ¬ (P ∣ commonR J0 M))
  have hBpm : Bs.prod.Monic := by
    have hgen : ∀ l : List F2Poly, (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons a as ih => intro h; exact (h a List.mem_cons_self).mul (ih (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
    exact hgen Bs hBs_mon
  have hB_in_BigP : ∀ r : Fin Bs.length, irredSuppK Bs[r.1] ⊆ BigP := by
    intro r P hP
    rw [← hsupp]
    have hBm := hBs_mon Bs[r.1] (List.getElem_mem r.2)
    have hPpr := prime_of_mem_irredSuppK hP
    have hPm := monic_of_mem_irredSuppK hP
    have hPB := (dvd_iff_multK_pos hPm hPpr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
    exact (mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mpr
      ⟨hPm, hPpr.irreducible, dvd_mul_of_dvd_left (dvd_trans hPB (List.dvd_prod (List.getElem_mem r.2))) Qstar⟩
  have hdisj : ∀ r1 r2 : Fin Bs.length, r1 ≠ r2 → Disjoint (irredSuppK Bs[r1.1]) (irredSuppK Bs[r2.1]) := by
    intro r1 r2 hne
    have hcop : IsCoprime Bs[r1.1] Bs[r2.1] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hBs_pw r1.1 r2.1 r1.2 r2.2 hlt
      · exact (List.pairwise_iff_getElem.mp hBs_pw r2.1 r1.1 r2.2 r1.2 hgt).symm
    rw [Finset.disjoint_left]; intro P h1 h2
    have hPpr := prime_of_mem_irredSuppK h1; have hPm := monic_of_mem_irredSuppK h1
    exact hPpr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPpr (hBs_mon _ (List.getElem_mem r1.2)).ne_zero).mpr (multK_pos_of_mem_irredSuppK h1))
      ((dvd_iff_multK_pos hPm hPpr (hBs_mon _ (List.getElem_mem r2.2)).ne_zero).mpr (multK_pos_of_mem_irredSuppK h2)))
  have hsum_card : (∑ r : Fin Bs.length, (irredSuppK Bs[r.1]).card) ≤ K * m := by
    rw [← Finset.card_biUnion (fun r1 _ r2 _ hne => hdisj r1 r2 hne)]
    have hsub : (Finset.univ.biUnion (fun r : Fin Bs.length => irredSuppK Bs[r.1])) ⊆ BigP :=
      Finset.biUnion_subset.mpr (fun r _ => hB_in_BigP r)
    calc (Finset.univ.biUnion (fun r : Fin Bs.length => irredSuppK Bs[r.1])).card
        ≤ BigP.card := Finset.card_le_card hsub
      _ = ∑ _P ∈ BigP, 1 := by simp
      _ ≤ ∑ P ∈ BigP, P.natDegree := Finset.sum_le_sum (fun P hP => by
            obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
            exact Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hk))
      _ ≤ K * m := hBig_hi
  have hgt : ∀ r : Fin Bs.length, ∀ P ∈ irredSuppK Bs[r.1], J0 < P.natDegree := fun r P hP => by
    have hf := Finset.mem_filter.mp (hB_in_BigP r hP)
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hf.1
    exact (prime_gt_J0_of_not_dvd_commonR hk hf.2).1
  exact ⟨hsum_card, hgt⟩

theorem common_hQ_good {K m J0 : ℕ} {M w : Fin K → F2Poly}
    (hg : GoodFibreTuple K m J0 M w) (isTdual : Bool)
    {Qstar : F2Poly} {Bs : List F2Poly}
    (hQmon : Qstar.Monic)
    (hBs_mon : ∀ B ∈ Bs, B.Monic)
    (hsupp : irredSuppK (Bs.prod * Qstar) =
      (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
        (fun P => ¬ (P ∣ commonR J0 M))) :
    let kOf : F2Poly → Fin K := fun P =>
      if hex : ∃ k : Fin K, P ∈ irredSuppK (sqfreePartK (M k))
      then Classical.choose hex else ⟨0, by have := hg.hK1; omega⟩
    let compM : F2Poly → F2Poly := fun P => M (kOf P)
    let compU : F2Poly → Finset F2Poly := fun P =>
      (Finset.univ.filter (fun j : Fin K => M j = M (kOf P))).image
        (fun j => if isTdual then Polynomial.X * w j else w j)
    (∀ P ∈ irredSuppK Qstar,
      P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ J0 < P.natDegree ∧
      (compU P).Nonempty ∧ (compU P).card ≤ K ∧
      (∀ u1 ∈ compU P, ∀ u2 ∈ compU P, u1 ≠ u2 → ¬ (P ∣ u1 + u2))) ∧
    (∀ r : Fin Bs.length, ∀ P ∈ irredSuppK Bs[r.1], (compU P).card ≤ K) := by
  intro kOf compM compU
  have hBpm : Bs.prod.Monic := by
    have hgen : ∀ l : List F2Poly, (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons a as ih => intro h; exact (h a List.mem_cons_self).mul (ih (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
    exact hgen Bs hBs_mon
  have hUcard : ∀ P : F2Poly, (compU P).card ≤ K := fun P => by
    calc (compU P).card
        ≤ (Finset.univ.filter (fun j : Fin K => M j = M (kOf P))).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K := by simp
  refine ⟨fun P hP => ?_, fun _ P _ => hUcard P⟩
  have hP_Big : P ∈ (Finset.univ.biUnion (fun k : Fin K => irredSuppK (sqfreePartK (M k)))).filter
      (fun P => ¬ (P ∣ commonR J0 M)) := by
    rw [← hsupp]
    have hPpr := prime_of_mem_irredSuppK hP; have hPm := monic_of_mem_irredSuppK hP
    exact (mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mpr ⟨hPm, hPpr.irreducible,
      dvd_mul_of_dvd_right ((dvd_iff_multK_pos hPm hPpr hQmon.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)) _⟩
  have hf := Finset.mem_filter.mp hP_Big
  have hex : ∃ k : Fin K, P ∈ irredSuppK (sqfreePartK (M k)) := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hf.1; exact ⟨k, hk⟩
  have hspec : P ∈ irredSuppK (sqfreePartK (M (kOf P))) := by
    dsimp only [kOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hgt_neX := prime_gt_J0_of_not_dvd_commonR hspec hf.2
  have hPpr := prime_of_mem_irredSuppK hspec
  have hPm := monic_of_mem_irredSuppK hspec
  have hM0 := (hg.hM_mon (kOf P)).ne_zero
  have hmem := mem_irredSuppK_sqfreePartK.mp hspec
  refine ⟨(dvd_iff_multK_pos hPm hPpr hM0).mpr (multK_pos_of_mem_irredSuppK hmem.1),
    fun hsq => by
      have hm1 : multK (compM P) P = 1 := hmem.2
      have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPm hPpr hM0 2).mp hsq
      omega,
    hgt_neX.1,
    ⟨if isTdual then Polynomial.X * w (kOf P) else w (kOf P),
      Finset.mem_image.mpr ⟨kOf P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩,
    hUcard P,
    fun u1 hu1 u2 hu2 hne hd => ?_⟩
  obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hu1
  obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hu2
  have hM12 : M j1 = M j2 := (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp hj2).2.symm
  have hjne : j1 ≠ j2 := fun h => hne (by subst h; rfl)
  have hw_info := hg.hshift j1 j2 hjne hM12
  have hsum_ne : w j1 + w j2 ≠ 0 := fun h0 => hw_info.1 ((add_eq_zero_iff_eq_polyK).mp h0)
  have hd_w : P ∣ w j1 + w j2 := by
    cases isTdual
    · simpa using hd
    · simp only [↓reduceIte, ← mul_add] at hd
      have hXpr : Prime (Polynomial.X : F2Poly) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
      rcases hPpr.dvd_or_dvd hd with hPX | hPw
      · exact absurd (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPpr hXpr hPX) hgt_neX.2
      · exact hPw
  have hdeg_le := Polynomial.natDegree_le_of_dvd hd_w hsum_ne
  omega

end UnifiedFibreCancellation

end F2tQ4b1
