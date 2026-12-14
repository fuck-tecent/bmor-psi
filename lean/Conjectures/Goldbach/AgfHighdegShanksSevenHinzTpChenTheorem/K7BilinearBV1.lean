import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7LargeSieve

/-!
# Bilinear Bombieri-Vinogradov on `𝓞 K7` - Part 1

Character conductor normalization to primary moduli, dyadic and one-shot large sieve
corollaries on 3D embedding boxes, and primitive character reduction for bilinear
congruence sums over `embBox L U`.
-/

namespace Shanks7

open NumberField Finset Complex Real
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Basic arithmetic and summation helpers -/

def kLSBoxC : ℝ := max 1 kLSBoxConst

lemma one_le_kLSBoxC : (1 : ℝ) ≤ kLSBoxC := le_max_left 1 kLSBoxConst

lemma kLSBoxC_pos : (0 : ℝ) < kLSBoxC := zero_lt_one.trans_le one_le_kLSBoxC

lemma kLSBoxConst_le_kLSBoxC : kLSBoxConst ≤ kLSBoxC := le_max_right 1 kLSBoxConst

lemma sum_le_sum_of_injOn_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : β → ℝ} (i : α → β) (hmaps : ∀ a ∈ s, i a ∈ t)
    (hinj : ∀ a1 ∈ s, ∀ a2 ∈ s, i a1 = i a2 → a1 = a2)
    (hf : ∀ b ∈ t, 0 ≤ f b) :
    ∑ a ∈ s, f (i a) ≤ ∑ b ∈ t, f b := by
  calc ∑ a ∈ s, f (i a)
      = ∑ b ∈ s.image i, f b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps) fun b hb _ => hf b hb

lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnn : ∀ b ∈ s.biUnion t, 0 ≤ f b := by
      intro b hb
      rcases Finset.mem_biUnion.1 hb with ⟨a', ha', hb'⟩
      exact hf a' (Finset.mem_insert_of_mem ha') b hb'
    have hnn_a : ∀ b ∈ t a, 0 ≤ f b := fun b hb => hf a (Finset.mem_insert_self a s) b hb
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb => hnn_a b (Finset.mem_inter.1 hb).1
      linarith
    exact hun.trans (add_le_add le_rfl (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha')))

lemma kTau_le_of_dvd {a b : 𝓞 K7} (hb : b ≠ 0) (hab : a ∣ b) : kTau a ≤ kTau b := by
  unfold kTau
  refine Finset.card_le_card fun d hd => ?_
  rcases mem_kDivisors.1 hd with ⟨_, hdp, hda⟩
  exact mem_kDivisors.2 ⟨hb, hdp, hda.trans hab⟩

lemma sqrt_kPhi_mul_le_kPhi_kPrimaryLcm {g h : 𝓞 K7} (hg : g ≠ 0) (hh : h ≠ 0) :
    Real.sqrt ((kPhi g : ℝ) * (kPhi h : ℝ)) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
  have hl0 : kPrimaryLcm g h ≠ 0 := kPrimaryLcm_ne_zero hg hh
  have h1 : (kPhi g : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
    exact_mod_cast kPhi_le_of_dvd hl0 (dvd_kPrimaryLcm_left hg)
  have h2 : (kPhi h : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by
    exact_mod_cast kPhi_le_of_dvd hl0 (dvd_kPrimaryLcm_right hh)
  calc Real.sqrt ((kPhi g : ℝ) * (kPhi h : ℝ))
      ≤ Real.sqrt ((kPhi (kPrimaryLcm g h) : ℝ) * (kPhi (kPrimaryLcm g h) : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (kPhi (kPrimaryLcm g h) : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

lemma sqrt_nrm_mul_le_nrm_kPrimaryLcm {g h : 𝓞 K7} (hg : g ≠ 0) (hh : h ≠ 0) :
    Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ≤
      (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
  have hl0 : kPrimaryLcm g h ≠ 0 := kPrimaryLcm_ne_zero hg hh
  have h1 : (CMGold.nrm g : ℝ) ≤ (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
    exact_mod_cast CMGold.nrm_le_of_dvd hl0 (dvd_kPrimaryLcm_left hg)
  have h2 : (CMGold.nrm h : ℝ) ≤ (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
    exact_mod_cast CMGold.nrm_le_of_dvd hl0 (dvd_kPrimaryLcm_right hh)
  calc Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))
      ≤ Real.sqrt ((CMGold.nrm (kPrimaryLcm g h) : ℝ) * (CMGold.nrm (kPrimaryLcm g h) : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = (CMGold.nrm (kPrimaryLcm g h) : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

lemma inv_sqrt_kPhi_le {g : 𝓞 K7} (hg : g ≠ 0) :
    1 / Real.sqrt (kPhi g : ℝ) ≤ (kTau g : ℝ) / Real.sqrt (CMGold.nrm g : ℝ) := by
  have hphi_pos : (0 : ℝ) < (kPhi g : ℝ) := by exact_mod_cast kPhi_pos hg
  have hnrm_pos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg
  have htau_ge : (1 : ℝ) ≤ (kTau g : ℝ) := by
    have : 1 ∈ kDivisors g := mem_kDivisors.2 ⟨hg, isPrimary_one, one_dvd g⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have hbound : (CMGold.nrm g : ℝ) / (kPhi g : ℝ) ≤ (kTau g : ℝ) := nrm_div_kPhi_le_kTau hg
  have hsq : Real.sqrt (CMGold.nrm g : ℝ) / Real.sqrt (kPhi g : ℝ) ≤ (kTau g : ℝ) := by
    rw [← Real.sqrt_div hnrm_pos.le]
    calc Real.sqrt ((CMGold.nrm g : ℝ) / (kPhi g : ℝ))
        ≤ Real.sqrt (kTau g : ℝ) := Real.sqrt_le_sqrt hbound
      _ ≤ (kTau g : ℝ) := by
          have := Real.sqrt_le_sqrt (show (kTau g : ℝ) ≤ (kTau g : ℝ) * (kTau g : ℝ) by nlinarith)
          rwa [Real.sqrt_mul_self (by linarith)] at this
  rw [div_le_iff₀ (Real.sqrt_pos.2 hphi_pos)] at hsq
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hphi_pos) (Real.sqrt_pos.2 hnrm_pos)]
  linarith

lemma card_infinitePlace_K7 : Fintype.card (InfinitePlace K7) = 3 := by
  simpa using (Fintype.card_of_bijective placeOfFin_bijective).symm

lemma prod_const_infinitePlace (c : ℝ) : (∏ _v : InfinitePlace K7, c) = c ^ 3 := by
  rw [Finset.prod_const, Finset.card_univ, card_infinitePlace_K7]

lemma cmin7_le_cmax7_div : (1 : ℝ) ≤ cmax7 / cmin7 := by
  rw [one_le_div cmin7_pos]
  exact cmin7_le_cmax7

/-! ### Section 2: Primary conductor and primitive character normalization -/

/-- Primary representative of the conductor of a finite character `χ : CMGold.QChar d`. -/
def kConductor {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) : 𝓞 K7 :=
  primary (CMGold.qConductor hd χ)

/-- Primitive character on the primary conductor `kConductor hd χ`. -/
def kPrimitiveChar {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    CMGold.QChar (kConductor hd χ) :=
  CMGold.qChangeLevel (primary_associated (CMGold.qConductor hd χ)).symm.dvd
    (CMGold.qPrimitiveChar hd χ)

lemma kConductor_isPrimary {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    IsPrimary (kConductor hd χ) :=
  isPrimary_primary (CMGold.qConductor_ne_zero hd χ)

lemma kConductor_ne_zero {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    kConductor hd χ ≠ 0 :=
  isPrimary_ne_zero (kConductor_isPrimary hd χ)

lemma kConductor_dvd {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    kConductor hd χ ∣ d :=
  (primary_associated (CMGold.qConductor hd χ)).dvd.trans (CMGold.qConductor_dvd hd χ)

lemma eq_qChangeLevel_kPrimitiveChar {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    χ = CMGold.qChangeLevel (kConductor_dvd hd χ) (kPrimitiveChar hd χ) := by
  unfold kPrimitiveChar
  exact (CMGold.eq_qChangeLevel_qPrimitiveChar hd χ).trans
    (CMGold.qChangeLevel_trans (primary_associated (CMGold.qConductor hd χ)).symm.dvd
      (kConductor_dvd hd χ) (CMGold.qPrimitiveChar hd χ)).symm

lemma qIsPrimitive_qChangeLevel_of_associated {c1 c2 : 𝓞 K7} (h12 : c1 ∣ c2)
    (hass : Associated c1 c2) {χ : CMGold.QChar c1} (hprim : CMGold.qIsPrimitive χ) :
    CMGold.qIsPrimitive (CMGold.qChangeLevel h12 χ) := by
  have hc2 : c2 ≠ 0 := fun h0 => hprim.1 ((associated_zero_iff_eq_zero _).1 (h0 ▸ hass))
  refine ⟨hc2, fun e ⟨hec2, ψ, hψ⟩ => ?_⟩
  have hfac1 : CMGold.qFactorsThrough χ e := by
    refine ⟨hec2.trans hass.symm.dvd, ψ, ?_⟩
    have hstep := congrArg (CMGold.qChangeLevel hass.symm.dvd) hψ
    rw [CMGold.qChangeLevel_trans, CMGold.qChangeLevel_trans] at hstep
    simpa only [CMGold.qChangeLevel_self] using hstep
  exact (hprim.2 e hfac1).trans hass

lemma kPrimitiveChar_isPrimitive {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    CMGold.qIsPrimitive (kPrimitiveChar hd χ) :=
  qIsPrimitive_qChangeLevel_of_associated
    (primary_associated (CMGold.qConductor hd χ)).symm.dvd
    (primary_associated (CMGold.qConductor hd χ)).symm
    (CMGold.qPrimitiveChar_isPrimitive hd χ)

lemma kPrimitiveChar_eval_of_isCoprime {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d)
    {z : 𝓞 K7} (hz : IsCoprime z d) :
    CMGold.qCharEval χ z = CMGold.qCharEval (kPrimitiveChar hd χ) z := by
  conv_lhs => rw [eq_qChangeLevel_kPrimitiveChar hd χ]
  exact CMGold.qChangeLevel_eval_of_isCoprime (kConductor_dvd hd χ) (kPrimitiveChar hd χ) hz

lemma kPrimitiveChar_ne_one {d : 𝓞 K7} (hd : d ≠ 0) {χ : CMGold.QChar d} (hχ : χ ≠ 1) :
    kPrimitiveChar hd χ ≠ 1 := by
  intro h1
  apply hχ
  rw [eq_qChangeLevel_kPrimitiveChar hd χ, h1, CMGold.qChangeLevel_one]

lemma qIsPrimitive_ne_one_of_one_lt_nrm {c : 𝓞 K7} {χ : CMGold.QChar c}
    (hprim : CMGold.qIsPrimitive χ) (hc : 1 < CMGold.nrm c) : χ ≠ 1 := by
  intro h1
  subst h1
  have hfac : CMGold.qFactorsThrough (1 : CMGold.QChar c) 1 :=
    ⟨one_dvd c, 1, (CMGold.qChangeLevel_one (one_dvd c)).symm⟩
  have hass : Associated (1 : 𝓞 K7) c := hprim.2 1 hfac
  have hu : IsUnit c := associated_one_iff_isUnit.1 hass.symm
  have hn1 : CMGold.nrm c = 1 := nrm_unit hu
  omega

lemma one_lt_nrm_kConductor_of_ne_one {d : 𝓞 K7} (hd : d ≠ 0) {χ : CMGold.QChar d} (hχ : χ ≠ 1) :
    1 < CMGold.nrm (kConductor hd χ) := by
  have hc0 : kConductor hd χ ≠ 0 := kConductor_ne_zero hd χ
  have hpos : 0 < CMGold.nrm (kConductor hd χ) := (nrm_pos_iff _).2 hc0
  by_contra hle
  have hn1 : CMGold.nrm (kConductor hd χ) = 1 := by omega
  have hu : IsUnit (kConductor hd χ) := (isUnit_iff_nrm_eq_one _).2 hn1
  have htop : CMGold.spanI (kConductor hd χ) = ⊤ := by
    rw [CMGold.spanI, Ideal.span_singleton_eq_top]
    exact hu
  have hsub : Subsingleton (CMGold.QMod (kConductor hd χ)) := by
    unfold CMGold.QMod
    rw [htop]
    exact Ideal.Quotient.subsingleton_iff.2 rfl
  apply kPrimitiveChar_ne_one hd hχ
  ext x
  have hx : x = 1 := Subsingleton.elim x 1
  subst hx
  simp

/-! ### Section 3: One-shot linear and dyadic bilinear large sieve corollaries -/

/-- One-shot linear large sieve over all primitive characters of conductor norm `≤ L`
on any bounded-embedding set `s`. -/
lemma linear_large_sieve_box (L : ℕ) (hL : 1 ≤ L) (R : ℝ) (hR : 1 ≤ R)
    (s : Finset (𝓞 K7)) (hs : ∀ n ∈ s, ∀ v, |realVal n v| ≤ R) (b : 𝓞 K7 → ℂ) :
    ∑ c ∈ (kPrimaryBall L).filter (fun c => 1 < CMGold.nrm c),
      (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
        letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
          ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖) ≤
    Real.sqrt (2 * kBallConst * (Real.log (L : ℝ) + 1)) *
      Real.sqrt (kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2) := by
  have hstep1 : ∀ c ∈ kPrimaryBall L,
      (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
        letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
          ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖) ≤
      (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b) := by
    intro c hcB
    have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hcB).1
    have hphi_pos : (0 : ℝ) < (kPhi c : ℝ) := by exact_mod_cast kPhi_pos hc0
    have hnrm_pos : (0 : ℝ) < (CMGold.nrm c : ℝ) := by exact_mod_cast (nrm_pos_iff c).2 hc0
    simp only [hc0, ↓reduceDIte]
    let _ : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc0
    let S_prim := (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive
    have hcard_le : (S_prim.card : ℝ) ≤ (kPhi c : ℝ) := by
      have h1 : S_prim.card ≤ Fintype.card (CMGold.QChar c) := Finset.card_filter_le _ _
      rw [CMGold.card_qChar_eq_qTotient hc0, qTotient_eq_kPhi hc0] at h1
      exact_mod_cast h1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_prim
      (fun _ => (1 : ℝ)) (fun χ => ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hprim_eq : ∑ χ ∈ S_prim, ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖ ^ 2 =
        kPrimCharSum c s b := by
      unfold kPrimCharSum
      simp only [hc0, ↓reduceDIte]
      rfl
    rw [hprim_eq] at hcs
    have hP_nn : 0 ≤ kPrimCharSum c s b := by
      rw [← hprim_eq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_nn : 0 ≤ ∑ χ ∈ S_prim, ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq_le : ((1 / (kPhi c : ℝ)) * ∑ χ ∈ S_prim, ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖) ^ 2 ≤
        ((1 / Real.sqrt (CMGold.nrm c : ℝ)) *
          Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b)) ^ 2 := by
      rw [mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow, Real.sq_sqrt hnrm_pos.le,
        Real.sq_sqrt (mul_nonneg (div_nonneg hnrm_pos.le hphi_pos.le) hP_nn)]
      calc ((kPhi c : ℝ) ^ 2)⁻¹ * (∑ χ ∈ S_prim, ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖) ^ 2
          ≤ ((kPhi c : ℝ) ^ 2)⁻¹ * ((S_prim.card : ℝ) * kPrimCharSum c s b) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ ((kPhi c : ℝ) ^ 2)⁻¹ * ((kPhi c : ℝ) * kPrimCharSum c s b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hP_nn) (by positivity)
        _ = (CMGold.nrm c : ℝ)⁻¹ * (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b) := by
            field_simp [hphi_pos.ne', hnrm_pos.ne']
    have hrhs_nn : 0 ≤ (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b) := by positivity
    nlinarith [sq_nonneg ((1 / (kPhi c : ℝ)) * ∑ χ ∈ S_prim, ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖ -
      (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b)),
      mul_nonneg (div_nonneg zero_le_one hphi_pos.le) hsum_nn]
  have hfilt : ∑ c ∈ (kPrimaryBall L).filter (fun c => 1 < CMGold.nrm c),
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖) ≤
      ∑ c ∈ kPrimaryBall L,
        (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
          Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b) := by
    calc _ ≤ ∑ c ∈ kPrimaryBall L,
            (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ‖∑ n ∈ s, b n * CMGold.qCharEval χ n‖) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => ?_
          refine mul_nonneg (by positivity) ?_
          split_ifs with hc
          · exact le_rfl
          · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      _ ≤ _ := Finset.sum_le_sum hstep1
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (kPrimaryBall L)
    (fun c => 1 / Real.sqrt (CMGold.nrm c : ℝ))
    (fun c => Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b))
  have hsum1 : ∑ c ∈ kPrimaryBall L, (1 / Real.sqrt (CMGold.nrm c : ℝ)) ^ 2 ≤
      2 * kBallConst * (Real.log (L : ℝ) + 1) := by
    have heq : ∑ c ∈ kPrimaryBall L, (1 / Real.sqrt (CMGold.nrm c : ℝ)) ^ 2 =
        ∑ c ∈ kPrimaryBall L, 1 / (CMGold.nrm c : ℝ) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [heq]
    exact sum_inv_nrm_le L
  have hsum2 : ∑ c ∈ kPrimaryBall L,
        (Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b)) ^ 2 ≤
      kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    have heq : ∑ c ∈ kPrimaryBall L,
          (Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b)) ^ 2 =
        ∑ c ∈ kPrimaryBall L, ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b := by
      refine Finset.sum_congr rfl fun c hcB => ?_
      have hP_nn : 0 ≤ kPrimCharSum c s b := by
        unfold kPrimCharSum; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hP_nn)
    rw [heq]
    have hls := shanks_large_sieve_box L hL R hR s hs b
    have hnn : 0 ≤ ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc _ ≤ kLSBoxConst * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2 := hls
      _ = kLSBoxConst * (((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2) := by ring
      _ ≤ kLSBoxC * (((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right kLSBoxConst_le_kLSBoxC hnn
      _ = kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2 := by ring
  have hlog_nn : 0 ≤ 2 * kBallConst * (Real.log (L : ℝ) + 1) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have := Real.log_nonneg hL1
    have := kBallConst_pos
    positivity
  have hls_nn : 0 ≤ kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2 :=
    mul_nonneg (mul_nonneg kLSBoxC_pos.le (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmid_nn : 0 ≤ ∑ c ∈ kPrimaryBall L,
      (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsq_all : (∑ c ∈ kPrimaryBall L,
        (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
          Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b)) ^ 2 ≤
      (Real.sqrt (2 * kBallConst * (Real.log (L : ℝ) + 1)) *
        Real.sqrt (kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt hls_nn]
    exact hcs2.trans (mul_le_mul hsum1 hsum2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hlog_nn)
  refine hfilt.trans ?_
  have hrhs_nn : 0 ≤ Real.sqrt (2 * kBallConst * (Real.log (L : ℝ) + 1)) *
      Real.sqrt (kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2) := by positivity
  nlinarith [sq_nonneg ((∑ c ∈ kPrimaryBall L,
      (1 / Real.sqrt (CMGold.nrm c : ℝ)) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s b)) -
    Real.sqrt (2 * kBallConst * (Real.log (L : ℝ) + 1)) *
      Real.sqrt (kLSBoxC * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2))]

/-- Dyadic bilinear large sieve over primitive characters of conductor norm in `[L, 2L]`
on bounded-embedding sets `sM, sK`. -/
lemma dyadic_bilinear_large_sieve_box (L : ℕ) (hL : 1 ≤ L) (R_M R_K : ℝ)
    (hRM : 1 ≤ R_M) (hRK : 1 ≤ R_K)
    (sM sK : Finset (𝓞 K7))
    (hsM : ∀ m ∈ sM, ∀ v, |realVal m v| ≤ R_M)
    (hsK : ∀ k ∈ sK, ∀ v, |realVal k v| ≤ R_K)
    (a b : 𝓞 K7 → ℂ) :
    ∑ c ∈ (kPrimaryBall (2 * L)).filter (fun c => L ≤ CMGold.nrm c),
      (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
        letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
          ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖) ≤
    (kLSBoxC / (L : ℝ)) *
      Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
      Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h2L : 1 ≤ 2 * L := by omega
  let S_c := (kPrimaryBall (2 * L)).filter (fun c => L ≤ CMGold.nrm c)
  have hstep1 : ∀ c ∈ S_c,
      (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
        letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
          ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖) ≤
      (1 / (L : ℝ)) *
        (Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
         Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b)) := by
    intro c hcS
    rcases Finset.mem_filter.1 hcS with ⟨hcB, hLc⟩
    have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hcB).1
    have hphi_pos : (0 : ℝ) < (kPhi c : ℝ) := by exact_mod_cast kPhi_pos hc0
    have hLc_r : (L : ℝ) ≤ (CMGold.nrm c : ℝ) := by exact_mod_cast hLc
    simp only [hc0, ↓reduceDIte]
    let _ : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc0
    let S_prim := (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_prim
      (fun χ => ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖)
      (fun χ => ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖)
    have hPM : ∑ χ ∈ S_prim, ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ ^ 2 =
        kPrimCharSum c sM a := by unfold kPrimCharSum; simp only [hc0, ↓reduceDIte]; rfl
    have hPK : ∑ χ ∈ S_prim, ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖ ^ 2 =
        kPrimCharSum c sK b := by unfold kPrimCharSum; simp only [hc0, ↓reduceDIte]; rfl
    rw [hPM, hPK] at hcs
    have hPM_nn : 0 ≤ kPrimCharSum c sM a := by
      rw [← hPM]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hPK_nn : 0 ≤ kPrimCharSum c sK b := by
      rw [← hPK]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinner : ∑ χ ∈ S_prim,
          ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖ ≤
        Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b) := by
      have hlhs_nn : 0 ≤ ∑ χ ∈ S_prim,
          ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hrhs_nn : 0 ≤ Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b) := by
        positivity
      have hsq : (∑ χ ∈ S_prim,
            ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖) ^ 2 ≤
          (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hPM_nn, Real.sq_sqrt hPK_nn]
        exact hcs
      nlinarith [sq_nonneg ((∑ χ ∈ S_prim,
          ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖) -
        Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b))]
    have hcoef : (1 / (kPhi c : ℝ)) ≤ (1 / (L : ℝ)) * ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) := by
      rw [one_div_mul_eq_div, div_div, mul_comm (kPhi c : ℝ) (L : ℝ),
        div_le_div_iff₀ hphi_pos (mul_pos hLpos hphi_pos)]
      nlinarith
    have hsq_eq : ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) *
          (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b)) =
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b) := by
      have hw_nn : 0 ≤ (CMGold.nrm c : ℝ) / (kPhi c : ℝ) := by positivity
      rw [Real.sqrt_mul hw_nn, Real.sqrt_mul hw_nn]
      calc ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) *
            (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b))
          = (Real.sqrt ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) *
              Real.sqrt ((CMGold.nrm c : ℝ) / (kPhi c : ℝ))) *
            (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b)) := by
              rw [Real.mul_self_sqrt hw_nn]
        _ = _ := by ring
    calc (1 / (kPhi c : ℝ)) * ∑ χ ∈ S_prim,
            ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖
        ≤ (1 / (kPhi c : ℝ)) * (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ ((1 / (L : ℝ)) * ((CMGold.nrm c : ℝ) / (kPhi c : ℝ))) *
            (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (1 / (L : ℝ)) * (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) *
            (Real.sqrt (kPrimCharSum c sM a) * Real.sqrt (kPrimCharSum c sK b))) := by ring
      _ = _ := by rw [hsq_eq]
  have hsum_step : ∑ c ∈ S_c,
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ‖∑ m ∈ sM, a m * CMGold.qCharEval χ m‖ * ‖∑ k ∈ sK, b k * CMGold.qCharEval χ k‖) ≤
      (1 / (L : ℝ)) * ∑ c ∈ S_c,
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep1
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq S_c
    (fun c => Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a))
    (fun c => Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b))
  have hbound_ls : ∀ (R : ℝ) (_hR : 1 ≤ R) (s : Finset (𝓞 K7))
      (_hs : ∀ n ∈ s, ∀ v, |realVal n v| ≤ R) (f : 𝓞 K7 → ℂ),
      ∑ c ∈ S_c, (Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s f)) ^ 2 ≤
        kLSBoxC * (((2 * L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖f n‖ ^ 2) := by
    intro R hR s hs f
    have heq : ∑ c ∈ S_c, (Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s f)) ^ 2 =
        ∑ c ∈ S_c, ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s f := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hP_nn : 0 ≤ kPrimCharSum c s f := by
        unfold kPrimCharSum; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hP_nn)
    rw [heq]
    have hsub : ∑ c ∈ S_c, ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s f ≤
        ∑ c ∈ kPrimaryBall (2 * L), ((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c s f := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => ?_
      have hP_nn : 0 ≤ kPrimCharSum c s f := by
        unfold kPrimCharSum; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hP_nn
    have hls := shanks_large_sieve_box (2 * L) h2L R hR s hs f
    have hcast : ((2 * L : ℕ) : ℝ) = (2 * L : ℝ) := by push_cast; ring
    rw [hcast] at hls
    have hnn : 0 ≤ ((2 * L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖f n‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact hsub.trans (hls.trans (by
      calc kLSBoxConst * ((2 * L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖f n‖ ^ 2
          = kLSBoxConst * (((2 * L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖f n‖ ^ 2) := by ring
        _ ≤ kLSBoxC * (((2 * L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖f n‖ ^ 2) :=
            mul_le_mul_of_nonneg_right kLSBoxConst_le_kLSBoxC hnn))
  have hM_ls := hbound_ls R_M hRM sM hsM a
  have hK_ls := hbound_ls R_K hRK sK hsK b
  have hM_nn : 0 ≤ ((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hK_nn : 0 ≤ ((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hinner_le : ∑ c ∈ S_c,
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b) ≤
      kLSBoxC *
        Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
        Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2) := by
    have hlhs_nn : 0 ≤ ∑ c ∈ S_c,
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hrhs_nn : 0 ≤ kLSBoxC *
        Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
        Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2) := by
      have := kLSBoxC_pos; positivity
    have hsq : (∑ c ∈ S_c,
          Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
          Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b)) ^ 2 ≤
        (kLSBoxC *
          Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
          Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2)) ^ 2 := by
      calc _ ≤ (kLSBoxC * (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2)) *
               (kLSBoxC * (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2)) :=
            hcs2.trans (mul_le_mul hM_ls hK_ls (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg kLSBoxC_pos.le hM_nn))
        _ = (kLSBoxC *
              Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
              Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2)) ^ 2 := by
            rw [mul_pow (kLSBoxC * _), mul_pow kLSBoxC, Real.sq_sqrt hM_nn, Real.sq_sqrt hK_nn]; ring
    nlinarith [sq_nonneg ((∑ c ∈ S_c,
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sM a) *
        Real.sqrt (((CMGold.nrm c : ℝ) / (kPhi c : ℝ)) * kPrimCharSum c sK b)) -
      kLSBoxC *
        Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
        Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2))]
  calc _ ≤ (1 / (L : ℝ)) * (kLSBoxC *
            Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
            Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2)) :=
        hsum_step.trans (mul_le_mul_of_nonneg_left hinner_le (by positivity))
    _ = (kLSBoxC / (L : ℝ)) *
          Real.sqrt (((2 * L : ℝ) ^ 2 + R_M ^ 3) * ∑ m ∈ sM, ‖a m‖ ^ 2) *
          Real.sqrt (((2 * L : ℝ) ^ 2 + R_K ^ 3) * ∑ k ∈ sK, ‖b k‖ ^ 2) := by ring

/-! ### Section 4: Bilinear congruence sums and primitive character reduction -/

/-- Primary-divisor Dirichlet convolution on `𝓞 K7`. -/
def kConv (α β : 𝓞 K7 → ℂ) (x : 𝓞 K7) : ℂ :=
  ∑ m ∈ kDivisors x, α m * β (kDiv x m)

/-- Bilinear congruence sum over `embBox L U` in residue class `a (mod d)`. -/
def kBilinCong (L U : InfinitePlace K7 → ℝ) (α β : 𝓞 K7 → ℂ) (d a : 𝓞 K7) : ℂ :=
  ∑ x ∈ (embBox L U).filter (fun x => CMGold.qModMk d x = CMGold.qModMk d a), kConv α β x

/-- Principal-character main term for `kBilinCong`. -/
def kBilinMain (L U : InfinitePlace K7 → ℝ) (α β : 𝓞 K7 → ℂ) (d : 𝓞 K7) : ℂ :=
  (1 / (kPhi d : ℂ)) * ∑ x ∈ (embBox L U).filter (fun x => IsCoprime x d), kConv α β x

/-- Primary support set of `m` with `S^(3 δ) ≤ N(m) ≤ S^(3 (1 - δ))`. -/
def kSupportM (S δ : ℝ) : Finset (𝓞 K7) :=
  (kPrimaryBall ⌊S ^ (3 * (1 - δ))⌋₊).filter (fun m => S ^ (3 * δ) ≤ (CMGold.nrm m : ℝ))

/-- Shifted `m'`-set after dividing out primary divisor `g`: `{ kDiv m g | m ∈ kSupportM S δ, g ∣ m }`. -/
def kShiftedBoxM (S δ : ℝ) (g : 𝓞 K7) : Finset (𝓞 K7) :=
  ((kSupportM S δ).filter (fun m => g ∣ m)).image (fun m => kDiv m g)

/-- Shifted bilinear character sum for a character `χ` mod `c`, after pulling out divisors `g, h`. -/
def kShiftedBilinSum (L U : InfinitePlace K7 → ℝ) (S δ : ℝ) (α β : 𝓞 K7 → ℂ)
    (g h : 𝓞 K7) {c : 𝓞 K7} (χ : CMGold.QChar c) : ℂ :=
  ∑ m' ∈ kShiftedBoxM S δ g,
    ∑ k' ∈ embBox (fun v => L v / (realVal g v * realVal m' v * realVal h v))
                  (fun v => U v / (realVal g v * realVal m' v * realVal h v)),
      α (g * m') * β (h * k') * CMGold.qCharEval χ m' * CMGold.qCharEval χ k'

lemma mem_kSupportM {S δ : ℝ} (hS : 1 ≤ S) (_hδ2 : δ ≤ 1 / 2) {m : 𝓞 K7} :
    m ∈ kSupportM S δ ↔
      IsPrimary m ∧ S ^ (3 * δ) ≤ (CMGold.nrm m : ℝ) ∧
        (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - δ)) := by
  have hpow_nn : 0 ≤ S ^ (3 * (1 - δ)) := by positivity
  simp only [kSupportM, Finset.mem_filter, mem_kPrimaryBall]
  constructor
  · rintro ⟨⟨hm, hle⟩, hge⟩
    exact ⟨hm, hge, (Nat.le_floor_iff hpow_nn).1 hle⟩
  · rintro ⟨hm, hge, hle⟩
    exact ⟨⟨hm, (Nat.le_floor_iff hpow_nn).2 hle⟩, hge⟩

lemma mem_kShiftedBoxM {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2) {g : 𝓞 K7} (hg : g ≠ 0)
    {m' : 𝓞 K7} :
    m' ∈ kShiftedBoxM S δ g ↔
      IsPrimary (g * m') ∧ S ^ (3 * δ) ≤ (CMGold.nrm (g * m') : ℝ) ∧
        (CMGold.nrm (g * m') : ℝ) ≤ S ^ (3 * (1 - δ)) := by
  unfold kShiftedBoxM
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.1 hm with ⟨hmS, hgm⟩
    rw [mul_kDiv hgm]
    exact (mem_kSupportM hS hδ2).1 hmS
  · intro h
    refine ⟨g * m', Finset.mem_filter.2 ⟨(mem_kSupportM hS hδ2).2 h, dvd_mul_right g m'⟩,
      kDiv_mul_left hg⟩

lemma kShiftedBoxM_ne_zero {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2) {g : 𝓞 K7} (hg : g ≠ 0)
    {m' : 𝓞 K7} (hm' : m' ∈ kShiftedBoxM S δ g) : m' ≠ 0 := by
  have hgp := ((mem_kShiftedBoxM hS hδ2 hg).1 hm').1
  intro h0
  apply isPrimary_ne_zero hgp
  rw [h0, mul_zero]

lemma kShiftedBoxM_realVal_pos {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2) {g : 𝓞 K7}
    (hg : IsPrimary g) {m' : 𝓞 K7} (hm' : m' ∈ kShiftedBoxM S δ g) (v : InfinitePlace K7) :
    0 < realVal m' v := by
  have hgp := ((mem_kShiftedBoxM hS hδ2 (isPrimary_ne_zero hg)).1 hm').1
  have hpos := realVal_pos_of_isPrimary hgp v
  rw [realVal_mul] at hpos
  exact pos_of_mul_pos_right hpos (realVal_pos_of_isPrimary hg v).le

lemma primary_injOn_kShiftedBoxM {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2) {g : 𝓞 K7}
    (hg : g ≠ 0) :
    Set.InjOn primary (kShiftedBoxM S δ g : Set (𝓞 K7)) := by
  intro m1 hm1 m2 hm2 heq
  have hp1 := ((mem_kShiftedBoxM hS hδ2 hg).1 hm1).1
  have hp2 := ((mem_kShiftedBoxM hS hδ2 hg).1 hm2).1
  have hass : Associated m1 m2 := associated_iff_primary_eq.2 heq
  have hassg : Associated (g * m1) (g * m2) := hass.mul_left g
  have hgm : g * m1 = g * m2 := primary_unique hp1 hp2 hassg
  exact mul_left_cancel₀ hg hgm

/-- Character orthogonality identity for `kBilinCong - kBilinMain`. -/
lemma kBilinCong_sub_main {L U : InfinitePlace K7 → ℝ} {α β : 𝓞 K7 → ℂ}
    {d a : 𝓞 K7} (hd : d ≠ 0) (ha : IsCoprime a d) :
    kBilinCong L U α β d a - kBilinMain L U α β d =
      letI : Fintype (CMGold.QChar d) := CMGold.fintypeQChar hd
      (1 / (kPhi d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1),
          starRingEnd ℂ (CMGold.qCharEval χ a) *
            ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x := by
  let _ : Fintype (CMGold.QChar d) := CMGold.fintypeQChar hd
  have hphi_ne : (kPhi d : ℂ) ≠ 0 := by exact_mod_cast (kPhi_pos hd).ne'
  have horth : kBilinCong L U α β d a =
      (1 / (kPhi d : ℂ)) * ∑ χ : CMGold.QChar d,
        starRingEnd ℂ (CMGold.qCharEval χ a) *
          ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x := by
    unfold kBilinCong
    rw [Finset.sum_filter]
    have hrhs : (1 / (kPhi d : ℂ)) * ∑ χ : CMGold.QChar d,
          starRingEnd ℂ (CMGold.qCharEval χ a) *
            ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x =
        ∑ x ∈ embBox L U, kConv α β x *
          ((1 / (kPhi d : ℂ)) * ∑ χ : CMGold.QChar d,
            starRingEnd ℂ (CMGold.qCharEval χ a) * CMGold.qCharEval χ x) := by
      rw [Finset.mul_sum]
      have h1 : ∀ χ : CMGold.QChar d,
          (1 / (kPhi d : ℂ)) * (starRingEnd ℂ (CMGold.qCharEval χ a) *
            ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x) =
          ∑ x ∈ embBox L U, kConv α β x *
            ((1 / (kPhi d : ℂ)) * (starRingEnd ℂ (CMGold.qCharEval χ a) *
              CMGold.qCharEval χ x)) := by
        intro χ
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl fun χ _ => h1 χ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [CMGold.sum_qChar_eval_orthog hd ha x, qTotient_eq_kPhi hd]
    by_cases heq : CMGold.qModMk d x = CMGold.qModMk d a
    · rw [ite_eq_left heq, ite_eq_left heq, one_div, inv_mul_cancel₀ hphi_ne, mul_one]
    · rw [ite_eq_right heq, ite_eq_right heq, mul_zero, mul_zero]
  rw [horth]
  have hsplit : ∑ χ : CMGold.QChar d,
        starRingEnd ℂ (CMGold.qCharEval χ a) *
          ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x =
      (∑ x ∈ (embBox L U).filter (fun x => IsCoprime x d), kConv α β x) +
      ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1),
        starRingEnd ℂ (CMGold.qCharEval χ a) *
          ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : CMGold.QChar d))]
    congr 1
    · rw [CMGold.qCharEval_one_apply, ite_eq_left ha, map_one, one_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [CMGold.qCharEval_one_apply]
      by_cases hc : IsCoprime x d
      · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
      · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext χ; simp
  rw [hsplit, mul_add]
  unfold kBilinMain
  ring

/-- Rewrite the convolution character sum on `embBox L U` as a double sum over `(m, k)`. -/
lemma sum_embBox_kConv_eq {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2)
    {α β : 𝓞 K7 → ℂ}
    (hα_supp : ∀ m, α m ≠ 0 →
      S ^ (3 * δ) ≤ (CMGold.nrm m : ℝ) ∧ (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - δ)))
    {d : 𝓞 K7} (χ : CMGold.QChar d) :
    ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x =
      ∑ m ∈ kSupportM S δ,
        ∑ k ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v),
          α m * β k * CMGold.qCharEval χ m * CMGold.qCharEval χ k := by
  have hlhs : ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x =
      ∑ x ∈ embBox L U, ∑ m ∈ (kDivisors x).filter (fun m => m ∈ kSupportM S δ),
        α m * β (kDiv x m) * CMGold.qCharEval χ x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold kConv
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hα0 : α m = 0
    · simp [hα0]
    · have hmS : m ∈ kSupportM S δ :=
        (mem_kSupportM hS hδ2).2 ⟨(mem_kDivisors.1 hm).2.1, (hα_supp m hα0).1, (hα_supp m hα0).2⟩
      rw [ite_eq_left hmS]
  rw [hlhs]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => (⟨p.2, kDiv p.1 p.2⟩ : (m : 𝓞 K7) × 𝓞 K7)) ?_ ?_ ?_ ?_
  · rintro ⟨x, m⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hx, hm⟩
    rcases Finset.mem_filter.1 hm with ⟨hmd, hmS⟩
    have hm_prim : IsPrimary m := (mem_kDivisors.1 hmd).2.1
    have hmdvd : m ∣ x := (mem_kDivisors.1 hmd).2.2
    refine Finset.mem_sigma.2 ⟨hmS, mem_embBox.2 fun v => ?_⟩
    have hm_pos : 0 < realVal m v := realVal_pos_of_isPrimary hm_prim v
    have hxv : realVal x v = realVal m v * realVal (kDiv x m) v := by
      rw [← realVal_mul, mul_kDiv hmdvd]
    have hbx := (mem_embBox.1 hx) v
    rw [le_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
    constructor <;> linarith
  · rintro ⟨x1, m1⟩ hp1 ⟨x2, m2⟩ hp2 heq
    have hm12 : m1 = m2 := congrArg Sigma.fst heq
    subst hm12
    have hk12 : kDiv x1 m1 = kDiv x2 m1 := by
      simpa using heq
    rcases Finset.mem_sigma.1 hp1 with ⟨_, hm1⟩
    rcases Finset.mem_sigma.1 hp2 with ⟨_, hm2⟩
    have hd1 : m1 ∣ x1 := (mem_kDivisors.1 (Finset.mem_filter.1 hm1).1).2.2
    have hd2 : m1 ∣ x2 := (mem_kDivisors.1 (Finset.mem_filter.1 hm2).1).2.2
    have hx12 : x1 = x2 := by rw [← mul_kDiv hd1, ← mul_kDiv hd2, hk12]
    subst hx12
    rfl
  · rintro ⟨m, k⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hmS, hk⟩
    have hm_prim : IsPrimary m := ((mem_kSupportM hS hδ2).1 hmS).1
    have hm0 : m ≠ 0 := isPrimary_ne_zero hm_prim
    have hmk_box : m * k ∈ embBox L U := by
      refine mem_embBox.2 fun v => ?_
      have hm_pos : 0 < realVal m v := realVal_pos_of_isPrimary hm_prim v
      have hbk := (mem_embBox.1 hk) v
      rw [le_div_iff₀ hm_pos, div_le_iff₀ hm_pos] at hbk
      rw [realVal_mul]
      exact ⟨by linarith, by linarith⟩
    have hmk0 : m * k ≠ 0 := embBox_ne_zero hL hmk_box
    refine ⟨⟨m * k, m⟩, Finset.mem_sigma.2 ⟨hmk_box, Finset.mem_filter.2
      ⟨mem_kDivisors.2 ⟨hmk0, hm_prim, dvd_mul_right m k⟩, hmS⟩⟩, ?_⟩
    simp only [kDiv_mul_left hm0]
  · rintro ⟨x, m⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨_, hm⟩
    have hmdvd : m ∣ x := (mem_kDivisors.1 (Finset.mem_filter.1 hm).1).2.2
    have hx_eq : x = m * kDiv x m := (mul_kDiv hmdvd).symm
    have hcm : CMGold.qCharEval χ x = CMGold.qCharEval χ m * CMGold.qCharEval χ (kDiv x m) := by
      conv_lhs => rw [hx_eq]
      exact CMGold.qCharEval_mul χ m (kDiv x m)
    rw [hcm]
    ring

/-- Mobius expansion pulling divisors `g, h` of `r = primary (kDiv d c)` out of an
imprimitive character `χ : CMGold.QChar d`. -/
lemma imprimitive_bilinear_sum_le {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2)
    {α β : 𝓞 K7 → ℂ}
    (hα_supp : ∀ m, α m ≠ 0 →
      S ^ (3 * δ) ≤ (CMGold.nrm m : ℝ) ∧ (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - δ)))
    {d : 𝓞 K7} (hd : d ≠ 0) (χ : CMGold.QChar d) :
    let c := kConductor hd χ
    let χs := kPrimitiveChar hd χ
    let r := primary (kDiv d c)
    ‖∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖ ≤
      ∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
        ‖kShiftedBilinSum L U S δ α β g h χs‖ := by
  intro c χs r
  have hc_dvd : c ∣ d := kConductor_dvd hd χ
  have hc0 : c ≠ 0 := kConductor_ne_zero hd χ
  have hr0 : r ≠ 0 := primary_ne_zero_iff.2 (kDiv_ne_zero hd hc_dvd)
  have hd_ass : Associated (c * r) d := by
    have h := (primary_associated (kDiv d c)).mul_left c
    rwa [mul_kDiv hc_dvd] at h
  have hchar_eq : ∀ z : 𝓞 K7, z ≠ 0 →
      CMGold.qCharEval χ z =
        (∑ g ∈ kDivisors r, if g ∣ z then (kMu g : ℂ) else 0) * CMGold.qCharEval χs z := by
    intro z hz
    rw [← kMu_coprime_indicator hz hr0]
    by_cases hcop_d : IsCoprime z d
    · have hcop_r : IsCoprime z r := by
        rcases hd_ass with ⟨u, hu⟩
        rw [← hu] at hcop_d
        exact (hcop_d.of_mul_right_left).of_mul_right_right
      rw [ite_eq_left hcop_r, one_mul, kPrimitiveChar_eval_of_isCoprime hd χ hcop_d]
    · rw [CMGold.qCharEval_eq_zero_of_not_isCoprime χ hcop_d]
      by_cases hcop_r : IsCoprime z r
      · rw [ite_eq_left hcop_r, one_mul]
        have hncop_c : ¬ IsCoprime z c := by
          intro hcop_c
          apply hcop_d
          rcases hd_ass with ⟨u, hu⟩
          rw [← hu]
          have hcu : IsCoprime z (u : 𝓞 K7) :=
            ⟨0, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7), by rw [zero_mul, zero_add, mul_comm, Units.mul_inv]⟩
          exact (hcop_c.mul_right hcop_r).mul_right hcu
        rw [CMGold.qCharEval_eq_zero_of_not_isCoprime χs hncop_c]
      · rw [ite_eq_right hcop_r, zero_mul]
  rw [sum_embBox_kConv_eq hL hS hδ2 hα_supp χ]
  have hexpand :
      ∑ m ∈ kSupportM S δ,
        ∑ k ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v),
          α m * β k * CMGold.qCharEval χ m * CMGold.qCharEval χ k =
      ∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
        (kMu g : ℂ) * (kMu h : ℂ) * CMGold.qCharEval χs g * CMGold.qCharEval χs h *
          kShiftedBilinSum L U S δ α β g h χs := by
    have h1 :
        ∑ m ∈ kSupportM S δ,
          ∑ k ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v),
            α m * β k * CMGold.qCharEval χ m * CMGold.qCharEval χ k =
        ∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
          ∑ m ∈ (kSupportM S δ).filter (fun m => g ∣ m),
            ∑ k ∈ (embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v)).filter
                (fun k => h ∣ k),
              (kMu g : ℂ) * (kMu h : ℂ) *
                (α m * β k * CMGold.qCharEval χs m * CMGold.qCharEval χs k) := by
      have hterm : ∀ m ∈ kSupportM S δ,
          ∑ k ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v),
            α m * β k * CMGold.qCharEval χ m * CMGold.qCharEval χ k =
          ∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
            ∑ k ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v),
              (if g ∣ m then (kMu g : ℂ) else 0) * (if h ∣ k then (kMu h : ℂ) else 0) *
                (α m * β k * CMGold.qCharEval χs m * CMGold.qCharEval χs k) := by
        intro m hm
        have hm_prim : IsPrimary m := ((mem_kSupportM hS hδ2).1 hm).1
        have hm0 : m ≠ 0 := isPrimary_ne_zero hm_prim
        have hinner : ∀ k ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v),
            α m * β k * CMGold.qCharEval χ m * CMGold.qCharEval χ k =
            ∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
              (if g ∣ m then (kMu g : ℂ) else 0) * (if h ∣ k then (kMu h : ℂ) else 0) *
                (α m * β k * CMGold.qCharEval χs m * CMGold.qCharEval χs k) := by
          intro k hk
          have hk0 : k ≠ 0 := embBox_ne_zero
            (fun v => div_pos (hL v) (realVal_pos_of_isPrimary hm_prim v)) hk
          rw [hchar_eq m hm0, hchar_eq k hk0]
          calc α m * β k * ((∑ g ∈ kDivisors r, if g ∣ m then (kMu g : ℂ) else 0) *
                  CMGold.qCharEval χs m) *
                ((∑ h ∈ kDivisors r, if h ∣ k then (kMu h : ℂ) else 0) *
                  CMGold.qCharEval χs k)
              = ((∑ g ∈ kDivisors r, if g ∣ m then (kMu g : ℂ) else 0) *
                  (∑ h ∈ kDivisors r, if h ∣ k then (kMu h : ℂ) else 0)) *
                  (α m * β k * CMGold.qCharEval χs m * CMGold.qCharEval χs k) := by ring
            _ = (∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
                  (if g ∣ m then (kMu g : ℂ) else 0) * (if h ∣ k then (kMu h : ℂ) else 0)) *
                  (α m * β k * CMGold.qCharEval χs m * CMGold.qCharEval χs k) := by
                rw [Finset.sum_mul_sum]
            _ = ∑ g ∈ kDivisors r, ∑ h ∈ kDivisors r,
                  (if g ∣ m then (kMu g : ℂ) else 0) * (if h ∣ k then (kMu h : ℂ) else 0) *
                    (α m * β k * CMGold.qCharEval χs m * CMGold.qCharEval χs k) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun g _ => Finset.sum_mul _ _ _
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_filter (p := fun m => g ∣ m)]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hgm : g ∣ m
      · simp_rw [ite_eq_left hgm]
        rw [Finset.sum_filter (p := fun k => h ∣ k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhk : h ∣ k
        · rw [ite_eq_left hhk, ite_eq_left hhk]
        · rw [ite_eq_right hhk, ite_eq_right hhk, mul_zero, zero_mul]
      · simp_rw [ite_eq_right hgm]
        exact Finset.sum_eq_zero fun k _ => by rw [zero_mul, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => ?_
    have hgp : IsPrimary g := (mem_kDivisors.1 hg).2.1
    have hhp : IsPrimary h := (mem_kDivisors.1 hh).2.1
    have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
    have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
    unfold kShiftedBilinSum
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun m => kDiv m g) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_image_of_mem _ hm
    · intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      have h1d : g ∣ m1 := (Finset.mem_filter.1 hm1).2
      have h2d : g ∣ m2 := (Finset.mem_filter.1 hm2).2
      rw [← mul_kDiv h1d, ← mul_kDiv h2d, heq]
    · intro m' hm'
      rcases Finset.mem_image.1 hm' with ⟨m, hm, rfl⟩
      exact ⟨m, hm, rfl⟩
    · intro m hm
      have hgm : g ∣ m := (Finset.mem_filter.1 hm).2
      have hm_eq : g * kDiv m g = m := mul_kDiv hgm
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => kDiv k h) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.1 hk with ⟨hkB, hhk⟩
        refine mem_embBox.2 fun v => ?_
        have hbv := (mem_embBox.1 hkB) v
        have hmv_pos : 0 < realVal m v :=
          realVal_pos_of_isPrimary ((mem_kSupportM hS hδ2).1 (Finset.mem_filter.1 hm).1).1 v
        have hhv_pos : 0 < realVal h v := realVal_pos_of_isPrimary hhp v
        have hgm_v : realVal g v * realVal (kDiv m g) v = realVal m v := by
          rw [← realVal_mul, hm_eq]
        have hhk_v : realVal h v * realVal (kDiv k h) v = realVal k v := by
          rw [← realVal_mul, mul_kDiv hhk]
        rw [hgm_v, le_div_iff₀ (mul_pos hmv_pos hhv_pos),
          div_le_iff₀ (mul_pos hmv_pos hhv_pos)]
        rw [le_div_iff₀ hmv_pos, div_le_iff₀ hmv_pos] at hbv
        constructor
        · calc L v ≤ realVal k v * realVal m v := hbv.1
            _ = realVal (kDiv k h) v * (realVal m v * realVal h v) := by
                rw [← hhk_v]; ring
        · calc realVal (kDiv k h) v * (realVal m v * realVal h v)
              = realVal k v * realVal m v := by rw [← hhk_v]; ring
            _ ≤ U v := hbv.2
      · intro k1 hk1 k2 hk2 heq
        dsimp only at heq
        have h1d : h ∣ k1 := (Finset.mem_filter.1 hk1).2
        have h2d : h ∣ k2 := (Finset.mem_filter.1 hk2).2
        rw [← mul_kDiv h1d, ← mul_kDiv h2d, heq]
      · intro k' hk'
        have hkB : h * k' ∈ embBox (fun v => L v / realVal m v) (fun v => U v / realVal m v) := by
          refine mem_embBox.2 fun v => ?_
          have hbv := (mem_embBox.1 hk') v
          have hmv_pos : 0 < realVal m v :=
            realVal_pos_of_isPrimary ((mem_kSupportM hS hδ2).1 (Finset.mem_filter.1 hm).1).1 v
          have hhv_pos : 0 < realVal h v := realVal_pos_of_isPrimary hhp v
          have hgm_v : realVal g v * realVal (kDiv m g) v = realVal m v := by
            rw [← realVal_mul, hm_eq]
          rw [hgm_v, le_div_iff₀ (mul_pos hmv_pos hhv_pos),
            div_le_iff₀ (mul_pos hmv_pos hhv_pos)] at hbv
          rw [le_div_iff₀ hmv_pos, div_le_iff₀ hmv_pos, realVal_mul]
          constructor
          · linarith [hbv.1]
          · linarith [hbv.2]
        exact ⟨h * k', Finset.mem_filter.2 ⟨hkB, dvd_mul_right h k'⟩, kDiv_mul_left hh0⟩
      · intro k hk
        have hhk : h ∣ k := (Finset.mem_filter.1 hk).2
        have hk_eq : h * kDiv k h = k := mul_kDiv hhk
        rw [hm_eq, hk_eq]
        have hcm : CMGold.qCharEval χs m = CMGold.qCharEval χs g * CMGold.qCharEval χs (kDiv m g) := by
          conv_lhs => rw [← hm_eq, CMGold.qCharEval_mul]
        have hck : CMGold.qCharEval χs k = CMGold.qCharEval χs h * CMGold.qCharEval χs (kDiv k h) := by
          conv_lhs => rw [← hk_eq, CMGold.qCharEval_mul]
        rw [hcm, hck]
        ring
  rw [hexpand]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hmu_le : ∀ z : 𝓞 K7, ‖(kMu z : ℂ)‖ ≤ 1 := fun z => by
    rw [Complex.norm_intCast]
    unfold kMu
    split_ifs <;> simp
  have h1 := hmu_le g
  have h2 := hmu_le h
  have h3 := CMGold.norm_qCharEval_le_one hc0 χs g
  have h4 := CMGold.norm_qCharEval_le_one hc0 χs h
  have hprod_le : ‖(kMu g : ℂ)‖ * ‖(kMu h : ℂ)‖ *
      ‖CMGold.qCharEval χs g‖ * ‖CMGold.qCharEval χs h‖ ≤ 1 := by
    calc ‖(kMu g : ℂ)‖ * ‖(kMu h : ℂ)‖ * ‖CMGold.qCharEval χs g‖ * ‖CMGold.qCharEval χs h‖
        ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  exact mul_le_of_le_one_left (norm_nonneg _) hprod_le

/-- Primitive character reduction for `∑_{d ≤ Q} ‖kBilinCong - kBilinMain‖`, retaining the sharp
conductor bound `CMGold.nrm c ≤ Q / CMGold.nrm (kPrimaryLcm g h)`. -/
lemma bilinear_char_sum_reduction {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    {S δ : ℝ} (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2)
    {Q : ℕ} (hQ : 1 ≤ Q) (α β : 𝓞 K7 → ℂ)
    (hα_supp : ∀ m, α m ≠ 0 →
      S ^ (3 * δ) ≤ (CMGold.nrm m : ℝ) ∧ (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - δ)))
    (a : 𝓞 K7) :
    ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤
    (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 *
      ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
              (fun c => 1 < CMGold.nrm c),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ‖kShiftedBilinSum L U S δ α β g h χ‖) := by
  let S_prim (g h c : 𝓞 K7) : ℝ :=
    if hc : c = 0 then 0 else
      letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
      ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
        ‖kShiftedBilinSum L U S δ α β g h χ‖
  have hS_nn : ∀ g h c, 0 ≤ S_prim g h c := fun g h c => by
    dsimp only [S_prim]; split_ifs with hc
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hper_d : ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤
      (1 / (kPhi d : ℝ)) *
        ∑ c ∈ (kDivisors d).filter (fun c => 1 < CMGold.nrm c),
          ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
            S_prim g h c := by
    intro d hd_mem
    rcases Finset.mem_filter.1 hd_mem with ⟨hdB, hcop⟩
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hdB).1
    let _ : Fintype (CMGold.QChar d) := CMGold.fintypeQChar hd0
    rw [kBilinCong_sub_main hd0 hcop, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    rw [← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : ‖∑ χ ∈ (Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1),
          starRingEnd ℂ (CMGold.qCharEval χ a) *
            ∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖ ≤
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1),
          ‖∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (CMGold.norm_qCharEval_le_one hd0 χ a)
    refine htri.trans ?_
    have hgroup :
        ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1),
          ‖∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖ =
        ∑ c ∈ (kDivisors d).filter (fun c => 1 < CMGold.nrm c),
          ∑ χ ∈ ((Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1)).filter
              (fun χ => kConductor hd0 χ = c),
            ‖∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun χ => kConductor hd0 χ)
        (t := (kDivisors d).filter (fun c => 1 < CMGold.nrm c))]
      intro χ hχ
      have hne : χ ≠ 1 := (Finset.mem_filter.1 hχ).2
      exact Finset.mem_filter.2 ⟨mem_kDivisors.2
        ⟨hd0, kConductor_isPrimary hd0 χ, kConductor_dvd hd0 χ⟩,
        one_lt_nrm_kConductor_of_ne_one hd0 hne⟩
    rw [hgroup]
    refine Finset.sum_le_sum fun c hc => ?_
    rcases Finset.mem_filter.1 hc with ⟨hcd_div, _⟩
    have hcp : IsPrimary c := (mem_kDivisors.1 hcd_div).2.1
    have hc0 : c ≠ 0 := isPrimary_ne_zero hcp
    have hcd : c ∣ d := (mem_kDivisors.1 hcd_div).2.2
    let _ : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc0
    let F_c := ((Finset.univ : Finset (CMGold.QChar d)).filter (fun χ => χ ≠ 1)).filter
      (fun χ => kConductor hd0 χ = c)
    let lift_c (χ : CMGold.QChar d) : CMGold.QChar c :=
      if h : kConductor hd0 χ = c then
        CMGold.qChangeLevel (dvd_of_eq h) (kPrimitiveChar hd0 χ)
      else 1
    have hstep_χ : ∀ χ ∈ F_c,
        ‖∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖ ≤
        ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
          ‖kShiftedBilinSum L U S δ α β g h (lift_c χ)‖ := by
      intro χ hχ
      have heq : kConductor hd0 χ = c := (Finset.mem_filter.1 hχ).2
      have himp := imprimitive_bilinear_sum_le (U := U) (β := β) hL hS hδ2 hα_supp hd0 χ
      have hsum_eq :
          ∑ g ∈ kDivisors (primary (kDiv d (kConductor hd0 χ))),
            ∑ h ∈ kDivisors (primary (kDiv d (kConductor hd0 χ))),
              ‖kShiftedBilinSum L U S δ α β g h (kPrimitiveChar hd0 χ)‖ =
          ∑ g ∈ kDivisors (primary (kDiv d c)),
            ∑ h ∈ kDivisors (primary (kDiv d c)),
              ‖kShiftedBilinSum L U S δ α β g h (lift_c χ)‖ := by
        dsimp only [lift_c]
        rw [dite_eq_left heq]
        have heq_r : primary (kDiv d (kConductor hd0 χ)) = primary (kDiv d c) := by rw [heq]
        rw [heq_r]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        congr 1
        unfold kShiftedBilinSum
        refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun k' _ => ?_
        have heval : ∀ z : 𝓞 K7,
            CMGold.qCharEval (kPrimitiveChar hd0 χ) z =
              CMGold.qCharEval (CMGold.qChangeLevel (dvd_of_eq heq) (kPrimitiveChar hd0 χ)) z := by
          intro z
          by_cases hcop_z : IsCoprime z c
          · exact (CMGold.qChangeLevel_eval_of_isCoprime (dvd_of_eq heq)
              (kPrimitiveChar hd0 χ) hcop_z).symm
          · have hcop_k : ¬ IsCoprime z (kConductor hd0 χ) := by rwa [heq]
            rw [CMGold.qCharEval_eq_zero_of_not_isCoprime (kPrimitiveChar hd0 χ) hcop_k,
              CMGold.qCharEval_eq_zero_of_not_isCoprime
                (CMGold.qChangeLevel (dvd_of_eq heq) (kPrimitiveChar hd0 χ)) hcop_z]
        rw [heval m', heval k']
      exact himp.trans_eq hsum_eq
    calc ∑ χ ∈ F_c, ‖∑ x ∈ embBox L U, kConv α β x * CMGold.qCharEval χ x‖
        ≤ ∑ χ ∈ F_c, ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
            ‖kShiftedBilinSum L U S δ α β g h (lift_c χ)‖ := Finset.sum_le_sum hstep_χ
      _ = ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
            ∑ χ ∈ F_c, ‖kShiftedBilinSum L U S δ α β g h (lift_c χ)‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ ≤ ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
            S_prim g h c := by
          refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => ?_
          dsimp only [S_prim]
          simp only [hc0, ↓reduceDIte]
          refine sum_le_sum_of_injOn_nonneg lift_c ?_ ?_ (fun _ _ => norm_nonneg _)
          · intro χ hχ
            have heq : kConductor hd0 χ = c := (Finset.mem_filter.1 hχ).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            dsimp only [lift_c]
            rw [dite_eq_left heq]
            exact qIsPrimitive_qChangeLevel_of_associated (dvd_of_eq heq)
              (by rw [heq]) (kPrimitiveChar_isPrimitive hd0 χ)
          · intro χ1 hχ1 χ2 hχ2 hl
            have heq1 : kConductor hd0 χ1 = c := (Finset.mem_filter.1 hχ1).2
            have heq2 : kConductor hd0 χ2 = c := (Finset.mem_filter.1 hχ2).2
            dsimp only [lift_c] at hl
            rw [dite_eq_left heq1, dite_eq_left heq2] at hl
            have hback1 : CMGold.qChangeLevel hcd
                (CMGold.qChangeLevel (dvd_of_eq heq1) (kPrimitiveChar hd0 χ1)) = χ1 := by
              rw [CMGold.qChangeLevel_trans]
              exact (eq_qChangeLevel_kPrimitiveChar hd0 χ1).symm
            have hback2 : CMGold.qChangeLevel hcd
                (CMGold.qChangeLevel (dvd_of_eq heq2) (kPrimitiveChar hd0 χ2)) = χ2 := by
              rw [CMGold.qChangeLevel_trans]
              exact (eq_qChangeLevel_kPrimitiveChar hd0 χ2).symm
            rw [← hback1, ← hback2, hl]
  have hsum_d :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤
      ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
        ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
            (fun c => 1 < CMGold.nrm c),
          (∑ r ∈ (kPrimaryBall Q).filter (fun r => CMGold.nrm c * CMGold.nrm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
            (1 / (kPhi (primary (c * r)) : ℝ))) * S_prim g h c := by
    have hstep1 :
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖kBilinCong L U α β d a - kBilinMain L U α β d‖ ≤
        ∑ d ∈ kPrimaryBall Q, (1 / (kPhi d : ℝ)) *
          ∑ c ∈ (kDivisors d).filter (fun c => 1 < CMGold.nrm c),
            ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
              S_prim g h c :=
      (Finset.sum_le_sum hper_d).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ =>
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => hS_nn _ _ _))
    refine hstep1.trans ?_
    have hrewrite :
        ∑ d ∈ kPrimaryBall Q, (1 / (kPhi d : ℝ)) *
          ∑ c ∈ (kDivisors d).filter (fun c => 1 < CMGold.nrm c),
            ∑ g ∈ kDivisors (primary (kDiv d c)), ∑ h ∈ kDivisors (primary (kDiv d c)),
              S_prim g h c =
        ∑ d ∈ kPrimaryBall Q,
          ∑ c ∈ (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c),
            ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
              if c ∣ d ∧ g ∣ primary (kDiv d c) ∧ h ∣ primary (kDiv d c)
              then (1 / (kPhi d : ℝ)) * S_prim g h c else 0 := by
      refine Finset.sum_congr rfl fun d hdB => ?_
      rcases mem_kPrimaryBall.1 hdB with ⟨hdp, hdQ⟩
      have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
      rw [Finset.mul_sum]
      have hsub_c : (kDivisors d).filter (fun c => 1 < CMGold.nrm c) ⊆
          (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c) := by
        intro c hc
        rcases Finset.mem_filter.1 hc with ⟨hcd, hgt⟩
        rcases mem_kDivisors.1 hcd with ⟨_, hcp, hdvd⟩
        exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2
          ⟨hcp, (CMGold.nrm_le_of_dvd hd0 hdvd).trans hdQ⟩, hgt⟩
      symm
      rw [← Finset.sum_subset hsub_c]
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hcd_div : c ∣ d := (mem_kDivisors.1 (Finset.mem_filter.1 hc).1).2.2
        have hr0 : primary (kDiv d c) ≠ 0 := primary_ne_zero_iff.2 (kDiv_ne_zero hd0 hcd_div)
        have hrQ : CMGold.nrm (primary (kDiv d c)) ≤ Q := by
          rw [nrm_primary]
          exact (CMGold.nrm_le_of_dvd hd0 (kDiv_dvd hcd_div)).trans hdQ
        have hsub_gh : kDivisors (primary (kDiv d c)) ⊆ kPrimaryBall Q := by
          intro x hx
          rcases mem_kDivisors.1 hx with ⟨_, hxp, hxd⟩
          exact mem_kPrimaryBall.2 ⟨hxp, (CMGold.nrm_le_of_dvd hr0 hxd).trans hrQ⟩
        rw [Finset.mul_sum, ← Finset.sum_subset hsub_gh]
        · refine Finset.sum_congr rfl fun g hg => ?_
          have hgr : g ∣ primary (kDiv d c) := (mem_kDivisors.1 hg).2.2
          rw [Finset.mul_sum, ← Finset.sum_subset hsub_gh]
          · refine Finset.sum_congr rfl fun h hh => ?_
            have hhr : h ∣ primary (kDiv d c) := (mem_kDivisors.1 hh).2.2
            exact ite_eq_left ⟨hcd_div, hgr, hhr⟩
          · intro h hhB hh
            have hnh : ¬ h ∣ primary (kDiv d c) := fun hdiv =>
              hh (mem_kDivisors.2 ⟨hr0, (mem_kPrimaryBall.1 hhB).1, hdiv⟩)
            exact ite_eq_right (fun hall => hnh hall.2.2)
        · intro g hgB hg
          have hng : ¬ g ∣ primary (kDiv d c) := fun hdiv =>
            hg (mem_kDivisors.2 ⟨hr0, (mem_kPrimaryBall.1 hgB).1, hdiv⟩)
          exact Finset.sum_eq_zero fun h _ => ite_eq_right (fun hall => hng hall.2.1)
      · intro c hcB hc
        have hnc : ¬ c ∣ d := fun hdiv =>
          hc (Finset.mem_filter.2 ⟨mem_kDivisors.2
            ⟨hd0, (mem_kPrimaryBall.1 (Finset.mem_filter.1 hcB).1).1, hdiv⟩,
            (Finset.mem_filter.1 hcB).2⟩)
        exact Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun h _ => ite_eq_right (fun hall => hnc hall.1)
    rw [hrewrite]
    -- Swap sums to outer `g, h, c`, inner `d`
    rw [Finset.sum_comm]
    have hswap1 :
        ∑ c ∈ (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c),
          ∑ d ∈ kPrimaryBall Q, ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
            (if c ∣ d ∧ g ∣ primary (kDiv d c) ∧ h ∣ primary (kDiv d c)
             then (1 / (kPhi d : ℝ)) * S_prim g h c else 0) =
        ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          ∑ c ∈ (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c),
            ∑ d ∈ kPrimaryBall Q,
              if c ∣ d ∧ g ∣ primary (kDiv d c) ∧ h ∣ primary (kDiv d c)
              then (1 / (kPhi d : ℝ)) * S_prim g h c else 0 := by
      calc _ = ∑ c ∈ (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c),
                ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q, ∑ d ∈ kPrimaryBall Q,
                  (if c ∣ d ∧ g ∣ primary (kDiv d c) ∧ h ∣ primary (kDiv d c)
                   then (1 / (kPhi d : ℝ)) * S_prim g h c else 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = ∑ g ∈ kPrimaryBall Q,
              ∑ c ∈ (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c),
                ∑ h ∈ kPrimaryBall Q, ∑ d ∈ kPrimaryBall Q,
                  (if c ∣ d ∧ g ∣ primary (kDiv d c) ∧ h ∣ primary (kDiv d c)
                   then (1 / (kPhi d : ℝ)) * S_prim g h c else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun g _ => Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_le_sum fun g hgB => Finset.sum_le_sum fun h hhB => ?_
    have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
    have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
    have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
    have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
    let l := kPrimaryLcm g h
    have hl0 : l ≠ 0 := kPrimaryLcm_ne_zero hg0 hh0
    have hl_pos : 0 < CMGold.nrm l := (nrm_pos_iff l).2 hl0
    have hsub_c :
        (kPrimaryBall (Q / CMGold.nrm l)).filter (fun c => 1 < CMGold.nrm c) ⊆
        (kPrimaryBall Q).filter (fun c => 1 < CMGold.nrm c) := by
      intro c hc
      rcases Finset.mem_filter.1 hc with ⟨hcB, hgt⟩
      rcases mem_kPrimaryBall.1 hcB with ⟨hcp, hcle⟩
      exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨hcp, hcle.trans (Nat.div_le_self Q _)⟩, hgt⟩
    rw [← Finset.sum_subset hsub_c]
    · refine Finset.sum_le_sum fun c hc => ?_
      have hcp : IsPrimary c := (mem_kPrimaryBall.1 (Finset.mem_filter.1 hc).1).1
      have hc0 : c ≠ 0 := isPrimary_ne_zero hcp
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine le_of_eq ?_
      refine Finset.sum_nbij (fun d => primary (kDiv d c)) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.1 hd with ⟨hdB, hcd, hgr, hhr⟩
        rcases mem_kPrimaryBall.1 hdB with ⟨hdp, hdQ⟩
        have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
        have hr0 : kDiv d c ≠ 0 := kDiv_ne_zero hd0 hcd
        have hnrm_eq : CMGold.nrm c * CMGold.nrm (primary (kDiv d c)) = CMGold.nrm d := by
          rw [nrm_primary, ← CMGold.nrm_mul, mul_kDiv hcd]
        exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2
          ⟨isPrimary_primary hr0, by
            rw [nrm_primary]
            exact (CMGold.nrm_le_of_dvd hd0 (kDiv_dvd hcd)).trans hdQ⟩,
          hnrm_eq.le.trans hdQ, hgr, hhr⟩
      · intro d1 hd1 d2 hd2 heq
        dsimp only at heq
        rcases Finset.mem_filter.1 hd1 with ⟨hd1B, hcd1, _, _⟩
        rcases Finset.mem_filter.1 hd2 with ⟨hd2B, hcd2, _, _⟩
        have hass1 : Associated (c * primary (kDiv d1 c)) d1 := by
          have h' := (primary_associated (kDiv d1 c)).mul_left c
          rwa [mul_kDiv hcd1] at h'
        have hass2 : Associated (c * primary (kDiv d1 c)) d2 := by
          rw [heq]
          have h' := (primary_associated (kDiv d2 c)).mul_left c
          rwa [mul_kDiv hcd2] at h'
        exact primary_unique (mem_kPrimaryBall.1 hd1B).1 (mem_kPrimaryBall.1 hd2B).1
          (hass1.symm.trans hass2)
      · intro r hr
        rcases Finset.mem_filter.1 hr with ⟨hrB, hcrQ, hgr, hhr⟩
        have hrp : IsPrimary r := (mem_kPrimaryBall.1 hrB).1
        have hr0 : r ≠ 0 := isPrimary_ne_zero hrp
        have hd0 : primary (c * r) ≠ 0 := primary_ne_zero_iff.2 (mul_ne_zero hc0 hr0)
        have hcd : c ∣ primary (c * r) :=
          (dvd_mul_right c r).trans (primary_associated (c * r)).symm.dvd
        have hq_eq : primary (kDiv (primary (c * r)) c) = r := by
          have hass : Associated (c * kDiv (primary (c * r)) c) (c * r) := by
            rw [mul_kDiv hcd]
            exact primary_associated (c * r)
          have hass' : Associated (kDiv (primary (c * r)) c) r := by
            rcases hass with ⟨u, hu⟩
            exact ⟨u, mul_left_cancel₀ hc0 (by linear_combination hu)⟩
          exact primary_unique (isPrimary_primary (kDiv_ne_zero hd0 hcd)) hrp
            ((primary_associated _).trans hass')
        refine ⟨primary (c * r), Finset.mem_filter.2 ⟨mem_kPrimaryBall.2
          ⟨isPrimary_primary (mul_ne_zero hc0 hr0), by
            rw [nrm_primary, CMGold.nrm_mul]; exact hcrQ⟩,
          hcd, by rwa [hq_eq], by rwa [hq_eq]⟩, hq_eq⟩
      · intro d hd
        rcases Finset.mem_filter.1 hd with ⟨hdB, hcd, _, _⟩
        have hdp : IsPrimary d := (mem_kPrimaryBall.1 hdB).1
        have hass : Associated (c * primary (kDiv d c)) d := by
          have h' := (primary_associated (kDiv d c)).mul_left c
          rwa [mul_kDiv hcd] at h'
        have hd_eq : primary (c * primary (kDiv d c)) = d :=
          primary_unique (isPrimary_primary (mul_ne_zero hc0
            (primary_ne_zero_iff.2 (kDiv_ne_zero (isPrimary_ne_zero hdp) hcd))))
            hdp ((primary_associated _).trans hass)
        rw [hd_eq]
    · intro c hcQ hnc
      refine Finset.sum_eq_zero fun d hdB => ?_
      rw [ite_eq_right]
      rintro ⟨hcd, hgr, hhr⟩
      rcases mem_kPrimaryBall.1 hdB with ⟨hdp, hdQ⟩
      have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
      have hr0 : primary (kDiv d c) ≠ 0 := primary_ne_zero_iff.2 (kDiv_ne_zero hd0 hcd)
      have hlr : l ∣ primary (kDiv d c) := kPrimaryLcm_dvd hg0 hh0 hr0 hgr hhr
      have hl_le : CMGold.nrm l ≤ CMGold.nrm (primary (kDiv d c)) :=
        CMGold.nrm_le_of_dvd hr0 hlr
      have hmul_le : CMGold.nrm c * CMGold.nrm l ≤ Q := by
        calc CMGold.nrm c * CMGold.nrm l
            ≤ CMGold.nrm c * CMGold.nrm (primary (kDiv d c)) := Nat.mul_le_mul_left _ hl_le
          _ = CMGold.nrm d := by rw [nrm_primary, ← CMGold.nrm_mul, mul_kDiv hcd]
          _ ≤ Q := hdQ
      apply hnc
      exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2
        ⟨(mem_kPrimaryBall.1 (Finset.mem_filter.1 hcQ).1).1,
         (Nat.le_div_iff_mul_le hl_pos).2 hmul_le⟩,
        (Finset.mem_filter.1 hcQ).2⟩
  refine hsum_d.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hgB => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h hhB => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hcp : IsPrimary c := (mem_kPrimaryBall.1 (Finset.mem_filter.1 hc).1).1
  have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
  have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
  have hcm := sum_inv_kPhi_common_multiples hQ hcp hgp hhp
  calc (∑ r ∈ (kPrimaryBall Q).filter (fun r => CMGold.nrm c * CMGold.nrm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
          (1 / (kPhi (primary (c * r)) : ℝ))) * S_prim g h c
      ≤ ((2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 /
          ((kPhi c : ℝ) * (kPhi (kPrimaryLcm g h) : ℝ))) * S_prim g h c :=
        mul_le_mul_of_nonneg_right hcm (hS_nn g h c)
    _ = (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 *
          ((1 / (kPhi (kPrimaryLcm g h) : ℝ)) * ((1 / (kPhi c : ℝ)) * S_prim g h c)) := by
        ring

end

end Shanks7
