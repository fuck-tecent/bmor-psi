import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part20a1OddLocalization
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part19b1FibreVdCProp3

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part20a2OddFibreVdC + Part21a1RestrictedBoxAndCompletion) for the Goldbach proof bundle.

section Merged_Part20a2OddFibreVdC

namespace Char2Chowla.Part20a2

open Polynomial Finset
open scoped Classical

section OddCauchySchwarz

noncomputable def oddCorrSum (m : ℕ) (F₁ h₀ : (ZMod 2)[X]) (S_b : Finset (ZMod 2)[X])
    (δ₁ δ₂ : (ZMod 2)[X]) : ℤ :=
  ∑ a : Polynomial.degreeLT (ZMod 2) (m / 2 + 1),
    ∑ b : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
      ∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P a.1 b.1

theorem abs_oddCorrSum_le_pow (m : ℕ) (F₁ h₀ : (ZMod 2)[X]) (S_b : Finset (ZMod 2)[X])
    (δ₁ δ₂ : (ZMod 2)[X]) :
    |oddCorrSum m F₁ h₀ S_b δ₁ δ₂| ≤ (2 : ℤ) ^ (m + 1) := by
  unfold oddCorrSum
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) (m / 2 + 1))
      (b : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2)),
      |∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P a.1 b.1| ≤ 1 := fun a b => by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun P _ => Char2Chowla.Part19a.abs_chiPShift_le_one F₁ h₀ δ₁ δ₂ P _ _)).trans_eq Finset.prod_const_one
  calc |oddCorrSum m F₁ h₀ S_b δ₁ δ₂|
      ≤ ∑ _a : Polynomial.degreeLT (ZMod 2) (m / 2 + 1),
          ∑ _b : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2), (1 : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hterm a b))))
    _ = (2 : ℤ) ^ (m / 2 + 1) * (2 : ℤ) ^ ((m + 1) / 2) := by
        simp [Char2Chowla.Part16.card_degreeLT_zmod2]
    _ = (2 : ℤ) ^ (m + 1) := by rw [← pow_add]; congr 1; omega

private lemma chiHcan_shift_eq {F₁ h₀ A B M t₁ t₂ : (ZMod 2)[X]}
    (hHM : Char2Chowla.Part17a.sqfullPart F₁ ∣ M) :
    Char2Chowla.Part17f.chiHcan F₁ h₀ (A + M * t₁) (B + M * t₂) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ A B := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hA : H ^ 1 ∣ (A + M * t₁) - A := by
    rw [pow_one, show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hHM _
  have hB : H ^ 1 ∣ (B + M * t₂) - B := by
    rw [pow_one, show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hHM _
  set G := A ^ 2 + Polynomial.X * B ^ 2
  set G' := (A + M * t₁) ^ 2 + Polynomial.X * (B + M * t₂) ^ 2
  have hGG' : H ^ 2 ∣ G' - G :=
    (Char2Chowla.Part2.double_frobenius_congruence_lift H (A + M * t₁) A (B + M * t₂) B 1 hA hB).1
  have hGG'' : H ^ 2 ∣ (G' + h₀) - (G + h₀) := by
    simpa [show (G' + h₀) - (G + h₀) = G' - G by ring] using hGG'
  have hc1 : IsCoprime G' H ↔ IsCoprime G H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
  have hc2 : IsCoprime (G' + h₀) H ↔ IsCoprime (G + h₀) H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
  unfold Char2Chowla.Part17f.chiHcan; dsimp only
  by_cases h : IsCoprime G' H ∧ IsCoprime (G' + h₀) H
  · have h' : IsCoprime G H ∧ IsCoprime (G + h₀) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    refine congrArg Char2Chowla.Part2.signZ2 ?_
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
      rw [show G' * (Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G) =
        (G' * Char2Chowla.Part17f.invHsq H G' - 1) - (G * Char2Chowla.Part17f.invHsq H G - 1) -
          (G' - G) * Char2Chowla.Part17f.invHsq H G by ring]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.1)
        (Char2Chowla.Part17f.invHsq_spec h'.1)) (dvd_mul_of_dvd_left hGG' _)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (G' + h₀) -
        Char2Chowla.Part17f.invHsq H (G + h₀) := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
      rw [show (G' + h₀) * (Char2Chowla.Part17f.invHsq H (G' + h₀) -
            Char2Chowla.Part17f.invHsq H (G + h₀)) =
        ((G' + h₀) * Char2Chowla.Part17f.invHsq H (G' + h₀) - 1) -
          ((G + h₀) * Char2Chowla.Part17f.invHsq H (G + h₀) - 1) -
          ((G' + h₀) - (G + h₀)) * Char2Chowla.Part17f.invHsq H (G + h₀) by ring]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.2)
        (Char2Chowla.Part17f.invHsq_spec h'.2)) (dvd_mul_of_dvd_left hGG'' _)
    rw [Char2Chowla.Part17c.phiH_congr hGG' hW1, Char2Chowla.Part17c.phiH_congr hGG'' hW2]
  · have h' : ¬ (IsCoprime G H ∧ IsCoprime (G + h₀) H) := fun ⟨h1, h2⟩ =>
      h ⟨hc1.mpr h1, hc2.mpr h2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

private lemma chiP_shift_eq {F₁ h₀ P A B M t₁ t₂ : (ZMod 2)[X]}
    (hPmon : P.Monic) (hPM : P ∣ M) :
    Char2Chowla.Part17c.chiP F₁ h₀ P (A + M * t₁) (B + M * t₂) =
      Char2Chowla.Part17c.chiP F₁ h₀ P A B := by
  rw [Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P (A + M * t₁) (B + M * t₂),
    Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P A B]
  have h1 : (A + M * t₁) %ₘ P = A %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon
      (by rw [show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hPM _)
  have h2 : (B + M * t₂) %ₘ P = B %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon
      (by rw [show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hPM _)
  rw [h1, h2]

private lemma mul_mem_degreeLT {F t : (ZMod 2)[X]} {d n : ℕ}
    (hFd : F.natDegree = d) (ht : t ∈ Polynomial.degreeLT (ZMod 2) (n - d)) (hdn : d ≤ n) :
    F * t ∈ Polynomial.degreeLT (ZMod 2) n := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : F * t = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    have htdeg : t.natDegree < n - d := by
      have h := Polynomial.mem_degreeLT.mp ht
      rw [Polynomial.degree_eq_natDegree ht0] at h; exact WithBot.coe_lt_coe.mp h
    have hlt : (F * t).natDegree < n := lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [hFd]; omega)
    rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr hlt

private lemma odd_fibre_box_localization {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)) :
    let S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)
    let F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁.1
    let fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
      Char2Chowla.Part17f.chiHcan F₁.1 h₀ A B * ∏ P ∈ S' \ S_b, Char2Chowla.Part17c.chiP F₁.1 h₀ P A B
    let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
      ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁.1 h₀ P A B
    (∀ A B, |fa A B| ≤ 1) ∧
    (∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B) ∧
    Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 =
      ∑ x : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
        fa x.1.1 x.2.1 * fb x.1.1 x.2.1 := by
  intro S' F_a fa fb
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero
  refine ⟨fun A B => ?_, fun A B t₁ t₂ => ?_, ?_⟩
  · dsimp only [fa]; rw [abs_mul, Finset.abs_prod]
    have h1 : |Char2Chowla.Part17f.chiHcan F₁.1 h₀ A B| ≤ 1 := by
      unfold Char2Chowla.Part17f.chiHcan; dsimp only; split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]
    have h2 : (∏ P ∈ S' \ S_b, |Char2Chowla.Part17c.chiP F₁.1 h₀ P A B|) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => Char2Chowla.Part17c.abs_chiP_le_one F₁.1 h₀ P A B)).trans_eq Finset.prod_const_one
    exact (mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by decide)).trans_eq (one_mul 1)
  · dsimp only [fa]
    rw [chiHcan_shift_eq (dvd_mul_left (Char2Chowla.Part17a.sqfullPart F₁.1) _)]
    congr 1
    refine Finset.prod_congr rfl (fun P hP => chiP_shift_eq (hS'mon P (Finset.mem_sdiff.mp hP).1)
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun Q => Q) hP) _))
  · unfold Char2Chowla.Part20a1.oddFibreSum
    refine Fintype.sum_equiv (Char2Chowla.Part20a1.oddBoxEquiv m) _ _ (fun F₀ => ?_)
    rw [Char2Chowla.Part20a1.odd_box_factorization_canonical hm F₁ hh₀ F₀]
    change Char2Chowla.Part17f.chiHcan F₁.1 h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ S', Char2Chowla.Part17c.chiP F₁.1 h₀ P (Char2Chowla.Part5.split0 F₀.1)
          (Char2Chowla.Part5.split1 F₀.1) =
      fa (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) *
        fb (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1)
    dsimp only [fa, fb]
    rw [mul_assoc, ← Finset.prod_sdiff hSb]

private lemma expand_odd_shifted_fb_sq {m d_a : ℕ} {F₁ h₀ F_a : (ZMod 2)[X]}
    (S_b : Finset (ZMod 2)[X]) (hFa_deg : F_a.natDegree = d_a) (hda_mB : d_a ≤ (m + 1) / 2) :
    let U' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2)
    let T' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a)
    let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
    (∑ x : U', (∑ t : T', fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1)) ^ 2) =
      (Fintype.card T' : ℤ) * ∑ δ : T', oddCorrSum m F₁ h₀ S_b (F_a * δ.1.1) (F_a * δ.2.1) := by
  intro U' T' fb
  have hda_mA : d_a ≤ m / 2 + 1 := by omega
  let shiftU : T' → U' := fun t =>
    (⟨F_a * t.1.1, mul_mem_degreeLT hFa_deg t.1.2 hda_mA⟩,
     ⟨F_a * t.2.1, mul_mem_degreeLT hFa_deg t.2.2 hda_mB⟩)
  have hsq : ∀ x : U',
      (∑ t : T', fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1)) ^ 2 =
      ∑ t : T', ∑ t' : T',
        fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1) *
        fb (x.1.1 + F_a * t'.1.1) (x.2.1 + F_a * t'.2.1) := fun x => by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hswap2 : ∀ t : T',
      (∑ x : U', ∑ t' : T',
        fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1) *
        fb (x.1.1 + F_a * t'.1.1) (x.2.1 + F_a * t'.2.1)) =
      ∑ δ : T', oddCorrSum m F₁ h₀ S_b (F_a * δ.1.1) (F_a * δ.2.1) := by
    intro t; rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun t' => ?_)
    have hre : (∑ x : U',
        fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1) *
        fb (x.1.1 + F_a * t'.1.1) (x.2.1 + F_a * t'.2.1)) =
        ∑ x : U',
          fb x.1.1 x.2.1 *
          fb (x.1.1 + F_a * (t' + t).1.1) (x.2.1 + F_a * (t' + t).2.1) := by
      refine Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)
      have hx1 : ((Equiv.addRight (shiftU t)) x).1.1 = x.1.1 + F_a * t.1.1 := rfl
      have hx2 : ((Equiv.addRight (shiftU t)) x).2.1 = x.2.1 + F_a * t.2.1 := rfl
      rw [hx1, hx2]
      have h1 : x.1.1 + F_a * t.1.1 + F_a * (t' + t).1.1 = x.1.1 + F_a * t'.1.1 := by
        change x.1.1 + F_a * t.1.1 + F_a * (t'.1.1 + t.1.1) = _
        linear_combination (F_a * t.1.1) * Char2Chowla.Part17d.two_eq_zero_poly
      have h2 : x.2.1 + F_a * t.2.1 + F_a * (t' + t).2.1 = x.2.1 + F_a * t'.2.1 := by
        change x.2.1 + F_a * t.2.1 + F_a * (t'.2.1 + t.2.1) = _
        linear_combination (F_a * t.2.1) * Char2Chowla.Part17d.two_eq_zero_poly
      rw [h1, h2]
    rw [hre, Fintype.sum_prod_type]
    unfold oddCorrSum
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    dsimp only [fb, Char2Chowla.Part19a.chiPShift]; rw [Finset.prod_mul_distrib]; rfl
  simp_rw [hswap2]; simp

theorem odd_fibre_vdc_cauchy_schwarz {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)
    let F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁.1
    let d_a := F_a.natDegree
    (Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1) ^ 2 ≤
      (2 : ℤ) ^ (2 * d_a) *
        ∑ t₁ : Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a),
          ∑ t₂ : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a),
            |oddCorrSum m F₁.1 h₀ S_b (F_a * t₁.1) (F_a * t₂.1)| := by
  intro S' F_a d_a
  obtain ⟨_, _, _, hdeg_add, _⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero S_b hSb
  have hda_le_mB : d_a ≤ (m + 1) / 2 := by dsimp only [d_a, F_a, S'] at *; rw [F₁.2.2] at hdeg_add; omega
  have hda_le_mA : d_a ≤ m / 2 + 1 := by omega
  set U' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2)
  set T' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a)
  let fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    Char2Chowla.Part17f.chiHcan F₁.1 h₀ A B * ∏ P ∈ S' \ S_b, Char2Chowla.Part17c.chiP F₁.1 h₀ P A B
  let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁.1 h₀ P A B
  obtain ⟨hfa_abs, hfa_inv, hS_box⟩ := odd_fibre_box_localization hm F₁ hh₀ S_b hSb
  let shiftU : T' → U' := fun t =>
    (⟨F_a * t.1.1, mul_mem_degreeLT rfl t.1.2 hda_le_mA⟩,
     ⟨F_a * t.2.1, mul_mem_degreeLT rfl t.2.2 hda_le_mB⟩)
  have hS_shift : ∀ t : T', Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 =
      ∑ x : U', fa x.1.1 x.2.1 * fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1) := fun t => by
    rw [hS_box]
    refine (Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)).symm
    have hx1 : ((Equiv.addRight (shiftU t)) x).1.1 = x.1.1 + F_a * t.1.1 := rfl
    have hx2 : ((Equiv.addRight (shiftU t)) x).2.1 = x.2.1 + F_a * t.2.1 := rfl
    rw [hx1, hx2, hfa_inv]
  have havg : (Fintype.card T' : ℤ) * Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 =
      ∑ x : U', fa x.1.1 x.2.1 * ∑ t : T', fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1) := by
    calc (Fintype.card T' : ℤ) * Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1
        = ∑ _t : T', Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 := by simp
      _ = ∑ t : T', ∑ x : U', fa x.1.1 x.2.1 * fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1) :=
          Finset.sum_congr rfl (fun t _ => hS_shift t)
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  have hCS : ((Fintype.card T' : ℤ) * Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1) ^ 2 ≤
      (Fintype.card U' : ℤ) * ∑ x : U', (∑ t : T', fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1)) ^ 2 := by
    rw [havg]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U') (fun _ => (1 : ℤ))
      (fun x => fa x.1.1 x.2.1 * ∑ t : T', fb (x.1.1 + F_a * t.1.1) (x.2.1 + F_a * t.2.1))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (Nat.cast_nonneg _))
    rw [mul_pow]
    have hfa2 : (fa x.1.1 x.2.1) ^ 2 ≤ 1 := by
      have h1 := hfa_abs x.1.1 x.2.1; rw [← sq_abs]; nlinarith [abs_nonneg (fa x.1.1 x.2.1)]
    exact (mul_le_mul_of_nonneg_right hfa2 (sq_nonneg _)).trans_eq (one_mul _)
  have hexpand := expand_odd_shifted_fb_sq (m := m) (F₁ := F₁.1) (h₀ := h₀) S_b (rfl : F_a.natDegree = d_a) hda_le_mB
  have hcardU : (Fintype.card U' : ℤ) = (2 : ℤ) ^ (m + 1) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; push_cast; congr 1; omega
  have hcardT : (Fintype.card T' : ℤ) = (2 : ℤ) ^ (m + 1 - 2 * d_a) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; push_cast; congr 1; omega
  have hTpos : (0 : ℤ) < (Fintype.card T' : ℤ) := by rw [hcardT]; positivity
  have hU_eq : (Fintype.card U' : ℤ) = (2 : ℤ) ^ (2 * d_a) * (Fintype.card T' : ℤ) := by
    rw [hcardU, hcardT, ← pow_add]; congr 1; omega
  have hCS2 : (Fintype.card T' : ℤ) ^ 2 * (Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1) ^ 2 ≤
      (Fintype.card T' : ℤ) ^ 2 * ((2 : ℤ) ^ (2 * d_a) *
        ∑ δ : T', |oddCorrSum m F₁.1 h₀ S_b (F_a * δ.1.1) (F_a * δ.2.1)|) := by
    calc _ = ((Fintype.card T' : ℤ) * Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1) ^ 2 := by ring
      _ ≤ (Fintype.card U' : ℤ) * ((Fintype.card T' : ℤ) *
            ∑ δ : T', oddCorrSum m F₁.1 h₀ S_b (F_a * δ.1.1) (F_a * δ.2.1)) := by rw [← hexpand]; exact hCS
      _ ≤ (Fintype.card U' : ℤ) * ((Fintype.card T' : ℤ) *
            ∑ δ : T', |oddCorrSum m F₁.1 h₀ S_b (F_a * δ.1.1) (F_a * δ.2.1)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun δ _ => le_abs_self _)) hTpos.le) (Nat.cast_nonneg _)
      _ = _ := by rw [hU_eq]; ring
  have hfin := le_of_mul_le_mul_left hCS2 (pow_pos hTpos 2)
  rwa [Fintype.sum_prod_type] at hfin

end OddCauchySchwarz

section OddVdCMain

theorem abs_oddCorrSum_le_w8 {m : ℕ} {h₀ F₁ δ₁ δ₂ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    |oddCorrSum m F₁ h₀ S_b δ₁ δ₂| ≤
      (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ (∏ P ∈ S_b, P).natDegree *
        (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree) := by
  set F_b := ∏ P ∈ S_b, P
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
  have hSb_mon : ∀ P ∈ S_b, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hSb_prime P hP).ne_zero
  have hSb_deg : ∀ P ∈ S_b, 1 ≤ P.natDegree := fun P hP =>
    Irreducible.natDegree_pos (hSb_prime P hP).irreducible
  have hSb_cop : ∀ P ∈ S_b, ∀ Q ∈ S_b, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hSb_prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime Q hQ) hD2)))).isCoprime
  have hFb_mon : F_b.Monic := Polynomial.monic_prod_of_monic S_b _ hSb_mon
  have hFb_deg1 : 1 ≤ F_b.natDegree := by omega
  have hFb_deg_sum : F_b.natDegree = ∑ P ∈ S_b, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S_b _ hSb_mon
  let G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P A B
  have hG_per : ∀ A B, G A B = G (A %ₘ F_b) (B %ₘ F_b) := fun A B => by
    dsimp only [G]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPF : P ∣ F_b := Finset.dvd_prod_of_mem (fun Q => Q) hP
    rw [Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P A B,
      Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P (A %ₘ F_b) (B %ₘ F_b),
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF,
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF]
  obtain ⟨e, _, hfac⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S_b
    (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂) hSb_mon hSb_deg hSb_cop
    (fun P _ => Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P)
  set B : ℤ := (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ F_b.natDegree *
    (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree)
  have hwalsh_le : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F_b G v w| ≤ B := by
    intro v w
    have hcw : Char2Chowla.Part17g.walsh2 F_b G v w =
        Char2Chowla.Part17e.crtWalsh S_b (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂) v w := by
      unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh; rw [Finset.sum_comm]
    rw [hcw, hfac v w, Finset.abs_prod]
    have hpt : ∀ P ∈ S_b,
        |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
          ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
        8 * (2 : ℤ) ^ P.natDegree *
          (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) := by
      intro P hP
      by_cases hbad : P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂
      · simp only [hbad, ↓reduceIte]
        have htriv := Char2Chowla.Part17g.abs_localWalsh_le_card_sq
          (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
          (Char2Chowla.Part19a.abs_chiPShift_le_one F₁ h₀ δ₁ δ₂ P) ((v * e P) %ₘ P) ((w * e P) %ₘ P)
        have h8 : (2 : ℤ) ^ (2 * P.natDegree) ≤ 8 * (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree := by
          rw [show (2 : ℤ) ^ (2 * P.natDegree) = (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree by
            rw [← pow_add]; congr 1; omega]
          linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree by positivity]
        exact htriv.trans h8
      · simp only [hbad, ↓reduceIte, mul_one]
        have hmem := Finset.mem_filter.mp (hSb hP)
        have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos (hSb_prime P hP) hF₁).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
            (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).1)
        have hP2 : ¬ (P ^ 2 ∣ F₁) := fun h2 => by
          have hm2 := (Char2Chowla.Part17a.pow_dvd_iff_mult_le (hSb_prime P hP) hF₁ 2).mp h2
          have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).2; omega
        have hnot : ¬ ((P ∣ δ₁ ∧ P ∣ δ₂) ∨
            (P ∣ (δ₁ + Char2Chowla.Part5.split0 h₀) ∧ P ∣ (δ₂ + Char2Chowla.Part5.split1 h₀))) :=
          fun h => hbad (Finset.mem_filter.mpr ⟨hP, h⟩)
        exact Char2Chowla.Part19a.abs_localWalsh_chiPShift_le_eight (hSb_mon P hP)
          (hSb_prime P hP).irreducible hP1 hP2 hmem.2 (fun h => hnot (Or.inl h))
          (fun h => hnot (Or.inr h)) _ _
    calc ∏ P ∈ S_b, |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
            ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
        ≤ ∏ P ∈ S_b, (8 * (2 : ℤ) ^ P.natDegree *
            (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
      _ = (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ (∑ P ∈ S_b, P.natDegree) *
            ∏ P ∈ S_b, (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = B := by
          have hfilt : (∏ P ∈ S_b, if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) =
              (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree) := by
            have hsub : Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ ⊆ S_b := Finset.filter_subset _ _
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsub, Finset.prod_pow_eq_pow_sum]
          rw [hfilt, ← hFb_deg_sum]
  have hfour := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hFb_mon hFb_deg1 G hG_per
    hdb_ge (by omega : (m + 1) / 2 ≤ F_b.natDegree) 0 0
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (2 * F_b.natDegree) := by positivity
  have hmul : (2 : ℤ) ^ (2 * F_b.natDegree) * |oddCorrSum m F₁ h₀ S_b δ₁ δ₂| ≤
      (2 : ℤ) ^ (2 * F_b.natDegree) * B := by
    conv_lhs => rw [← abs_of_pos h2pos, ← abs_mul]
    have hGeq : oddCorrSum m F₁ h₀ S_b δ₁ δ₂ =
        ∑ a : Polynomial.degreeLT (ZMod 2) (m / 2 + 1),
          ∑ b : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2), G (a.1 + 0) (b.1 + 0) := by
      unfold oddCorrSum; simp [G]
    rw [hGeq, hfour, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (m / 2 + 1 + (m + 1) / 2))]
    have hsum_le : |∑ v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - (m / 2 + 1)),
        ∑ w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - (m + 1) / 2),
          Char2Chowla.Part17g.walsh2 F_b G v.1 w.1 *
            Char2Chowla.Part17d.resChar F_b (v.1 * 0) *
            Char2Chowla.Part17d.resChar F_b (w.1 * 0)| ≤
        (2 : ℤ) ^ (F_b.natDegree - (m / 2 + 1)) * (2 : ℤ) ^ (F_b.natDegree - (m + 1) / 2) * B := by
      calc _ ≤ ∑ _v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - (m / 2 + 1)),
              ∑ _w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - (m + 1) / 2), B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => by
                rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one,
                  Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]
                exact hwalsh_le v.1 w.1))))
        _ = _ := by simp [Char2Chowla.Part16.card_degreeLT_zmod2, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    have hexp : (2 : ℤ) ^ (m / 2 + 1 + (m + 1) / 2) *
        ((2 : ℤ) ^ (F_b.natDegree - (m / 2 + 1)) * (2 : ℤ) ^ (F_b.natDegree - (m + 1) / 2)) =
        (2 : ℤ) ^ (2 * F_b.natDegree) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = ((2 : ℤ) ^ (m / 2 + 1 + (m + 1) / 2) *
          ((2 : ℤ) ^ (F_b.natDegree - (m / 2 + 1)) * (2 : ℤ) ^ (F_b.natDegree - (m + 1) / 2))) * B := by ring
      _ = _ := by rw [hexp]
  exact le_of_mul_le_mul_left hmul h2pos

theorem card_oddBadShift_fiber_le {m d_a : ℕ} {F_a h₀ : (ZMod 2)[X]}
    (hda : d_a ≤ (m + 1) / 2) (S_b Q : Finset (ZMod 2)[X])
    (hQprime : ∀ P ∈ Q, Prime P) (hQcop : ∀ P ∈ Q, IsCoprime F_a P) :
    let T' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a) ×
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a)
    let δQ := ∑ P ∈ Q, P.natDegree
    (((Finset.univ : Finset T').filter
        (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1))).card : ℝ) ≤
      (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) := by
  intro T' δQ
  set MQ := ∏ P ∈ Q, P
  have hQmon : ∀ P ∈ Q, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hQprime P hP).ne_zero
  have hMQ_mon : MQ.Monic := Polynomial.monic_prod_of_monic Q _ hQmon
  have hMQ_deg : MQ.natDegree = δQ := Polynomial.natDegree_prod_of_monic Q _ hQmon
  set α := m / 2 + 1 - d_a
  set β := (m + 1) / 2 - d_a
  let fib : Finset (ZMod 2)[X] → Finset T' := fun A =>
    Finset.univ.filter (fun t =>
      (∀ P ∈ A, P ∣ F_a * t.1.1 ∧ P ∣ F_a * t.2.1) ∧
      (∀ P ∈ Q \ A, P ∣ F_a * t.1.1 + Char2Chowla.Part5.split0 h₀ ∧
        P ∣ F_a * t.2.1 + Char2Chowla.Part5.split1 h₀))
  have hcover : (Finset.univ : Finset T').filter
      (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1)) ⊆ Q.powerset.biUnion fib := by
    intro t ht
    have hQt := (Finset.mem_filter.mp ht).2
    refine Finset.mem_biUnion.mpr ⟨Q.filter (fun P => P ∣ F_a * t.1.1 ∧ P ∣ F_a * t.2.1),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro P hP; exact (Finset.mem_filter.mp hP).2
    · intro P hP
      obtain ⟨hPQ, hnotA⟩ := Finset.mem_sdiff.mp hP
      exact (Finset.mem_filter.mp (hQt hPQ)).2.resolve_left (fun h => hnotA (Finset.mem_filter.mpr ⟨hPQ, h⟩))
  have hfib_card : ∀ A ∈ Q.powerset,
      ((fib A).card : ℝ) ≤ (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1 := by
    intro A _
    by_cases hne : (fib A).Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have hdvd_diff : ∀ t ∈ fib A, MQ ∣ (t.1.1 + t0.1.1) ∧ MQ ∣ (t.2.1 + t0.2.1) := by
        intro t ht
        have ht' := (Finset.mem_filter.mp ht).2; have ht0' := (Finset.mem_filter.mp ht0).2
        have hP_dvd : ∀ P ∈ Q, P ∣ (t.1.1 + t0.1.1) ∧ P ∣ (t.2.1 + t0.2.1) := by
          intro P hP
          have hmul_dvd : P ∣ F_a * (t.1.1 + t0.1.1) ∧ P ∣ F_a * (t.2.1 + t0.2.1) := by
            by_cases hPA : P ∈ A
            · exact ⟨by rw [mul_add]; exact dvd_add (ht'.1 P hPA).1 (ht0'.1 P hPA).1,
                by rw [mul_add]; exact dvd_add (ht'.1 P hPA).2 (ht0'.1 P hPA).2⟩
            · have hPs : P ∈ Q \ A := Finset.mem_sdiff.mpr ⟨hP, hPA⟩
              have h1 : F_a * (t.1.1 + t0.1.1) =
                  (F_a * t.1.1 + Char2Chowla.Part5.split0 h₀) +
                    (F_a * t0.1.1 + Char2Chowla.Part5.split0 h₀) := by
                linear_combination -(Char2Chowla.Part5.split0 h₀) * Char2Chowla.Part17d.two_eq_zero_poly
              have h2 : F_a * (t.2.1 + t0.2.1) =
                  (F_a * t.2.1 + Char2Chowla.Part5.split1 h₀) +
                    (F_a * t0.2.1 + Char2Chowla.Part5.split1 h₀) := by
                linear_combination -(Char2Chowla.Part5.split1 h₀) * Char2Chowla.Part17d.two_eq_zero_poly
              exact ⟨by rw [h1]; exact dvd_add (ht'.2 P hPs).1 (ht0'.2 P hPs).1,
                by rw [h2]; exact dvd_add (ht'.2 P hPs).2 (ht0'.2 P hPs).2⟩
          exact ⟨(hQcop P hP).symm.dvd_of_dvd_mul_left hmul_dvd.1,
            (hQcop P hP).symm.dvd_of_dvd_mul_left hmul_dvd.2⟩
        exact ⟨(Char2Chowla.Part17a.prod_primes_dvd_iff Q hQprime _).mpr (fun P hP => (hP_dvd P hP).1),
          (Char2Chowla.Part17a.prod_primes_dvd_iff Q hQprime _).mpr (fun P hP => (hP_dvd P hP).2)⟩
      by_cases hle : δQ ≤ β
      · set W := Polynomial.degreeLT (ZMod 2) (α - δQ) × Polynomial.degreeLT (ZMod 2) (β - δQ)
        let g : T' → W := fun t =>
          (⟨(t.1.1 + t0.1.1) /ₘ MQ, by
            rw [← hMQ_deg]; exact Char2Chowla.Part17g.divByMonic_mem_degreeLT hMQ_mon (by rw [hMQ_deg]; omega) _ (add_mem t.1.2 t0.1.2)⟩,
           ⟨(t.2.1 + t0.2.1) /ₘ MQ, by
            rw [← hMQ_deg]; exact Char2Chowla.Part17g.divByMonic_mem_degreeLT hMQ_mon (by rw [hMQ_deg]; omega) _ (add_mem t.2.2 t0.2.2)⟩)
        have hinj : ((fib A : Set T')).InjOn g := by
          intro t1 ht1 t2 ht2 hEq
          have h1 := congrArg (fun p : W => p.1.1) hEq
          have h2 := congrArg (fun p : W => p.2.1) hEq
          dsimp only [g] at h1 h2
          have hd1 := hdvd_diff t1 (Finset.mem_coe.mp ht1); have hd2 := hdvd_diff t2 (Finset.mem_coe.mp ht2)
          have hmul : ∀ p : (ZMod 2)[X], MQ ∣ p → p = MQ * (p /ₘ MQ) := fun p hp => by
            have := Polynomial.modByMonic_add_div p MQ
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hMQ_mon).mpr hp, zero_add] at this; exact this.symm
          exact Prod.ext
            (Subtype.ext (add_right_cancel (by rw [hmul _ hd1.1, hmul _ hd2.1, h1])))
            (Subtype.ext (add_right_cancel (by rw [hmul _ hd1.2, hmul _ hd2.2, h2])))
        have hcard : (fib A).card ≤ 2 ^ (m + 1 - 2 * d_a - 2 * δQ) := by
          calc (fib A).card ≤ (Finset.univ : Finset W).card :=
                Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
            _ = 2 ^ (α - δQ) * 2 ^ (β - δQ) := by
                rw [Finset.card_univ, Fintype.card_prod,
                  Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2]
            _ = 2 ^ (m + 1 - 2 * d_a - 2 * δQ) := by rw [← pow_add]; congr 1; omega
        have hpow_eq : ((2 ^ (m + 1 - 2 * d_a - 2 * δQ) : ℕ) : ℝ) =
            (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) := by
          have hsub : ((m + 1 - 2 * d_a - 2 * δQ : ℕ) : ℝ) = ((m + 1 - 2 * d_a : ℕ) : ℝ) + -(2 * (δQ : ℝ)) := by
            rw [Nat.cast_sub (by omega : 2 * δQ ≤ m + 1 - 2 * d_a)]; push_cast; ring
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hsub,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        calc ((fib A).card : ℝ) ≤ ((2 ^ (m + 1 - 2 * d_a - 2 * δQ) : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) := hpow_eq
          _ ≤ _ := by linarith
      · have hsub : fib A ⊆ {t0} := by
          intro t ht
          have hd := hdvd_diff t ht
          have h1 : t.1.1 + t0.1.1 = 0 := Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hMQ_mon
            (Char2Chowla.Part17g.mem_degreeLT_mono (add_mem t.1.2 t0.1.2) (by rw [hMQ_deg]; omega)) hd.1
          have h2 : t.2.1 + t0.2.1 = 0 := Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hMQ_mon
            (Char2Chowla.Part17g.mem_degreeLT_mono (add_mem t.2.2 t0.2.2) (by rw [hMQ_deg]; omega)) hd.2
          rw [Finset.mem_singleton]
          exact Prod.ext (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h1))
            (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h2))
        have hc1 : ((fib A).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton t0)
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  calc (((Finset.univ : Finset T').filter
          (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1))).card : ℝ)
      ≤ ((Q.powerset.biUnion fib).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ A ∈ Q.powerset, ((fib A).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ Q.powerset, ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) :=
        Finset.sum_le_sum hfib_card
    _ = (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) := by
        simp [Finset.card_powerset]; ring

private lemma powerset_sums_le (S_b : Finset (ZMod 2)[X]) (hdeg : ∀ P ∈ S_b, 1 ≤ P.natDegree) :
    (∑ Q ∈ S_b.powerset, (2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ S_b.card ∧
    (∑ Q ∈ S_b.powerset, (2 : ℝ) ^ Q.card) = (3 : ℝ) ^ S_b.card := by
  constructor
  · have heq : (∑ Q ∈ S_b.powerset,
        (2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) =
        ∏ P ∈ S_b, ((2 : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℝ)) + 1) := by
      rw [Finset.prod_add (s := S_b) (f := fun P => (2 : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℝ)))
        (g := fun _ => (1 : ℝ))]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]; congr 1
      have hpr : ∀ U : Finset (ZMod 2)[X],
          (2 : ℝ) ^ (-((∑ P ∈ U, P.natDegree : ℕ) : ℝ)) = ∏ x ∈ U, (2 : ℝ) ^ (-(x.natDegree : ℝ)) := by
        intro U
        induction U using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add, neg_add,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), ih]
      exact hpr Q
    rw [heq]
    calc ∏ P ∈ S_b, ((2 : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℝ)) + 1)
        ≤ ∏ _P ∈ S_b, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => by
          have h1 : (2 : ℝ) ^ (-(P.natDegree : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg P hP
              linarith)
          rw [Real.rpow_neg_one] at h1; linarith)
      _ = (2 : ℝ) ^ S_b.card := Finset.prod_const _
  · have h3 : (∏ _P ∈ S_b, ((2 : ℝ) + 1)) = (3 : ℝ) ^ S_b.card := by
      rw [show (2 : ℝ) + 1 = 3 by norm_num, Finset.prod_const]
    rw [← h3, Finset.prod_add (s := S_b) (f := fun _ => (2 : ℝ)) (g := fun _ => (1 : ℝ))]
    refine Finset.sum_congr rfl (fun Q _ => by simp)

private lemma odd_step4_deg_le_delta_sum {m d_a Δ : ℕ} {F_a h₀ : (ZMod 2)[X]}
    (hda : d_a ≤ (m + 1) / 2) (S_b : Finset (ZMod 2)[X])
    (hSb_prime : ∀ P ∈ S_b, Prime P) (hcop : ∀ P ∈ S_b, IsCoprime F_a P) :
    let T' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a) ×
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a)
    let degB : T' → ℕ := fun t =>
      ∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1), P.natDegree
    (∑ t ∈ (Finset.univ : Finset T').filter (fun t => degB t ≤ Δ), (2 : ℝ) ^ (degB t)) ≤
      (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card * (2 : ℝ) ^ Δ := by
  intro T' degB
  have hpow := powerset_sums_le S_b (fun P hP => Irreducible.natDegree_pos (hSb_prime P hP).irreducible)
  let NQ : Finset (ZMod 2)[X] → ℝ := fun Q =>
    (((Finset.univ : Finset T').filter
      (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1))).card : ℝ)
  have hpt : ∀ t ∈ (Finset.univ : Finset T').filter (fun t => degB t ≤ Δ),
      (2 : ℝ) ^ (degB t) ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
        if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1)
        then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0 := by
    intro t ht
    set Γ := Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1)
    have hΓm : Γ ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp ht).2⟩
    exact (Finset.single_le_sum (f := fun Q => if Q ⊆ Γ then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0)
      (fun Q _ => by split_ifs <;> positivity) hΓm).trans_eq' (by simp [degB, Γ])
  calc _ ≤ ∑ t ∈ (Finset.univ : Finset T').filter (fun t => degB t ≤ Δ),
          ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
            if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1)
            then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0 := Finset.sum_le_sum hpt
    _ ≤ ∑ t : T', ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
          if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1)
          then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    _ = ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
          (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * NQ Q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun Q _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm])
    _ ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
          ((2 : ℝ) ^ (m + 1 - 2 * d_a) * ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Δ * (2 : ℝ) ^ Q.card) := by
        refine Finset.sum_le_sum (fun Q hQ => ?_)
        have hQs := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
        have hNQ := card_oddBadShift_fiber_le (h₀ := h₀) hda S_b Q
          (fun P hP => hSb_prime P (hQs hP)) (fun P hP => hcop P (hQs hP))
        refine (mul_le_mul_of_nonneg_left hNQ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree))).trans ?_
        rw [mul_add, mul_one, mul_add]
        have hr : (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) =
            (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have h2 : (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) *
            ((2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))))) =
            (2 : ℝ) ^ (m + 1 - 2 * d_a) * ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) := by
          calc _ = (2 : ℝ) ^ (m + 1 - 2 * d_a) * ((2 : ℝ) ^ Q.card *
                  ((2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))))) := by ring
            _ = _ := by rw [hr]
        have h3 : (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * (2 : ℝ) ^ Q.card ≤ (2 : ℝ) ^ Δ * (2 : ℝ) ^ Q.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hQ).2) (by positivity)
        linarith
    _ ≤ ∑ Q ∈ S_b.powerset,
          ((2 : ℝ) ^ (m + 1 - 2 * d_a) * ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Δ * (2 : ℝ) ^ Q.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card * (2 : ℝ) ^ Δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpow.2]
        linarith [mul_le_mul_of_nonneg_left hpow.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1 - 2 * d_a))]

private lemma odd_step4_deg_gt_delta_sum {m d_a Δ : ℕ} {F_a h₀ : (ZMod 2)[X]}
    (hda : d_a ≤ (m + 1) / 2) (S_b : Finset (ZMod 2)[X])
    (hSb_prime : ∀ P ∈ S_b, Prime P) (hcop : ∀ P ∈ S_b, IsCoprime F_a P) :
    let T' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a) ×
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a)
    let degB : T' → ℕ := fun t =>
      ∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1), P.natDegree
    (((Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ) ≤
      (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card := by
  intro T' degB
  have hpow := powerset_sums_le S_b (fun P hP => Irreducible.natDegree_pos (hSb_prime P hP).irreducible)
  let NQ : Finset (ZMod 2)[X] → ℝ := fun Q =>
    (((Finset.univ : Finset T').filter
      (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1))).card : ℝ)
  have hpt : ∀ t ∈ (Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ)),
      (1 : ℝ) ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
        if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1) then (1 : ℝ) else 0 := by
    intro t ht
    set Γ := Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1)
    have hΓm : Γ ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp ht).2⟩
    exact (Finset.single_le_sum (f := fun Q => if Q ⊆ Γ then (1 : ℝ) else 0)
      (fun Q _ => by split_ifs <;> positivity) hΓm).trans_eq' (by simp [Γ])
  calc (((Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ)
      = ∑ _t ∈ (Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ)), (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ (Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ)),
          ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
            if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ t : T', ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
          if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    _ = ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)), NQ Q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun Q _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one])
    _ ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
          ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ : ℝ)) *
              ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Q.card) := by
        refine Finset.sum_le_sum (fun Q hQ => ?_)
        have hQs := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
        have hQgt : Δ < ∑ P ∈ Q, P.natDegree := Nat.lt_of_not_le (Finset.mem_filter.mp hQ).2
        refine (card_oddBadShift_fiber_le hda S_b Q (fun P hP => hSb_prime P (hQs hP))
          (fun P hP => hcop P (hQs hP))).trans ?_
        rw [mul_add, mul_one]
        have h2 : (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) ≤
            (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : (Δ : ℝ) ≤ ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ) := by exact_mod_cast hQgt.le
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Q.card * (2 : ℝ) ^ (m + 1 - 2 * d_a))
        linarith
    _ ≤ ∑ Q ∈ S_b.powerset,
          ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ : ℝ)) *
              ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Q.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpow.2]
        linarith [mul_le_mul_of_nonneg_left hpow.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ : ℝ)))]

theorem proposition_odd_fibre_vdc_sq {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    ((Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ) ^ 2) ≤
      2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
  intro d_b d_a
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)
  set F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁.1
  have hSb' : S_b ⊆ S' := fun P hP => (Finset.mem_filter.mp (hSb hP)).1
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp (hSb' hP)
  obtain ⟨_, _, _, hdeg_add, hcop_Fa⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero S_b hSb'
  have hFa_deg : F_a.natDegree = d_a := by dsimp only [d_a, d_b, F_a, S'] at *; rw [F₁.2.2] at hdeg_add; omega
  have hda_le_mB : d_a ≤ (m + 1) / 2 := by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  have hdb_le_m : d_b ≤ m := by dsimp only [d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  set T' := Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - d_a) ×
    Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - d_a)
  set Δ' := m + 1 - d_b
  let degB : T' → ℕ := fun t =>
    ∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * t.1.1) (F_a * t.2.1), P.natDegree
  have hCS : ((Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (2 * d_a) * ∑ t : T', (|oddCorrSum m F₁.1 h₀ S_b (F_a * t.1.1) (F_a * t.2.1)| : ℝ) := by
    have hZ := odd_fibre_vdc_cauchy_schwarz hm F₁ hh₀ S_b hSb' hdb_ge
    dsimp only at hZ
    change (Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1) ^ 2 ≤ (2 : ℤ) ^ (2 * F_a.natDegree) *
      ∑ t₁ : Polynomial.degreeLT (ZMod 2) (m / 2 + 1 - F_a.natDegree),
        ∑ t₂ : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - F_a.natDegree),
          |oddCorrSum m F₁.1 h₀ S_b (F_a * t₁.1) (F_a * t₂.1)| at hZ
    rw [hFa_deg] at hZ; rw [Fintype.sum_prod_type]; exact_mod_cast hZ
  have hsplit_T : (∑ t : T', (|oddCorrSum m F₁.1 h₀ S_b (F_a * t.1.1) (F_a * t.2.1)| : ℝ)) ≤
      (8 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b *
        (∑ t ∈ (Finset.univ : Finset T').filter (fun t => degB t ≤ Δ'), (2 : ℝ) ^ (degB t)) +
      (2 : ℝ) ^ (m + 1) * (((Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ'))).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset T') (fun t => degB t ≤ Δ')]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun t _ => by
        exact_mod_cast abs_oddCorrSum_le_w8 F₁.2.1.ne_zero S_b hSb hdb_ge (δ₁ := F_a * t.1.1) (δ₂ := F_a * t.2.1))
    · calc _ ≤ ∑ _t ∈ (Finset.univ : Finset T').filter (fun t => ¬ (degB t ≤ Δ')), (2 : ℝ) ^ (m + 1) :=
            Finset.sum_le_sum (fun t _ => by exact_mod_cast abs_oddCorrSum_le_pow m F₁.1 h₀ S_b _ _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_le := odd_step4_deg_le_delta_sum (h₀ := h₀) (Δ := Δ') hda_le_mB S_b hSb_prime hcop_Fa
  have hsum_gt := odd_step4_deg_gt_delta_sum (h₀ := h₀) (Δ := Δ') hda_le_mB S_b hSb_prime hcop_Fa
  have hcomb : (∑ t : T', (|oddCorrSum m F₁.1 h₀ S_b (F_a * t.1.1) (F_a * t.2.1)| : ℝ)) ≤
      2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1) := by
    have h1 := hsplit_T.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      (mul_le_mul_of_nonneg_left hsum_gt (by positivity)))
    have hdbΔ : (2 : ℝ) ^ d_b * (2 : ℝ) ^ Δ' = (2 : ℝ) ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    have hmΔ : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Δ' : ℝ)) = (2 : ℝ) ^ d_b := by
      have hΔr : (Δ' : ℝ) = ((m + 1 : ℕ) : ℝ) - (d_b : ℝ) := Nat.cast_sub (by omega)
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show ((m + 1 : ℕ) : ℝ) + -(Δ' : ℝ) = (d_b : ℝ) by linarith, Real.rpow_natCast]
    have h8_2 : (8 : ℝ) ^ S_b.card * (2 : ℝ) ^ S_b.card = (16 : ℝ) ^ S_b.card := by rw [← mul_pow]; norm_num
    have h8_3 : (8 : ℝ) ^ S_b.card * (3 : ℝ) ^ S_b.card = (24 : ℝ) ^ S_b.card := by rw [← mul_pow]; norm_num
    have h2_le_16 : (2 : ℝ) ^ S_b.card ≤ (16 : ℝ) ^ S_b.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3_le_24 : (3 : ℝ) ^ S_b.card ≤ (24 : ℝ) ^ S_b.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hterm1 : (8 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b *
        ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card * (2 : ℝ) ^ Δ') =
        (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a) +
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1) := by
      calc _ = ((8 : ℝ) ^ S_b.card * (2 : ℝ) ^ S_b.card) * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a) +
              ((8 : ℝ) ^ S_b.card * (3 : ℝ) ^ S_b.card) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ Δ') := by ring
        _ = _ := by rw [h8_2, h8_3, hdbΔ]
    have hterm2 : (2 : ℝ) ^ (m + 1) *
        ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ' : ℝ)) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card) ≤
        (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a) +
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1) := by
      have ha : (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1 - 2 * d_a) * (2 : ℝ) ^ (-(Δ' : ℝ)) * (2 : ℝ) ^ S_b.card) =
          (2 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a) := by
        calc _ = (2 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Δ' : ℝ))) * (2 : ℝ) ^ (m + 1 - 2 * d_a) := by ring
          _ = _ := by rw [hmΔ]
      rw [mul_add, ha]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_16 (by positivity)) (by positivity))
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3_le_24 (by positivity))
    linarith
  calc ((Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ) ^ 2)
      ≤ (2 : ℝ) ^ (2 * d_a) *
          (2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a) +
            2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1)) :=
        hCS.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
    _ = 2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) +
          2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
        have hp1 : (2 : ℝ) ^ (2 * d_a) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a)) =
            (2 : ℝ) ^ (2 * m + 1 - d_a) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [d_a, d_b] at *; omega
        have hp2 : (2 : ℝ) ^ (2 * d_a) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
          rw [← pow_add]; congr 1; omega
        calc _ = 2 * (16 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (2 * d_a) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ (m + 1 - 2 * d_a))) +
                2 * (24 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (2 * d_a) * (2 : ℝ) ^ (m + 1)) := by ring
          _ = _ := by rw [hp1, hp2]

theorem proposition_odd_fibre_vdc {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
        ((2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))) := by
  intro d_b d_a
  have hsq := proposition_odd_fibre_vdc_sq hm F₁ hh₀ S_b hSb hdb_ge
  have h16_le_24 : (16 : ℝ) ^ S_b.card ≤ (24 : ℝ) ^ S_b.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨_, _, _, hdeg_add, _⟩ :=
    Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero S_b (fun P hP => (Finset.mem_filter.mp (hSb hP)).1)
  have h2da_le : 2 * d_a ≤ m + 1 := by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  have hda1_le : d_a + 1 ≤ 2 * (m + 1) := by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  set R1 : ℝ := (2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2))
  set R2 : ℝ := (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))
  have hR1sq : ((2 : ℝ) ^ (m + 1) * R1) ^ 2 = (2 : ℝ) ^ (2 * m + 1 - d_a) := by
    dsimp only [R1]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 ((m + 1) * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
    congr 1
    have hcast : ((2 * m + 1 - d_a : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) - ((d_a + 1 : ℕ) : ℝ) := by
      rw [show 2 * m + 1 - d_a = 2 * (m + 1) - (d_a + 1) by omega, Nat.cast_sub hda1_le]; push_cast; ring
    rw [hcast]; push_cast; ring
  have hR2sq : ((2 : ℝ) ^ (m + 1) * R2) ^ 2 = (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
    dsimp only [R2]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 ((m + 1) * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
    congr 1
    have hcast : ((m + 1 - 2 * d_a : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 * (d_a : ℝ) := by
      rw [Nat.cast_sub h2da_le]; push_cast; ring
    rw [hcast]; push_cast; ring
  have h24sq : ((24 : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 = (24 : ℝ) ^ S_b.card := by
    rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
      show ((S_b.card : ℝ) / 2) * (2 : ℕ) = (S_b.card : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hrhs_nn : 0 ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2) := by positivity
  have hsq_le : ((Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ) ^ 2) ≤
      (2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
    have hstep1 : 2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) ≤
        4 * (24 : ℝ) ^ S_b.card * (((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2) := by
      rw [hR1sq, hR2sq]
      have hA := mul_le_mul_of_nonneg_right h16_le_24 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1 - d_a))
      nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) by positivity,
        show (0 : ℝ) ≤ (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) by positivity]
    have hcross : ((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2 ≤
        ((2 : ℝ) ^ (m + 1) * R1 + (2 : ℝ) ^ (m + 1) * R2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1) * R1) * ((2 : ℝ) ^ (m + 1) * R2) by positivity]
    calc ((Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ) ^ 2)
        ≤ 4 * (24 : ℝ) ^ S_b.card * (((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2) := hsq.trans hstep1
      _ ≤ 4 * (24 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (m + 1) * R1 + (2 : ℝ) ^ (m + 1) * R2) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
          calc _ = 4 * ((24 : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
                rw [h24sq]; ring
            _ = _ := by ring
  nlinarith [sq_abs (Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ),
    abs_nonneg (Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)]

end OddVdCMain

end Char2Chowla.Part20a2

end Merged_Part20a2OddFibreVdC

section Merged_Part21a1RestrictedBoxAndCompletion

namespace Char2Chowla.Part21a1

open Polynomial Finset
open scoped Classical

section RestrictedBoxes

noncomputable def degreeLTCoeff0Equiv (a₀ : ZMod 2) {n : ℕ} (hn : 1 ≤ n) :
    {u : Polynomial.degreeLT (ZMod 2) n // u.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT (ZMod 2) (n - 1) where
  toFun u := ⟨Polynomial.divX u.1.1, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Polynomial.coeff_divX]
    exact Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT u.1.2 (by omega)⟩
  invFun a := ⟨⟨Polynomial.X * a.1 + Polynomial.C a₀, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), add_zero]
    cases j with
    | zero => omega
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      exact Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT a.2 (by omega)⟩, by
    simp⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    ext j
    cases j with
    | zero => simp [u.2]
    | succ k => simp [Polynomial.coeff_divX]
  right_inv a := by
    apply Subtype.ext
    ext j
    simp [Polynomial.coeff_divX]

theorem coeff_zero_aShift {m : ℕ} (hm : 1 ≤ m) :
    (Char2Chowla.Part17d.aShift m).coeff 0 = 0 := by
  unfold Char2Chowla.Part17d.aShift
  split_ifs with hE
  · have hpos : m / 2 ≠ 0 := by rcases hE with ⟨k, rfl⟩; omega
    rw [Polynomial.coeff_X_pow, ite_eq_right hpos.symm]
  · simp

noncomputable def evenResBoxEquiv (a₀ : ZMod 2) (m : ℕ) (hm : 1 ≤ m) :
    {F₀ : Char2Chowla.Part16.MonicDeg m // F₀.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - 1) × Polynomial.degreeLT (ZMod 2) (m / 2) :=
  let e1 : {F₀ : Char2Chowla.Part16.MonicDeg m // F₀.1.coeff 0 = a₀} ≃
      {p : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) × Polynomial.degreeLT (ZMod 2) (m / 2) //
        p.1.1.coeff 0 = a₀} :=
    Equiv.subtypeEquiv (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm) (fun F₀ => by
      change F₀.1.coeff 0 = a₀ ↔
        (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m).coeff 0 = a₀
      rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split0_eq, mul_zero,
        coeff_zero_aShift hm, add_zero])
  let e2 : {p : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) × Polynomial.degreeLT (ZMod 2) (m / 2) //
        p.1.1.coeff 0 = a₀} ≃
      {u : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) // u.1.coeff 0 = a₀} ×
        Polynomial.degreeLT (ZMod 2) (m / 2) :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  e1.trans (e2.trans (Equiv.prodCongr (degreeLTCoeff0Equiv a₀ (by omega)) (Equiv.refl _)))

theorem evenResBoxEquiv_split0_split1 (a₀ : ZMod 2) {m : ℕ} (hm : 1 ≤ m)
    (F₀ : {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀}) :
    Char2Chowla.Part5.split0 F₀.1.1 =
      Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 +
        (Char2Chowla.Part17d.aShift m + Polynomial.C a₀) ∧
    Char2Chowla.Part5.split1 F₀.1.1 =
      (evenResBoxEquiv a₀ m hm F₀).2.1 + Char2Chowla.Part17d.bShift m := by
  have h1 : Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 + Polynomial.C a₀ =
      Char2Chowla.Part5.split0 F₀.1.1 + Char2Chowla.Part17d.aShift m := by
    have hcoeff : (Char2Chowla.Part5.split0 F₀.1.1 + Char2Chowla.Part17d.aShift m).coeff 0 = a₀ := by
      rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split0_eq, mul_zero,
        coeff_zero_aShift hm, add_zero, F₀.2]
    ext j
    cases j with
    | zero => simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, zero_add]; rw [← Polynomial.coeff_add, hcoeff]
    | succ k =>
      change (Polynomial.X * Polynomial.divX (Char2Chowla.Part5.split0 F₀.1.1 +
        Char2Chowla.Part17d.aShift m) + Polynomial.C a₀).coeff (k + 1) = _
      simp [Polynomial.coeff_divX]
  constructor
  · calc Char2Chowla.Part5.split0 F₀.1.1
        = Char2Chowla.Part5.split0 F₀.1.1 + Char2Chowla.Part17d.aShift m +
            Char2Chowla.Part17d.aShift m := by
          rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      _ = Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 + Polynomial.C a₀ +
            Char2Chowla.Part17d.aShift m := by rw [← h1]
      _ = Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 +
            (Char2Chowla.Part17d.aShift m + Polynomial.C a₀) := by ring
  · change Char2Chowla.Part5.split1 F₀.1.1 =
      Char2Chowla.Part5.split1 F₀.1.1 + Char2Chowla.Part17d.bShift m + Char2Chowla.Part17d.bShift m
    rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

noncomputable def oddResBoxEquiv (a₀ : ZMod 2) (m : ℕ) :
    {F₀ : Polynomial.degreeLT (ZMod 2) (m + 1) // F₀.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT (ZMod 2) (m / 2) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) :=
  let e1 : {F₀ : Polynomial.degreeLT (ZMod 2) (m + 1) // F₀.1.coeff 0 = a₀} ≃
      {p : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) //
        p.1.1.coeff 0 = a₀} :=
    Equiv.subtypeEquiv (Char2Chowla.Part20a1.oddBoxEquiv m) (fun F₀ => by
      change F₀.1.coeff 0 = a₀ ↔ (Char2Chowla.Part5.split0 F₀.1).coeff 0 = a₀
      rw [Char2Chowla.Part17d.coeff_split0_eq, mul_zero])
  let e2 : {p : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) //
        p.1.1.coeff 0 = a₀} ≃
      {u : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) // u.1.coeff 0 = a₀} ×
        Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  e1.trans (e2.trans (Equiv.prodCongr (degreeLTCoeff0Equiv a₀ (by omega)) (Equiv.refl _)))

theorem oddResBoxEquiv_split0_split1 (a₀ : ZMod 2) (m : ℕ)
    (F₀ : {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀}) :
    Char2Chowla.Part5.split0 F₀.1.1 =
      Polynomial.X * (oddResBoxEquiv a₀ m F₀).1.1 + Polynomial.C a₀ ∧
    Char2Chowla.Part5.split1 F₀.1.1 = (oddResBoxEquiv a₀ m F₀).2.1 + 0 := by
  constructor
  · have hcoeff : (Char2Chowla.Part5.split0 F₀.1.1).coeff 0 = a₀ := by
      rw [Char2Chowla.Part17d.coeff_split0_eq, mul_zero, F₀.2]
    ext j
    cases j with
    | zero => simp [hcoeff]
    | succ k =>
      change (Char2Chowla.Part5.split0 F₀.1.1).coeff (k + 1) =
        (Polynomial.X * Polynomial.divX (Char2Chowla.Part5.split0 F₀.1.1) + Polynomial.C a₀).coeff (k + 1)
      simp [Polynomial.coeff_divX]
  · simp [oddResBoxEquiv, Char2Chowla.Part20a1.oddBoxEquiv]

noncomputable def evenResFibreSum (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₀ => F₀.1.coeff 0 = a₀),
    Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)

noncomputable def oddResFibreSum (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
      (fun F₀ => F₀.1.coeff 0 = a₀),
    Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)

theorem evenResFibreSum_eq_subtype (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    evenResFibreSum a₀ m h₀ F₁ =
      ∑ F₀ : {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀},
        Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) := by
  unfold evenResFibreSum
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem oddResFibreSum_eq_subtype (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    oddResFibreSum a₀ m h₀ F₁ =
      ∑ F₀ : {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀},
        Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) := by
  unfold oddResFibreSum
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem abs_evenResFibreSum_le_pow (a₀ : ZMod 2) {m : ℕ} (hm : 1 ≤ m) (h₀ F₁ : (ZMod 2)[X]) :
    |evenResFibreSum a₀ m h₀ F₁| ≤ (2 : ℤ) ^ (m - 1) := by
  rw [evenResFibreSum_eq_subtype]
  calc _ ≤ ∑ _F₀ : {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀}, (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => ?_))
        rw [abs_mul]
        exact (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
          (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (Fintype.card {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀} : ℤ) := by simp
    _ = (2 : ℤ) ^ (m - 1) := by
        rw [Fintype.card_congr (evenResBoxEquiv a₀ m hm), Fintype.card_prod,
          Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
          ← pow_add]
        push_cast; congr 1; omega

theorem abs_oddResFibreSum_le_pow (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    |oddResFibreSum a₀ m h₀ F₁| ≤ (2 : ℤ) ^ m := by
  rw [oddResFibreSum_eq_subtype]
  calc _ ≤ ∑ _F₀ : {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀}, (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => ?_))
        rw [abs_mul]
        exact (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
          (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (Fintype.card {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀} : ℤ) := by simp
    _ = (2 : ℤ) ^ m := by
        rw [Fintype.card_congr (oddResBoxEquiv a₀ m), Fintype.card_prod,
          Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
          ← pow_add]
        push_cast; congr 1; omega

theorem zmod2_ne_zero_iff_eq_one (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by
  fin_cases c
  · exact ⟨fun h => absurd rfl h, fun h => absurd h.symm one_ne_zero⟩
  · exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩

theorem fibreSum_eq_add_evenRes (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    Char2Chowla.Part19b1.fibreSum m h₀ F₁ =
      evenResFibreSum 0 m h₀ F₁ + evenResFibreSum 1 m h₀ F₁ := by
  unfold Char2Chowla.Part19b1.fibreSum evenResFibreSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m))
    (fun F₀ => F₀.1.coeff 0 = 0)]
  congr 1
  refine Finset.sum_congr (by ext F₀; simp [zmod2_ne_zero_iff_eq_one]) (fun _ _ => rfl)

theorem oddFibreSum_eq_add_oddRes (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    Char2Chowla.Part20a1.oddFibreSum m h₀ F₁ =
      oddResFibreSum 0 m h₀ F₁ + oddResFibreSum 1 m h₀ F₁ := by
  unfold Char2Chowla.Part20a1.oddFibreSum oddResFibreSum
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))) (fun F₀ => F₀.1.coeff 0 = 0)]
  congr 1
  refine Finset.sum_congr (by ext F₀; simp [zmod2_ne_zero_iff_eq_one]) (fun _ _ => rfl)

end RestrictedBoxes

section RestrictedVdCCore

noncomputable def resCorrSum (nA nB : ℕ) (A₀ B₀ F₁ h₀ : (ZMod 2)[X])
    (S_b : Finset (ZMod 2)[X]) (δ₁ δ₂ : (ZMod 2)[X]) : ℤ :=
  ∑ a : Polynomial.degreeLT (ZMod 2) nA,
    ∑ b : Polynomial.degreeLT (ZMod 2) nB,
      ∏ P ∈ S_b,
        Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P (Polynomial.X * a.1 + A₀) (b.1 + B₀)

theorem abs_resCorrSum_le_pow (nA nB : ℕ) (A₀ B₀ F₁ h₀ : (ZMod 2)[X])
    (S_b : Finset (ZMod 2)[X]) (δ₁ δ₂ : (ZMod 2)[X]) :
    |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤ (2 : ℤ) ^ (nA + nB) := by
  unfold resCorrSum
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) nA) (b : Polynomial.degreeLT (ZMod 2) nB),
      |∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P (Polynomial.X * a.1 + A₀) (b.1 + B₀)| ≤ 1 :=
    fun a b => by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => Char2Chowla.Part19a.abs_chiPShift_le_one F₁ h₀ δ₁ δ₂ P _ _)).trans_eq
        Finset.prod_const_one
  calc |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂|
      ≤ ∑ _a : Polynomial.degreeLT (ZMod 2) nA, ∑ _b : Polynomial.degreeLT (ZMod 2) nB, (1 : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hterm a b))))
    _ = (2 : ℤ) ^ nA * (2 : ℤ) ^ nB := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
    _ = (2 : ℤ) ^ (nA + nB) := by rw [← pow_add]

private lemma mul_mem_degreeLT {F t : (ZMod 2)[X]} {d n : ℕ}
    (hFd : F.natDegree = d) (ht : t ∈ Polynomial.degreeLT (ZMod 2) (n - d)) (hdn : d ≤ n) :
    F * t ∈ Polynomial.degreeLT (ZMod 2) n := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : F * t = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    have htdeg : t.natDegree < n - d := by
      have h := Polynomial.mem_degreeLT.mp ht
      rw [Polynomial.degree_eq_natDegree ht0] at h; exact WithBot.coe_lt_coe.mp h
    have hlt : (F * t).natDegree < n := lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [hFd]; omega)
    rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hlt

theorem chiHcan_shift_eq {F₁ h₀ A B M t₁ t₂ : (ZMod 2)[X]}
    (hHM : Char2Chowla.Part17a.sqfullPart F₁ ∣ M) :
    Char2Chowla.Part17f.chiHcan F₁ h₀ (A + M * t₁) (B + M * t₂) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ A B := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hA : H ^ 1 ∣ (A + M * t₁) - A := by
    rw [pow_one, show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hHM _
  have hB : H ^ 1 ∣ (B + M * t₂) - B := by
    rw [pow_one, show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hHM _
  set G := A ^ 2 + Polynomial.X * B ^ 2
  set G' := (A + M * t₁) ^ 2 + Polynomial.X * (B + M * t₂) ^ 2
  have hGG' : H ^ 2 ∣ G' - G :=
    (Char2Chowla.Part2.double_frobenius_congruence_lift H (A + M * t₁) A (B + M * t₂) B 1 hA hB).1
  have hGG'' : H ^ 2 ∣ (G' + h₀) - (G + h₀) := by
    simpa [show (G' + h₀) - (G + h₀) = G' - G by ring] using hGG'
  have hc1 : IsCoprime G' H ↔ IsCoprime G H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
  have hc2 : IsCoprime (G' + h₀) H ↔ IsCoprime (G + h₀) H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
  unfold Char2Chowla.Part17f.chiHcan; dsimp only
  by_cases h : IsCoprime G' H ∧ IsCoprime (G' + h₀) H
  · have h' : IsCoprime G H ∧ IsCoprime (G + h₀) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    refine congrArg Char2Chowla.Part2.signZ2 ?_
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
      rw [show G' * (Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G) =
        (G' * Char2Chowla.Part17f.invHsq H G' - 1) - (G * Char2Chowla.Part17f.invHsq H G - 1) -
          (G' - G) * Char2Chowla.Part17f.invHsq H G by ring]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.1)
        (Char2Chowla.Part17f.invHsq_spec h'.1)) (dvd_mul_of_dvd_left hGG' _)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (G' + h₀) -
        Char2Chowla.Part17f.invHsq H (G + h₀) := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
      rw [show (G' + h₀) * (Char2Chowla.Part17f.invHsq H (G' + h₀) -
            Char2Chowla.Part17f.invHsq H (G + h₀)) =
        ((G' + h₀) * Char2Chowla.Part17f.invHsq H (G' + h₀) - 1) -
          ((G + h₀) * Char2Chowla.Part17f.invHsq H (G + h₀) - 1) -
          ((G' + h₀) - (G + h₀)) * Char2Chowla.Part17f.invHsq H (G + h₀) by ring]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.2)
        (Char2Chowla.Part17f.invHsq_spec h'.2)) (dvd_mul_of_dvd_left hGG'' _)
    rw [Char2Chowla.Part17c.phiH_congr hGG' hW1, Char2Chowla.Part17c.phiH_congr hGG'' hW2]
  · have h' : ¬ (IsCoprime G H ∧ IsCoprime (G + h₀) H) := fun ⟨h1, h2⟩ =>
      h ⟨hc1.mpr h1, hc2.mpr h2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

theorem chiP_shift_eq {F₁ h₀ P A B M t₁ t₂ : (ZMod 2)[X]}
    (hPmon : P.Monic) (hPM : P ∣ M) :
    Char2Chowla.Part17c.chiP F₁ h₀ P (A + M * t₁) (B + M * t₂) =
      Char2Chowla.Part17c.chiP F₁ h₀ P A B := by
  rw [Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P (A + M * t₁) (B + M * t₂),
    Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P A B]
  have h1 : (A + M * t₁) %ₘ P = A %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon
      (by rw [show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hPM _)
  have h2 : (B + M * t₂) %ₘ P = B %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon
      (by rw [show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hPM _)
  rw [h1, h2]

private lemma expand_res_shifted_fb_sq {nA nB d_a : ℕ} {A₀ B₀ F₁ h₀ F_a : (ZMod 2)[X]}
    (S_b : Finset (ZMod 2)[X]) (hFa_deg : F_a.natDegree = d_a) (hdaA : d_a ≤ nA) (hdaB : d_a ≤ nB) :
    let U := Polynomial.degreeLT (ZMod 2) nA × Polynomial.degreeLT (ZMod 2) nB
    let T := Polynomial.degreeLT (ZMod 2) (nA - d_a) × Polynomial.degreeLT (ZMod 2) (nB - d_a)
    let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
    (∑ x : U, (∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1)
        (x.2.1 + B₀ + F_a * t.2.1)) ^ 2) =
      (Fintype.card T : ℤ) *
        ∑ δ : T, resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1) := by
  intro U T fb
  let shiftU : T → U := fun t =>
    (⟨F_a * t.1.1, mul_mem_degreeLT hFa_deg t.1.2 hdaA⟩,
     ⟨F_a * t.2.1, mul_mem_degreeLT hFa_deg t.2.2 hdaB⟩)
  have hsq : ∀ x : U,
      (∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1)) ^ 2 =
      ∑ t : T, ∑ t' : T,
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1) := fun x => by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hswap2 : ∀ t : T,
      (∑ x : U, ∑ t' : T,
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1)) =
      ∑ δ : T, resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1) := by
    intro t; rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun t' => ?_)
    have hre : (∑ x : U,
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1)) =
        ∑ x : U,
          fb (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
          fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * (t' + t).1.1)
            (x.2.1 + B₀ + F_a * (t' + t).2.1) := by
      refine Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)
      have hx1 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ =
          Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1 := by ring
      have hx2 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ + F_a * Polynomial.X * (t'.1.1 + t.1.1) =
          Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1 := by
        linear_combination (F_a * Polynomial.X * t.1.1) * Char2Chowla.Part17d.two_eq_zero_poly
      have hy1 : x.2.1 + F_a * t.2.1 + B₀ = x.2.1 + B₀ + F_a * t.2.1 := by ring
      have hy2 : x.2.1 + F_a * t.2.1 + B₀ + F_a * (t'.2.1 + t.2.1) = x.2.1 + B₀ + F_a * t'.2.1 := by
        linear_combination (F_a * t.2.1) * Char2Chowla.Part17d.two_eq_zero_poly
      change fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
          fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1) =
        fb (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀) (x.2.1 + F_a * t.2.1 + B₀) *
          fb (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ + F_a * Polynomial.X * (t'.1.1 + t.1.1))
            (x.2.1 + F_a * t.2.1 + B₀ + F_a * (t'.2.1 + t.2.1))
      rw [hx2, hx1, hy2, hy1]
    rw [hre, Fintype.sum_prod_type]
    unfold resCorrSum
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    dsimp only [fb, Char2Chowla.Part19a.chiPShift]; rw [Finset.prod_mul_distrib]; rfl
  simp_rw [hswap2]; simp

theorem res_vdc_cauchy_schwarz_core {nA nB d_a : ℕ} {A₀ B₀ F₁ h₀ F_a : (ZMod 2)[X]}
    (S_b : Finset (ZMod 2)[X]) (hFa_deg : F_a.natDegree = d_a) (hdaA : d_a ≤ nA) (hdaB : d_a ≤ nB)
    (fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hfa_abs : ∀ A B, |fa A B| ≤ 1)
    (hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B) :
    let U := Polynomial.degreeLT (ZMod 2) nA × Polynomial.degreeLT (ZMod 2) nB
    let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
    let S := ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) * fb (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀)
    S ^ 2 ≤ (2 : ℤ) ^ (2 * d_a) *
      ∑ t₁ : Polynomial.degreeLT (ZMod 2) (nA - d_a),
        ∑ t₂ : Polynomial.degreeLT (ZMod 2) (nB - d_a),
          |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t₁.1) (F_a * t₂.1)| := by
  intro U fb S
  set T := Polynomial.degreeLT (ZMod 2) (nA - d_a) × Polynomial.degreeLT (ZMod 2) (nB - d_a)
  let shiftU : T → U := fun t =>
    (⟨F_a * t.1.1, mul_mem_degreeLT hFa_deg t.1.2 hdaA⟩,
     ⟨F_a * t.2.1, mul_mem_degreeLT hFa_deg t.2.2 hdaB⟩)
  have hS_shift : ∀ t : T, S =
      ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) := fun t => by
    dsimp only [S]
    refine (Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)).symm
    have hx1 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ =
        Polynomial.X * x.1.1 + A₀ + F_a * (Polynomial.X * t.1.1) := by ring
    have hx2 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ =
        Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1 := by ring
    have hy : x.2.1 + F_a * t.2.1 + B₀ = x.2.1 + B₀ + F_a * t.2.1 := by ring
    change fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) =
      fa (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀) (x.2.1 + F_a * t.2.1 + B₀) *
        fb (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀) (x.2.1 + F_a * t.2.1 + B₀)
    rw [hy, hx1, hfa_inv, ← hx1, hx2]
  have havg : (Fintype.card T : ℤ) * S =
      ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        ∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) := by
    calc (Fintype.card T : ℤ) * S = ∑ _t : T, S := by simp
      _ = ∑ t : T, ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
            fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) :=
          Finset.sum_congr rfl (fun t _ => hS_shift t)
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  have hCS : ((Fintype.card T : ℤ) * S) ^ 2 ≤
      (Fintype.card U : ℤ) * ∑ x : U,
        (∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1)
          (x.2.1 + B₀ + F_a * t.2.1)) ^ 2 := by
    rw [havg]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U) (fun _ => (1 : ℤ))
      (fun x => fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        ∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (Nat.cast_nonneg _))
    rw [mul_pow]
    have hfa2 : (fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀)) ^ 2 ≤ 1 := by
      have h1 := hfa_abs (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀)
      rw [← sq_abs]; nlinarith [abs_nonneg (fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀))]
    exact (mul_le_mul_of_nonneg_right hfa2 (sq_nonneg _)).trans_eq (one_mul _)
  have hexpand := expand_res_shifted_fb_sq (nA := nA) (nB := nB) (A₀ := A₀) (B₀ := B₀)
    (F₁ := F₁) (h₀ := h₀) S_b hFa_deg hdaA hdaB
  have hcardU : (Fintype.card U : ℤ) = (2 : ℤ) ^ (nA + nB) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; push_cast; rfl
  have hcardT : (Fintype.card T : ℤ) = (2 : ℤ) ^ (nA + nB - 2 * d_a) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; push_cast; congr 1; omega
  have hTpos : (0 : ℤ) < (Fintype.card T : ℤ) := by rw [hcardT]; positivity
  have hU_eq : (Fintype.card U : ℤ) = (2 : ℤ) ^ (2 * d_a) * (Fintype.card T : ℤ) := by
    rw [hcardU, hcardT, ← pow_add]; congr 1; omega
  have hCS2 : (Fintype.card T : ℤ) ^ 2 * S ^ 2 ≤
      (Fintype.card T : ℤ) ^ 2 * ((2 : ℤ) ^ (2 * d_a) *
        ∑ δ : T, |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1)|) := by
    calc _ = ((Fintype.card T : ℤ) * S) ^ 2 := by ring
      _ ≤ (Fintype.card U : ℤ) * ((Fintype.card T : ℤ) *
            ∑ δ : T, resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1)) := by
          rw [← hexpand]; exact hCS
      _ ≤ (Fintype.card U : ℤ) * ((Fintype.card T : ℤ) *
            ∑ δ : T, |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun δ _ => le_abs_self _)) hTpos.le) (Nat.cast_nonneg _)
      _ = _ := by rw [hU_eq]; ring
  have hfin := le_of_mul_le_mul_left hCS2 (pow_pos hTpos 2)
  rwa [Fintype.sum_prod_type] at hfin

theorem walsh2_mul_X_eq {M Xinv : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (hinv : M ∣ Xinv * Polynomial.X - 1)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hG : ∀ A B, G A B = G (A %ₘ M) (B %ₘ M))
    (v w : (ZMod 2)[X]) :
    Char2Chowla.Part17g.walsh2 M (fun A B => G (Polynomial.X * A) B) v w =
      Char2Chowla.Part17g.walsh2 M G (v * Xinv) w := by
  let e : Polynomial.degreeLT (ZMod 2) M.natDegree ≃ Polynomial.degreeLT (ZMod 2) M.natDegree :=
    { toFun := fun a => ⟨(Polynomial.X * a.1) %ₘ M, Char2Chowla.Part17e.modByMonic_mem_degreeLT' hM _⟩
      invFun := fun a => ⟨(Xinv * a.1) %ₘ M, Char2Chowla.Part17e.modByMonic_mem_degreeLT' hM _⟩
      left_inv := fun a => by
        apply Subtype.ext
        have hd1 : M ∣ (Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1 :=
          Char2Chowla.Part17e.dvd_modByMonic_sub M _
        have hd2 : M ∣ Xinv * ((Polynomial.X * a.1) %ₘ M) - a.1 := by
          have heq : Xinv * ((Polynomial.X * a.1) %ₘ M) - a.1 =
              Xinv * ((Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1) +
                (Xinv * Polynomial.X - 1) * a.1 := by ring
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hinv _)
        dsimp only
        rw [Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hM hd2,
          Polynomial.modByMonic_eq_self_iff hM]
        have hlt := Polynomial.mem_degreeLT.mp a.2
        rwa [Polynomial.degree_eq_natDegree hM.ne_zero]
      right_inv := fun a => by
        apply Subtype.ext
        have hd1 : M ∣ (Xinv * a.1) %ₘ M - Xinv * a.1 :=
          Char2Chowla.Part17e.dvd_modByMonic_sub M _
        have hd2 : M ∣ Polynomial.X * ((Xinv * a.1) %ₘ M) - a.1 := by
          have heq : Polynomial.X * ((Xinv * a.1) %ₘ M) - a.1 =
              Polynomial.X * ((Xinv * a.1) %ₘ M - Xinv * a.1) +
                (Xinv * Polynomial.X - 1) * a.1 := by ring
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hinv _)
        dsimp only
        rw [Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hM hd2,
          Polynomial.modByMonic_eq_self_iff hM]
        have hlt := Polynomial.mem_degreeLT.mp a.2
        rwa [Polynomial.degree_eq_natDegree hM.ne_zero] }
  unfold Char2Chowla.Part17g.walsh2
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  have hGa : G (Polynomial.X * a.1) b.1 = G ((Polynomial.X * a.1) %ₘ M) b.1 := by
    rw [hG (Polynomial.X * a.1) b.1, hG ((Polynomial.X * a.1) %ₘ M) b.1,
      Polynomial.modByMonic_eq_self_iff hM |>.mpr (Polynomial.degree_modByMonic_lt _ hM)]
  have hres : Char2Chowla.Part17d.resChar M (v * a.1) =
      Char2Chowla.Part17d.resChar M (v * Xinv * ((Polynomial.X * a.1) %ₘ M)) := by
    symm
    refine Char2Chowla.Part17e.resChar_eq_of_dvd_sub hM h1 ?_
    have hd1 : M ∣ (Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1 :=
      Char2Chowla.Part17e.dvd_modByMonic_sub M _
    have heq : v * Xinv * ((Polynomial.X * a.1) %ₘ M) - v * a.1 =
        (v * Xinv) * ((Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1) +
          (Xinv * Polynomial.X - 1) * (v * a.1) := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hinv _)
  change G (Polynomial.X * a.1) b.1 * Char2Chowla.Part17d.resChar M (v * a.1) *
      Char2Chowla.Part17d.resChar M (w * b.1) =
    G ((Polynomial.X * a.1) %ₘ M) b.1 *
      Char2Chowla.Part17d.resChar M (v * Xinv * ((Polynomial.X * a.1) %ₘ M)) *
      Char2Chowla.Part17d.resChar M (w * b.1)
  rw [hGa, hres]

theorem abs_resCorrSum_le_w8 {nA nB : ℕ} {A₀ B₀ h₀ F₁ δ₁ δ₂ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hFb_deg1 : 1 ≤ (∏ P ∈ S_b, P).natDegree)
    (hnA : nA ≤ (∏ P ∈ S_b, P).natDegree) (hnB : nB ≤ (∏ P ∈ S_b, P).natDegree) :
    |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤
      (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ (∏ P ∈ S_b, P).natDegree *
        (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree) := by
  set F_b := ∏ P ∈ S_b, P
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
  have hSb_mon : ∀ P ∈ S_b, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hSb_prime P hP).ne_zero
  have hSb_deg : ∀ P ∈ S_b, 1 ≤ P.natDegree := fun P hP =>
    Irreducible.natDegree_pos (hSb_prime P hP).irreducible
  have hSb_cop : ∀ P ∈ S_b, ∀ Q ∈ S_b, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hSb_prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime Q hQ) hD2)))).isCoprime
  have hFb_mon : F_b.Monic := Polynomial.monic_prod_of_monic S_b _ hSb_mon
  have hFb_deg_sum : F_b.natDegree = ∑ P ∈ S_b, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S_b _ hSb_mon
  have hXcop : IsCoprime Polynomial.X F_b := by
    have hXnotFb : ¬ (Polynomial.X ∣ F_b) := fun hd => by
      obtain ⟨P, hP, hXP⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod Polynomial.prime_X hd
      exact hXnot P hP hXP
    exact Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hXnotFb
  obtain ⟨Xinv, k, hXk⟩ := hXcop
  have hinv_dvd : F_b ∣ Xinv * Polynomial.X - 1 := ⟨-k, by linear_combination hXk⟩
  let G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P A B
  have hG_per : ∀ A B, G A B = G (A %ₘ F_b) (B %ₘ F_b) := fun A B => by
    dsimp only [G]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPF : P ∣ F_b := Finset.dvd_prod_of_mem (fun Q => Q) hP
    rw [Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P A B,
      Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P (A %ₘ F_b) (B %ₘ F_b),
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF,
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF]
  let Gt : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => G (Polynomial.X * A) B
  have hGt_per : ∀ A B, Gt A B = Gt (A %ₘ F_b) (B %ₘ F_b) := fun A B => by
    dsimp only [Gt]
    rw [hG_per (Polynomial.X * A) B, hG_per (Polynomial.X * (A %ₘ F_b)) (B %ₘ F_b),
      Polynomial.modByMonic_eq_self_iff hFb_mon |>.mpr (Polynomial.degree_modByMonic_lt B hFb_mon)]
    congr 1
    refine Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hFb_mon ?_
    have hd := Char2Chowla.Part17e.dvd_modByMonic_sub F_b A
    rw [show Polynomial.X * A - Polynomial.X * (A %ₘ F_b) = -Polynomial.X * (A %ₘ F_b - A) by ring]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨e, _, hfac⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S_b
    (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂) hSb_mon hSb_deg hSb_cop
    (fun P _ => Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P)
  set B : ℤ := (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ F_b.natDegree *
    (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree)
  have hwalsh_G : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F_b G v w| ≤ B := by
    intro v w
    have hcw : Char2Chowla.Part17g.walsh2 F_b G v w =
        Char2Chowla.Part17e.crtWalsh S_b (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂) v w := by
      unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh; rw [Finset.sum_comm]
    rw [hcw, hfac v w, Finset.abs_prod]
    have hpt : ∀ P ∈ S_b,
        |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
          ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
        8 * (2 : ℤ) ^ P.natDegree *
          (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) := by
      intro P hP
      by_cases hbad : P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂
      · simp only [hbad, ↓reduceIte]
        have htriv := Char2Chowla.Part17g.abs_localWalsh_le_card_sq
          (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
          (Char2Chowla.Part19a.abs_chiPShift_le_one F₁ h₀ δ₁ δ₂ P) ((v * e P) %ₘ P) ((w * e P) %ₘ P)
        have h8 : (2 : ℤ) ^ (2 * P.natDegree) ≤ 8 * (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree := by
          rw [show (2 : ℤ) ^ (2 * P.natDegree) = (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree by
            rw [← pow_add]; congr 1; omega]
          linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree by positivity]
        exact htriv.trans h8
      · simp only [hbad, ↓reduceIte, mul_one]
        have hmem := Finset.mem_filter.mp (hSb hP)
        have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos (hSb_prime P hP) hF₁).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
            (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).1)
        have hP2 : ¬ (P ^ 2 ∣ F₁) := fun h2 => by
          have hm2 := (Char2Chowla.Part17a.pow_dvd_iff_mult_le (hSb_prime P hP) hF₁ 2).mp h2
          have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).2; omega
        have hnot : ¬ ((P ∣ δ₁ ∧ P ∣ δ₂) ∨
            (P ∣ (δ₁ + Char2Chowla.Part5.split0 h₀) ∧ P ∣ (δ₂ + Char2Chowla.Part5.split1 h₀))) :=
          fun h => hbad (Finset.mem_filter.mpr ⟨hP, h⟩)
        exact Char2Chowla.Part19a.abs_localWalsh_chiPShift_le_eight (hSb_mon P hP)
          (hSb_prime P hP).irreducible hP1 hP2 hmem.2 (fun h => hnot (Or.inl h))
          (fun h => hnot (Or.inr h)) _ _
    calc ∏ P ∈ S_b, |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
            ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
        ≤ ∏ P ∈ S_b, (8 * (2 : ℤ) ^ P.natDegree *
            (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
      _ = (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ (∑ P ∈ S_b, P.natDegree) *
            ∏ P ∈ S_b, (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = B := by
          have hfilt : (∏ P ∈ S_b, if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) =
              (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree) := by
            have hsub : Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ ⊆ S_b := Finset.filter_subset _ _
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsub, Finset.prod_pow_eq_pow_sum]
          rw [hfilt, ← hFb_deg_sum]
  have hwalsh_Gt : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F_b Gt v w| ≤ B := fun v w => by
    rw [walsh2_mul_X_eq hFb_mon hFb_deg1 hinv_dvd G hG_per v w]; exact hwalsh_G (v * Xinv) w
  have hGeq : resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂ =
      ∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
        Gt (a.1 + Xinv * A₀) (b.1 + B₀) := by
    unfold resCorrSum; refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    change G (Polynomial.X * a.1 + A₀) (b.1 + B₀) = G (Polynomial.X * (a.1 + Xinv * A₀)) (b.1 + B₀)
    rw [hG_per (Polynomial.X * a.1 + A₀) (b.1 + B₀), hG_per (Polynomial.X * (a.1 + Xinv * A₀)) (b.1 + B₀)]
    congr 1
    refine Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hFb_mon ?_
    rw [show Polynomial.X * a.1 + A₀ - Polynomial.X * (a.1 + Xinv * A₀) =
      -(Xinv * Polynomial.X - 1) * A₀ by ring]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hinv_dvd) _
  have hfour := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hFb_mon hFb_deg1 Gt hGt_per
    hnA hnB (Xinv * A₀) B₀
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (2 * F_b.natDegree) := by positivity
  have hmul : (2 : ℤ) ^ (2 * F_b.natDegree) * |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤
      (2 : ℤ) ^ (2 * F_b.natDegree) * B := by
    conv_lhs => rw [← abs_of_pos h2pos, ← abs_mul]
    rw [hGeq, hfour, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (nA + nB))]
    have hsum_le : |∑ v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nA),
        ∑ w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nB),
          Char2Chowla.Part17g.walsh2 F_b Gt v.1 w.1 *
            Char2Chowla.Part17d.resChar F_b (v.1 * (Xinv * A₀)) *
            Char2Chowla.Part17d.resChar F_b (w.1 * B₀)| ≤
        (2 : ℤ) ^ (F_b.natDegree - nA) * (2 : ℤ) ^ (F_b.natDegree - nB) * B := by
      calc _ ≤ ∑ _v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nA),
              ∑ _w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nB), B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => by
                rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one,
                  Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]
                exact hwalsh_Gt v.1 w.1))))
        _ = _ := by simp [Char2Chowla.Part16.card_degreeLT_zmod2, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    have hexp : (2 : ℤ) ^ (nA + nB) *
        ((2 : ℤ) ^ (F_b.natDegree - nA) * (2 : ℤ) ^ (F_b.natDegree - nB)) =
        (2 : ℤ) ^ (2 * F_b.natDegree) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = ((2 : ℤ) ^ (nA + nB) *
          ((2 : ℤ) ^ (F_b.natDegree - nA) * (2 : ℤ) ^ (F_b.natDegree - nB))) * B := by ring
      _ = _ := by rw [hexp]
  exact le_of_mul_le_mul_left hmul h2pos

end RestrictedVdCCore

end Char2Chowla.Part21a1

end Merged_Part21a1RestrictedBoxAndCompletion
