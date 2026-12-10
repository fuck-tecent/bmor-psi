import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30b4AssemblyFq

namespace GoldbachF2tExp2Bdh

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2BdhAux.Part30a
open GoldbachF2tExp2BdhAux.Part30b
open scoped Classical

private theorem char2_add_self_poly {K : Type} [Field K] [CharP K 2] (P : K[X]) :
    P + P = 0 := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc P.coeff k + P.coeff k = (2 : K) * P.coeff k := by ring
    _ = 0 * P.coeff k := by rw [h2]
    _ = 0 := zero_mul _

private theorem char2_sub_eq_add_poly {K : Type} [Field K] [CharP K 2] (P Q : K[X]) :
    P - Q = P + Q := by
  have h := char2_add_self_poly Q
  linear_combination -h

private noncomputable def prodMuK {K : Type} [Field K] {L : ℕ} (h : Fin L → K[X]) (F : K[X]) : ℤ :=
  ∏ i : Fin L, muK (F + h i)

private theorem abs_prodMuK_le_one {K : Type} [Field K] {L : ℕ} (h : Fin L → K[X]) (F : K[X]) :
    |(prodMuK h F : ℝ)| ≤ 1 := by
  unfold prodMuK
  rw [Int.cast_prod]
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, (muK (F + h i) : ℝ)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |(muK (F + h a) : ℝ)| ≤ 1 := by
        unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (F + h a) : ℝ), abs_nonneg (∏ i ∈ s, (muK (F + h i) : ℝ))]
  exact hgen Finset.univ

private noncomputable def monicDivisorCountK (K : Type) [Field K] [Fintype K] [CharP K 2]
    (D : ℕ) (H : K[X]) : ℕ :=
  letI : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  (Finset.univ.filter (fun Q : MonicDegK K D => Q.1 ∣ H)).card

private theorem monicDivisorCountK_zero (K : Type) [Field K] [Fintype K] [CharP K 2] (D : ℕ) :
    monicDivisorCountK K D 0 = qK K ^ D := by
  let _ : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  unfold monicDivisorCountK
  have hfilt : (Finset.univ.filter (fun Q : MonicDegK K D => Q.1 ∣ (0 : K[X]))) = Finset.univ := by
    ext Q; simp
  rw [hfilt, Finset.card_univ, card_monicDegK]

private theorem monicDivisorCountK_le (K : Type) [Field K] [Fintype K] [CharP K 2]
    (D : ℕ) (H : K[X]) : monicDivisorCountK K D H ≤ qK K ^ D := by
  let _ : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  unfold monicDivisorCountK
  exact (Finset.card_le_univ _).trans_eq (card_monicDegK D)

private theorem sum_monicDivisorCountK_le {K : Type} [Field K] [Fintype K] [CharP K 2]
    {n D : ℕ} (hD : D ≤ n) :
    letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
    (∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun H => H.1 ≠ 0),
      monicDivisorCountK K D H.1) ≤ qK K ^ n := by
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  let _ : Fintype (Polynomial.degreeLT K (n - D)) := fintypeDegreeLTK K (n - D)
  set Vn0 := (Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun H => H.1 ≠ 0)
  have hswap : (∑ H ∈ Vn0, monicDivisorCountK K D H.1) =
      ∑ Q : MonicDegK K D, (Vn0.filter (fun H => Q.1 ∣ H.1)).card := by
    unfold monicDivisorCountK; simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper : ∀ Q : MonicDegK K D, (Vn0.filter (fun H => Q.1 ∣ H.1)).card ≤ qK K ^ (n - D) := fun Q => by
    let f : Polynomial.degreeLT K n → Polynomial.degreeLT K (n - D) := fun H =>
      ⟨if h : H ∈ Vn0 ∧ Q.1 ∣ H.1 then H.1 /ₘ Q.1 else 0, by
        split_ifs with hm
        · rw [Polynomial.mem_degreeLT]
          by_cases hq0 : H.1 /ₘ Q.1 = 0
          · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hH0 : H.1 ≠ 0 := (Finset.mem_filter.mp hm.1).2
            have hHlt : H.1.natDegree < n := by
              have := Polynomial.mem_degreeLT.mp H.2
              rw [Polynomial.degree_eq_natDegree hH0] at this
              exact WithBot.coe_lt_coe.mp this
            have hdiv := Polynomial.natDegree_divByMonic H.1 Q.2.1
            have hDle := Q.2.1.natDegree_le_of_dvd hH0 hm.2
            rw [Q.2.2] at hDle hdiv
            rw [Polynomial.degree_eq_natDegree hq0]
            exact_mod_cast (show (H.1 /ₘ Q.1).natDegree < n - D by rw [hdiv]; omega)
        · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩
    refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun H₁ h1 H₂ h2 heq => by
        have m1 := Finset.mem_filter.mp h1; have m2 := Finset.mem_filter.mp h2
        have hq := congrArg Subtype.val heq; dsimp only [f] at hq
        rw [dif_pos m1, dif_pos m2] at hq
        have d1 := Polynomial.modByMonic_add_div H₁.1 Q.1
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m1.2, zero_add] at d1
        have d2 := Polynomial.modByMonic_add_div H₂.1 Q.1
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m2.2, zero_add] at d2
        exact Subtype.ext (by rw [← d1, ← d2, hq]))).trans_eq (card_degreeLTK (n - D))
  calc (∑ Q : MonicDegK K D, (Vn0.filter (fun H => Q.1 ∣ H.1)).card)
      ≤ ∑ _Q : MonicDegK K D, qK K ^ (n - D) := Finset.sum_le_sum (fun Q _ => hper Q)
    _ = qK K ^ D * qK K ^ (n - D) := by rw [Finset.sum_const, Finset.card_univ, card_monicDegK, smul_eq_mul]
    _ = qK K ^ n := by rw [← pow_add, Nat.add_sub_of_le hD]

private theorem add_degreeLT_monic {K : Type} [Field K] {n : ℕ}
    (F : MonicDegK K n) (H : Polynomial.degreeLT K n) :
    (F.1 + H.1).Monic ∧ (F.1 + H.1).natDegree = n := by
  have hFdeg : F.1.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
  have hlt : H.1.degree < F.1.degree := by
    rw [hFdeg]; exact Polynomial.mem_degreeLT.mp H.2
  have hdeg : (F.1 + H.1).degree = F.1.degree := Polynomial.degree_add_eq_left_of_degree_lt hlt
  have hlc : (F.1 + H.1).leadingCoeff = F.1.leadingCoeff := by
    rw [add_comm]; exact Polynomial.leadingCoeff_add_of_degree_lt hlt
  refine ⟨?_, ?_⟩
  · unfold Polynomial.Monic; rw [hlc]; exact F.2.1
  · have hne0 : F.1 + H.1 ≠ 0 := by
      intro h0; rw [h0, Polynomial.degree_zero, hFdeg] at hdeg
      exact WithBot.bot_ne_coe hdeg
    have hd : ((F.1 + H.1).natDegree : WithBot ℕ) = (n : WithBot ℕ) :=
      (Polynomial.degree_eq_natDegree hne0).symm.trans (hdeg.trans hFdeg)
    exact_mod_cast hd

private theorem add_monic_mem_degreeLT {K : Type} [Field K] [CharP K 2] {n : ℕ}
    (F₁ F₂ : MonicDegK K n) : F₁.1 + F₂.1 ∈ Polynomial.degreeLT K n := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : F₁.1 + F₂.1 = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    have hle : (F₁.1 + F₂.1).natDegree ≤ n :=
      (Polynomial.natDegree_add_le F₁.1 F₂.1).trans (max_le (le_of_eq F₁.2.2) (le_of_eq F₂.2.2))
    have hne : (F₁.1 + F₂.1).natDegree ≠ n := by
      intro heq
      have hc1 : F₁.1.coeff n = 1 := by
        have h := F₁.2.1.coeff_natDegree
        rwa [F₁.2.2] at h
      have hc2 : F₂.1.coeff n = 1 := by
        have h := F₂.2.1.coeff_natDegree
        rwa [F₂.2.2] at h
      have hcoeff : (F₁.1 + F₂.1).coeff n = 0 := by
        rw [Polynomial.coeff_add, hc1, hc2]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc (1 : K) + 1 = 2 := by ring
          _ = 0 := h2
      have hlc0 : (F₁.1 + F₂.1).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq, hcoeff]
      exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    exact_mod_cast (show (F₁.1 + F₂.1).natDegree < n by omega)

private theorem dvd_sub_degreeLT_iff_eq_modByMonic {K : Type} [Field K] {D : ℕ}
    (Q : MonicDegK K D) (F : K[X]) (A : Polynomial.degreeLT K D) :
    Q.1 ∣ (F - A.1) ↔ A.1 = F %ₘ Q.1 := by
  have hQdeg : Q.1.degree = (D : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2]
  have hAdeg : A.1.degree < Q.1.degree := by
    rw [hQdeg]; exact Polynomial.mem_degreeLT.mp A.2
  have hAmod : A.1 %ₘ Q.1 = A.1 := (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr hAdeg
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1, Polynomial.sub_modByMonic, hAmod,
    sub_eq_zero, eq_comm]

private theorem bdh_variance_exact_identity_K {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n D : ℕ) (hDn : D ≤ n) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    letI : Fintype (MonicDegK K D) := fintypeMonicDegK K D
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
    (1 / (qK K : ℝ) ^ (2 * n)) *
      ∑ Q : MonicDegK K D, ∑ A : Polynomial.degreeLT K D,
        ((∑ F ∈ Finset.univ.filter (fun F : MonicDegK K n => Q.1 ∣ (F.1 - A.1)), prodMuK h F.1 : ℤ) : ℝ) ^ 2 =
      (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) *
        ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) ^ 2) +
      (qK K : ℝ) ^ (-(n : ℤ)) *
        ∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun H => H.1 ≠ 0),
          (monicDivisorCountK K D H.1 : ℝ) *
          ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let _ : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hinnerA : ∀ (Q : MonicDegK K D),
      (∑ A : Polynomial.degreeLT K D,
        ((∑ F ∈ Finset.univ.filter (fun F : MonicDegK K n => Q.1 ∣ (F.1 - A.1)), prodMuK h F.1 : ℤ) : ℝ) ^ 2) =
      ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
        if Q.1 ∣ (F₁.1 + F₂.1) then (prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ) else 0 := fun Q => by
    have hsq : ∀ A : Polynomial.degreeLT K D,
        ((∑ F ∈ Finset.univ.filter (fun F : MonicDegK K n => Q.1 ∣ (F.1 - A.1)), prodMuK h F.1 : ℤ) : ℝ) ^ 2 =
        ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
          if (Q.1 ∣ (F₁.1 - A.1) ∧ Q.1 ∣ (F₂.1 - A.1)) then (prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ) else 0 := fun A => by
      rw [Int.cast_sum, sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun F₁ _ => ?_
      by_cases h1 : Q.1 ∣ (F₁.1 - A.1)
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun F₂ _ => ?_
        by_cases h2 : Q.1 ∣ (F₂.1 - A.1) <;> simp [h1, h2]
      · rw [if_neg h1]
        symm
        exact Finset.sum_eq_zero fun F₂ _ => by simp [h1]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F₂ _ => ?_
    have hmem_rem : F₁.1 %ₘ Q.1 ∈ Polynomial.degreeLT K D := by
      rw [Polynomial.mem_degreeLT]
      have hlt := Polynomial.degree_modByMonic_lt F₁.1 Q.2.1
      rwa [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2] at hlt
    let A₀ : Polynomial.degreeLT K D := ⟨F₁.1 %ₘ Q.1, hmem_rem⟩
    have hterm : ∀ A : Polynomial.degreeLT K D,
        (if (Q.1 ∣ (F₁.1 - A.1) ∧ Q.1 ∣ (F₂.1 - A.1)) then (prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ) else 0) =
        if A = A₀ then (if Q.1 ∣ (F₁.1 + F₂.1) then (prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ) else 0) else 0 := fun A => by
      by_cases hA : A = A₀
      · subst hA
        have h1 : Q.1 ∣ (F₁.1 - A₀.1) := (dvd_sub_degreeLT_iff_eq_modByMonic Q F₁.1 A₀).mpr rfl
        have h2iff : Q.1 ∣ (F₂.1 - A₀.1) ↔ Q.1 ∣ (F₁.1 + F₂.1) := by
          have hsub : (F₂.1 - A₀.1) - (F₁.1 - A₀.1) = F₂.1 - F₁.1 := by ring
          have hadd : F₂.1 - F₁.1 = F₁.1 + F₂.1 := by rw [char2_sub_eq_add_poly, add_comm]
          constructor
          · intro h2; rw [← hadd, ← hsub]; exact dvd_sub h2 h1
          · intro h12
            have heq : F₂.1 - A₀.1 = (F₁.1 + F₂.1) + (F₁.1 - A₀.1) := by
              rw [← hadd]; ring
            rw [heq]; exact dvd_add h12 h1
        simp [h1, h2iff]
      · have h1 : ¬ (Q.1 ∣ (F₁.1 - A.1)) := by
          rw [dvd_sub_degreeLT_iff_eq_modByMonic]
          intro heq; exact hA (Subtype.ext heq)
        simp [hA, h1]
    simp_rw [hterm]
    simp
  have hstep1 :
      (∑ Q : MonicDegK K D, ∑ A : Polynomial.degreeLT K D,
        ((∑ F ∈ Finset.univ.filter (fun F : MonicDegK K n => Q.1 ∣ (F.1 - A.1)), prodMuK h F.1 : ℤ) : ℝ) ^ 2) =
      ∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
        (monicDivisorCountK K D (F₁.1 + F₂.1) : ℝ) * ((prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ)) := by
    simp_rw [hinnerA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F₂ _ => ?_
    unfold monicDivisorCountK
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hstep2 :
      (∑ F₁ : MonicDegK K n, ∑ F₂ : MonicDegK K n,
        (monicDivisorCountK K D (F₁.1 + F₂.1) : ℝ) * ((prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ))) =
      ∑ H : Polynomial.degreeLT K n,
        (monicDivisorCountK K D H.1 : ℝ) *
        ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) * (prodMuK h (F₁.1 + H.1) : ℝ) := by
    have hperF : ∀ F₁ : MonicDegK K n,
        (∑ F₂ : MonicDegK K n,
          (monicDivisorCountK K D (F₁.1 + F₂.1) : ℝ) * ((prodMuK h F₁.1 : ℝ) * (prodMuK h F₂.1 : ℝ))) =
        ∑ H : Polynomial.degreeLT K n,
          (monicDivisorCountK K D H.1 : ℝ) * ((prodMuK h F₁.1 : ℝ) * (prodMuK h (F₁.1 + H.1) : ℝ)) := fun F₁ => by
      let e : Polynomial.degreeLT K n ≃ MonicDegK K n :=
        { toFun := fun H => ⟨F₁.1 + H.1, add_degreeLT_monic F₁ H⟩
          invFun := fun F₂ => ⟨F₁.1 + F₂.1, add_monic_mem_degreeLT F₁ F₂⟩
          left_inv := fun H => Subtype.ext (by
            change F₁.1 + (F₁.1 + H.1) = H.1
            rw [← add_assoc, char2_add_self_poly, zero_add])
          right_inv := fun F₂ => Subtype.ext (by
            change F₁.1 + (F₁.1 + F₂.1) = F₂.1
            rw [← add_assoc, char2_add_self_poly, zero_add]) }
      symm
      refine Fintype.sum_equiv e _ _ fun H => ?_
      have heq : F₁.1 + (e H).1 = H.1 := by
        change F₁.1 + (F₁.1 + H.1) = H.1
        rw [← add_assoc, char2_add_self_poly, zero_add]
      rw [heq]; rfl
    simp_rw [hperF]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => by rw [Finset.mul_sum]
  rw [hstep1, hstep2]
  let H₀ : Polynomial.degreeLT K n := ⟨0, Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩
  have hsplit : (∑ H : Polynomial.degreeLT K n,
        (monicDivisorCountK K D H.1 : ℝ) *
        ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) * (prodMuK h (F₁.1 + H.1) : ℝ)) =
      (qK K : ℝ) ^ D * (∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) ^ 2) +
      ∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun H => H.1 ≠ 0),
        (monicDivisorCountK K D H.1 : ℝ) *
        ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) * (prodMuK h (F₁.1 + H.1) : ℝ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Polynomial.degreeLT K n)))
      (p := fun H => H.1 = 0)
      (f := fun H => (monicDivisorCountK K D H.1 : ℝ) *
        ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) * (prodMuK h (F₁.1 + H.1) : ℝ))).symm
    rw [hpart]
    congr 1
    · have hsing : (Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun H => H.1 = 0) = {H₀} := by
        ext H; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]; rfl
      rw [hsing, Finset.sum_singleton]
      change (monicDivisorCountK K D 0 : ℝ) * ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) * (prodMuK h (F₁.1 + 0) : ℝ) = _
      rw [monicDivisorCountK_zero]; push_cast
      congr 1; refine Finset.sum_congr rfl fun F₁ _ => by rw [add_zero, sq]
  rw [hsplit, mul_add]
  congr 1
  · have hpow : (1 / (qK K : ℝ) ^ (2 * n)) * (qK K : ℝ) ^ D =
        (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) * (1 / (qK K : ℝ) ^ n) := by
      rw [zpow_sub₀ hqpos.ne', zpow_natCast, zpow_natCast, show 2 * n = n + n by ring, pow_add]
      field_simp [hqpos.ne']
    calc (1 / (qK K : ℝ) ^ (2 * n)) * ((qK K : ℝ) ^ D * ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) ^ 2)
        = ((1 / (qK K : ℝ) ^ (2 * n)) * (qK K : ℝ) ^ D) * ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) ^ 2 := by ring
      _ = (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) * ((1 / (qK K : ℝ) ^ n) * ∑ F₁ : MonicDegK K n, (prodMuK h F₁.1 : ℝ) ^ 2) := by
          rw [hpow]; ring
  · have hpow2 : (1 / (qK K : ℝ) ^ (2 * n)) = (qK K : ℝ) ^ (-(n : ℤ)) * (1 / (qK K : ℝ) ^ n) := by
      rw [zpow_neg, zpow_natCast, show 2 * n = n + n by ring, pow_add]; field_simp [hqpos.ne']
    rw [hpow2, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun H _ => by ring

private theorem shiftCorr_eq_fullSpaceWalshCorrK_zero {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (H : K[X]) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H) : ℝ) =
      fullSpaceWalshCorrK K (fun i : Fin (2 * L) =>
        if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H) n 0 := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  unfold fullSpaceWalshCorrK fullSpacePhaseCorrK
  congr 1
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  have hs0 : signZ2 ((0 : K[X] →+ ZMod 2) F.1) = 1 := by simp [signZ2]
  rw [hs0, mul_one, ← Int.cast_mul]; congr 1
  let e : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
    { toFun := fun x => match x with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨L + j.1, by omega⟩
      invFun := fun i => if hi : i.1 < L then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - L, by omega⟩
      left_inv := fun x => by rcases x with j | j <;> simp [j.2]
      right_inv := fun i => by
        dsimp only; split_ifs with hi
        · ext; rfl
        · ext; dsimp only; omega }
  symm
  rw [← Equiv.prod_comp e (fun i : Fin (2 * L) =>
      muK (F.1 + if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H)),
    Fintype.prod_sum_type]
  unfold prodMuK; congr 1
  · refine Finset.prod_congr rfl fun j _ => by
      simp only [e, Equiv.coe_fn_mk, j.2, ↓reduceDIte, Fin.eta]
  · refine Finset.prod_congr rfl fun j _ => by
      simp only [e, Equiv.coe_fn_mk]
      rw [dif_neg (show ¬ (L + j.1 < L) by omega)]
      have hj : (⟨L + j.1 - L, by omega⟩ : Fin L) = j := Fin.ext (by simp)
      rw [hj]; congr 1; ring

private theorem thm_exp2_ap_bdh_chowla_Fq_aux {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hinj : Function.Injective h) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n D : ℕ), 2 ≤ n → 1 ≤ D → D < n →
      letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
      letI : Fintype (MonicDegK K D) := fintypeMonicDegK K D
      letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
      (1 / (qK K : ℝ) ^ (2 * n)) *
        ∑ Q : MonicDegK K D, ∑ A : Polynomial.degreeLT K D,
          ((∑ F ∈ Finset.univ.filter (fun F : MonicDegK K n => Q.1 ∣ (F.1 - A.1)), prodMuK h F.1 : ℤ) : ℝ) ^ 2 ≤
        C₀ * ((qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := K) (L := 2 * L) (by omega)
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_small : ℝ := ((Hmax + 2 : ℕ) : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C₀ : ℝ := (1 + (L : ℝ) ^ 2) + (C_small + C₁)
  refine ⟨C₀, by dsimp only [C₀, C_small]; positivity, fun n D hn2 hD1 hDn => ?_⟩
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let _ : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [bdh_variance_exact_identity_K h n D hDn.le]
  have hdiag : (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) *
      ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) ^ 2) ≤
      (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) := by
    have hmsq : (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) ^ 2 ≤ 1 := by
      calc (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) ^ 2
          ≤ (1 / (qK K : ℝ) ^ n) * ∑ _F : MonicDegK K n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_prodMuK_le_one h F.1)) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]; push_cast; field_simp [hqpos.ne']
    exact (mul_le_mul_of_nonneg_left hmsq (by positivity)).trans_eq (mul_one _)
  have habs_corr : ∀ H : K[X],
      |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H) : ℝ)| ≤ 1 := fun H => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (qK K : ℝ) ^ n)]
    calc _ ≤ (1 / (qK K : ℝ) ^ n) * ∑ _F : MonicDegK K n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F _ => by
            rw [abs_mul]
            exact (mul_le_mul (abs_prodMuK_le_one h F.1) (abs_prodMuK_le_one h (F.1 + H))
              (abs_nonneg _) zero_le_one).trans_eq (mul_one _))) (by positivity)
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]; push_cast; field_simp [hqpos.ne']
  set Vn0 := (Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun H => H.1 ≠ 0)
  have hmain_bound : (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) *
        ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) ^ 2) +
      (qK K : ℝ) ^ (-(n : ℤ)) *
        ∑ H ∈ Vn0, (monicDivisorCountK K D H.1 : ℝ) *
          ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) ≤
      (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) +
      (C_small + C₁) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    by_cases hsmall : n ≤ Hmax
    · have hoff : (qK K : ℝ) ^ (-(n : ℤ)) *
          ∑ H ∈ Vn0, (monicDivisorCountK K D H.1 : ℝ) *
            ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) ≤ 1 := by
        calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCountK K D H.1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
                (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (habs_corr H.1))
                  (Nat.cast_nonneg _)).trans_eq (mul_one _)) (by positivity)
          _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast sum_monicDivisorCountK_le hDn.le) (by positivity)
          _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have h1_le : (1 : ℝ) ≤ C_small * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
        have hsq_n : (n : ℝ) ^ 2 ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ hn_pos.le (by exact_mod_cast (by omega : n ≤ Hmax + 2)) 2
        have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
        dsimp only [C_small]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
        exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
      have hdiag_le : (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) ≤ (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) :=
        le_mul_of_one_le_left (by positivity) (by nlinarith)
      have hoff_le : (1 : ℝ) ≤ (C_small + C₁) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
        h1_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (sq_nonneg _))
      linarith
    · push Not at hsmall
      let mkShifts : K[X] → Fin (2 * L) → K[X] := fun H i =>
        if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H
      set BadH := Vn0.filter (fun H => ¬ Function.Injective (mkShifts H.1))
      set GoodH := Vn0.filter (fun H => Function.Injective (mkShifts H.1))
      have hsplitH : (∑ H ∈ Vn0, (monicDivisorCountK K D H.1 : ℝ) *
            ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ))) =
          (∑ H ∈ BadH, (monicDivisorCountK K D H.1 : ℝ) *
            ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ))) +
          ∑ H ∈ GoodH, (monicDivisorCountK K D H.1 : ℝ) *
            ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) := by
        rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hBad_card : BadH.card ≤ L ^ 2 := by
        have hsub : BadH.image Subtype.val ⊆
            (Finset.univ ×ˢ Finset.univ : Finset (Fin L × Fin L)).image (fun p => h p.1 + h p.2) := by
          intro P hP
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hP
          have hni := (Finset.mem_filter.mp hH).2
          unfold Function.Injective at hni; push Not at hni; obtain ⟨i, j, hij, hne⟩ := hni
          dsimp only [mkShifts] at hij
          by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
          · rw [dif_pos hi, dif_pos hj] at hij
            exfalso; exact hne (Fin.ext (congrArg (fun a : Fin L => a.val) (hinj hij)))
          · rw [dif_pos hi, dif_neg hj] at hij
            refine Finset.mem_image.mpr ⟨(⟨i.1, hi⟩, ⟨j.1 - L, by omega⟩), Finset.mem_univ _, ?_⟩
            change h ⟨i.1, hi⟩ + h ⟨j.1 - L, by omega⟩ = H.1
            have h0 := char2_add_self_poly (h ⟨j.1 - L, by omega⟩)
            linear_combination hij + h0
          · rw [dif_neg hi, dif_pos hj] at hij
            refine Finset.mem_image.mpr ⟨(⟨i.1 - L, by omega⟩, ⟨j.1, hj⟩), Finset.mem_univ _, ?_⟩
            change h ⟨i.1 - L, by omega⟩ + h ⟨j.1, hj⟩ = H.1
            have h0 := char2_add_self_poly (h ⟨i.1 - L, by omega⟩)
            linear_combination -hij + h0
          · rw [dif_neg hi, dif_neg hj] at hij
            exfalso
            have hv := congrArg (fun a : Fin L => a.val) (hinj (add_right_cancel hij))
            change i.val - L = j.val - L at hv
            exact hne (Fin.ext (by omega))
        have hinj_val : (BadH.image Subtype.val).card = BadH.card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        rw [← hinj_val]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [sq]))
      have hBad_le : (qK K : ℝ) ^ (-(n : ℤ)) *
          ∑ H ∈ BadH, (monicDivisorCountK K D H.1 : ℝ) *
            ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) ≤
          (L : ℝ) ^ 2 * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) := by
        calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ _H ∈ BadH, (qK K : ℝ) ^ D :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
                (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (habs_corr H.1)) (Nat.cast_nonneg _)).trans
                  (by rw [mul_one]; exact_mod_cast monicDivisorCountK_le K D H.1)) (by positivity)
          _ = (BadH.card : ℝ) * ((qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ D) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (L : ℝ) ^ 2 * ((qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ D) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) (by positivity)
          _ = (L : ℝ) ^ 2 * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) := by
              rw [zpow_sub₀ hqpos.ne', zpow_neg, zpow_natCast, zpow_natCast]; ring
      have hGood_le : (qK K : ℝ) ^ (-(n : ℤ)) *
          ∑ H ∈ GoodH, (monicDivisorCountK K D H.1 : ℝ) *
            ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) ≤
          C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
        have hper : ∀ H ∈ GoodH,
            (monicDivisorCountK K D H.1 : ℝ) *
              ((1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (prodMuK h F.1 : ℝ) * (prodMuK h (F.1 + H.1) : ℝ)) ≤
            (monicDivisorCountK K D H.1 : ℝ) * (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := fun H hH => by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hHmem := Finset.mem_filter.mp hH
          have hH0 : H.1 ≠ 0 := (Finset.mem_filter.mp hHmem.1).2
          have hHdeg : H.1.natDegree < n := by
            have := Polynomial.mem_degreeLT.mp H.2
            rw [Polynomial.degree_eq_natDegree hH0] at this
            exact WithBot.coe_lt_coe.mp this
          have hdeg_s : ∀ i : Fin (2 * L), (mkShifts H.1 i).natDegree < n := fun i => by
            dsimp only [mkShifts]; split_ifs with hi
            · have hle : (h ⟨i.1, hi⟩).natDegree ≤ Hmax :=
                Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ _)
              omega
            · have hle : (h ⟨i.1 - L, by omega⟩).natDegree ≤ Hmax :=
                Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ _)
              exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) hHdeg)
          have hbound := hC₁ n hn2 (mkShifts H.1) hHmem.2 hdeg_s 0
          rw [← shiftCorr_eq_fullSpaceWalshCorrK_zero h n H.1] at hbound
          exact (le_abs_self _).trans hbound
        have hsum_good : (∑ H ∈ GoodH, (monicDivisorCountK K D H.1 : ℝ)) ≤ (qK K : ℝ) ^ n := by
          have hsub : GoodH ⊆ Vn0 := Finset.filter_subset _ _
          have h1 : (∑ H ∈ GoodH, monicDivisorCountK K D H.1) ≤ ∑ H ∈ Vn0, monicDivisorCountK K D H.1 :=
            Finset.sum_le_sum_of_subset hsub
          exact_mod_cast h1.trans (sum_monicDivisorCountK_le hDn.le)
        calc _ ≤ (qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH,
              (monicDivisorCountK K D H.1 : ℝ) * (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (by positivity)
          _ = ((qK K : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCountK K D H.1 : ℝ)) *
              (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by rw [← Finset.sum_mul]; ring
          _ ≤ ((qK K : ℝ) ^ (-(n : ℤ)) * (qK K : ℝ) ^ n) *
              (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_good (by positivity)) (by positivity)
          _ = C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
              rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
      rw [hsplitH, mul_add]
      have hCs_nn : 0 ≤ C_small * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by dsimp only [C_small]; positivity
      have hdist1 : (1 + (L : ℝ) ^ 2) * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) =
          (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) + (L : ℝ) ^ 2 * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) := by ring
      have hdist2 : (C_small + C₁) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 =
          C_small * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 + C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      linarith
  refine hmain_bound.trans ?_
  have ha_nn : 0 ≤ (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) := by positivity
  have hb_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by positivity
  have h1_le : 1 + (L : ℝ) ^ 2 ≤ C₀ := by dsimp only [C₀, C_small]; linarith [show 0 ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity]
  have h2_le : C_small + C₁ ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hterm1 := mul_le_mul_of_nonneg_right h1_le ha_nn
  have hterm2 := mul_le_mul_of_nonneg_right h2_le hb_nn
  have heq : C₀ * ((qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) =
      C₀ * (qK K : ℝ) ^ ((D : ℤ) - (n : ℤ)) + C₀ * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by ring
  rw [heq]; linarith [show (C_small + C₁) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 =
    (C_small + C₁) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring]

private theorem bdh_lhs_bridge {K : Type} [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n D : ℕ) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    letI : Fintype (MonicDegK K D) := fintypeMonicDegK K D
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (1 / (Fintype.card K : ℝ) ^ (2 * n)) *
      ∑ qC : Fin D → K, ∑ aC : Fin D → K,
        ((∑ fC ∈ @Finset.filter (Fin n → K) (fun fC =>
          (Polynomial.X ^ D + ∑ j : Fin D, Polynomial.C (qC j) * Polynomial.X ^ (j : ℕ)) ∣
          ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (fC j) * Polynomial.X ^ (j : ℕ)) -
            (∑ j : Fin D, Polynomial.C (aC j) * Polynomial.X ^ (j : ℕ))))
          (Classical.decPred _) Finset.univ,
          ∏ i : Fin L, muK ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (fC j) * Polynomial.X ^ (j : ℕ)) + h i) : ℤ) : ℝ) ^ 2 =
    (1 / (qK K : ℝ) ^ (2 * n)) *
      ∑ Q : MonicDegK K D, ∑ A : Polynomial.degreeLT K D,
        ((∑ F ∈ Finset.univ.filter (fun F : MonicDegK K n => Q.1 ∣ (F.1 - A.1)), prodMuK h F.1 : ℤ) : ℝ) ^ 2 := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let _ : Fintype (MonicDegK K D) := fintypeMonicDegK K D
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  congr 1
  let eQ := (degreeLTEquivFun K D).symm.trans (degreeLTEquivMonicDegK K D)
  let eA := (degreeLTEquivFun K D).symm
  let eF := (degreeLTEquivFun K n).symm.trans (degreeLTEquivMonicDegK K n)
  refine Fintype.sum_equiv eQ _ _ fun qC => ?_
  refine Fintype.sum_equiv eA _ _ fun aC => ?_
  congr 2
  refine Finset.sum_bij (fun fC _ => eF fC) ?_ (fun _ _ _ _ heq => eF.injective heq) ?_ ?_
  · intro fC hfC
    have hdiv := (Finset.mem_filter.mp hfC).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv⟩
  · intro F hF
    have hdiv := (Finset.mem_filter.mp hF).2
    refine ⟨eF.symm F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eF.apply_symm_apply F⟩
    have hFval : (eF (eF.symm F)).1 = F.1 := congrArg Subtype.val (eF.apply_symm_apply F)
    change (eQ qC).1 ∣ (eF (eF.symm F)).1 - (eA aC).1
    rw [hFval]
    exact hdiv
  · intro fC _; rfl

end GoldbachF2tExp2Bdh

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.F2tExp2ApBdhChowla : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); ∃ C : ℝ, 0 < C ∧ ∀ (n D : ℕ), 2 ≤ n → 1 ≤ D → D < n → (1 / (q : ℝ) ^ (2 * n)) * ∑ qC : Fin D → K, ∑ aC : Fin D → K, ((∑ fC ∈ @Finset.filter (Fin n → K) (fun fC => monicPoly D qC ∣ (monicPoly n fC - degLTPoly D aC)) (Classical.decPred _) Finset.univ, ∏ i : Fin L, muK (monicPoly n fC + h i) : ℤ) : ℝ) ^ 2 ≤ C * ((q : ℝ) ^ ((D : ℤ) - (n : ℤ)) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
  classical
  intro K _ _ _ L hL h hh
  obtain ⟨C₀, hC₀, hbound⟩ := GoldbachF2tExp2Bdh.thm_exp2_ap_bdh_chowla_Fq_aux (K := K) hL h hh
  refine ⟨C₀, hC₀, fun n D hn2 hD1 hDn => ?_⟩
  have hbr := GoldbachF2tExp2Bdh.bdh_lhs_bridge (K := K) h n D
  dsimp only
  simpa only [GoldbachF2tExp2CorrAux.Part27a1.muK, GoldbachF2tExp2CorrAux.Part27a1.qK] using
    (hbr.trans_le (hbound n D hn2 hD1 hDn))
