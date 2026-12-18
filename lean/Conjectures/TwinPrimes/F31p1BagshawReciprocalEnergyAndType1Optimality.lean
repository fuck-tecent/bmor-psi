import Mathlib
import Conjectures.TwinPrimes.F31p1BagshawReciprocalEnergyAndType1Optimality.SmallModAndDiag

namespace Conjectures.TwinPrimes.F31p1BagshawAux

open scoped BigOperators Classical
open Polynomial Finset

noncomputable section

/-! ### Part 1: Rational piecewise-linear Type-I optimality inequalities -/

lemma part1_rational :
    ((∀ b D U x : ℚ,
        b < 2 * D + U → x < D + U / 4 →
        4 * (x - D) - min b (2 * (2 * x - D)) < -(b - U)) ∧
     (∀ b D U : ℚ,
        b ≤ 2 * D + U →
        4 * ((D + U / 4) - D) - min b (2 * (2 * (D + U / 4) - D)) = -(b - U)) ∧
     (∀ D U k₁ k₂ : ℚ,
        0 < U → 0 < k₁ → k₁ < k₂ → D + U / (2 * k₂) < D + U / (2 * k₁))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b D U x hb hx
    rcases min_cases b (2 * (2 * x - D)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
  · intro b D U hb
    have hmin : min b (2 * (2 * (D + U / 4) - D)) = b := by
      apply min_eq_left
      linarith
    rw [hmin]
    ring
  · intro D U k₁ k₂ hU hk₁ hk₁₂
    have hlt : U / (2 * k₂) < U / (2 * k₁) :=
      div_lt_div_of_pos_left hU (by linarith) (by linarith)
    linarith

/-! ### Section 6: Cross-modulus reciprocal energy bound (Part 2) -/

lemma dvd_numPoly_of_modByMonic_zero {k₀ : ℕ} {B : P3} (hB : B.Monic)
    (invB : P3 → P3) (hinvB : ∀ X : P3, IsCoprime X B → (X * invB X) %ₘ B = 1)
    (f₁ f₂ : Fin k₀ → P3 × P3)
    (hcop₁ : ∀ i, IsCoprime (f₁ i).2 B)
    (hcop₂ : ∀ i, IsCoprime (f₂ i).2 B)
    (hcong : Polynomial.modByMonic
      ((Finset.univ : Finset (Fin k₀)).sum (fun i => (f₁ i).1 * invB (f₁ i).2) -
       (Finset.univ : Finset (Fin k₀)).sum (fun i => (f₂ i).1 * invB (f₂ i).2)) B = 0) :
    let comb : Fin (2 * k₀) → P3 × P3 := fun s =>
      if hs : s.1 < k₀ then f₁ ⟨s.1, hs⟩ else (-(f₂ ⟨s.1 - k₀, by omega⟩).1, (f₂ ⟨s.1 - k₀, by omega⟩).2)
    B ∣ numPoly (fun s => (comb s).1) (fun s => (comb s).2) := by
  intro comb
  have hsum_comb :
      ∑ s : Fin (2 * k₀), (comb s).1 * invB (comb s).2 =
        (∑ i : Fin k₀, (f₁ i).1 * invB (f₁ i).2) - (∑ i : Fin k₀, (f₂ i).1 * invB (f₂ i).2) := by
    let e : Fin k₀ ⊕ Fin k₀ ≃ Fin (2 * k₀) :=
      { toFun := fun x => match x with
          | Sum.inl i => ⟨i.1, by omega⟩
          | Sum.inr i => ⟨k₀ + i.1, by omega⟩
        invFun := fun s => if hs : s.1 < k₀ then Sum.inl ⟨s.1, hs⟩ else Sum.inr ⟨s.1 - k₀, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl i => simp [i.2]
          | inr i =>
            have hnot : ¬ (k₀ + i.1 < k₀) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1
            ext
            simp
        right_inv := fun s => by
          by_cases hs : s.1 < k₀
          · simp [hs]
          · simp only [hs, ↓reduceDIte]
            ext
            simp
            omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp [e, comb, i.2]
    · apply Finset.sum_congr rfl
      intro i _
      have hnot : ¬ (k₀ + i.1 < k₀) := by omega
      have hsub : k₀ + i.1 - k₀ = i.1 := by omega
      simp [e, comb, hnot, hsub]
  have hB_dvd_sum : B ∣ ∑ s : Fin (2 * k₀), (comb s).1 * invB (comb s).2 := by
    rw [hsum_comb]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hB).mp hcong
  have hcop_comb : ∀ s : Fin (2 * k₀), IsCoprime (comb s).2 B := by
    intro s
    dsimp [comb]
    split_ifs with hs
    · exact hcop₁ ⟨s.1, hs⟩
    · exact hcop₂ ⟨s.1 - k₀, by omega⟩
  have hB_dvd_mul : B ∣ (∑ s : Fin (2 * k₀), (comb s).1 * invB (comb s).2) *
      (∏ t : Fin (2 * k₀), (comb t).2) := dvd_mul_of_dvd_left hB_dvd_sum _
  have hB_dvd_diff :
      B ∣ ((∑ s : Fin (2 * k₀), (comb s).1 * invB (comb s).2) * (∏ t : Fin (2 * k₀), (comb t).2)) -
          numPoly (fun s => (comb s).1) (fun s => (comb s).2) := by
    rw [Finset.sum_mul]
    unfold numPoly
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro s _
    have hprod_s : ∏ t : Fin (2 * k₀), (comb t).2 =
        (comb s).2 * ∏ t ∈ Finset.univ.erase s, (comb t).2 :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm
    have hinv_s : B ∣ ((comb s).2 * invB (comb s).2 - 1) := by
      have h1 := hinvB (comb s).2 (hcop_comb s)
      have hdm := Polynomial.modByMonic_add_div ((comb s).2 * invB (comb s).2) B
      rw [h1] at hdm
      refine ⟨(comb s).2 * invB (comb s).2 /ₘ B, ?_⟩
      linear_combination -hdm
    have hterm :
        (comb s).1 * invB (comb s).2 * (∏ t : Fin (2 * k₀), (comb t).2) -
          (comb s).1 * ∏ t ∈ Finset.univ.erase s, (comb t).2 =
          ((comb s).2 * invB (comb s).2 - 1) *
            ((comb s).1 * ∏ t ∈ Finset.univ.erase s, (comb t).2) := by
      rw [hprod_s]
      ring
    rw [hterm]
    exact dvd_mul_of_dvd_left hinv_s _
  have hsub : numPoly (fun s => (comb s).1) (fun s => (comb s).2) =
      ((∑ s : Fin (2 * k₀), (comb s).1 * invB (comb s).2) * (∏ t : Fin (2 * k₀), (comb t).2)) -
        (((∑ s : Fin (2 * k₀), (comb s).1 * invB (comb s).2) * (∏ t : Fin (2 * k₀), (comb t).2)) -
          numPoly (fun s => (comb s).1) (fun s => (comb s).2)) := by ring
  rw [hsub]
  exact dvd_sub hB_dvd_mul hB_dvd_diff

lemma natDegree_numPoly_le {k₀ h d : ℕ} (hhd : h ≤ d) (g : Fin (2 * k₀) → P3 × P3)
    (hg : g ∈ allTuples k₀ h d) :
    (numPoly (fun s => (g s).1) (fun s => (g s).2)).natDegree ≤ 2 * k₀ * d := by
  unfold numPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  dsimp only
  have hcoord : ∀ t, (g t).1 ≠ 0 ∧ (g t).1.natDegree < h ∧ (g t).2.Monic ∧ (g t).2.natDegree = d := by
    intro t
    have ht := (Fintype.mem_piFinset.mp hg) t
    rw [Finset.mem_product, Finset.mem_erase, mem_polyLt, mem_monicDeg] at ht
    have h1 := ht.1.1
    have h2 : (g t).1.natDegree < h := by
      rcases degree_lt_iff_zero_or_natDegree_lt.mp ht.1.2 with h0 | hlt
      · exact absurd h0 h1
      · exact hlt
    exact ⟨h1, h2, ht.2.1, ht.2.2⟩
  have hprod_deg : (∏ t ∈ Finset.univ.erase s, (g t).2).natDegree = (2 * k₀ - 1) * d := by
    rw [Polynomial.natDegree_prod _ _ (fun t _ => (hcoord t).2.2.1.ne_zero)]
    calc
      ∑ t ∈ Finset.univ.erase s, (g t).2.natDegree = ∑ _t ∈ Finset.univ.erase s, d :=
        Finset.sum_congr rfl (fun t _ => (hcoord t).2.2.2)
      _ = (Finset.univ.erase s).card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * k₀ - 1) * d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
  have hmul := Polynomial.natDegree_mul_le (p := (g s).1) (q := ∏ t ∈ Finset.univ.erase s, (g t).2)
  have has := (hcoord s).2.1
  have h1 : 1 ≤ 2 * k₀ := by
    have := s.2
    omega
  have h2 : d + (2 * k₀ - 1) * d = 2 * k₀ * d := by
    calc
      d + (2 * k₀ - 1) * d = 1 * d + (2 * k₀ - 1) * d := by ring
      _ = (1 + (2 * k₀ - 1)) * d := by rw [← add_mul]
      _ = 2 * k₀ * d := by congr 1; omega
  omega

lemma part2_bagshaw :
    ∀ (k₀ : ℕ) (C₁ ε : ℝ),
      1 ≤ k₀ → 1 ≤ C₁ → 0 < ε →
      ∃ C_B : ℝ, 0 < C_B ∧
        ∀ (N r h d : ℕ), 1 ≤ N → 1 ≤ r → 1 ≤ h → h ≤ d →
          (r : ℝ) ≤ C₁ * (N : ℝ) → (d : ℝ) ≤ C₁ * (N : ℝ) →
          ∀ (Mr Md Vh_nz : Finset (Polynomial (ZMod 3))),
            (∀ B : Polynomial (ZMod 3), B ∈ Mr ↔ Polynomial.Monic B ∧ B.natDegree = r) →
            (∀ X : Polynomial (ZMod 3), X ∈ Md ↔ Polynomial.Monic X ∧ X.natDegree = d) →
            (∀ Y : Polynomial (ZMod 3), Y ∈ Vh_nz ↔ Y ≠ 0 ∧ Y.natDegree < h) →
          ∀ (energyK : Polynomial (ZMod 3) → ℝ),
            (∀ B ∈ Mr,
              0 ≤ energyK B ∧
              ∀ (tuplesB : Finset (Fin k₀ → Polynomial (ZMod 3) × Polynomial (ZMod 3)))
                (invB : Polynomial (ZMod 3) → Polynomial (ZMod 3)),
                (∀ f : Fin k₀ → Polynomial (ZMod 3) × Polynomial (ZMod 3),
                  f ∈ tuplesB ↔
                    ∀ i : Fin k₀, (f i).1 ∈ Vh_nz ∧ (f i).2 ∈ Md ∧ IsCoprime (f i).2 B) →
                (∀ X : Polynomial (ZMod 3), IsCoprime X B →
                  Polynomial.modByMonic (X * invB X) B = 1) →
                energyK B =
                  ((3 : ℝ) ^ (-(2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))))) *
                    ((tuplesB.sum (fun f₁ =>
                      (tuplesB.filter (fun f₂ =>
                        Polynomial.modByMonic
                          ((Finset.univ : Finset (Fin k₀)).sum (fun i => (f₁ i).1 * invB (f₁ i).2) -
                           (Finset.univ : Finset (Fin k₀)).sum (fun i => (f₂ i).1 * invB (f₂ i).2))
                          B = 0)).card) : ℕ) : ℝ)) →
            ((3 : ℝ) ^ (-(r : ℤ))) * Mr.sum energyK ≤
              C_B * (3 : ℝ) ^ (-min (r : ℝ) ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) + ε * (N : ℝ)) := by
  intro k₀ C₁ ε hk₀ hC₁ hε
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀
  set ε_off : ℝ := ε / (2 * (k₀ : ℝ) * C₁)
  have hε_off : 0 < ε_off := by positivity
  obtain ⟨C_off, hC_off1, hdiv_off⟩ := divisor_bound ε_off hε_off
  obtain ⟨C_diag, hC_diag_pos, hdiag⟩ := diagTuples_card_bound k₀ C₁ ε hk₀ hC₁ hε
  refine ⟨C_off + C_diag, by linarith, ?_⟩
  intro N r h d hN hr hh hhd _hr_le hd_le Mr Md Vh_nz hMr hMd hVh energyK henergy
  have hMr_eq : Mr = monicDeg r := by
    ext B; rw [hMr, mem_monicDeg]
  have hMd_eq : Md = monicDeg d := by
    ext X; rw [hMd, mem_monicDeg]
  have hVh_eq : Vh_nz = (polyLt h).erase 0 := by
    ext Y
    rw [hVh, Finset.mem_erase, mem_polyLt, degree_lt_iff_zero_or_natDegree_lt]
    constructor
    · rintro ⟨h0, hlt⟩; exact ⟨h0, Or.inr hlt⟩
    · rintro ⟨h0, h0' | hlt⟩
      · exact absurd h0' h0
      · exact ⟨h0, hlt⟩
  -- For each B ∈ Mr, instantiate tuplesB and invB to bound energyK B via allTuples
  have hB_bound : ∀ B ∈ Mr,
      energyK B ≤ ((3 : ℝ) ^ (-(2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))))) *
        (((allTuples k₀ h d).filter (fun g =>
          B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) := by
    intro B hB
    have hB_mon : B.Monic := (hMr B).mp hB |>.1
    have hB_deg : B.natDegree = r := (hMr B).mp hB |>.2
    let tuplesB : Finset (Fin k₀ → P3 × P3) :=
      Fintype.piFinset (fun _ : Fin k₀ => (Vh_nz ×ˢ Md).filter (fun p => IsCoprime p.2 B))
    have htuplesB : ∀ f : Fin k₀ → P3 × P3,
        f ∈ tuplesB ↔ ∀ i : Fin k₀, (f i).1 ∈ Vh_nz ∧ (f i).2 ∈ Md ∧ IsCoprime (f i).2 B := by
      intro f
      simp only [tuplesB, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_product, and_assoc]
    let invB : P3 → P3 := fun X => if hcop : IsCoprime X B then hcop.choose else 0
    have hinvB : ∀ X : P3, IsCoprime X B → Polynomial.modByMonic (X * invB X) B = 1 := by
      intro X hcop
      have hspec := hcop.choose_spec
      rcases hspec with ⟨b, hab⟩
      have hmul : X * invB X = 1 + (-b) * B := by
        simp only [invB, hcop, ↓reduceDIte]
        linear_combination hab
      rw [hmul, Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd hB_mon).mpr (dvd_mul_left B _), add_zero]
      rw [Polynomial.modByMonic_eq_self_iff hB_mon, Polynomial.degree_one,
          Polynomial.degree_eq_natDegree hB_mon.ne_zero, hB_deg]
      exact show ((0 : ℕ) : WithBot ℕ) < (r : WithBot ℕ) from Nat.cast_lt.mpr (by omega)
    have heqB := (henergy B hB).2 tuplesB invB htuplesB hinvB
    rw [heqB]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    -- Bound the natural-number double count by injecting into (allTuples k₀ h d).filter (B ∣ numPoly)
    suffices hnat :
        tuplesB.sum (fun f₁ =>
          (tuplesB.filter (fun f₂ =>
            Polynomial.modByMonic
              ((Finset.univ : Finset (Fin k₀)).sum (fun i => (f₁ i).1 * invB (f₁ i).2) -
               (Finset.univ : Finset (Fin k₀)).sum (fun i => (f₂ i).1 * invB (f₂ i).2))
              B = 0)).card) ≤
        ((allTuples k₀ h d).filter (fun g =>
          B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card by
      exact_mod_cast hnat
    set goodPairs := (tuplesB ×ˢ tuplesB).filter (fun p =>
      Polynomial.modByMonic
        ((Finset.univ : Finset (Fin k₀)).sum (fun i => (p.1 i).1 * invB (p.1 i).2) -
         (Finset.univ : Finset (Fin k₀)).sum (fun i => (p.2 i).1 * invB (p.2 i).2))
        B = 0)
    have hsum_eq_card :
        tuplesB.sum (fun f₁ =>
          (tuplesB.filter (fun f₂ =>
            Polynomial.modByMonic
              ((Finset.univ : Finset (Fin k₀)).sum (fun i => (f₁ i).1 * invB (f₁ i).2) -
               (Finset.univ : Finset (Fin k₀)).sum (fun i => (f₂ i).1 * invB (f₂ i).2))
              B = 0)).card) = goodPairs.card := by
      dsimp only [goodPairs]
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro f₁ _
      rw [Finset.card_filter]
    rw [hsum_eq_card]
    let combFn : (Fin k₀ → P3 × P3) × (Fin k₀ → P3 × P3) → (Fin (2 * k₀) → P3 × P3) :=
      fun p s =>
        if hs : s.1 < k₀ then p.1 ⟨s.1, hs⟩
        else (-(p.2 ⟨s.1 - k₀, by omega⟩).1, (p.2 ⟨s.1 - k₀, by omega⟩).2)
    have hcomb_inj : Function.Injective combFn := by
      intro p₁ p₂ heq
      apply Prod.ext
      · funext i
        have := congrFun heq ⟨i.1, by omega⟩
        simpa [combFn, i.2] using this
      · funext i
        have hnot : ¬ (k₀ + i.1 < k₀) := by omega
        have hsub : k₀ + i.1 - k₀ = i.1 := by omega
        have := congrFun heq ⟨k₀ + i.1, by omega⟩
        simp only [combFn, hnot, ↓reduceDIte, hsub, Prod.mk.injEq, neg_inj] at this
        exact Prod.ext this.1 this.2
    have hcomb_maps : ∀ p ∈ goodPairs,
        combFn p ∈ (allTuples k₀ h d).filter (fun g =>
          B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2)) := by
      intro p hp
      have hp_prod := (Finset.mem_filter.mp hp).1
      have hp_cong := (Finset.mem_filter.mp hp).2
      have hp1 := (htuplesB p.1).mp (Finset.mem_product.mp hp_prod).1
      have hp2 := (htuplesB p.2).mp (Finset.mem_product.mp hp_prod).2
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [allTuples, Fintype.mem_piFinset]
        intro s
        rw [Finset.mem_product, ← hVh_eq, ← hMd_eq]
        dsimp [combFn]
        split_ifs with hs
        · exact ⟨(hp1 ⟨s.1, hs⟩).1, (hp1 ⟨s.1, hs⟩).2.1⟩
        · refine ⟨?_, (hp2 ⟨s.1 - k₀, by omega⟩).2.1⟩
          rw [hVh]
          have hmem := (hVh _).mp (hp2 ⟨s.1 - k₀, by omega⟩).1
          exact ⟨neg_ne_zero.mpr hmem.1, by rw [Polynomial.natDegree_neg]; exact hmem.2⟩
      · exact dvd_numPoly_of_modByMonic_zero hB_mon invB hinvB p.1 p.2
          (fun i => (hp1 i).2.2) (fun i => (hp2 i).2.2) hp_cong
    calc
      goodPairs.card = (goodPairs.image combFn).card :=
        (Finset.card_image_of_injective _ hcomb_inj).symm
      _ ≤ ((allTuples k₀ h d).filter (fun g =>
            B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hcomb_maps)
  -- Sum over B ∈ Mr and swap summations
  have hsum_swap :
      (∑ B ∈ Mr, (((allTuples k₀ h d).filter (fun g =>
        B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)) =
      ∑ g ∈ allTuples k₀ h d,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) := by
    have hnat :
        (∑ B ∈ Mr, ((allTuples k₀ h d).filter (fun g =>
          B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card) =
        ∑ g ∈ allTuples k₀ h d,
          (Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  -- Split allTuples into off-diagonal and diagonal
  set OffDiag := (allTuples k₀ h d).filter (fun g => numPoly (fun s => (g s).1) (fun s => (g s).2) ≠ 0)
  have hsplit_sum :
      (∑ g ∈ allTuples k₀ h d,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)) =
      (∑ g ∈ OffDiag,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)) +
      (∑ g ∈ diagTuples k₀ h d,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)) := by
    have hdisj : Disjoint OffDiag (diagTuples k₀ h d) := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      exact (Finset.mem_filter.mp hg1).2 (Finset.mem_filter.mp hg2).2
    have hunion : OffDiag ∪ diagTuples k₀ h d = allTuples k₀ h d := by
      ext g
      simp only [OffDiag, diagTuples, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  -- Off-diagonal bound
  have hoff_bound :
      (∑ g ∈ OffDiag,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)) ≤
      C_off * (3 : ℝ) ^ (2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
    have hterm : ∀ g ∈ OffDiag,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) ≤
          C_off * (3 : ℝ) ^ (ε * (N : ℝ)) := by
      intro g hg
      have hg_all := (Finset.mem_filter.mp hg).1
      have hnum_ne := (Finset.mem_filter.mp hg).2
      have hsub : Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2)) ⊆
          monicDivs (numPoly (fun s => (g s).1) (fun s => (g s).2)) := by
        intro B hB
        rw [Finset.mem_filter] at hB
        rw [mem_monicDivs hnum_ne]
        exact ⟨((hMr B).mp hB.1).1, hB.2⟩
      have hcard_le : ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) ≤
          ((monicDivs (numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hdeg_le : ((numPoly (fun s => (g s).1) (fun s => (g s).2)).natDegree : ℝ) ≤
          2 * (k₀ : ℝ) * C₁ * (N : ℝ) := by
        have hnat := natDegree_numPoly_le hhd g hg_all
        have h1 : ((numPoly (fun s => (g s).1) (fun s => (g s).2)).natDegree : ℝ) ≤
            2 * (k₀ : ℝ) * (d : ℝ) := by exact_mod_cast hnat
        nlinarith
      calc
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)
          ≤ ((monicDivs (numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) := hcard_le
        _ ≤ C_off * (3 : ℝ) ^ (ε_off * ((numPoly (fun s => (g s).1) (fun s => (g s).2)).natDegree : ℝ)) :=
            hdiv_off _ hnum_ne
        _ ≤ C_off * (3 : ℝ) ^ (ε * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have heq : ε_off * (2 * (k₀ : ℝ) * C₁ * (N : ℝ)) = ε * (N : ℝ) := by
              dsimp [ε_off]
              field_simp [hk₀_pos.ne', (by linarith : C₁ ≠ 0)]
            calc
              ε_off * ((numPoly (fun s => (g s).1) (fun s => (g s).2)).natDegree : ℝ)
                ≤ ε_off * (2 * (k₀ : ℝ) * C₁ * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdeg_le hε_off.le
              _ = ε * (N : ℝ) := heq
    have hoff_card : (OffDiag.card : ℝ) ≤ (3 : ℝ) ^ (2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) := by
      have hnat : OffDiag.card ≤ 3 ^ (2 * k₀ * (h + d)) := by
        calc
          OffDiag.card ≤ (allTuples k₀ h d).card := Finset.card_filter_le _ _
          _ = (((polyLt h).erase 0).card * (monicDeg d).card) ^ (2 * k₀) := by
                simp [allTuples, Fintype.card_piFinset, Finset.card_product, Finset.prod_const,
                  Fintype.card_fin]
          _ ≤ (3 ^ h * 3 ^ d) ^ (2 * k₀) := by
                apply Nat.pow_le_pow_left
                rw [card_monicDeg]
                exact Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (card_polyLt h).le)
          _ = 3 ^ (2 * k₀ * (h + d)) := by
                rw [← pow_add, ← pow_mul, mul_comm]
      have hcast : (OffDiag.card : ℝ) ≤ ((3 ^ (2 * k₀ * (h + d)) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hrpow : ((3 ^ (2 * k₀ * (h + d)) : ℕ) : ℝ) =
          (3 : ℝ) ^ (2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) := by
        push_cast
        rw [← Real.rpow_natCast]
        push_cast
        rfl
      rwa [hrpow] at hcast
    calc
      ∑ g ∈ OffDiag,
          ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)
        ≤ ∑ _g ∈ OffDiag, C_off * (3 : ℝ) ^ (ε * (N : ℝ)) := Finset.sum_le_sum hterm
      _ = (OffDiag.card : ℝ) * (C_off * (3 : ℝ) ^ (ε * (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ (2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) * (C_off * (3 : ℝ) ^ (ε * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hoff_card (by positivity)
      _ = C_off * (3 : ℝ) ^ (2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          ring
  -- Diagonal bound
  have hdiag_bound :
      (∑ g ∈ diagTuples k₀ h d,
        ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)) ≤
      C_diag * (3 : ℝ) ^ ((r : ℝ) + (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
    have hMr_card : (Mr.card : ℝ) = (3 : ℝ) ^ (r : ℝ) := by
      rw [hMr_eq, card_monicDeg]
      push_cast
      rw [← Real.rpow_natCast]
    calc
      ∑ g ∈ diagTuples k₀ h d,
          ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ)
        ≤ ∑ _g ∈ diagTuples k₀ h d, (Mr.card : ℝ) := by
          apply Finset.sum_le_sum
          intro g _
          exact_mod_cast Finset.card_filter_le _ _
      _ = ((diagTuples k₀ h d).card : ℝ) * (3 : ℝ) ^ (r : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hMr_card]
      _ ≤ (C_diag * (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ))) * (3 : ℝ) ^ (r : ℝ) :=
          mul_le_mul_of_nonneg_right (hdiag N h d hN hh hhd hd_le) (by positivity)
      _ = C_diag * (3 : ℝ) ^ ((r : ℝ) + (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 2
          ring
  -- Combine off-diagonal and diagonal with scaling factor 3^(-r) * 3^(-2*k₀*(h+d))
  have hr_zpow : (3 : ℝ) ^ (-(r : ℤ)) = (3 : ℝ) ^ (-(r : ℝ)) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  set M := min (r : ℝ) ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)))
  have hM_le_r : M ≤ (r : ℝ) := min_le_left _ _
  have hM_le_k : M ≤ (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) := min_le_right _ _
  calc
    ((3 : ℝ) ^ (-(r : ℤ))) * Mr.sum energyK
      = (3 : ℝ) ^ (-(r : ℝ)) * Mr.sum energyK := by rw [hr_zpow]
    _ ≤ (3 : ℝ) ^ (-(r : ℝ)) *
          ∑ B ∈ Mr, ((3 : ℝ) ^ (-(2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))))) *
            (((allTuples k₀ h d).filter (fun g =>
              B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum hB_bound
    _ = (3 : ℝ) ^ (-(r : ℝ) - 2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) *
          ∑ g ∈ allTuples k₀ h d,
            ((Mr.filter (fun B => B ∣ numPoly (fun s => (g s).1) (fun s => (g s).2))).card : ℝ) := by
          rw [← Finset.mul_sum, hsum_swap, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 2
    _ ≤ (3 : ℝ) ^ (-(r : ℝ) - 2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) *
          (C_off * (3 : ℝ) ^ (2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) +
           C_diag * (3 : ℝ) ^ ((r : ℝ) + (k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ))) := by
          rw [hsplit_sum]
          apply mul_le_mul_of_nonneg_left (add_le_add hoff_bound hdiag_bound) (by positivity)
    _ = C_off * (3 : ℝ) ^ (-(r : ℝ) + ε * (N : ℝ)) +
        C_diag * (3 : ℝ) ^ (-((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) + ε * (N : ℝ)) := by
          rw [mul_add]
          congr 1
          · rw [← mul_assoc, mul_comm ((3 : ℝ) ^ _) C_off, mul_assoc,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
            congr 2
            ring
          · rw [← mul_assoc, mul_comm ((3 : ℝ) ^ _) C_diag, mul_assoc,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
            congr 2
            ring
    _ ≤ C_off * (3 : ℝ) ^ (-M + ε * (N : ℝ)) + C_diag * (3 : ℝ) ^ (-M + ε * (N : ℝ)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          · apply mul_le_mul_of_nonneg_left _ hC_diag_pos.le
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (C_off + C_diag) * (3 : ℝ) ^ (-M + ε * (N : ℝ)) := by ring

end

end Conjectures.TwinPrimes.F31p1BagshawAux

theorem Conjectures.TwinPrimes.F31p1BagshawReciprocalEnergyAndType1Optimality : (((∀ b D U x : ℚ,
      b < 2 * D + U → x < D + U / 4 →
      4 * (x - D) - min b (2 * (2 * x - D)) < -(b - U)) ∧
   (∀ b D U : ℚ,
      b ≤ 2 * D + U →
      4 * ((D + U / 4) - D) - min b (2 * (2 * (D + U / 4) - D)) = -(b - U)) ∧
   (∀ D U k₁ k₂ : ℚ,
      0 < U → 0 < k₁ → k₁ < k₂ → D + U / (2 * k₂) < D + U / (2 * k₁))) ∧
  (∀ (k₀ : ℕ) (C₁ ε : ℝ),
    1 ≤ k₀ → 1 ≤ C₁ → 0 < ε →
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ (N r h d : ℕ), 1 ≤ N → 1 ≤ r → 1 ≤ h → h ≤ d →
        (r : ℝ) ≤ C₁ * (N : ℝ) → (d : ℝ) ≤ C₁ * (N : ℝ) →
        ∀ (Mr Md Vh_nz : Finset (Polynomial (ZMod 3))),
          (∀ B : Polynomial (ZMod 3), B ∈ Mr ↔ Polynomial.Monic B ∧ B.natDegree = r) →
          (∀ X : Polynomial (ZMod 3), X ∈ Md ↔ Polynomial.Monic X ∧ X.natDegree = d) →
          (∀ Y : Polynomial (ZMod 3), Y ∈ Vh_nz ↔ Y ≠ 0 ∧ Y.natDegree < h) →
        ∀ (energyK : Polynomial (ZMod 3) → ℝ),
          (∀ B ∈ Mr,
            0 ≤ energyK B ∧
            ∀ (tuplesB : Finset (Fin k₀ → Polynomial (ZMod 3) × Polynomial (ZMod 3)))
              (invB : Polynomial (ZMod 3) → Polynomial (ZMod 3)),
              (∀ f : Fin k₀ → Polynomial (ZMod 3) × Polynomial (ZMod 3),
                f ∈ tuplesB ↔
                  ∀ i : Fin k₀, (f i).1 ∈ Vh_nz ∧ (f i).2 ∈ Md ∧ IsCoprime (f i).2 B) →
              (∀ X : Polynomial (ZMod 3), IsCoprime X B →
                Polynomial.modByMonic (X * invB X) B = 1) →
              energyK B =
                ((3 : ℝ) ^ (-(2 * (k₀ : ℝ) * ((h : ℝ) + (d : ℝ))))) *
                  ((tuplesB.sum (fun f₁ =>
                    (tuplesB.filter (fun f₂ =>
                      Polynomial.modByMonic
                        ((Finset.univ : Finset (Fin k₀)).sum (fun i => (f₁ i).1 * invB (f₁ i).2) -
                         (Finset.univ : Finset (Fin k₀)).sum (fun i => (f₂ i).1 * invB (f₂ i).2))
                        B = 0)).card) : ℕ) : ℝ)) →
          ((3 : ℝ) ^ (-(r : ℤ))) * Mr.sum energyK ≤
            C_B * (3 : ℝ) ^ (-min (r : ℝ) ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) + ε * (N : ℝ)))) :=
  ⟨Conjectures.TwinPrimes.F31p1BagshawAux.part1_rational,
   Conjectures.TwinPrimes.F31p1BagshawAux.part2_bagshaw⟩
