import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

/-!
Adapted from ChowlaTypicalLiouvilleCancellation,
ChowlaLiouvilleTypeI.qkb_comp_div_sq (Apache-2.0).
Here the difference is q*m - h, so the new positive variable runs in increasing
order, in the class of -h divided by d²e modulo qr.
-/

set_option maxHeartbeats 800000 in
lemma qkb_comp_div_sq {Θ eps : ℝ} (hΘlo : 1 / 2 ≤ Θ) (hΘhi : Θ < 1)
    (hGRH : GoldbachQuasiRh.q7f Θ) (heps : 0 < eps) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q r e d h N₁ N₂ : ℕ,
      1 ≤ q → 1 ≤ r → 1 ≤ e → 1 ≤ d → 1 ≤ h →
      q.Coprime h → r.Coprime h → e.Coprime h → d.Coprime h →
      N₁ ≤ N₂ → h < q * (N₁ + 1) →
      |∑ m ∈ Ioc N₁ N₂,
        if r ∣ m ∧ d ^ 2 * e ∣ q * m - h ∧ m.Coprime h
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
        C * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps *
          ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps) := by
  obtain ⟨C₁, hC₁, hq9r⟩ := GoldbachQuasiRh.q9r hΘlo hΘhi hGRH heps
  refine ⟨2 * C₁ * (2 : ℝ) ^ eps, ?_, ?_⟩
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ eps := Real.one_le_rpow (by norm_num) heps.le
    nlinarith
  intro q r e d h N₁ N₂ hq hr he hd hh hqH hrH heH hdH hN hbound
  set E : ℕ := d ^ 2 * e
  have hd2_pos : 0 < d ^ 2 := pow_pos hd 2
  have hE_pos : 1 ≤ E := Nat.mul_pos hd2_pos he
  have hEH : E.Coprime h := (hdH.pow_left 2).mul_left heH
  by_cases hE_cop : E.Coprime (q * r)
  · set M : ℕ := q * r
    have hM_pos : 0 < M := Nat.mul_pos hq hr
    have : NeZero M := ⟨hM_pos.ne'⟩
    have : NeZero (e * h) := ⟨(Nat.mul_pos he hh).ne'⟩
    have hMH : M.Coprime h := hqH.mul_left hrH
    have hEu : IsUnit (E : ZMod M) := (ZMod.isUnit_iff_coprime E M).mpr hE_cop
    have hhu : IsUnit (h : ZMod M) := (ZMod.isUnit_iff_coprime h M).mpr hMH.symm
    let a : ZMod M := -(h : ZMod M) * (E : ZMod M)⁻¹
    have hinv : IsUnit ((E : ZMod M)⁻¹) :=
      isUnit_of_dvd_one ⟨(E : ZMod M), (ZMod.inv_mul_of_unit _ hEu).symm⟩
    have hau : IsUnit a := hhu.neg.mul hinv
    let L₁ : ℕ := (q * N₁ - h) / E
    let L₂ : ℕ := (q * N₂ - h) / E
    have hL12 : L₁ ≤ L₂ :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left q hN) h)
    let Sm : Finset ℕ := (Ioc N₁ N₂).filter (fun m => r ∣ m ∧ E ∣ q * m - h ∧ m.Coprime h)
    let Sn : Finset ℕ := (Ioc L₁ L₂).filter (fun n : ℕ => (n : ZMod M) = a ∧ n.Coprime h)
    have hcop_iff (m : ℕ) (hm : h ≤ q * m) :
        m.Coprime h ↔ (q * m - h).Coprime h := by
      rw [Nat.coprime_sub_self_left hm, Nat.coprime_mul_iff_left]
      exact ⟨fun h1 => ⟨hqH, h1⟩, fun h1 => h1.2⟩
    have hres (n : ℕ) : (n : ZMod M) = a ↔ M ∣ E * n + h := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, add_eq_zero_iff_eq_neg]
      constructor
      · intro hn
        rw [hn]
        dsimp [a]
        rw [mul_left_comm, ZMod.mul_inv_of_unit _ hEu, mul_one]
      · intro hn
        dsimp [a]
        rw [← hn, mul_assoc, mul_left_comm, ZMod.mul_inv_of_unit _ hEu, mul_one]
    have hbij : (∑ m ∈ Sm, (moebius ((q * m - h) / d ^ 2) : ℝ)) =
        ∑ n ∈ Sn, (moebius (e * n) : ℝ) := by
      refine Finset.sum_bij (fun m _ => (q * m - h) / E) ?_ ?_ ?_ ?_
      · intro m hm
        rcases mem_filter.mp hm with ⟨hmI, hrm, hEm, hmH⟩
        rcases mem_Ioc.mp hmI with ⟨hm1, hm2⟩
        have hqm : h < q * m := hbound.trans_le (Nat.mul_le_mul_left q hm1)
        have hEq : E * ((q * m - h) / E) = q * m - h := Nat.mul_div_cancel' hEm
        have hgt : L₁ < (q * m - h) / E := by
          apply (Nat.div_lt_iff_lt_mul hE_pos).mpr
          rw [Nat.mul_comm _ E, hEq]
          have hleft := Nat.mul_lt_mul_of_pos_left hm1 hq
          omega
        have hle : (q * m - h) / E ≤ L₂ :=
          Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left q hm2) h)
        have ha_eq : (((q * m - h) / E : ℕ) : ZMod M) = a := by
          rw [hres, hEq, Nat.sub_add_cancel hqm.le]
          exact Nat.mul_dvd_mul_left q hrm
        have hnH : ((q * m - h) / E).Coprime h :=
          Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hEm) ((hcop_iff m hqm.le).mp hmH)
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hle⟩, ha_eq, hnH⟩
      · intro m₁ h₁ m₂ h₂ heq
        have hE1 := (mem_filter.mp h₁).2.2.1
        have hE2 := (mem_filter.mp h₂).2.2.1
        have hqm1 : h < q * m₁ :=
          hbound.trans_le (Nat.mul_le_mul_left q (mem_Ioc.mp (mem_filter.mp h₁).1).1)
        have hqm2 : h < q * m₂ :=
          hbound.trans_le (Nat.mul_le_mul_left q (mem_Ioc.mp (mem_filter.mp h₂).1).1)
        have hdiff : q * m₁ - h = q * m₂ - h := by
          rw [← Nat.mul_div_cancel' hE1, ← Nat.mul_div_cancel' hE2, heq]
        exact Nat.eq_of_mul_eq_mul_left hq (by omega)
      · intro n hn
        rcases mem_filter.mp hn with ⟨hnI, hna, hnH⟩
        rcases mem_Ioc.mp hnI with ⟨hn1, hn2⟩
        have hlo : q * N₁ - h < E * n := by
          rw [Nat.mul_comm E n]
          exact (Nat.div_lt_iff_lt_mul hE_pos).mp hn1
        have hhi : E * n ≤ q * N₂ - h :=
          (Nat.mul_le_mul_left E hn2).trans (Nat.mul_div_le _ E)
        obtain ⟨k, hk⟩ := (hres n).mp hna
        let m := r * k
        have heq : E * n + h = q * m := hk.trans (Nat.mul_assoc q r k)
        have hsub : q * m - h = E * n := by omega
        have hmI : m ∈ Ioc N₁ N₂ := by
          rw [mem_Ioc]
          exact ⟨Nat.lt_of_mul_lt_mul_left (show q * N₁ < q * m by omega),
            Nat.le_of_mul_le_mul_left (show q * m ≤ q * N₂ by omega) hq⟩
        have hmH : m.Coprime h := by
          rw [hcop_iff m (by omega), hsub]
          exact hEH.mul_left hnH
        refine ⟨m, mem_filter.mpr ⟨hmI, dvd_mul_right r k, ⟨n, hsub⟩, hmH⟩, ?_⟩
        rw [hsub, Nat.mul_div_cancel_left n hE_pos]
      · intro m hm
        have hEm := (mem_filter.mp hm).2.2.1
        obtain ⟨n, hn⟩ := hEm
        rw [hn, Nat.mul_div_cancel_left n hE_pos]
        dsimp [E]
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd2_pos]
    have hfac : (∑ m ∈ Sm, (moebius ((q * m - h) / d ^ 2) : ℝ)) =
        (moebius e : ℝ) * ∑ n ∈ Sn, if n.Coprime e then (moebius n : ℝ) else 0 := by
      rw [hbij, Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      by_cases hne : n.Coprime e
      · rw [ite_eq_left hne, isMultiplicative_moebius.map_mul_of_coprime hne.symm]; push_cast; ring
      · rw [ite_eq_right hne, mul_zero]
        have hnsq : ¬ Squarefree (e * n) :=
          fun hs => hne (Nat.coprime_of_squarefree_mul hs).symm
        simp [moebius_eq_zero_of_not_squarefree hnsq]
    have hlhs_eq :
        (∑ m ∈ Ioc N₁ N₂, if r ∣ m ∧ E ∣ q * m - h ∧ m.Coprime h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) =
        (moebius e : ℝ) * ∑ n ∈ Sn, if n.Coprime e then (moebius n : ℝ) else 0 := by
      rw [← Finset.sum_filter]; exact hfac
    rw [hlhs_eq, abs_mul]
    have hμe : |(moebius e : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    refine (mul_le_of_le_one_left (abs_nonneg _) hμe).trans ?_
    by_cases hL_eq : L₁ = L₂
    · have hSn0 : Sn = ∅ := by dsimp [Sn]; rw [hL_eq, Finset.Ioc_self, Finset.filter_empty]
      rw [hSn0, sum_empty, abs_zero]; positivity
    · have hL2_pos : 1 ≤ L₂ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le L₁) (lt_of_le_of_ne hL12 hL_eq))
      have hchar_eq :
          ((∑ n ∈ Sn, if n.Coprime e then (moebius n : ℝ) else 0 : ℝ) : ℂ) =
          (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, χ a⁻¹ *
            ∑ n ∈ Ioc L₁ L₂, χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ) := by
        have htot_ne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM_pos).ne'
        have hk1 :
            ((∑ n ∈ Sn, if n.Coprime e then (moebius n : ℝ) else 0 : ℝ) : ℂ) =
            ∑ n ∈ Ioc L₁ L₂, (if a = (n : ZMod M) then (1 : ℂ) else 0) *
              (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ) := by
          rw [Complex.ofReal_sum, Finset.sum_filter]
          refine sum_congr rfl fun n _ => ?_
          by_cases hA : a = (n : ZMod M)
          · by_cases hC1 : n.Coprime e
            · by_cases hC2 : n.Coprime h
              · have h1 : (n : ZMod M) = a ∧ n.Coprime h := ⟨hA.symm, hC2⟩
                have h2 : n.Coprime (e * h) := Nat.coprime_mul_iff_right.mpr ⟨hC1, hC2⟩
                rw [ite_eq_left h1, ite_eq_left hC1, ite_eq_left hA, ite_eq_left h2]; simp
              · have h1 : ¬ ((n : ZMod M) = a ∧ n.Coprime h) := fun hc => hC2 hc.2
                have h2 : ¬ n.Coprime (e * h) := fun hc => hC2 (Nat.coprime_mul_iff_right.mp hc).2
                rw [ite_eq_right h1, ite_eq_left hA, ite_eq_right h2]; simp
            · have h2 : ¬ n.Coprime (e * h) := fun hc => hC1 (Nat.coprime_mul_iff_right.mp hc).1
              by_cases hC2 : n.Coprime h
              · have h1 : (n : ZMod M) = a ∧ n.Coprime h := ⟨hA.symm, hC2⟩
                rw [ite_eq_left h1, ite_eq_right hC1, ite_eq_left hA, ite_eq_right h2]; simp
              · have h1 : ¬ ((n : ZMod M) = a ∧ n.Coprime h) := fun hc => hC2 hc.2
                rw [ite_eq_right h1, ite_eq_left hA, ite_eq_right h2]; simp
          · have h1 : ¬ ((n : ZMod M) = a ∧ n.Coprime h) := fun hc => hA hc.1.symm
            rw [ite_eq_right h1, ite_eq_right hA]; simp
        rw [hk1]
        have hk2 : ∀ n ∈ Ioc L₁ L₂,
            (if a = (n : ZMod M) then (1 : ℂ) else 0) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ) =
            (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M,
              χ a⁻¹ * (χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ)) := fun n _ => by
          have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (n : ZMod M)
          have h1 : (if a = (n : ZMod M) then (1 : ℂ) else 0) =
              (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, χ a⁻¹ * χ (n : ZMod M) := by
            rw [horth]; split_ifs
            · rw [inv_mul_cancel₀ htot_ne]
            · simp
          rw [h1, mul_assoc, mul_assoc, Finset.sum_mul]; congr 1
          refine sum_congr rfl fun χ _ => by ring
        rw [sum_congr rfl hk2, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
      have hchar_bd : ∀ χ : DirichletCharacter ℂ M,
          ‖∑ n ∈ Ioc L₁ L₂, χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ)‖ ≤
          2 * C₁ * (2 : ℝ) ^ eps * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps *
            ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps) := by
        intro χ
        let term : ℕ → ℂ := fun n => χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ)
        have hAtX (X : ℕ) (hX1 : 1 ≤ X) (hXle : X ≤ q * N₂ + h) :
            ‖∑ n ∈ Icc 1 X, term n‖ ≤
            C₁ * (2 : ℝ) ^ eps * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps *
              ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps) := by
          have hz := hq9r M (e * h) X hX1 χ 0
          have hl : (∑ n ∈ Icc 1 X, χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) *
              ((moebius n : ℤ) : ℂ) * (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) = ∑ n ∈ Icc 1 X, term n :=
            sum_congr rfl fun n _ => by simp [term]
          rw [hl] at hz
          have hσ := GoldbachQuasiRh.q58 hΘlo hΘhi
          have hXpow : (X : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps) ≤ ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps) :=
            Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hXle) (by linarith [hσ.1])
          have hcoef : ((M : ℝ) * ((e * h : ℕ) : ℝ) * (2 + |(0 : ℝ)|)) ^ eps =
              (2 : ℝ) ^ eps * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps := by
            dsimp [M]; simp only [abs_zero, add_zero, Nat.cast_mul]
            rw [mul_comm _ (2 : ℝ), Real.mul_rpow (by norm_num) (by positivity)]
            ring_nf
          rw [hcoef, ← mul_assoc] at hz
          exact hz.trans (mul_le_mul_of_nonneg_left hXpow (by positivity))
        have hL2_le : L₂ ≤ q * N₂ + h := (Nat.div_le_self _ _).trans (by omega)
        by_cases hL10 : L₁ = 0
        · have hIeq : Ioc L₁ L₂ = Icc 1 L₂ := by ext n; simp only [mem_Ioc, mem_Icc, hL10]; omega
          rw [hIeq]
          have h1 := hAtX L₂ hL2_pos hL2_le
          have hnn : 0 ≤ C₁ * (2 : ℝ) ^ eps * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps *
              ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps) := by positivity
          linarith
        · have hL1_pos : 1 ≤ L₁ := Nat.pos_of_ne_zero hL10
          have hIeq : Ioc L₁ L₂ = Icc 1 L₂ \ Icc 1 L₁ := by ext n; simp only [mem_Ioc, mem_sdiff, mem_Icc]; omega
          have hsub : Icc 1 L₁ ⊆ Icc 1 L₂ := Finset.Icc_subset_Icc_right hL12
          have hdiff : (∑ n ∈ Ioc L₁ L₂, term n) = (∑ n ∈ Icc 1 L₂, term n) - ∑ n ∈ Icc 1 L₁, term n := by
            rw [hIeq, Finset.sum_sdiff_eq_sub hsub]
          rw [hdiff]
          have h1 := hAtX L₂ hL2_pos hL2_le
          have h2 := hAtX L₁ hL1_pos (hL12.trans hL2_le)
          exact (norm_sub_le _ _).trans (by linarith)
      have hcard_char : Fintype.card (DirichletCharacter ℂ M) = M.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
      have htot_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hchar_eq, norm_mul, norm_inv, Complex.norm_natCast,
        ← div_eq_inv_mul, div_le_iff₀ htot_pos]
      calc ‖∑ χ : DirichletCharacter ℂ M, χ a⁻¹ *
              ∑ n ∈ Ioc L₁ L₂, χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ)‖
          ≤ ∑ χ : DirichletCharacter ℂ M, ‖χ a⁻¹ *
              ∑ n ∈ Ioc L₁ L₂, χ (n : ZMod M) * (if n.Coprime (e * h) then (1 : ℂ) else 0) * ((moebius n : ℤ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ : DirichletCharacter ℂ M,
              (2 * C₁ * (2 : ℝ) ^ eps * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps *
                ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps)) := by
            refine sum_le_sum fun χ _ => ?_
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hchar_bd χ)
        _ = (2 * C₁ * (2 : ℝ) ^ eps * ((q : ℝ) * (r : ℝ) * (e : ℝ) * (h : ℝ)) ^ eps *
              ((q * N₂ + h : ℕ) : ℝ) ^ (GoldbachQuasiRh.q0a Θ + eps)) * (M.totient : ℝ) := by
            simp only [sum_const, card_univ, hcard_char, nsmul_eq_mul, mul_comm]
  · have hzero : (∑ m ∈ Ioc N₁ N₂, if r ∣ m ∧ E ∣ q * m - h ∧ m.Coprime h
        then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) = 0 := by
      refine sum_eq_zero fun m hm => ite_eq_right ?_
      rintro ⟨hrm, hEm, _⟩
      apply hE_cop; rw [Nat.coprime_iff_gcd_eq_one]
      have hg1 : Nat.gcd E (q * r) ∣ E := Nat.gcd_dvd_left E (q * r)
      have hg2 : Nat.gcd E (q * r) ∣ q * r := Nat.gcd_dvd_right E (q * r)
      have hgqm : Nat.gcd E (q * r) ∣ q * m := hg2.trans (Nat.mul_dvd_mul_left q hrm)
      have hqm : h < q * m := hbound.trans_le (Nat.mul_le_mul_left q (mem_Ioc.mp hm).1)
      have hgH : Nat.gcd E (q * r) ∣ h := by
        simpa only [Nat.sub_sub_self hqm.le] using Nat.dvd_sub hgqm (hg1.trans hEm)
      have hgcd : Nat.gcd E (q * r) ∣ Nat.gcd E h := Nat.dvd_gcd hg1 hgH
      rw [hEH.gcd_eq_one] at hgcd
      exact Nat.dvd_one.mp hgcd
    rw [hzero, abs_zero]; positivity

end CU
