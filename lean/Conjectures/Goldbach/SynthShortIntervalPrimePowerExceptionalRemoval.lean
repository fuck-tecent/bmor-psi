import Mathlib

theorem Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval : (letI := Classical.propDecidable;
∀ (n : ℕ), 4 ≤ n → 2 ∣ n →
  let R_lam : ℝ :=
    ∑ a ∈ Finset.Icc 1 (n - 1),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a);
  let R_pri : ℝ :=
    ∑ p ∈ (Finset.Icc 2 (n - 2)).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p)),
      Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ);
  0 ≤ R_lam - R_pri ∧ R_lam - R_pri ≤ 4 * Real.sqrt (n : ℝ) * ((Real.log (n : ℝ)) ^ 3)) := by
  classical
  intro n hn _heven
  let S : Finset ℕ := Finset.Icc 1 (n - 1)
  set f : ℕ → ℝ := fun a =>
    ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) with hf
  let Q0 : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p))
      (fun p => Classical.propDecidable (Nat.Prime p ∧ Nat.Prime (n - p)))
      (Finset.Icc 2 (n - 2))
  let P : Finset ℕ := S.filter (fun a => Nat.Prime a ∧ Nat.Prime (n - a))
  have hPQ0 : P = Q0 := by
    apply Finset.ext
    intro a
    simp only [P, Q0, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha1, ha2⟩, hp, hnp⟩
      have h2a : 2 ≤ a := hp.two_le
      have h2na : 2 ≤ n - a := hnp.two_le
      have ha2' : a ≤ n - 2 := by omega
      exact ⟨⟨h2a, ha2'⟩, hp, hnp⟩
    · rintro ⟨⟨ha2, han2⟩, hp, hnp⟩
      have ha1 : 1 ≤ a := by omega
      have han1 : 1 ≤ n - a := by omega
      exact ⟨⟨ha1, by omega⟩, hp, hnp⟩
  let Qpred : ℕ → Prop := fun m => IsPrimePow m ∧ ¬ Nat.Prime m
  let Q : Finset ℕ := (Finset.Icc 1 n).filter Qpred
  let r := Nat.sqrt n
  let L := Nat.log 2 n
  have hr : 2 ≤ r := Nat.le_sqrt'.mpr (by omega)
  have hL : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  let B : Finset ℕ := Finset.Icc 2 r
  let K : Finset ℕ := Finset.Icc 2 L
  let Rep : Finset (ℕ × ℕ) :=
    (B ×ˢ K).filter (fun pk : ℕ × ℕ => Nat.Prime pk.1 ∧ pk.1 ^ pk.2 ≤ n)
  let V : Finset ℕ := Rep.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
  have hQV : Q ⊆ V := by
    intro m hm
    have hmQ := Finset.mem_filter.mp hm
    have hmIcc := Finset.mem_Icc.mp hmQ.1
    have hmq := hmQ.2
    rcases hmq.1 with ⟨p, k, hp, hk, hpk⟩
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst k
      have hpm1 : p = m := by simpa using hpk
      exact hmq.2 (hpm1 ▸ hpN)
    have hp2 : 2 ≤ p := hpN.two_le
    have hp2sq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
    have hpm : p ^ 2 ≤ m := by
      rw [← hpk]
      exact hp2sq
    have hpn : p ^ 2 ≤ n := hpm.trans hmIcc.2
    have hpr : p ≤ r := Nat.le_sqrt'.mpr hpn
    have h2k : (2 : ℕ) ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    have h2kn : (2 : ℕ) ^ k ≤ n := by
      have hmn : m ≤ n := hmIcc.2
      rw [← hpk] at hmn
      exact h2k.trans hmn
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) h2kn
    have hpairB : p ∈ B := Finset.mem_Icc.mpr ⟨hp2, hpr⟩
    have hpairK : k ∈ K := Finset.mem_Icc.mpr ⟨hk2, hkL⟩
    have hpairRep : (p, k) ∈ Rep := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hpairB, hpairK⟩, hpN, by
        rw [hpk]
        exact hmIcc.2⟩
    exact Finset.mem_image.mpr ⟨(p, k), hpairRep, hpk⟩
  have hBcard : B.card = r - 1 := by
    rw [Nat.card_Icc]
    omega
  have hKcard : K.card = L - 1 := by
    rw [Nat.card_Icc]
    omega
  have hQcard : Q.card ≤ (r - 1) * (L - 1) := by
    calc
      Q.card ≤ V.card := Finset.card_le_card hQV
      _ ≤ Rep.card := Finset.card_image_le
      _ ≤ (B ×ˢ K).card := Finset.card_filter_le _ _
      _ = B.card * K.card := Finset.card_product _ _
      _ = (r - 1) * (L - 1) := by rw [hBcard, hKcard]
  have hQcard_nat : Q.card ≤ r * (L - 1) :=
    hQcard.trans (Nat.mul_le_mul_right (L - 1) (Nat.sub_le r 1))
  have hr_real : (r : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq : r ^ 2 ≤ n := Nat.sqrt_le' n
    have hsqR : (r : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
    exact Real.le_sqrt_of_sq_le hsqR
  have hLreal : ((L - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hLpow : (2 : ℕ) ^ L ≤ n := Nat.pow_log_le_self 2 (x := n) (by omega)
    have hLpowR : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hLpow
    have hlog : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have hmono := Real.log_le_log (by positivity) hLpowR
      rwa [Real.log_pow] at hmono
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hhalf : (L : ℝ) / 2 ≤ (L : ℝ) * Real.log 2 := by nlinarith
    have hLle : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    have hsub : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.sub_le L 1
    linarith
  have hQbound : (Q.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hcast : (Q.card : ℝ) ≤ (r : ℝ) * ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast hQcard_nat
    calc
      (Q.card : ℝ) ≤ (r : ℝ) * ((L - 1 : ℕ) : ℝ) := hcast
      _ ≤ Real.sqrt (n : ℝ) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul hr_real hLreal (by positivity) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  let E1 := S.filter Qpred
  let E2 := S.filter (fun a => Qpred (n - a))
  let E := S.filter (fun a => Qpred a ∨ Qpred (n - a))
  have hEunion : E = E1 ∪ E2 := Finset.filter_or Qpred (fun a => Qpred (n - a)) S
  have hE1Q : E1 ⊆ Q := by
    intro a ha
    have h := Finset.mem_filter.mp ha
    have hS := Finset.mem_Icc.mp h.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hS.1, by omega⟩, h.2⟩
  let φ : ℕ → ℕ := fun a => n - a
  have hφS : ∀ a ∈ S, φ a ∈ S := by
    intro a ha
    have h := Finset.mem_Icc.mp ha
    simp only [φ]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hφinjE2 : Set.InjOn φ E2 := by
    intro a ha b hb hab
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
    have hai := Finset.mem_Icc.mp haS
    have hbi := Finset.mem_Icc.mp hbS
    simp only [φ] at hab
    omega
  have hE2image : E2.image φ = E1 := by
    ext b
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      have ha2 := Finset.mem_filter.mp ha
      have hbS : φ a ∈ S := hφS a ha2.1
      have hbq : Qpred (φ a) := ha2.2
      exact Finset.mem_filter.mpr ⟨hbS, hbq⟩
    · intro hb
      have hb2 := Finset.mem_filter.mp hb
      have hbS : b ∈ S := hb2.1
      have hbI := Finset.mem_Icc.mp hbS
      let a := φ b
      have haS : a ∈ S := hφS b hbS
      have hnb : n - a = b := by
        simp only [a, φ]
        omega
      have hqa : Qpred (n - a) := by
        rw [hnb]
        exact hb2.2
      have haE2 : a ∈ E2 := Finset.mem_filter.mpr ⟨haS, hqa⟩
      have haimg : φ a = b := by
        simp only [a, φ]
        omega
      exact Finset.mem_image.mpr ⟨a, haE2, haimg⟩
  have hE2card : E2.card = E1.card := by
    rw [← Finset.card_image_of_injOn hφinjE2, hE2image]
  have hEcard_nat : E.card ≤ 2 * Q.card := by
    rw [hEunion]
    calc
      (E1 ∪ E2).card ≤ E1.card + E2.card := Finset.card_union_le E1 E2
      _ = 2 * E1.card := by rw [hE2card]; ring
      _ ≤ 2 * Q.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hE1Q)
  have hEbound : (E.card : ℝ) ≤ 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hc : (E.card : ℝ) ≤ 2 * (Q.card : ℝ) := by exact_mod_cast hEcard_nat
    calc
      (E.card : ℝ) ≤ 2 * (Q.card : ℝ) := hc
      _ ≤ 2 * (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hQbound (by norm_num)
      _ = 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  have hΛnonneg : ∀ m : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt m :=
    fun m => ArithmeticFunction.vonMangoldt_nonneg (n := m)
  have hΛle : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) := by
    intro m hm1 hmn
    have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log (n := m)
    have hlog : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn)
    exact hle.trans hlog
  have hΛprime : ∀ p : ℕ, Nat.Prime p →
      ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
    fun p hp => ArithmeticFunction.vonMangoldt_apply_prime hp
  have hEsub : E ⊆ S \ P := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hq : Qpred a ∨ Qpred (n - a) := (Finset.mem_filter.mp ha).2
    apply Finset.mem_sdiff.mpr
    refine ⟨haS, ?_⟩
    intro hPmem
    have hpr : Nat.Prime a ∧ Nat.Prime (n - a) := (Finset.mem_filter.mp hPmem).2
    rcases hq with hqa | hqb
    · exact hqa.2 hpr.1
    · exact hqb.2 hpr.2
  have hfP : ∀ a ∈ P,
      f a = Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ) := by
    intro a ha
    have hp : Nat.Prime a ∧ Nat.Prime (n - a) := (Finset.mem_filter.mp ha).2
    have hfa : f a = ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) := by simp [hf]
    rw [hfa, hΛprime a hp.1, hΛprime (n - a) hp.2]
  let Rlam : ℝ := S.sum f
  let Rpri : ℝ := ∑ p ∈ Q0, Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
  have hRlam : Rlam = ∑ a ∈ S, f a := rfl
  have hRpriP : Rpri = ∑ a ∈ P, f a := by
    have hR : Rpri = ∑ p ∈ Q0, Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) := rfl
    rw [hR, ← hPQ0]
    exact Finset.sum_congr rfl fun a ha => (hfP a ha).symm
  have hPsub : P ⊆ S := Finset.filter_subset _ _
  have hsplit : ∑ a ∈ S, f a = ∑ a ∈ P, f a + ∑ a ∈ S \ P, f a := by
    have h := Finset.sum_sdiff hPsub (f := f)
    rw [add_comm] at h
    exact h.symm
  have hzero : ∀ a ∈ (S \ P) \ E, f a = 0 := by
    intro a ha
    have haSP : a ∈ S \ P := (Finset.mem_sdiff.mp ha).1
    have ha_notE : a ∉ E := (Finset.mem_sdiff.mp ha).2
    have haS : a ∈ S := (Finset.mem_sdiff.mp haSP).1
    have ha_notP : a ∉ P := (Finset.mem_sdiff.mp haSP).2
    have haIcc := Finset.mem_Icc.mp haS
    have ha1 : 1 ≤ a := haIcc.1
    have hb1 : 1 ≤ n - a := by omega
    have hfa : f a = ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) := by simp [hf]
    by_contra hfne
    rw [hfa] at hfne
    have hLa : ArithmeticFunction.vonMangoldt a ≠ 0 := by
      intro hz
      apply hfne
      rw [hz, zero_mul]
    have hLb : ArithmeticFunction.vonMangoldt (n - a) ≠ 0 := by
      intro hz
      apply hfne
      rw [hz, mul_zero]
    have hppa : IsPrimePow a := by
      by_contra h
      exact hLa (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    have hppb : IsPrimePow (n - a) := by
      by_contra h
      exact hLb (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    have hq : Qpred a ∨ Qpred (n - a) := by
      by_cases hpa : Nat.Prime a
      · by_cases hpb : Nat.Prime (n - a)
        · exact absurd (Finset.mem_filter.mpr ⟨haS, hpa, hpb⟩) ha_notP
        · exact Or.inr ⟨hppb, hpb⟩
      · exact Or.inl ⟨hppa, hpa⟩
    have haE : a ∈ E := Finset.mem_filter.mpr ⟨haS, hq⟩
    exact ha_notE haE
  have hrest : ∑ a ∈ (S \ P) \ E, f a = 0 := Finset.sum_eq_zero hzero
  have hsplit2 : ∑ a ∈ S \ P, f a = ∑ a ∈ E, f a + ∑ a ∈ (S \ P) \ E, f a := by
    have h := Finset.sum_sdiff hEsub (f := f)
    rw [add_comm] at h
    exact h.symm
  have hD : Rlam - Rpri = ∑ a ∈ E, f a := by
    rw [hRlam, hRpriP]
    have h1 : ∑ a ∈ S, f a - ∑ a ∈ P, f a = ∑ a ∈ S \ P, f a := by
      rw [hsplit]
      ring
    rw [h1, hsplit2, hrest, add_zero]
  have hDnonneg : 0 ≤ Rlam - Rpri := by
    rw [hD]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (hΛnonneg a) (hΛnonneg (n - a))
  have hFbound : ∀ a ∈ E, f a ≤ (Real.log (n : ℝ)) ^ 2 := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have haIcc := Finset.mem_Icc.mp haS
    have ha1 : 1 ≤ a := haIcc.1
    have hb1 : 1 ≤ n - a := by omega
    have hΛa0 : 0 ≤ ArithmeticFunction.vonMangoldt a := hΛnonneg a
    have hΛb0 : 0 ≤ ArithmeticFunction.vonMangoldt (n - a) := hΛnonneg (n - a)
    have hΛa : ArithmeticFunction.vonMangoldt a ≤ Real.log (n : ℝ) :=
      hΛle a ha1 (by omega)
    have hΛb : ArithmeticFunction.vonMangoldt (n - a) ≤ Real.log (n : ℝ) :=
      hΛle (n - a) hb1 (by omega)
    have hlogn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hfa : f a = ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) := by simp [hf]
    rw [hfa]
    have hprod1 : ArithmeticFunction.vonMangoldt a *
        ArithmeticFunction.vonMangoldt (n - a) ≤
        Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt (n - a) :=
      mul_le_mul_of_nonneg_right hΛa hΛb0
    have hprod2 : Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt (n - a) ≤
        Real.log (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hΛb hlogn
    have hsq : Real.log (n : ℝ) * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 2 := by ring
    rw [hsq] at hprod2
    exact hprod1.trans hprod2
  have hDupper : Rlam - Rpri ≤ 4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
    rw [hD]
    calc
      ∑ a ∈ E, f a ≤ ∑ a ∈ E, (Real.log (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum hFbound
      _ = (E.card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hEbound (sq_nonneg _)
      _ = 4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
  dsimp only [Rlam, Rpri, S, Q0] at hDnonneg hDupper
  exact ⟨hDnonneg, hDupper⟩
