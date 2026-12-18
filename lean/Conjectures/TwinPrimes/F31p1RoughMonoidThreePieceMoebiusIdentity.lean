import Mathlib

theorem Conjectures.TwinPrimes.F31p1RoughMonoidThreePieceMoebiusIdentity : (∀ (isRough : ℕ → Bool) (degFn : ℕ → ℕ) (yA kCut n : ℕ),
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → isRough (a * b) = (isRough a && isRough b)) →
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → degFn (a * b) = degFn a + degFn b) →
    1 ≤ n → yA < degFn n →
    let muR : ℕ → ℤ := fun d => if isRough d then (ArithmeticFunction.moebius d : ℤ) else 0;
    let indR : ℕ → ℤ := fun d => if isRough d then 1 else 0;
    let muRLe : ℕ → ℤ := fun d => if degFn d ≤ yA then muR d else 0;
    let muRGt : ℕ → ℤ := fun d => if yA < degFn d then muR d else 0;
    let piece1 : ℤ := -(Nat.divisorsAntidiagonal n).sum (fun p => (Nat.divisorsAntidiagonal p.1).sum (fun q => muRLe q.1 * muRLe q.2 * indR p.2));
    let piece2Low : ℤ := (Nat.divisorsAntidiagonal n).sum (fun p => (Nat.divisorsAntidiagonal p.1).sum (fun q => let kx : ℕ := if degFn q.1 ≤ degFn n / 2 then degFn q.1 else degFn n - degFn q.1; if kx ≤ kCut then muRGt q.1 * muRGt q.2 * indR p.2 else 0));
    let piece2High : ℤ := (Nat.divisorsAntidiagonal n).sum (fun p => (Nat.divisorsAntidiagonal p.1).sum (fun q => let kx : ℕ := if degFn q.1 ≤ degFn n / 2 then degFn q.1 else degFn n - degFn q.1; if kCut < kx then muRGt q.1 * muRGt q.2 * indR p.2 else 0));
    (muR n = piece1 + piece2Low + piece2High) ∧
    (∀ p ∈ Nat.divisorsAntidiagonal n, ∀ q ∈ Nat.divisorsAntidiagonal p.1,
      yA < degFn q.1 → yA < degFn q.2 →
      let kx : ℕ := if degFn q.1 ≤ degFn n / 2 then degFn q.1 else degFn n - degFn q.1;
      yA < kx ∧ kx ≤ degFn n / 2)) := by
  intro isRough degFn yA kCut n hRough hDeg hn hyA muR indR muRLe muRGt piece1 piece2Low piece2High
  have hn0 : n ≠ 0 := by omega
  constructor
  · cases hr1 : isRough 1
    · have hfalse : ∀ d : ℕ, 1 ≤ d → isRough d = false := by
        intro d hd
        have h1 := hRough d 1 hd le_rfl
        simpa [hr1] using h1
      have hmuRn : muR n = 0 := by simp [muR, hfalse n hn]
      have hIndZero : ∀ p ∈ Nat.divisorsAntidiagonal n, indR p.2 = 0 := by
        intro p hp
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp2 : 1 ≤ p.2 := by
          by_contra h
          have : p.2 = 0 := by omega
          rw [this, mul_zero] at hmul
          exact hn0 hmul.symm
        simp [indR, hfalse p.2 hp2]
      have hp1 : piece1 = 0 := by
        have hs : (Nat.divisorsAntidiagonal n).sum (fun p =>
            (Nat.divisorsAntidiagonal p.1).sum (fun q => muRLe q.1 * muRLe q.2 * indR p.2)) = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          apply Finset.sum_eq_zero
          intro q _
          simp [hIndZero p hp]
        simp [piece1, hs]
      have hp2L : piece2Low = 0 := by
        dsimp only [piece2Low]
        apply Finset.sum_eq_zero
        intro p hp
        apply Finset.sum_eq_zero
        intro q _
        simp [hIndZero p hp]
      have hp2H : piece2High = 0 := by
        dsimp only [piece2High]
        apply Finset.sum_eq_zero
        intro p hp
        apply Finset.sum_eq_zero
        intro q _
        simp [hIndZero p hp]
      rw [hmuRn, hp1, hp2L, hp2H]
      ring
    · let M_R : ArithmeticFunction ℤ :=
        { toFun := fun d => if d = 0 then 0 else muR d
          map_zero' := rfl }
      let I_R : ArithmeticFunction ℤ :=
        { toFun := fun d => if d = 0 then 0 else indR d
          map_zero' := rfl }
      let M_Le : ArithmeticFunction ℤ :=
        { toFun := fun d => if d = 0 then 0 else muRLe d
          map_zero' := rfl }
      let M_Gt : ArithmeticFunction ℤ :=
        { toFun := fun d => if d = 0 then 0 else muRGt d
          map_zero' := rfl }
      have hSplit : M_R = M_Le + M_Gt := by
        ext d
        rw [add_apply]
        by_cases hd : d = 0
        · simp [M_R, M_Le, M_Gt, hd]
        · by_cases hle : degFn d ≤ yA
          · have hnot : ¬ yA < degFn d := by omega
            simp [M_R, M_Le, M_Gt, muRLe, muRGt, hd, hle, hnot]
          · have hgt : yA < degFn d := by omega
            simp [M_R, M_Le, M_Gt, muRLe, muRGt, hd, hle, hgt]
      have hInv : M_R * I_R = 1 := by
        ext m
        by_cases hm0 : m = 0
        · simp [hm0]
        · rw [ArithmeticFunction.mul_apply]
          cases hrm : isRough m
          · have hm1 : m ≠ 1 := by
              intro h1
              rw [h1, hr1] at hrm
              exact Bool.noConfusion hrm
            rw [ArithmeticFunction.one_apply_ne hm1]
            apply Finset.sum_eq_zero
            intro p hp
            have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
            have hp1 : 1 ≤ p.1 := by
              by_contra h
              have : p.1 = 0 := by omega
              rw [this, zero_mul] at hmul
              exact hm0 hmul.symm
            have hp2 : 1 ≤ p.2 := by
              by_contra h
              have : p.2 = 0 := by omega
              rw [this, mul_zero] at hmul
              exact hm0 hmul.symm
            have hprod := hRough p.1 p.2 hp1 hp2
            rw [hmul, hrm] at hprod
            cases h1 : isRough p.1 <;> cases h2 : isRough p.2 <;>
              simp [M_R, I_R, muR, indR, h1, h2] at hprod ⊢
          · have hsum : (Nat.divisorsAntidiagonal m).sum (fun p => M_R p.1 * I_R p.2) =
                (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m := by
              rw [ArithmeticFunction.mul_apply]
              apply Finset.sum_congr rfl
              intro p hp
              have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
              have hp1 : 1 ≤ p.1 := by
                by_contra h
                have : p.1 = 0 := by omega
                rw [this, zero_mul] at hmul
                exact hm0 hmul.symm
              have hp2 : 1 ≤ p.2 := by
                by_contra h
                have : p.2 = 0 := by omega
                rw [this, mul_zero] at hmul
                exact hm0 hmul.symm
              have hp1ne : p.1 ≠ 0 := by omega
              have hp2ne : p.2 ≠ 0 := by omega
              have hprod := hRough p.1 p.2 hp1 hp2
              rw [hmul, hrm] at hprod
              have hrp1 : isRough p.1 = true := by
                cases h1 : isRough p.1 <;> simp [h1] at hprod ⊢
              have hrp2 : isRough p.2 = true := by
                cases h2 : isRough p.2 <;> simp [hrp1, h2] at hprod ⊢
              simp [M_R, I_R, muR, indR, hp1ne, hp2ne, hrp1, hrp2, ArithmeticFunction.zeta_apply]
            rw [hsum, ArithmeticFunction.moebius_mul_coe_zeta]
      have hAlg : -(M_Le * M_Le * I_R) + M_Gt * M_Gt * I_R = M_Gt - M_Le := by
        calc
          -(M_Le * M_Le * I_R) + M_Gt * M_Gt * I_R
              = (M_Gt - M_Le) * ((M_Le + M_Gt) * I_R) := by ring
          _ = (M_Gt - M_Le) * (M_R * I_R) := by rw [← hSplit]
          _ = (M_Gt - M_Le) * 1 := by rw [hInv]
          _ = M_Gt - M_Le := mul_one _
      have hConv : ∀ (F G : ArithmeticFunction ℤ) (f g : ℕ → ℤ),
          (∀ d : ℕ, d ≠ 0 → F d = f d) → (∀ d : ℕ, d ≠ 0 → G d = g d) →
          (F * G * I_R) n = (Nat.divisorsAntidiagonal n).sum (fun p =>
            (Nat.divisorsAntidiagonal p.1).sum (fun q => f q.1 * g q.2 * indR p.2)) := by
        intro F G f g hF hG
        rw [ArithmeticFunction.mul_apply]
        apply Finset.sum_congr rfl
        intro p hp
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp1ne : p.1 ≠ 0 := by
          intro h
          rw [h, zero_mul] at hmul
          exact hn0 hmul.symm
        have hp2ne : p.2 ≠ 0 := by
          intro h
          rw [h, mul_zero] at hmul
          exact hn0 hmul.symm
        rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q hq
        have hqmul := (Nat.mem_divisorsAntidiagonal.mp hq).1
        have hq1ne : q.1 ≠ 0 := by
          intro h
          rw [h, zero_mul] at hqmul
          exact hp1ne hqmul.symm
        have hq2ne : q.2 ≠ 0 := by
          intro h
          rw [h, mul_zero] at hqmul
          exact hp1ne hqmul.symm
        rw [hF q.1 hq1ne, hG q.2 hq2ne]
        simp [I_R, hp2ne]
      have hP1 : piece1 = -((M_Le * M_Le * I_R) n) := by
        dsimp only [piece1]
        rw [hConv M_Le M_Le muRLe muRLe (fun d hd => by simp [M_Le, hd]) (fun d hd => by simp [M_Le, hd])]
      have hP2 : piece2Low + piece2High = (M_Gt * M_Gt * I_R) n := by
        dsimp only [piece2Low, piece2High]
        rw [hConv M_Gt M_Gt muRGt muRGt (fun d hd => by simp [M_Gt, hd]) (fun d hd => by simp [M_Gt, hd])]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> omega
      have hEval := congrArg (fun F : ArithmeticFunction ℤ => F n) hAlg
      have hRHS : (M_Gt - M_Le) n = muR n := by
        change M_Gt n - M_Le n = muR n
        have hnotle : ¬ degFn n ≤ yA := by omega
        simp [M_Gt, M_Le, muRGt, muRLe, hn0, hyA, hnotle]
      have hLHS : (-(M_Le * M_Le * I_R) + M_Gt * M_Gt * I_R) n =
          -((M_Le * M_Le * I_R) n) + (M_Gt * M_Gt * I_R) n := rfl
      rw [hLHS, hRHS, ← hP1, ← hP2] at hEval
      linarith
  · intro p hp q hq hq1 hq2
    have hpmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1 : 1 ≤ p.1 := by
      by_contra h
      have : p.1 = 0 := by omega
      rw [this, zero_mul] at hpmul
      exact hn0 hpmul.symm
    have hp2 : 1 ≤ p.2 := by
      by_contra h
      have : p.2 = 0 := by omega
      rw [this, mul_zero] at hpmul
      exact hn0 hpmul.symm
    have hqmul := (Nat.mem_divisorsAntidiagonal.mp hq).1
    have hq1_pos : 1 ≤ q.1 := by
      by_contra h
      have : q.1 = 0 := by omega
      rw [this, zero_mul] at hqmul
      omega
    have hq2_pos : 1 ≤ q.2 := by
      by_contra h
      have : q.2 = 0 := by omega
      rw [this, mul_zero] at hqmul
      omega
    have hd1 : degFn n = degFn p.1 + degFn p.2 := by
      rw [← hpmul]
      exact hDeg p.1 p.2 hp1 hp2
    have hd2 : degFn p.1 = degFn q.1 + degFn q.2 := by
      rw [← hqmul]
      exact hDeg q.1 q.2 hq1_pos hq2_pos
    split_ifs <;> omega
