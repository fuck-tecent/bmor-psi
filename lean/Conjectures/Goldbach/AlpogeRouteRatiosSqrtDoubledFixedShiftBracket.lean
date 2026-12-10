import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledFixedShiftBracket.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Weights
-- Uses ConcAnchorBudget.anchor_factor and decay_sum from the verified
-- ConcentratedAnchorFullBudget/Weights.lean (goldbach-proofs, 796e4ff2).
open Real Finset ConcAnchorBudget
private theorem prod_window {a b x y : ℝ} (ha : 0 ≤ a ∧ a ≤ 1 ∧ 1-x ≤ a)
    (hb : 0 ≤ b ∧ b ≤ 1 ∧ 1-y ≤ b) : 1-x-y ≤ a*b ∧ a*b ≤ 1 := by
  refine ⟨?_,(mul_le_mul ha.2.1 hb.2.1 hb.1 (by norm_num)).trans_eq (by norm_num)⟩
  nlinarith only [ha.2.2,hb.2.2,mul_nonneg (sub_nonneg.mpr ha.2.1) (sub_nonneg.mpr hb.2.1)]
set_option maxHeartbeats 700000 in
private theorem targetMassVariation : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    ∀ (N : ℕ), 4 ≤ N →
      ∀ η ξ : ℝ, 0 < η → η ≤ 1/16 → 0 < ξ → ξ ≤ 1/16 →
        |mass N η - mass N ξ| ≤ 64/(N : ℝ)) := by
  classical
  intro vm A mass N hN η ξ _ he _ hx
  let V := fun n:ℕ => sqrt (n:ℝ)*vm n
  let b := fun n:ℕ => (n:ℝ)^(-((5:ℝ)/2-1/16))
  have hdec (n:ℕ) : 0 ≤ decay n := rpow_nonneg (Nat.cast_nonneg _) _
  have hV (n:ℕ) : 0 ≤ V n := mul_nonneg (sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  have hvle (n:ℕ) (hn:n ≤ N) : V n ≤ 2*N := by
    have hh := log_le_rpow_div (Nat.cast_nonneg (α:=ℝ) n) (by norm_num : (0:ℝ) < 1/2)
    rw [←sqrt_eq_rpow] at hh
    have hv : vm n ≤ 2*sqrt (n:ℝ) := by linarith only [hh,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
    have hg := mul_le_mul_of_nonneg_left hv (sqrt_nonneg (n:ℝ))
    change sqrt (n:ℝ)*vm n ≤ 2*N
    nlinarith only [hg,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n), (by exact_mod_cast hn : (n:ℝ) ≤ N)]
  have hA (n:ℕ) (hn : 0 < n) (t:ℝ) (ht : t ≤ 1/16) :
      0 ≤ A t n ∧ A t n ≤ 1 ∧ 1-b n ≤ A t n := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := rpow_le_one_of_one_le_of_nonpos hn1 (show t-5/2 ≤ 0 by linarith)
    have h2 := rpow_le_rpow_of_exponent_le hn1 (show t-5/2 ≤ -(5/2-1/16) by linarith)
    simp only [A,if_neg hn.ne',b]
    exact ⟨sub_nonneg.mpr h1,sub_le_self _ (rpow_nonneg (Nat.cast_nonneg _) _),sub_le_sub_left h2 _⟩
  have half (n m:ℕ) (hn : 0 < n) (hm : m ≤ N) :
      (V n*b n)*V m ≤ 8*N*decay n := by
    have ha := anchor_factor (η:=1/16) hn le_rfl
    change V n*b n ≤ 4*decay n at ha
    have h := mul_le_mul ha (hvle m hm) (hV m) (by positivity [hdec n])
    linarith only [h]
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  dsimp only [mass]
  rw [←sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ range (N+1), (8/(N:ℝ))*(decay n+decay (N-n)) := by
      apply sum_le_sum
      intro n hn
      have hnN : n ≤ N := by simpa only [mem_range,Nat.lt_succ_iff] using hn
      let m := N-n
      have hmn : m ≤ N := Nat.sub_le _ _
      have hz : 0 ≤ (8/(N:ℝ))*(decay n+decay m) := by positivity [hdec n,hdec m]
      by_cases hc : N.Coprime n
      · simp only [if_pos hc]
        change |sqrt ((n:ℝ)*(m:ℝ))/(N:ℝ)^2*vm n*vm m*A η n*A η m -
          sqrt ((n:ℝ)*(m:ℝ))/(N:ℝ)^2*vm n*vm m*A ξ n*A ξ m| ≤ 8/(N:ℝ)*(decay n+decay m)
        by_cases hn0 : n=0
        · simpa only [hn0,Nat.cast_zero,zero_mul,sqrt_zero,zero_div,sub_self,abs_zero] using hz
        by_cases hm0 : m=0
        · simpa only [hm0,Nat.cast_zero,mul_zero,sqrt_zero,zero_div,zero_mul,sub_self,abs_zero] using hz
        have wn := prod_window (hA n (by omega) η he) (hA m (by omega) η he)
        have wx := prod_window (hA n (by omega) ξ hx) (hA m (by omega) ξ hx)
        have hw : |A η n*A η m-A ξ n*A ξ m| ≤ b n+b m := abs_le.mpr ⟨by linarith only [wn.1,wx.2],by linarith only [wx.1,wn.2]⟩
        rw [sqrt_mul (Nat.cast_nonneg n)]
        have eqn : sqrt (n:ℝ)*sqrt (m:ℝ)/(N:ℝ)^2*vm n*vm m = V n*V m/(N:ℝ)^2 := by dsimp only [V];ring
        rw [eqn]
        rw [show ∀ z t a c e : ℝ, z*t*a-z*c*e=z*(t*a-c*e) by intros;ring]
        rw [abs_mul,abs_of_nonneg (by positivity [hV n,hV m] : 0 ≤ V n*V m/(N:ℝ)^2)]
        have h := mul_le_mul_of_nonneg_left hw (mul_nonneg (hV n) (hV m))
        have hm := half n m (by omega) hmn
        have hn' := half m n (by omega) hnN
        have hmain : V n*V m*|A η n*A η m-A ξ n*A ξ m| ≤ 8*N*(decay n+decay m) := by linarith only [h,hm,hn']
        calc
          _ = (V n*V m*|A η n*A η m-A ξ n*A ξ m|)/(N:ℝ)^2 := by ring
          _ ≤ (8*N*(decay n+decay m))/(N:ℝ)^2 := div_le_div_of_nonneg_right hmain (sq_nonneg _)
          _ = _ := by field_simp <;> ring
      · simpa only [if_neg hc,sub_self,abs_zero] using hz
    _ = (8/(N:ℝ))*(2*∑ n ∈ range (N+1),decay n) := by
      rw [←mul_sum,sum_add_distrib]
      have hr := sum_range_reflect decay (N+1)
      simpa [Nat.add_sub_cancel,two_mul] using congrArg (fun z : ℝ => (8/(N:ℝ))*((∑ n ∈ range (N+1),decay n)+z)) hr
    _ ≤ 64/(N:ℝ) := by
      have hs := (decay_sum.1.sum_le_tsum (range (N+1)) (fun n _=>hdec n)).trans decay_sum.2
      calc
        _ ≤ (8/(N:ℝ))*(2*3) := by gcongr
        _ ≤ _ := by rw [div_mul_eq_mul_div];gcongr <;> norm_num
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledFixedShiftBracket : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))
    let coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0
    let F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    let spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re
    let remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
      let threshold := -(1/3 : ℝ)*(N : ℝ)/(N.totient : ℝ)
      (threshold ≤ remaining N (1/32) →
        ∃ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η ∧ η ≤ 1/16 ∧ threshold ≤ remaining N η) ∧
      ((∃ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η ∧ η ≤ 1/16 ∧ threshold ≤ remaining N η) →
        threshold-1/8388608 ≤ remaining N (1/32))) := by
  exact DoubledFixedShiftBracket.assemble targetMassVariation
