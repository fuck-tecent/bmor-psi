import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Moment

/- Averaging translates reduces an interval sum to complete four-factor correlations. Coincident roots are counted separately. -/

namespace Fkm2014
open Finset

private lemma inc_char_size {p : ℕ} [Fact p.Prime] (x : ZMod p) : |qr p x| ≤ 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) x with h | h | h <;> simp [qr, h]

private lemma inc_sum_size (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (M : ℕ) :
    |∑ n ∈ range M, f n| ≤ M := by
  calc _ ≤ ∑ n ∈ range M, |f n| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _n ∈ range M, (1 : ℝ) := sum_le_sum fun i _ => hf i
       _ = _ := by simp

private lemma inc_shift_error (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (M k : ℕ) :
    |(∑ n ∈ range M, f n) - ∑ n ∈ range M, f (n + k)| ≤ 2 * (k : ℝ) := by
  have h1 := sum_range_add f k M
  have h2 := sum_range_add f M k
  rw [Nat.add_comm k M] at h1
  have he : (∑ n ∈ range M, f n) - ∑ n ∈ range M, f (n + k) =
      (∑ n ∈ range k, f n) - ∑ n ∈ range k, f (M + n) := by
    simp_rw [Nat.add_comm _ k] at *
    linarith
  rw [he]
  have h := abs_sub (∑ n ∈ range k, f n) (∑ n ∈ range k, f (M + n))
  linarith [inc_sum_size _ hf k, inc_sum_size (fun n => f (M + n)) (fun n => hf _) k]

private lemma inc_shift_average (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (M H : ℕ) :
    (H : ℝ) * |∑ n ∈ range M, f n| ≤
      |∑ n ∈ range M, ∑ k ∈ range H, f (n+k)| + 2 * (H : ℝ)^2 := by
  let T := ∑ n ∈ range M, f n
  let W := ∑ n ∈ range M, ∑ k ∈ range H, f (n+k)
  have he : (H : ℝ) * T - W = ∑ k ∈ range H, (T - ∑ n ∈ range M, f (n + k)) := by
    simp [W, sum_sub_distrib, sum_comm (s := range H) (t := range M)]
  have herr : |(H : ℝ) * T - W| ≤ 2*(H:ℝ)^2 := by
    rw [he]
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _k ∈ range H, 2 * (H : ℝ) := by
           apply sum_le_sum
           intro k hk
           exact (inc_shift_error _ hf M k).trans (by gcongr; exact (mem_range.mp hk).le)
         _ = _ := by simp; ring
  have htri := abs_sub_le ((H : ℝ)*T) W 0
  simp only [sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg H : 0 ≤ (H:ℝ))] at htri
  change (H:ℝ)*|T| ≤ |W| + 2*(H:ℝ)^2
  linarith

private lemma inc_range_to_field {p M : ℕ} [Fact p.Prime] (hM : M ≤ p) (G : ZMod p → ℝ) :
    (∑ n ∈ range M, G (n : ZMod p))^2 ≤ M * ∑ x : ZMod p, G x ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := range M) (f := fun n : ℕ => G (n : ZMod p))
  simp only [card_range] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  let s := (range M).image (fun n : ℕ => (n : ZMod p))
  have hi : Set.InjOn (fun n : ℕ => (n : ZMod p)) (range M : Set ℕ) := by
    intro n hn m hm h
    have h1 := (mem_range.mp hn).trans_le hM
    have h2 := (mem_range.mp hm).trans_le hM
    simpa only [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using congrArg ZMod.val h
  have hs : ∑ x ∈ s, G x ^ 2 = ∑ n ∈ range M, G (n : ZMod p) ^ 2 := sum_image hi
  exact hs.symm.le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

private lemma inc_from_moment {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (M : ℕ) (hm : M ≤ p)
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hmom : ∀ H : ℕ, H ≤ p →
      ∑ x : ZMod p, (∑ k ∈ range H, f (x + (k : ZMod p)))^2 ≤
        3*(p:ℝ)*H + 3 * Real.sqrt (p:ℝ)*(H:ℝ)^2) :
    |∑ n ∈ range M, f (n : ZMod p)| ≤ 7 * Real.sqrt (M : ℝ) * (p:ℝ)^(1/4:ℝ) := by
  let P := Real.sqrt (p : ℝ)
  let T := Real.sqrt (M : ℝ) * (p:ℝ)^(1/4:ℝ)
  have hP : 1 ≤ P := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
  have hPs : P^2 = (p:ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTs : T^2 = M * P := by
    simp only [T, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    dsimp only [P]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), Real.sqrt_eq_rpow]
    congr 2
    norm_num
  change _ ≤ 7*Real.sqrt (M:ℝ)*(p:ℝ)^(1/4:ℝ)
  rw [mul_assoc]
  change _ ≤ 7*T
  by_cases hs : (M:ℝ) ≤ P
  · have he : (M:ℝ)^2 ≤ T^2 := by rw [hTs, pow_two]; gcongr
    have hmT : (M:ℝ) ≤ T := le_of_sq_le_sq he hT
    exact (inc_sum_size _ (fun n => hf _) _).trans (by linarith)
  let H := ⌈P⌉₊
  have hPH : P ≤ (H : ℝ) := Nat.le_ceil P
  have hHP : (H : ℝ) ≤ 2*P := by have hh := Nat.ceil_lt_add_one (a := P) (by linarith : 0 ≤ P); dsimp only [H]; linarith
  have hHpos : 0 < (H : ℝ) := by linarith
  have hHp : H ≤ p := Nat.ceil_le.mpr (by nlinarith only [hP,hPs,sq_nonneg (P-1)])
  have hMP : P ≤ T := by
    apply le_of_sq_le_sq _ hT
    rw [hTs, pow_two]
    gcongr
    exact le_of_not_ge hs
  let G := fun x : ZMod p => ∑ k ∈ range H, f (x+(k:ZMod p))
  let W := ∑ n ∈ range M, G (n:ZMod p)
  have hW2 : W^2 ≤ (M:ℝ)*(3*(p:ℝ)*H+3*P*(H:ℝ)^2) :=
    (inc_range_to_field hm G).trans (mul_le_mul_of_nonneg_left (hmom H hHp) (Nat.cast_nonneg M))
  have hpH : (p:ℝ) * H ≤ P*(H:ℝ)^2 := by
    rw [← hPs, pow_two P, pow_two (H:ℝ), mul_assoc]
    gcongr
  have hwT : |W| ≤ 3*H*T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    calc W^2 ≤ _ := hW2
         _ ≤ (M:ℝ)*(6*P*(H:ℝ)^2) := by
           apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
           linarith
         _ ≤ (3*(H:ℝ)*T)^2 := by
           rw [mul_pow, mul_pow, hTs]
           nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (show 0 ≤ P by linarith)) (sq_nonneg (H:ℝ))]
  have hshift := inc_shift_average (fun n : ℕ => f (n : ZMod p)) (fun n => hf _) M H
  simp only [Nat.cast_add] at hshift
  change (H:ℝ) * _ ≤ |W| + 2*(H:ℝ)^2 at hshift
  apply le_of_mul_le_mul_left _ hHpos
  have hH2 : (H:ℝ) ≤ 2*T := hHP.trans (by gcongr)
  nlinarith only [hshift,hwT,mul_le_mul_of_nonneg_left hH2 hHpos.le]

private lemma inc_gram {p : ℕ} [Fact p.Prime] (a b : ZMod p) (hab : a ≠ b)
    (hfour : ∀ c d e t : ZMod p, c ≠ d → c ≠ e → c ≠ t →
      |∑ x : ZMod p, (qr p (x+c)*qr p (x+d))*(qr p (x+e)*qr p (x+t))| ≤ 3*Real.sqrt p)
    (J : Finset (ZMod p)) :
    ∑ x : ZMod p, (∑ t ∈ J, qr p (x+t+a)*qr p (x+t+b))^2 ≤
      3*(p:ℝ)*J.card + 3*Real.sqrt (p:ℝ)*(J.card:ℝ)^2 := by
  classical
  let f := fun x t : ZMod p => qr p (x+t+a)*qr p (x+t+b)
  let C := fun t u : ZMod p => ∑ x : ZMod p, f x t * f x u
  let P := Real.sqrt (p:ℝ)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hsz (x t : ZMod p) : |f x t| ≤ 1 := by
    dsimp [f]; rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (inc_char_size _) (inc_char_size _) (abs_nonneg _) zero_le_one
  have triv (t u : ZMod p) : C t u ≤ p := by
    apply (le_abs_self _).trans
    apply (abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _x : ZMod p, (1 : ℝ) := sum_le_sum (fun x _ => by
           rw [abs_mul]; simpa only [one_mul] using mul_le_mul (hsz x t) (hsz x u) (abs_nonneg _) zero_le_one)
         _ = _ := by simp [ZMod.card]
  have off (t u : ZMod p) (hn : u ≠ t) (hc : u ≠ t+a-b) : C t u ≤ 3*P := by
    have h1 : t+a ≠ t+b := fun h => hab (add_left_cancel h)
    have h2 : t+a ≠ u+a := fun h => hn (add_right_cancel h).symm
    have h3 : t+a ≠ u+b := by intro h; apply hc; linear_combination -h
    have h := (le_abs_self _).trans (hfour (t+a) (t+b) (u+a) (u+b) h1 h2 h3)
    simpa only [C, f, add_assoc] using h
  let R (v u : ZMod p) := if u=v then (p:ℝ) else 0
  have hentry (t u : ZMod p) : C t u ≤ R t u + R (t+a-b) u + 3*P := by
    dsimp only [R]
    by_cases h₁ : u=t
    · rw [ite_eq_left h₁]
      have hpos : 0 ≤ (if u=t+a-b then (p:ℝ) else 0) := by positivity
      linarith [triv t u]
    rw [ite_eq_right h₁]
    by_cases h₂ : u=t+a-b
    · rw [ite_eq_left h₂]; linarith [triv t u]
    rw [ite_eq_right h₂, zero_add, zero_add]
    exact off t u h₁ h₂
  have hR (v : ZMod p) : ∑ u ∈ J, R v u ≤ p := by
    dsimp only [R]
    by_cases hv : v ∈ J <;> simp [hv]
  have hr (t : ZMod p) : ∑ u ∈ J, C t u ≤ 2*(p:ℝ) + J.card*(3*P) := by
    apply (sum_le_sum (fun u (_ : u ∈ J) => hentry t u)).trans
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith [hR t, hR (t+a-b)]
  have he : ∑ x : ZMod p, (∑ t ∈ J, f x t)^2 = ∑ t ∈ J, ∑ u ∈ J, C t u := by
    simp only [pow_two, sum_mul_sum, C]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  change (∑ x : ZMod p, (∑ t ∈ J, f x t)^2) ≤ _
  rw [he]
  calc _ ≤ ∑ _t ∈ J, (2*(p:ℝ)+J.card*(3*P)) := sum_le_sum (fun t _ => hr t)
       _ = (J.card:ℝ)*(2*p+J.card*(3*P)) := by simp only [sum_const, nsmul_eq_mul]
       _ ≤ _ := by dsimp only [P]; nlinarith only [mul_nonneg (Nat.cast_nonneg J.card : 0 ≤ (J.card:ℝ)) (Nat.cast_nonneg p)]

private lemma inc_main_of_four {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hfour : ∀ c d e t : ZMod p, c ≠ d → c ≠ e → c ≠ t →
      |∑ x : ZMod p, (qr p (x+c)*qr p (x+d))*(qr p (x+e)*qr p (x+t))| ≤ 3*Real.sqrt p)
    (a b : ZMod p) (hab : a ≠ b) (A M : ℕ) (hM : M ≤ p) :
    ‖∑ n ∈ Ioc A (A+M), ((qr p ((n : ZMod p)+a)*qr p ((n : ZMod p)+b) : ℝ):ℂ)‖ ≤
      7*Real.sqrt (M:ℝ)*(p:ℝ)^(1/4:ℝ) := by
  classical
  let c := ((A+1:ℕ):ZMod p)+a
  let d := ((A+1:ℕ):ZMod p)+b
  let f (x : ZMod p) := qr p (x+c)*qr p (x+d)
  have hcd : c ≠ d := fun e => hab (add_left_cancel e)
  have hf (x : ZMod p) : |f x| ≤ 1 := by
    dsimp only [f]; rw [abs_mul]; simpa only [one_mul] using mul_le_mul (inc_char_size _) (inc_char_size _) (abs_nonneg _) zero_le_one
  have h := inc_from_moment hp3 M hM f hf (fun H hH => by
    let J := (range H).image (fun i : ℕ => (i:ZMod p))
    have hinj : Set.InjOn (fun i : ℕ => (i:ZMod p)) (range H : Set ℕ) := by
      intro i hi j hj he
      have h1 := (mem_range.mp hi).trans_le hH
      have h2 := (mem_range.mp hj).trans_le hH
      simpa only [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] using congrArg ZMod.val he
    have e (x : ZMod p) : ∑ t ∈ J, f (x+t) = ∑ i ∈ range H, f (x+(i:ZMod p)) := sum_image hinj
    have hc : J.card = H := (card_image_of_injOn hinj).trans (card_range H)
    have hh := inc_gram c d hcd hfour J
    change (∑ x : ZMod p, (∑ t ∈ J, f (x+t))^2) ≤ _ at hh
    simpa only [e, hc] using hh)
  have he : ∑ n ∈ range M, f (n:ZMod p) =
      ∑ n ∈ Ioc A (A+M), qr p ((n:ZMod p)+a)*qr p ((n:ZMod p)+b) := by
    apply sum_nbij (fun n => n+(A+1))
    · intro i hi; simp only [mem_range] at hi; rw [mem_Ioc]; omega
    · intro i hi j hj he; exact Nat.add_right_cancel he
    · intro n hn; have hh := mem_Ioc.mp hn; exact ⟨n-(A+1), mem_range.mpr (by omega), by change n-(A+1)+(A+1)=n; omega⟩
    · intro i hi; simp [f,c,d,add_assoc]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, ← he]
  exact h

lemma qrIncomplete {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a b : ZMod p)
    (hab : a ≠ b) (A M : ℕ) (hM : M ≤ p) :
    ‖∑ n ∈ Ioc A (A+M), ((qr p ((n : ZMod p)+a)*qr p ((n : ZMod p)+b) : ℝ):ℂ)‖ ≤
      7*Real.sqrt (M:ℝ)*(p:ℝ)^(1/4:ℝ) := by
  apply inc_main_of_four hp3 _ a b hab A M hM
  intro c d e t hcd hce hct
  let w : Fin 4 → ZMod p := ![c,d,e,t]
  have hi : ∀ j : Fin 4, j ≠ 0 → w j ≠ w 0 := by
    intro j hj
    fin_cases j <;> simp_all [w, ne_comm]
  have h := qrCorrelation_singleton_sharp hp3 w 0 hi
  norm_num [Fin.prod_univ_four, w, mul_assoc] at h ⊢
  exact h

end Fkm2014
