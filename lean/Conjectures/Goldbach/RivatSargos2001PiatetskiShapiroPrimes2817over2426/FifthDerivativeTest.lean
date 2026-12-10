import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthExtension

/-! # A fifth derivative test via three van der Corput differences

We keep the interval and the shift cutoffs explicit. Integer translates
preserve the sign and size information needed for the discrete second
derivative test at the leaves of the differencing argument.
-/

namespace RivatSargos2001

open Finset Set
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (eK eK_norm eK_neg backwardDifferences interval_van_der_corput interval_eK_correlation vdC_second_derivative)

noncomputable section

private theorem differences_hasDerivAt (hs : List ℝ) (hpos : ∀ h ∈ hs, 0 < h)
    (f g : ℝ → ℝ) (x : ℝ) (hd : ∀ t ∈ Set.Icc x (x + hs.sum), HasDerivAt f (g t) t) :
    HasDerivAt (backwardDifferences hs f) (backwardDifferences hs g x) x := by
  induction hs generalizing x with
  | nil => exact hd x (by simp)
  | cons h hs ih =>
    have hh := hpos h (by simp)
    have hhs : ∀ s ∈ hs, 0 < s := fun s hs' => hpos s (List.mem_cons_of_mem _ hs')
    have h0 := ih hhs x (fun t ht => hd t ⟨ht.1, by simp only [List.sum_cons]; linarith only [hh, ht.2]⟩)
    have h1 := ih hhs (x+h) (fun t ht => hd t
      ⟨by linarith only [hh, ht.1], by simp only [List.sum_cons]; linarith only [ht.2]⟩)
    have h2 := h1.comp x ((hasDerivAt_id x).add_const h)
    simpa only [backwardDifferences, Function.comp_def, id_eq, mul_one, Pi.sub_def] using h0.sub h2

/-- For arbitrary positive, unequal steps, the complete finite difference
is the product of the steps times a derivative at a point in their span. -/
theorem differences_mean_value (hs : List ℝ) (hpos : ∀ h ∈ hs, 0 < h)
    (f : ℕ → ℝ → ℝ) (x : ℝ)
    (hd : ∀ j < hs.length, ∀ t ∈ Set.Icc x (x + hs.sum), HasDerivAt (f j) (f (j+1) t) t) :
    ∃ y ∈ Set.Icc x (x + hs.sum), backwardDifferences hs (f 0) x =
      (-1 : ℝ)^hs.length * hs.prod * f hs.length y := by
  induction hs generalizing x f with
  | nil => exact ⟨x, by simp, by simp [backwardDifferences]⟩
  | cons h hs ih =>
    have hh := hpos h (by simp)
    have hhs : ∀ s ∈ hs, 0 < s := fun s hs' => hpos s (List.mem_cons_of_mem _ hs')
    have dg (t : ℝ) (ht : t ∈ Set.Icc x (x+h)) :
        HasDerivAt (backwardDifferences hs (f 0)) (backwardDifferences hs (f 1) t) t := by
      apply differences_hasDerivAt hs hhs
      intro z hz
      exact hd 0 (by simp) z
        ⟨le_trans ht.1 hz.1, by simp only [List.sum_cons]; linarith only [ht.2, hz.2]⟩
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (backwardDifferences hs (f 0))
      (backwardDifferences hs (f 1)) (show x < x+h by linarith)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => dg t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨y, hy, hval⟩ := ih hhs (fun j => f (j+1)) c (by
      intro j hj t ht
      exact hd (j+1) (by simp; omega) t
        ⟨by linarith only [hc.1, ht.1], by simp only [List.sum_cons]; linarith only [hc.2, ht.2]⟩)
    refine ⟨y, ⟨by linarith only [hc.1, hy.1], by simp only [List.sum_cons]; linarith only [hc.2, hy.2]⟩, ?_⟩
    rw [show x+h-x=h by ring, eq_div_iff hh.ne'] at he
    simp only [backwardDifferences, List.length_cons, List.prod_cons, pow_succ]
    change backwardDifferences hs (f 1) c = _ at hval
    rw [hval] at he
    linear_combination he

private theorem nat_interval_translate (F : ℝ → ℝ) (p q : ℤ) (hpq : p ≤ q) :
    (∑ n ∈ Finset.Icc p q, eK (F (n : ℝ))) =
      ∑ n ∈ Finset.Ioc 0 (q-p+1).toNat, eK (F ((p : ℝ)-1+(n : ℝ))) := by
  apply sum_bij (fun n _ => (n-p+1).toNat)
  · intro n hn
    have hh := Finset.mem_Icc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn m hm he
    have h1 := Finset.mem_Icc.mp hn
    have h2 := Finset.mem_Icc.mp hm
    omega
  · intro n hn
    have hh := Finset.mem_Ioc.mp hn
    refine ⟨p-1+(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have hh := Finset.mem_Icc.mp hn
    have hZ : ((n-p+1).toNat : ℤ) = n-p+1 := Int.toNat_of_nonneg (by omega)
    have hR : ((n-p+1).toNat : ℝ) = (n : ℝ)-p+1 := by exact_mod_cast hZ
    rw [hR]
    congr 2
    ring

theorem fifth_derivative_leaf {p q a b c : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (f : ℕ → ℝ → ℝ) {lam A U : ℝ} (hlam : 0 < lam) (hA : 1 ≤ A)
    (hsize : ((Finset.Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < 5, ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ)+1), HasDerivAt (f j) (f (j+1) t) t)
    (h5 : ∀ t ∈ Set.Icc (p : ℝ) ((q : ℝ)+1), lam ≤ f 5 t ∧ f 5 t ≤ A*lam) :
    ‖∑ n ∈ Finset.Icc p (q-(a+b+c)), eK (backwardDifferences [↑a,↑b,↑c] (f 0) n)‖ ≤
      8 * (A*U*Real.sqrt (lam*((a:ℝ)*b*c)) + 1/Real.sqrt (lam*((a:ℝ)*b*c))) := by
  have hU : 0 ≤ U := (Nat.cast_nonneg _).trans hsize
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  let P : ℝ := (a:ℝ)*b*c
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 hb1) hc1
  have hlamP : 0 < lam*P := mul_pos hlam (zero_lt_one.trans_le hP)
  let Q := q-(a+b+c)
  by_cases hQ : p ≤ Q
  · let T := (Q-p+1).toNat
    have hTz : (T : ℤ) = Q-p+1 := Int.toNat_of_nonneg (by omega)
    have hTr : (T : ℝ) = (Q:ℝ)-p+1 := by exact_mod_cast hTz
    have hQr : (Q : ℝ) = (q:ℝ)-(a+b+c) := by dsimp [Q]; push_cast; rfl
    have hTU : (T:ℝ) ≤ U := by
      apply le_trans _ hsize
      apply Nat.cast_le.mpr
      simp only [Int.card_Icc]
      dsimp [T, Q]
      omega
    let F := backwardDifferences [(a:ℝ),b,c] (f 0)
    let G := fun n : ℕ => -F ((p:ℝ)-1+n)
    have hh n (hn0 : 0 < n) (hnT : n < T) :
        lam * P ≤ (G (n+1+1)-G (n+1))-(G (n+1)-G n) ∧
        (G (n+1+1)-G (n+1))-(G (n+1)-G n) ≤ A*(lam*P) := by
      let x := (p:ℝ)-1+n
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
      have hn2 : (n:ℝ)+1 ≤ T := by exact_mod_cast hnT
      have hstep : ∀ y ∈ [1,1,(a:ℝ),b,c], 0 < y := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> linarith
      have hdom : Set.Icc x (x + [1,1,(a:ℝ),b,c].sum) ⊆ Set.Icc (p:ℝ) ((q:ℝ)+1) := by
        intro y hy
        simp only [List.sum_cons, List.sum_nil, add_zero] at hy
        dsimp [x] at hy
        exact ⟨by linarith only [hy.1, hn1], by linarith only [hy.2, hn2, hTr, hQr]⟩
      obtain ⟨y, hy, he⟩ := differences_mean_value [1,1,(a:ℝ),b,c] hstep f x
        (fun j hj z hz => hd j hj z (hdom hz))
      have hval : (G (n+1+1)-G (n+1))-(G (n+1)-G n) = P*f 5 y := by
        change F x - F (x+1) - (F (x+1)-F (x+1+1)) =
          (-1:ℝ)^5 * (1*(1*((a:ℝ)*(b*(c*1))))) * f 5 y at he
        simp only [G, Nat.cast_add, Nat.cast_one]
        rw [show (p:ℝ)-1+(n+1+1) = x+1+1 by dsimp [x]; ring,
          show (p:ℝ)-1+(n+1) = x+1 by dsimp [x]; ring]
        dsimp only [P]
        change (-F (x+1+1) - -F (x+1)) - (-F (x+1) - -F x) = _
        linear_combination -he
      obtain ⟨hl,hu⟩ := h5 y (hdom hy)
      rw [hval]
      constructor
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (zero_le_one.trans hP)
      · calc
          P * f 5 y ≤ P * (A * lam) := mul_le_mul_of_nonneg_left hu (zero_le_one.trans hP)
          _ = _ := by ring
    have hsum := vdC_second_derivative (f := G) (a := 0) (b := T)
      (Nat.zero_le T) hlamP hA (fun n hn ht => (hh n hn ht).1) (fun n hn ht => (hh n hn ht).2)
    change ‖∑ n ∈ Finset.Icc p Q, eK (F n)‖ ≤ _
    rw [nat_interval_translate F p Q hQ, ← Complex.norm_conj, map_sum]
    simp only [← eK_neg]
    apply hsum.trans
    simp only [Nat.cast_zero, sub_zero]
    gcongr
  · rw [Finset.Icc_eq_empty_of_lt (show q-(a+b+c) < p from lt_of_not_ge hQ), sum_empty, norm_zero]
    positivity

/-- One level of interval differencing, exposed separately so that the
three levels may use different shift cutoffs. -/
private theorem one_vdc_step (f : ℝ → ℝ) (p q : ℤ) (L : ℕ) {U e : ℝ}
    (hL : 1 ≤ L) (hU : 0 < U) (hLU : (L:ℝ) ≤ U)
    (hsize : ((Finset.Icc p q).card : ℝ) ≤ U) (he : 0 ≤ e)
    (hLin : 1/(L:ℝ) ≤ e^2)
    (hcor : ∀ h : ℤ, 1 ≤ h → h < L → ‖∑ n ∈ Finset.Icc p (q-h),
      eK (f n - f ((n:ℝ)+h))‖ ≤ 4 * U * e^2) :
    ‖∑ n ∈ Finset.Icc p q, eK (f n)‖ ≤ 4 * U * e := by
  classical
  by_cases hpq : p ≤ q
  · let z (n : ℤ) := if n ∈ Finset.Icc p q then eK (f n) else 0
    have hsum : (∑ n ∈ Finset.Icc p q, z n) = ∑ n ∈ Finset.Icc p q, eK (f n) :=
      sum_congr rfl fun n hn => by simp only [z, ite_eq_left hn]
    have hsq := interval_van_der_corput z p q hpq L hL (4*U*e^2) (by positivity)
      (fun n hn => by simp only [z, ite_eq_right hn]) (fun n hn => by simp only [z, ite_eq_left hn, eK_norm, le_refl])
      (fun h h1 h2 => by
        dsimp only [z]
        simp only [Int.cast_add]
        rw [interval_eK_correlation f p q h (by omega)]
        exact hcor h h1 h2)
    rw [hsum] at hsq
    let V : ℝ := (Finset.Icc p q).card
    have hV : 0 ≤ V := Nat.cast_nonneg _
    have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
    have hsumle : V + L ≤ 2*U := by linarith only [hsize, hLU]
    have hdiag : (V+L) / L * V ≤ 2 * U^2 * e^2 := by
      calc
        _ ≤ (2*U) / L * U := mul_le_mul (div_le_div_of_nonneg_right hsumle hLr.le)
          hsize hV (by positivity)
        _ = 2 * U^2 * (1/(L:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLin (by positivity)
    have hoff := mul_le_mul_of_nonneg_right hsumle (by positivity : 0 ≤ 4*U*e^2)
    change _ ≤ (V+L)/L*V + (V+L)*(4*U*e^2) at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*U*e)).mp
    nlinarith only [hsq, hdiag, hoff, sq_nonneg (U*e)]
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hpq), sum_empty, norm_zero]
    positivity

private theorem cutoff_card {p q z : ℤ} (hz : 0 ≤ z) :
    ((Finset.Icc p (q-z)).card : ℝ) ≤ (Finset.Icc p q).card :=
  Nat.cast_le.mpr (card_le_card (Finset.Icc_subset_Icc le_rfl (by omega)))

/-- Quantitative signed fifth-derivative test. The three different integer
cutoffs retain the classical positive λ exponent of three A steps. -/
theorem fifth_derivative_cutoffs (f : ℕ → ℝ → ℝ) (p q : ℤ)
    {U e lam A : ℝ} (hU : 0 < U) (he : 0 ≤ e) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hsize : ((Finset.Icc p q).card : ℝ) ≤ U)
    (hd : ∀ j < 5, ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), HasDerivAt (f j) (f (j+1) t) t)
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), lam ≤ f 5 t ∧ f 5 t ≤ A*lam)
    (L₁ L₂ L₃ : ℕ) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (h₃ : 1 ≤ L₃)
    (h₁U : (L₁:ℝ) ≤ U) (h₂U : (L₂:ℝ) ≤ U) (h₃U : (L₃:ℝ) ≤ U)
    (h₁e : 1/(L₁:ℝ) ≤ e^2) (h₂e : 1/(L₂:ℝ) ≤ e^4) (h₃e : 1/(L₃:ℝ) ≤ e^8)
    (hbudget : 8*(A*U*Real.sqrt (lam*((L₁:ℝ)*L₂*L₃)) + 1/Real.sqrt lam) ≤ 4*U*e^8) :
    ‖∑ n ∈ Finset.Icc p q, eK (f 0 n)‖ ≤ 4*U*e := by
  apply one_vdc_step (f 0) p q L₁ h₁ hU h₁U hsize he h₁e
  intro a ha ha'
  have hsz₁ := (cutoff_card (p:=p) (q:=q) (by omega : 0 ≤ a)).trans hsize
  apply one_vdc_step (fun x => f 0 x - f 0 (x+a)) p (q-a) L₂ h₂ hU h₂U hsz₁ (sq_nonneg e)
    (by rwa [←pow_mul, show 2*2=4 by decide])
  intro b hb hb'
  have hsz₂ := (cutoff_card (p:=p) (q:=q-a) (by omega : 0 ≤ b)).trans hsz₁
  rw [←pow_mul, show 2*2=4 by decide]
  apply one_vdc_step
    (backwardDifferences [(b:ℝ),(a:ℝ)] (f 0)) p (q-a-b) L₃ h₃ hU h₃U hsz₂
    (by positivity : 0 ≤ e^4) (by rwa [←pow_mul, show 4*2=8 by decide])
  intro c hc hc'
  rw [←pow_mul, show 4*2=8 by decide, show q-a-b-c=q-(c+b+a) by ring]
  apply (fifth_derivative_leaf hc hb ha f hlam hA hsize hd h5).trans
  apply le_trans _ hbudget
  have haR : (a:ℝ) ≤ L₁ := by exact_mod_cast ha'.le
  have hbR : (b:ℝ) ≤ L₂ := by exact_mod_cast hb'.le
  have hcR : (c:ℝ) ≤ L₃ := by exact_mod_cast hc'.le
  have ha0 : (0:ℝ) ≤ a := by exact_mod_cast (show 0≤a by omega)
  have hb0 : (0:ℝ) ≤ b := by exact_mod_cast (show 0≤b by omega)
  have hc0 : (0:ℝ) ≤ c := by exact_mod_cast (show 0≤c by omega)
  have hp : (c:ℝ)*b*a ≤ (L₁:ℝ)*L₂*L₃ := by
    calc
      _ = (a:ℝ)*b*c := by ring
      _ ≤ _ := by gcongr
  have hprod : 1 ≤ (c:ℝ)*b*a :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hc) (by exact_mod_cast hb)) (by exact_mod_cast ha)
  gcongr
  exact le_mul_of_one_le_right hlam.le hprod

/-- A power-scale range of the classical fifth derivative test. If
k⁻³⁰ ≤ λ ≤ 4k⁻³⁰ and the length scale U is at least k²³, the
main term is O(A U/k), hence O(A U λ^(1/30)). -/
theorem fifth_derivative_long_range (f : ℕ → ℝ → ℝ) (p q : ℤ) (k : ℕ)
    {U lam A : ℝ} (hk : 1 ≤ k) (hA : 1 ≤ A) (hsize : ((Finset.Icc p q).card : ℝ) ≤ U)
    (hU : (k:ℝ)^23 ≤ U) (hlo : 1/(k:ℝ)^30 ≤ lam) (hhi : lam ≤ 4/(k:ℝ)^30)
    (hd : ∀ j < 5, ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), HasDerivAt (f j) (f (j+1) t) t)
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), lam ≤ f 5 t ∧ f 5 t ≤ A*lam) :
    ‖∑ n ∈ Finset.Icc p q, eK (f 0 n)‖ ≤ 16*A*U/k := by
  let K : ℝ := k
  have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hUp : 0 < U := (pow_pos hK 23).trans_le hU
  have hlam : 0 < lam := (by positivity : 0 < 1/K^30).trans_le hlo
  have hA0 := zero_lt_one.trans_le hA
  have hB : 1 ≤ 4*A := by linarith only [hA]
  have hcap (j : ℕ) (hj : j ≤ 23) : ((k^j : ℕ):ℝ) ≤ U := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hK1 hj).trans hU
  have hmin (j : ℕ) : 1/((k^j : ℕ):ℝ) ≤ (4*A/K)^j := by
    rw [Nat.cast_pow, div_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hB) (pow_nonneg hK.le _)
  have hrt : Real.sqrt (lam * (K^2*K^4*K^8)) ≤ 2/K^8 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (4/K^30)*(K^2*K^4*K^8) := mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = _ := by field_simp; ring
  have hrt' : 1/K^15 ≤ Real.sqrt lam := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hlam.le, div_pow, one_pow, ←pow_mul]
    exact hlo
  have hinv : 1/Real.sqrt lam ≤ K^15 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hlam)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hK 15)).mp hrt'
  have hlen : K^15 ≤ U/K^8 := by
    apply (le_div_iff₀ (pow_pos hK 8)).mpr
    rw [←pow_add]
    exact hU
  have hfactor : 8 * (2*A+1) ≤ 4*(4*A)^8 := by
    have h2 : (4*A)^2 ≤ (4*A)^8 := pow_le_pow_right₀ hB (by decide)
    nlinarith only [hA, h2, sq_nonneg (A-1)]
  have hbudget : 8*(A*U*Real.sqrt (lam*(K^2*K^4*K^8)) + 1/Real.sqrt lam) ≤
      4*U*(4*A/K)^8 := by
    calc
      _ ≤ 8*(A*U*(2/K^8) + U/K^8) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hrt (by positivity)) (hinv.trans hlen)) (by norm_num)
      _ = (8*(2*A+1))*(U/K^8) := by ring
      _ ≤ (4*(4*A)^8)*(U/K^8) := mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = _ := by ring
  have H := fifth_derivative_cutoffs f p q hUp (by positivity : 0 ≤ 4*A/K) hlam hA hsize hd h5
    (k^2) (k^4) (k^8) (one_le_pow₀ hk) (one_le_pow₀ hk) (one_le_pow₀ hk)
    (hcap _ (by decide)) (hcap _ (by decide)) (hcap _ (by decide)) (hmin 2) (hmin 4) (hmin 8)
    (by simpa only [Nat.cast_pow] using hbudget)
  apply H.trans_eq
  dsimp [K]
  ring

/-- The long-interval result for a C⁵ phase on the original closed
interval, with only an absolute fifth-derivative condition there.
The endpoint extension is constructed, and the sign is obtained by
the intermediate value theorem. -/
theorem fifth_derivative_Icc_long (p q : ℤ) (hpq : p < q) (k : ℕ) {lam A : ℝ}
    (hk : 1 ≤ k) (hA : 1 ≤ A) (hU : (k:ℝ)^23 ≤ (Finset.Icc p q).card)
    (hlo : 1/(k:ℝ)^30 ≤ lam) (hhi : lam ≤ 4/(k:ℝ)^30)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 5 f (Set.Icc (p:ℝ) (q:ℝ)))
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) (q:ℝ),
      |iteratedDerivWithin 5 f (Set.Icc (p:ℝ) (q:ℝ)) t| ∈ Set.Icc lam (A*lam)) :
    ‖∑ n ∈ Finset.Icc p q, eK (f n)‖ ≤ 16*A*((Finset.Icc p q).card:ℝ)/k := by
  have hpqr : (p:ℝ) < q := by exact_mod_cast hpq
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hlam : 0 < lam := (by positivity : 0 < 1/(k:ℝ)^30).trans_le hlo
  obtain ⟨g,hg,heq,hder⟩ := extend_phase_Icc 5 hpqr hf
  let G := fun j : ℕ => iteratedDeriv j g
  have hband (t : ℝ) : |G 5 t| ∈ Set.Icc lam (A*lam) := by
    change |iteratedDeriv 5 g t| ∈ _
    rw [hder t]
    exact h5 _ (Set.projIcc (p:ℝ) (q:ℝ) hpqr.le t).property
  have hchain j (hj : j < 5) (t : ℝ) : HasDerivAt (G j) (G (j+1) t) t := by
    change HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g t) t
    rw [iteratedDeriv_succ]
    exact ((hg.differentiable_iteratedDeriv j (by exact_mod_cast hj)) t).hasDerivAt
  have hsum : (∑ n ∈ Finset.Icc p q, eK (f n)) = ∑ n ∈ Finset.Icc p q, eK (G 0 n) := by
    apply sum_congr rfl
    intro n hn
    have hz := Finset.mem_Icc.mp hn
    have hx : (n:ℝ) ∈ Set.Icc (p:ℝ) (q:ℝ) := ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
    simpa [G] using congrArg eK (heq hx).symm
  rw [hsum]
  by_cases hs : ∀ t, 0 ≤ G 5 t
  · exact fifth_derivative_long_range G p q k hk hA le_rfl hU hlo hhi
      (fun j hj t _ => hchain j hj t) (fun t _ => by simpa only [Set.mem_Icc, abs_of_nonneg (hs t)] using hband t)
  · push Not at hs
    obtain ⟨s,hs⟩ := hs
    have hnon (t : ℝ) : G 5 t ≤ 0 := by
      by_contra! ht
      have hc : ContinuousOn (G 5) Set.univ := (hg.continuous_iteratedDeriv' 5).continuousOn
      obtain ⟨v, _, hv⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ s) (Set.mem_univ t)
        hc (show (0:ℝ) ∈ Set.Icc (G 5 s) (G 5 t) from ⟨hs.le,ht.le⟩)
      have h := (hband v).1
      rw [hv, abs_zero] at h
      linarith only [h, hlam]
    have hminus := fifth_derivative_long_range (fun j t => -G j t) p q k hk hA le_rfl hU hlo hhi
      (fun j hj t _ => (hchain j hj t).neg)
      (fun t _ => by simpa only [Set.mem_Icc, abs_of_nonpos (hnon t)] using hband t)
    rw [← Complex.norm_conj, map_sum]
    simpa only [← eK_neg] using hminus

/-- Continuous-scale form of the long-interval estimate. There is no
arithmetic restriction on λ. Its effective length condition is
N ≥ 2²³ λ^(-23/30), where N counts the integers in the interval. -/
theorem fifth_derivative_Icc_small_lambda (p q : ℤ) (hpq : p < q) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 1 ≤ A) (hsmall : 30 ≤ lam ^ (-(1/30:ℝ)))
    (hU : (2:ℝ)^23 * lam^(-(23/30:ℝ)) ≤ (Finset.Icc p q).card)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 5 f (Set.Icc (p:ℝ) (q:ℝ)))
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) (q:ℝ),
      |iteratedDerivWithin 5 f (Set.Icc (p:ℝ) (q:ℝ)) t| ∈ Set.Icc lam (A*lam)) :
    ‖∑ n ∈ Finset.Icc p q, eK (f n)‖ ≤ 16*A*((Finset.Icc p q).card:ℝ) * lam^(1/30:ℝ) := by
  let Y := lam ^ (-(1/30:ℝ))
  let k := ⌈Y⌉₊
  have hY : 0 < Y := Real.rpow_pos_of_pos hlam _
  have hY30 : 30 ≤ Y := hsmall
  have hKlo : Y ≤ (k:ℝ) := Nat.le_ceil _
  have hKhi : (k:ℝ) ≤ (31/30:ℝ) * Y := by
    have h := Nat.ceil_lt_add_one hY.le
    change (⌈Y⌉₊:ℝ) ≤ _
    linarith only [h, hY30]
  have hk : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ (k:ℝ) by linarith only [hY30,hKlo])
  have hk0 : 0 < (k:ℝ) := hY.trans_le hKlo
  have hYpow : Y^30 * lam = 1 := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num [Real.rpow_neg_one, hlam.ne']
  have hY23 : Y^23 = lam^(-(23/30:ℝ)) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num
  have hlo : 1/(k:ℝ)^30 ≤ lam := by
    apply (div_le_iff₀ (pow_pos hk0 30)).mpr
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY.le hKlo 30) hlam.le
    linarith only [hYpow,h]
  have hhi : lam ≤ 4/(k:ℝ)^30 := by
    apply (le_div_iff₀ (pow_pos hk0 30)).mpr
    have h := pow_le_pow_left₀ hk0.le hKhi 30
    rw [mul_pow] at h
    have hratio : (31/30:ℝ)^30 ≤ 4 := by norm_num
    have h' := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hratio
      (pow_nonneg hY.le 30))) hlam.le
    linarith only [h',hYpow]
  have hKU : (k:ℝ)^23 ≤ (Finset.Icc p q).card := by
    calc
      _ ≤ (2*Y)^23 := pow_le_pow_left₀ hk0.le (by linarith only [hKhi,hY.le]) 23
      _ = (2:ℝ)^23 * lam ^ (-(23/30:ℝ)) := by rw [mul_pow,hY23]
      _ ≤ _ := hU
  have H := fifth_derivative_Icc_long p q hpq k hk hA hKU hlo hhi f hf h5
  apply H.trans
  have hi : 1/Y = lam^(1/30:ℝ) := by simp [Y,Real.rpow_neg hlam.le]
  rw [←hi, div_eq_mul_inv, one_div]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hY hKlo) (by positivity)

end
end RivatSargos2001
