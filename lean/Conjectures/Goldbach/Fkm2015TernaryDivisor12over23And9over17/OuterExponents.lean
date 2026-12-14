import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterDefs
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBExponents

/-!
The outer ranges at exponent 0.522. This uses the box estimates of D. R.
Heath-Brown, *The divisor function d₃(n) in arithmetic progressions*,
Acta Arith. 47 (1986), §§4–7, https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf .
The log optimization and sorting argument adapt the earlier community proof
HeathBrown1986Tau3Ap21over41.HBExponents, with a different set of breakpoints.
The tiny-product case is paid directly from the divisor bound.
-/

noncomputable section
open Finset Filter Dwork.Tau

namespace Dwork.FKM

namespace Outer

private lemma pay {X q M : ℝ} (hX : 1 ≤ X) (hq : 0 < q) (hM : 0 < M)
    (hcost : Real.log q + Real.log M ≤ 1999 / 2000 * Real.log X) :
    X ^ (1 / 10000 : ℝ) * M ≤ X / q * X ^ (-(1 / 100000 : ℝ)) := by
  have hx : 0 < X := by positivity
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hM.ne', Real.log_rpow hx,
    Real.log_mul (by positivity) (by positivity), Real.log_div hx.ne' hq.ne', Real.log_rpow hx]
  linarith only [hcost, Real.log_nonneg hX]

private lemma short_side {X q U : ℝ} (hX : 1 ≤ X) (hq : 0 < q) (hU : 0 < U)
    (h : q ≤ X ^ (522 / 1000 : ℝ)) (hu : U ≤ X ^ (216 / 1000 : ℝ)) :
    X ^ (1 / 10000 : ℝ) * (Real.sqrt q * U) ≤ X / q * X ^ (-(1 / 100000 : ℝ)) := by
  have hx : 0 < X := by positivity
  have hu' := Real.log_le_log hU hu
  have hq' := Real.log_le_log hq h
  rw [Real.log_rpow hx] at hu' hq'
  apply pay hX hq (by positivity)
  rw [Real.log_mul (by positivity) hU.ne', Real.log_sqrt hq.le]
  linarith only [hu', hq', Real.log_nonneg hX]

private lemma middle {X q U V W : ℝ} (hX : 1 ≤ X) (hq : 0 < q)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (h : q ≤ X ^ (522 / 1000 : ℝ)) (hUV : U ≤ V) (hVW : V ≤ W) (hP : U * V * W ≤ X)
    (hw : W ≤ X ^ (433 / 1000 : ℝ)) :
    X ^ (1 / 10000 : ℝ) * (q ^ (5 / 6 : ℝ) + q ^ (1 / 4 : ℝ) * Real.sqrt (U * V) +
      Real.sqrt (q * W)) ≤ 3 * (X / q * X ^ (-(1 / 100000 : ℝ))) := by
  have hx : 0 < X := by positivity
  have hl := Real.log_nonneg hX
  have hu := Real.log_le_log hU hUV
  have hv := Real.log_le_log hV hVW
  have hp := Real.log_le_log (by positivity) hP
  have hq1 := Real.log_le_log hq h
  have hw1 := Real.log_le_log hW hw
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at hp
  rw [Real.log_rpow hx] at hq1 hw1
  rw [mul_add, mul_add]
  have hs (x : ℝ) : 3 * x = x + x + x := by ring
  rw [hs (X / q * X ^ (-(1 / 100000 : ℝ)))]
  refine add_le_add (add_le_add (pay hX hq (by positivity) ?_)
    (pay hX hq (by positivity) ?_)) (pay hX hq (by positivity) ?_)
  · rw [Real.log_rpow hq]
    linarith only [hq1, hl]
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hq, Real.log_sqrt (by positivity),
      Real.log_mul hU.ne' hV.ne']
    linarith only [hp, hu, hv, hq1, hl]
  · rw [Real.log_sqrt (by positivity), Real.log_mul hq.ne' hW.ne']
    linarith only [hq1, hw1]

private lemma long_side {X q U V W C D : ℝ} (hX : 1 ≤ X) (hq : 0 < q)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (h : q ≤ X ^ (522 / 1000 : ℝ)) (hUV : U ≤ V) (hP : U * V * W ≤ X)
    (hw : X ^ (48 / 100 : ℝ) ≤ W) (hC : 0 < C)
    (hD : q * D ^ 8 ≤ C * X ^ (1 / 10000 : ℝ) * V ^ 6 * W ^ 2 * U ^ 7) :
    D ≤ max 1 C * (X / q * X ^ (-(1 / 100000 : ℝ))) := by
  have hx : 0 < X := by positivity
  rcases le_or_gt D 0 with hd | hd
  · exact hd.trans (by positivity)
  have hc : Real.log C ≤ 8 * Real.log (max 1 C) := by
    linarith only [Real.log_le_log hC (le_max_right (1 : ℝ) C),
      Real.log_nonneg (le_max_left (1 : ℝ) C)]
  have hu := Real.log_le_log hU hUV
  have hp := Real.log_le_log (by positivity) hP
  have hq1 := Real.log_le_log hq h
  have hw1 := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at hp
  rw [Real.log_rpow hx] at hq1 hw1
  have hcost := Real.log_le_log (by positivity) hD
  rw [Real.log_mul hq.ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_rpow hx, Real.log_pow, Real.log_pow, Real.log_pow] at hcost
  push_cast at hcost
  apply (Real.log_le_log_iff hd (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div hx.ne' hq.ne', Real.log_rpow hx]
  linarith only [hcost, hu, hp, hw1, hq1, hc, Real.log_nonneg hX]

private lemma long_conditions {X q U V W : ℕ} (hX : (1 : ℝ) ≤ X)
    (hlo : (X : ℝ) ^ (51 / 100 : ℝ) ≤ q) (hhi : (q : ℝ) ≤ (X : ℝ) ^ (522 / 1000 : ℝ))
    (hu : (X : ℝ) ^ (216 / 1000 : ℝ) ≤ U) (huv : U ≤ V) (hvw : V ≤ W)
    (hvol : U * V * W ≤ X) :
    U ≤ q ∧ q ≤ U ^ 3 := by
  have hx : (0 : ℝ) < X := by linarith
  constructor
  · have h : (U : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 := by
      calc
        _ ≤ (X : ℝ) := by
          have h : U ^ 3 ≤ X := by
            rw [show U ^ 3 = U * U * U by ring]
            exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ huv) (huv.trans hvw)).trans hvol
          exact_mod_cast h
        _ ≤ ((X : ℝ) ^ (51 / 100 : ℝ)) ^ 3 := by
          rw [← Real.rpow_mul_natCast hx.le]
          exact Real.self_le_rpow_of_one_le hX (by norm_num)
        _ ≤ _ := by gcongr
    exact_mod_cast le_of_pow_le_pow_left₀ (by norm_num) (by positivity : (0 : ℝ) ≤ q) h
  · have h : (q : ℝ) ≤ (U : ℝ) ^ 3 := by
      calc
        _ ≤ (X : ℝ) ^ (522 / 1000 : ℝ) := hhi
        _ ≤ ((X : ℝ) ^ (216 / 1000 : ℝ)) ^ 3 := by
          rw [← Real.rpow_mul_natCast hx.le]
          exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
        _ ≤ _ := by gcongr
    exact_mod_cast h

private lemma card_cap (B q a : ℕ) (hq : 0 < q) :
    (((Icc 1 B).filter (fun n : ℕ => n % q = a % q)).card : ℝ) ≤
        (B : ℝ) / q + 1 := by
  let S := (Icc 1 B).filter (fun n : ℕ => n % q = a % q)
  have h : S.card ≤ (Icc 0 (B / q)).card := by
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · exact fun _ hn => mem_Icc.mpr ⟨Nat.zero_le _,
        Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2⟩
    · intro n hn k hk he
      have he' : n / q = k / q := he
      have hmod : n % q = k % q := (mem_filter.mp hn).2.trans (mem_filter.mp hk).2.symm
      rw [← Nat.mod_add_div n q, ← Nat.mod_add_div k q, he', hmod]
  rw [Nat.card_Icc, Nat.sub_zero] at h
  refine (show (S.card : ℝ) ≤ ((B / q + 1 : ℕ) : ℝ) by exact_mod_cast h).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < q)]
  exact_mod_cast Nat.div_mul_le_self B q

private lemma box_cap {u U v V w W : ℕ} (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (q a : ℕ) :
    N q a (Ioc u U) (Ioc v V) (Ioc w W) ≤ APCount (U * V * W) q a := by
  let B := U * V * W
  have hU : U ≤ B := by
    unfold B
    exact (Nat.le_mul_of_pos_right _ hv).trans (Nat.le_mul_of_pos_right _ hw)
  have hV : V ≤ B := by
    unfold B
    exact (Nat.le_mul_of_pos_left _ hu).trans (Nat.le_mul_of_pos_right _ hw)
  have hW : W ≤ B := Nat.le_mul_of_pos_left _ (Nat.mul_pos hu hv)
  let T := (Icc 1 B).filter (fun n : ℕ => n % q = a % q)
  let F (x y z : ℕ) : ℝ := if x * y * z ∈ T then 1 else 0
  unfold APCount
  rw [sum_tau3_eq (B := B) (fun _ hn => mem_Icc.mp (mem_filter.mp hn).1)]
  calc
    _ = ∑ x ∈ Ioc u U, ∑ y ∈ Ioc v V, ∑ z ∈ Ioc w W, F x y z := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
      obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
      obtain ⟨hy1,hy2⟩ := mem_Ioc.mp hy
      obtain ⟨hz1,hz2⟩ := mem_Ioc.mp hz
      have ht : x * y * z ∈ Icc 1 B := mem_Icc.mpr
        ⟨Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega),
          Nat.mul_le_mul (Nat.mul_le_mul hx2 hy2) hz2⟩
      simp only [F, T, mem_filter, ht, true_and]
    _ ≤ _ := by
      have hn (x y z : ℕ) : 0 ≤ F x y z := by unfold F; split <;> norm_num
      change _ ≤ ∑ x ∈ Ioc 0 B, ∑ y ∈ Ioc 0 B, ∑ z ∈ Ioc 0 B, F x y z
      refine (sum_le_sum fun x _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc (Nat.zero_le u) hU) (fun _ _ _ => sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => hn _ _ _))
      refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc (Nat.zero_le v) hV) (fun _ _ _ => sum_nonneg fun _ _ => hn _ _ _))
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le w) hW)
          (fun _ _ _ => hn _ _ _)

private lemma tiny {X q u U v V w W Y : ℕ} {D : ℝ}
    (hD : 1 ≤ D) (hd : ∀ n : ℕ, 1 ≤ n → (tau3 n : ℝ) ≤ D * (n : ℝ) ^ (1 / 10000 : ℝ))
    (hX : (1 : ℝ) ≤ X) (hq : 0 < q) (hqX : (q : ℝ) ≤ (X : ℝ) ^ (522 / 1000 : ℝ))
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hprod : U * V * W ≤ X)
    (ht : ¬ (Y ≤ X ∧ (X : ℝ) ^ (999 / 1000 : ℝ) ≤ (U : ℝ) * V * W)) (a b : ℕ) :
    |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      ((Y : ℝ) + 2) * D * ((X : ℝ) / q * (X : ℝ) ^ (-(1 / 100000 : ℝ))) := by
  let M := U * V * W
  have hx0 : (0 : ℝ) < X := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hD0 : 0 < D := by linarith
  have hM : (M : ℝ) ≤ ((Y : ℝ) + 1) * (X : ℝ) ^ (999 / 1000 : ℝ) := by
    by_cases hy : Y ≤ X
    · have h := le_of_not_ge (show ¬((X : ℝ) ^ (999 / 1000 : ℝ) ≤ (U : ℝ) * V * W)
        from fun e => ht ⟨hy,e⟩)
      rw [show (M : ℝ) = (U : ℝ) * V * W by unfold M; push_cast; rfl]
      exact h.trans (le_mul_of_one_le_left (by positivity) (by simp))
    · have hm : M ≤ Y := hprod.trans (by omega)
      exact (show (M : ℝ) ≤ Y from by exact_mod_cast hm).trans
        ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX (by norm_num))))
  have hqM := hqX.trans (Real.rpow_le_rpow_of_exponent_le hX
    (by norm_num : (522 / 1000 : ℝ) ≤ 999 / 1000))
  have cap (c : ℕ) : N q c (Ioc u U) (Ioc v V) (Ioc w W) ≤
      ((Y : ℝ) + 2) * D * ((X : ℝ) / q * (X : ℝ) ^ (-(1 / 100000 : ℝ))) := by
    let S := (Icc 1 M).filter (fun n : ℕ => n % q = c % q)
    have hcard : (S.card : ℝ) ≤ ((Y : ℝ) + 2) * (X : ℝ) ^ (999 / 1000 : ℝ) / q := by
      refine (card_cap M q c hq).trans ?_
      rw [← div_self hq0.ne', ← add_div, div_le_div_iff_of_pos_right hq0]
      linarith only [hM, hqM]
    refine (box_cap hu hv hw q c).trans ?_
    calc
      _ ≤ ∑ _n ∈ S, D * (X : ℝ) ^ (1 / 10000 : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
        have hnX : n ≤ X := h2.trans hprod
        refine (hd n h1).trans ?_
        gcongr
      _ ≤ ((Y : ℝ) + 2) * (X : ℝ) ^ (999 / 1000 : ℝ) / q *
            (D * (X : ℝ) ^ (1 / 10000 : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((Y : ℝ) + 2) * D *
            ((X : ℝ) ^ (999 / 1000 + 1 / 10000 : ℝ) / q) := by
        rw [Real.rpow_add hx0]
        ring
      _ ≤ ((Y : ℝ) + 2) * D *
            ((X : ℝ) ^ (1 + -(1 / 100000) : ℝ) / q) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)) hq0.le) (by positivity)
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
  have hn (c : ℕ) : 0 ≤ N q c (Ioc u U) (Ioc v V) (Ioc w W) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hn b)).trans (cap a),
    (sub_le_self _ (hn a)).trans (cap b)⟩


private theorem ordered (hP : Principal) (hS : Small) (hL : LargeHB) (h : HardBox) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ, 2 ≤ X → q.Prime →
    (q : ℝ) ≤ (X : ℝ) ^ (522 / 1000 : ℝ) →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ)) := by
  obtain ⟨C₁,hC₁,H₁⟩ := hP (1 / 10000) (by norm_num)
  obtain ⟨C₂,hC₂,H₂⟩ := hS (1 / 10000) (by norm_num)
  obtain ⟨C₃,hC₃,H₃⟩ := hL (1 / 10000) (by norm_num)
  obtain ⟨C₄,hC₄,H₄⟩ := hb_uniform_box hP hS hL
    (by norm_num : (0 : ℝ) < 21 / 41 - 51 / 100)
  obtain ⟨C₅,hC₅,H₅⟩ := h
  obtain ⟨Y,hY⟩ := eventually_atTop.1 H₅
  obtain ⟨D,hD,hd⟩ := tau3_le_rpow (1 / 10000) (by norm_num)
  have hD' : 0 < D := by linarith
  let B := 3 * C₁ + C₂ + max 1 C₃ + C₄ + C₅ + ((Y : ℝ) + 2) * D
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro X q u U v V w W hX hp hqX hu hv hw hUV hVW hprod a b ha hb
  have hq := hp.two_le
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hU : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hV : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hW : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hUV' : (U : ℝ) ≤ V := by exact_mod_cast hUV
  have hVW' : (V : ℝ) ≤ W := by exact_mod_cast hVW
  have hP' : (U : ℝ) * V * W ≤ X := by exact_mod_cast hprod
  have hQ : q ≤ X := by
    have h := hqX.trans
      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (522 / 1000 : ℝ) ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hc : 0 < max 1 C₃ := by positivity
  have hy : 0 < ((Y : ℝ) + 2) * D := by positivity
  rw [mul_assoc B]
  by_cases hsmallq : (q : ℝ) ≤ (X : ℝ) ^ (51 / 100 : ℝ)
  · have hq₄ : (q : ℝ) ≤ (X : ℝ) ^ (21 / 41 - (21 / 41 - 51 / 100) : ℝ) := by
      rw [sub_sub_cancel]
      exact hsmallq
    refine (H₄ X q u U v V w W hX hq hq₄ hprod a b ha hb).trans ?_
    rw [mul_assoc C₄]
    refine mul_le_mul (by unfold B; linarith : C₄ ≤ B) ?_ (by positivity) hB.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hqlo := le_of_not_ge hsmallq
  by_cases hsmall : (U : ℝ) ≤ (X : ℝ) ^ (216 / 1000 : ℝ)
  · refine (H₂ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod a b ha hb).trans ?_
    rw [mul_assoc C₂]
    exact mul_le_mul (by unfold B; linarith : C₂ ≤ B)
      (short_side hX1 hq' hU hqX hsmall) (by positivity) hB.le
  have hulo := le_of_not_ge hsmall
  by_cases hmiddle : (W : ℝ) ≤ (X : ℝ) ^ (433 / 1000 : ℝ)
  · refine (H₁ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod a b ha hb).trans ?_
    rw [mul_assoc C₁]
    refine (mul_le_mul_of_nonneg_left
      (middle hX1 hq' hU hV hW hqX hUV' hVW' hP' hmiddle) hC₁.le).trans ?_
    rw [← mul_assoc C₁]
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith : C₁ * 3 ≤ B) (by positivity)
  by_cases hlong : (X : ℝ) ^ (48 / 100 : ℝ) ≤ W
  · obtain ⟨h1,h2⟩ := long_conditions hX1 hqlo hqX hulo hUV hVW hprod
    have h8 := H₃ X q u U v V w W hX hq hQ hu hv hw hUV hVW hprod h1 h2 a b ha hb
    refine (long_side hX1 hq' hU hV hW hqX hUV' hP' hlong hC₃ h8).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith : max 1 C₃ ≤ B) (by positivity)
  by_cases ht : Y ≤ X ∧ (X : ℝ) ^ (999 / 1000 : ℝ) ≤ (U : ℝ) * V * W
  · have hr : HardRange X q U V W := ⟨hX,hp,hqlo,hqX,by omega,hUV,hVW,
      ht.2,hprod,hulo,le_of_not_ge hmiddle,le_of_not_ge hlong⟩
    refine (hY X ht.1 q u U v V w W hr hu hv hw a b ha hb).trans ?_
    rw [mul_assoc C₅]
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith : C₅ ≤ B) (by positivity)
  refine (tiny hD hd hX1 hp.pos hqX (by omega) (by omega) (by omega) hprod ht a b).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold B; linarith : ((Y : ℝ) + 2) * D ≤ B) (by positivity)

end Outer

theorem primeBox_of_branches (hP : Principal) (hS : Small) (hL : LargeHB) (h : HardBox) :
    PrimeBox := by
  obtain ⟨C,hC,hbox⟩ := Outer.ordered hP hS hL h
  refine ⟨C,hC,?_⟩
  intro X q u U v V w W hX hq hqX hprod a b ha hb
  let B := C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have aux (u U v V w W : ℕ) (hUV : U ≤ V) (hVW : V ≤ W) (h : U * V * W ≤ X) :
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤ B := by
    by_cases hu : u < U
    case neg => simpa only [N, Ioc_eq_empty_of_le (le_of_not_gt hu), sum_empty, sub_zero,
      abs_zero] using hB
    by_cases hv : v < V
    case neg => simpa only [N, Ioc_eq_empty_of_le (le_of_not_gt hv), sum_empty, sum_const_zero,
      sub_zero, abs_zero] using hB
    by_cases hw : w < W
    case neg => simpa only [N, Ioc_eq_empty_of_le (le_of_not_gt hw), sum_empty, sum_const_zero,
      sub_zero, abs_zero] using hB
    exact hbox X q u U v V w W hX hq hqX hu hv hw hUV hVW h a b ha hb
  have ordered (u U v V w W : ℕ) (hUV : U ≤ V) (h : U * V * W ≤ X) :
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤ B := by
    rcases le_total V W with hVW | hWV
    · exact aux _ _ _ _ _ _ hUV hVW h
    rw [N_swap' q a, N_swap' q b]
    rw [mul_right_comm] at h
    rcases le_total U W with hUW | hWU
    · exact aux _ _ _ _ _ _ hUW hWV h
    rw [N_swap q a, N_swap q b]
    rw [mul_comm U W] at h
    exact aux _ _ _ _ _ _ hWU hUV h
  rcases le_total U V with hUV | hVU
  · exact ordered _ _ _ _ _ _ hUV hprod
  rw [N_swap q a, N_swap q b]
  rw [mul_comm U V] at hprod
  exact ordered _ _ _ _ _ _ hVU hprod

end Dwork.FKM
