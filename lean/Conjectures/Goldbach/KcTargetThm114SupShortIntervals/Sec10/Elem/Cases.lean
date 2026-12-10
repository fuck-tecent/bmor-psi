import Mathlib
import Conjectures.Goldbach.KcTargetLem105MainTerm
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Hyp
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Basic
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.SupOfStrong
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.SingBound
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.CasesAux
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Upper

/-! Block (d), KTd: the proof of the first assertion of Theorem 1.14 (strong form) from
Proposition 10.20 (case (1)) and the upper-bound sieve (case (2)), with the trivial bound in
case (3).  The sum `∑ S_a(N)/a` is controlled by Lemma 10.5
(`Conjectures.Goldbach.KcTargetLem105MainTerm` on main, fed with `zeroFree_half_at`). -/

namespace KcThm114

open Finset KcSec10.Cases KcSec10.SievePair

/-- `S_a(N) ≤ 2^k S(N)` on `A♭_N`. -/
lemma Sa_le_pow (N k : ℕ) (B : ℝ) (a : ℕ) (hA : Adm N a)
    (ha : a ∈ Aset N k (stdLam N B)) : Sa N a ≤ 2 ^ k * Sing N := by
  have hcard : a.primeFactors.card = k := by
    simp only [Aset, Finset.mem_filter] at ha
    exact ha.2.2.1
  have hS0 : 0 ≤ Sing N := (Sing_pos N).le
  have hprod : ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 ^ k := by
    rw [← hcard]
    calc ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have h2 : (2 : ℝ) < p := by exact_mod_cast (hA.2 p hp).1
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have h3 : (3 : ℝ) ≤ p := by
              have : 3 ≤ p := (hA.2 p hp).1
              exact_mod_cast this
            rw [div_le_iff₀ (by linarith)]
            linarith
      _ = 2 ^ a.primeFactors.card := Finset.prod_const _
  unfold Sa
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hprod hS0

lemma Sa_nonneg (N a : ℕ) (hA : Adm N a) : 0 ≤ Sa N a := by
  have := Sa_ge N a hA
  have := twinConst_pos
  linarith

lemma wTl_nonneg (N : ℕ) (Pm Pp l : ℝ) (h : 0 ≤ Pp * ((N : ℝ) - Pm)) :
    0 ≤ wTl N Pm Pp l := by
  unfold wTl
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h _)

/-- Case (2): long `l ≥ N^(4/5)`, by the upper-bound sieve. -/
lemma case2_bound (N k : ℕ) (B Cs CS γ : ℝ) (hCs : 0 < Cs) (hCS : 0 < CS)
    (hL : 0 < Real.log (N : ℝ))
    (hsieve : ∀ a ∈ Aset N k (stdLam N B), ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
      (N : ℝ) ^ ((4 : ℝ) / 5) ≤ y - x → Rsum N a x y ≤ Cs * Sa N a * (y - x) / (a : ℝ))
    (hAdm : ∀ a ∈ Aset N k (stdLam N B), Adm N a ∧ 1 ≤ a)
    (hsum : ∑ a ∈ Aset N k (stdLam N B), Sa N a / (a : ℝ) ≤ 2 * Sing N)
    (hSing : Sing N ≤ CS * Real.log (N : ℝ) ^ ((1 : ℝ) / 2))
    (Pm Pp l : ℝ) (hPm : 0 ≤ Pm) (hPp : Pp ≤ (N : ℝ)) (hlP : l ≤ Pp - Pm)
    (J : ℕ → ℝ × ℝ) (hJ : CellChoice (Aset N k (stdLam N B)) Pm Pp l J)
    (hlN : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ l)
    (hw : l * Real.log (N : ℝ) ^ (γ + 1 / 2) < wTl N Pm Pp l) :
    ∑ a ∈ Aset N k (stdLam N B), |Delta N a (J a).1 (J a).2| ≤
      2 * (Cs + 1) * CS * Real.log (N : ℝ) ^ (-γ) * wTl N Pm Pp l := by
  set A := Aset N k (stdLam N B)
  set L := Real.log (N : ℝ)
  have hl0 : 0 ≤ l := le_trans (by positivity) hlN
  have hper : ∀ a ∈ A, |Delta N a (J a).1 (J a).2| ≤ (Cs + 1) * l * (Sa N a / (a : ℝ)) := by
    intro a ha
    obtain ⟨hA, ha1⟩ := hAdm a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hSa := Sa_nonneg N a hA
    obtain ⟨h1, h2, h3, h4⟩ := hJ a ha
    obtain ⟨x', hx0, hxu, hvx, hxN⟩ := extend N l (J a).1 (J a).2 (by linarith) h2 h4
      (by linarith) (by linarith)
    have hR : Rsum N a (J a).1 (J a).2 ≤ Cs * Sa N a * l / (a : ℝ) := by
      calc Rsum N a (J a).1 (J a).2 ≤ Rsum N a x' (x' + l) := Rsum_mono N a _ _ _ _ hxu hvx
        _ ≤ Cs * Sa N a * (x' + l - x') / (a : ℝ) :=
            hsieve a ha x' (x' + l) hx0 (by linarith) hxN (by linarith)
        _ = Cs * Sa N a * l / (a : ℝ) := by ring_nf
    have hM : Sa N a * ((J a).2 - (J a).1) / (a : ℝ) ≤ Sa N a * l / (a : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hSa) ha0.le
    have hM0 : 0 ≤ Sa N a * ((J a).2 - (J a).1) / (a : ℝ) :=
      div_nonneg (mul_nonneg hSa (by linarith)) ha0.le
    have hab := abs_sub_le_add_of_nonneg (Rsum_nonneg N a (J a).1 (J a).2) hM0
    unfold Delta
    calc |Rsum N a (J a).1 (J a).2 - Sa N a * ((J a).2 - (J a).1) / (a : ℝ)|
        ≤ Rsum N a (J a).1 (J a).2 + Sa N a * ((J a).2 - (J a).1) / (a : ℝ) := hab
      _ ≤ Cs * Sa N a * l / (a : ℝ) + Sa N a * l / (a : ℝ) := add_le_add hR hM
      _ = (Cs + 1) * l * (Sa N a / (a : ℝ)) := by ring
  have hS0 : 0 ≤ Sing N := (Sing_pos N).le
  have hsum0 : ∑ a ∈ A, |Delta N a (J a).1 (J a).2| ≤
      (Cs + 1) * l * (2 * (CS * L ^ ((1 : ℝ) / 2))) := by
    calc ∑ a ∈ A, |Delta N a (J a).1 (J a).2|
        ≤ ∑ a ∈ A, (Cs + 1) * l * (Sa N a / (a : ℝ)) := Finset.sum_le_sum hper
      _ = (Cs + 1) * l * ∑ a ∈ A, Sa N a / (a : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (Cs + 1) * l * (2 * Sing N) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (Cs + 1) * l * (2 * (CS * L ^ ((1 : ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  have hexp : L ^ (-γ) * L ^ (γ + 1 / 2) = L ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hL]; ring_nf
  have hw' : l * L ^ ((1 : ℝ) / 2) ≤ L ^ (-γ) * wTl N Pm Pp l := by
    have hp : 0 < L ^ (-γ) := Real.rpow_pos_of_pos hL _
    calc l * L ^ ((1 : ℝ) / 2) = L ^ (-γ) * (l * L ^ (γ + 1 / 2)) := by rw [← hexp]; ring
      _ ≤ L ^ (-γ) * wTl N Pm Pp l := mul_le_mul_of_nonneg_left hw.le hp.le
  calc ∑ a ∈ A, |Delta N a (J a).1 (J a).2| ≤ (Cs + 1) * l * (2 * (CS * L ^ ((1 : ℝ) / 2))) :=
        hsum0
    _ = 2 * (Cs + 1) * CS * (l * L ^ ((1 : ℝ) / 2)) := by ring
    _ ≤ 2 * (Cs + 1) * CS * (L ^ (-γ) * wTl N Pm Pp l) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = 2 * (Cs + 1) * CS * L ^ (-γ) * wTl N Pm Pp l := by ring

/-- Case (3): short `l ≤ N^(4/5)`, by the trivial bound. -/
lemma case3_bound (N k : ℕ) (B CS γ : ℝ) (hCS : 0 < CS) (hN1 : (1 : ℝ) ≤ N)
    (hL1 : 1 ≤ Real.log (N : ℝ))
    (hAdm : ∀ a ∈ Aset N k (stdLam N B), Adm N a ∧ 1 ≤ a)
    (hcardA : ((Aset N k (stdLam N B)).card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100))
    (hSing : Sing N ≤ CS * Real.log (N : ℝ) ^ 2)
    (hG7 : Real.log (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ γ ≤ (N : ℝ) ^ ((1 : ℝ) / 25))
    (Pm Pp l : ℝ) (hPm : 0 ≤ Pm) (hPp : Pp ≤ (N : ℝ)) (hl1 : 1 ≤ l) (hlP : l ≤ Pp - Pm)
    (J : ℕ → ℝ × ℝ) (hJ : CellChoice (Aset N k (stdLam N B)) Pm Pp l J)
    (hlN : l ≤ (N : ℝ) ^ ((4 : ℝ) / 5)) :
    ∑ a ∈ Aset N k (stdLam N B), |Delta N a (J a).1 (J a).2| ≤
      2 * (2 + 2 ^ k * CS) * Real.log (N : ℝ) ^ (-γ) * wTl N Pm Pp l := by
  set A := Aset N k (stdLam N B)
  set L := Real.log (N : ℝ)
  have hL : 0 < L := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set D := (2 + 2 ^ k * CS) * L ^ 2 * l
  have hper : ∀ a ∈ A, |Delta N a (J a).1 (J a).2| ≤ D := by
    intro a ha
    obtain ⟨hA, ha1⟩ := hAdm a ha
    have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hSa := Sa_nonneg N a hA
    obtain ⟨h1, h2, h3, h4⟩ := hJ a ha
    have hR : Rsum N a (J a).1 (J a).2 ≤ 2 * L ^ 2 * l := by
      have := Rsum_le_short N a (J a).1 (J a).2 h2
      have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
      calc Rsum N a (J a).1 (J a).2 ≤ L ^ 2 * ((J a).2 - (J a).1 + 1) := this
        _ ≤ L ^ 2 * (l + l) := mul_le_mul_of_nonneg_left (by linarith) hL2
        _ = 2 * L ^ 2 * l := by ring
    have hSa' : Sa N a ≤ 2 ^ k * CS * L ^ 2 := by
      have := Sa_le_pow N k B a hA ha
      have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
      calc Sa N a ≤ 2 ^ k * Sing N := this
        _ ≤ 2 ^ k * (CS * L ^ 2) := mul_le_mul_of_nonneg_left hSing h2k
        _ = 2 ^ k * CS * L ^ 2 := by ring
    have hM : Sa N a * ((J a).2 - (J a).1) / (a : ℝ) ≤ 2 ^ k * CS * L ^ 2 * l := by
      rw [div_le_iff₀ (by linarith)]
      have e1 : Sa N a * ((J a).2 - (J a).1) ≤ Sa N a * l := mul_le_mul_of_nonneg_left h4 hSa
      have e2 : Sa N a * l ≤ 2 ^ k * CS * L ^ 2 * l := mul_le_mul_of_nonneg_right hSa' (by linarith)
      have e3 : 2 ^ k * CS * L ^ 2 * l ≤ 2 ^ k * CS * L ^ 2 * l * (a : ℝ) :=
        le_mul_of_one_le_right (by positivity) ha0
      linarith
    have hM0 : 0 ≤ Sa N a * ((J a).2 - (J a).1) / (a : ℝ) :=
      div_nonneg (mul_nonneg hSa (by linarith)) (by linarith)
    have hab := abs_sub_le_add_of_nonneg (Rsum_nonneg N a (J a).1 (J a).2) hM0
    unfold Delta
    calc _ ≤ _ := hab
      _ ≤ 2 * L ^ 2 * l + 2 ^ k * CS * L ^ 2 * l := add_le_add hR hM
      _ = D := by ring
  have hD0 : 0 ≤ D := by positivity
  have hsum : ∑ a ∈ A, |Delta N a (J a).1 (J a).2| ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * D := by
    calc ∑ a ∈ A, |Delta N a (J a).1 (J a).2| ≤ ∑ _a ∈ A, D := Finset.sum_le_sum hper
      _ = (A.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * D := mul_le_mul_of_nonneg_right hcardA hD0
  have hw := wTl_ge_short N Pm Pp l hN1 hPm hPp (by linarith) hlP hlN
  have hsplit : (N : ℝ) ^ ((1 : ℝ) / 20) =
      (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 25) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hLg : L ^ (-γ) * L ^ γ = 1 := by
    rw [← Real.rpow_add hL]; simp
  have hp : 0 < L ^ (-γ) := Real.rpow_pos_of_pos hL _
  have hn100 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hN0 _
  -- `L² ≤ L^(-γ) N^(1/25)`
  have hkey : L ^ 2 ≤ L ^ (-γ) * (N : ℝ) ^ ((1 : ℝ) / 25) := by
    have := mul_le_mul_of_nonneg_left hG7 hp.le
    calc L ^ 2 = L ^ (-γ) * (L ^ 2 * L ^ γ) := by
          rw [show L ^ (-γ) * (L ^ 2 * L ^ γ) = L ^ 2 * (L ^ (-γ) * L ^ γ) by ring, hLg, mul_one]
      _ ≤ _ := this
  have hc : 0 ≤ (2 + 2 ^ k * CS) * l := by positivity
  calc ∑ a ∈ A, |Delta N a (J a).1 (J a).2| ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * D := hsum
    _ = (2 + 2 ^ k * CS) * l * ((N : ℝ) ^ ((1 : ℝ) / 100) * L ^ 2) := by ring
    _ ≤ (2 + 2 ^ k * CS) * l * ((N : ℝ) ^ ((1 : ℝ) / 100) *
          (L ^ (-γ) * (N : ℝ) ^ ((1 : ℝ) / 25))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hn100) hc
    _ = 2 * (2 + 2 ^ k * CS) * L ^ (-γ) * (l * (N : ℝ) ^ ((1 : ℝ) / 20) / 2) := by
        rw [hsplit]; ring
    _ ≤ 2 * (2 + 2 ^ k * CS) * L ^ (-γ) * wTl N Pm Pp l :=
        mul_le_mul_of_nonneg_left hw (by positivity)

lemma ev_loglog_sq : ∀ᶠ x : ℝ in Filter.atTop,
    Real.log (2 * x + 3) ^ 2 ≤ x ^ ((1 : ℝ) / 2) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  have ho' : ∀ᶠ y : ℝ in Filter.atTop, Real.log y ^ (2 : ℝ) ≤ y ^ ((1 : ℝ) / 4) := by
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ y by linarith) _)] at hy
    exact le_trans (le_abs_self _) hy
  have htend : Filter.Tendsto (fun x : ℝ => 2 * x + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ (Filter.Tendsto.const_mul_atTop (by norm_num)
      Filter.tendsto_id)
  filter_upwards [htend.eventually ho', Filter.eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have e : Real.log (2 * x + 3) ^ (2 : ℝ) = Real.log (2 * x + 3) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at hx
  refine le_trans hx ?_
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h1 : 2 * x + 3 ≤ x ^ 2 := by nlinarith
  calc (2 * x + 3) ^ ((1 : ℝ) / 4) ≤ (x ^ 2) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by linarith) h1 (by norm_num)
    _ = x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num

lemma ev_logpow_le_rpow (r e : ℝ) (he : 0 < e) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ r ≤ x ^ e := by
  have ho := (isLittleO_log_rpow_rpow_atTop r he).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy1
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ y by linarith) _)] at hy
  exact le_trans (le_abs_self _) hy

/-- **The first assertion of Theorem 1.14** (strong form) from Proposition 10.20 and the
upper-bound sieve. -/
theorem supStrong_of_blocks (h20 : Prop1020Stmt) (hS : SieveUpperStmt) : SupStrongStmt := by
  intro hyp γ hγ k hk
  have hk1 : 1 ≤ k := by
    have : (7 : ℝ) < k := by linarith
    have : 7 < k := by exact_mod_cast this
    omega
  obtain ⟨B₂, hB₂, h20'⟩ := h20 hyp γ hγ k hk
  refine ⟨max B₂ 18, le_trans hB₂ (le_max_left _ _), ?_⟩
  intro B hB
  have hBB : B₂ ≤ B := le_trans (le_max_left _ _) hB
  have hB18 : 18 ≤ B := le_trans (le_max_right _ _) hB
  have hB2 : 2 ≤ B := by linarith
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := h20' B hBB
  obtain ⟨Cs, hCs, Ns, hNs⟩ := hS k hk1 B hB2
  have hcond : (1 - max ((1 + 1 / 2) / 2) (5 / 6)) * B ≥ (1 : ℝ) + 2 := by
    have : max ((1 + 1 / 2) / 2 : ℝ) (5 / 6) = 5 / 6 := by norm_num
    rw [this]; linarith
  obtain ⟨C5, hC5, N5, hN5⟩ := Conjectures.Goldbach.KcTargetLem105MainTerm (1 / 2) (by norm_num)
    KcSec10.Hyp.zeroFree_half_at 1 one_pos B hB2 hcond k hk1
  obtain ⟨CS, hCS, hSing⟩ := KcSec10.SingBound.sing_le
  refine ⟨C₁ + 2 * (Cs + 1) * CS + 2 * (2 + 2 ^ k * CS), by positivity, ?_⟩
  have h7 : 0 < (7 : ℝ) ^ ((k : ℝ) - 1) * B := by
    have : 0 < B := by linarith
    positivity
  have E1 : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ N := Filter.eventually_ge_atTop 3
  have E2 := eventually_nat_of_log (fun L => 2 ≤ L) (Filter.eventually_ge_atTop 2)
  have E3 := eventually_nat_of_log
    (fun L => (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log L ≤ L ^ ((1 : ℝ) / 2)) (by
      filter_upwards [ev_log_le (1 / ((7 : ℝ) ^ ((k : ℝ) - 1) * B)) (by positivity)] with x hx
      calc (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log x
          ≤ (7 : ℝ) ^ ((k : ℝ) - 1) * B * (1 / ((7 : ℝ) ^ ((k : ℝ) - 1) * B) *
              x ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hx h7.le
        _ = x ^ ((1 : ℝ) / 2) := by field_simp)
  have E4 := eventually_nat_of_log (fun L => 2 * (5 * (k : ℝ)) * L ^ ((1 : ℝ) / 2) ≤ L / 20)
    (ev_sqrt_small (5 * (k : ℝ)) (by positivity))
  have E5 := eventually_nat_of_log (fun L => C5 ≤ L) (Filter.eventually_ge_atTop C5)
  have E6 := eventually_nat_of_log (fun L => Real.log (2 * L + 3) ^ 2 ≤ L ^ ((1 : ℝ) / 2))
    ev_loglog_sq
  have E7 := eventually_nat_of_real
    (fun x => Real.log x ^ (2 + γ) ≤ x ^ ((1 : ℝ) / 25)) (ev_logpow_le_rpow _ _ (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and E7))))))
  refine ⟨max (max N₁ Ns) (max N5 N₀), ?_⟩
  intro N hN hEven Pm Pp l hPm hPmp hPp hl hlP J hJ
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNNs : Ns ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN5 : N5 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN0 : N₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨h3, hL2, hfam, hsm, hC5L, hll, hG7⟩ := hN₀ N hNN0
  set A := Aset N k (stdLam N B) with hAdef
  set L := Real.log (N : ℝ) with hLdef
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN1 : (1 : ℝ) ≤ N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast h3
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hAdm : ∀ a ∈ A, Adm N a ∧ 1 ≤ a := by
    intro a ha
    obtain ⟨h1, h2, _⟩ := aset_facts N k B hB2 h3 hL2 hfam a ha
    exact ⟨h1, h2⟩
  have hw0 : 0 ≤ wTl N Pm Pp l := wTl_nonneg N Pm Pp l (mul_nonneg (by linarith) (by linarith))
  have hpγ : 0 ≤ L ^ (-γ) := (Real.rpow_pos_of_pos hL _).le
  have hSing' : Sing N ≤ CS * L ^ ((1 : ℝ) / 2) := by
    have := hSing N (by omega)
    have h2 := mul_le_mul_of_nonneg_left hll hCS.le
    linarith
  by_cases hw : wTl N Pm Pp l ≤ l * L ^ (γ + 1 / 2)
  · -- case (1)
    have h1 := hN₁ N hNN₁ hEven Pm Pp l hPm hPmp hPp hl hlP hw J hJ
    refine le_trans h1 ?_
    apply mul_le_mul_of_nonneg_right _ hw0
    apply mul_le_mul_of_nonneg_right _ hpγ
    have : 0 ≤ 2 * (Cs + 1) * CS + 2 * (2 + 2 ^ k * CS) := by positivity
    linarith
  · push_neg at hw
    have hrest : 0 ≤ C₁ * L ^ (-γ) * wTl N Pm Pp l := by positivity
    by_cases hlN : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ l
    · -- case (2)
      have h105 := hN5 N hNN5 hEven h3
      have hsum : ∑ a ∈ A, Sa N a / (a : ℝ) ≤ 2 * Sing N := by
        have e := filter_eq_Aset N k B hL
          (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
            ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ (Finset.Icc 1 N).filter
              (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧
                Real.log (N : ℝ) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) < (ℓ : ℝ) ∧
                (ℓ : ℝ) ≤ Real.log (N : ℝ) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B)))).card = 1))
          (fun a => Iff.rfl)
        simp only at h105
        rw [e] at h105
        have hm : |(∑ a ∈ A, Sa N a / (a : ℝ)) - (Real.log 2) ^ k * Sing N| ≤
            C5 * L ^ (-(1 : ℝ)) * (Real.log 2) ^ k * Sing N := h105
        have hS0 : 0 ≤ Sing N := (Sing_pos N).le
        have hl2 : (Real.log 2) ^ k ≤ 1 := by
          apply pow_le_one₀ (Real.log_nonneg (by norm_num))
          have := Real.log_two_lt_d9
          linarith
        have hl20 : 0 ≤ (Real.log 2) ^ k := pow_nonneg (Real.log_nonneg (by norm_num)) k
        have hCL : C5 * L ^ (-(1 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hL]
          exact hC5L
        have hq : (Real.log 2) ^ k * Sing N ≤ Sing N := by nlinarith
        have := (abs_le.mp hm).2
        have h4 : C5 * L ^ (-(1 : ℝ)) * (Real.log 2) ^ k * Sing N ≤ Sing N := by
          have h5 : C5 * L ^ (-(1 : ℝ)) * ((Real.log 2) ^ k * Sing N) ≤ 1 * Sing N := by
            apply mul_le_mul hCL hq (by positivity) (by norm_num)
          linarith
        linarith
      have h2 := case2_bound N k B Cs CS γ hCs hCS hL (fun a ha => hNs N hNNs hEven a ha) hAdm
        hsum hSing' Pm Pp l hPm hPp hlP J hJ hlN hw
      refine le_trans h2 ?_
      apply mul_le_mul_of_nonneg_right _ hw0
      apply mul_le_mul_of_nonneg_right _ hpγ
      have : 0 ≤ C₁ + 2 * (2 + 2 ^ k * CS) := by positivity
      linarith
    · -- case (3)
      push_neg at hlN
      have hcardA : (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
        set E := Real.exp (2 * (k : ℝ) * L ^ ((1 : ℝ) / 2))
        have hsub : A ⊆ Finset.Icc 1 (Nat.floor E) := by
          intro a ha
          obtain ⟨_, h2, h3'⟩ := aset_facts N k B hB2 h3 hL2 hfam a ha
          exact Finset.mem_Icc.mpr ⟨h2, Nat.le_floor h3'⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
        have h2 : ((Nat.floor E : ℕ) : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
        have h3' : E ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
          rw [Real.rpow_def_of_pos hNpos]
          apply Real.exp_le_exp.mpr
          have : 0 ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hL.le _
          linarith
        calc (A.card : ℝ) ≤ ((Nat.floor E : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ _ := le_trans h2 h3'
      have hSing2 : Sing N ≤ CS * L ^ 2 := by
        have : L ^ ((1 : ℝ) / 2) ≤ L ^ 2 := by
          rw [show (L ^ 2 : ℝ) = L ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have h2 := mul_le_mul_of_nonneg_left this hCS.le
        linarith
      have hG7' : L ^ 2 * L ^ γ ≤ (N : ℝ) ^ ((1 : ℝ) / 25) := by
        have e : L ^ (2 + γ) = L ^ 2 * L ^ γ := by
          rw [Real.rpow_add hL, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [← e]; exact hG7
      have h3c := case3_bound N k B CS γ hCS hN1 hL1 hAdm hcardA hSing2 hG7' Pm Pp l hPm hPp hl
        hlP J hJ hlN.le
      refine le_trans h3c ?_
      apply mul_le_mul_of_nonneg_right _ hw0
      apply mul_le_mul_of_nonneg_right _ hpγ
      have : 0 ≤ C₁ + 2 * (Cs + 1) * CS := by positivity
      linarith

end KcThm114
