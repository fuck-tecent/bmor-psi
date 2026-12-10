import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SliceBoundEulerWeighted
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.BeyondPbCltCommon

namespace KcSliceTvTail

open Finset
noncomputable section

def weight (u L : ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ antidiagonal i, L ^ a.1 / (a.1.factorial : ℝ) / u ^ a.2

set_option maxHeartbeats 1000000 in
lemma weight_part {u L : ℝ} (hu : 0 < u) (hL : 0 ≤ L) {i k s : ℕ}
    (h : k + s = i) : L ^ k / (k.factorial : ℝ) ≤ weight u L i * u ^ s := by
  rw [← div_le_iff₀ (pow_pos hu s)]
  let term (a : ℕ × ℕ) := L ^ a.1 / (a.1.factorial : ℝ) / u ^ a.2
  have hn (a : ℕ × ℕ) (_ha : a ∈ antidiagonal i) : 0 ≤ term a :=
    div_nonneg (div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _)) (pow_nonneg hu.le _)
  have hm : (k,s) ∈ antidiagonal i := mem_antidiagonal.mpr h
  change term (k,s) ≤ ∑ a ∈ antidiagonal i, term a
  exact Finset.single_le_sum (f := term) hn hm

lemma weight_nonneg {u L : ℝ} (hu : 0 < u) (hL : 0 ≤ L) (i : ℕ) : 0 ≤ weight u L i :=
  sum_nonneg fun a _ => by positivity

lemma wt_lower (P Q u L L2 w x : ℝ) (hP : 0 < P) (hu : 0 < u)
    (hL : 0 < L) (hL2 : 0 ≤ L2) (hx : 0 ≤ x)
    (hPQ : P ≤ Q) (huQ : u ≤ Q) (hw : 1 ≤ w) (h i : ℕ) :
    (x / L ^ 2) * (Q ^ (h + i))⁻¹ ≤
      (w * x / (P ^ h * L ^ 2)) * weight u L2 i := by
  have hQ : 0 < Q := hP.trans_le hPQ
  have hden : P ^ h * u ^ i ≤ Q ^ (h + i) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hP.le hPQ h) (pow_le_pow_left₀ hu.le huQ i)
      (pow_nonneg hu.le _) (pow_nonneg hQ.le _)
  have hi : (u ^ i)⁻¹ ≤ weight u L2 i := by
    rw [← one_div, div_le_iff₀ (pow_pos hu i)]
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
      (weight_part hu hL2 (k := 0) (s := i) (Nat.zero_add i))
  calc
    _ ≤ (x / L ^ 2) * (P ^ h * u ^ i)⁻¹ :=
      mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr hden) (by positivity)
    _ = (x / (P ^ h * L ^ 2)) * (u ^ i)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx hw) (by positivity))
      hi (by positivity) (div_nonneg (mul_nonneg (by linarith) hx) (by positivity))

open KcSieve KcSlice

lemma wt_bound (P : ℕ) (hP : 3 ≤ P) (u L2 : ℝ) (hu : 0 < u) (hL2 : 0 ≤ L2)
    (h i s : ℕ) (hs : 2 * s ≤ i) :
    tS P L2 (h + i - 2 * s) h ≤
      (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) * ((P : ℝ) ^ h)⁻¹ *
        weight u L2 i * u ^ (2 * s) := by
  have he : h + i - 2 * s - h = i - 2 * s := by omega
  unfold tS
  rw [he]
  have hw : 0 ≤ (if h = 0 then (1 : ℝ) else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
    have hg := g_ge_one P hP
    split_ifs <;> linarith
  have hh := mul_le_mul_of_nonneg_left
    (weight_part hu hL2 (Nat.sub_add_cancel hs))
    (mul_nonneg hw (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg P) h)))
  convert hh using 1 <;> ring

-- Adapted from KcOmegaSliceBound.Pointwise and Core by aaronzhu-dev.
set_option maxHeartbeats 1000000 in
theorem wt_pointwise (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (K1 c C u : ℝ) (hK1 : 0 < K1) (hc : 1 ≤ c) (hu : 0 < u)
    (hH : ∀ k a Y : ℕ, 1 ≤ a → Nat.Coprime a b.natAbs →
      ((Nf b a (k+1) Y).card : ℝ) ≤ K1 * CentralSelberg.singular a * (Y:ℝ) /
        (Real.log ((Y:ℝ) + 16))^2 * (Real.log (Real.log ((Y:ℝ) + 16)) + c)^k / (k.factorial : ℝ))
    (x h i Q T d : ℕ) (hQP : Pb b ≤ Q) (hQ1 : 1 ≤ Q) (hT : 1 ≤ T)
    (hTsqrt : T = Nat.sqrt (Nat.sqrt x))
    (hxβ : b.natAbs + 16 ≤ x) (hL2 : 0 < Real.log (Real.log (x : ℝ)))
    (hrC : ((h + i : ℕ) : ℝ) ≤ C * Real.log (Real.log (x : ℝ)))
    (hd : d ∈ Dset b x) :
    let A := 8 * K1 * Real.exp ((c + 1) * C)
    let B := ((if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) * (x : ℝ) /
      ((Pb b : ℝ) ^ h * (Real.log (x : ℝ)) ^ 2)) * weight u (Real.log (Real.log (x : ℝ))) i
    ((Bset b x (h + i) h d).card : ℝ) ≤
      A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
      (if d ≤ T then (1 : ℝ) else 0) +
      ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ)) := by
  classical
  intro A B
  obtain ⟨hdI, hdc, hdP⟩ := Finset.mem_filter.mp hd
  have hd1 := (Finset.mem_Icc.mp hdI).1
  have hd0 : d ≠ 0 := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hP3 := Pb_ge_three b hb hbe
  have hPp := (Pb_mem b hb).1
  have hwh : 0 ≤ (if h = 0 then (1 : ℝ) else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) := by
    have hg := g_ge_one (Pb b) hP3
    split_ifs <;> linarith
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by have := weight_nonneg hu hL2.le i; dsimp only [B]; positivity
  have hU1 : 0 ≤ A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := by
    have hh := CentralSelberg.singular_one_le d
    positivity
  have hU2 : (0 : ℝ) ≤ (if d ≤ T then 1 else 0) := by split_ifs <;> norm_num
  have hU3 : 0 ≤ ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ)) := by positivity
  by_cases hTd : d * Q ^ (h + i) ≤ T
  · have hdT : d ≤ T := (Nat.le_mul_of_pos_right d (pow_pos hQ1 (h + i))).trans hTd
    by_cases hle : h + 2 * ArithmeticFunction.cardFactors d ≤ h + i
    · have h1 := B_main b hb x (h + i) h d hd0 hle
      have hTP : d * (Pb b) ^ (h + i) ≤ T :=
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hQP (h + i))).trans hTd
      have h2 := main_term_rho b hb hbe K1 c C hK1 hc hH x (h + i) h d
        (CentralSelberg.singular d) le_rfl hxβ hL2 hrC hd0 hdc hdP
      have hs := wt_bound (Pb b) hP3 u _ hu hL2.le h i (ArithmeticFunction.cardFactors d) (by omega)
      have h2' : ((Bset b x (h + i) h d).card : ℝ) ≤
          A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) := by
        have h2a := h2 (by rw [← hTsqrt]; exact hTP) hle
        have hs0 := CentralSelberg.singular_one_le d
        have hm := mul_le_mul_of_nonneg_left hs
          (show 0 ≤ 8 * K1 * Real.exp ((c+1) * C) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
            (CentralSelberg.singular d / (d : ℝ) ^ 2) by positivity)
        have h1r : ((Bset b x (h + i) h d).card : ℝ) ≤
            ((Nf b ((Pb b)^h * (d*d)) (h + i - h - 2 * ArithmeticFunction.cardFactors d + 1)
              ((x + b.natAbs) / ((Pb b)^h * (d*d)))).card : ℝ) := by exact_mod_cast h1
        have hh := h1r.trans (h2a.trans hm)
        convert hh using 1 <;> dsimp only [A, B] <;> ring
      linarith
    · have h1 := B_one b hb x (h + i) h d hd0 (not_le.mp hle)
      have h1r : ((Bset b x (h + i) h d).card : ℝ) ≤ 1 := by exact_mod_cast h1
      rw [if_pos hdT]
      linarith
  · have h1 := B_triv b hb x (h + i) h d hd0
    have h1r : ((Bset b x (h + i) h d).card : ℝ) ≤ (((x + b.natAbs) / (d * d) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : (((x + b.natAbs) / (d * d) : ℕ) : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) := Nat.cast_div_le
    have hTd' : (T : ℝ) < (d : ℝ) * (Q : ℝ) ^ (h + i) := by exact_mod_cast (not_le.mp hTd)
    have h5 : 1 / (d : ℝ) ≤ (Q : ℝ) ^ (h + i) / (T : ℝ) := by
      rw [div_le_div_iff₀ hdr hTr]
      linarith
    have h6 : ((x + b.natAbs : ℕ) : ℝ) / ((d * d : ℕ) : ℝ) =
        ((x + b.natAbs : ℕ) : ℝ) * (1 / (d : ℝ)) * (1 / (d : ℝ)) := by push_cast; field_simp
    have h7 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (x + b.natAbs))) (by positivity : 0 ≤ 1 / (d : ℝ))
    rw [← h6] at h7
    linarith

set_option maxHeartbeats 2000000 in
theorem wt_integer (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (C u : ℝ) (hC : 1 ≤ C) (hu : 0 < u) (huP : u < (Pnext b : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      ∀ h i : ℕ, (h : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) →
        (i : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) →
        ((sliceSet b x h i).card : ℝ) ≤
          K * (((if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)) * (x : ℝ) /
            ((Pb b : ℝ) ^ h * (Real.log (x : ℝ)) ^ 2)) *
            weight u (Real.log (Real.log (x : ℝ))) i) := by
  classical
  obtain ⟨K1, hK1, c, hc, hH⟩ := hardy b hb hbe
  obtain ⟨M, hM, hEu⟩ := weighted_euler b hb u hu huP
  let Q : ℕ := max (Pb b) (Nat.ceil u)
  have hQP : Pb b ≤ Q := le_max_left _ _
  have hQu : u ≤ (Q : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast le_max_right (Pb b) (Nat.ceil u))
  have hP3 := Pb_ge_three b hb hbe
  have hQ3 : 3 ≤ Q := hP3.trans hQP
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨x0, hx0⟩ := big b.natAbs Q hQ3 (2 * C) (by linarith)
  let A : ℝ := 8 * K1 * Real.exp ((c + 1) * (2 * C))
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A * M + 3, by positivity, x0, ?_⟩
  intro x hx h i hh hi
  obtain ⟨hxβ, hbig⟩ := hx0 x hx
  have hxr : (16 : ℝ) ≤ x := by exact_mod_cast (show 16 ≤ x by omega)
  have hxpos : (0 : ℝ) < x := by linarith
  have hβx : (b.natAbs : ℝ) + 16 ≤ x := by exact_mod_cast hxβ
  have hlog16 : Real.log 16 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hxr
  have hL1 : 1 ≤ Real.log (x : ℝ) := by linarith [log_sixteen_gt]
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hL2 : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos (by linarith [log_sixteen_gt])
  have hrC : ((h + i : ℕ) : ℝ) ≤ (2 * C) * Real.log (Real.log (x : ℝ)) := by push_cast; linarith
  have hBIG := hbig (h + i) hrC
  let T := Nat.sqrt (Nat.sqrt x)
  have hR1 : (1 : ℝ) ≤ (Q : ℝ) ^ (h + i) := one_le_pow₀ (by exact_mod_cast hQ1)
  have hT1 : (1 : ℝ) ≤ T := by
    have hL4 : (1 : ℝ) ≤ Real.log (x : ℝ) ^ 4 := one_le_pow₀ hL1
    have hR2 : (1 : ℝ) ≤ ((Q : ℝ) ^ (h + i)) ^ 2 := one_le_pow₀ hR1
    calc
      (1 : ℝ) ≤ 8 * ((b.natAbs : ℝ) + 1) * (2 * C + 2) := by
          have hβ0 : (0 : ℝ) ≤ b.natAbs := Nat.cast_nonneg b.natAbs
          nlinarith
      _ ≤ 8 * ((b.natAbs : ℝ) + 1) * (2 * C + 2) * Real.log (x : ℝ) ^ 4 :=
          le_mul_of_one_le_right (by positivity) hL4
      _ ≤ 8 * ((b.natAbs : ℝ) + 1) * (2 * C + 2) * Real.log (x : ℝ) ^ 4 * ((Q : ℝ) ^ (h + i)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hR2
      _ ≤ _ := hBIG
  have hTnat : 1 ≤ T := by exact_mod_cast hT1
  have hT4 : (T : ℝ) ^ 4 ≤ x := by
    have hTT : Nat.sqrt (Nat.sqrt x) ^ 2 ≤ Nat.sqrt x := Nat.sqrt_le' (Nat.sqrt x)
    have hSS : Nat.sqrt x ^ 2 ≤ x := Nat.sqrt_le' x
    have hn : T ^ 4 ≤ x := by
      calc
        T ^ 4 = (Nat.sqrt (Nat.sqrt x) ^ 2) ^ 2 := by dsimp only [T]; ring
        _ ≤ (Nat.sqrt x) ^ 2 := Nat.pow_le_pow_left hTT 2
        _ ≤ x := hSS
    exact_mod_cast hn
  let w : ℝ := if h = 0 then 1 else ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2)
  have hw : 1 ≤ w := by
    have hg := g_ge_one (Pb b) hP3
    dsimp only [w]
    split_ifs <;> linarith
  let B : ℝ := (w * (x : ℝ) / ((Pb b : ℝ) ^ h * (Real.log (x : ℝ)) ^ 2)) *
    weight u (Real.log (Real.log (x : ℝ))) i
  have hB : 0 ≤ B := by have := weight_nonneg hu hL2.le i; dsimp only [B]; positivity
  have hpt : ∀ d ∈ Dset b x,
      ((Bset b x (h + i) h d).card : ℝ) ≤
        A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
        (if d ≤ T then (1 : ℝ) else 0) +
        ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ)) := by
    intro d hd
    exact wt_pointwise b hb hbe K1 c (2 * C) u hK1 hc hu hH x h i Q T d hQP hQ1 hTnat rfl hxβ hL2 hrC hd
  have hDsub : Dset b x ⊆ Finset.Icc 1 (x + b.natAbs) := Finset.filter_subset _ _
  have hcnt := cnt_le (Dset b x) (x + b.natAbs) T hDsub
  have hharm := harm_le (Dset b x) (x + b.natAbs) hDsub
  have hsum : (∑ d ∈ Dset b x, ((Bset b x (h + i) h d).card : ℝ)) ≤
      A * B * M + (T : ℝ) +
        ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) *
          (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ d ∈ Dset b x,
        (A * B * (CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
        (if d ≤ T then (1 : ℝ) else 0) +
        ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) * (1 / (d : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = A * B * (∑ d ∈ Dset b x,
          CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2) +
          (∑ d ∈ Dset b x, (if d ≤ T then (1 : ℝ) else 0)) +
          ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) *
            (∑ d ∈ Dset b x, 1 / (d : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          · exact hEu x
  have hNle : ((x + b.natAbs : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by push_cast; linarith
  have hN1 : (1 : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) := by push_cast; linarith
  have hlogN0 : 0 ≤ Real.log ((x + b.natAbs : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlogN : Real.log ((x + b.natAbs : ℕ) : ℝ) ≤ 1 + Real.log (x : ℝ) := by
    have hh := Real.log_le_log (by linarith : (0 : ℝ) < ((x + b.natAbs : ℕ) : ℝ)) hNle
    rw [Real.log_mul (by norm_num) hxpos.ne'] at hh
    linarith [Real.log_two_lt_d9]
  have hrL : ((h + i : ℕ) : ℝ) + 2 ≤ (2 * C + 2) * Real.log (x : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos hLpos
    nlinarith
  have hJ := junk_le ((b.natAbs : ℝ) + 1) (2 * C + 2) (Real.log (x : ℝ))
    ((Q : ℝ) ^ (h + i)) (T : ℝ) (x : ℝ) (((h + i : ℕ) : ℝ) + 2)
    ((x + b.natAbs : ℕ) : ℝ) (1 + Real.log ((x + b.natAbs : ℕ) : ℝ))
    (by have hβ0 : (0 : ℝ) ≤ b.natAbs := Nat.cast_nonneg b.natAbs; linarith) (by linarith) hL1 hR1 hT1 hxpos
    (by positivity) (by positivity) (by linarith) hBIG hT4 hrL hNle (by linarith)
  have hsmall : ((x : ℝ) / Real.log (x : ℝ) ^ 2) * ((Q : ℝ) ^ (h + i))⁻¹ ≤ B :=
    wt_lower (Pb b : ℝ) (Q : ℝ) u (Real.log (x : ℝ)) (Real.log (Real.log (x : ℝ)))
      w (x : ℝ) (by have := (Pb_mem b hb).1.pos; exact_mod_cast this) hu hLpos hL2.le
      (Nat.cast_nonneg x) (by exact_mod_cast hQP) hQu hw h i
  have hcov : ((sliceSet b x h i).card : ℝ) ≤ (b.natAbs : ℝ) + 1 +
      ∑ d ∈ Dset b x, ((Bset b x (h + i) h d).card : ℝ) := by
    exact_mod_cast slice_cover b hb x h i
  have herr0 : 0 ≤ ((x + b.natAbs : ℕ) : ℝ) * ((Q : ℝ) ^ (h + i) / (T : ℝ)) *
      (1 + Real.log ((x + b.natAbs : ℕ) : ℝ)) := by positivity
  have hr2 : 1 ≤ ((h + i : ℕ) : ℝ) + 2 := by have h0 : (0 : ℝ) ≤ (h + i : ℕ) := Nat.cast_nonneg _; linarith
  change ((sliceSet b x h i).card : ℝ) ≤ (A * M + 3) * B
  nlinarith [mul_nonneg (by linarith : 0 ≤ ((h + i : ℕ) : ℝ) + 2 - 1) herr0,
    mul_nonneg (by linarith : 0 ≤ ((h + i : ℕ) : ℝ) + 2 - 1) (Nat.cast_nonneg T)]

open KcBeyondPbClt.PoissonClt

def geoMoment (q : ℝ) : ℝ :=
  2 * ((∑' s : ℕ, q ^ s) + ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s)

lemma geoMoment_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ geoMoment q := by
  unfold geoMoment
  positivity

set_option maxHeartbeats 2000000 in
lemma conv_tail {lam q M : ℝ} (hlam : 1 ≤ lam) (hq : 0 ≤ q) (hq1 : q < 1)
    (hM : 0 < M) (r : ℕ) (S : Finset ℕ) (hr : ∀ i ∈ S, i ≤ r)
    (hfar : ∀ i ∈ S, M * Real.sqrt lam ≤ |(i : ℝ) - lam|) :
    (∑ i ∈ S, ∑ a ∈ antidiagonal i, poissonProb lam a.1 * q ^ a.2) ≤
      geoMoment q / M ^ 2 := by
  classical
  have hl0 : 0 ≤ lam := by linarith
  let w (a : ℕ × ℕ) := poissonProb lam a.1 * q ^ a.2
  let f (a : ℕ × ℕ) := 2 * (((a.1 : ℝ) - lam)^2 * poissonProb lam a.1 * q^a.2 +
    poissonProb lam a.1 * ((a.2 : ℝ)^2 * q^a.2))
  have hf (a : ℕ × ℕ) : 0 ≤ f a := by
    have := poissonProb_nonneg hl0 a.1
    dsimp only [f]; positivity
  have hone (i : ℕ) (hi : i ∈ S) (a : ℕ × ℕ) (ha : a ∈ antidiagonal i) :
      M^2 * lam * w a ≤ f a := by
    have har := mem_antidiagonal.mp ha
    have har' : (i : ℝ) = (a.1 : ℝ) + a.2 := by exact_mod_cast har.symm
    have hb := pow_le_pow_left₀ (mul_nonneg hM.le (Real.sqrt_nonneg _)) (hfar i hi) 2
    rw [mul_pow, Real.sq_sqrt hl0, sq_abs, har'] at hb
    have hc : M ^ 2 * lam ≤ 2 * (((a.1 : ℝ) - lam) ^ 2 + (a.2 : ℝ) ^ 2) := by
      nlinarith only [hb, sq_nonneg ((a.1 : ℝ) - lam - a.2)]
    have hw : 0 ≤ w a := mul_nonneg (poissonProb_nonneg hl0 _) (pow_nonneg hq _)
    exact (mul_le_mul_of_nonneg_right hc hw).trans_eq (by dsimp only [f,w]; ring)
  let T := range (r + 1)
  have hsub : S.biUnion antidiagonal ⊆ T ×ˢ T := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
    have hai := mem_antidiagonal.mp ha
    have hir := hr i hi
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hdis : (↑S : Set ℕ).PairwiseDisjoint (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a hai haj
    exact hij ((mem_antidiagonal.mp hai).symm.trans (mem_antidiagonal.mp haj))
  have hle : (M^2 * lam) * (∑ i ∈ S, ∑ a ∈ antidiagonal i, w a) ≤
      ∑ a ∈ T ×ˢ T, f a := by
    calc
      _ = ∑ i ∈ S, ∑ a ∈ antidiagonal i, (M^2 * lam) * w a := by simp only [mul_sum]
      _ ≤ ∑ i ∈ S, ∑ a ∈ antidiagonal i, f a :=
        sum_le_sum fun i hi => sum_le_sum (hone i hi)
      _ = ∑ a ∈ S.biUnion antidiagonal, f a := (sum_biUnion hdis).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hf a
  have hgeo := (summable_geometric_of_lt_one hq hq1).sum_le_tsum T (fun _ _ => pow_nonneg hq _)
  have hqn : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  have hg2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hqn).sum_le_tsum T
    (fun k _ => mul_nonneg (sq_nonneg (k:ℝ)) (pow_nonneg hq k))
  have hsq := (hasSum_poisson_sq_dev lam).summable.sum_le_tsum T
    (fun k _ => mul_nonneg (sq_nonneg _) (poissonProb_nonneg hl0 k))
  rw [tsum_poisson_sq_dev] at hsq
  have hpr := sum_poissonProb_le_one hl0 T
  have hprod :
      (∑ a ∈ T ×ˢ T, f a) = 2 * (
        (∑ k ∈ T, ((k:ℝ)-lam)^2 * poissonProb lam k) * (∑ s ∈ T, q ^ s) +
        (∑ k ∈ T, poissonProb lam k) * (∑ s ∈ T, (s:ℝ)^2 * q ^ s)) := by
    simp only [f, sum_product, mul_sum, sum_mul, sum_add_distrib, mul_add, mul_assoc]
    apply congrArg₂ (· + ·) <;> apply sum_comm
  have hA := mul_le_mul hsq hgeo (sum_nonneg fun _ _ => pow_nonneg hq _) hl0
  have hB := mul_le_mul hpr hg2
    (sum_nonneg fun k _ => mul_nonneg (sq_nonneg (k:ℝ)) (pow_nonneg hq k)) zero_le_one
  have hB2 : (∑' s : ℕ, (s : ℝ)^2 * q^s) ≤ lam * (∑' s : ℕ, (s : ℝ)^2 * q^s) :=
    le_mul_of_one_le_left (tsum_nonneg fun _ => by positivity) hlam
  rw [hprod] at hle
  rw [le_div_iff₀ (sq_pos_of_pos hM)]
  change (∑ i ∈ S, ∑ a ∈ antidiagonal i, w a) * M^2 ≤ _
  apply le_of_mul_le_mul_right (a := lam) _ (by linarith : 0 < lam)
  unfold geoMoment
  nlinarith only [hle, hA, hB, hB2]

lemma slice_le (b : ℤ) (hb : b ≠ 0) (x h i : ℕ) :
    KcBeyondPbClt.sliceCount b h i x ≤ (KcSlice.sliceSet b x h i).card := by
  classical
  apply card_le_card
  intro p hp
  obtain ⟨hpx, hpr, hv, hΩ⟩ := mem_filter.mp hp
  let n := KcSatheShift.shiftNat b p
  let P := KcSieve.Pb b
  change n.factorization P = h at hv
  change ArithmeticFunction.cardFactors n = h + i + 1 at hΩ
  have hn : n ≠ 0 := by
    intro he
    rw [he, ArithmeticFunction.cardFactors_zero] at hΩ
    omega
  have hne : (p:ℤ) ≠ b := by
    change ((p:ℤ)-b).natAbs ≠ 0 at hn
    exact sub_ne_zero.mp (Int.natAbs_ne_zero.mp hn)
  have hP := (KcSieve.Pb_mem b hb).1
  have hdiv : P ^ h ∣ n := hv ▸ Nat.ordProj_dvd n P
  have hprod : P ^ h * (n / P ^ h) = n := Nat.mul_div_cancel' hdiv
  have hm : n / P ^ h ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hprod
    exact hn hprod.symm
  have hcount := congrArg ArithmeticFunction.cardFactors hprod
  rw [ArithmeticFunction.cardFactors_mul (pow_pos hP.pos h).ne' hm,
    ArithmeticFunction.cardFactors_apply_prime_pow hP, hΩ] at hcount
  exact mem_filter.mpr ⟨hpx,hpr,hne,hv, show ArithmeticFunction.cardFactors (n / P ^ h) = i+1 by omega⟩

lemma tilt_identity {P u L : ℝ} {i : ℕ} (hP : 0 < P) (hu : 0 < u) :
    weight u L i =
      Real.exp (P*L) / P^i *
        (∑ a ∈ antidiagonal i, poissonProb (P*L) a.1 * (P/u)^a.2) := by
  unfold weight
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  have he : P ^ i = P ^ a.1 * P ^ a.2 := by rw [← mem_antidiagonal.mp ha, pow_add]
  rw [he, poissonProb, Real.exp_neg, mul_pow, div_pow]
  field_simp

lemma tail_estimate (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → ∀ r : ℕ,
    (r:ℝ) ≤ C * Real.log (Real.log (x:ℝ)) → ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
    (∀ i ∈ S, i ≤ r) →
    (∀ i ∈ S, M * Real.sqrt ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x:ℝ))) ≤
      |(i:ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x:ℝ))|) →
    (∑ i ∈ S, (KcBeyondPbClt.sliceCount b (r-i) i x : ℝ)) ≤ (K / M^2) *
      ((x:ℝ) * Real.log (x:ℝ) ^ (KcSatheShift.Pb b-2) / (KcSatheShift.Pb b:ℝ)^r) := by
  classical
  let P := KcSieve.Pb b
  let u : ℝ := (P:ℝ) + 1/2
  let q : ℝ := (P:ℝ) / u
  let g := ((P:ℝ) - 1)/((P:ℝ) - 2)
  have hP3 : 3 ≤ P := KcSieve.Pb_ge_three b hb hbe
  have hP3r : (3:ℝ) ≤ P := by exact_mod_cast hP3
  have hP : 0 < (P:ℝ) := by linarith
  have hu : 0 < u := by dsimp only [u]; positivity
  have hq : 0 < q := div_pos hP hu
  have hq1 : q < 1 := (div_lt_one hu).mpr (by dsimp only [u]; linarith)
  have hgn : 1 ≤ g := KcSieve.g_ge_one P hP3
  have hgapN : P + 1 ≤ Pnext b := (Pnext_mem b hb).2.1
  have hgapR : (P:ℝ) + 1 ≤ (Pnext b:ℝ) := by exact_mod_cast hgapN
  obtain ⟨A,hA,x1,hbound⟩ := wt_integer b hb hbe C u hC hu (by dsimp only [u]; linarith)
  have hev : Filter.Tendsto (fun x : ℕ => Real.log (Real.log (x:ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨x2,hx2⟩ := Filter.eventually_atTop.mp (hev.eventually_ge_atTop 1)
  let B := A * g
  have hB : 0 < B := mul_pos hA (by linarith)
  refine ⟨B * (geoMoment q + 1), mul_pos hB (by linarith [geoMoment_nonneg hq.le]),
    max 16 (max x1 x2), ?_⟩
  intro x hx r hr M hM S hs hfar
  have h1 : x1 ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have h2 : x2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx16 : 16 ≤ x := le_trans (le_max_left _ _) hx
  let L := Real.log (x:ℝ)
  let L2 := Real.log L
  let μ : ℝ := (P:ℝ) * L2
  let D := (x:ℝ) * L ^ (P-2) / (P:ℝ)^r
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hL2 : 1 ≤ L2 := hx2 x h2
  have hμ : 1 ≤ μ := one_le_mul_of_one_le_of_one_le (by linarith) hL2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hexp : Real.exp μ = L ^ P := by
    dsimp only [μ,L2]
    rw [mul_comm, Real.exp_mul, Real.exp_log hL, Real.rpow_natCast]
  let mass (i : ℕ) := ∑ a ∈ antidiagonal i, poissonProb μ a.1 * q^a.2
  have hlow (i : ℕ) (hir : i ≤ r) :
      (KcBeyondPbClt.sliceCount b (r-i) i x : ℝ) ≤ (B*D) * mass i := by
    let h := r-i
    have hh : h + i = r := Nat.sub_add_cancel hir
    have hh' : h ≤ r := Nat.sub_le _ _
    have hN := (Nat.cast_le (α := ℝ)).mpr (slice_le b hb x h i)
    have hc := hbound x h1 h i ((Nat.cast_le.mpr hh').trans hr) ((Nat.cast_le.mpr hir).trans hr)
    have hw : (if h = 0 then (1:ℝ) else g) ≤ g := by split_ifs <;> first | exact le_rfl | exact hgn
    have hreplace := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg x))
          (show 0 ≤ (P:ℝ)^h * L^2 by positivity))
        (weight_nonneg hu (by linarith : 0 ≤ L2) i)) hA.le
    have hPr : (P:ℝ)^r = (P:ℝ)^h * (P:ℝ)^i := by rw [← hh, pow_add]
    have hLp : L^P = L^(P-2) * L^2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc
      _ ≤ A * ((g * (x:ℝ) / ((P:ℝ)^h * L^2)) * weight u L2 i) := (hN.trans hc).trans hreplace
      _ = _ := by
        rw [tilt_identity hP hu]
        change A * (g * (x:ℝ) / ((P:ℝ)^h * L^2) * (Real.exp μ / (P:ℝ)^i * mass i)) =
          B * D * mass i
        dsimp only [B,D]
        rw [hexp,hPr,hLp]
        field_simp
  have hm := conv_tail hμ hq.le hq1 hM r S hs hfar
  change (∑ i ∈ S, mass i) ≤ geoMoment q / M ^ 2 at hm
  calc
    _ ≤ ∑ i ∈ S, B * D * mass i := sum_le_sum fun i hi => hlow i (hs i hi)
    _ = B * D * (∑ i ∈ S, mass i) := (mul_sum ..).symm
    _ ≤ B * D * (geoMoment q / M^2) := mul_le_mul_of_nonneg_left hm (mul_nonneg hB.le hD)
    _ ≤ B * (geoMoment q + 1) / M^2 * D := by
      have he : B * D * (geoMoment q / M^2) = B * geoMoment q / M^2 * D := by ring
      rw [he]
      gcongr
      linarith

end
end KcSliceTvTail
