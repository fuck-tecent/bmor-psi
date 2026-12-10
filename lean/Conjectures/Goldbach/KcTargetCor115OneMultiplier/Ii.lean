import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Basic
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Facts

/-! Theorem 1.14(ii) (exceptional set, all intervals at once) from the strong form of the first
assertion `SupStrongStmt` and the sieve bound `SieveUpperStmt`; proof of Theorem 1.14 in the
paper, part (ii).  Owner KPC (block cor115). -/

namespace KcCor115

open KcThm114

open Finset

/-- Theorem 1.14(ii), internal form (monotone in the mark exponent). -/
def Thm114iiStmt : Prop :=
  Hyp11w → ∀ γ : ℝ, 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
    ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ σ : ℝ, 0 < σ → σ < γ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        ∃ E : Finset ℕ, E ⊆ Aset N k (stdLam N B) ∧
          ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤
            C * Real.log (N : ℝ) ^ (-(γ - σ)) * Real.log (Real.log (N : ℝ)) ^ 2 ∧
          ∀ a ∈ Aset N k (stdLam N B), a ∉ E →
            ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) → 1 ≤ y - x →
              |Delta N a x y| ≤ Real.log (N : ℝ) ^ (-σ) * Sa N a / (a : ℝ) *
                ((N : ℝ) * min y ((N : ℝ) - x)) ^ ((1 : ℝ) / 4) * Real.sqrt (y - x)

namespace C115

/-! Helpers adapted from KTd's `Sec10/Elem/Sieve/Upper.lean` and `Reduce.lean` (copied so that
this file does not depend on the sieve files). -/

lemma rsum_index_facts {N a p : ℕ} {x y : ℝ}
    (hp : p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))) :
    1 ≤ p ∧ p ≤ N ∧ p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a * ((N - p) / a) = N - p ∧
      ((N - p) / a).Prime := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, Nat.mul_div_cancel' h6, h7⟩

/-- The facts on a multiplier of `A♭_N` used here. -/
lemma aset_facts (N k : ℕ) (B : ℝ) (hB : 2 ≤ B) (hN3 : 3 ≤ N)
    (hL2 : 2 ≤ Real.log (N : ℝ))
    (hfam : (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log (Real.log (N : ℝ)) ≤
      Real.log (N : ℝ) ^ ((1 : ℝ) / 2))
    (a : ℕ) (ha : a ∈ Aset N k (stdLam N B)) :
    (∀ p ∈ a.primeFactors, 2 < p) ∧ 1 ≤ a ∧
      (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log (N : ℝ) ^ ((1 : ℝ) / 2)) := by
  classical
  set lam := stdLam N B with hlam
  have hBpos : 0 < B := by linarith
  have hF : KcThm26.Family N k lam B ((1 : ℝ) / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hlam, stdLam, Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
      exact le_rfl
    · exact hfam
    · intro i _ _
      simp only [hlam, stdLam]
      have e : (((i + 1 : ℕ) : ℝ) - 1) = ((i : ℝ) - 1) + 1 := by push_cast; ring
      rw [e, Real.rpow_add_one (by norm_num : (7 : ℝ) ≠ 0)]
      apply le_of_eq
      ring
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF hBpos hN3 hij
  have hmemA := Finset.mem_filter.mp ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp hmemA.1).1
  have haY : a ∈ KcThm26.AY N k lam a := by
    unfold KcThm26.AY
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hmemA.2⟩
  obtain ⟨_, _, _, hmem, hbd⟩ := KcThm26.MinRed.AY_mem_facts hF hBpos hN3 hdisj haY
  refine ⟨?_, ha1, hbd⟩
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpa := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, hi⟩ := hmem p hpp hpa
  have hb := (KcThm26.MinRed.mark_bounds hF hBpos hN3 hi).1
  have hlam1 : lam 1 = B * Real.log (Real.log (N : ℝ)) := by
    simp only [hlam, stdLam, Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
  have hll : Real.log 2 ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (by norm_num) hL2
  have hl2 := Real.log_two_gt_d9
  have hexp : 2 < Real.exp (lam 1) := by
    have := Real.add_one_le_exp (lam 1)
    rw [hlam1] at this ⊢
    nlinarith
  have : (2 : ℝ) < p := lt_trans hexp hb
  exact_mod_cast this

/-- `S_a(N) ≥ 2 C₂` when the prime factors of `a` exceed `2`. -/
lemma Sa_ge (N a : ℕ) (ha : ∀ p ∈ a.primeFactors, 2 < p) : 2 * twinConst ≤ Sa N a := by
  have h1 := two_twinConst_le_Sing N
  have h2 := prod_a_one_le a ha
  have htc := twinConst_pos
  unfold Sa
  nlinarith

lemma eventually_nat_of_log (P : ℝ → Prop) (h : ∀ᶠ x : ℝ in Filter.atTop, P x) :
    ∀ᶠ N : ℕ in Filter.atTop, P (Real.log (N : ℝ)) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h

lemma ev_log_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ c * x ^ ((1 : ℝ) / 2) := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) _)] at hx
  exact le_trans (le_abs_self _) hx

lemma ev_sqrt_small (k : ℝ) (_hk : 0 ≤ k) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 * k * x ^ ((1 : ℝ) / 2) ≤ x / 20 := by
  filter_upwards [Filter.eventually_ge_atTop ((40 * k) ^ 2 + 1)] with x hx
  have hx0 : 0 ≤ x := by nlinarith
  have hsq : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
    rw [← Real.rpow_add' hx0 (by norm_num)]; norm_num
  have hs0 : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hx0 _
  have hge : 40 * k ≤ x ^ ((1 : ℝ) / 2) := by
    by_contra hlt
    push Not at hlt
    have : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) < (40 * k) * (40 * k) :=
      mul_self_lt_mul_self hs0 hlt
    nlinarith
  nlinarith

/-- Nonnegativity of `R_a`. -/
lemma rsum_nonneg (N a : ℕ) (x y : ℝ) : 0 ≤ Rsum N a x y := by
  unfold Rsum
  exact Finset.sum_nonneg (fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))

/-- The trivial bound `R_a([x,y]) ≤ (y - x + 1) L²`. -/
lemma rsum_le_trivial (N a : ℕ) (_ha : 1 ≤ a) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Rsum N a x y ≤ (y - x + 1) * Real.log (N : ℝ) ^ 2 := by
  classical
  set P := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)) with hP
  have hterm : ∀ p ∈ P, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
      Real.log (N : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨h1, h2, _, _, _, _, hq⟩ := rsum_index_facts hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h1
    have hpN : (p : ℝ) ≤ N := by exact_mod_cast h2
    have hq1 : (1 : ℝ) ≤ (((N - p) / a : ℕ) : ℝ) := by exact_mod_cast hq.one_lt.le
    have hqN : (((N - p) / a : ℕ) : ℝ) ≤ N := by
      have : (N - p) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      exact_mod_cast this
    have l1 : Real.log (p : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hpN
    have l2 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by linarith) hqN
    have l1' : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have l2' : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg hq1
    rw [sq]
    exact mul_le_mul l1 l2 l2' (le_trans l1' l1)
  have hsum : Rsum N a x y ≤ (P.card : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have : Rsum N a x y = ∑ p ∈ P, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
      rfl
    rw [this]
    calc _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : P ⊆ Finset.Icc ⌈x⌉₊ ⌊y⌋₊ := by
    intro p hp
    obtain ⟨_, _, _, hxp, hpy, _, _⟩ := rsum_index_facts hp
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hxp, Nat.le_floor hpy⟩
  have hcard : (P.card : ℝ) ≤ y - x + 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h1' : (P.card : ℝ) ≤ ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    refine le_trans h1' ?_
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_trans hx hxy)
    have hce : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    by_cases hc : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1
    · rw [Nat.cast_sub hc]
      push_cast
      linarith
    · push Not at hc
      rw [Nat.sub_eq_zero_of_le hc.le]
      push_cast
      linarith
  have hL : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  calc Rsum N a x y ≤ (P.card : ℝ) * Real.log (N : ℝ) ^ 2 := hsum
    _ ≤ (y - x + 1) * Real.log (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcard hL

/-- `|Δ| ≤ R + S_a |J| / a`. -/
lemma abs_delta_le (N a : ℕ) (x y : ℝ) (hxy : x ≤ y) (hSa : 0 ≤ Sa N a) :
    |Delta N a x y| ≤ Rsum N a x y + Sa N a * (y - x) / (a : ℝ) := by
  unfold Delta
  have h1 := rsum_nonneg N a x y
  have h2 : 0 ≤ Sa N a * (y - x) / (a : ℝ) := by
    apply div_nonneg (mul_nonneg hSa (by linarith)) (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

/-- `t ≤ X^(1/4)` from `t^4 ≤ X`. -/
lemma le_rpow_quarter (t X : ℝ) (ht : 0 ≤ t) (h : t ^ 4 ≤ X) : t ≤ X ^ ((1 : ℝ) / 4) := by
  have e : t = (t ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- `(√d c)^4 = d² c^4`. -/
lemma sqrt_mul_pow_four (d c : ℝ) (hd : 0 ≤ d) : (Real.sqrt d * c) ^ 4 = d ^ 2 * c ^ 4 := by
  have : Real.sqrt d ^ 4 = d ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hd]
  rw [mul_pow, this]

/-- `(L^e)^4 = L^(4e)`. -/
lemma rpow_pow_four (L e : ℝ) (hL : 0 ≤ L) : (L ^ e) ^ 4 = L ^ (4 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  norm_num
  ring_nf

/-- Comparison of the weights in case (A): `w(T,l)/2 ≤ √d (NH)^(1/4)`. -/
lemma half_w_le (l d X Y : ℝ) (_hd : 0 ≤ d) (_hl : 0 ≤ l) (hld : l ≤ 2 * d) (hX : 0 ≤ X)
    (hXY : X ≤ 2 * Y) :
    (1 / 2) * (Real.sqrt l * X ^ ((1 : ℝ) / 4)) ≤ Real.sqrt d * Y ^ ((1 : ℝ) / 4) := by
  have hY : 0 ≤ Y := by linarith
  have h1 : Real.sqrt l ≤ Real.sqrt 2 * Real.sqrt d := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hld
  have h2 : X ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Y ^ ((1 : ℝ) / 4) := by
    rw [← Real.mul_rpow (by norm_num) hY]
    exact Real.rpow_le_rpow hX hXY (by norm_num)
  have h3 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Y ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hY _
  have hx0 : 0 ≤ X ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hX _
  have h20 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hsl : 0 ≤ Real.sqrt l := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  calc (1 / 2) * (Real.sqrt l * X ^ ((1 : ℝ) / 4))
      ≤ (1 / 2) * ((Real.sqrt 2 * Real.sqrt d) * ((2 : ℝ) ^ ((1 : ℝ) / 4) *
          Y ^ ((1 : ℝ) / 4))) := by gcongr
    _ ≤ (1 / 2) * ((Real.sqrt 2 * Real.sqrt d) * (Real.sqrt 2 * Y ^ ((1 : ℝ) / 4))) := by
          gcongr
    _ = (1 / 2) * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt d * Y ^ ((1 : ℝ) / 4)) := by ring
    _ = Real.sqrt d * Y ^ ((1 : ℝ) / 4) := by rw [h4]; ring

/-- A dyadic index: `2^i ≤ r < 2^(i+1)` for `r ≥ 1`. -/
lemma exists_dyadic (r : ℝ) (hr : 1 ≤ r) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ r ∧ r < (2 : ℝ) ^ (i + 1) := by
  have hf : ⌊r⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
    omega
  refine ⟨Nat.log 2 ⌊r⌋₊, ?_, ?_⟩
  · have h1 : 2 ^ (Nat.log 2 ⌊r⌋₊) ≤ ⌊r⌋₊ := Nat.pow_log_le_self 2 hf
    have h2 : ((2 ^ (Nat.log 2 ⌊r⌋₊) : ℕ) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact le_trans h2 (Nat.floor_le (by linarith))
  · have h1 : ⌊r⌋₊ < 2 ^ (Nat.log 2 ⌊r⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ⌊r⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊r⌋₊ + 1) := h1
    have h3 : ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊r⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have := Nat.lt_floor_add_one r
    linarith

/-- The index bound: `2^i ≤ c L^K` gives `i ≤ 2 (log c + K log L)`. -/
lemma index_le (i : ℕ) (c L K : ℝ) (hc : 1 ≤ c) (hL : 1 ≤ L) (_hK : 0 ≤ K)
    (h : (2 : ℝ) ^ i ≤ c * L ^ K) :
    (i : ℝ) ≤ 2 * (Real.log c + K * Real.log L) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have h1 := Real.log_le_log hpos h
  rw [Real.log_pow, Real.log_mul (by linarith) (by positivity),
    Real.log_rpow (by linarith)] at h1
  have h2 := Real.log_two_gt_d9
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  nlinarith

/-- The exceptional set `E'(T, l)`. -/
noncomputable def Eprime (N k : ℕ) (B σ Pm Pp l : ℝ) : Finset ℕ := by
  classical
  exact (Aset N k (stdLam N B)).filter (fun a => ∃ x y : ℝ, Pm ≤ x ∧ x ≤ y ∧ y ≤ Pp ∧
    y - x ≤ l ∧ (1 / 2) * Real.log (N : ℝ) ^ (-σ) * Sa N a * wTl N Pm Pp l / (a : ℝ) <
      |Delta N a x y|)

lemma Eprime_subset (N k : ℕ) (B σ Pm Pp l : ℝ) :
    Eprime N k B σ Pm Pp l ⊆ Aset N k (stdLam N B) := by
  classical
  unfold Eprime
  convert Finset.filter_subset _ _

lemma not_mem_Eprime (N k : ℕ) (B σ Pm Pp l : ℝ) (a : ℕ) (ha : a ∈ Aset N k (stdLam N B))
    (hn : a ∉ Eprime N k B σ Pm Pp l) (x y : ℝ) (h1 : Pm ≤ x) (h2 : x ≤ y) (h3 : y ≤ Pp)
    (h4 : y - x ≤ l) :
    |Delta N a x y| ≤
      (1 / 2) * Real.log (N : ℝ) ^ (-σ) * Sa N a * wTl N Pm Pp l / (a : ℝ) := by
  classical
  by_contra hc
  push Not at hc
  apply hn
  unfold Eprime
  exact Finset.mem_filter.mpr ⟨ha, x, y, h1, h2, h3, h4, hc⟩

/-- The mass of `E'(T, l)`. -/
lemma mass_Eprime (N k : ℕ) (B σ γ Pm Pp l C₀ c₂ : ℝ) (hL : 0 < Real.log (N : ℝ))
    (hc₂ : 0 < c₂) (hl : 0 ≤ l) (hPm : Pm ≤ Pp) (hw : 0 < wTl N Pm Pp l)
    (hSa : ∀ a ∈ Aset N k (stdLam N B), c₂ ≤ Sa N a)
    (ha1 : ∀ a ∈ Aset N k (stdLam N B), 1 ≤ a)
    (hsup : ∀ J : ℕ → ℝ × ℝ, CellChoice (Aset N k (stdLam N B)) Pm Pp l J →
      ∑ a ∈ Aset N k (stdLam N B), |Delta N a (J a).1 (J a).2| ≤
        C₀ * Real.log (N : ℝ) ^ (-γ) * wTl N Pm Pp l) :
    ∑ a ∈ Eprime N k B σ Pm Pp l, (1 : ℝ) / (a : ℝ) ≤
      2 * C₀ / c₂ * Real.log (N : ℝ) ^ (-(γ - σ)) := by
  classical
  set A := Aset N k (stdLam N B) with hA
  set L := Real.log (N : ℝ) with hLdef
  set w := wTl N Pm Pp l with hwdef
  let good : ℕ → Prop := fun a => ∃ x y : ℝ, Pm ≤ x ∧ x ≤ y ∧ y ≤ Pp ∧
    y - x ≤ l ∧ (1 / 2) * L ^ (-σ) * Sa N a * w / (a : ℝ) < |Delta N a x y|
  let J : ℕ → ℝ × ℝ := fun a =>
    if h : good a then (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else (Pm, Pm)
  have hJ : ∀ a, good a → (1 / 2) * L ^ (-σ) * Sa N a * w / (a : ℝ) <
      |Delta N a (J a).1 (J a).2| := by
    intro a h
    have hs := Classical.choose_spec (Classical.choose_spec h)
    simp only [J, h, ↓reduceDIte]
    exact hs.2.2.2.2
  have hcell : CellChoice A Pm Pp l J := by
    intro a _
    by_cases h : good a
    · have hs := Classical.choose_spec (Classical.choose_spec h)
      simp only [J, h, ↓reduceDIte]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    · simp only [J, h, ↓reduceDIte]
      refine ⟨le_rfl, le_rfl, hPm, by linarith⟩
  have hS := hsup J hcell
  have hEsub : Eprime N k B σ Pm Pp l ⊆ A := Eprime_subset N k B σ Pm Pp l
  have hmemE : ∀ a ∈ Eprime N k B σ Pm Pp l, good a := by
    intro a ha
    unfold Eprime at ha
    exact (Finset.mem_filter.mp ha).2
  have hLs : 0 < L ^ (-σ) := Real.rpow_pos_of_pos hL _
  have key : ((1 / 2) * L ^ (-σ) * c₂ * w) *
      ∑ a ∈ Eprime N k B σ Pm Pp l, (1 : ℝ) / (a : ℝ) ≤ C₀ * L ^ (-γ) * w := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ Eprime N k B σ Pm Pp l, ((1 / 2) * L ^ (-σ) * c₂ * w) * ((1 : ℝ) / (a : ℝ))
        ≤ ∑ a ∈ Eprime N k B σ Pm Pp l, |Delta N a (J a).1 (J a).2| := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have haA := hEsub ha
          have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1 a haA
          have h1 := hJ a (hmemE a ha)
          have h2 : ((1 / 2) * L ^ (-σ) * c₂ * w) * ((1 : ℝ) / (a : ℝ)) ≤
              (1 / 2) * L ^ (-σ) * Sa N a * w / (a : ℝ) := by
            rw [mul_one_div]
            apply div_le_div_of_nonneg_right _ ha0.le
            have hSa_a := hSa a haA
            gcongr
          exact (lt_of_le_of_lt h2 h1).le
      _ ≤ ∑ a ∈ A, |Delta N a (J a).1 (J a).2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hEsub (fun _ _ _ => abs_nonneg _)
      _ ≤ C₀ * L ^ (-γ) * w := hS
  have hpos : 0 < (1 / 2) * L ^ (-σ) * c₂ * w := by positivity
  have hdiv := (le_div_iff₀' hpos).mpr key
  refine le_trans hdiv (le_of_eq ?_)
  have e : L ^ (-γ) = L ^ (-(γ - σ)) * L ^ (-σ) := by
    rw [← Real.rpow_add hL]; ring_nf
  rw [e]
  field_simp

/-- Sum over a union. -/
lemma sum_union_le' (A B : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  classical
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- Sum over a `biUnion`. -/
lemma sum_biUnion_le' {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans (sum_union_le' _ _ f hf) ?_
    linarith

/-- The conditions on `L = log N` that hold for all large `L`. -/
lemma ev_conds (k : ℕ) (B CU c₂ γ σ : ℝ) (hB : 0 < B) (hc₂ : 0 < c₂) (_hCU : 0 ≤ CU)
    (_hσ : 0 < σ) (hσγ : σ < γ + 1 / 2) :
    ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x ∧
      (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log x ≤ x ^ ((1 : ℝ) / 2) ∧
      (CU + 1) / x ^ (γ + 1 / 2) ≤ x ^ (-σ) ∧
      2 * x ^ 2 ≤ (1 / 2) * x ^ (-σ) * Real.exp (x / 20) *
        (c₂ * Real.exp (-(2 * (k : ℝ) * x ^ ((1 : ℝ) / 2)))) ∧
      1 ≤ (1 / 2) * x ^ (-σ) * Real.exp (x / 20) := by
  have h7 : 0 < (7 : ℝ) ^ ((k : ℝ) - 1) * B := by positivity
  have hlog := ev_log_le (1 / ((7 : ℝ) ^ ((k : ℝ) - 1) * B)) (by positivity)
  have hpow := (tendsto_rpow_atTop (show 0 < γ + 1 / 2 - σ by linarith)).eventually
    (Filter.eventually_ge_atTop (CU + 1))
  have hsq := ev_sqrt_small (2 * (k : ℝ)) (by positivity)
  have ho5 := (isLittleO_rpow_exp_pos_mul_atTop (2 + σ) (show (0 : ℝ) < 1 / 40 by norm_num)).bound
    (show (0 : ℝ) < c₂ / 4 by positivity)
  have ho6 := (isLittleO_rpow_exp_pos_mul_atTop σ (show (0 : ℝ) < 1 / 20 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hlog, hpow, hsq, ho5, ho6] with
    x hx3 hxl hxp hxs hx5 hx6
  have hx0 : 0 < x := by linarith
  have hxs0 : 0 < x ^ (-σ) := Real.rpow_pos_of_pos hx0 _
  refine ⟨hx3, ?_, ?_, ?_, ?_⟩
  · calc (7 : ℝ) ^ ((k : ℝ) - 1) * B * Real.log x
        ≤ (7 : ℝ) ^ ((k : ℝ) - 1) * B *
          (1 / ((7 : ℝ) ^ ((k : ℝ) - 1) * B) * x ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hxl h7.le
      _ = x ^ ((1 : ℝ) / 2) := by field_simp
  · have hpos : 0 < x ^ (γ + 1 / 2) := Real.rpow_pos_of_pos hx0 _
    rw [div_le_iff₀ hpos, ← Real.rpow_add hx0]
    have : -σ + (γ + 1 / 2) = γ + 1 / 2 - σ := by ring
    rw [this]
    exact hxp
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_nonneg (Real.exp_pos _).le] at hx5
    have e1 : x ^ 2 = x ^ (2 + σ) * x ^ (-σ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have e2 : Real.exp (1 / 40 * x) ≤ Real.exp (x / 20) *
        Real.exp (-(2 * (k : ℝ) * x ^ ((1 : ℝ) / 2))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 2 * (2 * (k : ℝ)) * x ^ ((1 : ℝ) / 2) ≤ x / 20 := hxs
      linarith
    rw [e1]
    calc 2 * (x ^ (2 + σ) * x ^ (-σ)) ≤ 2 * (c₂ / 4 * Real.exp (1 / 40 * x) * x ^ (-σ)) := by
          gcongr
      _ ≤ 2 * (c₂ / 4 * (Real.exp (x / 20) *
            Real.exp (-(2 * (k : ℝ) * x ^ ((1 : ℝ) / 2)))) * x ^ (-σ)) := by gcongr
      _ = (1 / 2) * x ^ (-σ) * Real.exp (x / 20) *
            (c₂ * Real.exp (-(2 * (k : ℝ) * x ^ ((1 : ℝ) / 2)))) := by ring
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_nonneg (Real.exp_pos _).le] at hx6
    have e : x ^ σ * x ^ (-σ) = 1 := by
      rw [← Real.rpow_add hx0]; simp
    have : 1 / 20 * x = x / 20 := by ring
    rw [this] at hx6
    calc (1 : ℝ) = x ^ σ * x ^ (-σ) := e.symm
      _ ≤ 1 / 2 * Real.exp (x / 20) * x ^ (-σ) := mul_le_mul_of_nonneg_right hx6 hxs0.le
      _ = (1 / 2) * x ^ (-σ) * Real.exp (x / 20) := by ring

end C115

open C115 in
set_option maxHeartbeats 4000000 in
/-- Theorem 1.14(ii) from the strong first assertion and the sieve bound. -/
theorem thm114ii_of_strong (hS : SupStrongStmt) (hU : SieveUpperStmt) : Thm114iiStmt := by
  classical
  intro hH γ hγ k hk
  obtain ⟨B₁, hB₁, hS1⟩ := hS hH γ hγ k hk
  refine ⟨B₁, hB₁, ?_⟩
  intro B hB σ hσ hσγ
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hB2 : 2 ≤ B := by linarith
  obtain ⟨C₀, hC₀, N₁, hS2⟩ := hS1 B hB
  obtain ⟨CU, hCU, N₂, hU2⟩ := hU k hk1 B hB2
  set c₂ : ℝ := 2 * twinConst with hc₂def
  have hc₂ : 0 < c₂ := by have := twinConst_pos; rw [hc₂def]; linarith
  set K1 : ℝ := 4 * γ + 2 with hK1
  set K2 : ℝ := 2 * γ + 1 with hK2
  have hev := eventually_nat_of_log _
    (ev_conds k B CU c₂ γ σ (by linarith) hc₂ hCU.le hσ (by linarith))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev
  refine ⟨(2 * K1 + 1) * (2 * K2 + 3) * (4 * C₀ / c₂), by positivity,
    max (max N₁ N₂) (max N₃ 3), ?_⟩
  intro N hN hEven
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3' : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hL3, hfam, he4, he5, he6⟩ := hN₃ N hN3'
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
                                 linarith
  have hlogL : 1 ≤ Real.log L := by
    have h3 : Real.log 3 ≤ Real.log L := Real.log_le_log (by norm_num) hL3
    have : 1 < Real.log (3 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  set A := Aset N k (stdLam N B) with hAdef
  have hfacts := fun a (ha : a ∈ A) =>
    C115.aset_facts N k B hB2 hN3 (by linarith) hfam a ha
  have hSa : ∀ a ∈ A, c₂ ≤ Sa N a := fun a ha => C115.Sa_ge N a (hfacts a ha).1
  have ha1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (hfacts a ha).2.1
  -- dyadic data
  set nI : ℕ := ⌊2 * (K1 * Real.log L)⌋₊ + 1 with hnI
  set nJ : ℕ := ⌊2 * (Real.log 2 + K2 * Real.log L)⌋₊ + 1 with hnJ
  set Hs : ℕ → ℝ := fun i => (N : ℝ) / 2 ^ i with hHs
  set ls : ℕ → ℕ → ℝ := fun i j => (N : ℝ) / 2 ^ i / 2 ^ j with hls
  have hHs_pos : ∀ i, 0 < Hs i := fun i => by simp only [hHs]; positivity
  have hHs_le : ∀ i, Hs i ≤ N := fun i => by
    simp only [hHs]
    exact div_le_self hNpos.le (one_le_pow₀ (by norm_num))
  have hls_le : ∀ i j, ls i j ≤ Hs i := fun i j => by
    simp only [hls, hHs]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  set piece : ℕ × ℕ → Finset ℕ := fun ij =>
    if 1 ≤ ls ij.1 ij.2 then
      Eprime N k B σ 0 (Hs ij.1) (ls ij.1 ij.2) ∪
        Eprime N k B σ ((N : ℝ) - Hs ij.1) N (ls ij.1 ij.2)
    else ∅ with hpiece
  set E := (Finset.range nI ×ˢ Finset.range nJ).biUnion piece with hE
  refine ⟨E, ?_, ?_, ?_⟩
  · -- subset
    intro a ha
    obtain ⟨ij, _, hij⟩ := Finset.mem_biUnion.mp ha
    simp only [hpiece] at hij
    split_ifs at hij with h
    · rcases Finset.mem_union.mp hij with h1 | h1
      · exact Eprime_subset _ _ _ _ _ _ _ h1
      · exact Eprime_subset _ _ _ _ _ _ _ h1
    · simp at hij
  · -- mass
    set M : ℝ := 2 * C₀ / c₂ * L ^ (-(γ - σ)) with hM
    have hM0 : 0 ≤ M := by positivity
    have hpm : ∀ ij, ∑ a ∈ piece ij, (1 : ℝ) / (a : ℝ) ≤ 2 * M := by
      intro ij
      by_cases h : 1 ≤ ls ij.1 ij.2
      · simp only [hpiece, h, ↓reduceIte]
        refine le_trans (sum_union_le' _ _ _ (fun x => by positivity)) ?_
        have hl0 : (0 : ℝ) < ls ij.1 ij.2 := by linarith
        have m1 := mass_Eprime N k B σ γ 0 (Hs ij.1) (ls ij.1 ij.2) C₀ c₂ hL0 hc₂ hl0.le
          (hHs_pos _).le (by unfold wTl; have := hHs_pos ij.1; positivity) hSa ha1
          (fun J hJ => hS2 N hN1 hEven 0 (Hs ij.1) (ls ij.1 ij.2) le_rfl (hHs_pos _)
            (hHs_le _) h (by have := hls_le ij.1 ij.2; linarith) J hJ)
        have m2 := mass_Eprime N k B σ γ ((N : ℝ) - Hs ij.1) N (ls ij.1 ij.2) C₀ c₂ hL0 hc₂
          hl0.le (by linarith [hHs_pos ij.1])
          (by unfold wTl; have := hHs_pos ij.1; have h' : 0 < (N : ℝ) - ((N : ℝ) - Hs ij.1) := by
                linarith
              positivity) hSa ha1
          (fun J hJ => hS2 N hN1 hEven ((N : ℝ) - Hs ij.1) N (ls ij.1 ij.2)
            (by linarith [hHs_le ij.1]) (by linarith [hHs_pos ij.1]) le_rfl h
            (by have := hls_le ij.1 ij.2; linarith) J hJ)
        linarith
      · simp only [hpiece, h, ↓reduceIte, Finset.sum_empty]
        linarith
    have hsum := sum_biUnion_le' (Finset.range nI ×ˢ Finset.range nJ) piece
      (fun a => (1 : ℝ) / (a : ℝ)) (fun x => by positivity)
    have hsum2 : ∑ ij ∈ Finset.range nI ×ˢ Finset.range nJ, ∑ a ∈ piece ij, (1 : ℝ) / (a : ℝ) ≤
        ((nI : ℝ) * (nJ : ℝ)) * (2 * M) := by
      calc _ ≤ ∑ _ij ∈ Finset.range nI ×ˢ Finset.range nJ, 2 * M := Finset.sum_le_sum
            (fun ij _ => hpm ij)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
            nsmul_eq_mul]
          push_cast
          ring
    have hlL0 : 0 ≤ Real.log L := by linarith
    have hnI : (nI : ℝ) ≤ (2 * K1 + 1) * Real.log L := by
      rw [hnI]; push_cast
      have := Nat.floor_le (show 0 ≤ 2 * (K1 * Real.log L) by
        have : 0 ≤ K1 := by rw [hK1]; linarith
        positivity)
      nlinarith
    have hnJ : (nJ : ℝ) ≤ (2 * K2 + 3) * Real.log L := by
      rw [hnJ]; push_cast
      have h2 := Real.log_two_lt_d9
      have h2' := Real.log_two_gt_d9
      have := Nat.floor_le (show 0 ≤ 2 * (Real.log 2 + K2 * Real.log L) by
        have : 0 ≤ K2 := by rw [hK2]; linarith
        positivity)
      nlinarith
    have hnI0 : (0 : ℝ) ≤ nI := Nat.cast_nonneg _
    have hnJ0 : (0 : ℝ) ≤ nJ := Nat.cast_nonneg _
    have hprod : (nI : ℝ) * (nJ : ℝ) ≤ (2 * K1 + 1) * (2 * K2 + 3) * Real.log L ^ 2 := by
      calc (nI : ℝ) * (nJ : ℝ) ≤ ((2 * K1 + 1) * Real.log L) * ((2 * K2 + 3) * Real.log L) :=
            mul_le_mul hnI hnJ hnJ0 (le_trans hnI0 hnI)
        _ = _ := by ring
    calc ∑ a ∈ E, (1 : ℝ) / (a : ℝ) ≤ ((nI : ℝ) * (nJ : ℝ)) * (2 * M) := le_trans hsum hsum2
      _ ≤ ((2 * K1 + 1) * (2 * K2 + 3) * Real.log L ^ 2) * (2 * M) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (2 * K1 + 1) * (2 * K2 + 3) * (4 * C₀ / c₂) * L ^ (-(γ - σ)) *
            Real.log L ^ 2 := by rw [hM]; ring
  · -- pointwise
    intro a ha haE x y hx hxy hyN hd
    obtain ⟨hAdm, ha1', habd⟩ := hfacts a ha
    have hSa' := hSa a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1'
    set d := y - x with hddef
    set H := min y ((N : ℝ) - x) with hHdef
    have hdH : d ≤ H := le_min (by linarith) (by linarith)
    have hd0 : 0 ≤ d := by linarith
    have hH1 : 1 ≤ H := le_trans hd hdH
    have hHN : H ≤ N := le_trans (min_le_left _ _) hyN
    have hNH : 0 ≤ (N : ℝ) * H := by positivity
    have hSa0 : 0 ≤ Sa N a := by linarith
    have hsq0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hq0 : 0 ≤ ((N : ℝ) * H) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hNH _
    have hLs0 : 0 < L ^ (-σ) := Real.rpow_pos_of_pos hL0 _
    by_cases hcase : (N : ℝ) ≤ H * L ^ K1 ∧ H ≤ d * L ^ K2
    · -- case (A): an exceptional set of the dyadic family applies
      obtain ⟨hc1, hc2⟩ := hcase
      have hr1 : 1 ≤ (N : ℝ) / H := by rw [one_le_div (by linarith)]; exact hHN
      obtain ⟨i, hi1, hi2⟩ := exists_dyadic _ hr1
      have hH0 : 0 < H := by linarith
      have hHi : H ≤ Hs i := by
        simp only [hHs]
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hH0] at hi1
        linarith
      have hHi2 : Hs i < 2 * H := by
        simp only [hHs]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hH0] at hi2
        rw [pow_succ] at hi2
        linarith
      have hd0' : 0 < d := by linarith
      have hr2 : 1 ≤ Hs i / d := by rw [one_le_div hd0']; linarith
      obtain ⟨j, hj1, hj2⟩ := exists_dyadic _ hr2
      have hl1 : d ≤ ls i j := by
        simp only [hls]
        have : ls i j = Hs i / 2 ^ j := rfl
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hd0'] at hj1
        simp only [hHs] at hj1
        linarith
      have hl2 : ls i j < 2 * d := by
        have e : ls i j = Hs i / 2 ^ j := rfl
        rw [e, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hd0', pow_succ] at hj2
        linarith
      have hiI : i ∈ Finset.range nI := by
        rw [Finset.mem_range, hnI, Nat.lt_succ_iff]
        apply Nat.le_floor
        have h2i : (2 : ℝ) ^ i ≤ 1 * L ^ K1 := by
          rw [one_mul]
          refine le_trans hi1 ?_
          rw [div_le_iff₀ hH0]
          linarith
        have := index_le i 1 L K1 le_rfl (by linarith) (by rw [hK1]; linarith) h2i
        rw [Real.log_one, zero_add] at this
        exact this
      have hjJ : j ∈ Finset.range nJ := by
        rw [Finset.mem_range, hnJ, Nat.lt_succ_iff]
        apply Nat.le_floor
        have h2j : (2 : ℝ) ^ j ≤ 2 * L ^ K2 := by
          refine le_trans hj1 ?_
          rw [div_le_iff₀ hd0']
          nlinarith
        exact index_le j 2 L K2 (by norm_num) (by linarith) (by rw [hK2]; linarith) h2j
      have hguard : 1 ≤ ls i j := le_trans hd hl1
      have hnot : a ∉ piece (i, j) := by
        intro hmem
        apply haE
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hiI, hjJ⟩, hmem⟩
      simp only [hpiece, hguard, ↓reduceIte, Finset.mem_union, not_or] at hnot
      obtain ⟨hn1, hn2⟩ := hnot
      have hl0 : 0 ≤ ls i j := by linarith
      have hfin : ∀ X : ℝ, 0 ≤ X → X ≤ 2 * ((N : ℝ) * H) →
          |Delta N a x y| ≤ (1 / 2) * L ^ (-σ) * Sa N a *
            (Real.sqrt (ls i j) * X ^ ((1 : ℝ) / 4)) / (a : ℝ) →
          |Delta N a x y| ≤ L ^ (-σ) * Sa N a / (a : ℝ) *
            ((N : ℝ) * H) ^ ((1 : ℝ) / 4) * Real.sqrt d := by
        intro X hX hXY hD
        have hw := half_w_le (ls i j) d X ((N : ℝ) * H) hd0 hl0 hl2.le hX hXY
        refine le_trans hD ?_
        have hc : 0 ≤ L ^ (-σ) * Sa N a / (a : ℝ) := by positivity
        calc (1 / 2) * L ^ (-σ) * Sa N a * (Real.sqrt (ls i j) * X ^ ((1 : ℝ) / 4)) / (a : ℝ)
            = L ^ (-σ) * Sa N a / (a : ℝ) *
              ((1 / 2) * (Real.sqrt (ls i j) * X ^ ((1 : ℝ) / 4))) := by ring
          _ ≤ L ^ (-σ) * Sa N a / (a : ℝ) * (Real.sqrt d * ((N : ℝ) * H) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hw hc
          _ = _ := by ring
      by_cases hyx : y ≤ (N : ℝ) - x
      · have hHy : H = y := min_eq_left hyx
        have hD := not_mem_Eprime N k B σ 0 (Hs i) (ls i j) a ha hn1 x y hx hxy
          (by rw [← hHy]; exact hHi) hl1
        unfold wTl at hD
        refine hfin (Hs i * ((N : ℝ) - 0)) (by have := hHs_pos i; positivity) ?_ hD
        rw [sub_zero]
        nlinarith
      · push Not at hyx
        have hHx : H = (N : ℝ) - x := min_eq_right hyx.le
        have hD := not_mem_Eprime N k B σ ((N : ℝ) - Hs i) N (ls i j) a ha hn2 x y
          (by linarith) hxy hyN hl1
        unfold wTl at hD
        refine hfin ((N : ℝ) * ((N : ℝ) - ((N : ℝ) - Hs i)))
          (by have := hHs_pos i; have h' : 0 ≤ (N : ℝ) - ((N : ℝ) - Hs i) := by linarith
              positivity) ?_ hD
        have e : (N : ℝ) - ((N : ℝ) - Hs i) = Hs i := by ring
        rw [e]
        nlinarith
    · -- case (B): the bound holds for every multiplier
      have hB4 : d ^ 2 * L ^ (4 * γ + 2) ≤ (N : ℝ) * H := by
        have eK : L ^ (4 * γ + 2) = (L ^ K2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, hK2]
          congr 1; push_cast; ring
        by_cases h1 : (N : ℝ) ≤ H * L ^ K1
        · have h2 : d * L ^ K2 < H := by
            by_contra h2
            push Not at h2
            exact hcase ⟨h1, h2⟩
          have hdk : 0 ≤ d * L ^ K2 := by positivity
          rw [eK, show d ^ 2 * (L ^ K2) ^ 2 = (d * L ^ K2) ^ 2 by ring]
          have : (d * L ^ K2) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hdk h2.le 2
          nlinarith
        · push Not at h1
          have hK : L ^ (4 * γ + 2) = L ^ K1 := by rw [hK1]
          rw [hK]
          have hLK : 0 ≤ L ^ K1 := by positivity
          have : d ^ 2 ≤ H * H := by nlinarith
          nlinarith
      by_cases hd45 : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ d
      · -- the sieve bound
        have hR := hU2 N hN2 hEven a ha x y hx hxy hyN hd45
        have hD := abs_delta_le N a x y hxy hSa0
        have ht : Real.sqrt d * L ^ (γ + 1 / 2) ≤ ((N : ℝ) * H) ^ ((1 : ℝ) / 4) := by
          apply le_rpow_quarter _ _ (by positivity)
          rw [sqrt_mul_pow_four d _ hd0, rpow_pow_four L _ hL0.le]
          have : 4 * (γ + 1 / 2) = 4 * γ + 2 := by ring
          rw [this]; exact hB4
        have hLg : 0 < L ^ (γ + 1 / 2) := Real.rpow_pos_of_pos hL0 _
        have hdle : d ≤ Real.sqrt d * (((N : ℝ) * H) ^ ((1 : ℝ) / 4) / L ^ (γ + 1 / 2)) := by
          have e : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0).symm
          have h2 : Real.sqrt d ≤ ((N : ℝ) * H) ^ ((1 : ℝ) / 4) / L ^ (γ + 1 / 2) := by
            rw [le_div_iff₀ hLg]; exact ht
          calc d = Real.sqrt d * Real.sqrt d := e
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 hsq0
        have hs0 : 0 ≤ Sa N a / (a : ℝ) := by positivity
        calc |Delta N a x y| ≤ Rsum N a x y + Sa N a * d / (a : ℝ) := hD
          _ ≤ CU * Sa N a * d / (a : ℝ) + Sa N a * d / (a : ℝ) := by linarith
          _ = (CU + 1) * (Sa N a / (a : ℝ)) * d := by ring
          _ ≤ (CU + 1) * (Sa N a / (a : ℝ)) *
              (Real.sqrt d * (((N : ℝ) * H) ^ ((1 : ℝ) / 4) / L ^ (γ + 1 / 2))) :=
              mul_le_mul_of_nonneg_left hdle (by positivity)
          _ = ((CU + 1) / L ^ (γ + 1 / 2)) * (Sa N a / (a : ℝ)) *
              ((N : ℝ) * H) ^ ((1 : ℝ) / 4) * Real.sqrt d := by ring
          _ ≤ L ^ (-σ) * (Sa N a / (a : ℝ)) * ((N : ℝ) * H) ^ ((1 : ℝ) / 4) *
              Real.sqrt d := by gcongr
          _ = _ := by ring
      · -- the trivial bound
        push Not at hd45
        have hR := rsum_le_trivial N a ha1' x y hx hxy
        have hD := abs_delta_le N a x y hxy hSa0
        have hN20 : 0 < (N : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hNpos _
        have hN45 : (N : ℝ) ^ ((4 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) = N := by
          rw [← Real.rpow_add hNpos]; norm_num
        have ht : Real.sqrt d * (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((N : ℝ) * H) ^ ((1 : ℝ) / 4) := by
          apply le_rpow_quarter _ _ (by positivity)
          rw [sqrt_mul_pow_four d _ hd0, rpow_pow_four _ _ hNpos.le]
          have : 4 * ((1 : ℝ) / 20) = 1 / 5 := by norm_num
          rw [this]
          have h15 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hNpos.le _
          have : d * (N : ℝ) ^ ((1 : ℝ) / 5) ≤ N :=
            (mul_le_mul_of_nonneg_right hd45.le h15).trans_eq hN45
          nlinarith
        have hdle : d ≤ Real.sqrt d * (((N : ℝ) * H) ^ ((1 : ℝ) / 4) /
            (N : ℝ) ^ ((1 : ℝ) / 20)) := by
          have e : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0).symm
          have h2 : Real.sqrt d ≤ ((N : ℝ) * H) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 20) := by
            rw [le_div_iff₀ hN20]; exact ht
          calc d = Real.sqrt d * Real.sqrt d := e
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 hsq0
        -- the size of `S_a/a`
        have hNexp : (N : ℝ) ^ ((1 : ℝ) / 20) = Real.exp (L / 20) := by
          rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
        set s := Sa N a / (a : ℝ) with hsdef
        have hs_low : c₂ * Real.exp (-(2 * (k : ℝ) * L ^ ((1 : ℝ) / 2))) ≤ s := by
          rw [Real.exp_neg, hsdef, ← div_eq_mul_inv]
          have hep : 0 < Real.exp (2 * (k : ℝ) * L ^ ((1 : ℝ) / 2)) := Real.exp_pos _
          calc c₂ / Real.exp (2 * (k : ℝ) * L ^ ((1 : ℝ) / 2)) ≤ c₂ / (a : ℝ) :=
                div_le_div_of_nonneg_left hc₂.le ha0 habd
            _ ≤ Sa N a / (a : ℝ) := div_le_div_of_nonneg_right hSa' ha0.le
        have hs0 : 0 ≤ s := by positivity
        have hkey : 2 * L ^ 2 + s ≤ L ^ (-σ) * s * (N : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [hNexp]
          have h5 := he5
          have h6 : s ≤ (1 / 2) * L ^ (-σ) * Real.exp (L / 20) * s := by
            have := mul_le_mul_of_nonneg_right he6 hs0
            linarith
          have h5' : 2 * L ^ 2 ≤ (1 / 2) * L ^ (-σ) * Real.exp (L / 20) * s := by
            refine le_trans h5 ?_
            apply mul_le_mul_of_nonneg_left hs_low
            positivity
          nlinarith
        calc |Delta N a x y| ≤ Rsum N a x y + Sa N a * d / (a : ℝ) := hD
          _ ≤ (d + 1) * L ^ 2 + s * d := by
              have hsd : Sa N a * d / (a : ℝ) = s * d := by rw [hsdef]; ring
              linarith
          _ ≤ d * (2 * L ^ 2 + s) := by nlinarith
          _ ≤ (Real.sqrt d * (((N : ℝ) * H) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 20))) *
                (2 * L ^ 2 + s) := mul_le_mul_of_nonneg_right hdle (by positivity)
          _ ≤ (Real.sqrt d * (((N : ℝ) * H) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 20))) *
                (L ^ (-σ) * s * (N : ℝ) ^ ((1 : ℝ) / 20)) :=
              mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = L ^ (-σ) * Sa N a / (a : ℝ) * ((N : ℝ) * H) ^ ((1 : ℝ) / 4) * Real.sqrt d := by
              rw [hsdef]; field_simp

end KcCor115
