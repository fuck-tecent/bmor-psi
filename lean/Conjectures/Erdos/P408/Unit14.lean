import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit11
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit7
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev

section
namespace Erdos408.TypeII
open Finset Real Filter
theorem factor_pow_le {s R b ρ: ℝ} (hs: 0 ≤ s) (hR: 0 ≤ R) (hb: 0 ≤ b)
    (hRb : R ≤ b * (s + 1)) (hρs : ρ ≤ Real.log 2 + 25 * s + 1) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ R * ρ + Real.exp (2 * R * (Real.log 2 + 25 * s + 1))) (n : ℕ)
    (hn : (n : ℝ) ≤ R) :
    Q ^ n ≤ Real.exp ((2 * b + 216 * b ^ 2) * (s ^ 3 + 1)) := by
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := 2 * R * (Real.log 2 + 25 * s + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : R * ρ ≤ Real.exp u := by
    calc R * ρ ≤ u := by
          rw [hu]; nlinarith
      _ ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hQ' : Q ≤ Real.exp (1 + u) := by
    rw [Real.exp_add]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Real.exp_pos u]
  have hpow : Q ^ n ≤ Real.exp (n * (1 + u)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hQ0 hQ' n
  refine hpow.trans (Real.exp_le_exp.2 ?_)
  have hnu : (n : ℝ) * (1 + u) ≤ R * (1 + u) := mul_le_mul_of_nonneg_right hn (by linarith)
  have : R * (1 + u) ≤ R + 2 * R ^ 2 * (25 * s + 2) := by
    rw [hu]; nlinarith
  linarith [poly_le hs hR hb hRb]
theorem inertPerCluster_le {K: ℕ} (hK: 1 ≤ K) {CN x: ℝ} (hs: 0 ≤ logLogLog x) :
    (inertPerCluster K CN x : ℝ) ≤ |CN| * logLogLog x + 1 := by
  unfold inertPerCluster
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : CN * logLogLog x / K ≤ |CN| * logLogLog x := by
    rw [div_le_iff₀ (by linarith)]
    have : CN * logLogLog x ≤ |CN| * logLogLog x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hs
    have : |CN| * logLogLog x ≤ |CN| * logLogLog x * K :=
      le_mul_of_one_le_right (by positivity) hK'
    linarith
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ |CN| * logLogLog x by positivity)
  have h3 : ⌈CN * logLogLog x / K⌉₊ ≤ ⌈|CN| * logLogLog x⌉₊ := Nat.ceil_mono h1
  have h4 : (⌈CN * logLogLog x / K⌉₊ : ℝ) ≤ ⌈|CN| * logLogLog x⌉₊ := by exact_mod_cast h3
  linarith
theorem slotBound_le_mul {c E₂ x: ℝ} (hc: 0 < c) (hE₂: 0 ≤ E₂) (hT: 1 ≤ logLog x) :
    slotBound c E₂ x ≤ ((2 / c + 1) ^ 3 + (E₂ + 2) ^ 3) * logLog x ^ 60 := by
  unfold slotBound
  set T := logLog x
  have hT20 : 1 ≤ T ^ 20 := one_le_pow₀ hT
  have hc2 : 0 ≤ 2 / c := by positivity
  have h1 : 2 * T ^ 20 / c + 1 ≤ (2 / c + 1) * T ^ 20 := by
    have : 2 * T ^ 20 / c = 2 / c * T ^ 20 := by ring
    rw [this]; nlinarith
  have h2 : T + E₂ + 1 ≤ (E₂ + 2) * T ^ 20 := by
    have : T ≤ T ^ 20 := le_self_pow₀ hT (by norm_num)
    nlinarith
  have h1' : (2 * T ^ 20 / c + 1) ^ 3 ≤ ((2 / c + 1) * T ^ 20) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h2' : (T + E₂ + 1) ^ 3 ≤ ((E₂ + 2) * T ^ 20) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2 3
  have e1 : ((2 / c + 1) * T ^ 20) ^ 3 = (2 / c + 1) ^ 3 * T ^ 60 := by ring
  have e2 : ((E₂ + 2) * T ^ 20) ^ 3 = (E₂ + 2) ^ 3 * T ^ 60 := by ring
  rw [e1] at h1'
  rw [e2] at h2'
  linarith
theorem exp_factors_le {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {K: ℕ} (hK: 1 ≤ K) {CN x: ℝ}
    (hs : 0 ≤ logLogLog x) :
    2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K *
        (2 / (1 - q)) ^ (K * inertPerCluster K CN x)) ≤
      Real.exp (K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| * logLogLog x + 2)) := by
  have hb : 1 ≤ 2 / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hb0 : 0 < 2 / (1 - q) := by linarith
  have hlb : 0 ≤ Real.log (2 / (1 - q)) := Real.log_nonneg hb
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hN' := inertPerCluster_le (CN := CN) hK hs
  set N' := inertPerCluster K CN x
  rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
    Real.rpow_def_of_pos hb0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  push_cast
  have h1 := mul_le_mul_of_nonneg_left hN' (show 0 ≤ (K : ℝ) * Real.log 2 by positivity)
  have hN2 : (N' : ℝ) + 1 ≤ |CN| * logLogLog x + 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left hN2
    (show 0 ≤ (K : ℝ) * Real.log (2 / (1 - q)) by positivity)
  have h3 : 0 ≤ (K : ℝ) * Real.log 2 := by positivity
  nlinarith
set_option maxRecDepth 4096 in
theorem endBound_le_exp {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {K: ℕ} (hK: 1 ≤ K)
    {CN c E₂ : ℝ} (hc : 0 < c) (hE₂ : 0 ≤ E₂) {x : ℝ} (hT : 1 ≤ logLog x)
    (hs : 0 ≤ logLogLog x) :
    endBound q K CN c E₂ x ≤ Real.exp ((K * (Real.log 2 + Real.log (2 / (1 - q))) *
      (|CN| + 2) + 60 + |Real.log ((2 / c + 1) ^ 3 + (E₂ + 2) ^ 3)|) *
        (logLogLog x ^ 2 + 1)) := by
  set s := logLogLog x
  set T := logLog x
  have hT0 : 0 < T := by linarith
  set Cs := (2 / c + 1) ^ 3 + (E₂ + 2) ^ 3 with hCs
  have hc2 : 0 ≤ 2 / c := by positivity
  have hCs1 : 1 ≤ Cs := by
    have : 1 ≤ (2 / c + 1) ^ 3 := one_le_pow₀ (by linarith)
    have : 0 ≤ (E₂ + 2) ^ 3 := by positivity
    linarith
  have hT60 : T ^ 60 = Real.exp (60 * s) := by
    have : T = Real.exp s := (exp_logLogLog hT0).symm
    rw [this, ← Real.exp_nat_mul]; norm_num
  have hSB := slotBound_le_mul hc hE₂ hT
  have hexp := exp_factors_le hq hq₁ hK (CN := CN) hs
  have hpos : 0 ≤ slotBound c E₂ x := (zero_le_one).trans (slotBound_pos hc hE₂ hT0.le)
  have hend : endBound q K CN c E₂ x ≤
      Real.exp (K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| * s + 2)) *
        (Real.exp (Real.log Cs) * Real.exp (60 * s)) := by
    unfold endBound normBound
    rw [Real.exp_log (by linarith), ← hT60]
    calc 2 ^ (K * inertPerCluster K CN x) * (2 / (1 - q)) ^ K *
          ((2 / (1 - q)) ^ (K * inertPerCluster K CN x) * slotBound c E₂ x)
        = 2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K *
            (2 / (1 - q)) ^ (K * inertPerCluster K CN x)) * slotBound c E₂ x := by ring
      _ ≤ _ := mul_le_mul hexp hSB hpos (by positivity)
  refine hend.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs2 : s ≤ s ^ 2 + 1 := by nlinarith [sq_nonneg (s - 1)]
  have hs1 : 1 ≤ s ^ 2 + 1 := by nlinarith
  set l := K * (Real.log 2 + Real.log (2 / (1 - q))) with hl
  have hb : 1 ≤ 2 / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hKl : 0 ≤ l := by
    have := Real.log_nonneg hb
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  have hCN : 0 ≤ |CN| := abs_nonneg _
  have e2 : |CN| * s + 2 ≤ (|CN| + 2) * (s ^ 2 + 1) := by nlinarith
  have e3 : l * (|CN| * s + 2) ≤ l * ((|CN| + 2) * (s ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left e2 hKl
  have e4 : 60 * s ≤ 60 * (s ^ 2 + 1) := by linarith
  have e5 : Real.log Cs ≤ |Real.log Cs| * (s ^ 2 + 1) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1)
  have : (l * (|CN| + 2) + 60 + |Real.log Cs|) * (s ^ 2 + 1) =
      l * ((|CN| + 2) * (s ^ 2 + 1)) + 60 * (s ^ 2 + 1) + |Real.log Cs| * (s ^ 2 + 1) := by ring
  linarith
theorem candidatePrimes_subset {x: ℝ} (hL: 1 ≤ Real.log x) :
    candidatePrimes x ⊆ primesIoc 1 (Real.exp (Real.log x ^ (45 / 100 : ℝ))) := fun p hp => by
  obtain ⟨hpp, -, hle⟩ := mem_candidatePrimes hL hp
  exact mem_primesIoc_one.2 ⟨hpp, hle⟩
theorem sum_candidate_log_le {E x: ℝ} (hL: 1 ≤ Real.log x)
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, Real.log p / p - Real.log (z / y)| ≤ E) :
    ∑ p ∈ candidatePrimes x, Real.log p / p ≤ Real.log x ^ (45 / 100 : ℝ) + E := by
  have hz : (1 : ℝ) ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := Real.one_le_exp (by positivity)
  have h := hE 1 _ le_rfl hz
  rw [div_one, Real.log_exp, abs_le] at h
  refine (sum_le_sum_of_subset_of_nonneg (candidatePrimes_subset hL) fun p hp _ => ?_).trans
    (by linarith [h.2])
  have := (mem_primesIoc_one.1 hp).1.one_lt.le
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast this)
  positivity
theorem sum_candidate_inv_le {E x: ℝ} (hL: 1 ≤ Real.log x)
    (hE : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y) :
    ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤
      Real.log (Real.log x ^ (45 / 100 : ℝ) / Real.log 2) + E / Real.log 2 + 1 / 2 := by
  have hL45 : 1 ≤ Real.log x ^ (45 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hz : (2 : ℝ) ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
    have := Real.add_one_le_exp (Real.log x ^ (45 / 100 : ℝ)); linarith
  have h := hE 2 _ le_rfl hz
  rw [Real.log_exp, abs_le] at h
  have hsplit := sum_primesIoc_add (fun p => (1 : ℝ) / p) (show (1 : ℝ) ≤ 2 by norm_num) hz
  have h12 : ∑ p ∈ primesIoc 1 2, (1 : ℝ) / p ≤ 1 / 2 := by
    have : primesIoc 1 2 = {2} := by
      ext p
      rw [mem_primesIoc, mem_singleton]
      constructor
      · rintro ⟨hp, h1, h2⟩
        have := hp.two_le
        have : p ≤ 2 := by exact_mod_cast h2
        omega
      · rintro rfl; norm_num
    rw [this, sum_singleton]; norm_num
  refine (sum_le_sum_of_subset_of_nonneg (candidatePrimes_subset hL) fun p _ _ => by
    positivity).trans ?_
  linarith [h.2]
theorem gridPt_ge {x γ δ: ℝ} (hxγ: 1 ≤ x ^ γ) (hδ0: 0 < δ) (hδ1: δ ≤ 1) (N: ℕ) :
    (N : ℝ) ≤ gridPt x γ δ ⌈2 * Real.log (N + 1) / δ⌉₊ := by
  unfold gridPt
  set A := ⌈2 * Real.log (N + 1) / δ⌉₊
  have hexp : Real.exp (δ / 2) ≤ 1 + δ := by
    have h := Real.abs_exp_sub_one_sub_id_le (show |δ / 2| ≤ 1 by
      rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_le] at h
    nlinarith
  have hA : 2 * Real.log (N + 1) / δ ≤ A := Nat.le_ceil _
  have h1 : (N : ℝ) + 1 ≤ (1 + δ) ^ A := by
    calc (N : ℝ) + 1 = Real.exp (Real.log (N + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (A * (δ / 2)) := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ hδ0] at hA
          nlinarith
      _ = Real.exp (δ / 2) ^ A := by rw [← Real.exp_nat_mul]
      _ ≤ (1 + δ) ^ A := pow_le_pow_left₀ (by positivity) hexp A
  have : (1 + δ) ^ A ≤ x ^ γ * (1 + δ) ^ A := le_mul_of_one_le_left (by positivity) hxγ
  linarith
theorem rankin_small {x γ c₃ S₀: ℝ} (hx: 1 < x) (hL: 1 ≤ Real.log x)
    (hL28 : 2 ≤ Real.log x ^ (28 / 100 : ℝ))
    (hc₃ : 0 < c₃) (hlogY : 0 < Real.log (proxyCutoff x))
    (hS : ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤ S₀)
    (hbig : 2 * Real.exp 1 * S₀ + Real.log (Real.log (proxyCutoff x) / c₃) ≤
      γ * Real.log x ^ (55 / 100 : ℝ))
    (w : ℝ) (hw : x ^ γ ≤ w) :
    w ^ (1 - Real.log x ^ (-(45 / 100) : ℝ)) *
        ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - Real.log x ^ (-(45 / 100) : ℝ))))⁻¹ ≤
      c₃ / Real.log (proxyCutoff x) * w := by
  set η := Real.log x ^ (-(45 / 100) : ℝ) with hη
  have hL0 : 0 < Real.log x := by linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hxγ : 0 < x ^ γ := by positivity
  have hw0 : 0 < w := lt_of_lt_of_le hxγ hw
  have hwθ : w ^ (1 - η) ≤ w * Real.exp (-(γ * Real.log x ^ (55 / 100 : ℝ))) := by
    rw [Real.rpow_sub hw0, Real.rpow_one, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    rw [← Real.rpow_neg hw0.le]
    calc w ^ (-η) ≤ (x ^ γ) ^ (-η) := Real.rpow_le_rpow_of_nonpos hxγ hw (by linarith)
      _ = Real.exp (-(γ * Real.log x ^ (55 / 100 : ℝ))) := by
          rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
          congr 1
          have e : Real.log x * η = Real.log x ^ (55 / 100 : ℝ) := by
            rw [hη, ← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
          calc Real.log x * (γ * -η) = -(γ * (Real.log x * η)) := by ring
            _ = _ := by rw [e]
  have hpθ : ∀ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ Real.exp 1 * (1 / p) := by
    intro p hp
    obtain ⟨hpp, hlo, hle⟩ := mem_candidatePrimes hL hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [show -(1 - η) = η + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one, ← div_eq_mul_inv,
      mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hp0.le
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.2
    have hlogp : Real.log p ≤ Real.log x ^ (45 / 100 : ℝ) := by
      rw [← Real.log_exp (Real.log x ^ (45 / 100 : ℝ))]
      exact Real.log_le_log hp0 hle
    calc Real.log p * η ≤ Real.log x ^ (45 / 100 : ℝ) * η :=
          mul_le_mul_of_nonneg_right hlogp hη0.le
      _ = 1 := by
          rw [hη, ← Real.rpow_add hL0]; norm_num
  have hhalf : ∀ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ 1 / 2 := by
    intro p hp
    obtain ⟨hpp, hlo, -⟩ := mem_candidatePrimes hL hp
    have hp6 : (6 : ℝ) ≤ p := by
      have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h3 : Real.exp 2 ≤ Real.exp (Real.log x ^ (28 / 100 : ℝ)) := Real.exp_le_exp.2 hL28
      have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := hpθ p hp
    have : Real.exp 1 * (1 / p) ≤ 1 / 2 := by
      have := Real.exp_one_lt_d9
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hPiθ : ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤
      Real.exp (2 * Real.exp 1 * S₀) := by
    refine (prod_inv_one_sub_le_exp _ _ (fun p hp => by positivity) hhalf).trans ?_
    apply Real.exp_le_exp.2
    have : ∑ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η)) ≤ Real.exp 1 * S₀ := by
      rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num)]
      calc 1 * ∑ p ∈ candidatePrimes x, (p : ℝ) ^ (-(1 - η))
          ≤ ∑ p ∈ candidatePrimes x, Real.exp 1 * (1 / p) := by
            rw [one_mul]; exact sum_le_sum hpθ
        _ = Real.exp 1 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := by rw [mul_sum]
        _ ≤ 1 * (Real.exp 1 * S₀) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hS (Real.exp_pos 1).le
    linarith
  have hPiθ0 : 0 ≤ ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ :=
    prod_nonneg fun p hp => by have := hhalf p hp; rw [inv_nonneg]; linarith
  calc w ^ (1 - η) * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹
      ≤ w * Real.exp (-(γ * Real.log x ^ (55 / 100 : ℝ))) * Real.exp (2 * Real.exp 1 * S₀) :=
        mul_le_mul hwθ hPiθ hPiθ0 (by positivity)
    _ = w * Real.exp (2 * Real.exp 1 * S₀ - γ * Real.log x ^ (55 / 100 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ w * Real.exp (-Real.log (Real.log (proxyCutoff x) / c₃)) := by
        gcongr; linarith
    _ = c₃ / Real.log (proxyCutoff x) * w := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, mul_comm]
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real Filter
theorem bound4_le {q: ℝ} {K: ℕ} {CN c E₂ κ CΦ C₂: ℝ} {M: ℕ → ℝ} {x γ: ℝ} {A r: ℕ}
    {u : ℝ} (hx : 1 < x) (hκ : 1 < κ) (hL : 1 ≤ Real.log x) (hu : 1 ≤ u) (hM0 : 0 ≤ M 0)
    (hM1 : 0 ≤ M 1) (hC₂ : 0 ≤ C₂)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x) (hF1 : endBound q K CN c E₂ x ≤ u)
    (hF2 : 2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x ≤ u)
    (hF2' : 0 ≤ normBound q K CN c E₂ x)
    (hF3 : (r + 2 : ℝ) ≤ u)
    (hF4 : ((r + 1 : ℕ) * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ)) ^
      (r + 1) ≤ u)
    (hF4' : 0 ≤ (r + 1 : ℕ) * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ))
    (hF5 : (recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ (r + 1) ≤ u)
    (hF5' : 0 ≤ recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1)
    (hF6 : logLog x ^ (CΦ * 1) ≤ u)
    (hN : (⌊κ * x + 1⌋₊ : ℝ) ≤ 2 * κ * x) (hA : (A : ℝ) ≤ 5 * Real.log x ^ 4)
    (hτ : (3 * Real.log x ^ (-3 : ℝ) * (κ * x + 1) + 1) / x ≤ 7 * κ * Real.log x ^ (-3 : ℝ))
    (hκx : 4 * (κ * x + 1) ≤ 8 * κ * x) :
    (r + 2 : ℝ) * bound4 q K CN c E₂ κ CΦ C₂ M x γ (Real.log x ^ (-3 : ℝ)) A (r + 1) ≤
      (2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1) * x * Real.log x ^ (-3 : ℝ) *
        u ^ 4 := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hu0 : 0 ≤ u := by linarith
  set w := L ^ (-3 : ℝ) with hw
  have hw0 : 0 < w := by positivity
  have hL3 : L ^ (3 : ℝ) = L ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast L 3
  have hwinv : w = (L ^ (3 : ℕ))⁻¹ := by rw [hw, Real.rpow_neg hL0.le, hL3]
  have hLm12 : L ^ (-12 : ℝ) = (L ^ (12 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hL0.le]; congr 1; exact_mod_cast Real.rpow_natCast L 12
  have hT1 : M 0 * endBound q K CN c E₂ x * (⌊κ * x + 1⌋₊ / L ^ (3 : ℝ)) *
      ((r + 1 : ℕ) * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ)) ^ (r + 1) ≤
      M 0 * u * (2 * κ * x * w) * u := by
    have hNw : (⌊κ * x + 1⌋₊ : ℝ) / L ^ (3 : ℝ) ≤ 2 * κ * x * w := by
      rw [hwinv, hL3, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hN (by positivity)
    gcongr
  have hT2 : (A : ℝ) ^ 2 * (M 0 * (2 ^ (K * inertPerCluster K CN x) *
      normBound q K CN c E₂ x * (C₂ * (κ * x) * L ^ (-12 : ℝ)))) ≤
      25 * M 0 * C₂ * κ * x * w * u := by
    have hA2 : (A : ℝ) ^ 2 ≤ 25 * L ^ 8 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg A) hA 2
      calc (A : ℝ) ^ 2 ≤ (5 * L ^ 4) ^ 2 := this
        _ = 25 * L ^ 8 := by ring
    have hL8 : L ^ 8 * L ^ (-12 : ℝ) ≤ w := by
      rw [hLm12, hwinv]
      have h1 : L ^ 8 * (L ^ (12 : ℕ))⁻¹ = (L ^ (4 : ℕ))⁻¹ := by field_simp
      rw [h1]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num))
    have hLr : 0 ≤ L ^ (-12 : ℝ) := by positivity
    calc (A : ℝ) ^ 2 * (M 0 * (2 ^ (K * inertPerCluster K CN x) *
          normBound q K CN c E₂ x * (C₂ * (κ * x) * L ^ (-12 : ℝ))))
        ≤ 25 * L ^ 8 * (M 0 * (u * (C₂ * (κ * x) * L ^ (-12 : ℝ)))) := by gcongr
      _ = 25 * M 0 * C₂ * κ * x * u * (L ^ 8 * L ^ (-12 : ℝ)) := by ring
      _ ≤ 25 * M 0 * C₂ * κ * x * u * w := by gcongr
      _ = 25 * M 0 * C₂ * κ * x * w * u := by ring
  have hT3 : M 1 * logLog x ^ (CΦ * 1) * ((3 * L ^ (-3 : ℝ) * (κ * x + 1) + 1) / x) *
      endBound q K CN c E₂ x * (4 * (κ * x + 1)) *
      (recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ (r + 1) ≤
      M 1 * u * (7 * κ * w) * u * (8 * κ * x) * u := by
    have hτ0 : 0 ≤ (3 * L ^ (-3 : ℝ) * (κ * x + 1) + 1) / x := by positivity
    have hT0 : 0 ≤ logLog x ^ (CΦ * 1) := Real.rpow_nonneg (Real.log_nonneg hL) _
    gcongr
  unfold bound4
  have hsum := add_le_add (add_le_add hT1 hT2) hT3
  have hr2 : (0 : ℝ) ≤ r + 2 := by positivity
  have hD0 : 0 ≤ M 0 * u * (2 * κ * x * w) * u + 25 * M 0 * C₂ * κ * x * w * u +
      M 1 * u * (7 * κ * w) * u * (8 * κ * x) * u := by positivity
  calc (r + 2 : ℝ) * _ ≤ u * (M 0 * u * (2 * κ * x * w) * u + 25 * M 0 * C₂ * κ * x * w * u +
        M 1 * u * (7 * κ * w) * u * (8 * κ * x) * u) :=
        (mul_le_mul_of_nonneg_left hsum hr2).trans (mul_le_mul_of_nonneg_right hF3 hD0)
    _ = (2 * κ * M 0 * u ^ 3 + 25 * M 0 * C₂ * κ * u ^ 2 + 56 * κ ^ 2 * M 1 * u ^ 4) * x * w := by
        ring
    _ ≤ (2 * κ * M 0 * u ^ 4 + 25 * M 0 * C₂ * κ * u ^ 4 + 56 * κ ^ 2 * M 1 * u ^ 4) * x * w := by
        have h3 : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
        have h2 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
        gcongr
    _ = _ := by ring
theorem bound5_le {q: ℝ} {K: ℕ} {CN c E₂ κ: ℝ} {M: ℕ → ℝ} {x γ cW SP c₃ CW: ℝ}
    {K' r : ℕ} {u : ℝ} (hx : 1 < x) (hκ : 1 < κ) (hL : 1 ≤ Real.log x) (hu : 1 ≤ u)
    (hM0 : 0 ≤ M 0) (hc₃ : 0 < c₃) (hCW : 0 ≤ CW) (hγ : 0 < γ)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x) (hF1 : endBound q K CN c E₂ x ≤ u)
    (hF3 : (r + 2 : ℝ) ≤ u) (hcW0 : 0 ≤ cW) (hcW : cW ≤ CW * u / Real.log x)
    (hN : (⌊κ * x + 1⌋₊ : ℝ) ≤ 2 * κ * x) (hP0 : 0 ≤ highProd x ⌊κ * x + 1⌋₊ 1)
    (hPr : highProd x ⌊κ * x + 1⌋₊ 1 ^ r ≤ u) (hP1 : highProd x ⌊κ * x + 1⌋₊ 1 ≤ u)
    (hK' : (K' : ℝ) ≤ 3 * Real.log x ^ (9 / 10 : ℝ)) (hSP0 : 0 ≤ SP)
    (hSP : SP ≤ 2 * Real.log x ^ (45 / 100 : ℝ))
    (hY0 : 0 ≤ Real.log (proxyCutoff x)) (hY : Real.log (proxyCutoff x) ≤ Real.log x)
    (hγ2 : 1 / γ ^ 2 ≤ u) :
    (r + 2 : ℝ) * bound5 q K CN c E₂ κ M x γ cW SP c₃ K' r ≤
      2 * κ * M 0 * CW * (6 * CW + 4 / c₃) * x * Real.log x ^ (-1 : ℝ) *
        Real.log x ^ (-(1 / 10) : ℝ) * u ^ 6 := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hu0 : 0 ≤ u := by linarith
  set e := L ^ (-(1 / 10) : ℝ) with he
  have he0 : 0 < e := by positivity
  have hLinv : L ^ (-1 : ℝ) = L⁻¹ := Real.rpow_neg_one L
  have hstrip : 2 * cW * K' ≤ 6 * CW * u * e := by
    have h1 : L ^ (9 / 10 : ℝ) / L = e := by
      rw [he, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num
    calc 2 * cW * K' ≤ 2 * (CW * u / L) * (3 * L ^ (9 / 10 : ℝ)) := by gcongr
      _ = 6 * CW * u * (L ^ (9 / 10 : ℝ) / L) := by ring
      _ = 6 * CW * u * e := by rw [h1]
  have hlogt : 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) /
      (γ ^ 2 * L ^ (19 / 10 : ℝ)) ≤ 4 / c₃ * u ^ 2 * e := by
    have hL19 : 0 < L ^ (19 / 10 : ℝ) := by positivity
    have h1 : L ^ (45 / 100 : ℝ) * L / L ^ (19 / 10 : ℝ) ≤ e := by
      rw [← Real.rpow_add_one hL0.ne', ← Real.rpow_sub hL0, he]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    calc 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) /
          (γ ^ 2 * L ^ (19 / 10 : ℝ))
        = 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) *
            (1 / γ ^ 2) / L ^ (19 / 10 : ℝ) := by
          field_simp
      _ ≤ 2 * (2 * L ^ (45 / 100 : ℝ)) * u * (L / c₃) * u / L ^ (19 / 10 : ℝ) := by
          gcongr
      _ = 4 / c₃ * u ^ 2 * (L ^ (45 / 100 : ℝ) * L / L ^ (19 / 10 : ℝ)) := by ring
      _ ≤ 4 / c₃ * u ^ 2 * e := by gcongr
  have hbr : 2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 *
      (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * L ^ (19 / 10 : ℝ)) ≤
      (6 * CW + 4 / c₃) * u ^ 2 * e := by
    have : 6 * CW * u * e ≤ 6 * CW * u ^ 2 * e := by
      have : u ≤ u ^ 2 := by nlinarith
      gcongr
    nlinarith
  have hbr0 : 0 ≤ 2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 *
      (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * L ^ (19 / 10 : ℝ)) := by positivity
  unfold bound5
  have hcWN : cW * ⌊κ * x + 1⌋₊ ≤ CW * u / L * (2 * κ * x) := by gcongr
  calc (r + 2 : ℝ) * (M 0 * endBound q K CN c E₂ x * cW * ⌊κ * x + 1⌋₊ *
        highProd x ⌊κ * x + 1⌋₊ 1 ^ r * (2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 *
          (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * L ^ (19 / 10 : ℝ))))
      = (r + 2 : ℝ) * (M 0 * endBound q K CN c E₂ x * (cW * ⌊κ * x + 1⌋₊) *
          highProd x ⌊κ * x + 1⌋₊ 1 ^ r * (2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 *
            (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * L ^ (19 / 10 : ℝ)))) := by ring
    _ ≤ u * (M 0 * u * (CW * u / L * (2 * κ * x)) * u * ((6 * CW + 4 / c₃) * u ^ 2 * e)) := by
        gcongr
    _ = 2 * κ * M 0 * CW * (6 * CW + 4 / c₃) * x * L⁻¹ * e * u ^ 6 := by
        field_simp
    _ = _ := by rw [hLinv]
theorem combine_le {x C₄ C₅: ℝ} (hL: 1 ≤ Real.log x) (hx: 0 < x) (hC₄: 0 ≤ C₄)
    (hC₅ : 0 ≤ C₅) :
    C₄ * x * Real.log x ^ (-3 : ℝ) * (Real.log x ^ (1 / 200 : ℝ)) ^ 4 +
        C₅ * x * Real.log x ^ (-1 : ℝ) * Real.log x ^ (-(1 / 10) : ℝ) *
          (Real.log x ^ (1 / 200 : ℝ)) ^ 6 ≤
      (C₄ + C₅) * (x / Real.log x) * Real.log x ^ (-(1 / 20) : ℝ) := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hu4 : (L ^ (1 / 200 : ℝ)) ^ 4 = L ^ (4 / 200 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hu6 : (L ^ (1 / 200 : ℝ)) ^ 6 = L ^ (6 / 200 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hdiv : x / L = x * L ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have h1 : L ^ (-3 : ℝ) * L ^ (4 / 200 : ℝ) ≤ L ^ (-1 : ℝ) * L ^ (-(1 / 20) : ℝ) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : L ^ (-1 : ℝ) * L ^ (-(1 / 10) : ℝ) * L ^ (6 / 200 : ℝ) ≤
      L ^ (-1 : ℝ) * L ^ (-(1 / 20) : ℝ) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  rw [hu4, hu6, hdiv]
  have e1 : C₄ * x * L ^ (-3 : ℝ) * L ^ (4 / 200 : ℝ) =
      C₄ * x * (L ^ (-3 : ℝ) * L ^ (4 / 200 : ℝ)) := by ring
  have e2 : C₅ * x * L ^ (-1 : ℝ) * L ^ (-(1 / 10) : ℝ) * L ^ (6 / 200 : ℝ) =
      C₅ * x * (L ^ (-1 : ℝ) * L ^ (-(1 / 10) : ℝ) * L ^ (6 / 200 : ℝ)) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₄ * x by positivity)
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C₅ * x by positivity)
  nlinarith
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real Filter
theorem scaleFacts_of {c Ch κ c₃: ℝ} {x: ℝ} {j: ℕ} (hc₃: 0 < c₃)
    (hmert : ∀ y : ℝ, 2 ≤ y → c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p))
    (hκ : 1 < κ) (hx : 2 ≤ x) (hL : 16 ≤ Real.log x) (hT : 50 ≤ logLog x)
    (hγ : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x)
    (h21 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ))
    (h25 : logLog x ^ (25 : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ))
    (hTc : 1 / c₃ ≤ logLog x ^ (4 : ℕ))
    (hj : 1 ≤ j) (hjY : 2 * (j : ℝ) + 4 ≤ Real.log x ^ (1 / 2 : ℝ)) :
    ScaleFacts x (presieveExponent c Ch x) j ⌊κ * x + 1⌋₊ := by
  set γ := presieveExponent c Ch x
  set L := Real.log x
  set T := logLog x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have h25' : T ^ (25 : ℝ) ≤ L ^ (72 / 100 : ℝ) :=
    h25.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hexpγ := exp_le_rpow_gamma hx0 hL0 hT0 hγ h21
  have hexpY := exp_le_proxyCutoff hL0 hT0 h25'
  have hT25 : T ^ (25 : ℕ) = T ^ (25 : ℝ) := by norm_cast
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by unfold proxyCutoff; rw [Real.log_exp]
  have hYL : L ^ (1 / 2 : ℝ) ≤ L / T ^ 25 := by
    rw [le_div_iff₀ (by positivity), hT25]
    calc L ^ (1 / 2 : ℝ) * T ^ (25 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by gcongr
      _ = L := by rw [← Real.rpow_add hL0]; norm_num
  have hY2 : 2 ≤ proxyCutoff x := by
    have h1 : (1 : ℝ) ≤ L ^ (28 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have := Real.add_one_le_exp (L ^ (28 / 100 : ℝ))
    linarith
  refine ⟨by linarith, by linarith, hγ0, hj, ?_, ?_, ?_, ?_, hexpγ, hexpY, ?_⟩
  · exact one_le_prod_mul hc₃ hmert (by linarith) hT0 hγ hY2 hTc
  ·
    unfold proxyCutoff
    rw [Real.exp_lt_exp]
    have h1 : L ^ (45 / 100 : ℝ) < L ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    have h2 : L ^ (1 / 2 : ℝ) ≤ L / T ^ 25 := hYL
    exact lt_of_lt_of_le h1 h2
  ·
    have hγT : 1 ≤ γ * T ^ (25 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_right hγ (show 0 ≤ T ^ (25 : ℕ) by positivity)
      have h2 : T ^ (-21 : ℝ) * T ^ (25 : ℕ) = T ^ (4 : ℕ) := by
        rw [hT25, ← Real.rpow_add hT0]; norm_num
      have h3 : (1 : ℝ) ≤ T ^ (4 : ℕ) := one_le_pow₀ (by linarith)
      linarith
    unfold proxyCutoff
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, div_le_iff₀ (pow_pos hT0 25)]
    have := mul_le_mul_of_nonneg_left hγT hL0.le
    linarith
  ·
    have h1 : proxyCutoff x ≤ x := by
      have hle : L / T ^ 25 ≤ L := by
        rw [div_le_iff₀ (pow_pos hT0 25)]
        have : 1 ≤ T ^ 25 := one_le_pow₀ (by linarith)
        nlinarith
      calc proxyCutoff x = Real.exp (L / T ^ 25) := rfl
        _ ≤ Real.exp L := Real.exp_le_exp.2 hle
        _ = x := Real.exp_log hx0
    have h2 : x ≤ (⌊κ * x + 1⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (κ * x + 1)
      nlinarith
    linarith
  ·
    have h1 : (j : ℝ) < L ^ (1 / 2 : ℝ) := by linarith
    have h2 : L / T ^ 25 ≤ proxyCutoff x := by
      unfold proxyCutoff
      have := Real.add_one_le_exp (L / T ^ 25)
      linarith
    linarith
theorem factor_sums_le {EM2 c Ch κ b: ℝ} {x: ℝ} (hb: 0 ≤ b)
    (hEM2 : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ EM2 / Real.log y)
    (hκ : 1 < κ) (hx : 2 ≤ x) (hL : 1 ≤ Real.log x) (hT : 1 ≤ logLog x)
    (hs : 0 ≤ logLogLog x) (hN2 : ((⌊κ * x + 1⌋₊ : ℕ) : ℝ) ≤ x ^ 2)
    (hsf : ScaleFacts x (presieveExponent c Ch x) 1 ⌊κ * x + 1⌋₊)
    (hγ : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x)
    (hγ1 : presieveExponent c Ch x ≤ 1) (hγ2 : 2 ≤ x ^ presieveExponent c Ch x)
    (hEγ : EM2 ≤ Real.log (x ^ presieveExponent c Ch x))
    (hEY : EM2 ≤ Real.log (proxyCutoff x))
    (hlogY : Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25)
    (hRY : 2 * (b * (logLogLog x + 1)) ≤ proxyCutoff x)
    (hexp : Real.exp ((2 * b + 216 * b ^ 2) * (logLogLog x ^ 3 + 1)) ≤ Real.log x ^ (1 / 200 : ℝ))
    {R : ℕ} (hR : (R : ℝ) ≤ b * (logLogLog x + 1)) (hR1 : 1 ≤ R) :
    ((R : ℝ) * recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ +
        highProd x ⌊κ * x + 1⌋₊ R) ^ R ≤ Real.log x ^ (1 / 200 : ℝ) ∧
      (recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ R ≤
        Real.log x ^ (1 / 200 : ℝ) ∧
      highProd x ⌊κ * x + 1⌋₊ 1 ^ (R - 1) ≤ Real.log x ^ (1 / 200 : ℝ) ∧
      highProd x ⌊κ * x + 1⌋₊ 1 ≤ Real.log x ^ (1 / 200 : ℝ) := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set s := logLogLog x
  set T := logLog x
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hγ0 : 0 < γ := hsf.gamma_pos
  have hxγN : x ^ γ ≤ N := by
    have h1 : x ^ γ ≤ x := by
      calc x ^ γ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1
        _ = x := Real.rpow_one x
    have h2 : x ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one (κ * x + 1)
      nlinarith
    linarith
  have hlogN : Real.log N ≤ 2 * L := by
    have hN0 : (0 : ℝ) < N := by linarith [Real.rpow_pos_of_pos hx0 γ]
    calc Real.log N ≤ Real.log (x ^ 2) := Real.log_le_log hN0 hN2
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hrec : recipSum x γ N ≤ Real.log 2 + 21 * s + 1 := by
    refine (recipSum_le hEM2 hγ2 hxγN hEγ).trans ?_
    have hlg : Real.log (x ^ γ) = γ * L := Real.log_rpow hx0 γ
    have hq : Real.log N / Real.log (x ^ γ) ≤ 2 * T ^ (21 : ℝ) := by
      rw [hlg, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hγ (show 0 ≤ 2 * T ^ (21 : ℝ) * L by positivity)
      have e : 2 * T ^ (21 : ℝ) * L * T ^ (-21 : ℝ) = 2 * L := by
        rw [mul_comm (2 * T ^ (21 : ℝ)) L, mul_assoc, mul_assoc, ← Real.rpow_add hT0]
        norm_num; ring
      nlinarith
    have hq0 : 0 < Real.log N / Real.log (x ^ γ) := by
      have h1 : 0 < Real.log N := Real.log_pos (by linarith)
      have h2 : 0 < Real.log (x ^ γ) := Real.log_pos (by linarith)
      positivity
    have := Real.log_le_log hq0 hq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT0] at this
    have hs' : Real.log T = s := rfl
    linarith
  have hY1 : 1 < proxyCutoff x := by
    have : (1 : ℝ) ≤ Real.exp (L ^ (45 / 100 : ℝ)) := Real.one_le_exp (by positivity)
    linarith [hsf.cutoff_gt]
  have hN1 : (1 : ℝ) < N := lt_of_lt_of_le hY1 hsf.cutoff_le_N
  have hhigh : ∀ ρ : ℝ, 0 ≤ ρ → 2 * ρ ≤ proxyCutoff x →
      highProd x N ρ ≤ Real.exp (2 * ρ * (Real.log 2 + 25 * s + 1)) := by
    intro ρ hρ hρY
    have hY2 : 2 ≤ proxyCutoff x := by
      have h1 : (1 : ℝ) ≤ L ^ (45 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
      have := Real.add_one_le_exp (L ^ (45 / 100 : ℝ))
      linarith [hsf.cutoff_gt]
    refine (highProd_le hρ hEM2 hY2 hρY hsf.cutoff_le_N hEY).trans (Real.exp_le_exp.2 ?_)
    have hlY : 0 < Real.log (proxyCutoff x) := by rw [hlogY]; positivity
    have hq : Real.log N / Real.log (proxyCutoff x) ≤ 2 * T ^ 25 := by
      rw [hlogY, div_le_iff₀ (by positivity)]
      field_simp
      linarith
    have hq0 : 0 < Real.log N / Real.log (proxyCutoff x) := by
      have h1 : 0 < Real.log N := Real.log_pos hN1
      positivity
    have := Real.log_le_log hq0 hq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have hs' : Real.log T = s := rfl
    push_cast at this
    nlinarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hrec0 := recipSum_nonneg x γ N
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrec' : recipSum x γ N ≤ Real.log 2 + 25 * s + 1 := by linarith
  have hYR : 2 * (R : ℝ) ≤ proxyCutoff x := by nlinarith
  have hY1' : 2 * (1 : ℝ) ≤ proxyCutoff x := by nlinarith
  have hhR := hhigh R hR0 hYR
  have hh1 := hhigh 1 zero_le_one hY1'
  have hmono : Real.exp (2 * 1 * (Real.log 2 + 25 * s + 1)) ≤
      Real.exp (2 * R * (Real.log 2 + 25 * s + 1)) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.log 2 + 25 * s + 1 := by positivity
    nlinarith
  have hhP0 : 0 ≤ highProd x N 1 := highProd_nonneg (by linarith)
  have hhPR0 : 0 ≤ highProd x N R := highProd_nonneg (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (factor_pow_le hs hR0 hb hR hrec' (by positivity) ?_ R le_rfl).trans hexp
    linarith
  · refine (factor_pow_le hs hR0 hb hR hrec' (by positivity) ?_ R le_rfl).trans hexp
    have : recipSum x γ N ≤ R * recipSum x γ N := le_mul_of_one_le_left hrec0 hR1'
    linarith
  · refine (factor_pow_le hs hR0 hb hR (by positivity) hhP0 ?_ (R - 1)
      (by push_cast [Nat.cast_sub hR1]; linarith)).trans hexp
    linarith
  · have := (factor_pow_le hs hR0 hb hR (by positivity) hhP0 (by linarith) 1
      (by push_cast; linarith)).trans hexp
    rwa [pow_one] at this
theorem final_E4 {q cw: ℝ} (hq₁: q < 1) {K: ℕ} {CN c Ch Cj κ CΦ C₂ x E₂: ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hbox : BoxBound q K c Ch Cj κ C₂ x) (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hx4 : 4 * κ + 4 ≤ x) (hL : 1 ≤ Real.log x) (hT : 0 < logLog x)
    (hN2 : (⌊κ * x + 1⌋₊ : ℝ) + 1 ≤ x ^ 2)
    (hL3 : Real.log x ^ 3 ≤ κ * x) {r : ℕ}
    (hsf : ScaleFacts x (presieveExponent c Ch x) (r + 2) ⌊κ * x + 1⌋₊)
    (hj2 : ((r + 2 : ℕ) : ℝ) ≤ Cj * logLogLog x + 1)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x)
    (hF1 : endBound q K CN c E₂ x ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF3 : (r + 2 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF4 : ((r + 1 : ℕ) * recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ +
      highProd x ⌊κ * x + 1⌋₊ (r + 1 : ℕ)) ^ (r + 1) ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF5 : (recipSum x (presieveExponent c Ch x) ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^
      (r + 1) ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF6 : logLog x ^ (CΦ * 1) ≤ Real.log x ^ (1 / 200 : ℝ)) :
    |∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, primeWeight x (presieveExponent c Ch x) (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (r + 2) (m i)| ≤
      (2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1) * x * Real.log x ^ (-3 : ℝ) *
        (Real.log x ^ (1 / 200 : ℝ)) ^ 4 := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hκ0 : 0 < κ := by linarith
  have hx0 : 0 < x := by linarith
  have hxκ : κ ≤ x := by linarith
  have hκx1 : 1 ≤ κ * x := by nlinarith
  have hsq : 4 * (κ * x + 1) ≤ x ^ 2 := by nlinarith
  set δ := L ^ (-3 : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hL3' : L ^ (3 : ℝ) = L ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast L 3
  have hδinv : δ = (L ^ (3 : ℕ))⁻¹ := by rw [hδ, Real.rpow_neg hL0.le, hL3']
  have hδ1 : δ ≤ 1 := by
    rw [hδinv]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hxγ : 1 ≤ x ^ γ := Real.one_le_rpow hsf.one_lt.le hsf.gamma_pos.le
  set A := ⌈2 * Real.log (N + 1) / δ⌉₊ with hAdef
  have hA := gridPt_ge hxγ hδ0 hδ1 N
  have hAle : (A : ℝ) ≤ 5 * L ^ 4 := by
    have h1 : (A : ℝ) < 2 * Real.log (N + 1) / δ + 1 := Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
        have := Nat.cast_nonneg (α := ℝ) N; linarith))) hδ0.le)
    have h2 : Real.log ((N : ℝ) + 1) ≤ 2 * L := by
      calc Real.log ((N : ℝ) + 1) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hN2
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    have h3 : 2 * Real.log (N + 1) / δ ≤ 4 * L ^ 4 := by
      rw [hδinv, div_inv_eq_mul]
      calc 2 * Real.log ((N : ℝ) + 1) * L ^ 3 ≤ 2 * (2 * L) * L ^ 3 := by gcongr
        _ = 4 * L ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL
    linarith
  have hE4 := abs_comp_sub_prox0_le hq₁ hE hV hbox hC₂ hΦ hκ hxκ hsq (R := r + 1) (by omega)
    hsf hj2 hδ0.le hδ1 hA
  have hu : 1 ≤ L ^ (1 / 200 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 ≤ M 0 := (abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)
  have hM1 : 0 ≤ M 1 := by
    have h := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hF2 : 2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x ≤
      L ^ (1 / 200 : ℝ) := by
    refine le_trans ?_ hF1
    unfold endBound
    have h1 : (1 : ℝ) ≤ (2 / (1 - q)) ^ K := one_le_pow₀ (by
      rw [le_div_iff₀ (by linarith)]; linarith [hE.q_pos])
    have hN0 := hE.norm_pos
    have h2 : (0 : ℝ) < 2 ^ (K * inertPerCluster K CN x) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos h2 hN0).le
    calc 2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x
        = 2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x * 1 := by ring
      _ ≤ 2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x * (2 / (1 - q)) ^ K := h3
      _ = _ := by ring
  have hN : (N : ℝ) ≤ 2 * κ * x := by
    have := Nat.floor_le (show 0 ≤ κ * x + 1 by positivity)
    linarith
  have hτ : (3 * L ^ (-3 : ℝ) * (κ * x + 1) + 1) / x ≤ 7 * κ * L ^ (-3 : ℝ) := by
    rw [div_le_iff₀ hx0]
    have hδx : 1 ≤ κ * x * δ := by
      rw [hδinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]; exact hL3
    have h1 : 3 * δ ≤ 3 * δ * (κ * x) := le_mul_of_one_le_right (by positivity) hκx1
    linarith
  have hκx : 4 * (κ * x + 1) ≤ 8 * κ * x := by linarith
  have hb4 := bound4_le (A := A) hsf.one_lt hκ hL hu hM0 hM1 hC₂ hSE0 hF1 hF2 hE.norm_pos.le
    hF3 hF4 (by
      have := recipSum_nonneg x γ N
      have : 0 ≤ highProd x N (r + 1 : ℕ) := highProd_nonneg (by
        have := hsf.j_lt_cutoff
        push_cast at this ⊢
        linarith)
      positivity) hF5 (by
      have := recipSum_nonneg x γ N
      have : 0 ≤ highProd x N 1 := highProd_nonneg (by
        have := hsf.j_lt_cutoff
        push_cast at this
        linarith)
      positivity) hF6 hN hAle hτ hκx
  refine hE4.trans (le_of_eq_of_le ?_ hb4)
  push_cast
  ring
theorem final_E5 {q cw: ℝ} (hq₁: q < 1) {K: ℕ} {CN c Ch κ CΦ x E₂: ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hx4 : 4 * κ + 4 ≤ x) (hL : 1 ≤ Real.log x) (hT : 1 ≤ logLog x) {r : ℕ}
    (hsf : ScaleFacts x (presieveExponent c Ch x) (r + 2) ⌊κ * x + 1⌋₊)
    (hγ : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x) (hγ1 : presieveExponent c Ch x ≤ 1)
    {c₃ CW EM1 : ℝ} (hc₃ : 0 < c₃) (hCW : 0 ≤ CW)
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p))
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊,
      (if (m : ℝ) ≤ w then proxyEnv x (presieveExponent c Ch x) (r + 2) m else 0) ≤
        CW / (presieveExponent c Ch x * Real.log x) * w)
    (hSP : ∑ p ∈ candidatePrimes x, Real.log p / p ≤ Real.log x ^ (45 / 100 : ℝ) + EM1)
    (hEM1 : EM1 ≤ Real.log x ^ (45 / 100 : ℝ)) (hEM10 : 0 ≤ EM1)
    (hSE0 : 0 ≤ endBound q K CN c E₂ x)
    (hF1 : endBound q K CN c E₂ x ≤ Real.log x ^ (1 / 200 : ℝ))
    (hF3 : (r + 2 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ))
    (hPr : highProd x ⌊κ * x + 1⌋₊ 1 ^ r ≤ Real.log x ^ (1 / 200 : ℝ))
    (hP1 : highProd x ⌊κ * x + 1⌋₊ 1 ≤ Real.log x ^ (1 / 200 : ℝ))
    (hT42 : logLog x ^ (42 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ)) :
    |∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (r + 2) (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, strippedProxy x (presieveExponent c Ch x) (r + 2) (m i)| ≤
      2 * κ * M 0 * CW * (6 * CW + 4 / c₃) * x * Real.log x ^ (-1 : ℝ) *
        Real.log x ^ (-(1 / 10) : ℝ) * (Real.log x ^ (1 / 200 : ℝ)) ^ 6 := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set L := Real.log x
  set T := logLog x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hκ0 : 0 < κ := by linarith
  have hx0 : 0 < x := by linarith
  have hxκ : κ ≤ x := by linarith
  have hκx : κ * x ≤ x ^ 2 := by nlinarith
  have hγ0 := hsf.gamma_pos
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by unfold proxyCutoff; rw [Real.log_exp]
  have hlogY0 : 0 < Real.log (proxyCutoff x) := by rw [hlogY]; positivity
  have hlogYL : Real.log (proxyCutoff x) ≤ L := by
    rw [hlogY, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 25 := one_le_pow₀ hT
    nlinarith
  set K' := ⌈L ^ (9 / 10 : ℝ) / Real.log 2⌉₊ with hK'def
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK' : Real.exp (L ^ (9 / 10 : ℝ)) ≤ 2 ^ K' := by
    have h2K : Real.exp (K' * Real.log 2) = (2 : ℝ) ^ K' := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [← h2K]
    apply Real.exp_le_exp.2
    have := Nat.le_ceil (L ^ (9 / 10 : ℝ) / Real.log 2)
    rw [div_le_iff₀ hl2] at this
    linarith
  have hK'le : (K' : ℝ) ≤ 3 * L ^ (9 / 10 : ℝ) := by
    have h1 : (K' : ℝ) < L ^ (9 / 10 : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : L ^ (9 / 10 : ℝ) / Real.log 2 ≤ 2 * L ^ (9 / 10 : ℝ) := by
      rw [div_le_iff₀ hl2]
      have := Real.log_two_gt_d9
      nlinarith [Real.rpow_nonneg hL0.le (9 / 10 : ℝ)]
    have h3 : (1 : ℝ) ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL (by norm_num)
    linarith
  have hcW0 : 0 ≤ CW / (γ * L) := by positivity
  have hE5 := abs_prox0_sub_prox_le hq₁ hE hV hΦ hκ hxκ hκx hsf hγ1 hc₃ hlogY0 hPiY hcW0 hcount
    hSP hK'
  have hu : 1 ≤ L ^ (1 / 200 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hM0 : 0 ≤ M 0 := (abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)
  have hγinv : 1 / γ ≤ T ^ (21 : ℝ) := by
    rw [div_le_iff₀ hγ0]
    have h1 := mul_le_mul_of_nonneg_left hγ (show 0 ≤ T ^ (21 : ℝ) by positivity)
    have e : T ^ (21 : ℝ) * T ^ (-21 : ℝ) = 1 := by rw [← Real.rpow_add hT0]; norm_num
    linarith
  have hT2142 : T ^ (21 : ℝ) ≤ T ^ (42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hcW : CW / (γ * L) ≤ CW * L ^ (1 / 200 : ℝ) / L := by
    have h1 : 1 / γ ≤ L ^ (1 / 200 : ℝ) := hγinv.trans (hT2142.trans hT42)
    calc CW / (γ * L) = CW / L * (1 / γ) := by field_simp
      _ ≤ CW / L * L ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = CW * L ^ (1 / 200 : ℝ) / L := by ring
  have hγ2 : 1 / γ ^ 2 ≤ L ^ (1 / 200 : ℝ) := by
    refine le_trans ?_ hT42
    have h1 : 1 / γ ^ 2 = (1 / γ) ^ 2 := by rw [one_div_pow]
    rw [h1]
    calc (1 / γ) ^ 2 ≤ (T ^ (21 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hγinv 2
      _ = T ^ (42 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have hN : (N : ℝ) ≤ 2 * κ * x := by
    have := Nat.floor_le (show 0 ≤ κ * x + 1 by positivity)
    have : 1 ≤ κ * x := by nlinarith
    linarith
  have hP0 : 0 ≤ highProd x N 1 := highProd_nonneg (by
    have := hsf.j_lt_cutoff
    push_cast at this
    linarith)
  have hSP2 : L ^ (45 / 100 : ℝ) + EM1 ≤ 2 * L ^ (45 / 100 : ℝ) := by linarith
  have hb5 := bound5_le (q := q) (K := K) (CN := CN) (c := c) (E₂ := E₂) (κ := κ) (M := M)
    (x := x) (γ := γ) (cW := CW / (γ * L)) (SP := L ^ (45 / 100 : ℝ) + EM1) (c₃ := c₃)
    (CW := CW) (K' := K') (r := r) hsf.one_lt hκ hL hu hM0 hc₃ hCW hγ0 hSE0 hF1 hF3 hcW0 hcW hN
    hP0 hPr hP1 hK'le (by positivity) hSP2 hlogY0.le hlogYL hγ2
  refine hE5.trans (le_of_eq_of_le ?_ hb5)
  ring
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real Filter
theorem count_at {A₁ C₁r c₃ EM2: ℝ} (hA₁: 0 < A₁) (hc₃: 0 < c₃)
    (hG : ∀ (x : ℝ) (j W : ℕ) (θ : ℝ), 1 ≤ Real.log x → 1 ≤ j → 2 ≤ proxyCutoff x →
      C₁r ≤ Real.log (proxyCutoff x) → 0 < θ →
      ∑ m ∈ Icc 1 W, dampedWeight x j m ≤
        A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ +
          (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹)
    (hEM2 : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ EM2 / Real.log y)
    {x γ : ℝ} {j N : ℕ} (hsf : ScaleFacts x γ j N) (hL : 1 < Real.log x)
    (hL28 : 2 ≤ Real.log x ^ (28 / 100 : ℝ))
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p))
    (hlogY : 0 < Real.log (proxyCutoff x)) (hC₁ : C₁r ≤ Real.log (proxyCutoff x))
    (hrank : 2 * Real.exp 1 * (Real.log (Real.log x ^ (45 / 100 : ℝ) / Real.log 2) +
        EM2 / Real.log 2 + 1 / 2) + Real.log (Real.log (proxyCutoff x) / c₃) ≤
      γ * Real.log x ^ (55 / 100 : ℝ)) :
    ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then proxyEnv x γ j m else 0) ≤
      (A₁ / c₃ + 1) / (γ * Real.log x) * w := by
  have hY2 : 2 ≤ proxyCutoff x := by
    have h1 : (1 : ℝ) ≤ Real.log x ^ (45 / 100 : ℝ) := Real.one_le_rpow hL.le (by norm_num)
    have := Real.add_one_le_exp (Real.log x ^ (45 / 100 : ℝ))
    linarith [hsf.cutoff_gt]
  set θ := 1 - Real.log x ^ (-(45 / 100) : ℝ) with hθ
  have hη : Real.log x ^ (-(45 / 100) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := by have : 0 ≤ Real.log x ^ (-(45 / 100) : ℝ) := by positivity
                         linarith
  have hS := sum_candidate_inv_le (x := x) hsf.log_ge hEM2
  have hsmall := rankin_small hsf.one_lt hsf.log_ge hL28 hc₃ hlogY hS hrank
  intro w hw
  exact sum_proxyEnv_count_le hsf.log_ge hsf.gamma_pos hsf.one_le_j hA₁ hc₃ hθ0 hlogY hPiY
    (fun W => hG x j W θ hsf.log_ge hsf.one_le_j hY2 hC₁ hθ0) hsmall N w hw
noncomputable def endExp (q : ℝ) (K : ℕ) (CN c E₂ : ℝ) : ℝ :=
  K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| + 2) + 60 +
    |Real.log ((2 / c + 1) ^ 3 + (E₂ + 2) ^ 3)|
structure LargeX (q : ℝ) (K : ℕ) (CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 : ℝ) (x : ℝ) :
    Prop where
  box : BoxBound q K c Ch Cj κ C₂ x
  x4 : 4 * κ + 4 ≤ x
  L16 : 16 ≤ Real.log x
  LL0 : L₀ ≤ Real.log x
  T50 : 50 ≤ logLog x
  s1 : 1 ≤ logLogLog x
  gamma_low : logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x
  gamma_le : presieveExponent c Ch x ≤ 1
  lay : 2 * (|CN| * logLogLog x + 2) * K ≤ 4 / 100 * logLog x
  small : Real.exp (2 * Real.log x ^ (19 / 100 : ℝ)) ≤ x ^ (c / logLog x ^ 20)
  T21 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ)
  T25 : logLog x ^ (25 : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ)
  Tc : 1 / c₃ ≤ logLog x ^ (4 : ℕ)
  jY : 2 * ((|Cj| + 1) * (logLogLog x + 1)) + 4 ≤ Real.log x ^ (1 / 2 : ℝ)
  N2 : (⌊κ * x + 1⌋₊ : ℝ) + 1 ≤ x ^ 2
  L3 : Real.log x ^ 3 ≤ κ * x
  C1 : C₁r ≤ Real.log x / logLog x ^ 25
  EM2g : EM2 ≤ logLog x ^ (-21 : ℝ) * Real.log x
  EM2Y : EM2 ≤ Real.log x / logLog x ^ 25
  EM1L : EM1 ≤ Real.log x ^ (45 / 100 : ℝ)
  rank : 2 * Real.exp 1 * (Real.log (Real.log x ^ (45 / 100 : ℝ) / Real.log 2) +
      EM2 / Real.log 2 + 1 / 2) + Real.log (Real.log x / logLog x ^ 25 / c₃) ≤
    logLog x ^ (-21 : ℝ) * Real.log x ^ (55 / 100 : ℝ)
  L28 : 2 ≤ Real.log x ^ (28 / 100 : ℝ)
  expR : Real.exp ((2 * (|Cj| + 1) + 216 * (|Cj| + 1) ^ 2) * (logLogLog x ^ 3 + 1)) ≤
    Real.log x ^ (1 / 200 : ℝ)
  expE : Real.exp (endExp q K CN c E₂ * (logLogLog x ^ 2 + 1)) ≤ Real.log x ^ (1 / 200 : ℝ)
  F3 : (|Cj| + 1) * (logLogLog x + 1) + 1 ≤ Real.log x ^ (1 / 200 : ℝ)
  TPhi : logLog x ^ (CΦ * 1) ≤ Real.log x ^ (1 / 200 : ℝ)
  T42 : logLog x ^ (42 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ)
theorem final_at {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 ≤ cw) (hcw₁: cw ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {CN c Ch Cj κ CΦ C₂ c₃ A₁ C₁r E₂ L₀ EM1 EM2 : ℝ} {M : ℕ → ℝ}
    (hc : 0 < c) (hκ : 1 < κ) (hC₂ : 0 ≤ C₂) (hc₃ : 0 < c₃)
    (hmert : ∀ y : ℝ, 2 ≤ y → c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p))
    (hA₁ : 0 < A₁)
    (hG : ∀ (x : ℝ) (j W : ℕ) (θ : ℝ), 1 ≤ Real.log x → 1 ≤ j → 2 ≤ proxyCutoff x →
      C₁r ≤ Real.log (proxyCutoff x) → 0 < θ →
      ∑ m ∈ Icc 1 W, dampedWeight x j m ≤
        A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ +
          (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹)
    (hE₂0 : 0 ≤ E₂) (hE₂ : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂)
    (hL₀ : ∀ x a : ℝ, L₀ ≤ Real.log x → 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hEM10 : 0 ≤ EM1)
    (hEM1 : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, Real.log p / p - Real.log (z / y)| ≤ EM1)
    (hEM2 : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ EM2 / Real.log y)
    {x : ℝ} (hX : LargeX q K CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 x) :
    ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ) (j : ℕ),
      AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
      2 ≤ j → j ≤ compositeCutoff Cj x →
      |compositeSum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B -
          proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
        (2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1 +
          2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃)) *
          (x / Real.log x) * Real.log x ^ (-(1 / 20) : ℝ) := by
  intro k hk u v B Φ j hadm hB hΦ hj2 hjJ
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set L := Real.log x
  set T := logLog x
  set s := logLogLog x
  set b := |Cj| + 1 with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hL1 : 1 ≤ L := by linarith [hX.L16]
  have hL0 : 0 < L := by linarith
  have hT1 : 1 ≤ T := by linarith [hX.T50]
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ s := by linarith [hX.s1]
  have hx2 : 2 ≤ x := by linarith [hX.x4]
  have hx0 : 0 < x := by linarith
  have hu1 : 1 ≤ L ^ (1 / 200 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hjs : ((r + 2 : ℕ) : ℝ) ≤ Cj * s + 1 := by
    unfold compositeCutoff at hjJ
    by_cases hCs : 0 ≤ Cj * s
    · have := Nat.ceil_lt_add_one hCs
      have : ((r + 2 : ℕ) : ℝ) ≤ ⌈Cj * s⌉₊ := by exact_mod_cast hjJ
      linarith
    · push Not at hCs
      rw [Nat.ceil_eq_zero.2 hCs.le] at hjJ
      omega
  have hRb : ((r + 2 : ℕ) : ℝ) ≤ b * (s + 1) := by
    have : Cj * s ≤ |Cj| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
    rw [hbdef]
    nlinarith [abs_nonneg Cj]
  have hjY : 2 * ((r + 2 : ℕ) : ℝ) + 4 ≤ L ^ (1 / 2 : ℝ) := by linarith [hX.jY]
  have hsf := scaleFacts_of hc₃ hmert hκ hx2 hX.L16 hX.T50 hX.gamma_low hX.T21
    hX.T25 hX.Tc (j := r + 2) (by omega) hjY
  have hsf1 := scaleFacts_of hc₃ hmert hκ hx2 hX.L16 hX.T50 hX.gamma_low hX.T21
    hX.T25 hX.Tc (j := 1) le_rfl (by
      have : (0 : ℝ) ≤ (r + 2 : ℕ) := Nat.cast_nonneg _
      push_cast at hjY ⊢; linarith)
  have hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a) := fun a ha =>
    hL₀ x a hX.LL0 ha
  have hlay : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * T := by
    have h1 : (inertPerCluster K CN x : ℝ) ≤ |CN| * s + 1 := inertPerCluster_le hK hs0
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h2 : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 2 * (|CN| * s + 2) * K :=
      mul_le_mul_of_nonneg_right (by linarith) hK0
    linarith [hX.lay]
  have hE := endpointData_of hq hq₁ hcw hcw₁ hK hc hx2 (by linarith [hX.L16]) hT0 hlay hV
    hX.small hE₂
    hE₂0 hk hadm hB
  have hSE0 : 0 ≤ endBound q K CN c E₂ x := by
    have := hE.norm_pos
    unfold endBound
    have : 0 < 1 - q := by linarith
    positivity
  have hF1 : endBound q K CN c E₂ x ≤ L ^ (1 / 200 : ℝ) :=
    (endBound_le_exp hq hq₁ hK hc hE₂0 hT1 hs0).trans hX.expE
  have hF3 : (r + 2 : ℝ) ≤ L ^ (1 / 200 : ℝ) := by
    have := hX.F3
    push_cast at hRb
    nlinarith
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by unfold proxyCutoff; rw [Real.log_exp]
  have hγ2 : 2 ≤ x ^ γ := by
    have h1 : Real.exp 2 ≤ Real.exp (L ^ (28 / 100 : ℝ)) := Real.exp_le_exp.2 hX.L28
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith [hsf.exp_le_rpow]
  have hEγ : EM2 ≤ Real.log (x ^ γ) := by
    rw [Real.log_rpow hx0]
    have := mul_le_mul_of_nonneg_right hX.gamma_low hL0.le
    linarith [hX.EM2g]
  have hEY : EM2 ≤ Real.log (proxyCutoff x) := by rw [hlogY]; exact hX.EM2Y
  have hRY : 2 * (b * (s + 1)) ≤ proxyCutoff x := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ L / T ^ 25 := by
      rw [le_div_iff₀ (by positivity)]
      have : T ^ (25 : ℕ) = T ^ (25 : ℝ) := by norm_cast
      rw [this]
      calc L ^ (1 / 2 : ℝ) * T ^ (25 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
            gcongr; exact hX.T25
        _ = L := by rw [← Real.rpow_add hL0]; norm_num
    have h2 : L / T ^ 25 ≤ proxyCutoff x := by
      unfold proxyCutoff
      have := Real.add_one_le_exp (L / T ^ 25)
      linarith
    linarith [hX.jY]
  have hN2' : ((N : ℕ) : ℝ) ≤ x ^ 2 := by linarith [hX.N2]
  have hfs := factor_sums_le hb0 hEM2 hκ hx2 hL1 hT1 hs0 hN2' hsf1 hX.gamma_low hX.gamma_le hγ2
    hEγ hEY hlogY hRY hX.expR (R := r + 1) (by
      have : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ r + 2)
      linarith) (by omega)
  obtain ⟨hF4, hF5, hPr, hP1⟩ := hfs
  have hE4 := final_E4 hq₁ hE hV hX.box hC₂ hΦ hκ hX.x4 hL1 hT0 hX.N2 hX.L3 hsf hjs hSE0 hF1
    hF3 hF4 hF5 hX.TPhi
  have hPiY := hmert (proxyCutoff x) (by
    have h1 : (1 : ℝ) ≤ L ^ (45 / 100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have := Real.add_one_le_exp (L ^ (45 / 100 : ℝ))
    linarith [hsf.cutoff_gt])
  have hlogY0 : 0 < Real.log (proxyCutoff x) := by rw [hlogY]; positivity
  have hcount := count_at (N := N) hA₁ hc₃ hG hEM2 hsf (by linarith [hX.L16]) hX.L28 hPiY hlogY0
    (by rw [hlogY]; exact hX.C1) (by
      rw [hlogY]
      have := mul_le_mul_of_nonneg_right hX.gamma_low (show 0 ≤ L ^ (55 / 100 : ℝ) by positivity)
      linarith [hX.rank])
  have hSP := sum_candidate_log_le hL1 hEM1
  have hE5 := final_E5 hq₁ hE hV hΦ hκ hX.x4 hL1 hT1 hsf hX.gamma_low hX.gamma_le hc₃
    (CW := A₁ / c₃ + 1) (by positivity) hPiY hcount hSP hX.EM1L hEM10 hSE0 hF1 hF3
    (by simpa using hPr) hP1 hX.T42
  rw [compositeSum_eq, proxySum_eq]
  have hM0 : 0 ≤ M 0 := (abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)
  have hM1 : 0 ≤ M 1 := by
    have h := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hcomb := combine_le hL1 hx0 (C₄ := 2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1)
    (C₅ := 2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃)) (by positivity)
    (by positivity)
  calc _ ≤ _ + _ := abs_sub_le _ (∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 N),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x γ (r + 2) (m i)) _
    _ ≤ _ := add_le_add hE4 hE5
    _ ≤ _ := hcomb
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real Filter
theorem eventually_le_log_rpow (a C: ℝ) (ha: 0 < a) :
    ∀ᶠ x : ℝ in atTop, C ≤ Real.log x ^ a :=
  tendsto_log_atTop.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop C)
theorem eventually_lay (K: ℕ) (CN: ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 * (|CN| * logLogLog x + 2) * K ≤ 4 / 100 * logLog x := by
  filter_upwards [eventually_sq_le_logLog (50 * K * (|CN| + 2)) 1 one_pos,
    eventually_le_logLogLog 0] with x hx hs
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : |CN| * logLogLog x + 2 ≤ (|CN| + 2) * (logLogLog x ^ 2 + 1) := by
    nlinarith [abs_nonneg CN, sq_nonneg (logLogLog x - 1)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 50 * (K : ℝ) by positivity)
  nlinarith
theorem eventually_small (c: ℝ) (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.exp (2 * Real.log x ^ (19 / 100 : ℝ)) ≤ x ^ (c / logLog x ^ 20) := by
  filter_upwards [eventually_logLog_rpow_le 20 (1 / 100) (by norm_num),
    eventually_log_rpow_le_mul (20 / 100) 1 (c / 2) (by norm_num) (by positivity),
    eventually_le_log 1, eventually_le_logLog 1, eventually_gt_atTop 0]
    with x h1 h2 hL hT hx
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  have hL0 : 0 < Real.log x := by linarith
  have hT20 : 0 < logLog x ^ (20 : ℕ) := by positivity
  rw [Real.rpow_one] at h2
  rw [show logLog x ^ (20 : ℝ) = logLog x ^ (20 : ℕ) by norm_cast] at h1
  rw [mul_div_assoc', le_div_iff₀ hT20]
  have h3 : Real.log x ^ (19 / 100 : ℝ) * Real.log x ^ (1 / 100 : ℝ) =
      Real.log x ^ (20 / 100 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.log x ^ (19 / 100 : ℝ) by
    positivity)
  nlinarith
theorem eventually_Tc (c₃: ℝ) (hc₃: 0 < c₃) :
    ∀ᶠ x : ℝ in atTop, 1 / c₃ ≤ logLog x ^ (4 : ℕ) := by
  filter_upwards [eventually_le_logLog ((1 / c₃) ^ (1 / 4 : ℝ) + 1)] with x hx
  have h1 : (1 / c₃) ^ (1 / 4 : ℝ) ≤ logLog x := by linarith
  calc 1 / c₃ = ((1 / c₃) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ logLog x ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h1 _
theorem eventually_jY (b: ℝ) (hb: 0 ≤ b) :
    ∀ᶠ x : ℝ in atTop, 2 * (b * (logLogLog x + 1)) + 4 ≤ Real.log x ^ (1 / 2 : ℝ) := by
  filter_upwards [eventually_sq_le_logLog (4 * b + 4) 1 one_pos,
    eventually_logLog_rpow_le 1 (1 / 2) (by norm_num), eventually_le_logLogLog 0,
    eventually_le_log 1] with x h1 h2 hs hL
  have hT : logLog x ^ (1 : ℝ) = logLog x := Real.rpow_one _
  rw [hT] at h2
  have h3 : 2 * (b * (logLogLog x + 1)) + 4 ≤ (4 * b + 4) * (logLogLog x ^ 2 + 1) := by
    nlinarith [sq_nonneg (logLogLog x - 1)]
  linarith
theorem eventually_le_div (C: ℝ) :
    ∀ᶠ x : ℝ in atTop, C ≤ Real.log x / logLog x ^ 25 := by
  filter_upwards [eventually_logLog_rpow_le 25 (1 / 2) (by norm_num),
    eventually_le_log_rpow (1 / 2) C (by norm_num), eventually_le_log 1,
    eventually_le_logLog 1] with x h1 h2 hL hT
  have hL0 : 0 < Real.log x := by linarith
  rw [show logLog x ^ (25 : ℝ) = logLog x ^ (25 : ℕ) by norm_cast] at h1
  rw [le_div_iff₀ (by positivity)]
  have h3 : Real.log x ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hL0]; norm_num
  rcases le_or_gt C 0 with hC | hC
  · have : 0 ≤ Real.log x := hL0.le
    nlinarith [pow_pos (show (0 : ℝ) < logLog x by linarith) 25]
  · have := mul_le_mul h2 h1 (by positivity) (by positivity)
    linarith
theorem eventually_le_gammaL (C: ℝ) :
    ∀ᶠ x : ℝ in atTop, C ≤ logLog x ^ (-21 : ℝ) * Real.log x := by
  filter_upwards [eventually_logLog_rpow_le 21 (1 / 2) (by norm_num),
    eventually_le_log_rpow (1 / 2) C (by norm_num), eventually_le_log 1,
    eventually_le_logLog 1] with x h1 h2 hL hT
  have hL0 : 0 < Real.log x := by linarith
  have hT0 : 0 < logLog x := by linarith
  rw [Real.rpow_neg hT0.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have h3 : Real.log x ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hL0]; norm_num
  rcases le_or_gt C 0 with hC | hC
  · have : 0 < logLog x ^ (21 : ℝ) := by positivity
    nlinarith
  · have := mul_le_mul h2 h1 (by positivity) (by positivity)
    linarith
theorem eventually_L3 (κ: ℝ) (hκ: 0 < κ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 ≤ κ * x := by
  filter_upwards [eventually_mul_log_rpow_le (1 / κ) 3 1 one_pos, eventually_ge_atTop 1]
    with x hx hx1
  rw [Real.rpow_one, show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by norm_cast] at hx
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hκ] at hx
  linarith
theorem eventually_N2 (κ: ℝ) (hκ: 0 < κ) :
    ∀ᶠ x : ℝ in atTop, (⌊κ * x + 1⌋₊ : ℝ) + 1 ≤ x ^ 2 := by
  filter_upwards [eventually_ge_atTop (κ + 2)] with x hx
  have h1 := Nat.floor_le (show 0 ≤ κ * x + 1 by nlinarith)
  nlinarith
theorem eventually_rank (E c₃: ℝ) (hc₃: 0 < c₃) :
    ∀ᶠ x : ℝ in atTop, 2 * Real.exp 1 * (Real.log (Real.log x ^ (45 / 100 : ℝ) / Real.log 2) +
        E / Real.log 2 + 1 / 2) + Real.log (Real.log x / logLog x ^ 25 / c₃) ≤
      logLog x ^ (-21 : ℝ) * Real.log x ^ (55 / 100 : ℝ) := by
  set D := 2 * Real.exp 1 * (3 + |E| / Real.log 2) + 2 + |Real.log c₃| with hD
  filter_upwards [eventually_logLog_rpow_le 22 (1 / 2) (by norm_num),
    eventually_le_log_rpow (5 / 100) D (by norm_num), eventually_le_log 2,
    eventually_le_logLog 1] with x h1 h2 hL hT
  set L := Real.log x
  set T := logLog x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h := Real.log_le_log (by norm_num) h12
    rw [one_div, Real.log_inv] at h
    linarith
  have hA : Real.log (L ^ (45 / 100 : ℝ) / Real.log 2) ≤ T + 1 := by
    rw [Real.log_div (by positivity) hl2.ne', Real.log_rpow hL0]
    have hTL : Real.log L = T := rfl
    rw [hTL]
    have : (45 / 100 : ℝ) * T ≤ T := by nlinarith
    linarith
  have hB : Real.log (L / T ^ 25 / c₃) ≤ T + |Real.log c₃| := by
    have hT25 : 1 ≤ T ^ 25 := one_le_pow₀ hT
    have hpos : 0 < L / T ^ 25 / c₃ := by positivity
    have hle : L / T ^ 25 / c₃ ≤ L / c₃ :=
      div_le_div_of_nonneg_right (div_le_self hL0.le hT25) hc₃.le
    calc Real.log (L / T ^ 25 / c₃) ≤ Real.log (L / c₃) := Real.log_le_log hpos hle
      _ = T - Real.log c₃ := Real.log_div hL0.ne' hc₃.ne'
      _ ≤ T + |Real.log c₃| := by linarith [neg_abs_le (Real.log c₃)]
  have hE : E / Real.log 2 ≤ |E| / Real.log 2 :=
    div_le_div_of_nonneg_right (le_abs_self E) hl2.le
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hLHS : 2 * Real.exp 1 * (Real.log (L ^ (45 / 100 : ℝ) / Real.log 2) + E / Real.log 2 +
      1 / 2) + Real.log (L / T ^ 25 / c₃) ≤ D * T := by
    have h1' : Real.log (L ^ (45 / 100 : ℝ) / Real.log 2) + E / Real.log 2 + 1 / 2 ≤
        (3 + |E| / Real.log 2) * T := by
      have : 0 ≤ |E| / Real.log 2 := by positivity
      nlinarith
    have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 2 * Real.exp 1 by positivity)
    have : |Real.log c₃| ≤ |Real.log c₃| * T := le_mul_of_one_le_right (abs_nonneg _) hT
    rw [hD]
    nlinarith
  have hRHS : D * T ≤ T ^ (-21 : ℝ) * L ^ (55 / 100 : ℝ) := by
    rw [Real.rpow_neg hT0.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have e : T * T ^ (21 : ℝ) = T ^ (22 : ℝ) := by
      rw [← Real.rpow_one_add' hT0.le (by norm_num)]; norm_num
    have e2 : L ^ (5 / 100 : ℝ) * L ^ (1 / 2 : ℝ) ≤ L ^ (55 / 100 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    calc D * T * T ^ (21 : ℝ) = D * T ^ (22 : ℝ) := by rw [mul_assoc, e]
      _ ≤ L ^ (5 / 100 : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ ≤ L ^ (55 / 100 : ℝ) := e2
  linarith
theorem eventually_F3 (b: ℝ) (hb: 0 ≤ b) :
    ∀ᶠ x : ℝ in atTop, b * (logLogLog x + 1) + 1 ≤ Real.log x ^ (1 / 200 : ℝ) := by
  filter_upwards [eventually_exp_le_log_rpow (2 * b + 2) (1 / 200) (by norm_num),
    eventually_le_logLogLog 0] with x hx hs
  refine le_trans ?_ hx
  have h1 : b * (logLogLog x + 1) + 1 ≤ (2 * b + 2) * (logLogLog x ^ 2 + 1) := by
    nlinarith [sq_nonneg (logLogLog x - 1)]
  linarith [Real.add_one_le_exp ((2 * b + 2) * (logLogLog x ^ 2 + 1))]
theorem eventually_largeX {q: ℝ} {K: ℕ} {CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2: ℝ}
    (hc : 0 < c) (hκ : 1 < κ) (hc₃ : 0 < c₃)
    (hbox : ∀ᶠ x : ℝ in atTop, BoxBound q K c Ch Cj κ C₂ x) :
    ∀ᶠ x : ℝ in atTop, LargeX q K CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 x := by
  have hκ0 : 0 < κ := by linarith
  have hb : (0 : ℝ) ≤ |Cj| + 1 := by positivity
  filter_upwards [hbox, eventually_ge_atTop (4 * κ + 4), eventually_le_log 16,
    eventually_le_log L₀, eventually_le_logLog 50, eventually_le_logLogLog 1,
    eventually_presieveExponent_bounds c Ch hc, eventually_lay K CN, eventually_small c hc,
    eventually_logLog_rpow_le 21 (72 / 100) (by norm_num),
    eventually_logLog_rpow_le 25 (1 / 2) (by norm_num), eventually_Tc c₃ hc₃,
    eventually_jY (|Cj| + 1) hb, eventually_N2 κ hκ0, eventually_L3 κ hκ0,
    eventually_le_div C₁r, eventually_le_gammaL EM2, eventually_le_div EM2,
    eventually_le_log_rpow (45 / 100) EM1 (by norm_num), eventually_rank EM2 c₃ hc₃,
    eventually_le_log_rpow (28 / 100) 2 (by norm_num),
    eventually_exp_pow_le_log_rpow 3 (2 * (|Cj| + 1) + 216 * (|Cj| + 1) ^ 2) (1 / 200)
      (by norm_num),
    eventually_exp_le_log_rpow (endExp q K CN c E₂) (1 / 200) (by norm_num),
    eventually_F3 (|Cj| + 1) hb,
    eventually_logLog_rpow_le (CΦ * 1) (1 / 200) (by norm_num),
    eventually_logLog_rpow_le 42 (1 / 200) (by norm_num)]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
      h24 h25 h26
  exact ⟨h1, h2, h3, h4, h5, h6, h7.1, h7.2, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
end Erdos408.TypeII
end

section
namespace Erdos408
open Filter Real
theorem eventually_compositeSum_sub_proxySum (h₁: OneSidedTypeII) (q cw: ℝ) (hq: 0 < q)
    (hq₁ : q < 1) (hcw : 0 < cw) (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (CN c Ch Cj κ CΦ : ℝ) (M : ℕ → ℝ), 0 < c → 1 < κ →
      ∃ C c' : ℝ, 0 < c' ∧ ∀ᶠ x : ℝ in atTop,
        ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ) (j : ℕ),
          AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
          2 ≤ j → j ≤ compositeCutoff Cj x →
          |compositeSum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B -
              proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
            C * (x / Real.log x) * Real.log x ^ (-c') := by
  have hcw1 : cw ≤ 1 := by nlinarith
  obtain ⟨K₀, hK₀⟩ := TypeII.typeII_box h₁ hq hq₁ fun CX B => eventually_kernel_premise CX B
  refine ⟨max K₀ 1, fun K hK CN c Ch Cj κ CΦ M hc hκ => ?_⟩
  obtain ⟨C₂, hC₂, hbox⟩ := hK₀ K (le_of_max_le_left hK) c Ch Cj κ hc hκ
    fun A Cm Kan => eventually_proxyTwist c Ch Cj A Cm Kan hc
  obtain ⟨c₃, hc₃, hmert⟩ := TypeII.mertens_third_lower
  obtain ⟨A₁, C₁r, hA₁, hG⟩ := TypeII.sum_dampedWeight_le
  obtain ⟨E₂, hE₂0, hE₂⟩ := TypeII.sum_inv_primes_le
  obtain ⟨L₀, hL₀⟩ := TypeII.harmonicMass_band_ge
  obtain ⟨EM1, hEM10, hEM1⟩ := mertens_first
  obtain ⟨EM2, -, hEM2⟩ := mertens_second
  refine ⟨2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1 +
    2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃), 1 / 20, by norm_num, ?_⟩
  filter_upwards [TypeII.eventually_largeX (CN := CN) (CΦ := CΦ) (C₁r := C₁r) (E₂ := E₂)
    (L₀ := L₀) (EM1 := EM1) (EM2 := EM2) hc hκ hc₃ hbox] with x hX
  exact TypeII.final_at hq hq₁ hcw.le hcw1 (le_of_max_le_right hK) hc hκ hC₂ hc₃ hmert hA₁ hG
    hE₂0 hE₂ hL₀ hEM10 hEM1 hEM2 hX
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset Sieve
set_option maxRecDepth 4096 in
lemma eventually_smooth_rectangle_nonneg (h₁: OneSidedTypeII) (h₂: TwoSidedCorrelation)
    (h₃ : BlockSieve) (c κ CΦ : ℝ) (M : ℕ → ℝ) (hc : 0 < c) (hκ : 1 < κ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ),
        AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
        Real.log x / x *
            |∑ p ∈ primesIcc 2 (κ * x + 1),
              Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
          7 * (logLog x ^ 300)⁻¹ := by
  obtain ⟨K₀, hK₀⟩ := eventually_compositeSum_sub_proxySum h₁ (1 / 2) (1 / 12) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  set K := max K₀ 1
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨C₁, c₁, hc₁, hTII⟩ := hK₀ K (le_max_left _ _) (30000 * K) c 200 1001 κ CΦ M hc hκ
  obtain ⟨C₂, c₂, hc₂, hAll⟩ := eventually_abs_proxySum_le h₂ (1 / 2) (1 / 12) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) K (30000 * K) c 200 1001 κ CΦ M hK hc hκ
  obtain ⟨C₁₀, h10⟩ := eventually_mark_removal h₃ hK (30000 * K) (CΦ := CΦ) M hc
    (by norm_num : (0 : ℝ) < 200) hκ
  obtain ⟨CP, hpre⟩ := eventually_presieve h₃ hK (30000 * K) (CΦ := CΦ) M hc
    (by norm_num : (0 : ℝ) < 200) hκ
  obtain ⟨C₃, htail⟩ := eventually_composite h₃ hK (30000 * K) (CΦ := CΦ) M 1001 hc
    (by norm_num : (0 : ℝ) < 200) hκ
  filter_upwards [hTII, hAll, h10, hpre, htail, eventually_savings hK hc (lt_min hc₁ hc₂),
    eventually_slot_size hc, eventually_inertPoly_mem hK (30000 * K),
    tendsto_logLog.eventually_ge_atTop (|CP| + |C₃| + (|C₁| + |C₂|) + |C₁₀| + 2),
    eventually_ge_atTop (κ + 1), tendsto_log_atTop.eventually_ge_atTop 1]
    with x hTIIx hAllx h10x hprex htailx ⟨hT, heh, hj2, he1, hiL, hLz, hLc, hJ⟩ hsize hP hTC
      hxκ hL k hk u v B Φ hslot hB hΦ
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hB' : ∀ Q, |B Q| ≤ 1 := fun Q => by rw [abs_le]; constructor <;> linarith [hB Q]
  set T := logLog x
  set J := compositeCutoff 1001 x
  set Pw := inertPoly (1 / 2) (1 / 12) K (30000 * K) x
  set c' := min c₁ c₂
  set C₁₂ := |C₁| + |C₂|
  have hcomp : ∀ j ∈ Icc 2 J, |((j.factorial : ℝ))⁻¹ *
      compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B| ≤
      C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by
    intro j hj
    obtain ⟨hj2', hjJ⟩ := mem_Icc.1 hj
    have h1 := hTIIx k hk u v B Φ j hslot hB hΦ hj2' hjJ
    have h2 := hAllx k hk u v B Φ j hslot hB hΦ hj2' hjJ
    have hLc₁ : Real.log x ^ (-c₁) ≤ Real.log x ^ (-c') :=
      rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
    have hLc₂ : Real.log x ^ (-c₂) ≤ Real.log x ^ (-c') :=
      rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
    have hpos : 0 ≤ x / Real.log x := by positivity
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hf1 : (1 : ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
    have hfi : ((j.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf1
    rw [abs_mul, abs_of_pos (inv_pos.2 hf)]
    set Comp := compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
    set Prox := proxySum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
    have h3 : |Comp| ≤ C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by
      have e1 : C₁ * (x / Real.log x) * Real.log x ^ (-c₁) ≤
          |C₁| * (x / Real.log x * Real.log x ^ (-c')) := by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hLc₁ hpos) (by positivity)
          (abs_nonneg _)
      have e2 : C₂ * (x / Real.log x) * Real.log x ^ (-c₂) ≤
          |C₂| * (x / Real.log x * Real.log x ^ (-c')) := by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hLc₂ hpos) (by positivity)
          (abs_nonneg _)
      have e3 := abs_sub_abs_le_abs_sub Comp Prox
      simp only [C₁₂]
      linarith
    calc (j.factorial : ℝ)⁻¹ * |Comp| ≤ 1 * |Comp| := mul_le_mul_of_nonneg_right hfi (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h3
  have hcompsum : |∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ *
      compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B| ≤
      x / Real.log x * (J * (C₁₂ * Real.log x ^ (-c'))) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hcomp).trans ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((J + 1 - 2 : ℕ) : ℝ) ≤ J := by exact_mod_cast (by omega : J + 1 - 2 ≤ J)
    have : 0 ≤ C₁₂ * (x / Real.log x * Real.log x ^ (-c')) := by positivity
    calc ((J + 1 - 2 : ℕ) : ℝ) * (C₁₂ * (x / Real.log x * Real.log x ^ (-c')))
        ≤ J * (C₁₂ * (x / Real.log x * Real.log x ^ (-c'))) :=
          mul_le_mul_of_nonneg_right hcard this
      _ = _ := by ring
  have hfC : ∀ p ∈ primesIcc 2 (κ * x + 1),
      |slotCount x u v B (p - 1) - slotMean x u v B| ≤ T ^ 62 := by
    intro p hp
    obtain ⟨hpp, hpY⟩ := mem_primesIcc_two.1 hp
    have hp2 := hpp.two_le
    have hpx : ((p - 1 : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith only [hpY, mul_le_mul_of_nonneg_right (show κ ≤ x by linarith only [hxκ]) hx0.le]
    have h1 := (hsize k hk u v B hslot hB').1 (p - 1) (by omega) hpx
    have h2 := (hsize k hk u v B hslot hB').2
    have h61 : T ^ 4 ≤ T ^ 61 := pow_le_pow_right₀ hT (by norm_num)
    have h62 : 2 * T ^ 61 ≤ T ^ 62 := by
      have : T ^ 62 = T ^ 61 * T := pow_succ T 61
      have hT2 : (2 : ℝ) ≤ T := by
        have := abs_nonneg CP
        have := abs_nonneg C₃
        have := abs_nonneg C₁₀
        have := abs_nonneg C₁
        have := abs_nonneg C₂
        linarith
      have hT61 : 0 ≤ T ^ 61 := by positivity
      rw [this, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hT2 hT61
    calc _ ≤ |slotCount x u v B (p - 1)| + |slotMean x u v B| := abs_sub _ _
      _ ≤ T ^ 62 := by linarith
  have hR : |∑ p ∈ primesIcc 2 (κ * x + 1),
      Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
      x / Real.log x * (T ^ 62 * (C₁₀ * (T ^ 22 *
        exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ p ∈ primesIcc 2 (κ * x + 1), |Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) *
        (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
        T ^ 62 * (Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1))) := by
      intro p hp
      have h0 : 0 ≤ Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) :=
        mul_nonneg (hΦ.2.1 _) (by linarith [(hP (p - 1)).2])
      rw [abs_mul, abs_of_nonneg h0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfC p hp) h0
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    calc T ^ 62 * ∑ p ∈ primesIcc 2 (κ * x + 1), Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1))
        ≤ T ^ 62 * (C₁₀ * (x / Real.log x) * (T ^ 22 *
          exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x)) :=
          mul_le_mul_of_nonneg_left (h10x Φ hΦ) (by positivity)
      _ = _ := by ring
  have hpre' := hprex k hk u v B Φ hslot hB hΦ
  have htail' := htailx k hk u v B Φ hslot hB' hΦ
  set S₀ := presieved κ x (x ^ presieveExponent c 200 x)
    (fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K (30000 * K) x u v B m)
  set Sc := ∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ *
    compositeSum (1 / 2) (1 / 12) K (30000 * K) x (presieveExponent c 200 x) κ j Φ u v B
  set A := ∑ p ∈ primesIcc 2 (κ * x + 1),
    Φ (((p : ℝ) - 1) / x) * endpoint (1 / 2) (1 / 12) K (30000 * K) x u v B (p - 1)
  set R := ∑ p ∈ primesIcc 2 (κ * x + 1),
    Φ (((p : ℝ) - 1) / x) * (1 - Pw (p - 1)) * (slotCount x u v B (p - 1) - slotMean x u v B)
  have hdec : ∑ p ∈ primesIcc 2 (κ * x + 1),
      Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) =
      (S₀ - (S₀ - A - Sc) - Sc) + R := by
    have : A + R = ∑ p ∈ primesIcc 2 (κ * x + 1),
        Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      simp only [endpoint, Pw]
      ring
    rw [← this]
    ring
  rw [hdec]
  have hbound : |(S₀ - (S₀ - A - Sc) - Sc) + R| ≤ x / Real.log x *
      (CP * (T ^ 4 * T ^ 22 * exp (-(sieveDepth 200 x : ℝ)) + T ^ 4 * (1 / Real.log x)) +
        C₃ * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) +
          T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹) +
        J * (C₁₂ * Real.log x ^ (-c')) + T ^ 62 * (C₁₀ * (T ^ 22 *
          exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) + 1 / Real.log x))) := by
    have h1 : |(S₀ - (S₀ - A - Sc) - Sc) + R| ≤ |S₀| + |S₀ - A - Sc| + |Sc| + |R| := by
      have := abs_add_le (S₀ - (S₀ - A - Sc) - Sc) R
      have := abs_sub (S₀ - (S₀ - A - Sc)) Sc
      have := abs_sub S₀ (S₀ - A - Sc)
      linarith
    have e1 : CP * (x / Real.log x) * (T ^ 4 * T ^ 22 * exp (-(sieveDepth 200 x : ℝ)) +
        T ^ 4 * (1 / Real.log x)) = x / Real.log x * (CP * (T ^ 4 * T ^ 22 *
          exp (-(sieveDepth 200 x : ℝ)) + T ^ 4 * (1 / Real.log x))) := by ring
    have e2 : C₃ * (x / Real.log x) * (T ^ 62 * (Real.log x / x ^ presieveExponent c 200 x) +
        T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹) = x / Real.log x * (C₃ * (T ^ 62 *
          (Real.log x / x ^ presieveExponent c 200 x) + T ^ 62 * T ^ 44 * ((2 : ℝ) ^ J)⁻¹)) := by
      ring
    rw [e1] at hpre'
    rw [e2] at htail'
    rw [mul_add, mul_add, mul_add]
    linarith
  have hfin := final_budget hT (exp_pos _).le heh (by positivity) hiL (by positivity) hLz
    (by positivity) hj2 (exp_pos _).le he1 (by positivity) hLc hJ
    (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
    (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
    (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg CP, abs_nonneg C₃,
      abs_nonneg C₁₀])
    (by positivity)
    (by linarith [abs_nonneg CP, abs_nonneg C₃, abs_nonneg C₁₀, abs_nonneg C₁, abs_nonneg C₂])
    (C₂ := CP) (C₃ := C₃) (C₁₂ := C₁₂) (C₁₀ := C₁₀)
  calc Real.log x / x * |(S₀ - (S₀ - A - Sc) - Sc) + R|
      ≤ Real.log x / x * (x / Real.log x * _) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by field_simp
    _ ≤ 7 * (T ^ 300)⁻¹ := hfin
theorem eventually_smooth_rectangle (h₁: OneSidedTypeII) (h₂: TwoSidedCorrelation)
    (c κ CΦ : ℝ) (M : ℕ → ℝ) (hc : 0 < c) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ),
        AdmissibleSlots c x u v → (∀ Q, |B Q| ≤ 1) → IsCutoff κ CΦ M x Φ →
        Real.log x / x *
            |∑ p ∈ primesIcc 2 (κ * x + 1),
              Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B)| ≤
          C * logLog x ^ (-300 : ℝ) := by
  refine ⟨14, ?_⟩
  filter_upwards [eventually_smooth_rectangle_nonneg h₁ h₂ blockSieve c κ CΦ M hc hκ,
    tendsto_logLog.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with x hx hT hx1 k hk u v B Φ hslot hB hΦ
  set B₁ : (Fin k → ℕ) → ℝ := fun Q => max (B Q) 0
  set B₂ : (Fin k → ℕ) → ℝ := fun Q => max (-B Q) 0
  have hB₁ : ∀ Q, 0 ≤ B₁ Q ∧ B₁ Q ≤ 1 := fun Q =>
    ⟨le_max_right _ _, max_le (le_abs_self _ |>.trans (hB Q)) zero_le_one⟩
  have hB₂ : ∀ Q, 0 ≤ B₂ Q ∧ B₂ Q ≤ 1 := fun Q =>
    ⟨le_max_right _ _, max_le (neg_le_abs _ |>.trans (hB Q)) zero_le_one⟩
  have hBeq : B = fun Q => B₁ Q - B₂ Q := funext fun Q => (max_zero_sub_max_neg_zero_eq_self _).symm
  have hsplit : ∑ p ∈ primesIcc 2 (κ * x + 1),
      Φ (((p : ℝ) - 1) / x) * (slotCount x u v B (p - 1) - slotMean x u v B) =
      ∑ p ∈ primesIcc 2 (κ * x + 1),
        Φ (((p : ℝ) - 1) / x) * (slotCount x u v B₁ (p - 1) - slotMean x u v B₁) -
      ∑ p ∈ primesIcc 2 (κ * x + 1),
        Φ (((p : ℝ) - 1) / x) * (slotCount x u v B₂ (p - 1) - slotMean x u v B₂) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [hBeq, slotCount_sub, slotMean_sub]
    ring
  have h1 := hx k hk u v B₁ Φ hslot hB₁ hΦ
  have h2 := hx k hk u v B₂ Φ hslot hB₂ hΦ
  have hLx : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg hx1) (by linarith)
  rw [rpow_neg hT.le, show (300 : ℝ) = ((300 : ℕ) : ℝ) by norm_num, rpow_natCast, hsplit]
  calc Real.log x / x * |_ - _| ≤ Real.log x / x * (|_| + |_|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hLx
    _ ≤ 7 * (logLog x ^ 300)⁻¹ + 7 * (logLog x ^ 300)⁻¹ := by rw [mul_add]; linarith
    _ = 14 * (logLog x ^ 300)⁻¹ := by ring
end Erdos408
end

section
namespace Erdos408
open Filter Real Chebyshev
namespace Unsmooth
lemma exists_abs_iteratedDeriv_smoothTransition_le (r: ℕ) :
    ∃ K : ℝ, ∀ y, |iteratedDeriv r smoothTransition y| ≤ K := by
  have hcont : Continuous (iteratedDeriv r smoothTransition) :=
    smoothTransition.contDiff.continuous_iteratedDeriv r (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max K 1, fun y => ?_⟩
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · exact (hK y hy).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rcases r with _ | r
  · rw [iteratedDeriv_zero, abs_le]
    exact ⟨by linarith [smoothTransition.nonneg y], smoothTransition.le_one y⟩
  have hloc : ∃ c : ℝ, smoothTransition =ᶠ[nhds y] fun _ => c := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    rcases hy with h | h
    · exact ⟨0, by filter_upwards [Iio_mem_nhds h] with z hz using
        smoothTransition.zero_of_nonpos hz.le⟩
    · exact ⟨1, by filter_upwards [Ioi_mem_nhds h] with z hz using
        smoothTransition.one_of_one_le hz.le⟩
  obtain ⟨c, hc⟩ := hloc
  rw [hc.iteratedDeriv_eq, iteratedDeriv_const]
  simp
noncomputable def transitionBound (r : ℕ) : ℝ :=
  (exists_abs_iteratedDeriv_smoothTransition_le r).choose
lemma abs_iteratedDeriv_smoothTransition_le (r: ℕ) (y: ℝ) :
    |iteratedDeriv r smoothTransition y| ≤ transitionBound r :=
  (exists_abs_iteratedDeriv_smoothTransition_le r).choose_spec y
lemma iteratedDeriv_smoothTransition_affine (r: ℕ) (W a: ℝ) :
    iteratedDeriv r (fun t => smoothTransition (W * t + a)) =
      fun t => W ^ r * iteratedDeriv r smoothTransition (W * t + a) := by
  rw [iteratedDeriv_comp_const_mul (f := fun z => smoothTransition (z + a))
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)) W]
  funext t
  rw [iteratedDeriv_comp_add_const]
noncomputable def upperCutoff (W t : ℝ) : ℝ :=
  smoothTransition (W * (t - 1) + 2) - smoothTransition (W * (t - 2))
lemma upperCutoff_eq (W: ℝ) :
    upperCutoff W =
      (fun t => smoothTransition (W * t + (2 - W))) -
        fun t => smoothTransition (W * t + -(2 * W)) := by
  funext t
  simp only [upperCutoff, Pi.sub_apply]
  ring_nf
lemma contDiff_upperCutoff (W: ℝ): ContDiff ℝ ((⊤ : ℕ∞): WithTop ℕ∞) (upperCutoff W) := by
  unfold upperCutoff
  fun_prop
lemma upperCutoff_eq_one {W t: ℝ} (hW: 0 < W) (h₁: 1 - 1 / W ≤ t) (h₂: t ≤ 2) :
    upperCutoff W t = 1 := by
  have hW' : W * (1 / W) = 1 := by field_simp
  have h₁' := mul_le_mul_of_nonneg_left h₁ hW.le
  rw [upperCutoff, smoothTransition.one_of_one_le (by nlinarith),
    smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hW.le (by linarith))]
  norm_num
lemma upperCutoff_mem_Icc {W: ℝ} (hW: 0 < W) (t: ℝ) :
    0 ≤ upperCutoff W t ∧ upperCutoff W t ≤ 1 := by
  rcases le_or_gt t 2 with ht | ht
  · rw [upperCutoff,
      smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hW.le (by linarith)),
      sub_zero]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [upperCutoff, smoothTransition.one_of_one_le (by nlinarith)]
    constructor <;> linarith [smoothTransition.nonneg (W * (t - 2)),
      smoothTransition.le_one (W * (t - 2))]
lemma mem_Ioo_of_upperCutoff_ne_zero {W t: ℝ} (hW: 0 < W) (h: upperCutoff W t ≠ 0) :
    1 - 2 / W < t ∧ t < 2 + 1 / W := by
  have hW₁ : W * (1 / W) = 1 := by field_simp
  have hW₂ : W * (2 / W) = 2 := by field_simp
  have h2W : 0 < 2 / W := by positivity
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  apply h
  rcases hc with ht | ht
  · have ht' := mul_le_mul_of_nonneg_left ht hW.le
    rw [upperCutoff, smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hW.le (by linarith)),
      sub_zero]
  · have ht' := mul_le_mul_of_nonneg_left ht hW.le
    have h1W : 0 < 1 / W := by positivity
    rw [upperCutoff, smoothTransition.one_of_one_le (by nlinarith),
      smoothTransition.one_of_one_le (by nlinarith), sub_self]
lemma abs_iteratedDeriv_upperCutoff_le {W: ℝ} (hW: 0 < W) (r: ℕ) (t: ℝ) :
    |iteratedDeriv r (upperCutoff W) t| ≤ 2 * transitionBound r * W ^ r := by
  rw [upperCutoff_eq, iteratedDeriv_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_smoothTransition_affine, iteratedDeriv_smoothTransition_affine, ← mul_sub,
    abs_mul, abs_of_pos (pow_pos hW r)]
  have h₁ := abs_iteratedDeriv_smoothTransition_le r (W * t + (2 - W))
  have h₂ := abs_iteratedDeriv_smoothTransition_le r (W * t + -(2 * W))
  have := abs_sub (iteratedDeriv r smoothTransition (W * t + (2 - W)))
    (iteratedDeriv r smoothTransition (W * t + -(2 * W)))
  nlinarith [pow_pos hW r]
set_option maxRecDepth 4096 in
lemma isCutoff_upperCutoff {x: ℝ} (hT: 3 ≤ logLog x) :
    IsCutoff 3 400 (fun r => 2 * transitionBound r) x (upperCutoff (logLog x ^ 400)) := by
  have hW : 3 ≤ logLog x ^ 400 :=
    hT.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hW0 : 0 < logLog x ^ 400 := by linarith
  refine ⟨contDiff_upperCutoff _, fun t => (upperCutoff_mem_Icc hW0 t).1, fun t ht => ?_,
    fun r t => ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_Ioo_of_upperCutoff_ne_zero hW0 ht
    have : 1 / logLog x ^ 400 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hW
    have h2 : 2 / logLog x ^ 400 = 2 * (1 / logLog x ^ 400) := by ring
    constructor <;> linarith
  · rw [show (400 : ℝ) * r = ((400 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul]
    exact abs_iteratedDeriv_upperCutoff_le hW0 r t
lemma exists_abs_psi_sub_le: ∃ c > (0: ℝ), c ≤ 1 ∧ ∃ C ≥ (0: ℝ), ∀ y: ℝ, 2 ≤ y →
    |ψ y - y| ≤ C * y ^ (1 - c) := by
  obtain ⟨c, hc, C, h⟩ := sum_vonMangoldt_mul_char_sub_le
  refine ⟨min c 1, lt_min hc one_pos, min_le_right _ _, max C 0, le_max_right _ _,
    fun y hy => ?_⟩
  have h₁ := h 1 (1 : DirichletCharacter ℂ 1) y hy
  have hone : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) n = 1 := fun n =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) - (y : ℂ) =
      ((ψ y - y : ℝ) : ℂ) := by
    rw [psi, ← Finset.Icc_add_one_left_eq_Ioc]
    push_cast
    simp
  simp only [hone, mul_one, ite_true] at h₁
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, Nat.cast_one, Real.one_rpow, mul_one] at h₁
  calc |ψ y - y| ≤ C * y ^ (1 - c) := h₁
    _ ≤ max C 0 * y ^ (1 - min c 1) :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith [min_le_left c 1])) (by positivity) (le_max_right _ _)
lemma psi_sub_psi {a b: ℝ} (hab: a ≤ b) :
    ψ b - ψ a = ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [psi, psi, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab)]
  ring
lemma theta_sub_theta {a b: ℝ} (hab: a ≤ b) :
    θ b - θ a = ∑ p ∈ primesIoc a b, Real.log p := by
  have h := Finset.sum_Ioc_consecutive (fun p ↦ if p.Prime then Real.log p else 0)
    (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab)
  simp only [theta, primesIoc, Finset.sum_filter] at *
  linarith
lemma sum_log_primesIoc_le_psi_sub {a b: ℝ} (hab: a ≤ b) :
    ∑ p ∈ primesIoc a b, Real.log p ≤ ψ b - ψ a := by
  rw [psi_sub_psi hab, primesIoc]
  calc ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log p
      = ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
        Finset.sum_congr rfl fun p hp =>
          (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
lemma card_primesIoc_mul_log_le {a b: ℝ} (ha: 1 ≤ a) (hab: a ≤ b) :
    ((primesIoc a b).card : ℝ) * Real.log a ≤ ψ b - ψ a := by
  refine le_trans ?_ (sum_log_primesIoc_le_psi_sub hab)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p hp => Real.log_le_log (by linarith) (mem_primesIoc.1 hp).2.1.le
lemma exists_card_primesIoc_le: ∃ c > (0: ℝ), ∃ C ≥ (0: ℝ), ∀ x: ℝ, 4 ≤ x → ∀ a b: ℝ,
    x / 2 ≤ a → a ≤ b → b ≤ 3 * x →
      ((primesIoc a b).card : ℝ) ≤ 2 / Real.log x * ((b - a) + C * x ^ (1 - c)) := by
  obtain ⟨c, hc, hc₁, C, hC, hψ⟩ := exists_abs_psi_sub_le
  refine ⟨c, hc, 6 * C, by positivity, fun x hx a b ha hab hb => ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hla : Real.log x / 2 ≤ Real.log a := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_le_log (by norm_num) hx
    have := Real.log_le_log (by linarith) ha
    rw [Real.log_div (by linarith) (by norm_num)] at this
    linarith
  have h3 : ∀ y : ℝ, 0 ≤ y → y ≤ 3 * x → y ^ (1 - c) ≤ 3 * x ^ (1 - c) := by
    intro y hy0 hy
    calc y ^ (1 - c) ≤ (3 * x) ^ (1 - c) := Real.rpow_le_rpow hy0 hy (by linarith)
      _ = 3 ^ (1 - c) * x ^ (1 - c) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * x ^ (1 - c) := by
        gcongr
        calc (3 : ℝ) ^ (1 - c) ≤ 3 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one 3
  have hψb := abs_le.1 (hψ b (by linarith))
  have hψa := abs_le.1 (hψ a (by linarith))
  have hb' := h3 b (by linarith) hb
  have ha' := h3 a (by linarith) (by linarith)
  have hcard := card_primesIoc_mul_log_le (by linarith) hab
  have hN : ((primesIoc a b).card : ℝ) * (Real.log x / 2) ≤ (b - a) + 6 * C * x ^ (1 - c) := by
    have := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (primesIoc a b).card)
    nlinarith
  calc ((primesIoc a b).card : ℝ) = (primesIoc a b).card * (Real.log x / 2) * (2 / Real.log x) := by
        field_simp
    _ ≤ ((b - a) + 6 * C * x ^ (1 - c)) * (2 / Real.log x) := by gcongr
    _ = _ := by ring
lemma eventually_card_dyadicPrimes_ge :
    ∀ᶠ x : ℝ in atTop, x / (4 * Real.log x) ≤ (dyadicPrimes x).card := by
  obtain ⟨c, hc, hc₁, C, hC, hψ⟩ := exists_abs_psi_sub_le
  have h₁ : ∀ᶠ x : ℝ in atTop, 12 * C ≤ x ^ c := (tendsto_rpow_atTop hc).eventually_ge_atTop _
  have h₂ : ∀ᶠ x : ℝ in atTop, Real.log x ≤ 1 / 32 * x ^ (1 / 2 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
      (c := 1 / 32) (by norm_num), eventually_ge_atTop 1] with x hx hx1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by positivity)] at hx
  filter_upwards [h₁, h₂, eventually_ge_atTop 4] with x h₁ h₂ hx
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hl2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx0.ne'
  have hpow : x ^ (1 - c) * x ^ c = x := by
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have hsave : 12 * C * x ^ (1 - c) ≤ x := by
    calc 12 * C * x ^ (1 - c) ≤ x ^ c * x ^ (1 - c) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = x := by rw [mul_comm, hpow]
  have h2x : (2 * x) ^ (1 - c) ≤ 2 * x ^ (1 - c) := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    gcongr
    calc (2 : ℝ) ^ (1 - c) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs2 : √2 ≤ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hs2x : √(2 * x) = √2 * √x := Real.sqrt_mul (by norm_num) x
  rw [← Real.sqrt_eq_rpow] at h₂
  have hpp : 2 * √(2 * x) * Real.log (2 * x) ≤ x / 4 := by
    rw [hs2x, hl2x]
    calc 2 * (√2 * √x) * (Real.log 2 + Real.log x) ≤ 2 * (2 * √x) * (2 * Real.log x) := by
          gcongr
          linarith
      _ = 8 * (√x * Real.log x) := by ring
      _ ≤ 8 * (√x * (1 / 32 * √x)) := by gcongr
      _ = x / 4 := by linear_combination (1 / 4) * hsq
  have hψ₂ := abs_le.1 (hψ (2 * x) (by linarith))
  have hψ₁ := abs_le.1 (hψ x (by linarith))
  have hθ₂ := psi_sub_theta_le (x := 2 * x) (by linarith)
  have hθ₁ := theta_le_psi x
  have hθ : x / 2 ≤ θ (2 * x) - θ x := by nlinarith
  have hsum : θ (2 * x) - θ x ≤ (dyadicPrimes x).card * Real.log (2 * x) := by
    rw [theta_sub_theta (by linarith), dyadicPrimes_eq_primesIoc, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp =>
      Real.log_le_log (by exact_mod_cast (mem_primesIoc.1 hp).1.pos) (mem_primesIoc.1 hp).2.2
  rw [div_le_iff₀ (by positivity)]
  have := Nat.cast_nonneg (α := ℝ) (dyadicPrimes x).card
  nlinarith
lemma abs_slotCount_le {x ε: ℝ} (hx: 1 < x) (hε: 0 < ε) {k: ℕ} (hk: k ≤ 2)
    {u v : Fin (k + 1) → ℝ} (hu : ∀ i, ε ≤ u i) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, |B Q| ≤ 1)
    {n : ℕ} (hn₀ : n ≠ 0) (hn : (n : ℝ) ≤ x ^ 2) :
    |slotCount x u v B n| ≤ (2 / ε + 1) ^ 3 := by
  set D := n.primeFactors.filter fun q : ℕ => x ^ ε < (q : ℝ)
  have hsub : (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n) ⊆
      Fintype.piFinset fun _ => D := by
    intro Q hQ
    obtain ⟨hQ, hdvd⟩ := Finset.mem_filter.1 hQ
    rw [slotTuples, Finset.mem_filter, Fintype.mem_piFinset] at hQ
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨-, hp, hlt⟩ := Finset.mem_filter.1 (hQ.1 i)
    refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp,
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd, hn₀⟩, ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le hx.le (hu i)).trans_lt hlt
  have hD : (D.card : ℝ) ≤ 2 / ε := by
    have hprod : ∏ q ∈ D, (q : ℝ) ≤ n := by
      have hdvd : ∏ q ∈ D, q ∣ n :=
        (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd n)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hdvd
    have hpow : (x ^ ε) ^ D.card ≤ ∏ q ∈ D, (q : ℝ) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq =>
        (Finset.mem_filter.1 hq).2.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at hpow
    have h2 : x ^ (ε * D.card) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      linarith
    rw [Real.rpow_le_rpow_left_iff hx] at h2
    rw [le_div_iff₀ hε]
    linarith
  calc |slotCount x u v B n|
      ≤ ∑ Q ∈ (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n), |B (Fin.init Q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n), (1 : ℝ) :=
        Finset.sum_le_sum fun Q _ => hB _
    _ ≤ ((Fintype.piFinset fun _ : Fin (k + 1) => D).card : ℝ) := by
        rw [Finset.sum_const, nsmul_one]
        exact_mod_cast Finset.card_le_card hsub
    _ = (D.card : ℝ) ^ (k + 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast
        rfl
    _ ≤ (2 / ε + 1) ^ (k + 1) := by gcongr; linarith
    _ ≤ (2 / ε + 1) ^ 3 :=
        pow_le_pow_right₀ (by linarith [show 0 < 2 / ε by positivity]) (by omega)
lemma abs_slotMean_le {x: ℝ} (hx: 1 < x) {k: ℕ} {u v: Fin (k + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∑ i, v i ≤ 1) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, |B Q| ≤ 1) :
    |slotMean x u v B| ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) := by
  have hsub : slotTuples x u v ⊆ Fintype.piFinset fun _ => primesIoc 1 x := by
    intro Q hQ
    rw [slotTuples, Finset.mem_filter, Fintype.mem_piFinset] at hQ
    rw [Fintype.mem_piFinset]
    have hle : ∀ i, (Q i : ℝ) ≤ x ^ v i ∧ x ^ u i < Q i := fun i => by
      obtain ⟨hQi, -, hlt⟩ := Finset.mem_filter.1 (hQ.1 i)
      exact ⟨(Nat.le_floor_iff (by positivity)).1 (Finset.mem_Iic.1 hQi), hlt⟩
    have hv₀ : ∀ i, 0 ≤ v i := fun i => by
      by_contra h
      have := Real.rpow_le_rpow_of_exponent_le hx.le ((not_le.1 h).le.trans (hu i))
      linarith [hle i]
    intro i
    obtain ⟨hQi, hp, -⟩ := Finset.mem_filter.1 (hQ.1 i)
    refine mem_primesIoc_one.2 ⟨hp, (hle i).1.trans ?_⟩
    calc x ^ v i ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le
          ((Finset.single_le_sum (fun j _ => hv₀ j) (Finset.mem_univ i)).trans hv)
      _ = x := Real.rpow_one x
  have hpos : ∀ Q ∈ Fintype.piFinset (fun _ : Fin (k + 1) => primesIoc 1 x),
      0 < ∏ i, (Q i : ℝ) := fun Q hQ => Finset.prod_pos fun i _ => by
    exact_mod_cast (mem_primesIoc.1 (Fintype.mem_piFinset.1 hQ i)).1.pos
  calc |slotMean x u v B|
      ≤ ∑ Q ∈ slotTuples x u v, |B (Fin.init Q) / ∏ i, (Q i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        have := hpos Q (hsub hQ)
        rw [abs_div, abs_of_pos this]
        exact div_le_div_of_nonneg_right (hB _) this.le
    _ ≤ ∑ Q ∈ Fintype.piFinset (fun _ : Fin (k + 1) => primesIoc 1 x),
          1 / ∏ i, (Q i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q hQ _ => (one_div_pos.2 (hpos Q hQ)).le
    _ = (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) := by
        rw [← Fin.prod_const, Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [one_div, ← Finset.prod_inv_distrib]
        simp only [one_div]
lemma exists_sum_primesIoc_one_inv_le: ∃ E: ℝ, ∀ x: ℝ, 2 ≤ x →
    ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ logLog x + E := by
  obtain ⟨E, -, hE⟩ := mertens_second
  refine ⟨1 / 2 - Real.log (Real.log 2) + E / Real.log 2, fun x hx => ?_⟩
  have h2 : primesIoc 1 2 = {2} := by
    ext p
    rw [mem_primesIoc, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, -, h⟩
      have : p ≤ 2 := by exact_mod_cast h
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h := (abs_le.1 (hE 2 x le_rfl hx)).2
  rw [Real.log_div hlogx.ne' hlog2.ne'] at h
  rw [← sum_primesIoc_add _ (by norm_num : (1 : ℝ) ≤ 2) hx, h2, Finset.sum_singleton, logLog]
  push_cast
  linarith
lemma tendsto_logLog_atTop: Tendsto logLog atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
set_option maxRecDepth 4096 in
lemma eventually_abs_slotCount_sub_slotMean_le: ∀ᶠ x: ℝ in atTop,
    ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ),
      AdmissibleSlots 1 x u v → (∀ Q, |B Q| ≤ 1) → ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ x ^ 2 →
        |slotCount x u v B n - slotMean x u v B| ≤ 35 * logLog x ^ 60 := by
  obtain ⟨E, hE⟩ := exists_sum_primesIoc_one_inv_le
  filter_upwards [tendsto_logLog_atTop.eventually_ge_atTop (max 1 E), eventually_ge_atTop 2]
    with x hT hx k hk u v B ⟨hu, hv⟩ hB n hn₀ hn
  have hT₁ : 1 ≤ logLog x := (le_max_left _ _).trans hT
  have hTE : E ≤ logLog x := (le_max_right _ _).trans hT
  have hT20 : 1 ≤ logLog x ^ 20 := one_le_pow₀ hT₁
  have hε : 0 < 1 / logLog x ^ 20 := by positivity
  have h₁ := abs_slotCount_le (v := v) (by linarith) hε hk hu hB hn₀ hn
  have h₁' : (2 / (1 / logLog x ^ 20) + 1) ^ 3 ≤ 27 * logLog x ^ 60 := by
    rw [div_div_eq_mul_div, div_one]
    calc (2 * logLog x ^ 20 + 1) ^ 3 ≤ (3 * logLog x ^ 20) ^ 3 := by gcongr; linarith
      _ = 27 * logLog x ^ 60 := by ring
  have hv₁ : ∑ i, v i ≤ 1 := by linarith
  have h₂ := abs_slotMean_le (x := x) (by linarith) (fun i => hε.le.trans (hu i)) hv₁ hB
  have hH₀ : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h₂' : (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ 8 * logLog x ^ 60 := by
    calc (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (2 * logLog x) ^ (k + 1) := by
          gcongr
          linarith [hE x hx]
      _ ≤ (2 * logLog x) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
      _ = 8 * logLog x ^ 3 := by ring
      _ ≤ 8 * logLog x ^ 60 := by gcongr; norm_num
  calc |slotCount x u v B n - slotMean x u v B|
      ≤ |slotCount x u v B n| + |slotMean x u v B| := abs_sub _ _
    _ ≤ 27 * logLog x ^ 60 + 8 * logLog x ^ 60 := add_le_add (h₁.trans h₁') (h₂.trans h₂')
    _ = 35 * logLog x ^ 60 := by ring
lemma eventually_logLog_pow_le_rpow (n: ℕ) {c: ℝ} (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ n ≤ x ^ c := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (n : ℝ) hc).bound one_pos,
    tendsto_logLog_atTop.eventually_ge_atTop 0, eventually_ge_atTop 1] with x hx hT hx₁
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx₁
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul] at hx
  exact (pow_le_pow_left₀ hT (Real.log_le_self hL) n).trans hx
lemma abs_upperCutoff_sub_indicator_le {x W: ℝ} (hW: 4 ≤ W) (hWx: W ≤ x) {p: ℕ}
    (hp : p.Prime) :
    |upperCutoff W (((p : ℝ) - 1) / x) - if p ∈ dyadicPrimes x then 1 else 0| ≤
      (if p ∈ primesIoc (x - 2 * x / W) x then 1 else 0) +
        if p ∈ primesIoc (2 * x) (2 * x + 2 * x / W) then 1 else 0 := by
  have hW0 : 0 < W := by linarith
  have hx0 : 0 < x := by linarith
  have hxW : 1 ≤ x / W := (one_le_div hW0).2 hWx
  have hS : 0 ≤ (if p ∈ primesIoc (x - 2 * x / W) x then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hS' : 0 ≤ (if p ∈ primesIoc (2 * x) (2 * x + 2 * x / W) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hd : p ∈ dyadicPrimes x
  ·
    obtain ⟨-, hlt, hle⟩ := mem_primesIoc.1 ((dyadicPrimes_eq_primesIoc x) ▸ hd)
    rw [ite_eq_left hd, upperCutoff_eq_one hW0, sub_self, abs_zero]
    · positivity
    · rw [le_div_iff₀ hx0]
      have : (1 - 1 / W) * x = x - x / W := by ring
      linarith
    · rw [div_le_iff₀ hx0]
      linarith
  rw [ite_eq_right hd, sub_zero, abs_of_nonneg (upperCutoff_mem_Icc hW0 _).1]
  by_cases h0 : upperCutoff W (((p : ℝ) - 1) / x) = 0
  · rw [h0]
    positivity
  obtain ⟨h₁, h₂⟩ := mem_Ioo_of_upperCutoff_ne_zero hW0 h0
  rw [lt_div_iff₀ hx0] at h₁
  rw [div_lt_iff₀ hx0] at h₂
  have h₁' : (1 - 2 / W) * x = x - 2 * x / W := by ring
  have h₂' : (2 + 1 / W) * x = 2 * x + x / W := by ring
  have hle := (upperCutoff_mem_Icc hW0 (((p : ℝ) - 1) / x)).2
  rw [dyadicPrimes_eq_primesIoc, mem_primesIoc] at hd
  rcases le_or_gt (p : ℝ) x with hpx | hpx
  ·
    rw [ite_eq_left (mem_primesIoc.2 ⟨hp, by linarith, hpx⟩)]
    linarith
  ·
    have h2x : 2 * x < p := by
      by_contra h
      exact hd ⟨hp, hpx, not_lt.1 h⟩
    have h2W : 2 * x / W = 2 * (x / W) := by ring
    rw [ite_eq_left (mem_primesIoc.2 ⟨hp, h2x, by linarith⟩)]
    linarith
lemma sum_indicator_le_card (A S: Finset ℕ) :
    ∑ p ∈ A, (if p ∈ S then (1 : ℝ) else 0) ≤ S.card := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card fun p hp => (Finset.mem_filter.1 hp).2
end Unsmooth
open Unsmooth
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem rectangleInput_of_oneSidedTypeII_of_twoSidedCorrelation (h₁: OneSidedTypeII)
    (h₂ : TwoSidedCorrelation) : RectangleInput := by
  obtain ⟨C₀, hC₀⟩ := eventually_smooth_rectangle h₁ h₂ 1 3 400
    (fun r => 2 * transitionBound r) one_pos (by norm_num)
  obtain ⟨c, hc, C, hC, hπ⟩ := exists_card_primesIoc_le
  refine ⟨1, one_pos, 4 * (C₀ + 140 * (2 + C)), ?_⟩
  filter_upwards [hC₀, eventually_abs_slotCount_sub_slotMean_le, eventually_card_dyadicPrimes_ge,
    tendsto_logLog_atTop.eventually_ge_atTop 4, eventually_logLog_pow_le_rpow 400 one_pos,
    eventually_logLog_pow_le_rpow 360 hc, eventually_ge_atTop 4]
    with x hsmooth hslot hdyad hT hWx hsave hx k hk u v hu hv B hB
  have hadm : AdmissibleSlots 1 x u v := ⟨hu, hv⟩
  set T := logLog x with hTdef
  set L := Real.log x with hLdef
  set W := T ^ 400 with hWdef
  set A := primesIcc 2 (3 * x + 1)
  set g : ℕ → ℝ := fun p => slotCount x u v B (p - 1) - slotMean x u v B with hg
  set τ := (T ^ 300)⁻¹ with hτ
  rw [Real.rpow_one] at hWx
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hT0 : 0 < T := by linarith
  have hW : 4 ≤ W := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hτ0 : 0 < τ := by positivity
  have hΦ : |∑ p ∈ A, upperCutoff W (((p : ℝ) - 1) / x) * g p| ≤ x / L * (C₀ * τ) := by
    have h := hsmooth k hk u v B (upperCutoff W) hadm hB (isCutoff_upperCutoff (by linarith))
    rw [Real.rpow_neg hT0.le, Real.rpow_ofNat] at h
    calc _ = x / L * (L / x * |∑ p ∈ A, upperCutoff W (((p : ℝ) - 1) / x) * g p|) := by
          field_simp
      _ ≤ x / L * (C₀ * τ) := by gcongr
  have hg₀ : ∀ p ∈ A, |g p| ≤ 35 * T ^ 60 := by
    intro p hp
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.1 hp
    have hp3 : (p : ℝ) ≤ 3 * x + 1 :=
      (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hpI).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = p - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    refine hslot k hk u v B hadm hB (p - 1) (by have := hp.two_le; omega) ?_
    rw [hp1]
    nlinarith
  have hstrip : |∑ p ∈ A, (upperCutoff W (((p : ℝ) - 1) / x) -
      if p ∈ dyadicPrimes x then 1 else 0) * g p| ≤
      35 * T ^ 60 * ((primesIoc (x - 2 * x / W) x).card +
        (primesIoc (2 * x) (2 * x + 2 * x / W)).card) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ A, |(upperCutoff W (((p : ℝ) - 1) / x) -
          if p ∈ dyadicPrimes x then 1 else 0) * g p|
        ≤ ∑ p ∈ A, ((if p ∈ primesIoc (x - 2 * x / W) x then 1 else 0) +
            (if p ∈ primesIoc (2 * x) (2 * x + 2 * x / W) then 1 else 0)) *
              (35 * T ^ 60) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_upperCutoff_sub_indicator_le hW hWx (Finset.mem_filter.1 hp).2)
            (hg₀ p hp) (abs_nonneg _) (by split_ifs <;> norm_num)
      _ = 35 * T ^ 60 * (∑ p ∈ A, (if p ∈ primesIoc (x - 2 * x / W) x then (1 : ℝ) else 0) +
            ∑ p ∈ A, if p ∈ primesIoc (2 * x) (2 * x + 2 * x / W) then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := by
          gcongr
          · exact sum_indicator_le_card _ _
          · exact sum_indicator_le_card _ _
  have h2xW : 2 * x / W ≤ x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2xW₀ : 0 ≤ 2 * x / W := by positivity
  have hS₁ := hπ x hx (x - 2 * x / W) x (by linarith) (by linarith) (by linarith)
  have hS₂ := hπ x hx (2 * x) (2 * x + 2 * x / W) (by linarith) (by linarith) (by linarith)
  have hA : T ^ 60 * (2 * x / W) ≤ 2 * x * τ := by
    have : T ^ 60 * (2 * x / W) = 2 * x * (T ^ 340)⁻¹ := by
      rw [hWdef]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))) (by positivity)
  have hB' : T ^ 60 * (C * x ^ (1 - c)) ≤ C * x * τ := by
    have hpow : x ^ c * x ^ (1 - c) = x := by
      rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
    have h360 : T ^ 360 * x ^ (1 - c) ≤ x :=
      (mul_le_mul_of_nonneg_right hsave (by positivity)).trans_eq hpow
    have : T ^ 60 * (C * x ^ (1 - c)) = C * (T ^ 360 * x ^ (1 - c)) * τ := by
      rw [hτ]
      field_simp
    rw [this]
    gcongr
  have hstrip' : 35 * T ^ 60 * ((primesIoc (x - 2 * x / W) x).card +
      (primesIoc (2 * x) (2 * x + 2 * x / W)).card) ≤ x / L * (140 * (2 + C) * τ) := by
    have h := add_le_add hS₁ hS₂
    rw [show x - (x - 2 * x / W) = 2 * x / W by ring,
      show 2 * x + 2 * x / W - 2 * x = 2 * x / W by ring] at h
    calc 35 * T ^ 60 * ((primesIoc (x - 2 * x / W) x).card +
          (primesIoc (2 * x) (2 * x + 2 * x / W)).card)
        ≤ 35 * T ^ 60 * (2 / L * (2 * x / W + C * x ^ (1 - c)) +
            2 / L * (2 * x / W + C * x ^ (1 - c))) := by gcongr
      _ = 140 / L * (T ^ 60 * (2 * x / W) + T ^ 60 * (C * x ^ (1 - c))) := by ring
      _ ≤ 140 / L * (2 * x * τ + C * x * τ) := by gcongr
      _ = x / L * (140 * (2 + C) * τ) := by ring
  have hsub : dyadicPrimes x ⊆ A := by
    intro p hp
    obtain ⟨hp, hlt, hle⟩ := mem_primesIoc.1 ((dyadicPrimes_eq_primesIoc x) ▸ hp)
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, Nat.le_floor (by linarith)⟩, hp⟩
    rw [Nat.ceil_le]
    exact_mod_cast hp.two_le
  have hsplit : ∑ p ∈ dyadicPrimes x, g p =
      ∑ p ∈ A, upperCutoff W (((p : ℝ) - 1) / x) * g p -
        ∑ p ∈ A, (upperCutoff W (((p : ℝ) - 1) / x) -
          if p ∈ dyadicPrimes x then 1 else 0) * g p := by
    rw [← Finset.sum_sub_distrib]
    simp only [sub_mul, sub_sub_cancel, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  have hbound : |∑ p ∈ dyadicPrimes x, g p| ≤ x / L * ((C₀ + 140 * (2 + C)) * τ) := by
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    calc _ ≤ x / L * (C₀ * τ) + x / L * (140 * (2 + C) * τ) := add_le_add hΦ (hstrip.trans hstrip')
      _ = _ := by ring
  have hN : 0 < ((dyadicPrimes x).card : ℝ) := lt_of_lt_of_le (by positivity) hdyad
  have heq : (∑ p ∈ dyadicPrimes x, slotCount x u v B (p - 1)) / (dyadicPrimes x).card -
      slotMean x u v B = (∑ p ∈ dyadicPrimes x, g p) / (dyadicPrimes x).card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  change |(∑ p ∈ dyadicPrimes x, slotCount x u v B (p - 1)) / (dyadicPrimes x).card -
    slotMean x u v B| ≤ _
  rw [heq, abs_div, Nat.abs_cast]
  have hK : 0 ≤ x / L * ((C₀ + 140 * (2 + C)) * τ) := (abs_nonneg _).trans hbound
  calc |∑ p ∈ dyadicPrimes x, g p| / (dyadicPrimes x).card
      ≤ x / L * ((C₀ + 140 * (2 + C)) * τ) / (dyadicPrimes x).card := by gcongr
    _ ≤ x / L * ((C₀ + 140 * (2 + C)) * τ) / (x / (4 * L)) :=
        div_le_div_of_nonneg_left hK (by positivity) hdyad
    _ = 4 * (C₀ + 140 * (2 + C)) / T ^ 300 := by
        rw [hτ]
        field_simp
end Erdos408
end

section
namespace Erdos408
open Filter Real MeasureTheory
private lemma harmonicF_monotone: Monotone harmonicF := fun a b hab => by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab))
private lemma exists_harmonicF_le :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : ℝ, 1 ≤ x → harmonicF x ≤ (log x + E) / log 2 := by
  obtain ⟨E, hE, hM⟩ := mertens_first
  refine ⟨E, hE, fun x hx => ?_⟩
  have h := (abs_le.1 (hM 1 x le_rfl hx)).2
  rw [div_one] at h
  calc harmonicF x ≤ ∑ q ∈ primesIoc 1 x, log q / q / log 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [div_right_comm]
        gcongr
        exact F_le_log_div_log_two (Finset.mem_filter.1 hq).2.ne_zero
    _ = (∑ q ∈ primesIoc 1 x, log q / q) / log 2 := (Finset.sum_div ..).symm
    _ ≤ (log x + E) / log 2 := by gcongr; linarith
private lemma harmonicFPair_eq_sum_harmonicF (x: ℝ) :
    harmonicFPair x = ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * harmonicF (x / q) -
      ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q *
        if q ∈ primesIoc 1 (x / q) then (F q : ℝ) / q else 0 := by
  rw [harmonicFPair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_sub, Finset.filter_ne', harmonicF]
  simp_rw [mul_div_mul_comm _ _ (q : ℝ), ← Finset.mul_sum]
  congr 1
  split_ifs with h
  · exact Finset.sum_erase_eq_sub h
  · rw [Finset.erase_eq_of_notMem h, sub_zero]
private lemma intervalIntegrable_div_of_monotone {u: ℝ → ℝ} (hu: Monotone u) {a b: ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun t => u t / t) volume a b := by
  simp_rw [div_eq_mul_inv]
  refine hu.intervalIntegrable.mul_continuousOn (continuousOn_inv₀.mono fun t ht => ?_)
  exact (lt_of_lt_of_le (lt_min ha hb) ht.1).ne'
private lemma monotone_step (q: ℝ): Monotone fun t: ℝ => if q ≤ t then (1: ℝ) else 0 :=
  fun s t hst => by
    dsimp only
    split_ifs with h1 h2 h2 <;> first | exact absurd (h1.trans hst) h2 | norm_num
private lemma integral_step_div {q x: ℝ} (hq: 1 ≤ q) (hqx: q ≤ x) :
    ∫ t in (1 : ℝ)..x, (if q ≤ t then (1 : ℝ) else 0) / t = log (x / q) := by
  have hq0 : 0 < q := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_of_monotone (monotone_step q) one_pos hq0)
    (intervalIntegrable_div_of_monotone (monotone_step q) hq0 (by linarith)),
    ← integral_one_div_of_pos hq0 (by linarith : 0 < x)]
  have h1 : ∫ t in (1 : ℝ)..q, (if q ≤ t then (1 : ℝ) else 0) / t = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := q) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton q)] with t ht ht'
    rw [Set.uIoc_of_le hq] at ht'
    simp [not_le.2 (lt_of_le_of_ne ht'.2 ht)]
  rw [h1, zero_add]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hqx] at ht
  simp [ht.1]
private lemma integral_harmonicF_div {x: ℝ} (hx: 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, harmonicF t / t =
      ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * log (x / q) := by
  have hstep : ∀ t ∈ Set.uIcc 1 x, harmonicF t / t = ∑ q ∈ primesIoc 1 x,
      (F q : ℝ) / q * ((if (q : ℝ) ≤ t then (1 : ℝ) else 0) / t) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have hP : primesIoc 1 t = (primesIoc 1 x).filter fun q : ℕ => (q : ℝ) ≤ t := by
      ext q
      rw [Finset.mem_filter, mem_primesIoc_one, mem_primesIoc_one]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [harmonicF, hP, Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [intervalIntegral.integral_congr hstep, intervalIntegral.integral_finsetSum
    (f := fun q t => (F q : ℝ) / q * ((if (q : ℝ) ≤ t then (1 : ℝ) else 0) / t))
    fun q _ => (intervalIntegrable_div_of_monotone (monotone_step q) one_pos
      (by linarith)).const_mul _]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [mem_primesIoc_one] at hq
  rw [intervalIntegral.integral_const_mul,
    integral_step_div (by exact_mod_cast hq.1.one_lt.le) hq.2]
private lemma intervalIntegrable_log_div {x: ℝ} (hx: 1 ≤ x) :
    IntervalIntegrable (fun t => log t / t) volume 1 x := by
  have hpos : ∀ t ∈ Set.uIcc 1 x, t ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  exact ((continuousOn_log.mono hpos).div continuousOn_id hpos).intervalIntegrable
private lemma integral_log_div {x: ℝ} (hx: 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, log t / t = log x ^ 2 / 2 := by
  have hpos : ∀ t ∈ Set.uIcc 1 x, 0 < t := fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log t ^ 2 / 2)]
  · simp
  · intro t ht
    convert ((hasDerivAt_log (hpos t ht).ne').pow 2).div_const 2 using 1
    simp only [Nat.cast_ofNat]
    ring
  · exact intervalIntegrable_log_div hx
private lemma eventually_log_pow_le_sqrt: ∀ᶠ L: ℝ in atTop, log L ^ 5 ≤ √L := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    one_pos, eventually_ge_atTop 1] with L hL hL1
  rwa [one_mul, norm_of_nonneg (rpow_nonneg (log_nonneg hL1) _),
    norm_of_nonneg (by positivity), ← sqrt_eq_rpow, rpow_ofNat] at hL
private lemma abs_harmonicFPair_sub_le {α M x: ℝ} (hx: 1 ≤ x)
    (hErr : ∀ t : ℝ, 1 ≤ t → t ≤ x → |harmonicF t - α * log t| ≤ M) :
    |harmonicFPair x - α ^ 2 / 2 * log x ^ 2| ≤
      |α| * (M * log x) + M * harmonicF x + harmonicF x / log 2 := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hI : |∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * log (x / q) - α * (log x ^ 2 / 2)| ≤
      M * log x := by
    have hMint : ∫ t in (1 : ℝ)..x, M / t = M * log x := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
        integral_inv_of_pos one_pos hx0, inv_one, mul_one]
    rw [← integral_harmonicF_div hx, ← integral_log_div hx,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (intervalIntegrable_div_of_monotone harmonicF_monotone one_pos hx0)
        ((intervalIntegrable_log_div hx).const_mul α), ← hMint, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx
      (Eventually.of_forall fun t ht => ?_)
      (intervalIntegrable_div_of_monotone (u := fun _ => M) monotone_const one_pos hx0)
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show harmonicF t / t - α * (log t / t) = (harmonicF t - α * log t) / t by ring,
      norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos ht0]
    exact div_le_div_of_nonneg_right (hErr t ht.1.le ht.2) ht0.le
  have hS : |∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * (harmonicF (x / q) - α * log (x / q))| ≤
      M * harmonicF x := by
    rw [harmonicF, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [mem_primesIoc_one] at hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1.one_lt.le
    rw [abs_mul, abs_of_nonneg (by positivity), mul_comm M]
    gcongr
    exact hErr _ ((one_le_div (by linarith)).2 hq.2) (div_le_self hx0.le hq1)
  have hdiag : ∀ q ∈ primesIoc 1 x,
      0 ≤ (F q : ℝ) / q * (if q ∈ primesIoc 1 (x / q) then (F q : ℝ) / q else 0) ∧
      (F q : ℝ) / q * (if q ∈ primesIoc 1 (x / q) then (F q : ℝ) / q else 0) ≤
        (F q : ℝ) / q / log 2 := by
    intro q hq
    have hqp := (Finset.mem_filter.1 hq).2
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hFq : (F q : ℝ) / q ≤ 1 / log 2 :=
      calc (F q : ℝ) / q ≤ q / log 2 / q := by
            gcongr
            exact (F_le_log_div_log_two hqp.ne_zero).trans
              (by gcongr; exact log_le_self hq0.le)
        _ = 1 / log 2 := by field_simp
    split_ifs
    · exact ⟨by positivity, by rw [div_eq_mul_one_div ((F q : ℝ) / q)]; gcongr⟩
    · simp only [mul_zero, le_refl, true_and]
      positivity
  have hD0 := Finset.sum_nonneg fun q hq => (hdiag q hq).1
  have hD1 : _ ≤ harmonicF x / log 2 :=
    (Finset.sum_le_sum fun q hq => (hdiag q hq).2).trans_eq (Finset.sum_div ..).symm
  have hsplit : ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * harmonicF (x / q) =
      α * ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * log (x / q) +
        ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * (harmonicF (x / q) - α * log (x / q)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [harmonicFPair_eq_sum_harmonicF, hsplit]
  set I := ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * log (x / q)
  set S := ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q * (harmonicF (x / q) - α * log (x / q))
  set Δ := ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q *
    if q ∈ primesIoc 1 (x / q) then (F q : ℝ) / q else 0
  have hαI := (abs_mul α _).trans_le (mul_le_mul_of_nonneg_left hI (abs_nonneg α))
  rw [show α * I + S - Δ - α ^ 2 / 2 * log x ^ 2 =
      α * (I - α * (log x ^ 2 / 2)) + S - Δ by ring, abs_le]
  constructor <;> linarith [abs_le.1 hαI, abs_le.1 hS]
theorem cross_term {α K: ℝ}
    (h : ∀ᶠ x : ℝ in Filter.atTop,
      |harmonicF x - α * Real.log x| ≤ K * Real.log x / Real.log (Real.log x) ^ 5) :
    ∃ K' : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
      |harmonicFPair x - α ^ 2 / 2 * Real.log x ^ 2| ≤
        K' * Real.log x ^ 2 / Real.log (Real.log x) ^ 5 := by
  obtain ⟨E, hE, hB⟩ := exists_harmonicF_le
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 h
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  set c₁ := |α| + 1 / log 2
  set c₂ := E / log 2
  set C := c₁ + c₂ + 32 * |K| with hC
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hglob : ∀ t : ℝ, 1 ≤ t → |harmonicF t - α * log t| ≤ c₁ * log t + c₂ := by
    intro t ht
    have hBt := hB t ht
    have hB0 : 0 ≤ harmonicF t := Finset.sum_nonneg fun _ _ => by positivity
    have hlt := log_nonneg ht
    calc |harmonicF t - α * log t| ≤ |harmonicF t| + |α * log t| := abs_sub _ _
      _ = harmonicF t + |α| * log t := by rw [abs_of_nonneg hB0, abs_mul, abs_of_nonneg hlt]
      _ ≤ (log t + E) / log 2 + |α| * log t := by linarith
      _ = c₁ * log t + c₂ := by ring
  have hL : ∀ᶠ L : ℝ in atTop, 1 < √L ∧ y₀ ≤ exp √L ∧ log L ^ 5 ≤ √L ∧ E ≤ L := by
    filter_upwards [eventually_gt_atTop 1,
      (tendsto_exp_atTop.comp tendsto_sqrt_atTop).eventually (eventually_ge_atTop y₀),
      eventually_log_pow_le_sqrt, eventually_ge_atTop E] with L h1 hy hT hEL
    exact ⟨(lt_sqrt zero_le_one).2 (by linarith), hy, hT, hEL⟩
  refine ⟨(|α| + 2 / log 2) * C + 2 / log 2 ^ 2, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually hL, eventually_ge_atTop 1]
    with x ⟨hs1, hy, hT, hEL⟩ hx
  set L := log x
  set T := log L
  have hL1 : 1 < L := by simpa using (lt_sqrt zero_le_one).1 hs1
  have hsL : √L * √L = L := mul_self_sqrt (by linarith)
  have hT2 : log √L = T / 2 := log_sqrt (by linarith)
  have hT0 : 0 < T := by linarith [log_pos hs1]
  set M := c₁ * √L + c₂ + 32 * |K| * L / T ^ 5 with hM
  have hM0 : 0 ≤ M := add_nonneg (add_nonneg (mul_nonneg hc₁ (sqrt_nonneg L)) hc₂) (by positivity)
  have hErr : ∀ t : ℝ, 1 ≤ t → t ≤ x → |harmonicF t - α * log t| ≤ M := by
    intro t ht1 htx
    have hlx : log t ≤ L := log_le_log (by linarith) htx
    have hK0 : 0 ≤ 32 * |K| * L / T ^ 5 := by positivity
    rcases le_or_gt t (exp √L) with hte | hte
    · have : log t ≤ √L := by simpa using log_le_log (by linarith) hte
      have := hglob t ht1
      nlinarith
    · have hlt : √L < log t := by simpa using log_lt_log (exp_pos _) hte
      have hTt : T / 2 ≤ log (log t) := hT2 ▸ log_le_log (by linarith) hlt.le
      calc |harmonicF t - α * log t| ≤ K * log t / log (log t) ^ 5 := hy₀ t (hy.trans hte.le)
        _ ≤ |K| * L / (T / 2) ^ 5 := by
          rw [mul_div_assoc, mul_div_assoc]
          refine (mul_le_mul_of_nonneg_right (le_abs_self K)
            (div_nonneg (by linarith) (pow_nonneg (by linarith) 5))).trans ?_
          gcongr
        _ = 32 * |K| * L / T ^ 5 := by ring
        _ ≤ M := by linarith [mul_nonneg hc₁ (sqrt_nonneg L)]
  have hBx : harmonicF x ≤ 2 / log 2 * L :=
    calc harmonicF x ≤ (L + E) / log 2 := hB x hx
      _ ≤ (L + L) / log 2 := by gcongr
      _ = 2 / log 2 * L := by ring
  have hsu : √L ≤ L / T ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    calc √L * T ^ 5 ≤ √L * √L := mul_le_mul_of_nonneg_left hT (sqrt_nonneg L)
      _ = L := hsL
  have hu : L * √L ≤ L ^ 2 / T ^ 5 := by
    rw [sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsu (by linarith)
  have hLu : L ≤ L ^ 2 / T ^ 5 := (le_mul_of_one_le_right (by linarith) hs1.le).trans hu
  have hML : M * L ≤ C * (L ^ 2 / T ^ 5) :=
    calc M * L = c₁ * (L * √L) + c₂ * L + 32 * |K| * (L ^ 2 / T ^ 5) := by rw [hM]; ring
      _ ≤ c₁ * (L ^ 2 / T ^ 5) + c₂ * (L ^ 2 / T ^ 5) + 32 * |K| * (L ^ 2 / T ^ 5) := by
        gcongr
      _ = C * (L ^ 2 / T ^ 5) := by rw [hC]; ring
  calc |harmonicFPair x - α ^ 2 / 2 * L ^ 2|
      ≤ |α| * (M * L) + M * harmonicF x + harmonicF x / log 2 :=
        abs_harmonicFPair_sub_le hx hErr
    _ ≤ |α| * (M * L) + M * (2 / log 2 * L) + 2 / log 2 * L / log 2 := by gcongr
    _ = (|α| + 2 / log 2) * (M * L) + 2 / log 2 ^ 2 * L := by ring
    _ ≤ (|α| + 2 / log 2) * (C * (L ^ 2 / T ^ 5)) + 2 / log 2 ^ 2 * (L ^ 2 / T ^ 5) := by
      gcongr
    _ = ((|α| + 2 / log 2) * C + 2 / log 2 ^ 2) * L ^ 2 / T ^ 5 := by ring
end Erdos408
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
