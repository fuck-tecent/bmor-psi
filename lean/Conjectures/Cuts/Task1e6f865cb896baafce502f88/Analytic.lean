import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FourPole
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.Parameters

noncomputable section
namespace CompositeAP.FourPole2

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole

def slabs2 : ℕ → List (ℕ × ℕ)
  | 15 => [(9000000000000, 10209000000000),
      (10209000000000, 25102000000000),
      (25102000000000, 110000000000000)]
  | 21 => [(9000000000000, 10206000000000),
      (10206000000000, 25027000000000),
      (25027000000000, 110000000000000)]
  | 33 => [(9000000000000, 9739000000000),
      (9739000000000, 17056000000000),
      (17056000000000, 110000000000000)]
  | 35 => [(9000000000000, 11786000000000),
      (11786000000000, 82420000000000),
      (82420000000000, 110000000000000)]
  | 39 => [(9000000000000, 9554000000000),
      (9554000000000, 14590000000000),
      (14590000000000, 110000000000000)]
  | 45 => [(9000000000000, 11062000000000),
      (11062000000000, 48560000000000),
      (48560000000000, 110000000000000)]
  | 51 => [(9000000000000, 9304000000000),
      (9304000000000, 11766000000000),
      (11766000000000, 64525000000000),
      (64525000000000, 110000000000000)]
  | _ => []

theorem slabs2_checked :
    ∀ q ∈ [15, 21, 33, 35, 39, 45, 51], ∀ s ∈ slabs2 q,
      9000000000000 ≤ s.1 ∧ checkSlabD s.1 s.2 q = true := by decide +kernel

theorem slabs2_cover {q n : ℕ} (hq : CompositeAP.Good q)
    (h : CompositeAP.threshold q ≤ n) (hh : n ≤ 110000000000000) :
    ∃ s ∈ slabs2 q, s.1 ≤ n ∧ n ≤ s.2 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 10209000000000
    · exact ⟨(9000000000000, 10209000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 25102000000000
    · exact ⟨(10209000000000, 25102000000000), by decide, by omega, by omega⟩
    exact ⟨(25102000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 10206000000000
    · exact ⟨(9000000000000, 10206000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 25027000000000
    · exact ⟨(10206000000000, 25027000000000), by decide, by omega, by omega⟩
    exact ⟨(25027000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 9739000000000
    · exact ⟨(9000000000000, 9739000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 17056000000000
    · exact ⟨(9739000000000, 17056000000000), by decide, by omega, by omega⟩
    exact ⟨(17056000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 11786000000000
    · exact ⟨(9000000000000, 11786000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 82420000000000
    · exact ⟨(11786000000000, 82420000000000), by decide, by omega, by omega⟩
    exact ⟨(82420000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 9554000000000
    · exact ⟨(9000000000000, 9554000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 14590000000000
    · exact ⟨(9554000000000, 14590000000000), by decide, by omega, by omega⟩
    exact ⟨(14590000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 11062000000000
    · exact ⟨(9000000000000, 11062000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 48560000000000
    · exact ⟨(11062000000000, 48560000000000), by decide, by omega, by omega⟩
    exact ⟨(48560000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9000000000000 ≤ n at h
    by_cases u0 : n ≤ 9304000000000
    · exact ⟨(9000000000000, 9304000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 11766000000000
    · exact ⟨(9304000000000, 11766000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 64525000000000
    · exact ⟨(11766000000000, 64525000000000), by decide, by omega, by omega⟩
    exact ⟨(64525000000000, 110000000000000), by decide, by omega, by omega⟩

private lemma phiPrimComp_divisor_sum :
    ∀ m ∈ Finset.Icc 1 100, ∑ f ∈ m.divisors, phiPrimComp f = (m.totient : ℤ) := by decide +kernel

private lemma phiPrimComp_eq : ∀ f : ℕ, 1 ≤ f → f ≤ 100 → phiPrimComp f = phiPrimInt f := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm100
    have : NeZero m := ⟨by omega⟩
    have h1 : ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) :=
      phiPrimComp_divisor_sum m (Finset.mem_Icc.mpr ⟨hm1, hm100⟩)
    have h2 : ∑ g ∈ m.divisors, phiPrimInt g = (m.totient : ℤ) := (sum_log_conductor_eq (d := m)).2
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 := (Finset.add_sum_erase m.divisors phiPrimComp hm_mem).symm
    have hsplit2 := (Finset.add_sum_erase m.divisors phiPrimInt hm_mem).symm
    have herase : ∑ g ∈ m.divisors.erase m, phiPrimComp g = ∑ g ∈ m.divisors.erase m, phiPrimInt g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_ne : g ≠ m := (Finset.mem_erase.mp hg).1
      have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_le : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd
      exact ih g (by omega) (by omega) (by omega)
    linarith only [h1, h2, hsplit1, hsplit2, herase]

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma avgQ_primeAvg_le {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd99 : d ≤ 99)
    (hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) :
    (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / (d.totient : ℝ) ≤ (avgQHi1e6 d : ℝ) / 10 ^ 6 ∧
    primePoleSum d / (d.totient : ℝ) ≤ (primeAvgHi1e6 d : ℝ) / 10 ^ 6 := by
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  constructor
  · have hsum_le : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) ≤
        ((∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) : ℤ) : ℝ) / 1000000 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun f hf => ?_
      have hf1 : 1 ≤ f := Nat.pos_of_mem_divisors hf
      have hf100 : f ≤ 100 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hf)).trans (by omega)
      rw [(phiPrimComp_eq f hf1 hf100).symm]
      obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi hf1
      split_ifs with hnn
      · push_cast
        have hnnR : (0 : ℝ) ≤ (phiPrimComp f : ℝ) := by exact_mod_cast hnn
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhi hnnR
      · push_cast
        have hnpR : (phiPrimComp f : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnn)
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hlo hnpR
    set numZ : ℤ := ∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
    have htoNat : (numZ.toNat : ℝ) = (numZ : ℝ) := by
      have : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast this
    have hcd := hceil numZ.toNat ph (by omega)
    dsimp [avgQHi1e6]
    calc (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
        ≤ ((numZ : ℝ) / 1000000) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((numZ.toNat : ℝ) / (ph : ℝ)) / 10 ^ 6 := by rw [htoNat]; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv numZ.toNat ph : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
  · have hsum_le : primePoleSum d ≤
        ((∑ p ∈ d.divisors.filter Nat.Prime,
          if 2 < (divOut p 7 d).totient then
            ((divOut p 7 d).totient - 2) * logHi p *
              (ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
          else 0 : ℕ) : ℝ) / 10 ^ 12 := by
      unfold primePoleSum
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 3; norm_num at h; exact h
      have hp8_ge : (256 : ℝ) ≤ (p : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 8; norm_num at h; exact h
      have hden1_pos : 0 < (131 / 100 : ℝ) * (p : ℝ) - 1 := by linarith only [hp2R]
      have hden2_pos : 0 < (p : ℝ) ^ 3 - 1 := by linarith only [hp3_ge]
      have hden3_pos : 0 < (p : ℝ) ^ 8 - 1 := by linarith only [hp8_ge]
      split_ifs with hgt2
      · push_cast
        have hlogp := (logLo_le_log_le_logHi (n := p) (by omega)).2
        have hs1 := hceil (1227 * 10 ^ 6) (10 * (131 * p - 100)) (by omega)
        have hs2 := hceil (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) (by
          have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
          omega)
        have hs3 := hceil ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) (by
          have : 2 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp2 8
          omega)
        have he1 : (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) =
            ((1227 * 10 ^ 6 : ℕ) : ℝ) / ((10 * (131 * p - 100) : ℕ) : ℝ) / 10 ^ 6 := by
          have hsub : ((131 * p - 100 : ℕ) : ℝ) = 131 * (p : ℝ) - 100 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hne : (131 : ℝ) * (p : ℝ) - 100 ≠ 0 := by linarith only [hp2R]
          push_cast; rw [hsub]; field_simp [hne]; ring
        have he2 : (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) =
            ((573 * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 3 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
          have hsub : ((p ^ 3 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden2_pos.ne']; ring
        have he3 : ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) =
            (((937 + 1747) * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 8 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p (by omega)
          have hsub : ((p ^ 8 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 8 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden3_pos.ne']; ring
        have hs_comb :
            (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) ≤
            ((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
             (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
             (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6 := by
          rw [he1, he2, he3]; linarith only [hs1, hs2, hs3]
        have hs_nn : 0 ≤ (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) + ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by positivity
        have hmul := mul_le_mul hlogp hs_comb hs_nn (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) ((divOut p 7 d).totient - 2))
        linarith only [hmul2, show (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (((logHi p : ℝ) / 1000000) *
            (((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
              (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
              (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6)) =
            (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (logHi p : ℝ) *
              ((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
               (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
               (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 12 by ring]
      · simp
    set totP : ℕ := ∑ p ∈ d.divisors.filter Nat.Prime,
      if 2 < (divOut p 7 d).totient then
        ((divOut p 7 d).totient - 2) * logHi p *
          (ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
           ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
           ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
      else 0
    have hcd := hceil totP (ph * 10 ^ 6) (by positivity)
    dsimp [primeAvgHi1e6]
    calc primePoleSum d / φ ≤ ((totP : ℝ) / 10 ^ 12) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((totP : ℝ) / ((ph * 10 ^ 6 : ℕ) : ℝ)) / 10 ^ 6 := by push_cast; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv totP (ph * 10 ^ 6) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)


private lemma slab_bound (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (hodd : Odd d) (ha : Nat.Coprime a d)
    (hmod : CompositeAP.Good d)
    (hlo : CompositeAP.threshold d ≤ n) (hhi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hm : d ∈ [15, 21, 33, 35, 39, 45, 51] := by
    rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨⟨xl, xr⟩, hmem, hxl_n, hn_xr⟩ := slabs2_cover hmod hlo hhi
  obtain ⟨hxl13, hchk⟩ := slabs2_checked d hm (xl, xr) hmem
  dsimp only at hxl_n hn_xr hxl13 hchk
  simp only [checkSlabD, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hnum_nn, hL_ok, hZ_ok, herr_ok⟩ := hchk
  have hpf2 : d.primeFactors.card ≤ 2 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx13 : (9000000000000 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 9000000000000 ≤ n by omega)
  have hmain := psiAP_abs_le_of_all_hadamard hGRH hd3 hodd (by omega) hpf2 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  obtain ⟨hQ_le, hP_le⟩ := avgQ_primeAvg_le hd3 hd99 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  -- 3. L ≤ L_hi / 10^6 and 2 ≤ L
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ100 : φ ≤ 100 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
          _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  -- 4. Bound Z_core using monotone quadratic in L and Q!
  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHi1e6 d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  -- 5. Bound total error by (Z_tot + extra + smooth) / 10^6 ≤ target / 10^6 ≤ √x / (3361 * log x)
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log (by positivity) hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.15 + 7 * Real.log x) / Real.sqrt x
          ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50150000 + 7 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3361 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) * ((3361 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3361 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3361 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3361 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3361 * Real.log x) := by
      rw [mul_comm 3361 (Real.log (xl : ℝ)), mul_comm 3361 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50150000 + 7 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3361 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) ≤
      Real.sqrt x / (3361 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3361 * Real.log x)) = x / (3361 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  rw [hsq_eq] at hfinal
  exact hmain.trans hfinal
private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3361 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (110000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 110000000000000) (by norm_num)
  have hlogx0_lo : (32.331 : ℝ) ≤ Real.log x0 := by
    have h1 : 32331491 ≤ logLo 110000000000000 := by decide +kernel
    have h1R : (32331491 : ℝ) ≤ (logLo 110000000000000 : ℝ) := by exact_mod_cast h1
    have h2 : (logLo 110000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1R, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.332 : ℝ) := by
    have h1 : logHi 110000000000000 ≤ 32331542 := by decide +kernel
    have h1R : (logHi 110000000000000 : ℝ) ≤ 32331542 := by exact_mod_cast h1
    have h2 : Real.log x0 ≤ (logHi 110000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1R, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.596 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (99 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd99)
    have h2 := (logLo_le_log_le_logHi (n := 99) (by norm_num)).2
    have h3 : logHi 99 ≤ 4595128 := by decide +kernel
    have h3R : (logHi 99 : ℝ) ≤ 4595128 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  have hsqx0 : (10488088 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.332 / 10488088 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.332 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / 10488088 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.332 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 2 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / 10488088 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.332 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 3 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.332 ^ 3 / 10488088) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.596 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.596 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.596 * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.596 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 3361 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3361 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((3361 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((3361 : ℝ) * Real.log x) =
        x * (3361 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k d = Nat.mod a d),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hfilt : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) =
      (Finset.Icc 1 n).filter (fun k => Nat.mod k d = Nat.mod a d) := rfl
  rw [hfilt]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.mod k d = Nat.mod a d) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.mod k d = Nat.mod a d) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp


theorem high_of_grh (hGRH : GRHHyp) {q a n : ℕ}
    (hm : CompositeAP.Good q) (hc : a.Coprime q)
    (h : CompositeAP.threshold q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have hh : 3 ≤ q ∧ q ≤ 99 ∧ Odd q ∧ 10 ^ 12 ≤ CompositeAP.threshold q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hn : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh.2.2.2.trans h
  rw [sum_range_modEq_eq_psiAP]
  apply le_trans _ (PrimePowerAP.log_reserve hn)
  by_cases u : 110000000000000 ≤ n
  · exact tail_bound_of_grh hGRH hh.1 hh.2.1 hc u
  · exact slab_bound hGRH hh.1 hh.2.1 hh.2.2.1 hc hm h (by omega)

end CompositeAP.FourPole2
end

namespace CompositeAP

theorem high {q a n : ℕ} (hm : Good q) (hc : a.Coprime q) (hn : threshold q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) :=
  FourPole2.high_of_grh
    (fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne) hm hc hn

end CompositeAP

-- ============================================================================
-- Endpoint Rank bounds at B = 10^9
-- ============================================================================
namespace CompositeAP.Rank2
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.Rank

def checked2 (q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (denominator q * f a 1000000000 ≤ numerator * 1000000000 + CompositeAP.errNum q ∧
      numerator * 1000000000 ≤ denominator q * f a 1000000000 + CompositeAP.errNum q)

private theorem endpoint_of_rank {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w ^ 3)
    (hd : 0 < denominator q) (ok : checked2 q f = true) :
    SharpLong.AtEndpoint q LogShort.wheel (rho q) 1000000000 (CompositeAP.endpointError q) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 3).coprime_dvd_right hW⟩
  have rank : count q LogShort.wheel a 1000000000 = f a 1000000000 := by
    have eqn : points q LogShort.wheel a 1000000000 = points q w a 1000000000 := by
      ext n; simp only [points, mem_filter, hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator * 1000000000 + (CompositeAP.errNum q : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ) * 1000000000 ≤ (denominator q : ℝ) * (f a 1000000000 : ℝ) + (CompositeAP.errNum q : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < denominator q := by exact_mod_cast hd
  rw [rank, abs_le]
  unfold rho CompositeAP.endpointError
  constructor <;> field_simp <;> linarith only [l, u]

def rank15 := (step 15 41 11 (step 15 37 13 (step 15 31 1 (step 15 29 14 (step 15 23 2 (step 15 19 4 (step 15 17 8 (step 15 13 7 (step 15 11 11 (step 15 7 13 (step 15 2 8 (rank0 15))))))))))))
theorem correct15 : RankCorrect 15 304250263527210 rank15 := by
  have h0 := initial (q := 15) (by decide)
  have h1 := extend (p := 2) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint15 : SharpLong.AtEndpoint 15 LogShort.wheel (rho 15) 1000000000 (CompositeAP.endpointError 15) :=
  endpoint_of_rank correct15 (by decide) (by decide) (by decide) (by decide +kernel)

def rank21 := (step 21 41 20 (step 21 37 4 (step 21 31 19 (step 21 29 8 (step 21 23 11 (step 21 19 10 (step 21 17 5 (step 21 13 13 (step 21 11 2 (step 21 5 17 (step 21 2 11 (rank0 21))))))))))))
theorem correct21 : RankCorrect 21 304250263527210 rank21 := by
  have h0 := initial (q := 21) (by decide)
  have h1 := extend (p := 2) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint21 : SharpLong.AtEndpoint 21 LogShort.wheel (rho 21) 1000000000 (CompositeAP.endpointError 21) :=
  endpoint_of_rank correct21 (by decide) (by decide) (by decide) (by decide +kernel)

def rank33 := (step 33 41 29 (step 33 37 25 (step 33 31 16 (step 33 29 8 (step 33 23 23 (step 33 19 7 (step 33 17 2 (step 33 13 28 (step 33 7 19 (step 33 5 20 (step 33 2 17 (rank0 33))))))))))))
theorem correct33 : RankCorrect 33 304250263527210 rank33 := by
  have h0 := initial (q := 33) (by decide)
  have h1 := extend (p := 2) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint33 : SharpLong.AtEndpoint 33 LogShort.wheel (rho 33) 1000000000 (CompositeAP.endpointError 33) :=
  endpoint_of_rank correct33 (by decide) (by decide) (by decide) (by decide +kernel)

def rank35 := (step 35 41 6 (step 35 37 18 (step 35 31 26 (step 35 29 29 (step 35 23 32 (step 35 19 24 (step 35 17 33 (step 35 13 27 (step 35 11 16 (step 35 3 12 (step 35 2 18 (rank0 35))))))))))))
theorem correct35 : RankCorrect 35 304250263527210 rank35 := by
  have h0 := initial (q := 35) (by decide)
  have h1 := extend (p := 2) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint35 : SharpLong.AtEndpoint 35 LogShort.wheel (rho 35) 1000000000 (CompositeAP.endpointError 35) :=
  endpoint_of_rank correct35 (by decide) (by decide) (by decide) (by decide +kernel)

def rank39 := (step 39 41 20 (step 39 37 19 (step 39 31 34 (step 39 29 35 (step 39 23 17 (step 39 19 37 (step 39 17 23 (step 39 11 32 (step 39 7 28 (step 39 5 8 (step 39 2 20 (rank0 39))))))))))))
theorem correct39 : RankCorrect 39 304250263527210 rank39 := by
  have h0 := initial (q := 39) (by decide)
  have h1 := extend (p := 2) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint39 : SharpLong.AtEndpoint 39 LogShort.wheel (rho 39) 1000000000 (CompositeAP.endpointError 39) :=
  endpoint_of_rank correct39 (by decide) (by decide) (by decide) (by decide +kernel)

def rank45 := (step 45 41 11 (step 45 37 28 (step 45 31 16 (step 45 29 14 (step 45 23 2 (step 45 19 19 (step 45 17 8 (step 45 13 7 (step 45 11 41 (step 45 7 13 (step 45 2 23 (rank0 45))))))))))))
theorem correct45 : RankCorrect 45 912750790581630 rank45 := by
  have h0 := initial (q := 45) (by decide)
  have h1 := extend (p := 2) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint45 : SharpLong.AtEndpoint 45 LogShort.wheel (rho 45) 1000000000 (CompositeAP.endpointError 45) :=
  endpoint_of_rank correct45 (by decide) (by decide) (by decide) (by decide +kernel)

def rank51 := (step 51 41 5 (step 51 37 40 (step 51 31 28 (step 51 29 44 (step 51 23 20 (step 51 19 43 (step 51 13 4 (step 51 11 14 (step 51 7 22 (step 51 5 41 (step 51 2 26 (rank0 51))))))))))))
theorem correct51 : RankCorrect 51 304250263527210 rank51 := by
  have h0 := initial (q := 51) (by decide)
  have h1 := extend (p := 2) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
theorem endpoint51 : SharpLong.AtEndpoint 51 LogShort.wheel (rho 51) 1000000000 (CompositeAP.endpointError 51) :=
  endpoint_of_rank correct51 (by decide) (by decide) (by decide) (by decide +kernel)

end CompositeAP.Rank2

namespace CompositeAP

theorem endpoint {q : ℕ} (hm : Good q) :
    PrimePowerAP.SharpLong.AtEndpoint q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) 1000000000 (endpointError q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rank2.endpoint15
  · exact Rank2.endpoint21
  · exact Rank2.endpoint33
  · exact Rank2.endpoint35
  · exact Rank2.endpoint39
  · exact Rank2.endpoint45
  · exact Rank2.endpoint51

end CompositeAP

-- ============================================================================
-- Uniform Discrepancy bounds
-- ============================================================================
namespace CompositeAP.Period2
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Rank PrimePowerAP.Period

private theorem prefix_rank {V : ℕ} (ev : 2 ∣ V) {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 2 V f) (n : ℕ) : prefixCount V n = f 1 n := by
  have hcnt := hf 1 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i + 1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T, card_filter, prefixCount, total, flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨hi, cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    have odd : Odd (i + 1) := Nat.coprime_two_right.mp (cp.coprime_dvd_right ev)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, cp, Nat.odd_iff.mp odd⟩
  · intro i _ j _ eqn; omega
  · intro a ha
    obtain ⟨⟨lo, up⟩, cp, _⟩ := (by simpa only [mem_filter, mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ Nat.mod a 2 = 1)
    have eqn : a - 1 + 1 = a := by omega
    exact ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), eqn ▸ cp⟩, eqn⟩

private theorem origins {q V ph A B e z : ℕ} {f : ℕ → ℕ → ℕ}
    (ev : 2 ∣ V) (hf : RankCorrect 2 V f) (ok : originCheck q V ph A B e z f = true) :
    ∀ a < q, a.Coprime q → ∃ s, (q * (s + 1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s := by
  intro a ha hc
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at check
  obtain ⟨hz, low, up⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  refine ⟨phase V z a, hz, ?_⟩
  unfold OriginOK
  rw [prefix_rank ev hf]
  exact ⟨low, up⟩

private theorem wheel_transfer {q w : ℕ} {ρ E : ℝ}
    (prev : ErrorBound q w ρ E) (dvd1 : w ∣ LogShort.wheel) (dvd2 : LogShort.wheel ∣ w ^ 3) :
    ErrorBound q LogShort.wheel ρ E := by
  intro a ha hc t ht
  have cop (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right dvd1, fun h => (h.pow_right 3).coprime_dvd_right dvd2⟩
  have sets : points q LogShort.wheel a t = points q w a t := by ext n; simp only [points, mem_filter, cop]
  have cnt := congrArg Finset.card sets
  exact (show count q LogShort.wheel a t = count q w a t from cnt) ▸ prev a ha hc t ht

private def ps15 : List ℕ := [2, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile15 : Bounds 646646 207360 3365212 3572572 :=
  test_sound (ps := ps15) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f15 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (rank0 2))))))
private theorem r15 : RankCorrect 2 646646 f15 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5

theorem bound15 : ErrorBound 15 LogShort.wheel (rho 15) (CompositeAP.uniform 15) := by
  have t := base_of_bounds (q := 15) (by decide) (by decide) (by decide) profile15
    (origins (e := 53588580) (z := 172439) (by decide) r15 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 15 = 8 by decide] at z ⊢
  exact z

private def ps21 : List ℕ := [2, 5, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile21 : Bounds 461890 138240 2287500 2425740 :=
  test_sound (ps := ps21) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f21 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 5 1 (rank0 2))))))
private theorem r21 : RankCorrect 2 461890 f21 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5

theorem bound21 : ErrorBound 21 LogShort.wheel (rho 21) (CompositeAP.uniform 21) := by
  have t := base_of_bounds (q := 21) (by decide) (by decide) (by decide) profile21
    (origins (e := 57868890) (z := 373911) (by decide) r21 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 21 = 12 by decide] at z ⊢
  exact z

private def ps33 : List ℕ := [2, 5, 7, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile33 : Bounds 293930 82944 1347904 1430848 :=
  test_sound (ps := ps33) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f33 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 7 1 (step 2 5 1 (rank0 2))))))
private theorem r33 : RankCorrect 2 293930 f33 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5

theorem bound33 : ErrorBound 33 LogShort.wheel (rho 33) (CompositeAP.uniform 33) := by
  have t := base_of_bounds (q := 33) (by decide) (by decide) (by decide) profile33
    (origins (e := 71026314) (z := 8907) (by decide) r33 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 33 = 20 by decide] at z ⊢
  exact z

private def ps35 : List ℕ := [2, 3, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile35 : Bounds 277134 69120 1233888 1303008 :=
  test_sound (ps := ps35) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f35 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 3 1 (rank0 2))))))
private theorem r35 : RankCorrect 2 277134 f35 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5

theorem bound35 : ErrorBound 35 LogShort.wheel (rho 35) (CompositeAP.uniform 35) := by
  have t := base_of_bounds (q := 35) (by decide) (by decide) (by decide) profile35
    (origins (e := 53919300) (z := 205871) (by decide) r35 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 35 = 24 by decide] at z ⊢
  exact z

private def ps39 : List ℕ := [2, 5, 7, 11, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile39 : Bounds 248710 69120 1196110 1265230 :=
  test_sound (ps := ps39) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f39 := (step 2 19 1 (step 2 17 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2))))))
private theorem r39 : RankCorrect 2 248710 f39 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5

theorem bound39 : ErrorBound 39 LogShort.wheel (rho 39) (CompositeAP.uniform 39) := by
  have t := base_of_bounds (q := 39) (by decide) (by decide) (by decide) profile39
    (origins (e := 62774310) (z := 70149) (by decide) r39 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 39 = 24 by decide] at z ⊢
  exact z

theorem bound45 : ErrorBound 45 LogShort.wheel (rho 45) (CompositeAP.uniform 45) := by
  have t := base_of_bounds (q := 45) (by decide) (by decide) (by decide) profile15
    (origins (e := 248062950) (z := 488577) (by decide) r15 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 45 = 24 by decide] at z ⊢
  exact z

private def ps51 : List ℕ := [2, 5, 7, 11, 13, 19]
set_option maxHeartbeats 0 in
private theorem profile51 : Bounds 190190 51840 778230 830070 :=
  test_sound (ps := ps51) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f51 := (step 2 19 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2))))))
private theorem r51 : RankCorrect 2 190190 f51 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5

theorem bound51 : ErrorBound 51 LogShort.wheel (rho 51) (CompositeAP.uniform 51) := by
  have t := base_of_bounds (q := 51) (by decide) (by decide) (by decide) profile51
    (origins (e := 65726940) (z := 137981) (by decide) r51 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, CompositeAP.uniform, show Nat.totient 51 = 32 by decide] at z ⊢
  exact z

end CompositeAP.Period2

namespace CompositeAP

theorem uniform_bounds (q : ℕ) (hm : Good q) :
    PrimePowerAP.Density.ErrorBound q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) (uniform q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Period2.bound15
  · exact Period2.bound21
  · exact Period2.bound33
  · exact Period2.bound35
  · exact Period2.bound39
  · exact Period2.bound45
  · exact Period2.bound51

end CompositeAP
