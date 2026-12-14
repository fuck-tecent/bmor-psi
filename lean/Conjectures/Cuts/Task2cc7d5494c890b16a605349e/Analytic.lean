import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FourPole
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Parameters

noncomputable section
namespace PrimeAP.FourPole3

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole

def slabs3 : ℕ → List (ℕ × ℕ)
  | 3 => [(10520000000000, 10524000000000),
      (10524000000000, 10554000000000),
      (10554000000000, 10781000000000),
      (10781000000000, 12644000000000),
      (12644000000000, 42540000000000),
      (42540000000000, 110000000000000)]
  | 5 => [(9530000000000, 9591000000000),
      (9591000000000, 10041000000000),
      (10041000000000, 13982000000000),
      (13982000000000, 110000000000000)]
  | 7 => [(9340000000000, 9394000000000),
      (9394000000000, 9787000000000),
      (9787000000000, 13120000000000),
      (13120000000000, 110000000000000)]
  | 11 => [(9280000000000, 9284000000000),
      (9284000000000, 9313000000000),
      (9313000000000, 9521000000000),
      (9521000000000, 11138000000000),
      (11138000000000, 34582000000000),
      (34582000000000, 110000000000000)]
  | 13 => [(9290000000000, 9316000000000),
      (9316000000000, 9503000000000),
      (9503000000000, 10942000000000),
      (10942000000000, 30218000000000),
      (30218000000000, 110000000000000)]
  | 17 => [(9310000000000, 9334000000000),
      (9334000000000, 9506000000000),
      (9506000000000, 10820000000000),
      (10820000000000, 27453000000000),
      (27453000000000, 110000000000000)]
  | 19 => [(9320000000000, 9347000000000),
      (9347000000000, 9540000000000),
      (9540000000000, 11028000000000),
      (11028000000000, 31336000000000),
      (31336000000000, 110000000000000)]
  | 23 => [(9340000000000, 9396000000000),
      (9396000000000, 9802000000000),
      (9802000000000, 13242000000000),
      (13242000000000, 110000000000000)]
  | 29 => [(9350000000000, 9384000000000),
      (9384000000000, 9628000000000),
      (9628000000000, 11551000000000),
      (11551000000000, 43134000000000),
      (43134000000000, 110000000000000)]
  | 31 => [(9350000000000, 9369000000000),
      (9369000000000, 9505000000000),
      (9505000000000, 10526000000000),
      (10526000000000, 21855000000000),
      (21855000000000, 110000000000000)]
  | 37 => [(9350000000000, 9353000000000),
      (9353000000000, 9374000000000),
      (9374000000000, 9524000000000),
      (9524000000000, 10657000000000),
      (10657000000000, 23848000000000),
      (23848000000000, 110000000000000)]
  | 41 => [(9350000000000, 9360000000000),
      (9360000000000, 9431000000000),
      (9431000000000, 9949000000000),
      (9949000000000, 14550000000000),
      (14550000000000, 110000000000000)]
  | 43 => [(9350000000000, 9368000000000),
      (9368000000000, 9496000000000),
      (9496000000000, 10453000000000),
      (10453000000000, 20762000000000),
      (20762000000000, 110000000000000)]
  | 47 => [(9350000000000, 9391000000000),
      (9391000000000, 9686000000000),
      (9686000000000, 12059000000000),
      (12059000000000, 59152000000000),
      (59152000000000, 110000000000000)]
  | _ => []

theorem slabs3_checked :
    ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], ∀ s ∈ slabs3 q,
      9000000000000 ≤ s.1 ∧ checkSlabD s.1 s.2 q = true := by decide +kernel

theorem slabs3_cover {q n : ℕ} (hq : PrimeAP.Good q)
    (h : PrimeAP.threshold q ≤ n) (hh : n ≤ 110000000000000) :
    ∃ s ∈ slabs3 q, s.1 ≤ n ∧ n ≤ s.2 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 10520000000000 ≤ n at h
    by_cases u0 : n ≤ 10524000000000
    · exact ⟨(10520000000000, 10524000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10554000000000
    · exact ⟨(10524000000000, 10554000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10781000000000
    · exact ⟨(10554000000000, 10781000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 12644000000000
    · exact ⟨(10781000000000, 12644000000000), by decide, by omega, by omega⟩
    by_cases u4 : n ≤ 42540000000000
    · exact ⟨(12644000000000, 42540000000000), by decide, by omega, by omega⟩
    exact ⟨(42540000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9530000000000 ≤ n at h
    by_cases u0 : n ≤ 9591000000000
    · exact ⟨(9530000000000, 9591000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 10041000000000
    · exact ⟨(9591000000000, 10041000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13982000000000
    · exact ⟨(10041000000000, 13982000000000), by decide, by omega, by omega⟩
    exact ⟨(13982000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9340000000000 ≤ n at h
    by_cases u0 : n ≤ 9394000000000
    · exact ⟨(9340000000000, 9394000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9787000000000
    · exact ⟨(9394000000000, 9787000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13120000000000
    · exact ⟨(9787000000000, 13120000000000), by decide, by omega, by omega⟩
    exact ⟨(13120000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9280000000000 ≤ n at h
    by_cases u0 : n ≤ 9284000000000
    · exact ⟨(9280000000000, 9284000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9313000000000
    · exact ⟨(9284000000000, 9313000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 9521000000000
    · exact ⟨(9313000000000, 9521000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 11138000000000
    · exact ⟨(9521000000000, 11138000000000), by decide, by omega, by omega⟩
    by_cases u4 : n ≤ 34582000000000
    · exact ⟨(11138000000000, 34582000000000), by decide, by omega, by omega⟩
    exact ⟨(34582000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9290000000000 ≤ n at h
    by_cases u0 : n ≤ 9316000000000
    · exact ⟨(9290000000000, 9316000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9503000000000
    · exact ⟨(9316000000000, 9503000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10942000000000
    · exact ⟨(9503000000000, 10942000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 30218000000000
    · exact ⟨(10942000000000, 30218000000000), by decide, by omega, by omega⟩
    exact ⟨(30218000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9310000000000 ≤ n at h
    by_cases u0 : n ≤ 9334000000000
    · exact ⟨(9310000000000, 9334000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9506000000000
    · exact ⟨(9334000000000, 9506000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10820000000000
    · exact ⟨(9506000000000, 10820000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 27453000000000
    · exact ⟨(10820000000000, 27453000000000), by decide, by omega, by omega⟩
    exact ⟨(27453000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9320000000000 ≤ n at h
    by_cases u0 : n ≤ 9347000000000
    · exact ⟨(9320000000000, 9347000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9540000000000
    · exact ⟨(9347000000000, 9540000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11028000000000
    · exact ⟨(9540000000000, 11028000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 31336000000000
    · exact ⟨(11028000000000, 31336000000000), by decide, by omega, by omega⟩
    exact ⟨(31336000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9340000000000 ≤ n at h
    by_cases u0 : n ≤ 9396000000000
    · exact ⟨(9340000000000, 9396000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9802000000000
    · exact ⟨(9396000000000, 9802000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 13242000000000
    · exact ⟨(9802000000000, 13242000000000), by decide, by omega, by omega⟩
    exact ⟨(13242000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9384000000000
    · exact ⟨(9350000000000, 9384000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9628000000000
    · exact ⟨(9384000000000, 9628000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11551000000000
    · exact ⟨(9628000000000, 11551000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 43134000000000
    · exact ⟨(11551000000000, 43134000000000), by decide, by omega, by omega⟩
    exact ⟨(43134000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9369000000000
    · exact ⟨(9350000000000, 9369000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9505000000000
    · exact ⟨(9369000000000, 9505000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10526000000000
    · exact ⟨(9505000000000, 10526000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 21855000000000
    · exact ⟨(10526000000000, 21855000000000), by decide, by omega, by omega⟩
    exact ⟨(21855000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9353000000000
    · exact ⟨(9350000000000, 9353000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9374000000000
    · exact ⟨(9353000000000, 9374000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 9524000000000
    · exact ⟨(9374000000000, 9524000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 10657000000000
    · exact ⟨(9524000000000, 10657000000000), by decide, by omega, by omega⟩
    by_cases u4 : n ≤ 23848000000000
    · exact ⟨(10657000000000, 23848000000000), by decide, by omega, by omega⟩
    exact ⟨(23848000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9360000000000
    · exact ⟨(9350000000000, 9360000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9431000000000
    · exact ⟨(9360000000000, 9431000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 9949000000000
    · exact ⟨(9431000000000, 9949000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 14550000000000
    · exact ⟨(9949000000000, 14550000000000), by decide, by omega, by omega⟩
    exact ⟨(14550000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9368000000000
    · exact ⟨(9350000000000, 9368000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9496000000000
    · exact ⟨(9368000000000, 9496000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 10453000000000
    · exact ⟨(9496000000000, 10453000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 20762000000000
    · exact ⟨(10453000000000, 20762000000000), by decide, by omega, by omega⟩
    exact ⟨(20762000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9350000000000 ≤ n at h
    by_cases u0 : n ≤ 9391000000000
    · exact ⟨(9350000000000, 9391000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9686000000000
    · exact ⟨(9391000000000, 9686000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 12059000000000
    · exact ⟨(9686000000000, 12059000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 59152000000000
    · exact ⟨(12059000000000, 59152000000000), by decide, by omega, by omega⟩
    exact ⟨(59152000000000, 110000000000000), by decide, by omega, by omega⟩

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
    (hmod : PrimeAP.Good d)
    (hlo : PrimeAP.threshold d ≤ n) (hhi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hm : d ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] := by
    rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨⟨xl, xr⟩, hmem, hxl_n, hn_xr⟩ := slabs3_cover hmod hlo hhi
  obtain ⟨hxl13, hchk⟩ := slabs3_checked d hm (xl, xr) hmem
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
    (hm : PrimeAP.Good q) (hc : a.Coprime q)
    (h : PrimeAP.threshold q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  have hh : 3 ≤ q ∧ q ≤ 99 ∧ Odd q ∧ 10 ^ 12 ≤ PrimeAP.threshold q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hn : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh.2.2.2.trans h
  rw [sum_range_modEq_eq_psiAP]
  apply le_trans _ (PrimePowerAP.log_reserve hn)
  by_cases u : 110000000000000 ≤ n
  · exact tail_bound_of_grh hGRH hh.1 hh.2.1 hc u
  · exact slab_bound hGRH hh.1 hh.2.1 hh.2.2.1 hc hm h (by omega)

end PrimeAP.FourPole3
end

namespace PrimeAP

theorem high {q a n : ℕ} (hm : Good q) (hc : a.Coprime q) (hn : threshold q ≤ n) :
    |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient| ≤
      (n : ℝ) / (3360 * Real.log (n : ℝ)) - Real.log (n : ℝ) :=
  FourPole3.high_of_grh
    (fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne) hm hc hn

end PrimeAP

-- Endpoint Rank bounds at B = 10^9
namespace PrimeAP.Rank3
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.Rank

def checked3 (q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (PrimeAP.denominator q * f a 1000000000 ≤ numerator * 1000000000 + PrimeAP.errNum q ∧
      numerator * 1000000000 ≤ PrimeAP.denominator q * f a 1000000000 + PrimeAP.errNum q)

private theorem endpoint_of_rank {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ PrimeAP.wheelQ q) (hW : PrimeAP.wheelQ q ∣ w ^ 3)
    (hd : 0 < PrimeAP.denominator q) (ok : checked3 q f = true) :
    SharpLong.AtEndpoint q (PrimeAP.wheelQ q) (PrimeAP.rho q) 1000000000 (PrimeAP.endpointError q) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime (PrimeAP.wheelQ q) ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 3).coprime_dvd_right hW⟩
  have rank : count q (PrimeAP.wheelQ q) a 1000000000 = f a 1000000000 := by
    have eqn : points q (PrimeAP.wheelQ q) a 1000000000 = points q w a 1000000000 := by
      ext n; simp only [points, mem_filter, hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (PrimeAP.denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator * 1000000000 + (PrimeAP.errNum q : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ) * 1000000000 ≤ (PrimeAP.denominator q : ℝ) * (f a 1000000000 : ℝ) + (PrimeAP.errNum q : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < PrimeAP.denominator q := by exact_mod_cast hd
  rw [rank, abs_le]
  unfold PrimeAP.rho PrimeAP.endpointError
  constructor <;> field_simp <;> linarith only [l, u]

def rank3 := (step 3 41 2 (step 3 37 1 (step 3 31 1 (step 3 29 2 (step 3 23 2 (step 3 19 1 (step 3 17 2 (step 3 13 1 (step 3 11 2 (step 3 7 1 (step 3 5 2 (step 3 2 2 (rank0 3)))))))))))))
theorem correct3 : RankCorrect 3 304250263527210 rank3 := by
  have h0 := initial (q := 3) (by decide)
  have h1 := extend (p := 2) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint3 : SharpLong.AtEndpoint 3 (PrimeAP.wheelQ 3) (PrimeAP.rho 3) 1000000000 (PrimeAP.endpointError 3) :=
  endpoint_of_rank correct3 (by decide) (by decide) (by decide) (by decide +kernel)

def rank5 := (step 5 41 1 (step 5 37 3 (step 5 31 1 (step 5 29 4 (step 5 23 2 (step 5 19 4 (step 5 17 3 (step 5 13 2 (step 5 11 1 (step 5 7 3 (step 5 3 2 (step 5 2 3 (rank0 5)))))))))))))
theorem correct5 : RankCorrect 5 304250263527210 rank5 := by
  have h0 := initial (q := 5) (by decide)
  have h1 := extend (p := 2) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint5 : SharpLong.AtEndpoint 5 (PrimeAP.wheelQ 5) (PrimeAP.rho 5) 1000000000 (PrimeAP.endpointError 5) :=
  endpoint_of_rank correct5 (by decide) (by decide) (by decide) (by decide +kernel)

def rank7 := (step 7 41 6 (step 7 37 4 (step 7 31 5 (step 7 29 1 (step 7 23 4 (step 7 19 3 (step 7 17 5 (step 7 13 6 (step 7 11 2 (step 7 5 3 (step 7 3 5 (step 7 2 4 (rank0 7)))))))))))))
theorem correct7 : RankCorrect 7 304250263527210 rank7 := by
  have h0 := initial (q := 7) (by decide)
  have h1 := extend (p := 2) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint7 : SharpLong.AtEndpoint 7 (PrimeAP.wheelQ 7) (PrimeAP.rho 7) 1000000000 (PrimeAP.endpointError 7) :=
  endpoint_of_rank correct7 (by decide) (by decide) (by decide) (by decide +kernel)

def rank11 := (step 11 41 7 (step 11 37 3 (step 11 31 5 (step 11 29 8 (step 11 23 1 (step 11 19 7 (step 11 17 2 (step 11 13 6 (step 11 7 8 (step 11 5 9 (step 11 3 4 (step 11 2 6 (rank0 11)))))))))))))
theorem correct11 : RankCorrect 11 304250263527210 rank11 := by
  have h0 := initial (q := 11) (by decide)
  have h1 := extend (p := 2) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint11 : SharpLong.AtEndpoint 11 (PrimeAP.wheelQ 11) (PrimeAP.rho 11) 1000000000 (PrimeAP.endpointError 11) :=
  endpoint_of_rank correct11 (by decide) (by decide) (by decide) (by decide +kernel)

def rank13 := (step 13 41 7 (step 13 37 6 (step 13 31 8 (step 13 29 9 (step 13 23 4 (step 13 19 11 (step 13 17 10 (step 13 11 6 (step 13 7 2 (step 13 5 8 (step 13 3 9 (step 13 2 7 (rank0 13)))))))))))))
theorem correct13 : RankCorrect 13 304250263527210 rank13 := by
  have h0 := initial (q := 13) (by decide)
  have h1 := extend (p := 2) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint13 : SharpLong.AtEndpoint 13 (PrimeAP.wheelQ 13) (PrimeAP.rho 13) 1000000000 (PrimeAP.endpointError 13) :=
  endpoint_of_rank correct13 (by decide) (by decide) (by decide) (by decide +kernel)

def rank17 := (step 17 41 5 (step 17 37 6 (step 17 31 11 (step 17 29 10 (step 17 23 3 (step 17 19 9 (step 17 13 4 (step 17 11 14 (step 17 7 5 (step 17 5 7 (step 17 3 6 (step 17 2 9 (rank0 17)))))))))))))
theorem correct17 : RankCorrect 17 304250263527210 rank17 := by
  have h0 := initial (q := 17) (by decide)
  have h1 := extend (p := 2) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint17 : SharpLong.AtEndpoint 17 (PrimeAP.wheelQ 17) (PrimeAP.rho 17) 1000000000 (PrimeAP.endpointError 17) :=
  endpoint_of_rank correct17 (by decide) (by decide) (by decide) (by decide +kernel)

def rank19 := (step 19 41 13 (step 19 37 18 (step 19 31 8 (step 19 29 2 (step 19 23 5 (step 19 17 9 (step 19 13 3 (step 19 11 7 (step 19 7 11 (step 19 5 4 (step 19 3 13 (step 19 2 10 (rank0 19)))))))))))))
theorem correct19 : RankCorrect 19 304250263527210 rank19 := by
  have h0 := initial (q := 19) (by decide)
  have h1 := extend (p := 2) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 23) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint19 : SharpLong.AtEndpoint 19 (PrimeAP.wheelQ 19) (PrimeAP.rho 19) 1000000000 (PrimeAP.endpointError 19) :=
  endpoint_of_rank correct19 (by decide) (by decide) (by decide) (by decide +kernel)

def rank23 := (step 23 41 9 (step 23 37 5 (step 23 31 3 (step 23 29 4 (step 23 19 17 (step 23 17 19 (step 23 13 16 (step 23 11 21 (step 23 7 10 (step 23 5 14 (step 23 3 8 (step 23 2 12 (rank0 23)))))))))))))
theorem correct23 : RankCorrect 23 304250263527210 rank23 := by
  have h0 := initial (q := 23) (by decide)
  have h1 := extend (p := 2) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 29) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint23 : SharpLong.AtEndpoint 23 (PrimeAP.wheelQ 23) (PrimeAP.rho 23) 1000000000 (PrimeAP.endpointError 23) :=
  endpoint_of_rank correct23 (by decide) (by decide) (by decide) (by decide +kernel)

def rank29 := (step 29 41 17 (step 29 37 11 (step 29 31 15 (step 29 23 24 (step 29 19 26 (step 29 17 12 (step 29 13 9 (step 29 11 8 (step 29 7 25 (step 29 5 6 (step 29 3 10 (step 29 2 15 (rank0 29)))))))))))))
theorem correct29 : RankCorrect 29 304250263527210 rank29 := by
  have h0 := initial (q := 29) (by decide)
  have h1 := extend (p := 2) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 31) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint29 : SharpLong.AtEndpoint 29 (PrimeAP.wheelQ 29) (PrimeAP.rho 29) 1000000000 (PrimeAP.endpointError 29) :=
  endpoint_of_rank correct29 (by decide) (by decide) (by decide) (by decide +kernel)

def rank31 := (step 31 41 28 (step 31 37 26 (step 31 29 15 (step 31 23 27 (step 31 19 18 (step 31 17 11 (step 31 13 12 (step 31 11 17 (step 31 7 9 (step 31 5 25 (step 31 3 21 (step 31 2 16 (rank0 31)))))))))))))
theorem correct31 : RankCorrect 31 304250263527210 rank31 := by
  have h0 := initial (q := 31) (by decide)
  have h1 := extend (p := 2) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 37) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint31 : SharpLong.AtEndpoint 31 (PrimeAP.wheelQ 31) (PrimeAP.rho 31) 1000000000 (PrimeAP.endpointError 31) :=
  endpoint_of_rank correct31 (by decide) (by decide) (by decide) (by decide +kernel)

def rank37 := (step 37 41 28 (step 37 31 6 (step 37 29 23 (step 37 23 29 (step 37 19 2 (step 37 17 24 (step 37 13 20 (step 37 11 27 (step 37 7 16 (step 37 5 15 (step 37 3 25 (step 37 2 19 (rank0 37)))))))))))))
theorem correct37 : RankCorrect 37 304250263527210 rank37 := by
  have h0 := initial (q := 37) (by decide)
  have h1 := extend (p := 2) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 41) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint37 : SharpLong.AtEndpoint 37 (PrimeAP.wheelQ 37) (PrimeAP.rho 37) 1000000000 (PrimeAP.endpointError 37) :=
  endpoint_of_rank correct37 (by decide) (by decide) (by decide) (by decide +kernel)

def rank41 := (step 41 37 10 (step 41 31 4 (step 41 29 17 (step 41 23 25 (step 41 19 13 (step 41 17 29 (step 41 13 19 (step 41 11 15 (step 41 7 6 (step 41 5 33 (step 41 3 14 (step 41 2 21 (rank0 41)))))))))))))
theorem correct41 : RankCorrect 41 304250263527210 rank41 := by
  have h0 := initial (q := 41) (by decide)
  have h1 := extend (p := 2) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12

set_option maxHeartbeats 0 in
theorem endpoint41 : SharpLong.AtEndpoint 41 (PrimeAP.wheelQ 41) (PrimeAP.rho 41) 1000000000 (PrimeAP.endpointError 41) :=
  endpoint_of_rank correct41 (by decide) (by decide) (by decide) (by decide +kernel)

def rank43 := (step 43 41 21 (step 43 37 7 (step 43 31 25 (step 43 29 3 (step 43 23 15 (step 43 19 34 (step 43 17 38 (step 43 13 10 (step 43 11 4 (step 43 7 37 (step 43 5 26 (step 43 3 29 (step 43 2 22 (rank0 43))))))))))))))
theorem correct43 : RankCorrect 43 13082761331670030 rank43 := by
  have h0 := initial (q := 43) (by decide)
  have h1 := extend (p := 2) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extend (p := 41) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13

set_option maxHeartbeats 0 in
theorem endpoint43 : SharpLong.AtEndpoint 43 (PrimeAP.wheelQ 43) (PrimeAP.rho 43) 1000000000 (PrimeAP.endpointError 43) :=
  endpoint_of_rank correct43 (by decide) (by decide) (by decide) (by decide +kernel)

def rank47 := (step 47 41 39 (step 47 37 14 (step 47 31 44 (step 47 29 13 (step 47 23 45 (step 47 19 5 (step 47 17 36 (step 47 13 29 (step 47 11 30 (step 47 7 27 (step 47 5 19 (step 47 3 16 (step 47 2 24 (rank0 47))))))))))))))
theorem correct47 : RankCorrect 47 14299762385778870 rank47 := by
  have h0 := initial (q := 47) (by decide)
  have h1 := extend (p := 2) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 3) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 5) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 7) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 11) (z := 30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 13) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 17) (z := 36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 19) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 23) (z := 45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 29) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 31) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p := 37) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extend (p := 41) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13

set_option maxHeartbeats 0 in
theorem endpoint47 : SharpLong.AtEndpoint 47 (PrimeAP.wheelQ 47) (PrimeAP.rho 47) 1000000000 (PrimeAP.endpointError 47) :=
  endpoint_of_rank correct47 (by decide) (by decide) (by decide) (by decide +kernel)

end PrimeAP.Rank3

namespace PrimeAP

theorem endpoint {q : ℕ} (hm : Good q) :
    PrimePowerAP.SharpLong.AtEndpoint q (wheelQ q) (rho q) 1000000000 (endpointError q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rank3.endpoint3
  · exact Rank3.endpoint5
  · exact Rank3.endpoint7
  · exact Rank3.endpoint11
  · exact Rank3.endpoint13
  · exact Rank3.endpoint17
  · exact Rank3.endpoint19
  · exact Rank3.endpoint23
  · exact Rank3.endpoint29
  · exact Rank3.endpoint31
  · exact Rank3.endpoint37
  · exact Rank3.endpoint41
  · exact Rank3.endpoint43
  · exact Rank3.endpoint47

end PrimeAP

-- Uniform Discrepancy bounds
namespace PrimeAP.Period3
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Rank PrimePowerAP.Period

private theorem prefRank {V : ℕ} (ev : 2 ∣ V) {f : ℕ → ℕ → ℕ}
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
  rw [prefRank ev hf]
  exact ⟨low, up⟩

private theorem wheel_transfer {q w : ℕ} {ρ E : ℝ}
    (prev : ErrorBound q w ρ E) (dvd1 : w ∣ PrimeAP.wheelQ q) (dvd2 : PrimeAP.wheelQ q ∣ w ^ 3) :
    ErrorBound q (PrimeAP.wheelQ q) ρ E := by
  intro a ha hc t ht
  have cop (n : ℕ) : n.Coprime (PrimeAP.wheelQ q) ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right dvd1, fun h => (h.pow_right 3).coprime_dvd_right dvd2⟩
  have sets : points q (PrimeAP.wheelQ q) a t = points q w a t := by ext n; simp only [points, mem_filter, cop]
  have cnt := congrArg Finset.card sets
  exact (show count q (PrimeAP.wheelQ q) a t = count q w a t from cnt) ▸ prev a ha hc t ht

private def ps3 : List ℕ := [2, 5, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile3 : Bounds 3233230 829440 23848670 24678110 :=
  test_sound (ps := ps3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f3 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))))
private theorem r3 : RankCorrect 2 3233230 f3 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

private def ps5 : List ℕ := [2, 3, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile5 : Bounds 1939938 414720 13080222 13494942 :=
  test_sound (ps := ps5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f5 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 3 1 (rank0 2)))))))
private theorem r5 : RankCorrect 2 1939938 f5 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

private def ps7 : List ℕ := [2, 3, 5, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile7 : Bounds 1385670 276480 8638410 8914890 :=
  test_sound (ps := ps7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f7 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
private theorem r7 : RankCorrect 2 1385670 f7 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

private def ps11 : List ℕ := [2, 3, 5, 7, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile11 : Bounds 881790 165888 5912430 6078318 :=
  test_sound (ps := ps11) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f11 := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 7 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
private theorem r11 : RankCorrect 2 881790 f11 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

private def ps13 : List ℕ := [2, 3, 5, 7, 11, 17, 19]
set_option maxHeartbeats 0 in
private theorem profile13 : Bounds 746130 138240 4815810 4954050 :=
  test_sound (ps := ps13) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f13 := (step 2 19 1 (step 2 17 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
private theorem r13 : RankCorrect 2 746130 f13 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

private def ps17 : List ℕ := [2, 3, 5, 7, 11, 13, 19]
set_option maxHeartbeats 0 in
private theorem profile17 : Bounds 570570 103680 3634920 3738600 :=
  test_sound (ps := ps17) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f17 := (step 2 19 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
private theorem r17 : RankCorrect 2 570570 f17 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

private def ps19 : List ℕ := [2, 3, 5, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profile19 : Bounds 510510 92160 2684400 2776560 :=
  test_sound (ps := ps19) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def f19 := (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
private theorem r19 : RankCorrect 2 510510 f19 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extend (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

theorem bound3 : ErrorBound 3 (PrimeAP.wheelQ 3) (PrimeAP.rho 3) (PrimeAP.uniform 3) := by
  have t0 := base_of_bounds (q := 3) (by decide) (by decide) (by decide) profile3
    (origins (e := 74034330) (z := 2155487) (by decide) r3 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 3 = 2 by decide] at z ⊢
  exact z

theorem bound5 : ErrorBound 5 (PrimeAP.wheelQ 5) (PrimeAP.rho 5) (PrimeAP.uniform 5) := by
  have t0 := base_of_bounds (q := 5) (by decide) (by decide) (by decide) profile5
    (origins (e := 67474710) (z := 1163963) (by decide) r5 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 5 = 4 by decide] at z ⊢
  exact z

theorem bound7 : ErrorBound 7 (PrimeAP.wheelQ 7) (PrimeAP.rho 7) (PrimeAP.uniform 7) := by
  have t0 := base_of_bounds (q := 7) (by decide) (by decide) (by decide) profile7
    (origins (e := 76260930) (z := 197953) (by decide) r7 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 7 = 6 by decide] at z ⊢
  exact z

theorem bound11 : ErrorBound 11 (PrimeAP.wheelQ 11) (PrimeAP.rho 11) (PrimeAP.uniform 11) := by
  have t0 := base_of_bounds (q := 11) (by decide) (by decide) (by decide) profile11
    (origins (e := 75679398) (z := 320651) (by decide) r11 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 11 = 10 by decide] at z ⊢
  exact z

theorem bound13 : ErrorBound 13 (PrimeAP.wheelQ 13) (PrimeAP.rho 13) (PrimeAP.uniform 13) := by
  have t0 := base_of_bounds (q := 13) (by decide) (by decide) (by decide) profile13
    (origins (e := 71863950) (z := 459157) (by decide) r13 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 13 = 12 by decide] at z ⊢
  exact z

theorem bound17 : ErrorBound 17 (PrimeAP.wheelQ 17) (PrimeAP.rho 17) (PrimeAP.uniform 17) := by
  have t0 := base_of_bounds (q := 17) (by decide) (by decide) (by decide) profile17
    (origins (e := 90943560) (z := 33563) (by decide) r17 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 17 = 16 by decide] at z ⊢
  exact z

theorem bound19 : ErrorBound 19 (PrimeAP.wheelQ 19) (PrimeAP.rho 19) (PrimeAP.uniform 19) := by
  have t0 := base_of_bounds (q := 19) (by decide) (by decide) (by decide) profile19
    (origins (e := 82874730) (z := 26869) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 19 = 18 by decide] at z ⊢
  exact z

theorem bound23 : ErrorBound 23 (PrimeAP.wheelQ 23) (PrimeAP.rho 23) (PrimeAP.uniform 23) := by
  have t0 := base_of_bounds (q := 23) (by decide) (by decide) (by decide) profile19
    (origins (e := 79686690) (z := 244157) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 23 = 22 by decide] at z ⊢
  exact z

theorem bound29 : ErrorBound 29 (PrimeAP.wheelQ 29) (PrimeAP.rho 29) (PrimeAP.uniform 29) := by
  have t0 := base_of_bounds (q := 29) (by decide) (by decide) (by decide) profile19
    (origins (e := 117787470) (z := 88019) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 29 = 28 by decide] at z ⊢
  exact z

theorem bound31 : ErrorBound 31 (PrimeAP.wheelQ 31) (PrimeAP.rho 31) (PrimeAP.uniform 31) := by
  have t0 := base_of_bounds (q := 31) (by decide) (by decide) (by decide) profile19
    (origins (e := 135592830) (z := 247021) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 31 = 30 by decide] at z ⊢
  exact z

theorem bound37 : ErrorBound 37 (PrimeAP.wheelQ 37) (PrimeAP.rho 37) (PrimeAP.uniform 37) := by
  have t0 := base_of_bounds (q := 37) (by decide) (by decide) (by decide) profile19
    (origins (e := 126726690) (z := 96583) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 37 = 36 by decide] at z ⊢
  exact z

theorem bound41 : ErrorBound 41 (PrimeAP.wheelQ 41) (PrimeAP.rho 41) (PrimeAP.uniform 41) := by
  have t0 := base_of_bounds (q := 41) (by decide) (by decide) (by decide) profile19
    (origins (e := 181226280) (z := 348641) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform, show Nat.totient 41 = 40 by decide] at z ⊢
  exact z

theorem bound43 : ErrorBound 43 (PrimeAP.wheelQ 43) (PrimeAP.rho 43) (PrimeAP.uniform 43) := by
  have t0 := base_of_bounds (q := 43) (by decide) (by decide) (by decide) profile19
    (origins (e := 177079710) (z := 35617) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform] at z ⊢
  exact z

theorem bound47 : ErrorBound 47 (PrimeAP.wheelQ 47) (PrimeAP.rho 47) (PrimeAP.uniform 47) := by
  have t0 := base_of_bounds (q := 47) (by decide) (by decide) (by decide) profile19
    (origins (e := 206053800) (z := 130343) (by decide) r19 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have t6 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t5
  have final := wheel_transfer t6 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [PrimeAP.rho, PrimeAP.denominator, numerator, PrimeAP.uniform] at z ⊢
  exact z

end PrimeAP.Period3

namespace PrimeAP

theorem uniform_bounds (q : ℕ) (hm : Good q) :
    PrimePowerAP.Density.ErrorBound q (wheelQ q) (rho q) (uniform q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Period3.bound3
  · exact Period3.bound5
  · exact Period3.bound7
  · exact Period3.bound11
  · exact Period3.bound13
  · exact Period3.bound17
  · exact Period3.bound19
  · exact Period3.bound23
  · exact Period3.bound29
  · exact Period3.bound31
  · exact Period3.bound37
  · exact Period3.bound41
  · exact Period3.bound43
  · exact Period3.bound47

end PrimeAP
