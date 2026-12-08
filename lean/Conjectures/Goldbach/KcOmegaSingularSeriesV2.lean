import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KcSingV2

private noncomputable def cdFun (d N : ℕ) : ℂ :=
  ∑ a ∈ Finset.range d,
    if Nat.Coprime a d then
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
    else 0

private noncomputable def bdFun (d e N : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
    ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) * cdFun d N /
    ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ))

private noncomputable def sbeFun (e N : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if Nat.Coprime e N ∧ Even (N * e) then
    ∏' p : ℕ,
      if Nat.Prime p then
        (if (p : ℕ) ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2)
      else 1
  else 0

private noncomputable def bdReal (d e N : ℕ) : ℝ :=
  if Squarefree d ∧ 1 ≤ d then
    (ArithmeticFunction.moebius d : ℝ) *
      (ArithmeticFunction.moebius (d / Nat.gcd d e) : ℝ) *
      (ArithmeticFunction.moebius (d / Nat.gcd d N) : ℝ) *
      (Nat.totient (Nat.gcd d N) : ℝ) /
      ((Nat.totient d : ℝ) * (Nat.totient (d / Nat.gcd d e) : ℝ))
  else 0

private noncomputable def aTerm (n : ℕ) : ℝ :=
  if 2 ≤ n then Real.sqrt (n : ℝ) / ((n : ℝ) - 1) ^ 2 else 0

private noncomputable def bTerm (n : ℕ) : ℝ :=
  if 2 ≤ n then Real.sqrt (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) else 0

private noncomputable def sA : ℝ := ∑' n : ℕ, aTerm n

private noncomputable def sB : ℝ := ∑' n : ℕ, bTerm n

private noncomputable def constC : ℝ := 3 * Real.exp (sA + sB)

private noncomputable def locTerm (e N p : ℕ) : ℝ :=
  if Nat.Prime p then
    if p ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  else 1

/-! ### Part A: Ramanujan sum and real reduction -/

private lemma coprime_eq_sum_divisors_moebius {a d : ℕ} (hd : 1 ≤ d) :
    (if Nat.Coprime a d then (1 : ℂ) else 0) =
      ∑ m ∈ d.divisors, if m ∣ a then (ArithmeticFunction.moebius m : ℂ) else 0 := by
  have hd0 : d ≠ 0 := by omega
  have hg0 : Nat.gcd a d ≠ 0 := by
    intro h
    exact hd0 (Nat.gcd_eq_zero_iff.mp h).2
  have hfilter : d.divisors.filter (fun m => m ∣ a) = (Nat.gcd a d).divisors := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hg0, not_false_eq_true, and_true,
      hd0, Nat.dvd_gcd_iff]
    tauto
  rw [← Finset.sum_filter, hfilter]
  have hzeta :
      ∑ m ∈ (Nat.gcd a d).divisors, ArithmeticFunction.moebius m =
        if Nat.gcd a d = 1 then (1 : ℤ) else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd a d))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at hmul
    have hsum1 :
        ∑ m ∈ (Nat.gcd a d).divisors,
            ArithmeticFunction.moebius m * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd a d / m) =
          ∑ m ∈ (Nat.gcd a d).divisors, ArithmeticFunction.moebius m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_dvd : m ∣ Nat.gcd a d := Nat.dvd_of_mem_divisors hm
      have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
      have hdiv_ne : Nat.gcd a d / m ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hm_dvd) hm_pos).ne'
      simp [ArithmeticFunction.zeta_apply_ne hdiv_ne]
    rw [hsum1] at hmul
    simpa [ArithmeticFunction.one_apply] using hmul
  have hcast := congrArg (fun z : ℤ => (z : ℂ)) hzeta
  push_cast at hcast
  simpa [Nat.Coprime] using hcast.symm

private lemma geom_sum_root_of_unity {k N : ℕ} (hk : 1 ≤ k) :
    (∑ b ∈ Finset.range k,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (k : ℂ)) ^ b) =
      if k ∣ N then (k : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (k : ℂ))
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwk : w ^ k = 1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have hmul :
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (k : ℂ)) =
          (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hkC]
    rw [hmul]
    exact Complex.exp_nat_mul_two_pi_mul_I N
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hw1 : w = 1 := by
      dsimp [w]
      have hmul :
          2 * (Real.pi : ℂ) * Complex.I * (((k * q : ℕ) : ℂ)) / (k : ℂ) =
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hkC]
      rw [hmul]
      exact Complex.exp_nat_mul_two_pi_mul_I q
    change (∑ b ∈ Finset.range k, w ^ b) = (k : ℂ)
    simp only [hw1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hwne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨z, hz⟩ := hw1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hN : ((N : ℤ) : ℂ) = ((z * (k : ℤ) : ℤ) : ℂ) := by
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) =
            (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
          calc
            2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) =
                (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (k : ℂ)) * (k : ℂ) := by
                  field_simp [hkC]
            _ = (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [hz]
        have h2 : (N : ℂ) = (z : ℂ) * (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination h1
        push_cast
        simpa using h2
      have hZ : (N : ℤ) = z * (k : ℤ) := Int.cast_inj.mp hN
      have hdvdZ : (k : ℤ) ∣ (N : ℤ) := ⟨z, by linarith⟩
      exact hdiv (Int.natCast_dvd_natCast.mp hdvdZ)
    have hgeom := geom_sum_mul w k
    rw [hwk, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hwne)

private lemma cdFun_inner_sum {d m N : ℕ} (hd : 1 ≤ d) (hm : m ∈ d.divisors) :
    (∑ a ∈ Finset.range d,
        if m ∣ a then
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
        else 0) =
      if (d / m) ∣ N then ((d / m : ℕ) : ℂ) else 0 := by
  have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
  have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
  have hk_pos : 1 ≤ d / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) hm_pos
  have hdm : m * (d / m) = d := Nat.mul_div_cancel' hm_dvd
  rw [← Finset.sum_filter]
  have hbij :
      (∑ a ∈ (Finset.range d).filter (fun a => m ∣ a),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))) =
        ∑ b ∈ Finset.range (d / m),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m * b) * N : ℕ) : ℂ) / (d : ℂ)) := by
    refine Finset.sum_nbij' (fun a => a / m) (fun b => m * b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [mul_comm, hdm]; exact ha.1)
    · intro b hb
      rw [Finset.mem_range] at hb
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by calc m * b < m * (d / m) := Nat.mul_lt_mul_of_pos_left hb hm_pos
        _ = d := hdm, dvd_mul_right m b⟩
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Nat.mul_div_cancel' ha.2
    · intro b _
      exact Nat.mul_div_cancel_left b hm_pos
    · intro a ha
      rw [Finset.mem_filter] at ha
      rw [Nat.mul_div_cancel' ha.2]
  rw [hbij]
  have harg : ∀ b : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m * b) * N : ℕ) : ℂ) / (d : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / ((d / m : ℕ) : ℂ)) ^ b := by
    intro b
    rw [← Complex.exp_nat_mul]
    congr 1
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hkC : ((d / m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdC : (d : ℂ) = (m : ℂ) * ((d / m : ℕ) : ℂ) := by
      exact_mod_cast hdm.symm
    rw [hdC]
    push_cast
    field_simp [hmC, hkC]
  simp_rw [harg]
  exact geom_sum_root_of_unity hk_pos

private lemma cdFun_eq_sum_divisors {d N : ℕ} (hd : 1 ≤ d) :
    cdFun d N =
      ∑ k ∈ d.divisors,
        if k ∣ N then (k : ℂ) * (ArithmeticFunction.moebius (d / k) : ℂ) else 0 := by
  dsimp [cdFun]
  have h1 :
      (∑ a ∈ Finset.range d,
          if Nat.Coprime a d then
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
          else 0) =
        ∑ a ∈ Finset.range d, ∑ m ∈ d.divisors,
          (if m ∣ a then
            (ArithmeticFunction.moebius m : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
          else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : (if Nat.Coprime a d then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0) =
        (if Nat.Coprime a d then (1 : ℂ) else 0) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) := by
      split_ifs <;> simp
    rw [hc, coprime_eq_sum_divisors_moebius hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  have h2 :
      (∑ m ∈ d.divisors, ∑ a ∈ Finset.range d,
          if m ∣ a then
            (ArithmeticFunction.moebius m : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
          else 0) =
        ∑ m ∈ d.divisors,
          (ArithmeticFunction.moebius m : ℂ) *
            (if (d / m) ∣ N then ((d / m : ℕ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsplit :
        (∑ a ∈ Finset.range d,
            if m ∣ a then
              (ArithmeticFunction.moebius m : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
            else 0) =
          (ArithmeticFunction.moebius m : ℂ) *
            ∑ a ∈ Finset.range d,
              if m ∣ a then
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ))
              else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hsplit, cdFun_inner_sum hd hm]
  rw [h2]
  rw [← Nat.sum_divisorsAntidiagonal (fun m k =>
      (ArithmeticFunction.moebius m : ℂ) * (if k ∣ N then (k : ℂ) else 0))]
  rw [Nat.sum_divisorsAntidiagonal' (fun m k =>
      (ArithmeticFunction.moebius m : ℂ) * (if k ∣ N then (k : ℂ) else 0))]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [mul_comm]

private lemma sum_divisors_id_mul_moebius {g : ℕ} (hg : 1 ≤ g) :
    (∑ k ∈ g.divisors, (k : ℤ) * ArithmeticFunction.moebius (g / k)) = (Nat.totient g : ℤ) := by
  have hsum : ∀ n : ℕ, 0 < n → (∑ i ∈ n.divisors, (Nat.totient i : ℤ)) = (n : ℤ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp hsum g hg
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.moebius x * (y : ℤ))] at hinv
  simpa [mul_comm] using hinv

private lemma cdFun_eq_of_squarefree {d N : ℕ} (hd : Squarefree d) (hd1 : 1 ≤ d) :
    cdFun d N =
      (ArithmeticFunction.moebius (d / Nat.gcd d N) : ℂ) * (Nat.totient (Nat.gcd d N) : ℂ) := by
  rw [cdFun_eq_sum_divisors hd1]
  have hd0 : d ≠ 0 := by omega
  let g : ℕ := Nat.gcd d N
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d N
  have hg_pos : 1 ≤ g := by
    have : g ≠ 0 := fun h => hd0 (Nat.gcd_eq_zero_iff.mp h).1
    omega
  have hg0 : g ≠ 0 := by omega
  have hfilter : d.divisors.filter (fun k => k ∣ N) = g.divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hd0 hg_dvd_d]
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hd0, not_false_eq_true, and_true]
    exact ⟨fun h => ⟨h.1, Nat.dvd_gcd h.1 h.2⟩, fun h => ⟨h.1, (Nat.dvd_gcd_iff.mp h.2).2⟩⟩
  rw [← Finset.sum_filter, hfilter]
  have hcop_dg : Nat.Coprime (d / g) g := by
    have hcop_dN : Nat.Coprime (d / g) N := Nat.coprime_div_gcd_of_squarefree hd
    exact hcop_dN.coprime_dvd_right (Nat.gcd_dvd_right d N)
  have hterm : ∀ k ∈ g.divisors,
      (k : ℂ) * (ArithmeticFunction.moebius (d / k) : ℂ) =
        (ArithmeticFunction.moebius (d / g) : ℂ) *
          ((k : ℂ) * (ArithmeticFunction.moebius (g / k) : ℂ)) := by
    intro k hk
    have hk_dvd : k ∣ g := Nat.dvd_of_mem_divisors hk
    have hdiv : d / k = (d / g) * (g / k) := (Nat.div_mul_div hg_dvd_d hk_dvd).symm
    have hcop : Nat.Coprime (d / g) (g / k) := hcop_dg.coprime_dvd_right (Nat.div_dvd_of_dvd hk_dvd)
    have hmu : ArithmeticFunction.moebius (d / k) =
        ArithmeticFunction.moebius (d / g) * ArithmeticFunction.moebius (g / k) := by
      rw [hdiv]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmu]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hid := congrArg (fun z : ℤ => (z : ℂ)) (sum_divisors_id_mul_moebius hg_pos)
  push_cast at hid
  rw [hid]

private lemma bdFun_eq_ofReal_bdReal (d e N : ℕ) :
    bdFun d e N = (bdReal d e N : ℂ) := by
  dsimp [bdFun, bdReal]
  split_ifs with h
  · rw [cdFun_eq_of_squarefree h.1 h.2]
    push_cast
    ring
  · have hmu : ArithmeticFunction.moebius d = 0 := by
      by_cases hsq : Squarefree d
      · have hnot1 : ¬ 1 ≤ d := fun hd1 => h ⟨hsq, hd1⟩
        have hd0 : d = 0 := by omega
        subst hd0
        simp
      · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp [hmu]

/-! ### Part B: Multiplicativity and Prime Values -/

private lemma gcd_mul_of_coprime {d1 d2 x : ℕ} (hcop : Nat.Coprime d1 d2) :
    (d1 * d2).gcd x = d1.gcd x * d2.gcd x := by
  have hiff := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := (d1 * d2).gcd x) hcop).mpr
    (Nat.gcd_dvd_left (d1 * d2) x)
  have h1 : ((d1 * d2).gcd x).gcd d1 = d1.gcd x := by
    rw [Nat.gcd_assoc, Nat.gcd_comm x d1, ← Nat.gcd_assoc,
      Nat.gcd_eq_right (dvd_mul_right d1 d2)]
  have h2 : ((d1 * d2).gcd x).gcd d2 = d2.gcd x := by
    rw [Nat.gcd_assoc, Nat.gcd_comm x d2, ← Nat.gcd_assoc,
      Nat.gcd_eq_right (dvd_mul_left d2 d1)]
  rw [h1, h2] at hiff
  exact hiff.symm

private lemma mul_div_gcd_of_coprime {d1 d2 x : ℕ} (h1 : 1 ≤ d1) (h2 : 1 ≤ d2)
    (hcop : Nat.Coprime d1 d2) :
    (d1 * d2) / (d1 * d2).gcd x = (d1 / d1.gcd x) * (d2 / d2.gcd x) := by
  rw [gcd_mul_of_coprime hcop]
  have hg1 : 0 < d1.gcd x := Nat.gcd_pos_of_pos_left x (by omega)
  have hg2 : 0 < d2.gcd x := Nat.gcd_pos_of_pos_left x (by omega)
  refine Nat.div_eq_of_eq_mul_left (Nat.mul_pos hg1 hg2) ?_
  calc
    d1 * d2 = ((d1 / d1.gcd x) * d1.gcd x) * ((d2 / d2.gcd x) * d2.gcd x) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d1 x),
        Nat.div_mul_cancel (Nat.gcd_dvd_left d2 x)]
    _ = ((d1 / d1.gcd x) * (d2 / d2.gcd x)) * (d1.gcd x * d2.gcd x) := by ring

private lemma bdReal_one (e N : ℕ) : bdReal 1 e N = 1 := by
  simp [bdReal]

private lemma bdReal_mul_of_coprime {d1 d2 e N : ℕ} (h1 : 1 ≤ d1) (h2 : 1 ≤ d2)
    (hs1 : Squarefree d1) (hs2 : Squarefree d2) (hcop : Nat.Coprime d1 d2) :
    bdReal (d1 * d2) e N = bdReal d1 e N * bdReal d2 e N := by
  have hs12 : Squarefree (d1 * d2) := (Nat.squarefree_mul hcop).mpr ⟨hs1, hs2⟩
  have h12 : 1 ≤ d1 * d2 := Nat.mul_pos h1 h2
  dsimp [bdReal]
  simp only [hs1, h1, hs2, h2, hs12, h12, and_self, ↓reduceIte]
  have hge : (d1 * d2).gcd e = d1.gcd e * d2.gcd e := gcd_mul_of_coprime hcop
  have hgn : (d1 * d2).gcd N = d1.gcd N * d2.gcd N := gcd_mul_of_coprime hcop
  have hde : (d1 * d2) / (d1 * d2).gcd e = (d1 / d1.gcd e) * (d2 / d2.gcd e) :=
    mul_div_gcd_of_coprime h1 h2 hcop
  have hdn : (d1 * d2) / (d1 * d2).gcd N = (d1 / d1.gcd N) * (d2 / d2.gcd N) :=
    mul_div_gcd_of_coprime h1 h2 hcop
  have hcop_de : Nat.Coprime (d1 / d1.gcd e) (d2 / d2.gcd e) :=
    hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d1 e))
      |>.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d2 e))
  have hcop_dn : Nat.Coprime (d1 / d1.gcd N) (d2 / d2.gcd N) :=
    hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d1 N))
      |>.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d2 N))
  have hcop_gn : Nat.Coprime (d1.gcd N) (d2.gcd N) :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_left d1 N)
      |>.coprime_dvd_right (Nat.gcd_dvd_left d2 N)
  rw [hde, hdn, hgn]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_de,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dn,
    Nat.totient_mul hcop, Nat.totient_mul hcop_de, Nat.totient_mul hcop_gn]
  push_cast
  ring

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : Nat.Prime p := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩

private lemma bdReal_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (e N : ℕ) :
    bdReal (∏ p ∈ s, p) e N = ∏ p ∈ s, bdReal p e N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bdReal_one]
  | insert p s hps ih =>
    have hp : Nat.Prime p := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    have hprod_pos : 1 ≤ ∏ q ∈ s, q :=
      Finset.prod_pos fun q hq => (hs' q hq).pos
    rw [Finset.prod_insert hps, Finset.prod_insert hps,
      bdReal_mul_of_coprime hp.pos hprod_pos hp.squarefree (squarefree_prod_primes hs') hcop,
      ih hs']

private lemma sqrt_mul_abs_bdReal_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (e N : ℕ) :
    Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ) * |bdReal (∏ p ∈ s, p) e N| =
      ∏ p ∈ s, (Real.sqrt (p : ℝ) * |bdReal p e N|) := by
  rw [bdReal_prod_primes hs]
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Finset.prod_insert hps,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), abs_mul]
    calc
      Real.sqrt (p : ℝ) * Real.sqrt ((∏ x ∈ s, x : ℕ) : ℝ) *
          (|bdReal p e N| * |∏ x ∈ s, bdReal x e N|) =
          (Real.sqrt (p : ℝ) * |bdReal p e N|) *
            (Real.sqrt ((∏ x ∈ s, x : ℕ) : ℝ) * |∏ x ∈ s, bdReal x e N|) := by ring
      _ = (Real.sqrt (p : ℝ) * |bdReal p e N|) *
            ∏ x ∈ s, (Real.sqrt (x : ℝ) * |bdReal x e N|) := by rw [ih hs']

private lemma bdReal_prime_eq {p e N : ℕ} (hp : Nat.Prime p) :
    bdReal p e N =
      if p ∣ e then (if p ∣ N then -1 else 1 / ((p : ℝ) - 1))
      else (if p ∣ N then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)) := by
  have hp1 : 1 ≤ p := hp.pos
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hden : (p : ℝ) - 1 ≠ 0 := by linarith
  have hmu_p : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp
  have hphi_p : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hphi_cast : ((Nat.totient p : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [hphi_p, Nat.cast_sub hp1, Nat.cast_one]
  dsimp [bdReal]
  rw [ite_eq_left ⟨hp.squarefree, hp1⟩, hmu_p]
  by_cases hpe : p ∣ e <;> by_cases hpn : p ∣ N
  · have hge : Nat.gcd p e = p := Nat.gcd_eq_left hpe
    have hgn : Nat.gcd p N = p := Nat.gcd_eq_left hpn
    simp only [hpe, hpn, ↓reduceIte, hge, hgn, Nat.div_self hp1,
      ArithmeticFunction.moebius_apply_one, Nat.totient_one, hphi_cast]
    push_cast
    field_simp [hden]
  · have hge : Nat.gcd p e = p := Nat.gcd_eq_left hpe
    have hgn : Nat.gcd p N = 1 := (hp.coprime_iff_not_dvd.mpr hpn).gcd_eq_one
    simp only [hpe, hpn, ↓reduceIte, hge, hgn, Nat.div_self hp1, Nat.div_one,
      ArithmeticFunction.moebius_apply_one, hmu_p, hphi_cast]
    field_simp [hden]
    ring
  · have hge : Nat.gcd p e = 1 := (hp.coprime_iff_not_dvd.mpr hpe).gcd_eq_one
    have hgn : Nat.gcd p N = p := Nat.gcd_eq_left hpn
    simp only [hpe, hpn, ↓reduceIte, hge, hgn, Nat.div_self hp1, Nat.div_one,
      ArithmeticFunction.moebius_apply_one, hmu_p, hphi_cast]
    field_simp [hden]
    ring
  · have hge : Nat.gcd p e = 1 := (hp.coprime_iff_not_dvd.mpr hpe).gcd_eq_one
    have hgn : Nat.gcd p N = 1 := (hp.coprime_iff_not_dvd.mpr hpn).gcd_eq_one
    simp only [hpe, hpn, ↓reduceIte, hge, hgn, Nat.div_one, hmu_p, Nat.totient_one, hphi_cast]
    field_simp [hden]
    ring

private lemma abs_bdReal_prime_le_one {p e N : ℕ} (hp : Nat.Prime p) :
    |bdReal p e N| ≤ 1 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have h2 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  rw [bdReal_prime_eq hp]
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ h1 (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ h1 (by positivity)
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ h2 (by positivity)

private lemma norm_bdFun_le_one (d e N : ℕ) : ‖bdFun d e N‖ ≤ 1 := by
  rw [bdFun_eq_ofReal_bdReal, Complex.norm_real, Real.norm_eq_abs]
  by_cases hd : Squarefree d ∧ 1 ≤ d
  · have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd.1
    have hp_mem : ∀ p ∈ d.primeFactors, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactors hp
    have hval := bdReal_prod_primes hp_mem e N
    rw [hprod] at hval
    rw [hval, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun p _ => abs_nonneg _)
      (fun p hp => abs_bdReal_prime_le_one (hp_mem p hp))
  · have hzero : bdReal d e N = 0 := by simp [bdReal, hd]
    rw [hzero, abs_zero]
    norm_num

/-! ### Part C: Summability of `aTerm`, `bTerm`, and `bdFun` -/

private lemma aTerm_nonneg (n : ℕ) : 0 ≤ aTerm n := by
  dsimp [aTerm]
  split_ifs <;> positivity

private lemma bTerm_nonneg (n : ℕ) : 0 ≤ bTerm n := by
  dsimp [bTerm]
  split_ifs with hn
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  · norm_num

private lemma bTerm_le_aTerm (n : ℕ) : bTerm n ≤ aTerm n := by
  dsimp [bTerm, aTerm]
  split_ifs with hn
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hle : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos hle
  · rfl

private lemma summable_aTerm : Summable aTerm := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le aTerm_nonneg (fun n => ?_) (hp.mul_left 4)
  dsimp [aTerm]
  split_ifs with hn
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have hsq : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hpow : Real.sqrt (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_sub hn0]
      norm_num
    calc
      Real.sqrt (n : ℝ) / ((n : ℝ) - 1) ^ 2 ≤
          Real.sqrt (n : ℝ) / ((n : ℝ) ^ 2 / 4) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsq
      _ = 4 * (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by ring
      _ = 4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  · positivity

private lemma summable_bTerm : Summable bTerm :=
  Summable.of_nonneg_of_le bTerm_nonneg bTerm_le_aTerm summable_aTerm

private lemma sum_primes_le_exp_aTerm {Qset : Finset ℕ} :
    (∏ p ∈ Qset, (1 + aTerm p)) ≤ Real.exp sA := by
  have h1 : ∀ p ∈ Qset, 1 + aTerm p ≤ Real.exp (aTerm p) :=
    fun p _ => (add_comm 1 (aTerm p)).le.trans (Real.add_one_le_exp (aTerm p))
  have hprod : (∏ p ∈ Qset, (1 + aTerm p)) ≤ ∏ p ∈ Qset, Real.exp (aTerm p) :=
    Finset.prod_le_prod₀ (fun p _ => by linarith [aTerm_nonneg p]) h1
  rw [← Real.exp_sum] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  exact summable_aTerm.sum_le_tsum Qset (fun n _ => aTerm_nonneg n)

private lemma sum_primes_le_exp_bTerm {Qset : Finset ℕ} :
    (∏ p ∈ Qset, (1 + bTerm p)) ≤ Real.exp sB := by
  have h1 : ∀ p ∈ Qset, 1 + bTerm p ≤ Real.exp (bTerm p) :=
    fun p _ => (add_comm 1 (bTerm p)).le.trans (Real.add_one_le_exp (bTerm p))
  have hprod : (∏ p ∈ Qset, (1 + bTerm p)) ≤ ∏ p ∈ Qset, Real.exp (bTerm p) :=
    Finset.prod_le_prod₀ (fun p _ => by linarith [bTerm_nonneg p]) h1
  rw [← Real.exp_sum] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  exact summable_bTerm.sum_le_tsum Qset (fun n _ => bTerm_nonneg n)

private lemma prod_primes_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
  intro s1 hs1 s2 hs2 heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hs1 hs2
  have h1 := Nat.primeFactors_prod (fun p hp => hP p (hs1 hp))
  have h2 := Nat.primeFactors_prod (fun p hp => hP p (hs2 hp))
  rw [← h1, ← h2]
  exact congrArg Nat.primeFactors heq

private lemma sum_range_sqrt_abs_bdReal_le_prod {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) {M : ℕ}
    (hM : ∀ d ∈ Finset.range M, Squarefree d → 1 ≤ d → d.primeFactors ⊆ P) (e N : ℕ) :
    (∑ d ∈ Finset.range M, Real.sqrt (d : ℝ) * |bdReal d e N|) ≤
      ∏ p ∈ P, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|) := by
  classical
  let D := P.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p)
  let R := (Finset.range M).filter (fun d => Squarefree d ∧ 1 ≤ d)
  have hsumR :
      (∑ d ∈ Finset.range M, Real.sqrt (d : ℝ) * |bdReal d e N|) =
        ∑ d ∈ R, Real.sqrt (d : ℝ) * |bdReal d e N| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : Squarefree d ∧ 1 ≤ d
    · rw [ite_eq_left h]
    · have hz : bdReal d e N = 0 := by simp [bdReal, h]
      rw [ite_eq_right h, hz, abs_zero, mul_zero]
  have hRD : R ⊆ D := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    rw [Finset.mem_image]
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (hM d (Finset.mem_range.mpr hd.1) hd.2.1 hd.2.2),
      Nat.prod_primeFactors_of_squarefree hd.2.1⟩
  have hleD :
      (∑ d ∈ R, Real.sqrt (d : ℝ) * |bdReal d e N|) ≤
        ∑ d ∈ D, Real.sqrt (d : ℝ) * |bdReal d e N| :=
    Finset.sum_le_sum_of_subset_of_nonneg hRD (fun _ _ _ => by positivity)
  have hsumD :
      (∑ d ∈ D, Real.sqrt (d : ℝ) * |bdReal d e N|) =
        ∏ p ∈ P, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|) := by
    rw [Finset.sum_image (by
      intro s1 hs1 s2 hs2 heq
      exact prod_primes_injOn hP hs1 hs2 heq)]
    have hcongr :
        (∑ s ∈ P.powerset, Real.sqrt ((∏ p ∈ s, p : ℕ) : ℝ) * |bdReal (∏ p ∈ s, p) e N|) =
          ∑ s ∈ P.powerset, ∏ p ∈ s, (Real.sqrt (p : ℝ) * |bdReal p e N|) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      exact sqrt_mul_abs_bdReal_prod_primes (fun p hp => hP p (Finset.mem_powerset.mp hs hp)) e N
    rw [hcongr, ← Finset.prod_one_add]
  linarith

private lemma summable_sqrt_abs_bdReal {e N : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    Summable (fun d : ℕ => Real.sqrt (d : ℝ) * |bdReal d e N|) := by
  let Q0 := (N * e).primeFactors
  let C0 : ℝ := (∏ p ∈ Q0, (1 + Real.sqrt (p : ℝ))) * Real.exp sA
  refine summable_of_sum_range_le (c := C0) (fun _ => by positivity) (fun M => ?_)
  let P := Q0 ∪ (Finset.range M).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpQ | hpR
    · exact Nat.prime_of_mem_primeFactors hpQ
    · exact (Finset.mem_filter.mp hpR).2
  have hM : ∀ d ∈ Finset.range M, Squarefree d → 1 ≤ d → d.primeFactors ⊆ P := by
    intro d hd _ hd1 p hp
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      Nat.prime_of_mem_primeFactors hp⟩)
    exact lt_of_le_of_lt (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp))
      (Finset.mem_range.mp hd)
  have hle1 := sum_range_sqrt_abs_bdReal_le_prod hP hM e N
  have hQ0_sub : Q0 ⊆ P := Finset.subset_union_left
  rw [← Finset.prod_sdiff hQ0_sub] at hle1
  have hpart1 :
      (∏ p ∈ Q0, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|)) ≤
        ∏ p ∈ Q0, (1 + Real.sqrt (p : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have habs := abs_bdReal_prime_le_one (e := e) (N := N) hprime
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hpart2 :
      (∏ p ∈ P \ Q0, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|)) ≤ Real.exp sA := by
    have hcongr :
        (∏ p ∈ P \ Q0, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|)) =
          ∏ p ∈ P \ Q0, (1 + aTerm p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_mem := Finset.mem_sdiff.mp hp
      have hprime := hP p hp_mem.1
      have hnot_dvd : ¬ (p ∣ N * e) := by
        intro hdvd
        exact hp_mem.2 (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, Nat.mul_ne_zero (by omega) (by omega)⟩)
      have hne : ¬ (p ∣ e) := fun h => hnot_dvd (dvd_mul_of_dvd_right h N)
      have hnn : ¬ (p ∣ N) := fun h => hnot_dvd (dvd_mul_of_dvd_left h e)
      have hval := bdReal_prime_eq (e := e) (N := N) hprime
      rw [ite_eq_right hne, ite_eq_right hnn] at hval
      have habs : |bdReal p e N| = 1 / ((p : ℝ) - 1) ^ 2 := by
        rw [hval, abs_neg, abs_of_nonneg (by positivity)]
      have h2p : 2 ≤ p := hprime.two_le
      simp only [aTerm, ite_eq_left h2p, habs]
      ring
    rw [hcongr]
    exact sum_primes_le_exp_aTerm
  calc
    (∑ d ∈ Finset.range M, Real.sqrt (d : ℝ) * |bdReal d e N|) ≤
        (∏ p ∈ P \ Q0, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|)) *
          (∏ p ∈ Q0, (1 + Real.sqrt (p : ℝ) * |bdReal p e N|)) := hle1
    _ ≤ Real.exp sA * (∏ p ∈ Q0, (1 + Real.sqrt (p : ℝ))) :=
      mul_le_mul hpart2 hpart1 (by positivity) (by positivity)
    _ = C0 := by ring

private lemma summable_norm_bdFun {e N : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    Summable (fun d : ℕ => ‖bdFun d e N‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
    (summable_sqrt_abs_bdReal hN he)
  rw [bdFun_eq_ofReal_bdReal, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [bdReal]
  · have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq : 1 ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hdR
    calc
      |bdReal d e N| = 1 * |bdReal d e N| := (one_mul _).symm
      _ ≤ Real.sqrt (d : ℝ) * |bdReal d e N| :=
        mul_le_mul_of_nonneg_right hsq (abs_nonneg _)

/-! ### Part D: Euler product identity -/

private lemma sum_D_eq_prod_P {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (e N : ℕ) :
    (∑ d ∈ P.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p), bdReal d e N) =
      ∏ p ∈ P, (1 + bdReal p e N) := by
  rw [Finset.sum_image (fun s1 hs1 s2 hs2 heq => prod_primes_injOn hP hs1 hs2 heq)]
  have hcongr :
      (∑ s ∈ P.powerset, bdReal (∏ p ∈ s, p) e N) =
        ∑ s ∈ P.powerset, ∏ p ∈ s, bdReal p e N :=
    Finset.sum_congr rfl fun s hs =>
      bdReal_prod_primes (fun p hp => hP p (Finset.mem_powerset.mp hs hp)) e N
  rw [hcongr, ← Finset.prod_one_add]

private lemma tendsto_sum_D_bdReal {e N : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    Filter.Tendsto
      (fun X : ℕ =>
        ∑ d ∈ ((Finset.range X).filter Nat.Prime).powerset.image
          (fun s : Finset ℕ => ∏ p ∈ s, p), bdReal d e N)
      Filter.atTop (nhds (∑' d : ℕ, bdReal d e N)) := by
  have hnorm_eq : (fun d : ℕ => |bdReal d e N|) = (fun d : ℕ => ‖bdFun d e N‖) := by
    ext d
    rw [bdFun_eq_ofReal_bdReal, Complex.norm_real, Real.norm_eq_abs]
  have hsum_abs : Summable (fun d : ℕ => |bdReal d e N|) := by
    rw [hnorm_eq]
    exact summable_norm_bdFun hN he
  have hsum : Summable (fun d : ℕ => bdReal d e N) := Summable.of_abs hsum_abs
  have hlim1 :
      Filter.Tendsto (fun X : ℕ => ∑ d ∈ Finset.range X, bdReal d e N)
        Filter.atTop (nhds (∑' d : ℕ, bdReal d e N)) :=
    hsum.hasSum.tendsto_sum_nat
  have hlim_abs :
      Filter.Tendsto (fun X : ℕ => ∑' d : ℕ, |bdReal d e N| - ∑ d ∈ Finset.range X, |bdReal d e N|)
        Filter.atTop (nhds 0) := by
    have h1 := hsum_abs.hasSum.tendsto_sum_nat
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' d : ℕ, |bdReal d e N|)).sub h1
  have hdiff_le : ∀ X : ℕ,
      ‖(∑ d ∈ ((Finset.range X).filter Nat.Prime).powerset.image
          (fun s : Finset ℕ => ∏ p ∈ s, p), bdReal d e N) -
        ∑ d ∈ Finset.range X, bdReal d e N‖ ≤
        ∑' d : ℕ, |bdReal d e N| - ∑ d ∈ Finset.range X, |bdReal d e N| := by
    intro X
    let P_X := (Finset.range X).filter Nat.Prime
    let D_X := P_X.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p)
    let R_X := (Finset.range X).filter (fun d => Squarefree d ∧ 1 ≤ d)
    have hsumR : (∑ d ∈ Finset.range X, bdReal d e N) = ∑ d ∈ R_X, bdReal d e N := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : Squarefree d ∧ 1 ≤ d
      · rw [ite_eq_left h]
      · have hz : bdReal d e N = 0 := by simp [bdReal, h]
        rw [ite_eq_right h, hz]
    have hRD : R_X ⊆ D_X := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      rw [Finset.mem_image]
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (fun p hp => ?_),
        Nat.prod_primeFactors_of_squarefree hd.2.1⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hd.1,
        Nat.prime_of_mem_primeFactors hp⟩
    rw [hsumR, ← Finset.sum_sdiff hRD, add_sub_cancel_right, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdisj : Disjoint (Finset.range X) (D_X \ R_X) := by
      rw [Finset.disjoint_left]
      intro d hdX hdDR
      rw [Finset.mem_sdiff] at hdDR
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hdDR.1
      have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
      have hsq : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hsP
      have h1 : 1 ≤ ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hsP p hp).pos
      exact hdDR.2 (Finset.mem_filter.mpr ⟨hdX, hsq, h1⟩)
    have hunion := hsum_abs.sum_le_tsum (Finset.range X ∪ (D_X \ R_X)) (fun _ _ => abs_nonneg _)
    rw [Finset.sum_union hdisj] at hunion
    linarith
  have hdiff0 :
      Filter.Tendsto
        (fun X : ℕ =>
          (∑ d ∈ ((Finset.range X).filter Nat.Prime).powerset.image
              (fun s : Finset ℕ => ∏ p ∈ s, p), bdReal d e N) -
            ∑ d ∈ Finset.range X, bdReal d e N)
        Filter.atTop (nhds 0) :=
    squeeze_zero_norm hdiff_le hlim_abs
  simpa using hdiff0.add hlim1

private lemma locTerm_pos {e N : ℕ} (heven : Even (N * e)) (p : ℕ) :
    0 < locTerm e N p := by
  dsimp [locTerm]
  split_ifs with hp hdvd
  · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  · have h2 : 2 ∣ N * e := even_iff_two_dvd.mp heven
    have hp2 : p ≠ 2 := fun h => hdvd (h ▸ h2)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by
        have := hp.two_le
        omega
      exact_mod_cast this
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

private lemma summable_log_locTerm {e N : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    Summable (fun p : ℕ => Real.log (locTerm e N p)) := by
  have hinv2 : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 8
  refine Summable.of_norm_bounded_eventually_nat hinv2 ?_
  filter_upwards [Filter.eventually_ge_atTop (N * e + 3)] with p hpB
  rw [Real.norm_eq_abs]
  have hp3 : 3 ≤ p := by omega
  have hnot_dvd : ¬ (p ∣ N * e) := by
    intro h
    have := Nat.le_of_dvd (Nat.mul_pos hN he) h
    omega
  dsimp [locTerm]
  by_cases hp : Nat.Prime p
  · rw [ite_eq_left hp, ite_eq_right hnot_dvd]
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hsub : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hval_pos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    have hval_le : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    rw [abs_of_nonpos (Real.log_nonpos hval_pos.le hval_le)]
    have hlog := Real.one_sub_inv_le_log_of_pos hval_pos
    have hinv : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 = 1 / (((p : ℝ) - 1) ^ 2 - 1) := by
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : ((p : ℝ) - 1) ^ 2 - 1 ≠ 0 := by nlinarith
      have h3 : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 ≠ 0 := hval_pos.ne'
      field_simp [h1, h2, h3]
      ring
    have hbd : 1 / (((p : ℝ) - 1) ^ 2 - 1) ≤ (8 : ℝ) * (1 / (p : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    linarith
  · rw [ite_eq_right hp, Real.log_one, abs_zero]
    positivity

private lemma tendsto_prod_P_sbeFun {e N : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    Filter.Tendsto
      (fun X : ℕ => ∏ p ∈ (Finset.range X).filter Nat.Prime, (1 + bdReal p e N))
      Filter.atTop (nhds (sbeFun e N)) := by
  by_cases hcop : Nat.Coprime e N
  · by_cases heven : Even (N * e)
    · have hsum_log := summable_log_locTerm (e := e) (N := N) hN he
      have hexp_hasProd :
          HasProd (fun p : ℕ => Real.exp (Real.log (locTerm e N p)))
            (Real.exp (∑' p : ℕ, Real.log (locTerm e N p))) :=
        hsum_log.hasSum.rexp
      have hloc_hasProd :
          HasProd (locTerm e N) (Real.exp (∑' p : ℕ, Real.log (locTerm e N p))) := by
        have heq : (fun p : ℕ => Real.exp (Real.log (locTerm e N p))) = locTerm e N := by
          ext p
          exact Real.exp_log (locTerm_pos heven p)
        rwa [heq] at hexp_hasProd
      have hsbe_eq : sbeFun e N = Real.exp (∑' p : ℕ, Real.log (locTerm e N p)) := by
        have htprod := hloc_hasProd.tprod_eq
        dsimp [sbeFun]
        rw [ite_eq_left ⟨hcop, heven⟩]
        refine Eq.trans ?_ htprod
        refine congrArg tprod (funext fun p => ?_)
        dsimp [locTerm]
        split_ifs <;> rfl
      rw [hsbe_eq]
      have hlim_sum :
          Filter.Tendsto (fun X : ℕ => ∑ p ∈ Finset.range X, Real.log (locTerm e N p))
            Filter.atTop (nhds (∑' p : ℕ, Real.log (locTerm e N p))) :=
        hsum_log.hasSum.tendsto_sum_nat
      have hlim_exp := Real.continuous_exp.continuousAt.tendsto.comp hlim_sum
      refine hlim_exp.congr fun X => ?_
      dsimp only [Function.comp_def]
      rw [Real.exp_sum]
      have h1 :
          (∏ p ∈ Finset.range X, Real.exp (Real.log (locTerm e N p))) =
            ∏ p ∈ Finset.range X, locTerm e N p := by
        refine Finset.prod_congr rfl fun p _ => Real.exp_log (locTerm_pos heven p)
      rw [h1, Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp [locTerm]
      by_cases hp : Nat.Prime p
      · have hmul_dvd : p ∣ N * e ↔ p ∣ N ∨ p ∣ e := hp.dvd_mul
        have hnot_both : ¬ (p ∣ e ∧ p ∣ N) := fun ⟨hpe, hpn⟩ =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpe hpn)
        rw [ite_eq_left hp, ite_eq_left hp, bdReal_prime_eq hp]
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hden : (p : ℝ) - 1 ≠ 0 := by linarith
        by_cases hpe : p ∣ e <;> by_cases hpn : p ∣ N
        · exact False.elim (hnot_both ⟨hpe, hpn⟩)
        · have hd : p ∣ N * e := hmul_dvd.mpr (Or.inr hpe)
          rw [ite_eq_left hd, ite_eq_left hpe, ite_eq_right hpn]
          field_simp [hden]
          ring
        · have hd : p ∣ N * e := hmul_dvd.mpr (Or.inl hpn)
          rw [ite_eq_left hd, ite_eq_right hpe, ite_eq_left hpn]
          field_simp [hden]
          ring
        · have hnd : ¬ (p ∣ N * e) := fun h => by
            rcases hmul_dvd.mp h with h1 | h2
            · exact hpn h1
            · exact hpe h2
          rw [ite_eq_right hnd, ite_eq_right hpe, ite_eq_right hpn]
          ring
      · rw [ite_eq_right hp, ite_eq_right hp]
    · have hsbe0 : sbeFun e N = 0 := by
        dsimp [sbeFun]
        rw [ite_eq_right (fun h => heven h.2)]
      rw [hsbe0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with X hX
      have h2mem : 2 ∈ (Finset.range X).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
      have hndvd : ¬ (2 ∣ N * e) := fun h => heven (even_iff_two_dvd.mpr h)
      have h2e : ¬ (2 ∣ e) := fun h => hndvd (dvd_mul_of_dvd_right h N)
      have h2n : ¬ (2 ∣ N) := fun h => hndvd (dvd_mul_of_dvd_left h e)
      have hbd2 : 1 + bdReal 2 e N = 0 := by
        rw [bdReal_prime_eq Nat.prime_two, ite_eq_right h2e, ite_eq_right h2n]
        norm_num
      exact (Finset.prod_eq_zero h2mem hbd2).symm
  · have hsbe0 : sbeFun e N = 0 := by
      dsimp [sbeFun]
      rw [ite_eq_right (fun h => hcop h.1)]
    rw [hsbe0]
    let g := Nat.gcd e N
    have hg0 : g ≠ 0 := fun h => by
      have : e = 0 := (Nat.gcd_eq_zero_iff.mp h).1
      omega
    have hg1 : g ≠ 1 := hcop
    let p0 := g.minFac
    have hp0 : Nat.Prime p0 := Nat.minFac_prime hg1
    have hp0_dvd : p0 ∣ g := Nat.minFac_dvd g
    have hp0_e : p0 ∣ e := hp0_dvd.trans (Nat.gcd_dvd_left e N)
    have hp0_N : p0 ∣ N := hp0_dvd.trans (Nat.gcd_dvd_right e N)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (p0 + 1)] with X hX
    have hmem : p0 ∈ (Finset.range X).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp0⟩
    have hbd : 1 + bdReal p0 e N = 0 := by
      rw [bdReal_prime_eq hp0, ite_eq_left hp0_e, ite_eq_left hp0_N]
      norm_num
    exact (Finset.prod_eq_zero hmem hbd).symm

private lemma tsum_bdFun_eq_sbeFun {e N : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    (∑' d : ℕ, bdFun d e N) = (sbeFun e N : ℂ) := by
  have hreal : (∑' d : ℕ, bdReal d e N) = sbeFun e N := by
    have hlimD := tendsto_sum_D_bdReal hN he
    have hlimP := tendsto_prod_P_sbeFun hN he (e := e) (N := N)
    have heq :
        (fun X : ℕ =>
          ∑ d ∈ ((Finset.range X).filter Nat.Prime).powerset.image
            (fun s : Finset ℕ => ∏ p ∈ s, p), bdReal d e N) =
        (fun X : ℕ => ∏ p ∈ (Finset.range X).filter Nat.Prime, (1 + bdReal p e N)) := by
      ext X
      exact sum_D_eq_prod_P (fun p hp => (Finset.mem_filter.mp hp).2) e N
    rw [heq] at hlimD
    exact tendsto_nhds_unique hlimD hlimP
  have hcast : (∑' d : ℕ, bdFun d e N) = ∑' d : ℕ, (bdReal d e N : ℂ) := by
    congr 1
    ext d
    exact bdFun_eq_ofReal_bdReal d e N
  rw [hcast, ← Complex.ofReal_tsum, hreal]

/-! ### Part E: Uniform tail bound -/

private lemma prod_primes_dvd_of_forall_dvd {t : Finset ℕ} {n : ℕ}
    (ht : ∀ p ∈ t, Nat.Prime p) (hdvd : ∀ p ∈ t, p ∣ n) :
    (∏ p ∈ t, p) ∣ n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : Nat.Prime p := ht p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih hs (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma one_add_log_le_three_log {Y : ℝ} (hY : 2 ≤ Y) :
    1 + Real.log Y ≤ 3 * Real.log Y := by
  have h3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hlog4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h3
  have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  linarith

private lemma prod_ite_zero_eq {ι : Type*} (t : Finset ι) (P : ι → Prop) [DecidablePred P]
    (f : ι → ℝ) :
    (∏ i ∈ t, if P i then f i else 0) = if ∀ i ∈ t, P i then ∏ i ∈ t, f i else 0 := by
  by_cases h : ∀ i ∈ t, P i
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i hi => ite_eq_left (h i hi)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hni⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hni)

private lemma tail_finite_bound {N : ℕ} {Q Y : ℝ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hY : 2 ≤ Y) (M : ℕ) :
    (∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
        (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0)) ≤
      constC * Q ^ (-(1 / 2 : ℝ)) * Real.log Y * (5 : ℝ) ^ (N.primeFactors.card) := by
  classical
  let P := N.primeFactors ∪ (Finset.range M).filter Nat.Prime
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpN | hpR
    · exact Nat.prime_of_mem_primeFactors hpN
    · exact (Finset.mem_filter.mp hpR).2
  have hNsubP : N.primeFactors ⊆ P := Finset.subset_union_left
  let Qset := P \ N.primeFactors
  have hQset : ∀ p ∈ Qset, Nat.Prime p := fun p hp => hP p (Finset.sdiff_subset hp)
  have hM : ∀ d ∈ Finset.range M, Squarefree d → 1 ≤ d → d.primeFactors ⊆ P := by
    intro d hd _ hd1 p hp
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      Nat.prime_of_mem_primeFactors hp⟩)
    exact lt_of_le_of_lt (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp))
      (Finset.mem_range.mp hd)
  have hQ_pos : 0 < Q := by linarith
  have hQrpow : Q ^ (-(1 / 2 : ℝ)) = (Real.sqrt Q)⁻¹ := by
    rw [Real.rpow_neg hQ_pos.le, Real.sqrt_eq_rpow]
  let PhiA : Finset ℕ → ℝ := fun A =>
    (∏ p ∈ A, (1 + Real.sqrt (p : ℝ)) / (p : ℝ)) *
      (∏ p ∈ N.primeFactors \ A, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)))
  let PsiQ : ℕ → ℝ := fun q =>
    (1 / (q : ℝ)) * ∏ p ∈ Qset, (1 + if p ∣ q then Real.sqrt (p : ℝ) / ((p : ℝ) - 1) else 0)
  let EA : ℝ := ∏ p ∈ Qset, (1 + aTerm p)
  have hEA_nonneg : 0 ≤ EA := Finset.prod_nonneg fun p _ => by linarith [aTerm_nonneg p]
  have hPhiA_nonneg : ∀ A : Finset ℕ, 0 ≤ PhiA A := by
    intro A
    refine mul_nonneg (Finset.prod_nonneg fun p _ => by positivity)
      (Finset.prod_nonneg fun p hp => ?_)
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hPsiQ_nonneg : ∀ q : ℕ, 0 ≤ PsiQ q := by
    intro q
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => ?_)
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hQset p hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    split_ifs <;> positivity
  have hinner_e : ∀ e' ∈ Finset.Icc 1 (Nat.floor Y),
      (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0) ≤
        Q ^ (-(1 / 2 : ℝ)) * (EA * (PhiA (N.primeFactors.filter (fun p => p ∣ e')) *
          PsiQ (e' / ∏ p ∈ N.primeFactors.filter (fun p => p ∣ e'), p))) := by
    intro e' he'
    have he'_ge : 1 ≤ e' := (Finset.mem_Icc.mp he').1
    have hrankin :
        (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0) ≤
          Q ^ (-(1 / 2 : ℝ)) * ∑ d ∈ Finset.range M, Real.sqrt (d : ℝ) * |bdReal d e' N| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      split_ifs with hQd
      · rw [bdFun_eq_ofReal_bdReal, Complex.norm_real, Real.norm_eq_abs]
        have hsqrt : 1 ≤ Q ^ (-(1 / 2 : ℝ)) * Real.sqrt (d : ℝ) := by
          rw [hQrpow]
          have hsqle : Real.sqrt Q ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hQd.le
          have hsqpos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
          rw [inv_mul_eq_div, one_le_div hsqpos]
          exact hsqle
        calc
          |bdReal d e' N| = 1 * |bdReal d e' N| := (one_mul _).symm
          _ ≤ (Q ^ (-(1 / 2 : ℝ)) * Real.sqrt (d : ℝ)) * |bdReal d e' N| :=
            mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
          _ = Q ^ (-(1 / 2 : ℝ)) * (Real.sqrt (d : ℝ) * |bdReal d e' N|) := by ring
      · positivity
    have hprod_bound := (sum_range_sqrt_abs_bdReal_le_prod hP hM e' N)
    rw [← Finset.prod_sdiff hNsubP] at hprod_bound
    let A := N.primeFactors.filter (fun p => p ∣ e')
    let k := ∏ p ∈ A, p
    let q' := e' / k
    have hA_prime : ∀ p ∈ A, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)
    have hA_dvd : ∀ p ∈ A, p ∣ e' := fun p hp => (Finset.mem_filter.mp hp).2
    have hk_dvd : k ∣ e' := prod_primes_dvd_of_forall_dvd hA_prime hA_dvd
    have hk_pos : 1 ≤ k := Finset.prod_pos fun p hp => (hA_prime p hp).pos
    have hkq : k * q' = e' := Nat.mul_div_cancel' hk_dvd
    have he'R : (e' : ℝ) = (∏ p ∈ A, (p : ℝ)) * (q' : ℝ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hkq
      dsimp [k] at hcast
      push_cast at hcast
      exact hcast.symm
    have hN_part :
        (1 / (e' : ℝ)) * (∏ p ∈ N.primeFactors, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) =
          (1 / (q' : ℝ)) * PhiA A := by
      have hA_sub : A ⊆ N.primeFactors := Finset.filter_subset _ _
      rw [← Finset.prod_sdiff hA_sub, he'R]
      have hinv_prod : 1 / ((∏ p ∈ A, (p : ℝ)) * (q' : ℝ)) =
          (1 / (q' : ℝ)) * ∏ p ∈ A, (1 / (p : ℝ)) := by
        rw [one_div, mul_inv, mul_comm, ← Finset.prod_inv_distrib]
        simp only [one_div]
      have hprodA :
          (∏ p ∈ A, (1 / (p : ℝ))) * (∏ p ∈ A, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) =
            ∏ p ∈ A, (1 + Real.sqrt (p : ℝ)) / (p : ℝ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_prime := hA_prime p hp
        have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors (hA_sub hp)
        have hpe' : p ∣ e' := hA_dvd p hp
        have hval := bdReal_prime_eq (e := e') (N := N) hp_prime
        rw [ite_eq_left hpe', ite_eq_left hpN] at hval
        rw [hval, abs_neg, abs_one, mul_one]
        ring
      have hprod_sdiff :
          (∏ p ∈ N.primeFactors \ A, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) =
            ∏ p ∈ N.primeFactors \ A, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_mem := Finset.mem_sdiff.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem.1
        have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem.1
        have hne' : ¬ (p ∣ e') := fun h => hp_mem.2 (Finset.mem_filter.mpr ⟨hp_mem.1, h⟩)
        have hval := bdReal_prime_eq (e := e') (N := N) hp_prime
        rw [ite_eq_right hne', ite_eq_left hpN] at hval
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [hval, abs_of_nonneg (by positivity)]
        ring
      rw [hinv_prod, hprod_sdiff]
      calc
        (1 / (q' : ℝ)) * (∏ p ∈ A, 1 / (p : ℝ)) *
            ((∏ p ∈ N.primeFactors \ A, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) *
              (∏ p ∈ A, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|))) =
            (1 / (q' : ℝ)) *
              (((∏ p ∈ A, 1 / (p : ℝ)) * (∏ p ∈ A, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|))) *
                (∏ p ∈ N.primeFactors \ A, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)))) := by ring
        _ = (1 / (q' : ℝ)) * PhiA A := by rw [hprodA]
    have hQ_part :
        (∏ p ∈ Qset, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) ≤
          EA * ∏ p ∈ Qset, (1 + if p ∣ q' then Real.sqrt (p : ℝ) / ((p : ℝ) - 1) else 0) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hp_mem := Finset.mem_sdiff.mp hp
      have hp_prime := hP p hp_mem.1
      have hnpN : ¬ (p ∣ N) := fun h =>
        hp_mem.2 (Nat.mem_primeFactors.mpr ⟨hp_prime, h, by omega⟩)
      have hp_cop_k : Nat.Coprime p k :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp_prime (hA_prime q hq)).mpr
            (fun heq => hp_mem.2 (heq ▸ Finset.filter_subset _ _ hq))
      have hdvd_iff : p ∣ e' ↔ p ∣ q' := by
        rw [← hkq]
        exact hp_cop_k.dvd_mul_left
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have ha_eq : aTerm p = Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 := ite_eq_left hp2
      by_cases hpe' : p ∣ e'
      · have hpq' : p ∣ q' := hdvd_iff.mp hpe'
        have hval := bdReal_prime_eq (e := e') (N := N) hp_prime
        rw [ite_eq_left hpe', ite_eq_right hnpN] at hval
        rw [hval, abs_of_nonneg (by positivity), ite_eq_left hpq', ha_eq, mul_one_div]
        have ha_nonneg : 0 ≤ Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
        have hb_nonneg : 0 ≤ 1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := by positivity
        exact le_mul_of_one_le_left hb_nonneg (by linarith)
      · have hnpq' : ¬ (p ∣ q') := fun h => hpe' (hdvd_iff.mpr h)
        have hval := bdReal_prime_eq (e := e') (N := N) hp_prime
        rw [ite_eq_right hpe', ite_eq_right hnpN] at hval
        rw [hval, abs_neg, abs_of_nonneg (by positivity), ite_eq_right hnpq', ha_eq]
        ring_nf
        rfl
    have hcomb :
        (1 / (e' : ℝ)) * (∏ p ∈ Qset, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) *
            (∏ p ∈ N.primeFactors, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) ≤
          EA * (PhiA A * PsiQ q') := by
      calc
        (1 / (e' : ℝ)) * (∏ p ∈ Qset, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) *
            (∏ p ∈ N.primeFactors, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) =
            (∏ p ∈ Qset, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) *
              ((1 / (e' : ℝ)) * (∏ p ∈ N.primeFactors, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|))) := by
          ring
        _ ≤ (EA * ∏ p ∈ Qset, (1 + if p ∣ q' then Real.sqrt (p : ℝ) / ((p : ℝ) - 1) else 0)) *
              ((1 / (q' : ℝ)) * PhiA A) := by
          rw [hN_part]
          exact mul_le_mul_of_nonneg_right hQ_part (mul_nonneg (by positivity) (hPhiA_nonneg A))
        _ = EA * (PhiA A * PsiQ q') := by dsimp [PsiQ]; ring
    calc
      (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0) ≤
          (1 / (e' : ℝ)) *
            (Q ^ (-(1 / 2 : ℝ)) *
              ((∏ p ∈ Qset, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) *
                (∏ p ∈ N.primeFactors, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)))) := by
        refine mul_le_mul_of_nonneg_left (hrankin.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = Q ^ (-(1 / 2 : ℝ)) *
            ((1 / (e' : ℝ)) * (∏ p ∈ Qset, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|)) *
              (∏ p ∈ N.primeFactors, (1 + Real.sqrt (p : ℝ) * |bdReal p e' N|))) := by ring
      _ ≤ Q ^ (-(1 / 2 : ℝ)) * (EA * (PhiA A * PsiQ q')) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hsum_e :
      (∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
          (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0)) ≤
        Q ^ (-(1 / 2 : ℝ)) * EA *
          ((∑ A ∈ N.primeFactors.powerset, PhiA A) *
            (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q)) := by
    have hstep1 := Finset.sum_le_sum hinner_e
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hstep1
    let fMap : ℕ → Finset ℕ × ℕ := fun e' =>
      (N.primeFactors.filter (fun p => p ∣ e'),
        e' / ∏ p ∈ N.primeFactors.filter (fun p => p ∣ e'), p)
    have himg :
        (∑ e' ∈ Finset.Icc 1 (Nat.floor Y), PhiA (fMap e').1 * PsiQ (fMap e').2) ≤
          ∑ x ∈ N.primeFactors.powerset ×ˢ Finset.Icc 1 (Nat.floor Y), PhiA x.1 * PsiQ x.2 := by
      have hinj : Set.InjOn fMap (Finset.Icc 1 (Nat.floor Y) : Set ℕ) := by
        intro e1 he1 e2 he2 heq
        have he1_ge : 1 ≤ e1 := (Finset.mem_Icc.mp he1).1
        have he2_ge : 1 ≤ e2 := (Finset.mem_Icc.mp he2).1
        have hAeq : (fMap e1).1 = (fMap e2).1 := congrArg Prod.fst heq
        have hqeq : (fMap e1).2 = (fMap e2).2 := congrArg Prod.snd heq
        have hk1 : (∏ p ∈ (fMap e1).1, p) ∣ e1 := prod_primes_dvd_of_forall_dvd
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp))
          (fun p hp => (Finset.mem_filter.mp hp).2)
        have hk2 : (∏ p ∈ (fMap e2).1, p) ∣ e2 := prod_primes_dvd_of_forall_dvd
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp))
          (fun p hp => (Finset.mem_filter.mp hp).2)
        calc
          e1 = (∏ p ∈ (fMap e1).1, p) * (fMap e1).2 := (Nat.mul_div_cancel' hk1).symm
          _ = (∏ p ∈ (fMap e2).1, p) * (fMap e2).2 := by rw [hAeq, hqeq]
          _ = e2 := Nat.mul_div_cancel' hk2
      have hsub : (Finset.Icc 1 (Nat.floor Y)).image fMap ⊆
          N.primeFactors.powerset ×ˢ Finset.Icc 1 (Nat.floor Y) := by
        intro x hx
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
        have he'_cc := Finset.mem_Icc.mp he'
        have hk_dvd : (∏ p ∈ (fMap e').1, p) ∣ e' := prod_primes_dvd_of_forall_dvd
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp))
          (fun p hp => (Finset.mem_filter.mp hp).2)
        have hq_pos : 1 ≤ (fMap e').2 := by
          have hk_le : (∏ p ∈ (fMap e').1, p) ≤ e' := Nat.le_of_dvd he'_cc.1 hk_dvd
          have hk_pos : 0 < ∏ p ∈ (fMap e').1, p := Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hp)).pos
          exact Nat.div_pos hk_le hk_pos
        have hq_le : (fMap e').2 ≤ Nat.floor Y := (Nat.div_le_self e' _).trans he'_cc.2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
      rw [← Finset.sum_image (f := fun x : Finset ℕ × ℕ => PhiA x.1 * PsiQ x.2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => mul_nonneg (hPhiA_nonneg x.1) (hPsiQ_nonneg x.2))
    rw [Finset.sum_product, ← Finset.sum_mul_sum] at himg
    calc
      (∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
          (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0)) ≤
          Q ^ (-(1 / 2 : ℝ)) * (EA * ∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
            PhiA (fMap e').1 * PsiQ (fMap e').2) := hstep1
      _ ≤ Q ^ (-(1 / 2 : ℝ)) * (EA *
            ((∑ A ∈ N.primeFactors.powerset, PhiA A) *
              (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left himg hEA_nonneg) (by positivity)
      _ = Q ^ (-(1 / 2 : ℝ)) * EA *
            ((∑ A ∈ N.primeFactors.powerset, PhiA A) *
              (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q)) := by ring
  have hEA_le : EA ≤ Real.exp sA := sum_primes_le_exp_aTerm
  have hPhi_le : (∑ A ∈ N.primeFactors.powerset, PhiA A) ≤ (5 : ℝ) ^ (N.primeFactors.card) := by
    have hprod_add :
        (∑ A ∈ N.primeFactors.powerset, PhiA A) =
          ∏ p ∈ N.primeFactors,
            ((1 + Real.sqrt (p : ℝ)) / (p : ℝ) + (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1))) := by
      rw [Finset.prod_add]
    rw [hprod_add]
    calc
      (∏ p ∈ N.primeFactors,
          ((1 + Real.sqrt (p : ℝ)) / (p : ℝ) + (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)))) ≤
          ∏ _p ∈ N.primeFactors, (5 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hpR : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        · have hpR : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hsub : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          have hsq1 : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
            rw [Real.sqrt_le_left (by linarith)]
            nlinarith
          have hsq2 : Real.sqrt (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
            rw [Real.sqrt_le_left (by linarith)]
            nlinarith
          have h1 : (1 + Real.sqrt (p : ℝ)) / (p : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          have h2 : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          linarith
      _ = (5 : ℝ) ^ (N.primeFactors.card) := by simp
  have hPsi_le :
      (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q) ≤ Real.exp sB * (3 * Real.log Y) := by
    have hexpand :
        (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q) =
          ∑ t ∈ Qset.powerset,
            (∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) *
              ∑ q ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun q => ∀ p ∈ t, p ∣ q),
                (1 / (q : ℝ)) := by
      have h1 :
          (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q) =
            ∑ q ∈ Finset.Icc 1 (Nat.floor Y), ∑ t ∈ Qset.powerset,
              if ∀ p ∈ t, p ∣ q then
                (1 / (q : ℝ)) * ∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)
              else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp [PsiQ]
        rw [Finset.prod_one_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [prod_ite_zero_eq]
        split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have ht_bound : ∀ t ∈ Qset.powerset,
        (∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) *
          (∑ q ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun q => ∀ p ∈ t, p ∣ q),
            (1 / (q : ℝ))) ≤
          (∏ p ∈ t, bTerm p) * (∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ))) := by
      intro t ht
      have htP : ∀ p ∈ t, Nat.Prime p := fun p hp => hQset p (Finset.mem_powerset.mp ht hp)
      let m := ∏ p ∈ t, p
      have hm_pos : 1 ≤ m := Finset.prod_pos fun p hp => (htP p hp).pos
      have hmR : (m : ℝ) = ∏ p ∈ t, (p : ℝ) := by dsimp [m]; push_cast; rfl
      have hq_inj :
          Set.InjOn (fun q => q / m)
            (((Finset.Icc 1 (Nat.floor Y)).filter (fun q => ∀ p ∈ t, p ∣ q) : Finset ℕ) : Set ℕ) := by
        intro q1 hq1 q2 hq2 heq
        dsimp only at heq
        have h1dvd : m ∣ q1 := prod_primes_dvd_of_forall_dvd htP
          (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        have h2dvd : m ∣ q2 := prod_primes_dvd_of_forall_dvd htP
          (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
        rw [← Nat.mul_div_cancel' h1dvd, ← Nat.mul_div_cancel' h2dvd, heq]
      have hq_sub :
          ((Finset.Icc 1 (Nat.floor Y)).filter (fun q => ∀ p ∈ t, p ∣ q)).image (fun q => q / m) ⊆
            Finset.Icc 1 (Nat.floor Y) := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        have hq_filt := Finset.mem_filter.mp hq
        have hq_cc := Finset.mem_Icc.mp hq_filt.1
        have hmdvd : m ∣ q := prod_primes_dvd_of_forall_dvd htP hq_filt.2
        have hr1 : 1 ≤ q / m := Nat.div_pos (Nat.le_of_dvd hq_cc.1 hmdvd) hm_pos
        have hr2 : q / m ≤ Nat.floor Y := (Nat.div_le_self q m).trans hq_cc.2
        exact Finset.mem_Icc.mpr ⟨hr1, hr2⟩
      have hq_sum_eq :
          (∑ q ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun q => ∀ p ∈ t, p ∣ q),
            (1 / (q : ℝ))) =
            (1 / (m : ℝ)) *
              ∑ r ∈ ((Finset.Icc 1 (Nat.floor Y)).filter
                (fun q => ∀ p ∈ t, p ∣ q)).image (fun q => q / m),
                (1 / (r : ℝ)) := by
        rw [Finset.mul_sum, Finset.sum_image hq_inj]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hmdvd : m ∣ q := prod_primes_dvd_of_forall_dvd htP (Finset.mem_filter.mp hq).2
        have hmq : m * (q / m) = q := Nat.mul_div_cancel' hmdvd
        have hcast : (q : ℝ) = (m : ℝ) * ((q / m : ℕ) : ℝ) := by
          exact_mod_cast hmq.symm
        rw [hcast, one_div_mul_one_div]
      have hsum_r_le :
          (∑ r ∈ ((Finset.Icc 1 (Nat.floor Y)).filter
              (fun q => ∀ p ∈ t, p ∣ q)).image (fun q => q / m), (1 / (r : ℝ))) ≤
            ∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hq_sub (fun _ _ _ => by positivity)
      have hb_prod :
          (∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) * (1 / (m : ℝ)) = ∏ p ∈ t, bTerm p := by
        rw [hmR]
        have hinv : 1 / (∏ p ∈ t, (p : ℝ)) = ∏ p ∈ t, (1 / (p : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hinv, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : 2 ≤ p := (htP p hp).two_le
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        simp only [bTerm, ite_eq_left hp2]
        field_simp [hp_ne, hsub_ne]
      calc
        (∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) *
            (∑ q ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun q => ∀ p ∈ t, p ∣ q),
              (1 / (q : ℝ))) =
            ((∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) * (1 / (m : ℝ))) *
              ∑ r ∈ ((Finset.Icc 1 (Nat.floor Y)).filter
                (fun q => ∀ p ∈ t, p ∣ q)).image (fun q => q / m),
                (1 / (r : ℝ)) := by rw [hq_sum_eq]; ring
        _ ≤ (∏ p ∈ t, bTerm p) * (∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ))) := by
          rw [hb_prod]
          exact mul_le_mul_of_nonneg_left hsum_r_le (Finset.prod_nonneg fun p _ => bTerm_nonneg p)
    have hharm :
        (∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ))) ≤ 3 * Real.log Y := by
      have hcast :
          (∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ))) = (harmonic (Nat.floor Y) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [one_div]
      rw [hcast]
      exact (harmonic_floor_le_one_add_log Y (by linarith)).trans (one_add_log_le_three_log hY)
    calc
      (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q) ≤
          ∑ t ∈ Qset.powerset, (∏ p ∈ t, bTerm p) *
            (∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ))) := by
        rw [hexpand]
        exact Finset.sum_le_sum ht_bound
      _ = (∏ p ∈ Qset, (1 + bTerm p)) * (∑ r ∈ Finset.Icc 1 (Nat.floor Y), (1 / (r : ℝ))) := by
        rw [← Finset.sum_mul, Finset.prod_one_add]
      _ ≤ Real.exp sB * (3 * Real.log Y) :=
        mul_le_mul (sum_primes_le_exp_bTerm) hharm
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hlogY_nonneg : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  calc
    (∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
        (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0)) ≤
        Q ^ (-(1 / 2 : ℝ)) * EA *
          ((∑ A ∈ N.primeFactors.powerset, PhiA A) *
            (∑ q ∈ Finset.Icc 1 (Nat.floor Y), PsiQ q)) := hsum_e
    _ ≤ Q ^ (-(1 / 2 : ℝ)) * Real.exp sA * ((5 : ℝ) ^ (N.primeFactors.card) *
          (Real.exp sB * (3 * Real.log Y))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hEA_le (by positivity))
        (mul_le_mul hPhi_le hPsi_le (Finset.sum_nonneg fun q _ => hPsiQ_nonneg q) (by positivity))
        (mul_nonneg (Finset.sum_nonneg fun A _ => hPhiA_nonneg A)
          (Finset.sum_nonneg fun q _ => hPsiQ_nonneg q))
        (by positivity)
    _ = constC * Q ^ (-(1 / 2 : ℝ)) * Real.log Y * (5 : ℝ) ^ (N.primeFactors.card) := by
      dsimp [constC]
      rw [Real.exp_add]
      ring

private lemma tail_tsum_bound {N : ℕ} {Q Y : ℝ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hY : 2 ≤ Y) :
    (∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
        (1 / (e' : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0)) ≤
      constC * Q ^ (-(1 / 2 : ℝ)) * Real.log Y * (5 : ℝ) ^ (N.primeFactors.card) := by
  have hlim :
      Filter.Tendsto
        (fun M : ℕ => ∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
          (1 / (e' : ℝ)) * (∑ d ∈ Finset.range M, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0))
        Filter.atTop
        (nhds (∑ e' ∈ Finset.Icc 1 (Nat.floor Y),
          (1 / (e' : ℝ)) * (∑' d : ℕ, if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0))) := by
    refine tendsto_finsetSum (Finset.Icc 1 (Nat.floor Y)) fun e' he' => ?_
    have he'_ge : 1 ≤ e' := (Finset.mem_Icc.mp he').1
    have hsum_tail : Summable (fun d : ℕ => if Q < (d : ℝ) then ‖bdFun d e' N‖ else 0) :=
      Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs <;> simp [norm_nonneg])
        (summable_norm_bdFun hN he'_ge)
    exact tendsto_const_nhds.mul hsum_tail.hasSum.tendsto_sum_nat
  exact le_of_tendsto hlim (Filter.Eventually.of_forall (fun M => tail_finite_bound hN hQ hY M))

end KcSingV2

theorem Conjectures.Goldbach.KcOmegaSingularSeriesV2 : (by
  classical
  exact
    let cd : ℕ → ℕ → ℂ := fun d N => ∑ a ∈ Finset.range d, if Nat.Coprime a d then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0
    let Bd : ℕ → ℕ → ℕ → ℂ := fun d e N => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) * cd d N / ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ))
    let Sbe : ℕ → ℕ → ℝ := fun e N => if Nat.Coprime e N ∧ Even (N * e) then ∏' p : ℕ, if Nat.Prime p then (if (p : ℕ) ∣ N * e then (p:ℝ) / ((p:ℝ) - 1) else 1 - 1 / ((p:ℝ) - 1)^2) else 1 else 0
    ∃ C : ℝ, 0 < C ∧ ∀ (N e : ℕ) (Q Y : ℝ), 1 ≤ N → 1 ≤ e → 1 ≤ Q → 2 ≤ Y →
      (∀ d : ℕ, 1 ≤ d → ‖Bd d e N‖ ≤ 1) ∧
      Summable (fun d : ℕ => ‖Bd d e N‖) ∧
      (∑' d : ℕ, Bd d e N) = (Sbe e N : ℂ) ∧
      (∑ e' ∈ Finset.Icc 1 (Nat.floor Y), (1 / (e':ℝ)) * (∑' d : ℕ, if Q < (d:ℝ) then ‖Bd d e' N‖ else 0)) ≤ C * Q^(-(1/2:ℝ)) * Real.log Y * (5:ℝ)^(N.primeFactors.card)) := by
  classical
  dsimp only
  have hcd_eq : ∀ d N,
      (∑ a ∈ Finset.range d, if Nat.Coprime a d then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0) =
        KcSingV2.cdFun d N := fun d N => by
    dsimp [KcSingV2.cdFun]
  have hBd_eq : ∀ d e N,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) *
        (∑ a ∈ Finset.range d, if Nat.Coprime a d then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0) /
        ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ)) =
        KcSingV2.bdFun d e N := fun d e N => by
    dsimp [KcSingV2.bdFun]
    rw [hcd_eq d N]
  have hSbe_eq : ∀ e N,
      (if Nat.Coprime e N ∧ Even (N * e) then
        ∏' p : ℕ, if Nat.Prime p then (if (p : ℕ) ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1
      else 0) = KcSingV2.sbeFun e N := fun e N => by
    dsimp [KcSingV2.sbeFun]
    congr!
  simp_rw [hBd_eq, hSbe_eq]
  refine ⟨KcSingV2.constC, ?_, fun N e Q Y hN he hQ hY => ?_⟩
  · dsimp [KcSingV2.constC]
    positivity
  · refine ⟨fun d _ => KcSingV2.norm_bdFun_le_one d e N,
      KcSingV2.summable_norm_bdFun hN he,
      KcSingV2.tsum_bdFun_eq_sbeFun hN he, ?_⟩
    have htail := KcSingV2.tail_tsum_bound (N := N) (Q := Q) (Y := Y) hN hQ hY
    refine le_trans (le_of_eq ?_) htail
    congr!
