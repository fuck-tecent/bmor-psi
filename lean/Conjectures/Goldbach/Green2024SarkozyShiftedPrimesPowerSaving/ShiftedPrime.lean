import Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving.MinorArcs
-- Portions adapted from the Left to Solve proof by @harvitronix, revision bae1992357332e9d0a67ea089a110732d6fdc330.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
-- Ported to version 4.36.0. The repository LICENSE provides the full license.

open DirichletCharacter Filter Finset MeasureTheory Metric Topology
noncomputable section

namespace GreenDyadicMinor
open Real GreenPrimeModel
open GreenProjectedInverse
/-- A single family of arcs serves every dyadic interval. -/
def Major (N T θ : ℝ) : Prop :=
  ∃ r : ℚ, (r.den:ℝ) ≤ T^(1/5:ℝ) ∧ |θ - (r:ℝ)| ≤ T^(1/5:ℝ)/N
theorem outside {N T θ δ : ℝ} {Y P : ℕ} (hθ : ¬ Major N T θ)
    (hden : (P:ℝ)*(Y:ℝ)^δ ≤ T^(1/5:ℝ))
    (hwidth : (Y:ℝ)^(-1+δ) ≤ T^(1/5:ℝ)/N) : GreenMinor.Outside Y P δ θ := by
  intro r hr
  exact lt_of_not_ge (fun h => hθ ⟨r,hr.trans hden,h.trans hwidth⟩)
def logPrime (n : ℕ) : ℂ := if n.Prime then (Real.log n:ℂ) else 0
private theorem prime_prefix (j : ℕ) (θ : ℝ) :
    ∑ n ∈ range (j+1), logPrime n * phase (n*θ) = GreenMinor.primes j θ := by
  simp only [logPrime,ite_mul,zero_mul,←sum_filter,GreenMinor.primes]
  have h : (range (j+1)).filter Nat.Prime = (Icc 1 j).filter Nat.Prime := by
    ext n; simp only [mem_filter,mem_range,mem_Icc]; exact ⟨fun ⟨hn,hp⟩ => ⟨⟨hp.pos,by omega⟩,hp⟩, fun ⟨hn,hp⟩ => ⟨by omega,hp⟩⟩
  simp only [h,phase,LeanLab.PNTPort.LargeSieve.e,mul_comm (2*Real.pi),mul_comm Complex.I]
theorem periodic_prefix {δ : ℝ} (hδ : 0<δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ Y : ℕ in atTop, ∀ (P d j : ℕ) [NeZero d] (w : ZMod d → ℂ) (C θ : ℝ),
    d ≤ P → j ≤ Y → (∀ r, ‖w r‖ ≤ C) → GreenMinor.Outside Y P δ θ →
    ‖∑ n ∈ range (j+1), logPrime n * phase (n*θ) * w (n:ZMod d)‖ ≤
        d*C*(Y:ℝ)^(1-δ/5) := by
  filter_upwards [GreenMinor.primes_partial_relaxed hδ hδ'] with Y H
  intro P d j _ w C θ hd hj hw ho
  apply (periodic_bound _ _ w (E := (Y:ℝ)^(1-δ/5)) hw _).trans_eq
  · ring
  · intro k
    have h := H j hj _ (GreenMinor.away_add_rat ho (NeZero.pos d) hd k.val)
    rw [← prime_prefix] at h
    simpa only [mul_add,phase_add,rational_phase,←mul_assoc] using h
def archWeight {X : ℝ} (A : Envelope X) (t : ℝ) (n : ℕ) : ℂ :=
  (A.val n:ℂ) * GreenMellin.oscillation t 0 n
theorem dyadic_abel {X : ℝ} (hX : 1<X) (A : Envelope X) (t : ℝ) (f : ℕ→ℂ)
    {l u : ℕ} (hl : X≤l) {B : ℝ} (hB : 0≤B)
    (h : ∀ j≤u, ‖∑ n∈range (j+1), f n‖≤B) :
    ‖∑ n∈Ioc l u, archWeight A t n*f n‖ ≤ (3+(u:ℝ)/X*|t|)*B := by
  by_cases hle : l≤u
  · have hab : (l:ℝ)≤u := by exact_mod_cast hle
    obtain ⟨hF,hD,hV⟩ := GreenMellin.test_control (zero_lt_one.trans hX) hl hab A.rate.2 t 0
    have sums (x : ℝ) (hx : x∈Set.Icc (l:ℝ) u) : ‖GreenPrefixTransfer.partialSum f x - 0‖≤B := by
      simpa [GreenPrefixTransfer.partialSum,Nat.range_succ_eq_Icc_zero] using
        h ⌊x⌋₊ (Nat.floor_le_of_le hx.2)
    have H := GreenPrefixTransfer.weighted f (Nat.cast_nonneg l) hab _ (fun _ => 0) (fun _ => 0) hF
      (fun x _ => hasDerivAt_const x 0) hD continuousOn_const sums
    simp only [mul_zero,intervalIntegral.integral_zero,sub_zero,Nat.floor_natCast] at H
    change ‖∑ n∈Ioc l u, GreenMellin.test A.val t 0 n*f n‖≤_
    apply H.trans
    simp only [abs_zero,mul_zero,add_zero] at hV
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hV hB
  · rw [Ioc_eq_empty (by omega),sum_empty,norm_zero]; positivity
private def rowWeight {r d : ℕ} (χ : DirichletCharacter ℂ r) (k : ZMod (r*d)) : ℂ :=
  χ (ZMod.castHom (dvd_mul_right r d) (ZMod r) k) *
    divisorWeight d (ZMod.castHom (dvd_mul_left d r) (ZMod d) k-1).val
private theorem row_eval {r d p : ℕ} [NeZero d] (χ : DirichletCharacter ℂ r) (hp : 1 ≤ p) :
    rowWeight (d:=d) χ (p:ZMod (r*d)) = χ (p:ZMod r) * divisorWeight d (p-1) := by
  simp only [rowWeight,map_natCast]
  congr 1
  rw [← Nat.cast_one (R:=ZMod d), ← Nat.cast_sub hp]
  apply divisor_period
  simp [Nat.ModEq,ZMod.val_natCast]
private theorem row_norm {r d : ℕ} (χ : DirichletCharacter ℂ r) (hs : Squarefree d) (k : ZMod (r*d)) :
    ‖rowWeight χ k‖ ≤ (d:ℝ)^2 := by
  rw [rowWeight,norm_mul]
  exact (mul_le_mul (χ.norm_le_one _) (divisor_norm _ _ hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
def shiftedRow {r : ℕ} {X : ℝ} (χ : DirichletCharacter ℂ r) (A : Envelope X) (t θ : ℝ)
    (D l u : ℕ) : ℂ :=
  ∑ n ∈ Ioc l u, archWeight A t n * logPrime n * phase (((n:ℝ)-1)*θ) *
      χ (n:ZMod r) * correctingWeight D (n-1)
theorem sum_divisor_errors (D : ℕ) (f : ℕ → ℂ) {e : ℝ} (he : 0≤e)
    (h : ∀ d ∈ (Icc 1 D).filter Squarefree, ‖f d‖ ≤ (d:ℝ)^3*e) :
    ‖∑ d ∈ (Icc 1 D).filter Squarefree, f d‖ ≤ (D:ℝ)^4*e := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _d ∈ (Icc 1 D).filter Squarefree, (D:ℝ)^3*e := sum_le_sum fun d hd =>
            (h d hd).trans (by gcongr; exact (mem_Icc.mp (mem_filter.mp hd).1).2)
       _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          have hc : ((Icc 1 D).filter Squarefree).card ≤ D := by simpa using card_filter_le (Icc 1 D) Squarefree
          calc _ ≤ (D:ℝ)*((D:ℝ)^3*e) := by gcongr
               _ = _ := by ring
theorem corrected_subintervals {δ : ℝ} (hδ : 0<δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ Y : ℕ in atTop, ∀ (D r l u : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
      (X t θ : ℝ) (A : Envelope X), 1<X → X ≤ l → u ≤ Y →
      GreenMinor.Outside Y (r*D) δ θ →
    ‖shiftedRow χ A t θ D l u‖ ≤
      (3+(u:ℝ)/X*|t|)*(r:ℝ)*D^4*(Y:ℝ)^(1-δ/5) := by
  filter_upwards [periodic_prefix hδ hδ'] with Y H
  intro D r l u _ χ X t θ A hX hl hY hout
  simp only [shiftedRow,correctingWeight,mul_sum]
  rw [sum_comm]
  rw [show (3+(u:ℝ)/X*|t|)*(r:ℝ)*D^4*(Y:ℝ)^(1-δ/5) = (D:ℝ)^4*((3+(u:ℝ)/X*|t|)*r*(Y:ℝ)^(1-δ/5)) by ring]
  apply sum_divisor_errors _ _ (by positivity)
  intro d hd
  obtain ⟨hi,hs⟩ := mem_filter.mp hd
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hi
  let : NeZero d := ⟨by omega⟩
  let w := fun k => phase (-θ) * rowWeight (d:=d) χ k
  let f (n : ℕ) := logPrime n * phase (n*θ) * w (n:ZMod (r*d))
  have eqn (n : ℕ) (hn : n ∈ Ioc l u) :
      archWeight A t n * logPrime n * phase (((n:ℝ)-1)*θ) * χ (n:ZMod r) * divisorWeight d (n-1) =
      archWeight A t n * f n := by
    dsimp [f,w]
    rw [row_eval χ (by have := (mem_Ioc.mp hn).1; omega),sub_mul,one_mul,sub_eq_add_neg,phase_add]
    ring
  rw [sum_congr rfl eqn]
  apply (dyadic_abel hX A t f hl (B:=(r*d:ℕ)*((d:ℝ)^2)*(Y:ℝ)^(1-δ/5)) (by positivity)
    (fun j hj => H _ _ j w _ θ (Nat.mul_le_mul_left r hd₂) (hj.trans hY) (fun k => by simpa [w,norm_mul,norm_phase] using row_norm χ hs k) hout)).trans
  push_cast
  exact le_of_eq (by ring)
theorem conductor_row {M D l u : ℕ} [NeZero M] {X : ℝ} (χ : DirichletCharacter ℂ M)
    (A : Envelope X) (t θ : ℝ) (small : ∀ p, p.Prime → p ∣ M → p ≤ l) :
    shiftedRow χ A t θ D l u = shiftedRow χ.primitiveCharacter A t θ D l u := by
  apply sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · have hcop : p.Coprime M := prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt (mem_Ioc.mp hp).1) (small p prime h))
    have hh := χ.primitiveCharacter_apply_of_isCoprime (a:=(p:ℤ)) (Nat.isCoprime_iff_coprime.mpr hcop)
    simp only [Int.cast_natCast] at hh
    rw [hh]
  · simp [logPrime,prime]
def atomNat {M : ℕ} {X : ℝ} (p : ℕ) (a : Atom M X) : ℂ :=
  archWeight a.envelope a.height p * a.character (p:ZMod M)
def seriesRow {M : ℕ} {X : ℝ} (V : Series (Atom M X)) (θ : ℝ) (D l u : ℕ) : ℂ :=
  ∑ p ∈ Ioc l u, logPrime p * phase (((p:ℝ)-1)*θ) * correctingWeight D (p-1) * eval (atomNat p) V
theorem series_linear {M D l u : ℕ} {X : ℝ} (θ : ℝ) (V : Series (Atom M X)) :
    seriesRow V θ D l u =
      eval (fun a : Atom M X => shiftedRow a.character a.envelope a.height θ D l u) V := by
  induction V with
  | nil => simp [seriesRow]
  | cons a v ih =>
    rw [eval_cons,←ih]
    simp only [seriesRow,eval_cons,mul_add,sum_add_distrib,shiftedRow,mul_sum]
    congr 1
    apply sum_congr rfl; intros; dsimp [atomNat]; ring
end GreenDyadicMinor

namespace GreenFamily
open Complex GlobalTheory.Lin
abbrev Character := (q : ℕ) × DirichletCharacter ℂ q
theorem lift_zero_order {q M : ℕ} [NeZero q] [NeZero M] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (h : q ∣ M) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (LFunction (changeLevel h χ) s = 0 ↔ LFunction χ s = 0) ∧
      ord (changeLevel h χ) s = ord χ s :=
  GreenLevel.zero_order h χ hs hs1
end GreenFamily

namespace GreenFamilyDetector
open Real GlobalTheory.Lin GreenFamily
open scoped Classical
def charLabel (a : ZeroLabel) : Character := ⟨a.1,a.2.1.val⟩
theorem ext_label {a b : ZeroLabel} (hc : charLabel a = charLabel b)
    (hz : a.2.2 = b.2.2) : a = b := by
  rcases a with ⟨q,⟨χ,hχ⟩,s⟩
  rcases b with ⟨r,⟨ψ,hψ⟩,t⟩
  cases hc
  cases hz
  rfl
def zeroMass (T B : ℝ) (S : Finset ZeroLabel) :=
  ∑ a ∈ S, (multiplicity a:ℝ) * rexp (-B*defect T a)
end GreenFamilyDetector

namespace GreenFamily
open Complex GlobalTheory.Lin
private theorem realCore {q M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (h : q ∣ M) :
    (⟨(changeLevel h χ).conductor, (changeLevel h χ).primitiveCharacter⟩ : Character) = ⟨q, χ⟩ := by
  suffices H : ∀ (ψ : DirichletCharacter ℂ M), ψ.conductor = q → changeLevel h χ = ψ →
        (⟨ψ.conductor, ψ.primitiveCharacter⟩ : Character) = ⟨q, χ⟩ by
    exact H _ ((conductor_changeLevel χ h).trans hp) rfl
  intro ψ he hψ
  subst q
  have hh := changeLevel_injective h ((changeLevel_primitiveCharacter ψ).trans hψ.symm)
  rw [hh]
private theorem realLift {q r M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hp : χ.IsPrimitive) (hp' : ψ.IsPrimitive)
    (hq : q ∣ M) (hr : r ∣ M) (he : changeLevel hq χ = changeLevel hr ψ) :
    (⟨q,χ⟩ : Character) = ⟨r,ψ⟩ := by
  calc _ = ⟨(changeLevel hq χ).conductor, (changeLevel hq χ).primitiveCharacter⟩ := (realCore χ hp hq).symm
       _ = ⟨(changeLevel hr ψ).conductor, (changeLevel hr ψ).primitiveCharacter⟩ := by rw [he]
       _ = _ := realCore ψ hp' hr
theorem real_budget {T x t : ℝ} (hT : 3≤T) (hx : 0<x) (hX : x≤T^2) (ht : |t|≤2*T) :
    Real.log (x*(|t|+2))≤4*Real.log T := by
  rw [show 4*Real.log T=Real.log (T^4) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by positivity)
  calc _ ≤ T^2*T^2 := mul_le_mul hX (by nlinarith [sq_nonneg (T-2)]) (by positivity) (by positivity)
       _ = _ := by ring
theorem real_repulsion : ∃ c : ℝ, 0 < c ∧ c≤1 ∧ ∀ (T : ℝ) (q r : ℕ) [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (β : ℝ) (ρ : ℂ),
    3≤T → (q:ℝ) ≤ T → (r:ℝ) ≤ T → |ρ.im| ≤ T → χ.IsPrimitive → ψ.IsPrimitive →
    χ ≠ 1 → χ^2 = 1 → β < 1 → 1/2 ≤ β → LFunction χ β = 0 →
    LFunction ψ ρ = 0 → 1/2 ≤ ρ.re → ρ.re < 1 →
    ((⟨q,χ⟩ : Character) ≠ ⟨r,ψ⟩ ∨ ρ ≠ β ∨ 2 ≤ ord χ β) →
    c * Real.log (c / ((1 - β) * Real.log T)) ≤ (1 - ρ.re)*Real.log T := by
  obtain ⟨c,hc,H⟩ := GlobalTheory.T.one_sub_re_ge_of_exceptional_zero_repulsion
  let K := 4+c
  have hk : 0<K := by dsimp [K]; positivity
  refine ⟨c/K,div_pos hc hk,(div_le_one hk).mpr (by dsimp [K]; linarith),?_⟩
  intro T q r _ _ χ ψ β ρ hT hq hr ht hp hp' hn hc2 hb hb2 hbz hz hρ hρ1 hd
  have a : q ∣ q*r := dvd_mul_right q r
  have b : r ∣ q*r := dvd_mul_left r q
  have hbn : (β:ℂ) ≠ 1 := by exact_mod_cast hb.ne
  have hρn : ρ ≠ 1 := by rintro rfl; norm_num at hρ1
  obtain ⟨Z,O⟩ := lift_zero_order χ hp a (s := β) (by simpa using (show (0:ℝ) < β by linarith)) hbn
  obtain ⟨Z',_⟩ := lift_zero_order ψ hp' b (by linarith : 0 < ρ.re) hρn
  have hl := Real.log_pos (by linarith : 1<T)
  have hM : (q*r:ℝ)≤T^2 := by rw [sq]; gcongr
  have hqr : 0<(q*r:ℕ) := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have budget : Real.log (((q*r:ℕ):ℝ)*(|ρ.im|+2))≤K*Real.log T := by
    push_cast
    exact (real_budget hT (by exact_mod_cast hqr) hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hl.le)
  have sep : changeLevel b ψ≠changeLevel a χ ∨ ρ≠β ∨ 2≤ord (changeLevel a χ) β := by
    rcases hd with hd|hd|hd
    · exact Or.inl (fun h => hd (realLift hp hp' a b h.symm))
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (O ▸ hd))
  have z := H (q*r) (changeLevel a χ) (changeLevel b ψ) β (K*Real.log T) ρ
    (by simpa using hn) (by rw [←map_pow,hc2,map_one]) hb hb2 (Z.2 hbz) (Z'.2 hz) hρ hρ1 sep budget
  rw [show c/((1-β)*(K*Real.log T))=(c/K)/((1-β)*Real.log T) by field_simp [hk.ne',hl.ne',sub_ne_zero.mpr hb.ne']] at z
  rw [div_mul_eq_mul_div,div_le_iff₀ hk]
  linarith only [(div_le_iff₀ (mul_pos hk hl)).mp z]
end GreenFamily

namespace GreenArithmetic
open Complex
open scoped Topology ComplexConjugate
theorem lSeries_conj (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n => conj (f n)) (conj s) = conj (LSeries f s) := by
  rw [LSeries, LSeries, conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, map_div₀]
    rw [cpow_conj _ _ (by simp [Real.pi_ne_zero.symm])]
    simp
theorem lFunction_conj {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  have hi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hf := differentiable_LFunction hi
  have hg : Differentiable ℂ
      (conj ∘ DirichletCharacter.LFunction χ ∘ conj) := by
    intro z
    simpa using
      (differentiable_LFunction hχ (conj z)).conj_conj
  have heq : DirichletCharacter.LFunction χ⁻¹ =
      conj ∘ DirichletCharacter.LFunction χ ∘ conj := by
    apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ)
    have hn : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    simp only [Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz,
      DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hz)]
    have hc : (fun n : ℕ => χ⁻¹ (n : ZMod q)) =
        (fun n : ℕ => conj (χ (n : ZMod q))) := by
      funext n
      simpa using (MulChar.star_apply' χ (n : ZMod q)).symm
    rw [hc, ← lSeries_conj, conj_conj]
  simpa using congrFun heq (conj s)
theorem quadratic_zero_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) (hχ : χ^2 = 1) {z : ℂ} (hz : LFunction χ z = 0) :
    LFunction χ (conj z) = 0 := by
  have h := lFunction_conj χ hn z
  rw [(MulChar.isQuadratic_iff_sq_eq_one.mpr hχ).inv,hz,map_zero] at h
  exact h
end GreenArithmetic

namespace GreenArithmetic
open Complex GlobalTheory.Lin
open scoped ComplexConjugate
noncomputable def kernel (x y : ℝ) := x/(x^2+y^2)
theorem near_disc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} {t : ℝ}
    (hb : 9/10 ≤ z.re) (hβ : z.re < 1) (hd : |z.im-t| ≤ 1/2) (hz : LFunction χ z = 0) :
    z∈zerosDisc χ (2+t*I) (27/16) := by
  refine ⟨?_, Or.inr (fun e => by simpa [e] using hβ),hz⟩
  have h := norm_le_abs_re_add_abs_im (z-(2+t*I))
  have h' : ‖z-(2+t*I)‖ ≤ |z.re-2|+|z.im-t| := by simpa using h
  rw [abs_of_nonpos (by linarith : z.re-2 ≤ 0)] at h'
  linarith
theorem kernel_axis {δ : ℝ} (hd : δ≠0) : kernel δ 0 = 1/δ := by
  unfold kernel; field_simp; ring
theorem kernel_large_im {δ t : ℝ} (hd : 0<δ) (hsmall : δ≤1) (ht : 3≤|t|) :
    δ*kernel δ t ≤ 1/10 := by
  have ht2 : 9≤t^2 := by nlinarith [sq_abs t]
  unfold kernel
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1-δ),mul_nonneg hd.le (sub_nonneg.mpr hsmall)]
theorem kernel_double {δ t : ℝ} (hd : 0<δ) (ht : δ/2≤|t|) :
    δ*kernel δ (2*t) ≤ 1/2 := by
  have ht2 : δ^2 ≤ 4*t^2 := by nlinarith [sq_abs t]
  unfold kernel
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith
theorem kernel_pair {δ x y : ℝ} (hd : 0<δ) (hx : δ≤x) (hx' : x≤21/20*δ) (hy : |y|≤δ/2) :
    7/10 ≤ δ*kernel x y := by
  have hx0 : 0<x := hd.trans_le hx
  unfold kernel
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_self_le_mul_self hx0.le hx',mul_self_le_mul_self (abs_nonneg y) hy,
    sq_abs y,mul_le_mul_of_nonneg_left hx hd.le,abs_mul_abs_self y,sq_pos_of_pos hd]
theorem kernel_pole {δ x : ℝ} (hd : 0<δ) (hx : δ≤x) (hx' : x≤21/20*δ) :
    18/5 ≤ 4*(δ*kernel x 0) := by
  have hx0 := hd.trans_le hx
  rw [kernel_axis hx0.ne']
  field_simp
  linarith
noncomputable def score {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) :=
  (derSeries (fun n => χ (n:ZMod q)) 0 ((σ:ℂ)+t*I)).re
theorem score_three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hs : 1<σ) :
    0≤3*score (1:DirichletCharacter ℂ 1) σ 0 + 4*score χ σ t + score (χ^2) σ (2*t) := by
  simpa only [score,ofReal_zero] using GreenDerivativeEuler.three_four_one χ σ t hs
theorem score_upper : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ), 1<σ → σ≤2 → ∀ S : Finset ℂ,
    (∀ z∈S, z ∈ zerosDisc χ (2+t*I) (27/16)) →
    score χ σ t + ∑ z∈S, kernel (σ-z.re) (t-z.im) ≤
      (if χ=1 then kernel (σ-1) t else 0) + C*Real.log (q*(|t|+2)) := by
  let C := GreenDisk.diskConstant
  refine ⟨C, GreenDisk.diskConstant_pos,?_⟩
  intro q _ χ σ t hσ hσ2 S hS
  obtain ⟨hZ,_,he⟩ := GreenDisk.detector_expansion χ σ t 0 hσ hσ2
  let s := (σ:ℂ)+t*I
  let K (z : ℂ) := kernel (σ-z.re) (t-z.im)
  have hk (z : ℂ) : (1/(s-z)).re = K z := by
    simp [s,K,kernel,one_div,inv_re,normSq_apply,sq]
  have hre (z : ℂ) (hz : z∈hZ.toFinset) : z.re<1 := by
    have hj : z∈zerosDisc χ (2+t*I) (27/16) := hZ.mem_toFinset.mp hz
    exact lt_of_not_ge fun hr => LFunction_ne_zero_of_one_le_re χ hj.2.1 hr hj.2.2
  have hK (z : ℂ) (hz : z∈hZ.toFinset) : 0≤K z := div_nonneg (by linarith [hre z hz]) (by positivity)
  have sub : S ⊆ hZ.toFinset := fun z hz => hZ.mem_toFinset.mpr (hS z hz)
  have hU : ∑ z∈S, K z ≤ ∑ z∈hZ.toFinset, (ord χ z:ℝ)*K z := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun z hz _ => hK z hz)).trans
    apply sum_le_sum
    intro z hz
    have hj := hZ.mem_toFinset.mp hz
    apply le_mul_of_one_le_left (hK z hz)
    have hn : z≠1 := fun e => by simpa [e] using hre z hz
    exact_mod_cast GreenDisk.one_le_order χ hn hj.2.2
  have hterm (z : ℂ) : ((ord χ z:ℂ)/(s-z)).re = (ord χ z:ℝ)*K z := by
    rw [div_eq_mul_one_div,←ofReal_natCast,re_ofReal_mul,hk]
  have hp : (if χ=1 then 1/(s-1) else 0:ℂ).re = if χ=1 then kernel (σ-1) t else 0 := by
    split_ifs
    · exact (hk 1).trans (by simp [K])
    · rfl
  have bound := (re_le_norm _).trans he
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ] at bound
  simp only [Nat.zero_add,pow_one,pow_zero,div_one] at bound
  change (derSeries (fun n => χ (n:ZMod q)) 0 s - (if χ=1 then 1/(s-1) else 0) +
    ∑ z∈hZ.toFinset, (ord χ z:ℂ)/(s-z)).re ≤ _ at bound
  rw [add_re,sub_re,re_sum,hp] at bound
  simp_rw [hterm] at bound
  change (derSeries _ 0 s).re + ∑ z∈S, K z ≤ _
  linarith only [bound,hU]
theorem real_classification : ∃ c : ℝ, 0<c ∧ ∀ T : ℝ, 3≤T →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    (q:ℝ)≤T → |z.im|≤T → z.re<1 → (1-z.re)*Real.log T<c → LFunction χ z=0 →
    z.im=0 ∧ χ≠1 ∧ χ^2=1 := by
  obtain ⟨C,hC,A⟩ := score_upper
  obtain ⟨η,hη,B⟩ := GreenFamilyDetector.principal_height
  let d := min (min 1 η) (1/(1000*(C+1)))
  have hd : 0<d := lt_min (lt_min one_pos hη) (by positivity)
  have hd1 : d≤1 := (min_le_left ..).trans (min_le_left ..)
  have hdη : d≤η := (min_le_left ..).trans (min_le_right ..)
  have hcd : d*C≤1/1000 := by
    have h := (le_div_iff₀ (show 0<1000*(C+1) by positivity)).mp
      (min_le_right (min 1 η) (1/(1000*(C+1))))
    dsimp only [d] at *
    nlinarith
  refine ⟨d/80,by positivity,?_⟩
  intro T hT q _ χ z hq hTz hb hnear hz
  classical
  let L := 4*Real.log T
  have hp : 0<T := by linarith
  have hlog : 1≤Real.log T := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  have hL1 : 1≤L := by dsimp [L]; linarith
  have hLp : 0<L := by linarith
  let δ := d/L
  let E := C*L
  have hδd : δ≤d := div_le_self hd.le hL1
  have hd1 := hδd.trans hd1
  have hcost : δ*E≤1/1000 := by rwa [show δ*E=d*C by dsimp [δ,E]; field_simp]
  have hδ : 0<δ := div_pos hd hLp
  have hnear : 1-δ/20≤z.re := by
    have H := (lt_div_iff₀ (by linarith : 0<Real.log T)).mpr hnear
    dsimp [δ,L]; linarith [show d/(4*Real.log T)/20=d/80/Real.log T by ring]
  have hlarge (h : χ=1) := B q z (by linarith) hb (h ▸ hz)
  have test {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (v : ℝ) (S : Finset ℂ)
      (hm : (m:ℝ)≤T) (hv : |v|≤2*|z.im|) (hS : ∀ w∈S,w∈zerosDisc ψ (2+v*I) (27/16)) := by
    have hmpos : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
    have hmon := GreenFamily.real_budget hT hmpos (hm.trans (by nlinarith [sq_nonneg (T-2)])) (by linarith : |v|≤2*T)
    have H := A m ψ (1+δ) v (by linarith) (by linarith) S hS
    rw [add_sub_cancel_left] at H
    exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left hmon hC.le) _)
  have hL := abs_nonneg z.im
  let a := 1+δ-z.re
  have hb' : 9/10≤z.re := by linarith
  have ha : δ≤a := by dsimp only [a]; linarith
  have ha' : a≤21/20*δ := by dsimp only [a]; linarith
  have base := test (1:DirichletCharacter ℂ 1) 0 ∅ (by norm_num; linarith) (by simp <;> linarith) (by simp)
  simp only [sum_empty,add_zero,if_true,kernel_axis hδ.ne'] at base
  have bound (t : ℝ) (S : Finset ℂ) (ht : |t|≤|z.im|) (hS : ∀ w∈S, w∈zerosDisc χ (2+t*I) (27/16)) :
      4*(δ*∑ w∈S,kernel (1+δ-w.re) (t-w.im)) ≤ 3 + 4*(δ*(if χ=1 then kernel δ t else 0)) +
        δ*(if χ^2=1 then kernel δ (2*t) else 0) + 8*(δ*E) := by
    have A := test χ t S hq (by linarith) hS
    have B := test (χ^2) (2*t) ∅ hq (by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith) (by simp)
    simp only [sum_empty,add_zero] at B
    have T := score_three_four_one χ (1+δ) t (by linarith)
    have hp : δ*(1/δ)=1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_left A hδ.le,mul_le_mul_of_nonneg_left B hδ.le,
      mul_le_mul_of_nonneg_left base hδ.le,mul_nonneg hδ.le T,hp]
  have basic := bound z.im {z} le_rfl (by simpa using near_disc χ hb' hb (by simp) hz)
  simp only [sum_singleton,sub_self] at basic
  have near := kernel_pole hδ ha ha'
  change 4*(δ*kernel a 0)≤_ at basic
  have hnon : χ≠1 := by
    intro h
    have ht := hlarge h
    rw [h,one_pow,if_pos rfl,if_pos rfl] at basic
    have q1 := kernel_large_im hδ hd1 ht
    have q2 := kernel_large_im hδ hd1 (show 3≤|2*z.im| by rw [abs_mul]; norm_num; linarith)
    linarith
  rw [if_neg hnon,mul_zero,mul_zero,add_zero] at basic
  have hquad : χ^2=1 := by
    by_contra h
    rw [if_neg h,mul_zero,add_zero] at basic
    linarith
  rw [if_pos hquad] at basic
  have ht0 : |z.im|≤δ/2 := le_of_not_ge (fun h => by linarith [kernel_double hδ h])
  refine ⟨?_,hnon,hquad⟩
  by_contra hnonreal
  have hc := quadratic_zero_conj hnon hquad hz
  have neq : z ≠ conj z := fun he => hnonreal (by
    have hh := congrArg Complex.im he
    simp at hh
    linarith)
  have K {w : ℂ} (hr : w.re=z.re) (hi : |w.im|=|z.im|) (hw : LFunction χ w=0) :=
    near_disc (t:=0) χ (hr ▸ hb') (hr ▸ hb) (by simpa [hi] using ht0.trans (by linarith : δ/2≤1/2)) hw
  have both := bound 0 {z,conj z} (by simp) (by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl|h
    · exact K rfl rfl hz
    · rw [mem_singleton.mp h]; exact K (by simp) (by simp) hc)
  simp only [sum_insert (by simpa using neq : z∉({conj z}:Finset ℂ)),sum_singleton,
    conj_re,conj_im,zero_sub,neg_neg,if_neg hnon,if_pos hquad,mul_zero,add_zero,kernel_axis hδ.ne'] at both
  have hp : δ*(1/δ)=1 := by field_simp
  have hh := kernel_pair hδ ha ha' ht0
  have he : kernel a (-z.im)=kernel a z.im := by simp [kernel]
  change 4*(δ*(kernel a (-z.im)+kernel a z.im))≤_ at both
  rw [he] at both
  nlinarith only [both,hp,hh,hcost]
end GreenArithmetic

namespace GreenFamilyDetector
open Real GlobalTheory.Lin GreenFamily
open scoped Classical
private theorem power_small {s a : ℝ} (hs : 0<s) (ha : 0<a) :
    ∀ᶠ T : ℝ in atTop, T^(-s)≤a :=
  (tendsto_rpow_neg_atTop hs).eventually (eventually_le_nhds ha)
/-- A fixed competing zero makes the Deuring–Heilbronn bound ineffective but arbitrarily strong. -/
theorem siegel_defect {σ d s : ℝ} (hσ : 0<σ) (hd : 0<d) (hs : 0<s) :
    ∀ᶠ T : ℝ in atTop, ∀ a∈zeroLabels T σ T hσ,
      (∀ b∈zeroLabels T σ T hσ, b≠a → d*log (d/defect T a) ≤ defect T b) →
      T^(-s) ≤ defect T a := by
  let S (T : ℝ) := zeroLabels T σ T hσ
  have hhalf : 0<s/2 := half_pos hs
  have he : 0<d*(s/2) := mul_pos hd hhalf
  by_cases existsNear : ∃ U : ℝ, ∃ b∈S U, 1-realPart b < d*(s/2)
  · obtain ⟨U,b,hb,hclose⟩ := existsNear
    have hbpos := sub_pos.mpr (label_range hb).2
    filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (exp 1),
      power_small hs hbpos,power_small hhalf hd] with T hU hT hfixed hsmall
    intro a ha repel
    have hp := (exp_pos 1).trans_le hT
    have hl := (le_log_iff_exp_le hp).mpr hT
    by_cases heq : b=a
    · rw [←heq]
      exact hfixed.trans (by simpa [defect] using mul_le_mul_of_nonneg_left hl hbpos.le)
    have hr := repel b (labels_mono hU hσ hb) heq
    have hpos : 0<defect T a := mul_pos (sub_pos.mpr (label_range ha).2) (show 0<log T by linarith)
    have hlb : log (d/defect T a) ≤ log T * (s/2) := by
      change d*_ ≤ (1-realPart b)*_ at hr
      apply le_of_mul_le_mul_left _ hd
      nlinarith only [hr,mul_le_mul_of_nonneg_right hclose.le (show 0≤log T by linarith)]
    have hratio : d/defect T a ≤ T^(s/2) := by
      rw [rpow_def_of_pos hp]; exact (log_le_iff_le_exp (div_pos hd hpos)).mp hlb
    have hbnd := (div_le_iff₀ hpos).mp hratio
    calc T^(-s) = T^(-(s/2))*T^(-(s/2)) := by rw [←rpow_add hp]; congr 1; ring
         _ ≤ d*T^(-(s/2)) := mul_le_mul_of_nonneg_right hsmall (rpow_nonneg hp.le _)
         _ ≤ defect T a := by
           rw [rpow_neg hp.le]; apply (mul_inv_le_iff₀ (rpow_pos_of_pos hp _)).mpr
           simpa [mul_comm] using hbnd
  · push Not at existsNear
    filter_upwards [eventually_ge_atTop (exp 1),power_small hs he] with T hT ht
    intro a ha _
    have hl := (le_log_iff_exp_le ((exp_pos 1).trans_le hT)).mpr hT
    have hgap := existsNear T a ha
    exact ht.trans (hgap.trans (by simpa [defect] using mul_le_mul_of_nonneg_left hl (he.le.trans hgap)))
theorem siegel_mass {s : ℝ} (hs : 0<s) :
    ∃ σ B : ℝ, ∃ hσ : 0<σ, 1/2≤σ ∧ σ<1 ∧ 0<B ∧
      ∀ᶠ T : ℝ in atTop, zeroMass T B (zeroLabels T σ T hσ) ≤ 1-T^(-s) := by
  classical
  obtain ⟨u,hu,L⟩ := GreenArithmetic.real_classification
  obtain ⟨d,hd,hd1,R⟩ := real_repulsion
  let lam := min (min 1 u) (d/4)
  have hl : 0 < lam := lt_min (lt_min one_pos (by positivity)) (by positivity)
  obtain ⟨σ,B,hσ,hσ2,hσ1,hm⟩ := spectral_mass hl hd (show (0:ℝ)<1/16 by norm_num)
  refine ⟨σ,max B 1,hσ,hσ2,hσ1,lt_of_lt_of_le one_pos (le_max_right ..),?_⟩
  filter_upwards [hm,siegel_defect hσ hd (half_pos hs),power_small (half_pos hs) (show (0:ℝ)<1/4 by norm_num),eventually_ge_atTop (3:ℝ)] with T hm hgap ht hT
  let S := zeroLabels T σ T hσ
  have hlog := log_pos (by linarith : 1<T)
  have mono (A : Finset ZeroLabel) (hA : A ⊆ S) : zeroMass T (max B 1) A ≤ zeroMass T B A := by
    apply sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    have hg := mul_nonneg (sub_nonneg.mpr (label_range (hA ha)).2.le) hlog.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left ..)) hg
  have level (a : ZeroLabel) (ha : a ∈ S) : (a.1:ℝ)≤T := (Nat.cast_le.mpr (label_level ha).2).trans (Nat.floor_le (by linarith))
  have hsq : T^(-s) = T^(-(s/2))*T^(-(s/2)) := by
    rw [←rpow_add (by linarith : 0<T)]; congr 1; ring
  by_cases HX : ∃ a ∈ S, defect T a < lam
  · obtain ⟨a,ha,hclose⟩ := HX
    have aPos := (label_level ha).1
    let : NeZero a.1 := ⟨by omega⟩
    obtain ⟨him,hn,hquad⟩ := L T hT _ _ _ (level a ha) (label_zero ha).1 (label_range ha).2
      (hclose.trans_le ((min_le_left ..).trans (min_le_right ..))) (label_zero ha).2
    have hre : (realPart a : ℂ) = a.2.2 := by apply Complex.ext <;> simp [realPart,him]
    obtain ⟨_,hza⟩ := label_zero ha
    have hza' : LFunction a.2.1.val (realPart a) = 0 := hre ▸ hza
    have hp : 0 < defect T a := mul_pos (sub_pos.mpr (label_range ha).2) hlog
    have hsmall := hclose.trans_le (min_le_right ..)
    have hrepl : lam ≤ d*log (d/defect T a) := by
      have he : exp 1 ≤ d / defect T a := (le_div_iff₀ hp).2 (by
        nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hp.le])
      have h1 := (le_log_iff_exp_le (div_pos hd hp)).2 he
      have hd4 : lam ≤ d/4 := min_le_right .. 
      nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
    have repel (b : ZeroLabel) (hb : b∈S)
        (sep : charLabel a ≠ charLabel b ∨ b.2.2 ≠ (realPart a:ℂ) ∨ 2 ≤ ord a.2.1.val (realPart a)) :
        d*log (d/defect T a) ≤ defect T b := by
      have bPos := (label_level hb).1
      let : NeZero b.1 := ⟨by omega⟩
      obtain ⟨ht,hz⟩ := label_zero hb
      exact R T _ _ a.2.1.val b.2.1.val (realPart a) b.2.2 hT (level a ha) (level b hb)
        ht a.2.1.property b.2.1.property hn hquad (label_range ha).2 (hσ2.trans (label_range ha).1)
        hza' hz (hσ2.trans (label_range hb).1) (label_range hb).2 sep
    have simple : multiplicity a = 1 := by
      have hne : a.2.2 ≠ 1 := by intro h; simpa [realPart,h] using (label_range ha).2
      have h1 := GreenDisk.one_le_order _ hne hza
      have h2 : ¬ 2 ≤ ord a.2.1.val a.2.2 := fun h =>
        (not_le_of_gt hclose) (hrepl.trans (repel a ha (Or.inr (Or.inr (hre ▸ h)))))
      simpa [multiplicity,NeZero.ne a.1] using (show ord a.2.1.val a.2.2 = 1 by omega)
    have h1 : defect T a≤1 := hclose.le.trans ((min_le_left ..).trans (min_le_left ..))
    have repel' (b : ZeroLabel) (hb : b∈S) (hne : b≠a) := repel b hb (by
      by_contra! he
      exact hne (ext_label he.1.symm (he.2.1.trans hre)))
    have hm' := (mono (S.erase a) (erase_subset ..)).trans
      (hm _ (erase_subset ..) _ hp (fun b hb => by
        have hh := repel' b (mem_of_mem_erase hb) (mem_erase.mp hb).1
        exact ⟨hrepl.trans hh,hh⟩))
    have hg := hgap a ha repel'
    have hpow : T^(-s)≤defect T a/4 := by
      rw [hsq]; calc _ ≤ 1/4*defect T a := mul_le_mul ht hg (rpow_nonneg (by linarith) _) (by norm_num)
                     _ = _ := by ring
    have he : exp (-(max B 1)*defect T a) ≤ 1-defect T a/2 := by
      calc _ ≤ exp (-defect T a) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (le_max_right B 1) hp.le])
           _ ≤ 1/(1+defect T a) := by rw [exp_neg,one_div]; apply inv_anti₀ (by linarith) (by linarith [add_one_le_exp (defect T a)])
           _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1)])
    have hadd := S.add_sum_erase (fun b => (multiplicity b:ℝ)*exp (-(max B 1)*defect T b)) ha
    change zeroMass T (max B 1) S ≤ _
    rw [simple] at hadd
    change zeroMass T (max B 1) (S.erase a) ≤ 1/16*defect T a at hm'
    unfold zeroMass at *
    push_cast at hadd
    linarith only [hadd,he,hm',hpow,hp]
  · push Not at HX
    apply (mono S (Subset.rfl)).trans
    apply le_trans _ (show (1/16:ℝ) ≤ 1-T^(-s) by rw [hsq]; nlinarith [mul_le_mul ht ht (rpow_nonneg (by linarith : 0≤T) _) (by norm_num : (0:ℝ)≤1/4)])
    have hn : d * log (d/1) ≤ 0 := by
      rw [div_one]
      exact mul_nonpos_of_nonneg_of_nonpos hd.le (log_nonpos hd.le hd1)
    simpa [zeroMass] using hm S (Subset.rfl) 1 one_pos (fun a ha => ⟨HX a ha,
      hn.trans (mul_nonneg (sub_nonneg.mpr (label_range ha).2.le) hlog.le)⟩)
end GreenFamilyDetector

namespace GreenProjectedInverse
open Set GreenFamilyDetector Real
open scoped Classical
def commonLevel (T : ℝ) := (⌊T⌋₊).factorial
instance (T : ℝ) : NeZero (commonLevel T) := ⟨(Nat.factorial_pos _).ne'⟩
theorem dvd_common {m : ℕ} {T : ℝ} (hm : 0 < m) (h : (m:ℝ) ≤ T) : m ∣ commonLevel T :=
  Nat.dvd_factorial hm (Nat.le_floor h)
theorem label_dvd_common {T σ : ℝ} {hσ : 0 < σ} {a : ZeroLabel}
    (ha : a ∈ zeroLabels T σ T hσ) : a.1 ∣ commonLevel T :=
  Nat.dvd_factorial (label_level ha).1 (label_level ha).2
end GreenProjectedInverse

namespace GreenProjectedInverse
open Set GreenFamilyDetector Real
open scoped Classical
open Atom
structure Models {M : ℕ} [NeZero M] {X : ℝ} (Z W : Series (Atom M X))
    (Q : ℕ) (H L E : ℝ) : Prop where
  mass_le : mass W ≤ L
  support : ∀ a ∈ W, a.2.character.conductor ≤ Q^3 ∧ |a.2.height| ≤ H
  test : ∀ (q : ℕ) [NeZero q] (h : q∣M) (e : AddChar (ZMod q) ℂ), e.IsPrimitive →
    ∀ {l u : ℝ} (β : ℝ), X≤l → l≤u →
      let F := kernel h e l u β
      ‖eval F (mul product ((1,unit M X)::Z) W)-F (unit M X)‖ ≤ E
private theorem eval_identity_row {M : ℕ} {X : ℝ} (f : Atom M X → ℂ) (R W : Series (Atom M X)) :
    eval f (mul product ((1,unit M X)::R) W) = eval f W+eval f (mul product R W) := by
  simp only [adjoint]
  have he (a : Atom M X) : product (unit M X) a=a := by
    rcases a with ⟨χ,t,⟨v⟩⟩; simp [Atom.product,Atom.unit,Envelope.mul,Envelope.unit]
  induction W with
  | nil => simp
  | cons a W ih => simp only [eval_cons,one_mul,he] at ih ⊢; rw [ih]; ring
theorem raw_model {M : ℕ} [NeZero M] {X : ℝ} (hX : 1<X)
    (R : Series (Atom M X)) {r : ℝ} (hR : mass R ≤ r) (hr1 : r<1) {Q : ℕ} {H d : ℝ}
    (hQ : 0<Q) (hH : 1≤H) (hd : 0≤d)
    (hc : 216 ≤ (Q:ℝ)*d^4) (ht : 24 ≤ d*Real.sqrt H) (K : ℕ) :
    ∃ W, Models R W Q H (1/(1-r)) (r^(K+1)+r/(1-r)*d) := by
  have hr := (mass_nonneg R).trans hR
  let S := approx product (keep Q H) (unit M X) R K
  have hunit : keep Q H (unit M X) = true := by
    simp [keep,Atom.unit,conductor_one,Nat.one_le_iff_ne_zero.mpr hQ.ne',show 0≤H by linarith]
  have hQQ : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
  refine ⟨S,⟨?_,?_,?_⟩⟩
  · exact (mass_approx product (keep Q H) (unit M X) R hr hR K).trans (geometric_bound hr hr1 K)
  · intro a ha
    have hs : a.2.character.conductor ≤ Q ∧ |a.2.height| ≤ H :=
      of_decide_eq_true (approx_support product (keep Q H) (unit M X) R hunit K a ha)
    exact ⟨hs.1.trans hQQ,hs.2⟩
  · intro q _ h e he l u β hl hlu
    let F := kernel (X:=X) h e l u β
    change ‖eval F (mul product ((1,unit M X)::R) S)-F (unit M X)‖ ≤ _
    rw [eval_identity_row]
    exact model_approximation h e he β hX hl hlu hQ hH hd hc ht R hr hr1 hR K
end GreenProjectedInverse

namespace GreenProjectedInverse
open GreenPrimeModel
open Atom
section
variable {M : ℕ} [NeZero M]
private theorem nat_val_char (e : AddChar (ZMod M) ℂ) (n : ℕ) :
    e (n:ZMod M) = e 1 ^ n := by
  simpa only [nsmul_eq_mul,mul_one] using e.map_nsmul_eq_pow n (1:ZMod M)
theorem primitive_pull (e : AddChar (ZMod M) ℂ) :
    ∃ q : ℕ, ∃ hq : NeZero q, ∃ h : q∣M, ∃ ψ : AddChar (ZMod q) ℂ,
      ψ.IsPrimitive ∧ pullAdd h ψ = e := by
  let ζ := e 1
  have hζ : ζ^M = 1 := by rw [← nat_val_char, ZMod.natCast_self,AddChar.map_zero_eq_one]
  let q := orderOf ζ
  have hd : q ∣ M := orderOf_dvd_of_pow_eq_one hζ
  haveI : NeZero q := ⟨fun he => (NeZero.ne M) (zero_dvd_iff.mp (he ▸ hd))⟩
  let ψ := AddChar.zmodChar q (pow_orderOf_eq_one ζ)
  refine ⟨q,inferInstance,hd,ψ,AddChar.zmodChar_primitive_of_primitive_root q (IsPrimitiveRoot.orderOf ζ),?_⟩
  ext x
  rw [← ZMod.natCast_zmod_val x]
  change ψ (ZMod.castHom hd (ZMod q) (↑x.val)) = _
  rw [map_natCast,AddChar.zmodChar_apply',nat_val_char]
def response {X : ℝ} (s : Series (Atom M X)) (H : ZMod M → ℂ)
    (l u β : ℝ) : ℂ :=
  (∑ z : (ZMod M)ˣ, H z * ∫ x in l..u, eval (value x z) s * GreenMellin.oscillation 0 β x)/(M.totient:ℂ)
private theorem normalized_response {X l u : ℝ} (hX : 1<X)
    (hl : X≤l) (hlu : l≤u) (s : Series (Atom M X)) {q : ℕ} (h : q∣M)
    (e : AddChar (ZMod q) ℂ) (β : ℝ) :
    response s (pullAdd h e) l u β = eval (kernel h e l u β) s * (u:ℂ) := by
  rw [tested_integral s h e β hX hl hlu]
  unfold response
  have hx : (u:ℂ) ≠ 0 := by exact_mod_cast ((zero_lt_one.trans hX).trans_le (hl.trans hlu)).ne'
  rw [← div_div,mul_comm _ (u:ℂ),mul_div_cancel₀ _ hx]
theorem additive_response {X l u H L E : ℝ} {Q : ℕ}
    (hX : 1<X) (hl : X≤l) (hlu : l≤u) (Z W : Series (Atom M X))
    (hm : Models Z W Q H L E) (e : AddChar (ZMod M) ℂ) (β : ℝ) :
    ‖response (mul product ((1,unit M X)::Z) W) e l u β - response [(1,unit M X)] e l u β‖ ≤ u*E := by
  obtain ⟨q,hq,h,ψ,hψ,rfl⟩ := primitive_pull e
  rw [normalized_response hX hl hlu,normalized_response hX hl hlu,←sub_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ((zero_lt_one.trans hX).trans_le (hl.trans hlu)).le,mul_comm u]
  apply mul_le_mul_of_nonneg_right _ ((zero_lt_one.trans hX).trans_le (hl.trans hlu)).le
  simpa only [eval_cons,eval_nil,one_mul,add_zero] using hm.test q h ψ hψ β hl hlu
end
end GreenProjectedInverse

namespace GreenShort
open Complex GreenProjectedInverse GreenFamilyDetector GreenMellin GreenDyadicMinor
open scoped Classical
def atomPeriod {M k : ℕ} (χ : DirichletCharacter ℂ M) (H : ZMod k→ℂ)
    (v : (ZMod (Nat.lcm k χ.conductor))ˣ) : ℂ :=
  H (ZMod.unitsMap (Nat.dvd_lcm_left ..) v) *
    χ.primitiveCharacter (ZMod.unitsMap (Nat.dvd_lcm_right ..) v)
theorem atomPeriod_unit {M k : ℕ} (hk : k∣M) (χ : DirichletCharacter ℂ M) (H : ZMod k→ℂ)
    (v : (ZMod M)ˣ) :
    atomPeriod χ H (ZMod.unitsMap (Nat.lcm_dvd hk χ.conductor_dvd_level) v) = H (ZMod.unitsMap hk v)*χ v := by
  have comp {m t : ℕ} (hm : m∣t) (ht : t∣M) : ZMod.unitsMap hm (ZMod.unitsMap ht v)=ZMod.unitsMap (hm.trans ht) v :=
    DFunLike.congr_fun (ZMod.unitsMap_comp hm ht) v
  unfold atomPeriod
  rw [comp,comp]
  congr 1
  have he := changeLevel_eq_cast_of_dvd χ.primitiveCharacter χ.conductor_dvd_level v
  rw [changeLevel_primitiveCharacter] at he
  simpa only [ZMod.unitsMap_val] using he.symm
private theorem unit_reduction {m M n : ℕ} (h : m∣M) (hn : n.Coprime M) :
    ZMod.unitsMap h (ZMod.unitOfCoprime n hn)= ZMod.unitOfCoprime n (hn.coprime_dvd_right h) := by
  apply Units.ext
  simp [ZMod.unitsMap_def]
theorem atomPeriod_nat {M k n : ℕ} (hk : k∣M) (χ : DirichletCharacter ℂ M) (H : ZMod k→ℂ)
    (hn : n.Coprime M) : unitValue (atomPeriod χ H) n = H n*χ (n:ZMod M) := by
  have h := atomPeriod_unit hk χ H (ZMod.unitOfCoprime n hn)
  rw [unit_reduction,unit_reduction,ZMod.coe_unitOfCoprime] at h
  have hm' : n.Coprime (k.lcm χ.conductor) := hn.coprime_dvd_right (Nat.lcm_dvd hk χ.conductor_dvd_level)
  rw [unitValue,dif_pos hm']
  exact h
theorem split_test {X : ℝ} (A : Envelope X) (t β x : ℝ) :
    test A.val t β x = ((A.val x:ℂ)*oscillation t 0 x)*oscillation 0 β x := by
  rw [test,mul_assoc,Atom.phase_product]
section
variable {M k : ℕ}
include M k
def actualRow {X : ℝ} (H : ZMod k→ℂ) (β a b : ℝ) (v : Atom M X) : ℂ :=
  ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊, logPrime p*H p*oscillation 0 β p*atomNat p v
def modelRow [NeZero M] (hk : k∣M) {X : ℝ} (H : ZMod k→ℂ) (β a b : ℝ)
    (Z : Series (Atom M X)) (v : Atom M X) : ℂ :=
  (∑ u : (ZMod M)ˣ, H (ZMod.unitsMap hk u)*∫ x in a..b, oscillation 0 β x *
    (1+eval (Atom.value x u) Z)*Atom.value x u v)/(M.totient:ℂ)
private theorem physical_row [NeZero M] (hk : k∣M) {X a b : ℝ}
    (H : ZMod k→ℂ) (β : ℝ) (hX : 1<X) (ha : X≤a) (hab : a≤b)
    (Z : Series (Atom M X)) (v : Atom M X) :
    (∫ x in a..b, test v.envelope.val v.height β x*((∑ u : (ZMod M)ˣ,
      atomPeriod v.character H (ZMod.unitsMap (Nat.lcm_dvd hk v.character.conductor_dvd_level) u)*
      (1+eval (Atom.value x u) Z))/(M.totient:ℂ))) = modelRow hk H β a b Z v := by
  rw [modelRow,sum_weighted_integral hab (fun u => H (ZMod.unitsMap hk u)),←intervalIntegral.integral_div]
  · apply intervalIntegral.integral_congr; intro x _
    dsimp only
    rw [←mul_div_assoc,mul_sum]
    congr 1; apply sum_congr rfl; intro u _
    rw [atomPeriod_unit hk,split_test]
    dsimp only [Atom.value]; ring
  · intro u
    exact ((Atom.phase_continuous _ _ (by linarith)).mul (continuousOn_const.add
      (Atom.eval_cont (hX.trans_le ha) Z u))).mul (Atom.value_cont (hX.trans_le ha) v u)
private theorem actual_row (hk : k∣M) {X a b : ℝ} (H : ZMod k→ℂ)
    (β : ℝ) (v : Atom M X) (small : ∀ p, p.Prime → p∣M → p≤⌊a⌋₊) :
    (∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊, test v.envelope.val v.height β p*
      (if p.Prime then (Real.log (p:ℝ):ℂ)*unitValue (atomPeriod v.character H) p else 0)) =
      actualRow H β a b v := by
  apply sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · have cop := prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt (mem_Ioc.mp hp).1) (small p prime h))
    rw [if_pos prime,atomPeriod_nat hk _ _ cop,split_test]
    simp only [logPrime,prime,if_true,atomNat,archWeight]; ring
  · simp [prime,logPrime]
end
section
variable {M k : ℕ} {X : ℝ} (H : ZMod k→ℂ) (β a b : ℝ) (W : Series (Atom M X))
def actualSeries : ℂ :=
  ∑ p∈Ioc ⌊a⌋₊ ⌊b⌋₊, logPrime p*H p*oscillation 0 β p*eval (atomNat p) W
private theorem actual_eval :
    actualSeries H β a b W=eval (actualRow H β a b) W := by
  induction W with
  | nil => simp [actualSeries]
  | cons w s ih =>
    rw [eval_cons,←ih]
    simp only [actualSeries,eval_cons,mul_add,sum_add_distrib,actualRow,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem model_eval {M k : ℕ} [NeZero M] (hk : k∣M) {X a b : ℝ} (ha : 1<a) (hab : a≤b)
    (H : ZMod k→ℂ) (β : ℝ) (Z W : Series (Atom M X)) :
    response (mul Atom.product ((1,Atom.unit M X)::Z) W) (fun y => H (ZMod.castHom hk (ZMod k) y)) a b β =
      eval (modelRow hk H β a b Z) W := by
  let G := fun (u : (ZMod M)ˣ) (x : ℝ) => oscillation 0 β x*(1+eval (Atom.value x u) Z)
  have hc (u : (ZMod M)ˣ) : ContinuousOn (G u) (Set.Icc a b) := by
    apply ContinuousOn.mul _ (continuousOn_const.add (Atom.eval_cont ha Z u))
    exact Atom.phase_continuous _ _ (by linarith)
  apply Eq.trans _ (Atom.integral_rows ha hab W (fun z => H (ZMod.unitsMap hk z)) G hc (M.totient:ℂ))
  unfold response
  congr 1; apply sum_congr rfl; intro u _
  congr 1
  apply intervalIntegral.integral_congr; intro x _
  dsimp only [G]
  rw [eval_mul Atom.product _ (Atom.value_product _ _),eval_cons,Atom.value_unit]
  ring
private theorem eval_error {ι : Type*} (s : Series ι) (f g : ι→ℂ) (E : ℝ)
    (h : ∀ w∈s, ‖f w.2-g w.2‖≤E) : ‖eval f s-eval g s‖ ≤ mass s*E := by
  have hsub : eval f s-eval g s = eval (fun x => f x-g x) s := by
    clear h
    induction s with
    | nil => simp
    | cons a s ih => simp only [eval_cons]; linear_combination ih
  rw [hsub]; exact norm_eval _ s h
theorem series_response {η B : ℝ} (hη : 0<η) (hη' : η≤1/8) (hB : 100≤B) (hBη : 4≤B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (M k : ℕ) [NeZero M] [NeZero k] (hk : k∣M),
    ∀ (X a b : ℝ) (hX : 1<X), T^B≤a → X≤a → a≤b → b≤T^(2*B) →
    (∀ p, p.Prime → p∣M → p≤⌊a⌋₊) → ∀ (H : ZMod k→ℂ) (C : ℝ), 0<C → (∀ u : (ZMod k)ˣ, ‖H u‖≤C) →
    ∀ (hd : ∀ z∈zeroLabels T (1-η) T (by linarith), z.1∣M)
      (hr : ∀ z∈zeroLabels T (1-η) T (by linarith), realPart z≤1) (β J K : ℝ) (W : Series (Atom M X)),
      J≤T → (∀ w∈W, (k.lcm w.2.character.conductor:ℝ)≤J ∧ |w.2.height|≤K) →
      let Z := rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr
      ‖actualSeries H β a b W -
        response (mul Atom.product ((1,Atom.unit M X)::Z) W) (fun y => H (ZMod.castHom hk (ZMod k) y)) a b β‖
        ≤ mass W*(C*J*(3*(b/T^(9/20:ℝ)))*(3+(b/X)*K+b*|β|)) := by
  filter_upwards [periodic_prime_model hη hη' hB hBη,eventually_gt_atTop (1:ℝ)] with T hR hT
  intro M k _ _ hk X a b hX hTa ha hab hbT small H C hC hH hd hr β J K W hJ hW
  let Z := rootSeries T hX (zeroLabels T (1-η) T (show 0<1-η by linarith)) hd hr
  dsimp only
  rw [actual_eval,model_eval hk (hX.trans_le ha) hab]
  apply eval_error
  intro w hw
  obtain ⟨hc,ht⟩ := hW w hw
  let v := w.2
  let m := k.lcm v.character.conductor
  let : NeZero m := ⟨Nat.lcm_ne_zero (NeZero.ne k) v.character.conductor_ne_zero⟩
  have hm : m ∣ M := Nat.lcm_dvd hk v.character.conductor_dvd_level
  have hmT : (m:ℝ) ≤ T := hc.trans hJ
  obtain ⟨hF',hFc,hvar⟩ := test_control (zero_lt_one.trans hX) ha hab v.envelope.rate.2 v.height β
  let P := atomPeriod v.character H
  have bound (u) : ‖P u‖ ≤ C := by
    rw [show P u = _ * _ from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.character.primitiveCharacter.norm_le_one _)).trans (hH _)
  have h := hR m hmT a b hTa hab hbT (test v.envelope.val v.height β) hF' hFc P C hC.le bound
  rw [integral_haar_zeroProfile hm P hη' hmT hX hd hr ((zero_lt_one.trans hX).trans_le ha) hab (test v.envelope.val v.height β)
    (fun x hx => (hF' x hx).continuousAt.continuousWithinAt)] at h
  dsimp only [P] at h
  rw [actual_row hk H β v small,physical_row hk H β hX ha hab] at h
  have hf : (((k.lcm w.2.character.conductor).totient):ℝ)≤J := (by exact_mod_cast Nat.totient_le (k.lcm w.2.character.conductor) :
      (((k.lcm w.2.character.conductor).totient):ℝ) ≤ k.lcm w.2.character.conductor).trans hc
  have hJ0 := (Nat.cast_nonneg (k.lcm w.2.character.conductor) : (0:ℝ)≤_).trans hc
  have h0 : 0≤X := (zero_lt_one.trans hX).le
  have hb0 := (h0.trans ha).trans hab
  have hT0 := (zero_lt_one.trans hT).le
  have area := intervalIntegral.integral_nonneg (μ:=volume) hab (fun x _ => norm_nonneg (deriv (test v.envelope.val v.height β) x))
  change ‖test v.envelope.val v.height β a‖+‖test v.envelope.val v.height β b‖+(∫ x in a..b,‖deriv (test v.envelope.val v.height β) x‖) ≤ _ at hvar
  have control := hvar.trans (show 3+(b/X)*|v.height|+b*|β| ≤ 3+(b/X)*K+b*|β| by gcongr)
  apply h.trans
  calc _ ≤ C*(J*(3*(b/T^(9/20:ℝ))*(3+(b/X)*K+b*|β|))) := by
              gcongr
       _ = _ := by ring
end GreenShort

namespace GreenProjectedInverse
open GreenPrimeModel
def rowTest {d q M : ℕ} [NeZero q] (hd : d∣M) (hq : q∣M) (a : ZMod q) (z : ZMod M) : ℂ :=
  divisorWeight d ((ZMod.castHom hd (ZMod d)) (z-1)).val *
    pullAdd hq (ZMod.stdAddChar.mulShift a) (z-1)
theorem rowTest_cast {d q M m : ℕ} [NeZero q] (hd : d∣m) (hq : q∣m) (h : m∣M)
    (a : ZMod q) (z : ZMod M) :
    rowTest hd hq a (ZMod.castHom h (ZMod m) z) = rowTest (hd.trans h) (hq.trans h) a z := by
  have cast {k : ℕ} (hk : k∣m) (x : ZMod M) :
      ZMod.castHom hk (ZMod k) (ZMod.castHom h (ZMod m) x) = ZMod.castHom (hk.trans h) (ZMod k) x :=
    DFunLike.congr_fun (ZMod.castHom_comp hk h) x
  change divisorWeight d _ * ZMod.stdAddChar (a * ZMod.castHom hq (ZMod q) (_ - 1)) =
    divisorWeight d _ * ZMod.stdAddChar (a * ZMod.castHom (hq.trans h) (ZMod q) (z-1))
  rw [←map_one (ZMod.castHom h (ZMod m)),←map_sub,cast,cast]
theorem rowTest_main {d q M : ℕ} [NeZero q] [NeZero M] (hd0 : 0<d)
    (hd : d∣M) (hq : q∣M) (a : ZMod q) :
    (∑ z : (ZMod M)ˣ, rowTest hd hq a z)/(M.totient:ℂ) = mainCoeff d q a := by
  classical
  let m := d.lcm q
  haveI : NeZero m := ⟨Nat.lcm_ne_zero hd0.ne' (NeZero.ne _)⟩
  have hd' : d∣m := Nat.dvd_lcm_left _ _
  have hq' : q∣m := Nat.dvd_lcm_right _ _
  have h : m∣M := Nat.lcm_dvd hd hq
  let f : ZMod m → ℂ := rowTest hd' hq' a
  have push := push_average (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) (fun u => f u)
  simp only [ZMod.card_units_eq_totient,ZMod.unitsMap_val] at push
  change (∑ z : (ZMod M)ˣ, f (ZMod.castHom h (ZMod m) z))/_ = _ at push
  simp only [f,rowTest_cast] at push
  rw [push,mainCoeff,dif_neg hd0.ne']
  rfl
end GreenProjectedInverse

namespace GreenProjectedInverse
open GreenPrimeModel
open scoped ZMod
open Atom
def responseMap {M : ℕ} [NeZero M] {X : ℝ} (s : Series (Atom M X)) (l u β : ℝ) :
    (ZMod M → ℂ) →ₗ[ℂ] ℂ where
  toFun H := response s H l u β
  map_add' f g := by simp only [response,Pi.add_apply,add_mul,sum_add_distrib,add_div]
  map_smul' c f := by simp only [response,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,RingHom.id_apply]; ring
section
variable {M d q : ℕ} [NeZero M]
theorem row_bound [NeZero q] [NeZero d] (hd : d∣M) (hq : q∣M)
    (a : ZMod q) (hs : Squarefree d) (μ : (ZMod M → ℂ) →ₗ[ℂ] ℂ) {E : ℝ}
    (hμ : ∀ e : AddChar (ZMod M) ℂ, ‖μ e‖ ≤ E) : ‖μ (rowTest hd hq a)‖ ≤ (d:ℝ)^3*E := by
  let w (r : ZMod d) := divisorWeight d r.val
  obtain ⟨c,hc,inv⟩ := periodic_expansion w (fun j => divisor_norm d j.val hs)
  let e (k : ZMod d) := (pullAdd hd (ZMod.stdAddChar.mulShift k)) * (pullAdd hq (ZMod.stdAddChar.mulShift a))
  have decomp : rowTest hd hq a = ∑ k : ZMod d, (c k*e k (-1)) • (e k : ZMod M → ℂ) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change w (ZMod.castHom hd (ZMod d) (z-1)) * _ = _
    rw [inv,sum_mul]
    apply sum_congr rfl
    intro k _
    have hz := (e k).map_add_eq_mul (-1) z
    rw [show -1+z=z-1 by ring] at hz
    simp only [mul_assoc,← hz]
    rfl
  rw [decomp,map_sum]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _ : ZMod d, (d:ℝ)^2*E := by
         apply sum_le_sum; intro k _
         rw [map_smul,smul_eq_mul,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
         exact mul_le_mul (hc _) (hμ _) (norm_nonneg _) (sq_nonneg _)
       _ = _ := by simp; ring
theorem divisor_response [NeZero d] [NeZero q]
    (hd : d∣M) (hq : q∣M) (a : ZMod q) (hs : Squarefree d)
    {X l u H L E : ℝ} {Q : ℕ} (hX : 1<X) (hl : X≤l) (hlu : l≤u)
    (Z W : Series (Atom M X)) (hm : Models Z W Q H L E) (β : ℝ) :
    ‖response (mul product ((1,unit M X)::Z) W) (rowTest hd hq a) l u β -
      mainCoeff d q a * ∫ x in l..u, GreenMellin.oscillation 0 β x‖ ≤ (d:ℝ)^3*(u*E) := by
  let s := mul product ((1,unit M X)::Z) W
  let H₀ := rowTest hd hq a
  have h := row_bound hd hq a hs (responseMap s l u β - responseMap [(1,unit M X)] l u β)
    (additive_response hX hl hlu Z W hm · β)
  change ‖response s H₀ l u β - response [(1,unit M X)] H₀ l u β‖ ≤ _ at h
  have hbase : response [(1,unit M X)] H₀ l u β = mainCoeff d q a * ∫ x in l..u, GreenMellin.oscillation 0 β x := by
    simp only [response,eval_cons,eval_nil,value_unit,one_mul,add_zero,← sum_mul]
    rw [← rowTest_main (NeZero.pos d) hd hq a]
    dsimp only [H₀]; ring
  exact hbase ▸ h
end
end GreenProjectedInverse

namespace GreenMajorRows
open GreenPrimeModel GreenDyadicMinor GreenShort GreenProjectedInverse
theorem numerator_unit (r : ℚ) : IsUnit (r.num : ZMod r.den) := by
  simpa [isCoprime_zero_right] using r.isCoprime_num_den.map (Int.castRingHom (ZMod r.den))
theorem phase_rat (r : ℚ) (n : ℕ) :
    phase (n*(r:ℝ)) = @ZMod.stdAddChar r.den ⟨r.den_nz⟩ ((r.num:ZMod r.den)*n) := by
  let : NeZero r.den := ⟨r.den_nz⟩
  have h := ZMod.stdAddChar_coe (N:=r.den) (r.num*n)
  push_cast at h
  rw [h]
  unfold phase
  rw [Rat.cast_def]
  push_cast; congr 1; ring
def baseTest (d q : ℕ) [NeZero q] (a : ZMod q) : ZMod (d.lcm q) → ℂ :=
  rowTest (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..) a
theorem base_bound {d q : ℕ} [NeZero q] (hs : Squarefree d) (a : ZMod q) (x : ZMod (d.lcm q)) :
    ‖baseTest d q a x‖ ≤ (d:ℝ)^2 := by
  let : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hs.ne_zero (NeZero.ne _)⟩
  simpa only [baseTest,rowTest,norm_mul,AddChar.norm_apply,mul_one] using divisor_norm d
    ((ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d)) (x-1)).val hs
theorem base_nat {d q p : ℕ} [NeZero q] (a : ZMod q) (hp : 0<p) :
    baseTest d q a p = divisorWeight d (p-1) * ZMod.stdAddChar (a*((p-1:ℕ):ZMod q)) := by
  change divisorWeight d ((ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d)) ((p:ZMod (d.lcm q))-1)).val * ZMod.stdAddChar (a*(ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) ((p:ZMod (d.lcm q))-1))) = _
  rw [← Nat.cast_one (R:=ZMod (d.lcm q)), ← Nat.cast_sub hp,map_natCast,map_natCast]
  congr 1
  apply divisor_period
  rw [ZMod.val_natCast]
  simp [Nat.ModEq]
theorem osc_phase (β x : ℝ) : GreenMellin.oscillation 0 (2*Real.pi*β) x = phase (x*β) := by
  unfold GreenMellin.oscillation phase
  simp only [zero_mul,zero_add]
  congr 3 <;> ring
def raw {M : ℕ} {X : ℝ} (W : Series (Atom M X)) (r : ℚ) (β : ℝ) (d l u : ℕ) : ℂ :=
  have : NeZero r.den := ⟨r.den_nz⟩
  ∑ p∈Ioc l u, logPrime p * baseTest d r.den (r.num:ZMod r.den) p *
    GreenMellin.oscillation 0 (2*Real.pi*β) p * eval (atomNat p) W
theorem seriesRow_eq {M D l u : ℕ} {X : ℝ} (W : Series (Atom M X)) (r : ℚ) (β : ℝ) :
    seriesRow W ((r:ℝ)+β) D l u = phase (-β) * ∑ d ∈ (Icc 1 D).filter Squarefree, raw W r β d l u := by
  have : NeZero r.den := ⟨r.den_nz⟩
  unfold raw seriesRow correctingWeight
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro p hp
  simp only [mul_sum,sum_mul]
  by_cases hprime : p.Prime
  swap
  · simp [logPrime,hprime]
  apply sum_congr rfl; intro d hd
  rw [base_nat _ hprime.pos,←phase_rat,osc_phase,Nat.cast_sub hprime.pos,Nat.cast_one]
  have hphase : phase (((p:ℝ)-1)*((r:ℝ)+β))=phase (-β)*phase (((p:ℝ)-1)*(r:ℝ))*phase ((p:ℝ)*β) := by
    rw [←phase_add,←phase_add]; congr 1; ring
  rw [hphase]
  ring
theorem main_integral (β a b : ℝ) (c : ℂ) :
    phase (-β)*(c*∫ x in a..b, GreenMellin.oscillation 0 (2*Real.pi*β) x) =
      ∫ x in a..b, c*phase ((x-1)*β) := by
  rw [← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro x _
  dsimp only
  rw [osc_phase,show (x-1)*β=-β+x*β by ring,phase_add]
  ring
theorem combine {M D l v : ℕ} {X b : ℝ} (W : Series (Atom M X)) (r : ℚ) (β : ℝ) {e : ℝ}
    (he : 0≤e)
    (est : ∀ d ∈ (Icc 1 D).filter Squarefree,
      ‖raw W r β d l v - @mainCoeff d r.den ⟨r.den_nz⟩ r.num *
        ∫ x in (l:ℝ)..b, GreenMellin.oscillation 0 (2*Real.pi*β) x‖ ≤ (d:ℝ)^3*e) :
    ‖seriesRow W ((r:ℝ)+β) D l v -
      ∫ x in (l:ℝ)..b, @totalCoeff D r.den ⟨r.den_nz⟩ r.num * phase ((x-1)*β)‖ ≤ (D:ℝ)^4*e := by
  have : NeZero r.den := ⟨r.den_nz⟩
  rw [seriesRow_eq _ _ _,← main_integral,←mul_sub,norm_mul,norm_phase,one_mul,totalCoeff,sum_mul,←sum_sub_distrib]
  exact sum_divisor_errors D _ he est
end GreenMajorRows

namespace GreenProjectedInverse
open Real GreenFamilyDetector
open scoped Classical
private theorem absorb_scale (C : ℝ) {a b : ℝ} (hab : a<b) :
    ∀ᶠ T : ℝ in atTop, C*T^a ≤ T^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with T hC hT
  conv_rhs => rw [show b=(b-a)+a by ring,rpow_add hT]
  exact mul_le_mul_of_nonneg_right hC (rpow_nonneg hT.le _)
private theorem floor_half {y : ℝ} (hy : 1≤y) : y/2 ≤ (⌊y⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one y
  have hh : (1:ℝ)≤⌊y⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff y).mpr hy
  linarith
def closedSeries (T η : ℝ) (hη : η≤1/8) {X : ℝ} (hX : 1<X) : Series (Atom (commonLevel T) X) :=
  have hσ : 0<1-η := by linarith
  rootSeries T hX (zeroLabels T (1-η) T hσ) (fun _ h => label_dvd_common h)
    (fun _ h => (label_range h).2.le)
theorem corrected_projection_loss {T θ : ℝ} (hT : 1≤T) (hθ : 0≤θ) :
    (⌊T^(θ/100)⌋₊:ℝ)^4*T^(-θ/6) ≤ T^(-θ/8) := by
  have hT0 := zero_lt_one.trans_le hT
  calc _ ≤ (T^(θ/100))^4*T^(-θ/6) := by gcongr; exact Nat.floor_le (by positivity)
       _ = T^((θ/100)*4+(-θ/6)) := by rw [← rpow_mul_natCast hT0.le, ← rpow_add hT0]; norm_num
       _ ≤ _ := rpow_le_rpow_of_exponent_le hT (by linarith)
theorem projected_prime_scale :
    ∃ η B θ : ℝ, ∃ hη : η≤1/8, 0<η ∧ 100≤B ∧ 4≤B*η ∧ 0<θ ∧ θ≤1/10000 ∧
      ∀ᶠ T : ℝ in atTop, ∀ {X : ℝ} (hX : 1<X), T^B ≤ X →
        ∃ W, Models (closedSeries T η hη hX) W ⌊T^θ⌋₊ (T^θ) (T^(1/1000:ℝ)) (T^(-θ/6)) := by
  let s : ℝ := 1/1000000
  obtain ⟨σ,B₀,hσ,_,hσ1,hB₀,HW⟩ := siegel_mass (show 0<s by norm_num [s])
  let η := min (1/8:ℝ) (1-σ)
  let B := max (max 100 B₀) (4/η)
  let θ : ℝ := 1/10000
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη' : η≤1/8 := min_le_left ..
  have hB : 100 ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hB' : B₀ ≤ B := (le_max_right ..).trans (le_max_left ..)
  have hBη : 4≤B*η := (div_le_iff₀ hη).mp (le_max_right ..)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have Hθ : θ≤1/10000 := le_rfl
  have hησ : σ≤1-η := by have hh : η≤1-σ := min_le_right ..; linarith
  refine ⟨η,B,θ,hη',hη,hB,hBη,hθ,Hθ,?_⟩
  filter_upwards [HW,absorb_scale 2 (show s-θ/5 < -θ/6 by norm_num [s,θ]),
    (tendsto_rpow_atTop (show 0<θ/5 by linarith)).eventually (eventually_ge_atTop (432:ℝ)),
    (tendsto_rpow_atTop (show 0<3*θ/10 by linarith)).eventually (eventually_ge_atTop (24:ℝ)),
    eventually_gt_atTop (1:ℝ)] with T hw herr hgauss htime hT
  intro X hX hXB
  let Q := ⌊T^θ⌋₊
  let d := T^(-θ/5)
  have hp := zero_lt_one.trans hT
  have hQ' : 1≤T^θ := one_le_rpow hT.le hθ.le
  have hQ : 0<Q := (Nat.one_le_floor_iff _).mpr hQ'
  have hd : 0<d := rpow_pos_of_pos hp _
  have hc : 216 ≤ (Q:ℝ)*d^4 := by
    have hh := mul_le_mul_of_nonneg_right (floor_half hQ') (pow_nonneg hd.le 4)
    calc 216 ≤ T^(θ/5)/2 := by linarith
         _ = T^θ/2*d^4 := by
           dsimp [d]; rw [div_mul_eq_mul_div,← rpow_mul_natCast hp.le, ←rpow_add hp]
           congr 2; norm_num
         _ ≤ _ := hh
  have ht : 24 ≤ d*Real.sqrt (T^θ) := by
    dsimp [d]; rw [sqrt_eq_rpow, ←rpow_mul hp.le, ←rpow_add hp]
    rwa [show -θ/5 + θ*(1/2) = 3*θ/10 by ring]
  have hS : zeroLabels T (1-η) T (by linarith : 0<1-η) ⊆ zeroLabels T σ T hσ := by
    rw [←label_filter hσ hησ]
    exact filter_subset .. 
  let R := closedSeries T η hη' hX
  let r := 1-T^(-s)
  have hr1 : r<1 := by dsimp [r]; linarith [rpow_pos_of_pos hp (-s)]
  have hR : mass R ≤ r := by
    have h := rootSeries_budget hX hp ((rpow_le_rpow_of_exponent_le hT.le hB').trans hXB)
      (zeroLabels T (1-η) T (by linarith : 0<1-η)) (fun _ ha => label_dvd_common ha)
      (fun _ ha => (label_range ha).2.le) (fun _ ha => (by linarith : 0≤1-η).trans (label_range ha).1)
    apply h.trans
    exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => mul_nonneg (by positivity) (exp_pos _).le)).trans hw
  have hr := (mass_nonneg R).trans hR
  have hcost : 1/(1-r) = T^s := by simp [r,rpow_neg hp.le]
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one hd hr1
  have hK' : r^(K+1) ≤ d := by rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hr K) hr1.le).trans hK.le
  obtain ⟨W,hW⟩ := raw_model hX R hR hr1 hQ hQ' hd.le hc ht K
  refine ⟨W,hW.mass_le.trans (hcost.le.trans (rpow_le_rpow_of_exponent_le hT.le (by norm_num [s]))),hW.support,?_⟩
  intro q _ h e he l u β hl hlu
  apply (hW.test q h e he β hl hlu).trans
  apply le_trans _ herr
  have h' : r/(1-r) ≤ T^s := (div_le_div_of_nonneg_right hr1.le (by linarith)).trans_eq hcost
  have h1 : 1 ≤ T^s := one_le_rpow hT.le (by norm_num [s])
  calc r^(K+1)+r/(1-r)*d ≤ T^s*d+T^s*d := add_le_add (hK'.trans (le_mul_of_one_le_left hd.le h1)) (mul_le_mul_of_nonneg_right h' hd.le)
       _ = 2*T^(s-θ/5) := by dsimp [d]; rw [sub_eq_add_neg,rpow_add hp]; ring
end GreenProjectedInverse

namespace GreenProjectedInverse
open Real
theorem primes_common {T : ℝ} {l p : ℕ} (hl : ⌊T⌋₊ ≤ l) (hp : p.Prime)
    (h : p∣commonLevel T) : p≤l := (hp.dvd_factorial.mp h).trans hl
theorem arc_budgets {B θ : ℝ} (hB : 100≤B) (hθ : 0<θ) (hθ' : θ≤1/10000) :
    let δ := 1/(12*B)
    0<δ ∧ δ≤1/4 ∧ ∀ᶠ T : ℝ in atTop,
      let Q := ⌊T^θ⌋₊
      let D := ⌊T^(θ/100)⌋₊
      ((Q^3*D:ℕ):ℝ) ≤ T^(3/100:ℝ) ∧
      (T^(1/5:ℝ)*Q^3*D ≤ T^(21/100:ℝ)) ∧
      (T^(1/1000:ℝ)*D^4*T^(21/100:ℝ)*(3+T^(θ/3+θ)+10*T^(1/5:ℝ))*6/T^(9/20:ℝ) ≤ T^(-3/100:ℝ)) ∧
      ∀ {X : ℝ}, T^B≤X → X≤T^(2*B) →
        X^δ ≤ T^(17/100:ℝ) ∧ (3+T^(θ/3+θ))*Q^3*D^4 ≤ X^(δ/16) ∧
        T^(1/1000:ℝ)*X^(1-δ/8) ≤ X*T^(-1/200:ℝ) := by
  let δ := 1/(12*B)
  have hBp : 0 < B := by linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ≤1/4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨hδ,hδ',?_⟩
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).eventually
    (eventually_ge_atTop (100:ℝ)),eventually_ge_atTop (1:ℝ)] with T h100 hT
  let Q := ⌊T^θ⌋₊
  let D := ⌊T^(θ/100)⌋₊
  have hp := zero_lt_one.trans_le hT
  have mono {a b : ℝ} (h : a≤b) := rpow_le_rpow_of_exponent_le hT h
  let ε : ℝ := 1/1000
  have floor_pow {a : ℝ} {n : ℕ} (ha : a*n≤ε) : (⌊T^a⌋₊:ℝ)^n ≤ T^ε := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) n).trans
    rw [←rpow_mul_natCast hp.le]
    exact mono ha
  have q3 : (Q:ℝ)^3 ≤ T^ε := floor_pow (by dsimp [ε]; linarith)
  have d1 : (D:ℝ) ≤ T^ε := (Nat.floor_le (by positivity)).trans (mono (by dsimp [ε]; linarith))
  have d4 : (D:ℝ)^4 ≤ T^ε := floor_pow (by dsimp [ε]; linarith)
  have absorb {C a b : ℝ} (hc : C≤100) (hab : 1/1000+a≤b) : C*T^a ≤ T^b :=
    (mul_le_mul_of_nonneg_right (hc.trans h100) (rpow_nonneg hp.le a)).trans
      ((rpow_add hp _ _).symm.le.trans (mono hab))
  have cross : (Q:ℝ)^3*D ≤ T^(ε+ε) := by rw [rpow_add hp]; gcongr
  refine ⟨?_,?_,?_,?_⟩
  · push_cast; exact cross.trans (mono (by norm_num [ε]))
  · change T^(1/5:ℝ)*(Q:ℝ)^3*D ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left cross (by positivity)).trans
      ((rpow_add hp ..).symm.le.trans (mono (by norm_num [ε])))
  · have v : 3+T^(θ/3+θ)+10*T^(1/5:ℝ) ≤ 14*T^(1/5:ℝ) := by
      linarith [one_le_rpow hT (show 0≤(1/5:ℝ) by norm_num),mono (show θ/3+θ≤1/5 by linarith)]
    rw [div_le_iff₀ (rpow_pos_of_pos hp _),←rpow_add hp]
    calc _ ≤ T^(1/1000:ℝ)*T^ε*T^(21/100:ℝ)*(14*T^(1/5:ℝ))*6 := by gcongr
         _ = 84*T^(1/1000+ε+21/100+1/5) := by simp only [rpow_add hp]; ring
         _ ≤ _ := absorb (by norm_num) (by norm_num [ε])
  · intro X hX hY
    have hXp := (rpow_pos_of_pos hp B).trans_le hX
    have low {a : ℝ} (ha : 0≤a) : T^(B*a) ≤ X^a := by
      rw [rpow_mul hp.le]; exact rpow_le_rpow (rpow_nonneg hp.le _) hX ha
    have hBδ : B*δ=1/12 := by dsimp [δ]; field_simp
    refine ⟨?_,?_,?_⟩
    · apply (rpow_le_rpow hXp.le hY hδ.le).trans
      rw [←rpow_mul hp.le]; apply mono; linarith only [hBδ]
    · have hc : 3+T^(θ/3+θ) ≤ 4*T^ε := by
        linarith [one_le_rpow hT (show 0≤ε by norm_num [ε]),mono (show θ/3+θ≤ε by dsimp [ε]; linarith)]
      calc (3+T^(θ/3+θ))*(Q:ℝ)^3*D^4 ≤ (4*T^ε)*T^ε*T^ε := by gcongr
           _ = 4*T^(ε+ε+ε) := by simp only [rpow_add hp]; ring
           _ ≤ T^(B*(δ/16)) := absorb (by norm_num) (by dsimp [ε]; linarith only [hBδ])
           _ ≤ _ := low (by positivity)
    · have lhs : T^(1/1000:ℝ) ≤ T^(-1/200:ℝ)*X^(δ/8) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (low (a:=δ/8) (by positivity)) (by positivity))
        rw [←rpow_add hp]
        exact mono (by linarith only [hBδ])
      rw [rpow_sub hXp,rpow_one]
      rw [show T^(1/1000:ℝ)*(X/X^(δ/8))=X*(T^(1/1000:ℝ)/X^(δ/8)) by ring]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (rpow_pos_of_pos hXp _)).mpr lhs) hXp.le
end GreenProjectedInverse

namespace GreenMajorRows
open Real GreenProjectedInverse GreenFamilyDetector
open GreenPrimeModel GreenDyadicMinor GreenShort
open scoped Classical
theorem scaled_major {η B θ : ℝ} (hη : 0<η) (hη' : η≤1/8) (hB : 100≤B)
    (hBη : 4≤B*η) (hθ : 0<θ) (hθ' : θ≤1/10000) :
    ∀ᶠ T : ℝ in atTop, ∀ (N : ℝ) (l : ℕ) (b : ℝ) (hl : 1<(l:ℝ)),
      0<N → T^B≤l → (l:ℝ)≤b → b≤N → N≤(l:ℝ)*T^(θ/3) → N≤T^(2*B) → ⌊T⌋₊≤l →
      ∀ W, Models (closedSeries T η hη' hl) W ⌊T^θ⌋₊ (T^θ) (T^(1/1000:ℝ)) (T^(-θ/6)) →
      ∀ (r : ℚ) (β : ℝ), (r.den:ℝ)≤T^(1/5:ℝ) → |β|≤T^(1/5:ℝ)/N →
      ‖seriesRow W ((r:ℝ)+β) ⌊T^(θ/100)⌋₊ l ⌊b⌋₊ -
        ∫ x in (l:ℝ)..b, @totalCoeff ⌊T^(θ/100)⌋₊ r.den ⟨r.den_nz⟩ r.num * phase ((x-1)*β)‖ ≤
        b*(2*T^(-θ/8)) := by
  filter_upwards [series_response hη hη' hB hBη,(arc_budgets hB hθ hθ').2.2,eventually_gt_atTop (1:ℝ)] with T hP hbudget hT
  intro N l b hl hN hTl hlb hbN hR hNT hfloor W hm r β hq hβ
  let D := ⌊T^(θ/100)⌋₊
  let Q := ⌊T^θ⌋₊
  let J := T^(21/100:ℝ)
  let V := 3+T^(θ/3+θ)+10*T^(1/5:ℝ)
  let E := T^(1/1000:ℝ)*J*(6*(b/T^(9/20:ℝ)))*V
  let Z := closedSeries T η hη' hl
  let M := commonLevel T
  have hM : NeZero M := inferInstanceAs (NeZero (commonLevel T))
  have : NeZero r.den := ⟨r.den_nz⟩
  have hT0 := zero_lt_one.trans hT
  have hD0 : (0:ℝ)≤D := Nat.cast_nonneg _
  have hQ1 : 1≤(Q:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (Nat.one_le_floor_iff _).mpr (one_le_rpow hT.le hθ.le))
  have hJ : J≤T := by simpa [J] using rpow_le_rpow_of_exponent_le hT.le (by norm_num : (21/100:ℝ)≤1)
  have hJ0 : 0≤J := rpow_nonneg hT0.le _
  have hV : 0≤V := by dsimp [V]; positivity
  have hb0 := (Nat.cast_nonneg l : (0:ℝ)≤l).trans hlb
  have hE : 0≤E := by dsimp [E]; positivity
  have hb' : b*|2*Real.pi*β| ≤ 10*T^(1/5:ℝ) := by
    have hβN := (le_div_iff₀ hN).mp hβ
    have ha := mul_le_mul_of_nonneg_left hbN (abs_nonneg β)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    calc b*(2*Real.pi*|β|) = (2*Real.pi)*(b*|β|) := by ring
         _ ≤ 10*T^(1/5:ℝ) := mul_le_mul (by linarith [pi_lt_four])
              (by linarith only [ha,hβN]) (by positivity) (by norm_num)
  have period {d c : ℕ} (hd : 0<d) (hD : d≤D) (hc : 0<c) (hQ : c≤Q^3) :
      ((d.lcm r.den).lcm c:ℝ) ≤ J := calc
    _ ≤ ((d.lcm r.den):ℝ)*c := by exact_mod_cast Nat.lcm_le_mul (Nat.lcm_pos hd r.den_pos) hc
    _ ≤ ((d:ℝ)*r.den)*c := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.lcm_le_mul hd r.den_pos
    _ ≤ ((D:ℝ)*T^(1/5:ℝ))*(Q:ℝ)^3 := by gcongr; exact_mod_cast hQ
    _ = T^(1/5:ℝ)*(Q:ℝ)^3*D := by ring
    _ ≤ _ := hbudget.2.1
  have DQ {d : ℕ} (hd : 0<d) (hD : d≤D) : (d.lcm r.den:ℝ)≤T := by
    have h := period hd hD (c:=1) (by norm_num) (by exact_mod_cast hQ1)
    simpa using h.trans hJ
  have small (p : ℕ) (hp : p.Prime) (h : p∣M) : p≤l := primes_common hfloor hp h
  have row {d : ℕ} (hd : d∈(Icc 1 D).filter Squarefree) :
      ‖raw W r β d l ⌊b⌋₊ - mainCoeff d r.den r.num * ∫ x in (l:ℝ)..b, GreenMellin.oscillation 0 (2*Real.pi*β) x‖ ≤
        (d:ℝ)^3*(E+b*T^(-θ/6)) := by
    obtain ⟨hrange,hs⟩ := mem_filter.mp hd
    obtain ⟨hd1,hD⟩ := mem_Icc.mp hrange
    have hd0 : 0<d := hd1
    have : NeZero d := ⟨hd0.ne'⟩
    have : NeZero (d.lcm r.den) := ⟨(Nat.lcm_pos hd0 r.den_pos).ne'⟩
    let hk := dvd_common (Nat.lcm_pos hd0 r.den_pos) (DQ hd0 hD)
    let H := baseTest d r.den (r.num:ZMod r.den)
    have hp := hP M (d.lcm r.den) hk l l b hl hTl le_rfl hlb (hbN.trans hNT)
      (fun p hp he => by simpa using small p hp he) H ((d:ℝ)^2) (by positivity) (fun u => base_bound hs _ _)
      (fun _ h => label_dvd_common h) (fun _ h => (label_range h).2.le)
      (2*Real.pi*β) J (T^θ) W hJ (fun w hw => ⟨period hd0 hD (Nat.pos_of_ne_zero w.2.character.conductor_ne_zero) (hm.support w hw).1,(hm.support w hw).2⟩)
    change ‖actualSeries _ _ (l:ℝ) b W - response _ (fun y => rowTest _ _ _ _) _ _ _‖ ≤ _ at hp
    simp_rw [rowTest_cast] at hp
    have he := divisor_response ((Nat.dvd_lcm_left d r.den).trans hk) ((Nat.dvd_lcm_right d r.den).trans hk)
      (r.num:ZMod r.den) hs hl le_rfl hlb Z W hm (2*Real.pi*β)
    have changeRaw : actualSeries H (2*Real.pi*β) l b W = raw W r β d l ⌊b⌋₊ := by
      simp only [actualSeries,raw,Nat.floor_natCast,H]
    rw [changeRaw] at hp
    have ratio : b/(l:ℝ) ≤ T^(θ/3) :=
      (div_le_iff₀ (zero_lt_one.trans hl)).mpr ((hbN.trans hR).trans_eq (mul_comm ..))
    have hvr : 3+b/l*T^θ+b*|2*Real.pi*β| ≤ V := by
      dsimp [V]; rw [rpow_add hT0]
      gcongr
    have hs : (d:ℝ)^2≤(d:ℝ)^3 := pow_le_pow_right₀ (by exact_mod_cast hd1) (by norm_num)
    have herr : mass W*((d:ℝ)^2*J*(3*(b/T^(9/20:ℝ)))*(3+b/l*T^θ+b*|2*Real.pi*β|)) ≤ (d:ℝ)^3*E := by
      calc _ ≤ T^(1/1000:ℝ)*((d:ℝ)^3*J*(6*(b/T^(9/20:ℝ)))*V) := by
                 gcongr <;> first | exact hm.mass_le | norm_num
           _ = _ := by dsimp [E]; ring
    rw [mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hp.trans herr) he)
  have ans := combine W r β (v:=⌊b⌋₊) (b:=b) (he:=add_nonneg hE (mul_nonneg hb0 (rpow_nonneg hT0.le _)))
    (fun d hd => row hd)
  apply ans.trans
  have hE' : (D:ℝ)^4*E ≤ b*T^(-3/100:ℝ) := calc
    _ = b*(T^(1/1000:ℝ)*(D:ℝ)^4*T^(21/100:ℝ)*V*6/T^(9/20:ℝ)) := by dsimp [E,J]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget.2.2.1 hb0
  have hE'' : b*T^(-3/100:ℝ) ≤ b*T^(-θ/8) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT.le (by linarith)) hb0
  have hD' := mul_le_mul_of_nonneg_left (corrected_projection_loss hT.le hθ.le) hb0
  change b*((D:ℝ)^4*T^(-θ/6))≤_ at hD'
  nlinarith only [hE',hE'',hD']
end GreenMajorRows

namespace GreenProjectedInverse
open Real
open GreenDyadicMinor
theorem scaled_minor {B θ : ℝ} (hB : 100≤B) (hθ : 0<θ) (hθ' : θ≤1/10000) :
    ∀ᶠ T : ℝ in atTop, ∀ {X : ℝ} {N : ℕ} (hX : 1<X), T^B≤X → X≤N → (N:ℝ)≤X*T^(θ/3) → (N:ℝ)≤T^(2*B) →
    ∀ {η : ℝ} (hη : η≤1/8) (W : Series (Atom (commonLevel T) X)),
      Models (closedSeries T η hη hX) W ⌊T^θ⌋₊ (T^θ) (T^(1/1000:ℝ)) (T^(-θ/6)) →
    ∀ (α : ℝ), ¬ Major N T α → ∀ (l u : ℕ), ⌊T⌋₊≤l → X≤l → u≤N →
      ‖seriesRow W α ⌊T^(θ/100)⌋₊ l u‖ ≤ N*T^(-1/200:ℝ) := by
  let δ := 1/(12*B)
  obtain ⟨hδ,hδ',hA⟩ := arc_budgets hB hθ hθ'
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (corrected_subintervals hδ hδ')
  filter_upwards [hA,eventually_ge_atTop (Y₀:ℝ),eventually_ge_atTop (1:ℝ)] with T hscale hT₀ hT
  intro X N hX hXB hXN hNX hNmax η hη W hW α hα l u hlf hl hu
  have hXp := zero_lt_one.trans hX
  have hn0 := hXp.trans_le hXN
  have hTp := zero_lt_one.trans_le hT
  have hTN : T≤N := (by simpa using rpow_le_rpow_of_exponent_le hT (show 1≤B by linarith) : T≤T^B).trans (hXB.trans hXN)
  obtain ⟨hper,_,_,HD⟩ := hscale
  obtain ⟨hsize,hminor,hfinal⟩ := HD (hXB.trans hXN) hNmax
  let Q := ⌊T^θ⌋₊
  let D := ⌊T^(θ/100)⌋₊
  have H := hY₀ N (by exact_mod_cast hT₀.trans hTN)
  rw [series_linear]
  apply le_trans _ ((mul_le_mul_of_nonneg_right hW.mass_le (by positivity)).trans hfinal)
  apply norm_eval
  intro z hz
  obtain ⟨hq,ht⟩ := hW.support z hz
  let r := z.2.character.conductor
  let : NeZero r := ⟨z.2.character.conductor_ne_zero⟩
  have hp : ((r*D:ℕ):ℝ) ≤ T^(3/100:ℝ) := (by exact_mod_cast Nat.mul_le_mul_right D hq : ((r*D:ℕ):ℝ) ≤ (Q^3*D:ℕ)).trans hper
  have ho := outside hα (calc (r*D:ℕ)*(N:ℝ)^δ ≤ T^(3/100:ℝ)*T^(17/100:ℝ) := by gcongr
                               _ = _ := by rw [←rpow_add hTp]; norm_num)
    (by rw [show -1+δ=δ-1 by ring,rpow_sub hn0,rpow_one]
        gcongr; exact hsize.trans (rpow_le_rpow_of_exponent_le hT (by norm_num)))
  have h := H D r l u z.2.character.primitiveCharacter X z.2.height α z.2.envelope hX hl hu ho
  rw [conductor_row _ _ _ _ (fun p hp h => primes_common hlf hp h)]
  apply h.trans
  have hR : (u:ℝ)/X ≤ T^(θ/3) := (div_le_iff₀ hXp).mpr ((Nat.cast_le.mpr hu).trans (hNX.trans_eq (mul_comm ..)))
  have loss : (3+(u:ℝ)/X*|z.2.height|)*(r:ℝ)*D^4 ≤ (N:ℝ)^(δ/16) := by
    apply le_trans _ hminor
    rw [rpow_add hTp]
    gcongr; exact_mod_cast hq
  calc _ ≤ (N:ℝ)^(δ/16)*(N:ℝ)^(1-δ/5) := by gcongr
       _ ≤ (N:ℝ)^(1-δ/8) := by
         rw [←rpow_add hn0]; exact rpow_le_rpow_of_exponent_le (hX.le.trans hXN) (by linarith)
end GreenProjectedInverse

namespace GreenContinuousKernel
open Complex Set intervalIntegral GreenPrimeModel
def kernel (L u : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..L, ((1-x/L:ℝ):ℂ) * Complex.exp ((u*x:ℝ)*I)
section
variable {L : ℝ}
section
variable (hL : 0<L)
include hL
theorem at_zero : kernel L 0 = (L/2:ℝ) := by
  simp only [kernel,zero_mul,ofReal_zero,Complex.exp_zero,mul_one,intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous (fun x : ℝ => x/L)).intervalIntegrable 0 L),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
  simp [smul_eq_mul]; field_simp; ring
theorem nonneg (u : ℝ) : 0 ≤ (kernel L u).re := by
  by_cases hu : u=0
  · rw [hu,at_zero hL,ofReal_re]; positivity
  let f : ℝ → ℂ := fun x => ((1-x/L:ℝ):ℂ)*Complex.exp ((u*x:ℝ)*I)
  have hc : Continuous f := by unfold f; fun_prop
  have hre : (kernel L u).re = ∫ x in (0:ℝ)..L, (1-x/L)*Real.cos (u*x) := by
    simpa only [kernel,f,RCLike.re_to_complex,re_ofReal_mul,exp_ofReal_mul_I_re] using
      (intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (a:=0) (b:=L) (μ:=volume))).symm
  let G (x : ℝ) := (1-x/L)*Real.sin (u*x)/u - Real.cos (u*x)/(L*u^2)
  have hder (x : ℝ) : HasDerivAt G ((1-x/L)*Real.cos (u*x)) x := by
    have hu' : HasDerivAt (fun y : ℝ => u*y) u x := by simpa using (hasDerivAt_id x).const_mul u
    have hA : HasDerivAt (fun y : ℝ => 1-y/L) (0-1/L) x := (hasDerivAt_const _ _).sub ((hasDerivAt_id x).div_const L)
    convert! ((hA.mul hu'.sin).div_const u).sub (hu'.cos.div_const (L*u^2)) using 1 <;> first | rfl | (dsimp only [Pi.sub_apply,Pi.mul_apply,id_eq]; field_simp <;> ring) | (field_simp <;> ring)
  rw [hre, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have he : G L-G 0 = (1-Real.cos (u*L))/(L*u^2) := by
    dsimp [G]; simp [hL.ne']; ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
theorem norm_kernel (u : ℝ) : ‖kernel L u‖ ≤ L := by
  apply (intervalIntegral.norm_integral_le_integral_norm hL.le).trans
  calc
    _ ≤ ∫ _ in (0:ℝ)..L, (1:ℝ) := by
      apply integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      intro x hx
      rw [norm_mul,norm_real,Real.norm_eq_abs,norm_exp]
      simp only [mul_I_re,ofReal_im,neg_zero,Real.exp_zero,mul_one]
      have ht := (div_le_one hL).mpr hx.2
      rw [abs_of_nonneg (by linarith)]
      exact sub_le_self _ (div_nonneg hx.1 hL.le)
    _ = _ := by simp
theorem arithmetic_lower {D q : ℕ} [NeZero q] (hD : 0<D)
    (a : (ZMod q)ˣ) (u : ℝ) :
    -(L*(8^64 / Real.sqrt D)) ≤ (kernel L u * totalCoeff D q a.val).re := by
  by_cases hq : q ≤ D
  · obtain ⟨b,hb,he⟩ := totalCoeff_small a hq
    rw [he,re_mul_ofReal]
    exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (nonneg hL u) hb)
  · have h := mul_le_mul (norm_kernel hL u) (totalCoeff_large a hD (lt_of_not_ge hq)) (norm_nonneg _) hL.le
    rw [← norm_mul] at h
    exact (neg_le_neg h).trans (neg_le_of_abs_le (abs_re_le_norm _))
end
end
theorem shifted (L β : ℝ) :
    (∫ x in (1:ℝ)..L+1, ((1-(x-1)/L:ℝ):ℂ)*phase ((x-1)*β)) =
      kernel L (2*Real.pi*β) := by
  let f (x : ℝ) := ((1-x/L:ℝ):ℂ)*phase (x*β)
  change (∫ x in (1:ℝ)..L+1, f (x-1)) = _
  rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_right]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [f,phase]
  congr 3 <;> ring
end GreenContinuousKernel

namespace GreenCosineAssembly
open Real intervalIntegral GreenPrimeModel
def triangleWeight (N : ℕ) (x : ℝ) : ℝ := 1-(x-1)/N
def transform (N : ℕ) (W : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ p ∈ Ioc 1 (N+1), (triangleWeight N p:ℂ)*(W p * phase (((p:ℝ)-1)*θ))
def model (c : ℂ) (β x : ℝ) : ℂ := c * phase ((x-1)*β)
private theorem model_cont (c : ℂ) (β : ℝ) : Continuous (model c β) := by
  unfold model phase; fun_prop
private theorem triangle_deriv {N : ℕ} (x : ℝ) :
    HasDerivAt (fun y => (triangleWeight N y:ℂ)) (-(1/(N:ℝ)):ℝ) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).sub_const 1).div_const (N:ℝ))
  convert h.ofReal_comp using 1 <;> first | rfl | simp
private theorem kernel_eq (N : ℕ) (c : ℂ) (β : ℝ) :
    (∫ x in (1:ℝ)..(N+1:ℕ), (triangleWeight N x:ℂ)*model c β x) =
      GreenContinuousKernel.kernel N (2*π*β)*c := by
  rw [← GreenContinuousKernel.shifted,← intervalIntegral.integral_mul_const,Nat.cast_succ]
  apply integral_congr
  intro x _
  dsimp [triangleWeight,model]
  ring
def weight (Y : ℕ) (w : ℕ → ℂ) (p : ℕ) : ℂ := if Y<p then w p else 0
def PrefixModel (N Y : ℕ) (w : ℕ → ℂ) (θ E : ℝ) (c : ℂ) (β : ℝ) : Prop :=
  ∀ x : ℝ, Y≤x → x≤(N+1:ℕ) →
    ‖(∑ p ∈ Ioc Y ⌊x⌋₊, w p * phase (((p:ℝ)-1)*θ)) - ∫ y in (Y:ℝ)..x, model c β y‖ ≤ E
theorem transform_error {N Y : ℕ} (hN : 1≤N) (w : ℕ → ℂ) (hY : 1≤Y)
    {E θ β : ℝ} {c : ℂ} (hE : 0≤E) (block : PrefixModel N Y w θ E c β) :
    ‖transform N (weight Y w) θ - GreenContinuousKernel.kernel N (2*π*β)*c‖ ≤ 2*(E+‖c‖*Y) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hy : (1:ℝ)≤Y := by exact_mod_cast hY
  have small {x : ℝ} (hl : 1≤x) (hu : x≤Y) : ‖∫ y in (1:ℝ)..x,model c β y‖ ≤ ‖c‖*Y := by
    apply (norm_integral_le_of_norm_le_const (f:=model c β) (a:=1) (b:=x) (C:=‖c‖) (fun y _ => by simp [model,phase,Complex.norm_exp])).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    gcongr; linarith
  have hp (x : ℝ) (hx : x∈Set.Icc (1:ℝ) (N+1:ℕ)) :
      ‖GreenPrefixTransfer.partialSum (fun p => weight Y w p * phase (((p:ℝ)-1)*θ)) x -
        ∫ y in (1:ℝ)..x,model c β y‖ ≤ E+‖c‖*Y := by
    have cut : (Icc 0 ⌊x⌋₊).filter (fun n => Y<n) = Ioc Y ⌊x⌋₊ := by ext; simp [and_comm]
    simp only [GreenPrefixTransfer.partialSum,weight,ite_mul,zero_mul,←sum_filter,cut]
    by_cases h : (Y:ℝ)≤x
    · have h' := norm_sub_le ((∑ p∈Ioc Y ⌊x⌋₊,w p*phase (((p:ℝ)-1)*θ))-∫ y in (Y:ℝ)..x,model c β y)
          (∫ y in (1:ℝ)..Y,model c β y)
      rw [←integral_add_adjacent_intervals (a:=(1:ℝ)) (b:=(Y:ℝ)) (c:=x)
        ((model_cont c β).intervalIntegrable ..) ((model_cont c β).intervalIntegrable ..), add_comm (∫ y in (1:ℝ)..Y,model c β y),←sub_sub]
      exact h'.trans (add_le_add (block x h hx.2) (small hy le_rfl))
    · have hfloor : ⌊x⌋₊≤Y := Nat.floor_le_of_le (not_le.mp h).le
      simpa [Finset.Ioc_eq_empty_of_le hfloor] using (small hx.1 (not_le.mp h).le).trans (le_add_of_nonneg_left hE)
  have hf (x : ℝ) : deriv (fun y => (triangleWeight N y:ℂ)) x = (-(1/(N:ℝ)):ℝ) :=
    (triangle_deriv x).deriv
  have H := GreenPrefixTransfer.weighted (fun p => weight Y w p * phase (((p:ℝ)-1)*θ))
    (a:=1) (b:=(N+1:ℕ)) (by norm_num) (by simp)
    (fun x => (triangleWeight N x:ℂ)) (fun x => ∫ y in (1:ℝ)..x, model c β y) (model c β)
    (fun x _ => (triangle_deriv x).differentiableAt)
    (fun x _ => integral_hasDerivAt_right ((model_cont c β).intervalIntegrable ..)
      (model_cont c β).stronglyMeasurable.stronglyMeasurableAtFilter (model_cont c β).continuousAt)
    (by simp only [funext hf]; exact continuousOn_const) (model_cont c β).continuousOn hp
  rw [kernel_eq] at H
  simp only [Nat.floor_natCast,Nat.floor_one] at H
  change ‖transform N (weight Y w) θ - _‖ ≤ _ at H
  have VI : (∫ x in (1:ℝ)..(N+1:ℕ), ‖deriv (fun y => (triangleWeight N y:ℂ)) x‖) = 1 := by
    simp_rw [hf]
    rw [intervalIntegral.integral_const,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos (one_div_pos.mpr hn)]
    push_cast
    simp [smul_eq_mul,hn.ne']
  apply H.trans_eq
  rw [VI]
  simp [triangleWeight,hn.ne']
  ring
private theorem shift_transform (N : ℕ) (W : ℕ → ℂ) (θ : ℝ) :
    GreenFiniteCosine.transform N (fun n => (triangleWeight N (n+1:ℕ):ℂ)*W (n+1)) θ = transform N W θ := by
  have shift (f : ℕ → ℂ) : ∑ p ∈ Ioc 1 (N+1), f p = ∑ n ∈ Icc 1 N, f (n+1) := by
    rw [show Ioc 1 (N+1) = Ico (1+1) (N+1+1) by ext p; simp; omega,
      show Icc 1 N = Ico 1 (N+1) by ext p; simp, sum_Ico_add']
  simp [GreenFiniteCosine.transform,transform,shift,mul_assoc]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cosineBounds_of_prefixes {κ₁ κ₂ : ℝ}
    (H : ∀ᶠ N : ℕ in atTop, ∃ (D Y : ℕ) (w : ℕ → ℂ) (E : ℝ),
      0 < D ∧ 1 ≤ Y ∧ 0 ≤ E ∧
      (∀ p,w p≠0 → p.Prime) ∧
      (N:ℝ)*(8^64/Real.sqrt D) + 2*(E + 8^64*Y) ≤ (N:ℝ)^(1-κ₁) ∧
      (N:ℝ)^(1-κ₂) + 2*(E + Y) ≤ N/2 ∧
      PrefixModel N Y w 0 E 1 0 ∧
      ∀ θ : ℝ, PrefixModel N Y w θ E 0 0 ∨
        ∃ (q : ℕ) (_ : NeZero q) (a : (ZMod q)ˣ) (β : ℝ),
          PrefixModel N Y w θ E (totalCoeff D q a.val) β) :
    GreenPrimeTarget.TransformBounds κ₁ κ₂ := by
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  obtain ⟨D,Y,w,E,hD,hY,hE,hs,herr,hsize,hzero,hall⟩ := H
  let W := weight Y w
  have bound {θ β : ℝ} {c : ℂ} (h : PrefixModel N Y w θ E c β) :
      (GreenContinuousKernel.kernel N (2*π*β)*c).re - 2*(E + ‖c‖*Y) ≤ (transform N W θ).re := by
    have hb := transform_error hN w hY hE h
    have hr := (neg_le_neg hb).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
    rw [Complex.sub_re] at hr; linarith
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  refine ⟨fun n => (triangleWeight N (n+1:ℕ):ℂ)*W (n+1),?_,?_,?_⟩
  · intro n _ h
    apply hs
    intro he; exact h (by simp [W,weight,he])
  · intro θ
    rw [shift_transform]
    rcases hall θ with h|⟨q,hq,a,β,h⟩
    · have lo := bound h
      simp only [mul_zero,norm_zero,zero_mul,add_zero,Complex.zero_re] at lo
      nlinarith [mul_nonneg (by positivity : (0:ℝ)≤8^64 / Real.sqrt D) hn.le,
        mul_nonneg (by norm_num : (0:ℝ)≤8^64) (Nat.cast_nonneg (α:=ℝ) Y)]
    · have lo := bound h
      have hf := GreenContinuousKernel.arithmetic_lower hn hD a (2*π*β)
      linarith [mul_le_mul_of_nonneg_right (totalCoeff_norm a D) (Nat.cast_nonneg (α:=ℝ) Y)]
  · rw [shift_transform]
    have hz := bound hzero
    simp only [mul_zero,GreenContinuousKernel.at_zero hn,mul_one,Complex.ofReal_re,norm_one,one_mul] at hz
    linarith
end GreenCosineAssembly

namespace GreenCosineAssembly
open Real
def master (B : ℝ) (N : ℕ) : ℝ := (N:ℝ)^(2/(3*B))
def firstEdge (T θ : ℝ) (N : ℕ) := ⌈(N:ℝ)*T^(-θ/4)⌉₊
def cutoff (T θ : ℝ) := ⌊T^(θ/100)⌋₊
def exponent (B θ : ℝ) := (2/(3*B))*(θ/200)/2
theorem master_tendsto {B : ℝ} (hB : 0<B) : Tendsto (master B) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < 2/(3*B))).comp tendsto_natCast_atTop_atTop
structure ScaleFacts (N Y D : ℕ) (T B θ : ℝ) : Prop where
  first : 1<(Y:ℝ)
  cut_pos : 0<D
  lower : T^B≤Y
  period : ⌊T⌋₊≤Y
  upper : ((N+1:ℕ):ℝ)≤T^(2*B)
  first_le : Y≤N+1
  ratio : ((N+1:ℕ):ℝ)≤Y*T^(θ/3)
  kernel_error : (N:ℝ)*(8^64/Real.sqrt D) +
      2*(2*T^(-θ/8)*(N+1:ℕ) + 8^64*Y) ≤ (N:ℝ)^(1-exponent B θ)
  mass_lower : (N:ℝ)^(1-exponent B θ/2) + 2*(2*T^(-θ/8)*(N+1:ℕ) + Y) ≤ N/2
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem prepare_scales {B θ : ℝ} (hB : 100 ≤ B) (hθ : 0 < θ) (hθ' : θ ≤ 1/10000) :
    0 < exponent B θ ∧
    ∀ᶠ N : ℕ in atTop, let T := master B N
      ScaleFacts N (firstEdge T θ N) (cutoff T θ) T B θ := by
  let t := 2/(3*B)
  let s := θ/200
  let k := exponent B θ
  have hBp : 0<B := by linarith
  have ht : 0<t := by dsimp [t]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hk : 0<k := by dsimp [k,exponent]; positivity
  refine ⟨hk,?_⟩
  have Tt := master_tendsto hBp
  have Nt : Tendsto (fun N:ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA := ((tendsto_rpow_atTop (by positivity : 0 < θ/100)).comp Tt).eventually (eventually_ge_atTop (2:ℝ))
  have hK := ((tendsto_rpow_atTop hk).comp Nt).eventually (eventually_ge_atTop (16+6*8^64:ℝ))
  have hK' := ((tendsto_rpow_atTop (by positivity : 0<k/2)).comp Nt).eventually (eventually_ge_atTop (4:ℝ))
  filter_upwards [Tt.eventually (eventually_ge_atTop (4:ℝ)),hA,hK,hK',eventually_ge_atTop (2:ℕ)] with N hT hA hK hK' hN
  let T := master B N
  let Y := firstEdge T θ N
  let D := cutoff T θ
  change 4≤T at hT
  change 2≤T^(θ/100) at hA
  change 16+6*8^64 ≤ (N:ℝ)^k at hK
  change 4 ≤ (N:ℝ)^(k/2) at hK'
  have hp : 0<T := by linarith
  have ht1' : 1≤T := by linarith
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hpow (v : ℝ) : T^v = (N:ℝ)^(t*v) := (rpow_mul hn0.le _ _).symm
  have he : T^(3*B/2) = (N:ℝ) := by
    rw [hpow,show t*(3*B/2)=1 by dsimp [t]; field_simp]
    exact rpow_one _
  have hbase : T^B ≤ (N:ℝ)*T^(-θ/4) := by
    rw [← he,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le ht1' (by linarith)
  have hB1 : 1 ≤ T^B := one_le_rpow ht1' hBp.le
  have hlower : (N:ℝ)*T^(-θ/4) ≤ Y := Nat.le_ceil _
  have hYu : (Y:ℝ) ≤ 2*((N:ℝ)*T^(-θ/4)) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)*T^(-θ/4))
    change ((⌈(N:ℝ)*T^(-θ/4)⌉₊:ℕ):ℝ) ≤ _
    linarith [hB1.trans hbase]
  have hYN : Y ≤ N := Nat.ceil_le.mpr (by
    apply mul_le_of_le_one_right hn0.le
    exact rpow_le_one_of_one_le_of_nonpos ht1' (by linarith))
  have hXY := hbase.trans hlower
  have hD : T^(θ/100) ≤ 2*(D:ℝ) := by
    have hf := Nat.lt_floor_add_one (T^(θ/100))
    change T^(θ/100) ≤ 2*⌊T^(θ/100)⌋₊
    linarith
  have hDpos : 0<D := Nat.floor_pos.mpr (by linarith)
  have hlarge : 2*(N:ℝ) ≤ T^(2*B) := by
    rw [← he,show 2*B=B/2+3*B/2 by ring,rpow_add hp]
    gcongr
    exact (by linarith : (2:ℝ)≤T).trans (by simpa using rpow_le_rpow_of_exponent_le ht1' (by linarith : 1≤B/2))
  have hTY : T≤Y := (by simpa using rpow_le_rpow_of_exponent_le ht1' (by linarith : 1≤B) : T≤T^B).trans hXY
  have hr : (N:ℝ) ≤ Y*T^(θ/4) := by
    rw [show -θ/4=-(θ/4) by ring,rpow_neg hp.le,←div_eq_mul_inv] at hlower
    exact (div_le_iff₀ (rpow_pos_of_pos hp _)).mp hlower
  have hbig : 2≤T^(θ/12) := hA.trans (rpow_le_rpow_of_exponent_le ht1' (by linarith))
  have hratio : ((N+1:ℕ):ℝ) ≤ Y*T^(θ/3) := by
    calc _ ≤ (N:ℝ)*2 := by push_cast; linarith
         _ ≤ Y*T^(θ/4)*T^(θ/12) := by gcongr
         _ = _ := by rw [mul_assoc,←rpow_add hp]; congr 2; ring
  refine ⟨by linarith,hDpos,hXY,Nat.floor_le_of_le (by exact_mod_cast hTY),
    (by push_cast; linarith),hYN.trans (Nat.le_succ _),hratio,?_,?_⟩
  all_goals
    have hErr : (N:ℝ)*(8^64/Real.sqrt D) + 2*(2*T^(-θ/8)*(N+1:ℕ)+8^64*Y) ≤ (N:ℝ)^(1-k) := by
      have hd := sq_sqrt (Nat.cast_nonneg (α:=ℝ) D)
      have hsqr : (T^s)^2 = T^(θ/100) := by rw [←rpow_natCast,←rpow_mul hp.le]; congr 1; dsimp [s]; norm_num; ring
      have hspos := rpow_pos_of_pos hp s
      have hds : T^s ≤ 2*sqrt D := by nlinarith [sqrt_nonneg (D:ℝ)]
      have hdsp : 0<sqrt (D:ℝ) := sqrt_pos.mpr (by exact_mod_cast hDpos)
      have hx : (8^64:ℝ)/sqrt D ≤ 2*8^64*T^(-s) := by
        rw [rpow_neg hp.le,←div_eq_mul_inv, div_le_div_iff₀ hdsp hspos]
        linear_combination (8^64:ℝ)*hds
      have hE : T^(-θ/8) ≤ T^(-s) := rpow_le_rpow_of_exponent_le ht1' (by dsimp [s]; linarith)
      have htail : T^(-θ/4) ≤ T^(-s) := rpow_le_rpow_of_exponent_le ht1' (by dsimp [s]; linarith)
      have hjr : ((N+1:ℕ):ℝ) ≤ 4*N := by push_cast; linarith
      calc _ ≤ N*(2*8^64*T^(-s)) + 2*(2*T^(-s)*(4*N)+8^64*(2*(N*T^(-s)))) := by
             gcongr
             exact hYu.trans (by gcongr)
           _ = (16+6*8^64)*(N*T^(-s)) := by ring
           _ ≤ (N:ℝ)^k * (N*T^(-s)) := by gcongr
           _ = _ := by
             rw [hpow,mul_comm (N:ℝ) ((N:ℝ)^(t*(-s))),←rpow_add_one hn0.ne',←rpow_add hn0]
             congr 1
             change t*s/2+(t*(-s)+1)=1-t*s/2
             ring
  · exact hErr
  · have hb : 2*(2*T^(-θ/8)*(N+1:ℕ)+Y) ≤ (N:ℝ)^(1-k) := by
      nlinarith [mul_nonneg hn0.le (show 0 ≤ 8^64/sqrt (D:ℝ) by positivity),Nat.cast_nonneg (α:=ℝ) Y]
    have hquarter : (N:ℝ)^(1-k/2) ≤ (N:ℝ)/4 := by
      rw [rpow_sub hn0,rpow_one,div_le_div_iff₀ (rpow_pos_of_pos hn0 _) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hK' hn0.le]
    have hmono : (N:ℝ)^(1-k) ≤ (N:ℝ)^(1-k/2) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
end GreenCosineAssembly

namespace GreenPrimeAssembly
open Real GreenPrimeModel GreenProjectedInverse GreenDyadicMinor
open GreenCosineAssembly GreenMajorRows
private def rawWeight {M : ℕ} {X : ℝ} (D : ℕ) (V : Series (Atom M X)) (p : ℕ) :=
  logPrime p * correctingWeight D (p-1) * eval (atomNat p) V
private theorem weight_sum {M D l u : ℕ} {X : ℝ} (V : Series (Atom M X)) (α : ℝ) :
    ∑ p∈Ioc l u, rawWeight D V p * phase (((p:ℝ)-1)*α) = seriesRow V α D l u := by
  apply sum_congr rfl
  intro p _
  unfold rawWeight
  ring
theorem shifted_prime : Green65.LargeDifferencePattern Green65.IsPrimeMinusOne := by
  obtain ⟨η,B,θ,hη',hη,hB,hBη,hθ,hθ',HW⟩ := projected_prime_scale
  obtain ⟨hk,HS⟩ := prepare_scales hB hθ hθ'
  apply GreenPrimeTarget.target_of_transform (a:=exponent B θ) (b:=exponent B θ/2) (by linarith)
  apply cosineBounds_of_prefixes
  have ht := master_tendsto (show 0<B by linarith)
  filter_upwards [HS,ht.eventually HW,ht.eventually (scaled_minor hB hθ hθ'),
    ht.eventually (scaled_major hη hη' hB hBη hθ hθ'),ht.eventually (eventually_ge_atTop (2:ℝ))] with N hs hw hmin hmaj hT
  let T := master B N
  let Y := firstEdge T θ N
  let D := cutoff T θ
  let U := N+1
  let E := 2*T^(-θ/8)*(U:ℝ)
  change ScaleFacts N Y D T B θ at hs
  change 2≤T at hT
  obtain ⟨V,hV⟩ := hw hs.first hs.lower
  let w := rawWeight D V
  have hU : (0:ℝ)<U := by exact_mod_cast Nat.zero_lt_succ N
  have HM (r : ℚ) (β : ℝ) (hq : (r.den:ℝ) ≤ T^(1/5:ℝ)) (hβ : |β|≤T^(1/5:ℝ)/U) :
      PrefixModel N Y w ((r:ℝ)+β) E (@totalCoeff D r.den ⟨r.den_nz⟩ r.num) β := by
    intro x hl hx
    have H := hmaj (U:ℝ) Y x hs.first hU hs.lower hl hx hs.ratio hs.upper hs.period V hV r β hq hβ
    change ‖(∑ p∈Ioc Y ⌊x⌋₊,rawWeight D V p * _) - _‖ ≤ _
    rw [weight_sum]
    apply H.trans
    dsimp only [E]
    rw [mul_comm x]
    gcongr
  refine ⟨D,Y,w,E,hs.cut_pos,(by exact_mod_cast hs.first.le),(by dsimp [E]; positivity),?_,
    hs.kernel_error,hs.mass_lower,?_,?_⟩
  · intro p hp
    by_contra hn
    exact hp (by simp [w,rawWeight,logPrime,hn])
  · have hq : ((0:ℚ).den:ℝ) ≤ T^(1/5:ℝ) := by simpa using one_le_rpow (by linarith : 1≤T) (by norm_num : (0:ℝ)≤1/5)
    have hzero := HM 0 0 hq (by rw [abs_zero]; positivity)
    have hcoef (a : ZMod 1) : totalCoeff D 1 a = 1 := by
      rw [Subsingleton.elim a 1]; simpa using totalCoeff_one hs.cut_pos (1 : (ZMod 1)ˣ)
    simpa only [Rat.cast_zero,add_zero,Rat.den_zero,Rat.num_zero,hcoef] using hzero
  · intro α
    by_cases h : Major U T α
    · obtain ⟨r,hq,hβ⟩ := h
      obtain ⟨a,ha⟩ := numerator_unit r
      refine Or.inr ⟨r.den,⟨r.den_nz⟩,a,α-(r:ℝ),?_⟩
      rw [ha]
      simpa only [add_sub_cancel] using HM r (α-(r:ℝ)) hq hβ
    left
    intro x hl hx
    have H := hmin hs.first hs.lower (by exact_mod_cast hs.first_le) hs.ratio hs.upper hη' V hV α h Y ⌊x⌋₊ hs.period le_rfl (Nat.floor_le_of_le hx)
    change ‖(∑ p∈Ioc Y ⌊x⌋₊,rawWeight D V p * _) - _‖ ≤ _
    rw [weight_sum]
    simp only [model,zero_mul,intervalIntegral.integral_zero,sub_zero]
    apply H.trans
    dsimp only [E]
    rw [mul_comm (2*_)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have he := rpow_le_rpow_of_exponent_le (by linarith : 1≤T) (show -(1/200:ℝ) ≤ -θ/8 by linarith)
    linarith [rpow_pos_of_pos (by linarith : 0<T) (-θ/8)]
end GreenPrimeAssembly
