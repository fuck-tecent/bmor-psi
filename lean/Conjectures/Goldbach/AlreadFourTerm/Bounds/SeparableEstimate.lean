import Conjectures.Goldbach.AlreadFourTerm.Bounds.PolynomialRadicals
import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 从数域上的三项不等式导出可分多项式的根基估计。 -/

/- P.M67170 · PolynomialValueRadicals.Corollaries7 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w452801 (D C: ℕ → ℕ → ℕ → ℕ) (K: ℕ → ℕ) (e H n: ℕ): ℕ :=
  (K (D e H n)+1)*3^(C e H n)
private lemma w817092 (f: ℤ[X]) (a: ℤ) {b: ℤ} (hb: b ≠ 0) :
    (w808530 f a b: ℚ) = (b: ℚ)^f.natDegree*(f.map (Int.castRingHom ℚ)).eval ((a: ℚ) / b) := by
  have hb' : (b: ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, w808530]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi: i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp
private lemma w047695 {a b: ℤ} (hab: IsCoprime a b) (hb: b ≠ 0) :
    ht ((a: ℚ) / b) = log (max |(a: ℝ)| |(b: ℝ)|) := by
  set x: ℚ := (a: ℚ) / b with hx
  have hbq: (b: ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have e: a*(x.den: ℤ) = x.num*b := by
    have h: (a: ℚ)*x.den = x.num*b := by
      rw [← Rat.mul_den_eq_num x, hx]
      field_simp
    exact_mod_cast h
  have hr: IsCoprime x.num (x.den: ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
  have hL5: a ∣ x.num := hab.dvd_of_dvd_mul_right ⟨(x.den: ℤ), by linear_combination -e⟩
  have hL4: x.num ∣ a := hr.dvd_of_dvd_mul_right ⟨b, by linear_combination e⟩
  have hb1: b ∣ (x.den: ℤ) := hab.symm.dvd_of_dvd_mul_left ⟨x.num, by linear_combination e⟩
  have hb2: (x.den: ℤ) ∣ b := hr.symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -e⟩
  have hnum: x.num.natAbs = a.natAbs := Int.natAbs_eq_of_dvd_dvd hL4 hL5
  have hden: x.den = b.natAbs := by
    have := Int.natAbs_eq_of_dvd_dvd hb2 hb1
    simpa using this
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Nat.cast_max, hnum, hden,
    Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
private lemma w848680 (v: HeightOneSpectrum (𝓞 ℚ)) (m: ℤ): v.valuation ℚ (m: ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _
private lemma w054670 (v: HeightOneSpectrum (𝓞 ℚ)) (m: ℤ) :
    v.valuation ℚ (m: ℚ) < 1 ↔ (m: 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _
private lemma w969755 {v: HeightOneSpectrum (𝓞 ℚ)} {m: ℤ} (hm: m ≠ 0) (h: (m: 𝓞 ℚ) ∈ v.asIdeal) :
    ((naturalRadical m.natAbs: ℕ): 𝓞 ℚ) ∈ v.asIdeal := by
  have h1: ((m.natAbs: ℕ): 𝓞 ℚ) ∈ v.asIdeal := by
    obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl m)
    have e: ((m.natAbs: ℕ): 𝓞 ℚ) = (m: 𝓞 ℚ)*(c: 𝓞 ℚ) := by
      rw [← Int.cast_natCast, hc, Int.cast_mul]
    rw [e]
    exact v.asIdeal.mul_mem_right _ h
  obtain ⟨k, hk⟩ := Nat.dvd_prod_primeFactors_pow_self (Int.natAbs_ne_zero.2 hm)
  have h2: ((naturalRadical m.natAbs: ℕ): 𝓞 ℚ)^m.natAbs ∈ v.asIdeal := by
    rw [← Nat.cast_pow]
    unfold naturalRadical
    rw [hk, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ h1
  exact v.isPrime.mem_of_pow_mem _ h2
private lemma w846936 {f: ℤ[X]} {ε A: ℝ} (hQ: w958199 ℚ (f.map (Int.castRingHom ℚ)) ε A)
    {a b: ℤ} (hab: IsCoprime a b) (hbF: b*w808530 f a b ≠ 0) :
    max |(a: ℝ)| |(b: ℝ)| ^ ((f.natDegree: ℝ) - 1 - ε) ≤ exp A*(naturalRadical (b*w808530 f a b).natAbs: ℝ) := by
  set g: ℚ[X] := f.map (Int.castRingHom ℚ) with hg
  have hL6: g.natDegree = f.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hb: b ≠ 0 := left_ne_zero_of_mul hbF
  have hF: w808530 f a b ≠ 0 := right_ne_zero_of_mul hbF
  set x: ℚ := (a: ℚ) / b with hx
  have hL1 := w817092 f a hb
  have hgx: aeval x g ≠ 0 := by
    rw [coe_aeval_eq_eval]
    intro h
    apply hF
    have h0: (w808530 f a b: ℚ) = 0 := by rw [hL1, ← hx, ← hg, h, mul_zero]
    exact_mod_cast h0
  set N: ℕ := naturalRadical (b*w808530 f a b).natAbs with hN
  have hL0: N ≠ 0 := (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  have hmem: ∀ v: HeightOneSpectrum (𝓞 ℚ), 1 < v.valuation ℚ x ∨ v.valuation ℚ (aeval x g) < 1 →
      (N: 𝓞 ℚ) ∈ v.asIdeal ∨ False := by
    intro v w573381
    left
    refine w969755 hbF ?_
    rw [Int.cast_mul]
    by_cases hvb: v.valuation ℚ (b: ℚ) < 1
    · exact v.asIdeal.mul_mem_right _ ((w054670 v b).1 hvb)
    have hL2: v.valuation ℚ (b: ℚ) = 1 := le_antisymm (w848680 v b) (not_lt.1 hvb)
    refine v.asIdeal.mul_mem_left _ ((w054670 v _).1 ?_)
    rcases w573381 with w573381 | w573381
    · rw [hx, map_div₀, hL2, div_one] at w573381
      exact absurd (w848680 v a) (not_le.2 w573381)
    · rw [hL1, map_mul, map_pow, hL2, one_pow, one_mul, ← hx, ← hg, ← coe_aeval_eq_eval]
      exact w573381
  have htc: w372658 g x ≤ log N := by
    have h1 := w981489 (w584144 (F := ℚ) hL0)
      (by simp: {v: HeightOneSpectrum (𝓞 ℚ) | False}.Finite) hmem
    have h2 := w442970 ℚ N hL0
    simp only [Module.finrank_self, Nat.cast_one, div_one] at h2
    simp only [finsum_false, finsum_zero, add_zero] at h1
    rw [w372658, Module.finrank_self, Nat.cast_one, div_one]
    exact h1.trans h2
  have key := hQ x hgx
  rw [hL6, hx, w047695 hab hb, ← hx] at key
  have hH: 0 < max |(a: ℝ)| |(b: ℝ)| :=
    lt_of_lt_of_le (abs_pos.2 (Int.cast_ne_zero.2 hb)) (le_max_right _ _)
  have hL3: (0: ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hL0
  calc max |(a: ℝ)| |(b: ℝ)| ^ ((f.natDegree: ℝ) - 1 - ε)
      = exp (((f.natDegree: ℝ) - 1 - ε)*log (max |(a: ℝ)| |(b: ℝ)|)) := by
        rw [rpow_def_of_pos hH, mul_comm (log _)]
    _ ≤ exp (A+log N) := exp_le_exp.2 (by linarith)
    _ = exp A*N := by rw [exp_add, exp_log hL3]
private lemma w256950 (K C: ℕ): exp (log ((K: ℝ)+1)+C) ≤ ((K: ℝ)+1)*3^C := by
  have hK: (0: ℝ) < (K: ℝ)+1 := by positivity
  rw [exp_add, exp_log hK]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  rw [← exp_one_rpow, rpow_natCast]
  exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le C
theorem w447133 {D C: ℕ → ℕ → ℕ → ℕ} {K: ℕ → ℕ} (hM: w385720 D C)
    (hK: ∀ m: ℕ, NaturalInequalityAt (1 / ((m: ℝ)+1)) (K m)): w793295 (w452801 D C K) := by
  intro f hf H n hH a b hab hbF
  have hA := w744114 (by positivity) (hK (D f.natDegree H n))
  have hQ := hM f hf H n hH ℚ _ hA
  refine (w846936 hQ hab hbF).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [w452801, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    using w256950 (K (D f.natDegree H n)) (C f.natDegree H n)
private lemma w153799: Primrec fun c: ℕ => 3^c := by
  refine (Primrec.nat_iterate (h := fun _ x => 3*x) Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd).to₂).of_eq fun c => ?_
  simp only [id]
  induction c with
  | zero => simp
  | succ c ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]
theorem w819305 {D C: ℕ → ℕ → ℕ → ℕ} {K: ℕ → ℕ}
    (hD: Computable fun p: ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC: Computable fun p: ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK: Computable K) :
    Computable fun p: ℕ × ℕ × ℕ => w452801 D C K p.1 p.2.1 p.2.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.succ.comp (hK.comp hD)) (w153799.to_comp.comp hC) :)
end Corollaries
end
end

/- P.M87194 · PolynomialValueRadicals.Corollaries10 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w599519 (e H: ℕ): ℕ := (2*((e+1)^2*(H+1))^2)^e
theorem w555693 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H') :
    w599519 e H ≤ w599519 e' H' := by
  unfold w599519
  calc (2*((e+1)^2*(H+1))^2)^e ≤ (2*((e' + 1)^2*(H' + 1))^2)^e := by gcongr
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) he
theorem w176198: Primrec₂ w599519 := by
  have hL2: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2: Primrec fun _: ℕ × ℕ => 2 := Primrec.const 2
  exact hL2.comp (Primrec.nat_mul.comp h2 (hL2.comp (Primrec.nat_mul.comp
    (hL2.comp (Primrec.succ.comp Primrec.fst) h2) (Primrec.succ.comp Primrec.snd)) h2)) Primrec.fst
set_option maxHeartbeats 650000 in
private lemma w439282 (p: ℚ[X]) (w: ℂ) :
    aeval w (resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree p.natDegree) =
      ((derivative p).map (algebraMap ℚ ℂ)).leadingCoeff^p.natDegree *
        (((derivative p).map (algebraMap ℚ ℂ)).roots.map fun z => w - aeval z p).prod := by
  have h1: ((derivative p).map C).map (aeval w).toRingHom = (derivative p).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h2: (C X - p.map C).map (aeval w).toRingHom = C w - p.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_sub, map_C, Polynomial.map_map]
    rw [show (aeval w).toRingHom X = w from aeval_X w]
    rw [RingHom.ext_rat ((aeval w).toRingHom.comp C) (algebraMap ℚ ℂ)]
  have hL3: (C w - p.map (algebraMap ℚ ℂ)).natDegree ≤ p.natDegree :=
    (natDegree_sub_le _ _).trans (by simp)
  have key := resultant_map_map ((derivative p).map C) (C X - p.map C)
    (derivative p).natDegree p.natDegree (aeval w).toRingHom
  have hr := resultant_eq_prod_eval ((derivative p).map (algebraMap ℚ ℂ)) _ _ hL3 (IsAlgClosed.splits _)
  rw [natDegree_map] at hr
  rw [h1, h2, hr] at key
  rw [show aeval w _ = (aeval w).toRingHom _ from rfl, ← key]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [eval_map_algebraMap]
private lemma w644810 {q: ℤ[X]} {n H: ℕ} (hn: q.natDegree ≤ n) (hH: ∀ i, |q.coeff i| ≤ (H: ℤ))
    (z: ℂ): ‖(q.map (Int.castRingHom ℂ)).eval z‖ ≤ (n+1)*H*max 1 ‖z‖ ^ n := by
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_of_le hn)) z]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (n+1), ‖(q.map (Int.castRingHom ℂ)).coeff i*z^i‖
      ≤ ∑ i ∈ Finset.range (n+1), (H: ℝ)*max 1 ‖z‖ ^ n := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, coeff_map, eq_intCast, Complex.norm_intCast]
        gcongr
        · exact_mod_cast hH i
        · calc ‖z‖ ^ i ≤ max 1 ‖z‖ ^ i := by gcongr; exact le_max_right _ _
            _ ≤ max 1 ‖z‖ ^ n :=
              pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ = _ := by simp; ring_nf
theorem w690197 {p: ℚ[X]} {e H: ℕ} (hp1: 1 ≤ p.natDegree) (hp: w196375 p e H) :
    ∃ χ: ℚ[X], χ ≠ 0 ∧ w196375 χ e (w599519 e H) ∧
      (∀ w: ℂ, aeval w χ = 0 → ∃ z: ℂ, aeval z (derivative p) = 0 ∧ w = aeval z p) ∧
      ∀ z: ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) χ = 0 := by
  classical
  obtain ⟨hpe, hpc⟩ := hp
  obtain ⟨q, hq⟩ := (mem_lifts (f := Int.castRingHom ℚ) p).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) p).2 fun i => by
    obtain ⟨z, -, hz⟩ := hpc i
    exact ⟨z, by simpa using hz⟩)
  have hL5: ∀ i, |q.coeff i| ≤ (H: ℤ) := fun i => by
    obtain ⟨z, hz, w100591⟩ := hpc i
    rw [← hq, coeff_map, eq_intCast, Int.cast_inj] at w100591
    rwa [w100591] at hz
  set n := p.natDegree with hn
  have hL13: q.natDegree = n := by
    rw [hn, ← hq, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  set Q: ℂ[X] := q.map (Int.castRingHom ℂ) with hQ
  have hpQ: p.map (algebraMap ℚ ℂ) = Q := by
    rw [← hq, Polynomial.map_map]
    congr 1
  set P' : ℂ[X] := (derivative p).map (algebraMap ℚ ℂ) with hP'
  have hP'Q: P' = derivative Q := by rw [hP', ← hpQ, derivative_map]
  have hL14: derivative p ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have hL4: P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hL14
  have hlc: P'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hL4
  have hpz: ∀ z: ℂ, aeval z p = Q.eval z := fun z => by rw [← eval_map_algebraMap, hpQ]
  set s := P'.roots.map fun z => aeval z p with hs
  set w939661: ℂ[X] := C (P'.leadingCoeff^n)*(s.map fun a => X - C a).prod with w430986
  set hL0: ℤ[X] := resultant ((derivative q).map C) (C X - q.map C) (derivative p).natDegree n
  set χ: ℚ[X] := resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree n with hχ
  have hL6: hL0.map (Int.castRingHom ℚ) = χ := by
    have hφ: (mapRingHom (Int.castRingHom ℚ)).comp (C: ℤ →+* ℤ[X]) =
        (C: ℚ →+* ℚ[X]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [← coe_mapRingHom, ← resultant_map_map, Polynomial.map_map, Polynomial.map_sub,
      Polynomial.map_map, hφ, ← Polynomial.map_map, ← Polynomial.map_map, map_C, coe_mapRingHom, map_X,
      ← derivative_map, hq]
  have hL1: χ.map (algebraMap ℚ ℂ) = w939661 := by
    refine Polynomial.funext fun w => ?_
    rw [eval_map_algebraMap, hχ, w439282, w430986, eval_mul, eval_C, eval_multiset_prod, hs,
      Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun z _ => by simp
  have hL11: hL0.map (Int.castRingHom ℂ) = w939661 := by
    rw [← hL1, ← hL6, Polynomial.map_map]
    congr 1
  have hL9: w939661 ≠ 0 := mul_ne_zero (by simpa using pow_ne_zero _ hlc)
    (Multiset.prod_ne_zero fun h => by
      obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
      exact X_sub_C_ne_zero a ha)
  have hL15: χ ≠ 0 := fun h => hL9 (by rw [← hL1, h, Polynomial.map_zero])
  have hcard: Multiset.card s ≤ n - 1 := by
    rw [hs, Multiset.card_map]
    exact (card_roots' _).trans (by rw [hP', natDegree_map]; exact natDegree_derivative_le p)
  have hL3: χ.natDegree ≤ n - 1 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), hL1, w430986]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hcard)
  have hL17: (1: ℝ) ≤ H := by
    obtain ⟨z, hz, w100591⟩ := hpc n
    have: p.coeff n ≠ 0 := leadingCoeff_ne_zero.2 (fun h => by rw [hn, h, natDegree_zero] at hp1; omega)
    have hL10: z ≠ 0 := fun h => this (by rw [← w100591, h, Int.cast_zero])
    exact_mod_cast (Int.one_le_abs hL10).trans hz
  set m: ℝ := (P'.roots.map fun z => max 1 ‖z‖).prod with hm
  have hM: w939661.mahlerMeasure ≤ ((n+1)*H)^Multiset.card s*(n*(n*H))^n := by
    have hL8: w939661.mahlerMeasure = ‖P'.leadingCoeff‖ ^ n*(P'.roots.map fun z => max 1 ‖aeval z p‖).prod := by
      rw [w430986, mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
        Multiset.map_map, hs, Multiset.map_map, norm_pow]
      simp [Function.comp_def, mahlerMeasure_X_sub_C]
    have hL19: (P'.roots.map fun z => max 1 ‖aeval z p‖).prod ≤ ((n+1)*H)^Multiset.card s*m^n := by
      calc _ ≤ (P'.roots.map fun z => ((n+1)*H: ℝ)*max 1 ‖z‖ ^ n).prod := by
            refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun z _ => max_le ?_ ?_
            · exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ (le_max_left _ _))
            · rw [hpz]; exact_mod_cast w644810 hL13.le hL5 z
        _ = _ := by rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const',
              Multiset.prod_replicate, hs, Multiset.card_map]
    have hL12: P'.mahlerMeasure ≤ n*(n*H) := by
      refine (mahlerMeasure_le_sum_norm_coeff P').trans ?_
      rw [sum_over_range' P' (fun _ => norm_zero) n
        (by rw [hP', natDegree_map]; exact (natDegree_derivative_le p).trans_lt (by omega))]
      refine (Finset.sum_le_sum (g := fun _ => (n: ℝ)*H) fun i hi => ?_).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [hP'Q, coeff_derivative, hQ, coeff_map, eq_intCast, norm_mul, Complex.norm_intCast]
      have hi: (i: ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      calc |(q.coeff (i+1): ℝ)| * ‖(i: ℂ)+1‖ ≤ H*n := by
            gcongr
            · exact_mod_cast hL5 (i+1)
            · exact (norm_add_le _ _).trans (by simpa using hi)
        _ = n*H := mul_comm _ _
    calc w939661.mahlerMeasure ≤ ‖P'.leadingCoeff‖ ^ n*(((n+1)*H)^Multiset.card s*m^n) := by
          rw [hL8]; gcongr
      _ = ((n+1)*H)^Multiset.card s*P'.mahlerMeasure^n := by
          rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, ← hm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mahlerMeasure_nonneg _) hL12 n) (by positivity)
  refine ⟨χ, hL15, ⟨hL3.trans (by omega), fun i => ⟨hL0.coeff i, ?_, by rw [← hL6, coeff_map, eq_intCast]⟩⟩, ?_, ?_⟩
  ·
    have hc: |(hL0.coeff i: ℝ)| ≤ 2^e*(((n+1)*H)^Multiset.card s*(n*(n*H))^n) := by
      rw [← Complex.norm_intCast, ← eq_intCast (Int.castRingHom ℂ), ← coeff_map, hL11]
      refine (norm_coeff_le_choose_mul_mahlerMeasure i w939661).trans (mul_le_mul ?_ hM
        (mahlerMeasure_nonneg _) (by positivity))
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)))
    obtain ⟨Y, hY⟩ : ∃ Y: ℝ, Y = ((e: ℝ)+1)^2*(H+1) := ⟨_, rfl⟩
    have hL20: (n: ℝ) ≤ e := by exact_mod_cast hpe
    have he0: (0: ℝ) ≤ e := by positivity
    have hL18: (0: ℝ) ≤ n := by positivity
    have hE: (n: ℝ)+1 ≤ (e+1)^2 := by nlinarith
    have hL16: (n: ℝ)*n ≤ (e+1)^2 := by nlinarith
    have hL7: 1 ≤ Y := hY ▸ one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    have hK: ((n: ℝ)+1)*H ≤ Y := hY ▸ mul_le_mul hE (by linarith) (by positivity) (by positivity)
    have hK' : (n: ℝ)*(n*H) ≤ Y := by
      rw [← mul_assoc, hY]; exact mul_le_mul hL16 (by linarith) (by positivity) (by positivity)
    have hb: 2^e*(((n+1)*H)^Multiset.card s*(n*(n*H))^n) ≤ (2*Y^2: ℝ)^e := by
      calc _ ≤ (2: ℝ)^e*(Y^e*Y^e) := by
            gcongr
            · exact (pow_le_pow_left₀ (by positivity) hK _).trans (pow_le_pow_right₀ hL7 (by omega))
            · exact (pow_le_pow_left₀ (by positivity) hK' _).trans (pow_le_pow_right₀ hL7 hpe)
        _ = _ := by ring
    have: |(hL0.coeff i: ℝ)| ≤ (w599519 e H: ℝ) := by
      unfold w599519; push_cast; exact hc.trans (hY ▸ hb)
    exact_mod_cast this
  · intro w hw
    rw [hχ, w439282, mul_eq_zero, or_iff_right (pow_ne_zero _ hlc), Multiset.prod_eq_zero_iff] at hw
    obtain ⟨z, hz, hwz⟩ := Multiset.mem_map.1 hw
    refine ⟨z, ?_, sub_eq_zero.1 hwz⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots hL4).1 hz
  · intro z hz
    rw [hχ, w439282]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, ?_, sub_self _⟩))
    rw [mem_roots hL4, IsRoot, eval_map_algebraMap]
    exact hz
end Corollaries
end
end

/- P.M95855 · PolynomialValueRadicals.Corollaries13 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private lemma integerLift3 {P: ℚ[X]} {e H: ℕ} (h: w196375 P e H) :
    ∃ q: ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H: ℤ) := by
  have hl: P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, w904699⟩ := h.2 i
    have hL11: (q.coeff i: ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have: q.coeff i = z := by exact_mod_cast hL11.trans w904699.symm
    rw [this]
    exact hz
def w036827 (e H: ℕ): ℕ :=
  e*H*H+2^(e*e)*(e*e+1)*((e+1)*H*((e+1)*H+1)^e)
theorem w370028 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H') :
    w036827 e H ≤ w036827 e' H' := by
  unfold w036827
  have h1: 1 ≤ (e' + 1)*H' + 1 := Nat.le_add_left _ _
  gcongr
theorem w813727: Primrec₂ w036827 := by
  have hL5: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have hL0 := Primrec.nat_add
  have he: Primrec fun p: ℕ × ℕ => p.1 := Primrec.fst
  have hH: Primrec fun p: ℕ × ℕ => p.2 := Primrec.snd
  have hee: Primrec fun p: ℕ × ℕ => p.1*p.1 := hmul.comp he he
  have hL7: Primrec fun p: ℕ × ℕ => (p.1+1)*p.2 :=
    hmul.comp (hL0.comp he (Primrec.const 1)) hH
  have hc: Primrec fun p: ℕ × ℕ => (p.1+1)*p.2*((p.1+1)*p.2+1)^p.1 :=
    hmul.comp hL7 (hL5.comp (hL0.comp hL7 (Primrec.const 1)) he)
  have hm: Primrec fun p: ℕ × ℕ => 2^(p.1*p.1)*(p.1*p.1+1) :=
    hmul.comp (hL5.comp (Primrec.const 2) hee) (hL0.comp hee (Primrec.const 1))
  exact hL0.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)
theorem w711244 {p g: ℚ[X]} {e H: ℕ} (hp1: 1 ≤ p.natDegree) (hg: g.Separable)
    (hL13: ∀ z: ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps: w196375 p e H)
    (hgs: w196375 g e H) :
    ∃ (κ: ℕ) (G: ℚ[X]), 0 < κ ∧ (Polynomial.C (κ: ℚ)*g).comp p = derivative p*G ∧ G.Separable ∧
      (∃ N: ℕ, (Polynomial.C (κ: ℚ)*g).comp p ∣ G^N) ∧
      w196375 (Polynomial.C (κ: ℚ)*g) e (w036827 e H) ∧
      w196375 G (e*e) (w036827 e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := w210770 p g hp1 hg hL13
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0: g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := integerLift3 (hgs.comp hps)
  obtain ⟨d, hd, -, w702439⟩ := integerLift3 hps.v367928
  have hL6: d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have hL2: f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have hL12: (κ: ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have hL3: 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr hL6)
  have hL9: (κ: ℚ) ≠ 0 := by exact_mod_cast hL3.ne'
  have hdm: d.map (Int.castRingHom ℚ) = C (κ: ℚ)*d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← hL12]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ: ℚ)*G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have hL4: derivative p*G = C (κ: ℚ)*g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have hL1: G = C (κ: ℚ)*G₀ := by
    apply mul_left_cancel₀ hp'
    rw [hL4, hG₀]
    ring
  have hL8: κ ≤ e*H := by
    have hL10: d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hL6
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) hL10
    have h2: ((d.coeff d.natDegree).natAbs: ℤ) ≤ ((e*H: ℕ): ℤ) := by
      rw [Int.natCast_natAbs]
      exact w702439 _
    have h3: (d.coeff d.natDegree).natAbs ≤ e*H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, hL3, ?_, ?_, ⟨N+1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, hL4]
  · rw [hL1]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit hL9)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [hL1]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [hL1]
    exact dvd_mul_left _ _
  · have hC := hgs.v338785 (κ: ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold w036827
    exact (Nat.mul_le_mul_right H hL8).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) hL2).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (w824009 hL2 (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold w036827
    exact_mod_cast Nat.le_add_left _ _
end Corollaries
end
end

/- P.M51808 · PolynomialValueRadicals.Corollaries3 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w429007 (e H: ℕ): ℕ := 2^e*(e+1)*H^3
theorem w213507 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H') :
    w429007 e H ≤ w429007 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)
private theorem w254066: Primrec fun e: ℕ => 2^e := by
  have h := Primrec.nat_iterate (f := fun e: ℕ => e) (g := fun _: ℕ => 1) (h := fun _ x: ℕ => 2*x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]
theorem w594104: Primrec₂ w429007 := by
  have hH: Primrec fun p: ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (w254066.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [w429007, Nat.succ_eq_add_one]; ring
private theorem integerLift4 {P: ℚ[X]} {e H: ℕ} (h: w196375 P e H) :
    ∃ A: ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H: ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, w787437, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have: A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact w787437
theorem w551153 {f q G: ℚ[X]} {e H: ℕ} (hL1: G ≠ 0) (hf: w367886 f e H) (hG: w367886 G e H)
    (h: f*q = G): w367886 q e (w429007 e H) := by
  obtain ⟨a, ha0, w934672, hfz⟩ := hf
  obtain ⟨b, w055743, w657158, w137131⟩ := hG
  obtain ⟨F, hF, hFH⟩ := integerLift4 hfz
  obtain ⟨B, hB, w689696⟩ := integerLift4 w137131
  set φ := Int.castRingHom ℚ
  have hφ: Function.Injective φ := Int.cast_injective
  have ha' : (a: ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b: ℚ) ≠ 0 := by exact_mod_cast w055743.ne'
  have hL2: f ≠ 0 := by rintro rfl; exact hL1 (by simp [← h])
  have hF0: F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') hL2 (by rw [← hF, Polynomial.map_zero])
  have hB0: B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') hL1 (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have hL7: κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have hL13: 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have hL15: F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1: F.map φ = C (κ: ℚ)*F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have hL11: f = C ((κ: ℚ) / a)*F₀.map φ := by
    have hc: C (a: ℚ)*f = C (κ: ℚ)*F₀.map φ := by rw [← hF, e1]
    calc f = C ((a: ℚ)⁻¹)*(C (a: ℚ)*f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have hL0: B.map φ = F₀.map φ*(C ((κ: ℚ)*b / a)*q) := by
    rw [hB, ← h, hL11, show (κ: ℚ)*b / a = κ / a*b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, hL0⟩
  have hR' : R.map φ = C ((κ: ℚ)*b / a)*q :=
    mul_left_cancel₀ hL15 (by rw [← Polynomial.map_mul, ← hR, hL0])
  have hL4: R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have hL6: B.natDegree ≤ e := by
    have := w137131.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have hL14: R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) hL4
    rw [← hR] at this
    omega
  have hL12: κ.natAbs ≤ H := by
    have hd: κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl: (F.leadingCoeff.natAbs: ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have hL5: 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd hL5 hd).trans (by exact_mod_cast hl)
  have hL9: ((κ.natAbs: ℕ): ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg hL13]
  have key: C (((κ.natAbs*b: ℕ)): ℚ)*q = C (a: ℚ)*R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [hL9]
    field_simp
  have hL3: 1 ≤ H := by omega
  have hM1: 1 ≤ 2^e*(e+1)*H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ: w429007 e H = 2^e*(e+1)*H*H*H := by
    simp only [w429007]
    ring
  refine ⟨κ.natAbs*b, Nat.mul_pos (Int.natAbs_pos.2 hL7) w055743, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1: κ.natAbs*b ≤ H*H := Nat.mul_le_mul hL12 w657158
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans hL14)
  · refine ⟨a*R.coeff i, ?_, ?_⟩
    · have hL8 := w824009 (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) hL6 w689696 i
      rw [abs_mul, Nat.abs_cast]
      have hL10: (a: ℤ)*((2^e*(e+1)*H: ℕ): ℤ) ≤ (w429007 e H: ℤ) := by
        have hn: a*(2^e*(e+1)*H) ≤ w429007 e H := by
          rw [hQ]
          calc a*(2^e*(e+1)*H) ≤ H*(2^e*(e+1)*H) := Nat.mul_le_mul_right _ w934672
            _ = 2^e*(e+1)*H*H*1 := by ring
            _ ≤ 2^e*(e+1)*H*H*H := Nat.mul_le_mul_left _ hL3
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left hL8 (by positivity)).trans hL10
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]
end Corollaries
end
end

/- P.M64125 · PolynomialValueRadicals.Corollaries5 -/
section
noncomputable section
namespace Corollaries
open Polynomial hiding map_ne_zero
open NumberField IsDedekindDomain Real Module AbcStatement
def w558655 (e H: ℕ): ℕ :=
  (2*(e+1))^2*(H*H)+(4*(e+1))^2*(w859182 e (H*H)*2)^4+1
theorem w555853 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H') :
    w558655 e H ≤ w558655 e' H' := by
  have hb := w474134 he (Nat.mul_le_mul hH hH)
  unfold w558655
  gcongr
theorem w718374: Primrec₂ w558655 := by
  have hL2: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE: Primrec fun p: ℕ × ℕ => p.1+1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hL3: Primrec fun p: ℕ × ℕ => p.2*p.2 := Primrec.nat_mul.comp Primrec.snd Primrec.snd
  have hb: Primrec fun p: ℕ × ℕ => w859182 p.1 (p.2*p.2) :=
    w102044.comp Primrec.fst hL3
  have ha: Primrec fun p: ℕ × ℕ => (2*(p.1+1))^2*(p.2*p.2) :=
    Primrec.nat_mul.comp (hL2.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) (Primrec.const 2)) hL3
  have hc: Primrec fun p: ℕ × ℕ => (4*(p.1+1))^2*(w859182 p.1 (p.2*p.2)*2)^4 :=
    Primrec.nat_mul.comp (hL2.comp (Primrec.nat_mul.comp (Primrec.const 4) hE) (Primrec.const 2))
      (hL2.comp (Primrec.nat_mul.comp hb (Primrec.const 2)) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp ha hc) (Primrec.const 1)
private def w475112 (n: ℕ) (f: ℚ[X]): MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n+1),
    MvPolynomial.C (f.coeff i)*MvPolynomial.X 0^i*MvPolynomial.X 1^(n - i)
private lemma w640920 (n: ℕ) (f: ℚ[X]): (w475112 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0: Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1: Fin 2)).pow (n - i))
  convert h using 1
  omega
private lemma w892505 {F: Type} [Field F] [CharZero F] {n: ℕ} {f: ℚ[X]} (hf: f.natDegree ≤ n)
    (x: F): MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (w475112 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), w475112]
  simp [Algebra.smul_def]
private lemma w462886 (n: ℕ) (f: ℚ[X]) :
    w475112 n f = ∑ i ∈ Finset.range (n+1),
      MvPolynomial.monomial (Finsupp.single 0 i+Finsupp.single 1 (n - i)) (f.coeff i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
private lemma w888295 (n: ℕ) (f: ℚ[X]): (w475112 n f).support.card ≤ n+1 := by
  classical
  have hsub: (w475112 n f).support ⊆ (Finset.range (n+1)).image
      fun i => Finsupp.single 0 i+Finsupp.single 1 (n - i) := by
    rw [w462886]
    intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsi)
    exact Finset.mem_image.mpr ⟨i, hi, this.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
private lemma w113112 {f: ℚ[X]} {D Hc: ℕ}
    (h: ∀ i, ∃ z: ℤ, |z| ≤ (Hc: ℤ) ∧ (z: ℚ) = D*f.coeff i) (n: ℕ) (s: Fin 2 →₀ ℕ) :
    ∃ z: ℤ, |z| ≤ (Hc: ℤ) ∧ (z: ℚ) = D*(w475112 n f).coeff s := by
  rw [w462886, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs: ∃ i ∈ Finset.range (n+1), Finsupp.single 0 i+Finsupp.single 1 (n - i) = s
  · obtain ⟨i, hi, his⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right fun hjs => hji (by
      simpa using congrArg (fun t: Fin 2 →₀ ℕ => t 0) (hjs.trans his.symm))) (absurd hi), ite_eq_left his]
    exact h i
  · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun his => hs ⟨i, hi, his⟩]
    exact ⟨0, by simp, by simp⟩
private lemma w179873 {c: ℚ[X]} {m k D B K Hc: ℕ}
    (hc: ∀ i, ∃ z: ℤ, |z| ≤ (B: ℤ) ∧ (z: ℚ) = (Polynomial.C (m: ℚ)*c).coeff i) (hk: k ≤ K)
    (hL1: K*B ≤ Hc) (hD: D = k*m) (i: ℕ) :
    ∃ z: ℤ, |z| ≤ (Hc: ℤ) ∧ (z: ℚ) = D*c.coeff i := by
  obtain ⟨z, hz, w100591⟩ := hc i
  refine ⟨k*z, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast]
    calc (k: ℤ) * |z| ≤ K*B := mul_le_mul (by exact_mod_cast hk) hz (abs_nonneg _) (by positivity)
      _ ≤ Hc := by exact_mod_cast hL1
  · push_cast
    rw [w100591, coeff_C_mul, hD]
    push_cast
    ring
private lemma w986814 {n k: ℕ} (hn: n ≤ k): w196375 ((X: ℚ[X])^n) k 1 := by
  refine ⟨by simpa using hn, fun i => ⟨if i = n then 1 else 0, by split_ifs <;> simp, ?_⟩⟩
  rw [coeff_X_pow]
  split_ifs <;> simp
private lemma w227959 {F: Type} [Field F] [CharZero F] {p q: ℚ[X]} {N: ℕ}
    (hp: p.natDegree ≤ N) (hq: q.natDegree ≤ N) (x: F) :
    (fun j => MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (![w475112 N p, w475112 N q] j))) =
      ![aeval x p, aeval x q] := by
  funext j
  fin_cases j <;> simp [w892505 hp, w892505 hq]
private lemma w835611 {H h d K L N: ℝ} (hd: 0 < d) (hL11: H ≤ K*d+N*h)
    (hlo: N*h - L*d ≤ H): |H / d - N*(h / d)| ≤ max K L := by
  have e: H / d - N*(h / d) = (H - N*h) / d := by field_simp
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have hK := mul_le_mul_of_nonneg_right (le_max_left K L) hd.le
  have hL := mul_le_mul_of_nonneg_right (le_max_right K L) hd.le
  constructor <;> linarith
private lemma w019347 {F: Type} [Field F] [NumberField F] {p q: ℚ[X]} {N: ℕ}
    (hp: p.natDegree ≤ N) (hq: q.natDegree ≤ N) {K: ℝ}
    (hK: log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F)
      (![w475112 N p, w475112 N q] j))) 1) ≤ K*finrank ℚ F) (x: F) :
    Height.logHeight ![aeval x p, aeval x q] ≤ K*finrank ℚ F+N*Height.logHeight ![x, 1] := by
  have hom: ∀ j, (MvPolynomial.map (algebraMap ℚ F) (![w475112 N p, w475112 N q] j)).IsHomogeneous N := by
    intro j
    fin_cases j <;> exact (w640920 N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have w573381 := w227959 hp hq x
  rw [w573381] at h
  linarith
private lemma w526542 {F: Type} [Field F] [NumberField F] {p q: ℚ[X]} {N M: ℕ}
    (hp: p.natDegree ≤ N) (hq: q.natDegree ≤ N) {A: Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ}
    (hA: ∀ a, (A a).IsHomogeneous M) {K: ℝ}
    (hK: log (max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1) ≤
      K*finrank ℚ F) {x: F}
    (hrel: ∀ k, ∑ j, MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (A (k, j))) *
      ![aeval x p, aeval x q] j = (![x, 1] k)^(M+N)) :
    N*Height.logHeight ![x, 1] - (log 2+K)*finrank ℚ F ≤
      Height.logHeight ![aeval x p, aeval x q] := by
  have hom: ∀ a, (MvPolynomial.map (algebraMap ℚ F) (A a)).IsHomogeneous M := fun a => (hA a).map _
  have w573381 := w227959 hp hq x
  have hv' := congrFun w573381
  have h := Height.logHeight_eval_ge hom
    (fun j => MvPolynomial.map (algebraMap ℚ F) (![w475112 N p, w475112 N q] j)) (x := ![x, 1]) (N := N)
    (fun k => by simpa only [hv'] using hrel k)
  rw [w573381] at h
  have hB: 0 < max (Height.mulHeightBound (fun a => MvPolynomial.map (algebraMap ℚ F) (A a))) 1 :=
    lt_of_lt_of_le one_pos (le_max_right _ _)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow] at h
  rw [NumberField.totalWeight_eq_finrank] at h
  linarith
private lemma w303330 {a b c B: ℕ} (ha: a ≤ B) (hb: b ≤ B) (hc: c ≤ B): a*b*c ≤ B^3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (le_of_eq (by ring))
private lemma w351476 {P Q: ℚ[X]} {e H₀: ℕ} (hpq: IsCoprime P Q) (hP: w196375 P e H₀)
    (hQ: w196375 Q e H₀) (F: Type) [Field F] [NumberField F] (x: F) :
    |ht (aeval x P / aeval x Q) - ((max P.natDegree Q.natDegree: ℕ): ℝ)*ht x| ≤
      (((2*(e+1))^2*H₀+(4*(e+1))^2*(w859182 e H₀*2)^4+1: ℕ): ℝ) := by
  set N := max P.natDegree Q.natDegree with w902749
  have hp: P.natDegree ≤ N := le_max_left _ _
  have hq: Q.natDegree ≤ N := le_max_right _ _
  have hNe: N ≤ e := max_le hP.1 hQ.1
  obtain ⟨B, hB⟩ : ∃ B, w859182 e H₀*2 = B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (2*(e+1))^2*H₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (4*(e+1))^2*B^4 = b := ⟨_, rfl⟩
  rw [hB, ha, hb]
  have hL8: ∀ j s, ∃ z: ℤ, |z| ≤ (H₀: ℤ) ∧
      (z: ℚ) = ((1: ℕ): ℚ)*(![w475112 N P, w475112 N Q] j).coeff s := by
    intro j s
    fin_cases j
    · exact w113112 (fun i => by simpa using hP.2 i) N s
    · exact w113112 (fun i => by simpa using hQ.2 i) N s
  have hsupp: ∀ j, (![w475112 N P, w475112 N Q] j).support.card ≤ e+1 := by
    intro j
    fin_cases j <;> exact (w888295 N _).trans (by simp; omega)
  have hK₁ := w313640 ![w475112 N P, w475112 N Q] one_pos hL8 hsupp F
  rw [Fintype.card_fin, ha] at hK₁
  obtain ⟨L, w836084, hL⟩ : ∃ L: ℝ, L ≤ b+1 ∧
      (N: ℝ)*Height.logHeight ![x, 1] - L*finrank ℚ F ≤ Height.logHeight ![aeval x P, aeval x Q] := by
    rcases Nat.eq_zero_or_pos N with w595136 | w128625
    · refine ⟨0, by positivity, ?_⟩
      rw [w595136]
      simpa using Height.logHeight_nonneg _
    obtain ⟨c₀, e₀, hc₀, he₀, h₀, ⟨m₀, hm₀, w783369, hs₀⟩, ⟨m₁, hm₁, w110704, hs₁⟩⟩ :=
      w097680 hpq hP hQ w128625 (w986814 le_rfl)
    obtain ⟨c₁, e₁, hc₁, he₁, h₁, ⟨m₂, hm₂, w146137, hs₂⟩, ⟨m₃, w881370, w136179, hs₃⟩⟩ :=
      w097680 hpq hP hQ w128625 (f := X^0) (w986814 (Nat.zero_le _))
    have hL10: w859182 e H₀*(1+1) = B := hB
    rw [hL10] at w783369 hs₀ w110704 hs₁ w146137 hs₂ w136179 hs₃
    have hL1: B^3*B ≤ B^4 := le_of_eq (by ring)
    let A: Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun a => w475112 (N - 1) (![![c₀, e₀], ![c₁, e₁]] a.1 a.2)
    have hL6: ∀ j s, ∃ z: ℤ, |z| ≤ ((B^4: ℕ): ℤ) ∧
        (z: ℚ) = ((m₀*m₁*m₂*m₃: ℕ): ℚ)*(A j).coeff s := by
      rintro ⟨i, j⟩ s
      fin_cases i <;> fin_cases j
      · exact w113112 (w179873 hs₀.2 (w303330 w110704 w146137 w136179) hL1 (by ring)) _ s
      · exact w113112 (w179873 hs₁.2 (w303330 w783369 w146137 w136179) hL1 (by ring)) _ s
      · exact w113112 (w179873 hs₂.2 (w303330 w783369 w110704 w136179) hL1 (by ring)) _ s
      · exact w113112 (w179873 hs₃.2 (w303330 w783369 w110704 w146137) hL1 (by ring)) _ s
    have hL7: ∀ j, (A j).support.card ≤ e+1 := fun j => (w888295 _ _).trans (by omega)
    have hK₂ := w313640 A (by positivity) hL6 hL7 F
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by simp, hb] at hK₂
    refine ⟨log 2+log ((b: ℝ)+1), ?_,
      w526542 hp hq (M := N - 1) (A := A) (fun a => w640920 _ _) hK₂ ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (show (0: ℝ) < (b: ℝ)+1 by positivity)
      have h2 := Real.log_two_lt_d9
      norm_num at h2
      linarith
    rw [Fin.forall_fin_two]
    constructor
    · have h := congrArg (aeval x) h₀
      simp only [map_add, map_mul, map_pow, aeval_X] at h
      rw [show N - 1+N = 2*N - 1 by omega]
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [w892505 hc₀, w892505 he₀, h]
    · have h := congrArg (aeval x) h₁
      simp only [map_add, map_mul, pow_zero] at h
      simp only [Fin.sum_univ_two, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [w892505 hc₁, w892505 he₁, h]
      simp
  have hd: (0: ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_div_eq_logHeight, Height.logHeight₁_eq_logHeight]
  refine (w835611 hd (w019347 hp hq hK₁ x) hL).trans (max_le ?_ ?_)
  · have h1 := Real.log_le_sub_one_of_pos (show (0: ℝ) < (a: ℝ)+1 by positivity)
    have h3: (0: ℝ) ≤ b := b.cast_nonneg
    push_cast
    linarith
  · have h3: (0: ℝ) ≤ a := a.cast_nonneg
    push_cast
    linarith
theorem w451622 {p q: ℚ[X]} {e H: ℕ} (hpq: IsCoprime p q) (hp: w367886 p e H)
    (hq: w367886 q e H) (F: Type) [Field F] [NumberField F] (x: F) :
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree: ℕ): ℝ)*ht x| ≤
      w558655 e H := by
  obtain ⟨mp, hmp, w789827, w903077⟩ := hp
  obtain ⟨hL0, w125084, w084130, w774880⟩ := hq
  have hc0: ((mp*hL0: ℕ): ℚ) ≠ 0 := by positivity
  have hpd: (C ((mp: ℕ): ℚ)*p).natDegree = p.natDegree := natDegree_C_mul (by positivity)
  have hL5: (C ((hL0: ℕ): ℚ)*q).natDegree = q.natDegree := natDegree_C_mul (by positivity)
  have hL4: w196375 (C ((mp*hL0: ℕ): ℚ)*p) e (H*H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hpd ▸ w903077.1), fun i => ?_⟩
    obtain ⟨z, hz, w100591⟩ := w179873 (D := mp*hL0) w903077.2 w084130 le_rfl (by ring) i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact w100591⟩
  have hL9: w196375 (C ((mp*hL0: ℕ): ℚ)*q) e (H*H) := by
    refine ⟨(natDegree_C_mul hc0).trans_le (hL5 ▸ w774880.1), fun i => ?_⟩
    obtain ⟨z, hz, w100591⟩ := w179873 (D := mp*hL0) w774880.2 w789827 le_rfl rfl i
    exact ⟨z, hz, by rw [coeff_C_mul]; exact w100591⟩
  have hu: IsUnit (C ((mp*hL0: ℕ): ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hcF: algebraMap ℚ F ((mp*hL0: ℕ): ℚ) ≠ 0 := (map_ne_zero _).mpr hc0
  have h := w351476 ((isCoprime_mul_unit_left hu p q).mpr hpq) hL4 hL9 F x
  simp only [map_mul, aeval_C] at h
  rw [mul_div_mul_left _ _ hcF, natDegree_C_mul hc0, natDegree_C_mul hc0] at h
  exact h
end Corollaries
end
end

/- P.M08323 · PolynomialValueRadicals.Corollaries -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement UniqueFactorizationMonoid
def w863184 (e H: ℕ): ℕ := (e+1)*w948698 e H^(e+1)+w948698 e H^e
def w068272 (e H: ℕ): ℕ :=
  (e+2)*2*(2*w863184 e H+1)^e*w599519 e (w948698 e H)+1
def w664298 (e H: ℕ): ℕ := w948698 e H+w948698 (2*e+1) (w068272 e H)
def w394946 (e: ℕ): ℕ := (2*e+1)*(2*e+1)
def w580644 (e H: ℕ): ℕ := H+w948698 e H+w036827 (2*e+1) (w664298 e H)
theorem w783794 (e: ℕ): e ≤ w394946 e :=
  (by omega: e ≤ 2*e+1).trans (Nat.le_mul_of_pos_right _ (by omega))
theorem w057277 (e H: ℕ): H ≤ w580644 e H := by
  unfold w580644
  omega
theorem w757213: Primrec w394946 := by
  have h: Primrec fun e: ℕ => 2*e+1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.comp h h
theorem w380444: Primrec₂ w580644 := by
  have hL2: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hK: Primrec fun p: ℕ × ℕ => w948698 p.1 p.2 := w122146
  have hE: Primrec fun p: ℕ × ℕ => 2*p.1+1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
  have hL: Primrec fun p: ℕ × ℕ => w863184 p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (hL2.comp hK (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))) (hL2.comp hK Primrec.fst)
  have hP: Primrec fun p: ℕ × ℕ => w068272 p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) (Primrec.const 2))
      (hL2.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hL) (Primrec.const 1))
        Primrec.fst)) (w176198.comp Primrec.fst hK)) (Primrec.const 1)
  have hQ: Primrec fun p: ℕ × ℕ => w664298 p.1 p.2 :=
    Primrec.nat_add.comp hK (w122146.comp hE hP)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd hK) (w813727.comp hE hQ)
private lemma w040832 {p: ℚ[X]} (hp: p.Separable) :
    {z: ℂ | aeval z p = 0}.ncard = p.natDegree := by
  classical
  have hP0: p.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hp.ne_zero
  have hL14: {z: ℂ | aeval z p = 0} = ↑(p.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  rw [hL14, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hp.map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
private lemma w530661 {f G: ℚ[X]} (hf: f.Separable) (hG: G ≠ 0)
    (h: ∀ z: ℂ, aeval z f = 0 → aeval z G = 0): f ∣ G := by
  rw [← map_dvd_map' (algebraMap ℚ ℂ)]
  have hL0: f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have hL1: G.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hG
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots hL0 ?_
  rw [Multiset.le_iff_subset (nodup_roots hf.map)]
  intro z hz
  rw [mem_roots hL0, IsRoot, eval_map_algebraMap] at hz
  rw [mem_roots hL1, IsRoot, eval_map_algebraMap]
  exact h z hz
private lemma w513267 {a b: ℚ} {B: ℕ} (ha: ∃ z: ℤ, |z| ≤ B ∧ (z: ℚ) = a)
    (hb: ∃ z: ℤ, |z| ≤ B ∧ (z: ℚ) = b): w196375 (C a*X - C b) 1 B := by
  obtain ⟨hL15, hza, rfl⟩ := ha
  obtain ⟨hL27, hzb, rfl⟩ := hb
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    ((natDegree_C _).trans_le (Nat.zero_le _))), fun i => ?_⟩
  rcases i with _ | _ | i
  · exact ⟨-hL27, by rwa [abs_neg], by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨hL15, hza, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨0, by simp, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
private lemma w424005: w196375 1 0 1 :=
  ⟨by simp, fun i => by rcases i with _ | i <;> [exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp [coeff_one]⟩]⟩
private lemma w730128 {L: ℚ → ℚ[X]} {B: ℕ} (s: Multiset ℚ) (h: ∀ l ∈ s, w196375 (L l) 1 B) :
    w196375 (s.map L).prod (Multiset.card s) ((2*B+1)^Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using w424005
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    refine ((h a (Multiset.mem_cons.2 (Or.inl rfl))).mul
      (ih fun l hl => h l (Multiset.mem_cons_of_mem hl))).mono (by omega) (Nat.mul_le_mul_right _ (by omega))
private lemma w348662 {q: ℚ[X]} {e K: ℕ} (hq: w196375 q e K) {c l: ℚ}
    (ha: ∃ z: ℤ, |z| ≤ K ∧ (z: ℚ) = c*l) (hb: ∃ z: ℤ, |z| ≤ K ∧ (z: ℚ) = c) :
    ∃ z: ℤ, |z| ≤ ((e+1)*K^(e+1): ℕ) ∧ (z: ℚ) = c^e*eval l q := by
  obtain ⟨a, ha, w789970⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  choose w hw hwq using hq.2
  refine ⟨∑ i ∈ Finset.range (e+1), w i*a^i*b^(e - i), ?_, ?_⟩
  · calc |∑ i ∈ Finset.range (e+1), w i*a^i*b^(e - i)|
        ≤ ∑ i ∈ Finset.range (e+1), |w i*a^i*b^(e - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (e+1), (K: ℤ)^(e+1) := Finset.sum_le_sum fun i hi => by
          have hL16: i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_succ', ← Nat.add_sub_cancel' hL16, pow_add,
            Nat.add_sub_cancel_left, ← mul_assoc]
          gcongr
          exact hw i
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · rw [eval_eq_sum_range' (n := e+1) (Nat.lt_succ_of_le hq.1), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbe: (b: ℚ)^e = b^i*b^(e - i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    rw [hwq i, w789970, hbe]
    ring
theorem w577439 {f: ℚ[X]} {e H: ℕ} (hf: f.Separable) (hirr: 0 < w303577 f)
    (hs: w367886 f e H) :
    ∃ p g G: ℚ[X], 1 ≤ p.natDegree ∧ p ∣ f ∧ g.Separable ∧ w303577 g < w303577 f ∧
      g.comp p = derivative p*G ∧ G ≠ 0 ∧ (∃ N: ℕ, g.comp p ∣ G^N) ∧ f ∣ G ∧
      w196375 p (w394946 e) (w580644 e H) ∧ w196375 g (w394946 e) (w580644 e H) ∧
      w196375 G (w394946 e) (w580644 e H) := by
  classical
  have hL0: f ≠ 0 := hf.ne_zero
  have hfe: f.natDegree ≤ e := by
    obtain ⟨m, hm, -, hms⟩ := hs
    rw [← natDegree_C_mul (a := (m: ℚ)) (Nat.cast_pos.2 hm).ne']
    exact hms.1
  obtain ⟨p, hp⟩ := prod_multiset_X_sub_C_dvd f
  set f₁: ℚ[X] := (f.roots.map fun a => X - C a).prod with hf₁
  obtain ⟨c₀, hc₀, hqs⟩ := w346685 hL0 hs (Dvd.intro_left f₁ hp.symm)
  set q: ℚ[X] := C c₀*p with hq
  have hfq: f = f₁*C c₀⁻¹*q := by
    rw [hq, mul_assoc, ← mul_assoc (C c₀⁻¹), ← C_mul, inv_mul_cancel₀ hc₀, C_1, one_mul]
    exact hp
  have hL9: q.Separable := (hfq ▸ hf: (f₁*C c₀⁻¹*q).Separable).of_mul_right
  have hL23: ∀ r: ℚ, eval r q ≠ 0 := by
    intro r hr
    have hrf: r ∈ f.roots := by
      rw [mem_roots hL0, IsRoot, hfq, eval_mul, hr, mul_zero]
    have h1: X - C r ∣ f₁*C c₀⁻¹ :=
      dvd_mul_of_dvd_left (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hrf)) _
    have h3: (X - C r)*(X - C r) ∣ f := hfq ▸ mul_dvd_mul h1 (dvd_iff_isRoot.2 hr)
    exact not_isUnit_X_sub_C r (hf.squarefree _ h3)
  have hL8: ∀ z: ℂ, aeval z (f₁*C c₀⁻¹) = 0 → ∃ l ∈ f.roots, z = algebraMap ℚ ℂ l := by
    intro z hz
    rw [map_mul, aeval_C, mul_eq_zero, or_iff_left (by simpa using hc₀), hf₁, map_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
    obtain ⟨l, hl, w147078⟩ := Multiset.mem_map.1 hz
    exact ⟨l, hl, by simpa [sub_eq_zero] using w147078⟩
  have hL11: w303577 f = q.natDegree := by
    rw [w303577, ← w040832 hL9]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, hL24⟩
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, -, rfl⟩ := hL8 z hz
        exact absurd (by simp) (hL24 l)
      · exact hz
    · intro hz
      have hz' : aeval z q = 0 := hz
      refine ⟨by rw [hfq, map_mul, hz', mul_zero], fun r hr => hL23 r ?_⟩
      rw [← hr, ← eq_ratCast (algebraMap ℚ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval] at hz'
      exact (algebraMap ℚ ℂ).injective (by simpa using hz')
  have hL3: 1 ≤ q.natDegree := by omega
  obtain ⟨χ, w549795, hχs, w996137, w773545⟩ := w690197 hL3 hqs
  have hL18: ∀ l: ℚ, ∃ c: ℚ, l ∈ f.roots → c ≠ 0 ∧ w196375 (C c*(X - C l)) e (w948698 e H) := by
    intro l
    by_cases hl: l ∈ f.roots
    · obtain ⟨c, hc, hcs⟩ := w346685 hL0 hs (dvd_iff_isRoot.2 (isRoot_of_mem_roots hl))
      exact ⟨c, fun _ => ⟨hc, hcs⟩⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose c hc using hL18
  set L: ℚ → ℚ[X] := fun l => C (c l^e)*X - C (c l^e*eval l q) with hL
  have hL10: ∀ l ∈ f.roots, w196375 (L l) 1 (w863184 e H) := by
    intro l hl
    obtain ⟨z₁, hz₁, w783125⟩ := (hc l hl).2.2 1
    obtain ⟨z₀, hz₀, w538584⟩ := (hc l hl).2.2 0
    have h₁: (z₁: ℚ) = c l := by rw [w783125]; simp
    obtain ⟨w, hw, hwq⟩ := w348662 hqs (c := c l) (l := l)
      ⟨-z₀, by rwa [abs_neg], by push_cast; rw [w538584]; simp⟩ ⟨z₁, hz₁, h₁⟩
    refine w513267 ⟨z₁^e, ?_, by push_cast; rw [h₁]⟩ ⟨w, hw.trans ?_, hwq⟩
    · rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) hz₁ e).trans ?_
      exact_mod_cast Nat.le_add_left _ _
    · exact_mod_cast Nat.le_add_right _ _
  have hL4: ∀ l ∈ f.roots, ∀ w: ℂ, aeval w (L l) = 0 ↔ w = algebraMap ℚ ℂ (eval l q) := by
    intro l hl w
    have h: aeval w (L l) = algebraMap ℚ ℂ (c l^e)*(w - algebraMap ℚ ℂ (eval l q)) := by
      simp only [hL, map_sub, map_mul, aeval_C, aeval_X]
      ring
    rw [h, mul_eq_zero, or_iff_right (by simp [(hc l hl).1]), sub_eq_zero]
  set a: ℚ[X] := X*(f.roots.map L).prod*χ with ha
  have w994966: w196375 a (2*e+1) (w068272 e H) := by
    have hcard: Multiset.card f.roots ≤ e := (card_roots' f).trans hfe
    have h1 := ((w513267 (a := 1) (b := 0) (B := 1) ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩).mul
      ((w730128 f.roots hL10).mono hcard (Nat.pow_le_pow_right (by omega) hcard))).mul hχs
    simp only [map_one, one_mul, map_zero, sub_zero] at h1
    refine h1.mono (by omega) ?_
    unfold w068272
    exact Nat.le_succ_of_le (le_of_eq (by ring))
  have ha0: a ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero (Multiset.prod_ne_zero fun h => ?_)) w549795
    obtain ⟨l, hl, w308160⟩ := Multiset.mem_map.1 h
    have := (hL4 l hl (algebraMap ℚ ℂ (eval l q)+1)).1 (by rw [w308160, map_zero])
    norm_num at this
  obtain ⟨c₁, hc₁, hL19⟩ := w346685 ha0 (w994966.w671067 (Nat.le_add_left _ _)) (radical_dvd_self (a := a))
  set g₀: ℚ[X] := C c₁*radical a with hg₀
  have hL7: g₀.Separable := by
    rw [hg₀, mul_comm]
    exact (PerfectField.separable_iff_squarefree.2 squarefree_radical).mul_unit (isUnit_C.2 (Ne.isUnit hc₁))
  have hga: ∀ w: ℂ, aeval w g₀ = 0 ↔ aeval w a = 0 := by
    intro w
    rw [hg₀, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hc₁)]
    constructor
    · intro h
      obtain ⟨d, hd⟩ := radical_dvd_self (a := a)
      rw [hd, map_mul, h, zero_mul]
    · intro h
      obtain ⟨n, d, hd⟩ := exists_dvd_radical_self_pow ha0
      have: aeval w (radical a^n) = 0 := by rw [hd, map_mul, h, zero_mul]
      simp only [map_pow, pow_eq_zero_iff', ne_eq] at this
      exact this.1
  set P' : ℂ[X] := (derivative q).map (algebraMap ℚ ℂ) with hP'
  have hL26: derivative q ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have hL25: P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hL26
  have hL13: w303577 g₀ < w303577 f := by
    rw [hL11]
    calc w303577 g₀ ≤ ((P'.roots.map fun z => aeval z q).toFinset: Set ℂ).ncard := by
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          rintro w ⟨hw, hwq⟩
          rw [hga w, ha, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hw
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          rcases hw with (hw | hw) | hw
          · exact absurd (by simp at hw; simp [hw]) (hwq 0)
          · rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hw
            obtain ⟨l, hl, hl'⟩ := Multiset.mem_map.1 hw
            exact absurd (by rw [(hL4 l hl w).1 hl']; simp) (hwq (eval l q))
          · obtain ⟨z, hz, rfl⟩ := w996137 w hw
            refine Multiset.mem_map_of_mem _ ?_
            rw [mem_roots hL25, IsRoot, hP', eval_map_algebraMap]
            exact hz
      _ ≤ P'.roots.card := by
          rw [Set.ncard_coe_finset]
          exact (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le
      _ ≤ (derivative q).natDegree := (card_roots' _).trans natDegree_map_le
      _ < q.natDegree := natDegree_derivative_lt (by omega)
  have hL22: ∀ z: ℂ, aeval z (derivative q) = 0 → aeval (aeval z q) g₀ = 0 := fun z hz => by
    rw [hga, ha, map_mul, w773545 z hz, mul_zero]
  obtain ⟨κ, G, hκ, hcomp, -, ⟨N, hN⟩, hgs, w391614⟩ := w711244 hL3 hL7 hL22
    (hqs.mono (by omega: e ≤ 2*e+1) (Nat.le_add_right _ _)) (hL19.mono le_rfl (Nat.le_add_left _ _))
  set g: ℚ[X] := C (κ: ℚ)*g₀ with hg
  have hL5: g.Separable := by
    rw [hg, mul_comm]
    exact hL7.mul_unit (isUnit_C.2 (Ne.isUnit (Nat.cast_pos.2 hκ).ne'))
  have hL6: ∀ w: ℂ, aeval w g = 0 ↔ aeval w g₀ = 0 := fun w => by
    rw [hg, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hκ.ne')]
  have hL21: w303577 g = w303577 g₀ := by
    simp only [w303577, hL6]
  have hL1: G ≠ 0 := by
    rintro rfl
    rw [mul_zero, comp_eq_zero_iff] at hcomp
    rcases hcomp with h | ⟨-, h⟩
    · exact hL5.ne_zero h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hfG: f ∣ G := by
    refine w530661 hf hL1 fun z hz => ?_
    have hL12: aeval z (g.comp q) = 0 := by
      rw [aeval_comp, hL6, hga, ha, map_mul, map_mul]
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, hl, rfl⟩ := hL8 z hz
        refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
        rw [map_multiset_prod]
        refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨L l, Multiset.mem_map_of_mem _ hl, ?_⟩)
        exact (hL4 l hl _).2 (aeval_algebraMap_apply_eq_algebraMap_eval _ _)
      · refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
        simp [hz]
    obtain ⟨d, hd⟩ := hN
    have hL17: aeval z G^N = 0 := by rw [← map_pow, hd, map_mul, hL12, zero_mul]
    exact (pow_eq_zero_iff'.1 hL17).1
  have hL20: 2*e+1 ≤ w394946 e := Nat.le_mul_of_pos_right _ (by omega)
  have hK: w036827 (2*e+1) (w664298 e H) ≤ w580644 e H := Nat.le_add_left _ _
  refine ⟨q, g, G, hL3, Dvd.intro_left _ hfq.symm, hL5, hL21 ▸ hL13, hcomp, hL1, ⟨N, hN⟩, hfG,
    hqs.mono (w783794 e) ?_, hgs.mono hL20 hK, w391614.mono le_rfl hK⟩
  unfold w580644
  omega
end Corollaries
end
end

/- P.M85497 · PolynomialValueRadicals.HqLeTransLe -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
theorem w267874 {q: ℚ[X]} {e H: ℕ} (hL0: q ≠ 0) (hq: w367886 q e H)
    (F: Type) [Field F] [NumberField F] (x: F) (hx: aeval x q = 0): ht x ≤ w558655 e H := by
  have hq' := hq
  obtain ⟨m, hm0, w701725, -⟩ := hq
  have hH: 1 ≤ H := le_trans hm0 w701725
  have h1: w367886 (1: ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi: i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := w451622 (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have hL1: q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact hL0 (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have hL2: 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0: ht (0: F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree*ht x :=
        le_mul_of_one_le_left hL2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL1)
    _ ≤ |q.natDegree*ht x| := le_abs_self _
    _ ≤ w558655 e H := h
end Corollaries
end
end

/- P.M85168 · PolynomialValueRadicals.Corollaries9 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w418842 (e H: ℕ): ℕ := e*(w813098 e H+1)
def w423874 (e H: ℕ): ℕ := 2*(((w813098 e H+1)*(2*H)^w813098 e H)^e)^2
def w293370 (e H n: ℕ): ℕ := (n+1)*(w418842 e H+1)
def w717333 (e H _n: ℕ): ℕ :=
  (e+2)*w558655 (w418842 e H) (w423874 e H)+w423874 e H*(H*w429007 e H)^e+1
private theorem w664831: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
private theorem w732755: Primrec₂ w418842 :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (w539480.comp Primrec.fst Primrec.snd)) :)
private theorem w798338: Primrec₂ w423874 := by
  have hS: Primrec fun p: ℕ × ℕ => w813098 p.1 p.2 := w539480.comp Primrec.fst Primrec.snd
  have hb: Primrec fun p: ℕ × ℕ => (w813098 p.1 p.2+1)*(2*p.2)^w813098 p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (w664831.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (w664831.comp (w664831.comp hb Primrec.fst) (Primrec.const 2))
theorem w427458: Primrec (fun t: ℕ × ℕ × ℕ => w293370 t.1 t.2.1 t.2.2) := by
  have hD: Primrec fun t: ℕ × ℕ × ℕ => w418842 t.1 t.2.1 :=
    w732755.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)
theorem w385175: Primrec (fun t: ℕ × ℕ × ℕ => w717333 t.1 t.2.1 t.2.2) := by
  have hH: Primrec fun t: ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK: Primrec fun t: ℕ × ℕ × ℕ => w423874 t.1 t.2.1 := w798338.comp Primrec.fst hH
  have hC: Primrec fun t: ℕ × ℕ × ℕ => w558655 (w418842 t.1 t.2.1) (w423874 t.1 t.2.1) :=
    w718374.comp (w732755.comp Primrec.fst hH) hK
  have hQ: Primrec fun t: ℕ × ℕ × ℕ => t.2.1*w429007 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (w594104.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (w664831.comp hQ Primrec.fst)))
private theorem discriminantNonneg8 {F: Type} [Field F] [NumberField F] (f: ℚ[X]) (x: F) :
    0 ≤ w372658 f x := by
  unfold w372658
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _
private theorem heightNonneg8 {F: Type} [Field F] [NumberField F] (x: F): 0 ≤ ht x := by
  unfold ht
  positivity
private theorem constantOneBound8: w367886 (1: ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]
private theorem w367886.mul' {P Q: ℚ[X]} {e e' H H' : ℕ} (hP: w367886 P e H) (hQ: w367886 Q e' H') :
    w367886 (P*Q) (e+e') ((e+1)*H*H') := by
  obtain ⟨m, hm, hL1, hz⟩ := hP
  obtain ⟨m', hm', w465709, hz'⟩ := hQ
  refine ⟨m*m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m*m' ≤ H*H' := Nat.mul_le_mul hL1 w465709
      _ ≤ (e+1)*H*H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring
private theorem w367886.pow' {P: ℚ[X]} {e H: ℕ} (hP: w367886 P e H) (k: ℕ) :
    w367886 (P^k) (e*k) (((e+1)*H)^k) := by
  obtain ⟨m, hm, hL1, hz⟩ := hP
  refine ⟨m^k, pow_pos hm k,
    Nat.pow_le_pow_left (hL1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]
private theorem w367886.sub' {P Q: ℚ[X]} {e H H' : ℕ} (hP: w367886 P e H) (hQ: w367886 Q e H') :
    w367886 (P - Q) e (2*H*H') := by
  obtain ⟨m, hm, hL1, hz⟩ := hP
  obtain ⟨m', hm', w465709, hz'⟩ := hQ
  refine ⟨m*m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.v338785 (m' : ℤ)).intermediateFieldGt (hz'.v338785 (m: ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2*H*H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring
private theorem w367886.w453232 {s: Finset ℚ} {P: ℚ → ℚ[X]} {D K: ℕ} (h: ∀ i ∈ s, w367886 (P i) D K) :
    w367886 (∏ i ∈ s, P i) (s.card*D) (((D+1)*K)^s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using constantOneBound8
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))
private theorem w572548 {r e m ε δ h c₀ c₁ K T B: ℝ} (he: e+m = r+1) (hδ: δ*(r+1) = ε)
    (hL2: 0 < δ) (hε: 0 < ε) (hh: 0 ≤ h) (hc₀: 0 ≤ c₀)
    (hL8: r*h - c₀ ≤ (1+δ)*(T+e*h+c₁+K+B)) :
    (m - 1 - ε)*h ≤ T+B+c₀+c₁+K := by
  have w759487: (1+δ)*((m - 1 - ε)*h)+(δ+δ*ε)*h = r*h - (1+δ)*(e*h) := by
    have hL36: e = r+1 - m := by linarith
    subst hL36
    rw [← hδ]
    ring
  have hpos: 0 ≤ (δ+δ*ε)*h := by positivity
  have key: (1+δ)*((m - 1 - ε)*h) ≤ (1+δ)*(T+B+c₀+c₁+K) := by
    nlinarith [mul_nonneg hL2.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)
theorem w438440 {c: ℚ} {l: Finset ℚ} {e H: ℕ} (hc: c ≠ 0) (hle: l.card ≤ e)
    (hs: ∀ i ∈ l, w367886 (X - Polynomial.C i) 1 H)
    (hcs: w367886 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n: ℕ)
    (F: Type) [Field F] [NumberField F] (B: ℝ) (hB: w643302 F (1 / ((w293370 e H n: ℝ)+1)) B) :
    w958199 F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n: ℝ)+1)) (B+w717333 e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with w059655
  have hL5: f.natDegree = l.card := by
    rw [w059655, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε: ℝ := 1 / ((n: ℝ)+1) with w657258
  have hε: 0 < ε := by positivity
  have hL2: (0: ℝ) ≤ 1 / ((w293370 e H n: ℝ)+1) := by positivity
  have hL42: Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := w418842 e H with w105040
  set S := w813098 e H with hS
  set w784683 := ((S+1)*(2*H)^S)^e with hKA
  set w230289 := w558655 Dg (w423874 e H) with w050874
  set Q := w429007 e H with hQ
  have hK2: w423874 e H = 2*w784683*w784683 := by rw [hKA, hS]; unfold w423874; ring
  have hsC: (w717333 e H n: ℝ) = ((e: ℝ)+2)*w230289+(w423874 e H: ℝ)*((H: ℝ)*Q)^e+1 := by
    unfold w717333
    push_cast
    ring
  have hL19: (0: ℝ) ≤ w230289 := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := w291459 F _ B hL2 hB
    have hm: (l.card: ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1: ((l.card: ℝ) - 1 - ε)*ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (heightNonneg8 x)
    have h2: (0: ℝ) ≤ ((e: ℝ)+2)*w230289+(w423874 e H: ℝ)*((H: ℝ)*Q)^e := by positivity
    rw [hL5, hsC]
    linarith [discriminantNonneg8 f x]
  · have hL41: 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega: 0 < l.card)
      obtain ⟨m, hm, hL1, -⟩ := hs i hi
      omega
    have he1: 1 ≤ e := by omega
    have hL21: f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hL5; omega
    obtain ⟨a, d, hdisj, w914978, w713276, w744559, w354342⟩ := w218895 hn2 hle hs
    have hL47: 1 ≤ w784683 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac: ∀ k: ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        w367886 (∏ i ∈ l, (X - Polynomial.C i)^k i) Dg w784683 := by
      intro k hk
      have hL39 := w367886.w453232 (s := l) (D := S) (K := (2*H)^S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1+1)*H = 2*H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine hL39.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card*S ≤ e*S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [w105040]; unfold w418842; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i)^a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i)^d i with hD
    set E := A - D with hE
    have hL4 := hfac a fun i hi => by have := w354342 i hi; omega
    have hD0 := hfac d fun i hi => by have := w354342 i hi; omega
    have hL6: w367886 E Dg (w423874 e H) := by rw [hK2]; exact hL4.sub' hD0
    have hL10: w784683 ≤ w423874 e H := by rw [hK2]; nlinarith
    have hAs := hL4.mono le_rfl hL10
    have hDs := hD0.mono le_rfl hL10
    have hL27: w367886 (1: ℚ[X]) Dg (w423874 e H) := constantOneBound8.mono (Nat.zero_le _) (by omega)
    have hL31: A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := hL4
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop: IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij: i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have hL37: E ≠ 0 := sub_ne_zero.mpr w713276
    obtain ⟨NE, w414376, w122844, hL40⟩ := hL6.w712286
    let g: ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg: ∀ i ∈ l, f = (X - Polynomial.C i)*g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [w059655, ← this]
      ring
    have hgs: ∀ i ∈ l, w367886 (g i) e Q := fun i hi =>
      w551153 hL21 ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! hL7 hL11 hL16 hNX using fun i (hi: i ∈ l) => (hs i hi).w712286
    choose! w380270 hL15 hL18 w762611 using fun i (hi: i ∈ l) => (hgs i hi).w712286
    set n₀: ℕ := NE * ∏ i ∈ l, (hL7 i*w380270 i) with w138985
    have hn₀: n₀ ≠ 0 := mul_ne_zero w414376.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (hL11 i hi).ne' (hL15 i hi).ne')
    have hL38: n₀ ≤ w423874 e H*(H*Q)^e := by
      have hL25: 1 ≤ H*Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega: 0 < l.card)
        exact (Nat.mul_le_mul (hL11 i hi) (hL15 i hi)).trans (Nat.mul_le_mul (hL16 i hi) (hL18 i hi))
      refine Nat.mul_le_mul w122844 ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (hL16 i hi) (hL18 i hi)).trans (Nat.pow_le_pow_right hL25 hle))
    have hL45: (2: ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card: ℝ) ≤ e := by exact_mod_cast hle
    have heR: (E.natDegree: ℝ)+l.card = A.natDegree+1 := by exact_mod_cast w744559
    have hR1: (0: ℝ) < A.natDegree+1 := by positivity
    have hL13: w643302 F (ε / (A.natDegree+1)) B := by
      refine w429269 hL2 ?_ hB
      rw [w657258, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR: (A.natDegree: ℝ) ≤ Dg := by exact_mod_cast hL31
      have hL33: (w293370 e H n: ℝ) = ((n: ℝ)+1)*((Dg: ℝ)+1) := by
        unfold w293370
        push_cast
        ring
      rw [hL33]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity: (0: ℝ) ≤ (n: ℝ)+1)]
    have hL46: Real.log n₀ ≤ w423874 e H*(H*Q)^e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity: (0: ℝ) < n₀)
      have h2: (n₀: ℝ) ≤ ((w423874 e H*(H*Q)^e: ℕ): ℝ) := by exact_mod_cast hL38
      push_cast at h2
      linarith
    have hCe: ((l.card: ℝ) - 1)*w230289 ≤ e*w230289 := mul_le_mul_of_nonneg_right (by linarith) hL19
    have hL49: (e: ℝ)*w230289+2*w230289 = ((e: ℝ)+2)*w230289 := by ring
    intro x hfx
    rw [hL5, hsC]
    have hh := heightNonneg8 x
    have hT := discriminantNonneg8 f x
    have hL44: 0 ≤ ε*ht x := mul_nonneg hε.le hh
    by_cases hL0: aeval x E = 0
    ·
      have hxH := w267874 hL37 hL6 F x hL0
      have hB' := w291459 F _ B (div_nonneg hε.le hR1.le) hL13
      have h1: ((l.card: ℝ) - 1)*ht x ≤ ((l.card: ℝ) - 1)*w230289 :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3: (0: ℝ) ≤ (w423874 e H: ℝ)*((H: ℝ)*Q)^e := by positivity
      have hL24: ((l.card: ℝ) - 1 - ε)*ht x = ((l.card: ℝ) - 1)*ht x - ε*ht x := by ring
      rw [hL24]
      linarith
    ·
      have hL17: ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i)*aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have hL9: ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (hL17 i hi ▸ hfx)
      have hAx: aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hL9 i hi)
      have hL3: aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hL9 i hi)
      set y := aeval x A / aeval x D with hy
      have hy0: y ≠ 0 := div_ne_zero hAx hL3
      have hy1: y ≠ 1 := by
        intro h
        apply hL0
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq hL3).mp h
      have hsub: ∀ v: HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀: 𝓞 F) ∈ v.asIdeal) := by
        intro v w573381
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, w400209, hn1⟩ := hcon
        have hdvd: ∀ k: ℕ, k ∣ n₀ → (k: 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have hL12: ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi: hL7 i*w380270 i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have hL22 := w762611 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [hL17 i hi, map_mul]
          exact mul_le_of_le_one_right' hL22
        have hL23: v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, hL12 i hi, one_pow]
        have hL20: v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, hL12 i hi, one_pow]
        have hL28: v.valuation F (aeval x E) = 1 :=
          le_antisymm (hL40 F x v (hdvd _ (dvd_mul_right _ _)) hx1) w400209
        have hvy: v.valuation F y = 1 := by rw [hy, map_div₀, hL23, hL20, div_one]
        have hL29: v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one hL3, ← map_sub, ← hE, map_div₀, hL28, hL20, div_one]
        rcases w573381 with w573381 | w573381
        · exact w573381 hvy
        · exact w573381 hL29
      have hL26: {v: HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (w843610 x).union (w949976 hfx)
      have hL35: {v: HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀: 𝓞 F) ∈ v.asIdeal}.Finite :=
        (w949976 hL0).union (w584144 hn₀)
      have hL32 := w981489 hL26 hL35 hsub
      have hL34 := w981489 (w949976 hL0)
        (w584144 hn₀) (fun v h => h)
      have hL48 := w442970 F n₀ hn₀
      have hL43: logarithmicRadical y ≤ w372658 f x+w166684 (aeval x E)+Real.log n₀ := by
        have hd: (0: ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (hL32.trans (add_le_add le_rfl hL34)) hd
        unfold logarithmicRadical w372658 w166684
        simp only [add_div] at this
        linarith
      have hL50 := w414061 F (aeval x E) hL0
      have hL14 := w451622 isCoprime_one_right hL6 hL27 F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at hL14
      have hyh := w451622 hcop hAs hDs F x
      rw [← w914978, max_self] at hyh
      have hL30 := hL13 y hy0 hy1
      have hL8: (A.natDegree: ℝ)*ht x - w230289 ≤ (1+ε / (A.natDegree+1)) *
          (w372658 f x+(E.natDegree: ℝ)*ht x+w230289+Real.log n₀+B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp hL14).2
        calc (A.natDegree: ℝ)*ht x - w230289 ≤ ht y := by linarith
          _ ≤ (1+ε / (A.natDegree+1))*(logarithmicRadical y+B)   := hL30
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := w572548 heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh hL19 hL8
      have heC: (0: ℝ) ≤ (e: ℝ)*w230289 := by positivity
      linarith
end Corollaries
end
end

/- P.M87681 · PolynomialValueRadicals.Corollaries11 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w630223 (e H: ℕ): ℕ :=
  e*w558655 e (e*H)+e*w558655 e H +
    (e+1)*H*((e+1)*H+1)^e+1
theorem w738155 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H') :
    w630223 e H ≤ w630223 e' H' := by
  unfold w630223
  gcongr
  all_goals first
    | exact w555853 he (Nat.mul_le_mul he hH)
    | exact w555853 he hH
    | omega
theorem w257736: Primrec₂ w630223 := by
  have hL14: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE: Primrec fun q: ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q: ℕ × ℕ => w558655 q.1 (q.1*q.2) :=
    w718374.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR: Primrec fun q: ℕ × ℕ => w558655 q.1 q.2 :=
    w718374.comp hE Primrec.snd
  have hA: Primrec fun q: ℕ × ℕ => (q.1+1)*q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM: Primrec fun q: ℕ × ℕ => (q.1+1)*q.2*((q.1+1)*q.2+1)^q.1 :=
    Primrec.nat_mul.comp hA (hL14.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)
private lemma heightNonneg9 {F: Type} [Field F] [NumberField F] (x: F): 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
private lemma discriminantNonneg9 {F: Type} [Field F] [NumberField F] (f: ℚ[X]) (x: F) :
    0 ≤ w372658 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)
private lemma w592312 {p g G Q: ℚ[X]} {N n: ℕ} (hn: n ≠ 0)
    (hQ: G^N = g.comp p*Q)
    (hnp: ∀ (F: Type) [Field F] [NumberField F] (x: F) (v: HeightOneSpectrum (𝓞 F)),
      (n: 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (hL3: ∀ (F: Type) [Field F] [NumberField F] (x: F) (v: HeightOneSpectrum (𝓞 F)),
      (n: 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F: Type} [Field F] [NumberField F] (x: F) (hG: aeval x G ≠ 0) :
    w372658 g (aeval x p) ≤ w372658 G x+log n := by
  have hQf: {v: HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((w843610 x).union (w949976 hG)).subset fun _ w573381 => w573381
  have key := w981489
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n: 𝓞 F) ∈ v.asIdeal) hQf (w584144 hn) (by
      intro v w573381
      refine (em ((n: 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases w573381 with w573381 | w573381
      · exact absurd (hnp F x v hR hx') (not_le.mpr w573381)
      · have h1: v.valuation F (aeval x (G^N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le w573381 (hL3 F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd: (0: ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := w442970 F n hn
  unfold w372658
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith
private lemma integerLift9 {P: ℚ[X]} {e H: ℕ} (h: w196375 P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H: ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, w787437, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]
private lemma w735471 {F: Type} [Field F] [NumberField F] (P: ℤ[X]) {x: F}
    (v: HeightOneSpectrum (𝓞 F)) (hx: v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h: algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i: 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _
private lemma w542680 {P G: ℚ[X]} {e M e' H' N: ℕ} (hP0: P ≠ 0) (hP: w196375 P e M)
    (hG: w196375 G e' H') (hPG: P ∣ G^N) :
    ∃ (n: ℕ) (Q: ℚ[X]), 0 < n ∧ n ≤ M ∧ G^N = P*Q ∧
      ∀ (F: Type) [Field F] [NumberField F] (x: F) (v: HeightOneSpectrum (𝓞 F)),
        (n: 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := integerLift9 hP
  obtain ⟨g, hg, -⟩ := integerLift9 (hG.pow N)
  have hL5: f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have hL15: ((f.content.natAbs: ℕ): ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have hL0: 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 hL5)
  have hL6: P = C ((f.content.natAbs: ℕ): ℚ)*f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← hL15]
    simp
  have hdvd: f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ hL6.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs: ℚ)⁻¹)*Q₁.map (Int.castRingHom ℚ), hL0, ?_, ?_, ?_⟩
  · have hlc: f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hL5
    have h1: f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3: (f.leadingCoeff.natAbs: ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc: C ((f.content.natAbs: ℕ): ℚ)*C ((f.content.natAbs: ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, hL6]
    calc _ = C ((f.content.natAbs: ℕ): ℚ)*C ((f.content.natAbs: ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ)*Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (w735471 Q₁ v hx)
    have h1: v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs: 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]
theorem w047427 {p g G: ℚ[X]} {e H: ℕ} (hp1: 1 ≤ p.natDegree)
    (hL4: g.comp p = derivative p*G) (hL9: G ≠ 0) (hN: ∃ N: ℕ, g.comp p ∣ G^N) (hp: w196375 p e H)
    (hg: w196375 g e H) (hL7: w196375 G e H) {ε hL1: ℝ} (hε0: 0 < ε) (hL22: 0 ≤ hL1)
    (F: Type) [Field F] [NumberField F] (B: ℝ) (hB: -log 2 ≤ B)
    (hL17: w958199 F g (ε / p.natDegree) (B+hL1)): w958199 F G ε (B+(hL1+w630223 e H)) := by
  have hp0: p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have hL2: 1 ≤ H := by
    obtain ⟨z, hz, w042980⟩ := hp.2 p.natDegree
    have hL12: z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← w042980]; simp))
    exact_mod_cast (Int.one_le_abs hL12).trans hz
  have hL13: g.comp p ≠ 0 := by rw [hL4]; exact mul_ne_zero hp' hL9
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M: ℕ, M = (e+1)*H*((e+1)*H+1)^e := ⟨_, rfl⟩
  obtain ⟨n, Q, hL0, w715728, hQ, hL3⟩ := w542680 hL13 (hg.comp hp) hL7 hN
  rw [← hM] at w715728
  have hL19: w367886 (1: ℚ[X]) e H := w196375.w671067 ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ hL2
  have hc := fun x: F => w451622 isCoprime_one_right (hp.w671067 hL2) hL19 F x
  have hL20 := w267874 hp'
    (hp.v367928.w671067 (by simpa using Nat.mul_le_mul (hp1.trans hp.1) hL2)) F
  have hK: ((w630223 e H: ℕ): ℝ) =
      e*(w558655 e (e*H): ℝ)+e*(w558655 e H: ℝ)+M+1 := by
    rw [hM]; unfold w630223; push_cast; ring
  have hL8: (0: ℝ) ≤ w558655 e H := Nat.cast_nonneg _
  have he0: (0: ℝ) ≤ e := Nat.cast_nonneg _
  have hL21: 0 ≤ e*(w558655 e H: ℝ) ∧ 0 ≤ e*(w558655 e (e*H): ℝ) :=
    ⟨mul_nonneg he0 hL8, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have hL23: log 2 < 1 ∧ log (n: ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n: ℝ)) (by exact_mod_cast hL0),
      (by exact_mod_cast w715728: (n: ℝ) ≤ M)]⟩
  have hnp: ∀ (F: Type) [Field F] [NumberField F] (x: F) (v: HeightOneSpectrum (𝓞 F)),
      (n: 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := integerLift9 hp
    exact hP ▸ w735471 P v hx
  have hL11: (G.natDegree: ℝ) ≤ e := by exact_mod_cast hL7.1
  have hL24: (g.natDegree: ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0: (0: ℝ) < p.natDegree := by exact_mod_cast hp1
  have hL10: g.natDegree*p.natDegree+1 = p.natDegree+G.natDegree := by
    have h := congrArg natDegree hL4
    rw [natDegree_comp, natDegree_mul hp' hL9, natDegree_derivative] at h
    omega
  set a: ℝ := (g.natDegree: ℝ) - 1 - ε / p.natDegree with w112074
  have hL18: (G.natDegree: ℝ) - 1 - ε = p.natDegree*a := by
    have h := congrArg (Nat.cast (R := ℝ)) hL10
    push_cast at h
    rw [w112074]; field_simp; linarith
  have hL16: a ≤ e := by linarith [div_pos hε0 hm0]
  intro x w860779
  have htx := heightNonneg9 x
  have htc := discriminantNonneg9 G x
  rw [hK]
  by_cases hx: aeval x (derivative p) = 0
  · have h2: ((G.natDegree: ℝ) - 1 - ε)*ht x ≤ e*(w558655 e (e*H): ℝ) :=
      calc ((G.natDegree: ℝ) - 1 - ε)*ht x ≤ G.natDegree*ht x := by nlinarith
        _ ≤ e*(w558655 e (e*H): ℝ) := mul_le_mul hL11 (hL20    x hx) htx he0
    linarith
  rw [hL18]
  by_cases ha: 0 ≤ a
  · have hgx: aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, hL4, map_mul]; exact mul_ne_zero hx w860779
    have h1: a*ht (aeval x p) ≤ w372658    g (aeval x p)+(B+hL1) := hL17 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3: (p.natDegree: ℝ)*ht x - w558655 e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := w592312 hL0.ne' hQ hnp     hL3 x w860779
    have h5: a*(p.natDegree*ht x - w558655 e H) ≤ a*ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have hL25: a*(w558655 e H: ℝ)      ≤ e*w558655 e H :=
      mul_le_mul_of_nonneg_right hL16 hL8
    nlinarith
  · have h1: (p.natDegree: ℝ)*a*ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith
end Corollaries
end
end

/- P.M89870 · PolynomialValueRadicals.Factorial -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w124985 (e H: ℕ): ℕ := w558655 e (w429007 e H+1)*(e+2)+1
theorem w381775 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H') :
    w124985 e H ≤ w124985 e' H' := by
  unfold w124985
  gcongr
  exact w555853 he (Nat.add_le_add_right (w213507 he hH) 1)
theorem w332605: Primrec₂ w124985 := by
  have hq: Primrec fun p: ℕ × ℕ => w429007 p.1 p.2 := w594104
  have hr: Primrec fun p: ℕ × ℕ => w558655 p.1 (w429007 p.1 p.2+1) :=
    w718374.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)
private lemma w339166 {F: Type} [Field F] [NumberField F] (f: ℚ[X]) (x: F) :
    0 ≤ w372658 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
private lemma w324144 {F: Type} [Field F] [NumberField F] (x: F): 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
private lemma w134639 {F: Type} [Field F] [NumberField F] (g q: ℚ[X]) (x: F)
    (hgx: aeval x g ≠ 0) (hL0: aeval x q ≠ 0) :
    w372658 (g*q) x ≤ w372658 g x+w166684 (aeval x q) := by
  unfold w372658 w166684
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine w981489
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g*q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((w843610 x).union (w949976 hgx)).subset fun _ w573381 => w573381)
    (w949976 hL0) ?_
  rintro v (w573381 | w573381)
  · exact Or.inl (Or.inl w573381)
  · by_cases hg: v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at w573381
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) w573381
private lemma w271023 {P: ℚ[X]} {e H: ℕ} (h: w367886 P e H): P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd
private lemma constantOneBound10 {e K: ℕ} (hK: 1 ≤ K): w367886 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi: i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩
theorem w264701 {f g: ℚ[X]} {e H: ℕ} (hL1: f ≠ 0) (hgf: g ∣ f) (hf: w367886 f e H)
    (hg: w367886 g e H) {ε: ℝ} (hε0: 0 ≤ ε) (hL4: ε ≤ 1) (F: Type) [Field F] [NumberField F] (B: ℝ)
    (hB: -log 2 ≤ B) (h: w958199 F f ε B): w958199 F g ε (B+w124985 e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0: g ≠ 0 := left_ne_zero_of_mul hL1
  have hL2: q ≠ 0 := right_ne_zero_of_mul hL1
  have hq: w367886 q e (w429007 e H+1) :=
    (w551153 hL1 hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := w558655 e (w429007 e H+1) with hR
  have hC: (w124985 e H: ℝ) = R*(e+2)+1 := by
    simp [w124985, hR]
  have hL3: (0: ℝ) ≤ R := Nat.cast_nonneg _
  have hL6: (g.natDegree: ℝ) ≤ e := by exact_mod_cast w271023 hg
  have hL5: log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0: ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := w339166 g x
  have h0 := w324144 x
  rw [hC]
  by_cases hL0: aeval x q = 0
  · have hx: ht x ≤ R := w267874 hL2 hq F x hL0
    have h1: ((g.natDegree: ℝ) - 1 - ε)*ht x ≤ (e+2)*R := by
      calc ((g.natDegree: ℝ) - 1 - ε)*ht x ≤ |(g.natDegree: ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e+2)*R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree: (0: ℝ) ≤ _)]
    nlinarith
  · have hfx: aeval x (g*q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx hL0
    have h1 := h x hfx
    have h2 := w134639 g q x hgx          hL0
    have h3 := w414061 F (aeval           x q) hL0
    have h4 := w451622 (isCoprime_one_right (x := q)) hq (constantOneBound10 (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 hL2, Nat.cast_add] at h1
    nlinarith
end Corollaries
end
end

/- P.M28455 · PolynomialValueRadicals.DescendedBlowupData -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w497665 (s: ℕ × ℕ × ℕ): ℕ × ℕ × ℕ :=
  (w394946 s.1, w580644 s.1 s.2.1, s.1*(s.2.2+1))
def w378798: ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => w293370 s.1 s.2.1 s.2.2
  | k+1, s => max (w293370 s.1 s.2.1 s.2.2) (w378798 k (w497665 s))
def w199487: ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => w717333 s.1 s.2.1 s.2.2
  | k+1, s => max (w717333 s.1 s.2.1 s.2.2)
      (w199487 k (w497665 s)+w630223 (w394946 s.1) (w580644 s.1 s.2.1) +
        w124985 (w394946 s.1) (w580644 s.1 s.2.1+s.2.1))
private theorem w109493 {f: ℚ[X]} (hf: f.Separable) (h0: w303577 f = 0)
    {s: ℕ × ℕ × ℕ} (hs: w367886 f s.1 s.2.1) (D: ℕ) (hD: w293370 s.1 s.2.1 s.2.2 ≤ D)
    (F: Type) [Field F] [NumberField F] (B: ℝ) (hB: w643302 F (1 / ((D: ℝ)+1)) B) :
    w958199 F f (1 / ((s.2.2: ℝ)+1)) (B+w717333 s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := w530775 hf h0 hs
  refine w438440 hc hle hl hs s.2.2 F B (w429269 (by positivity) ?_ hB)
  have: (w293370 s.1 s.2.1 s.2.2: ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
theorem w719547 (k: ℕ) (s: ℕ × ℕ × ℕ) (f: ℚ[X]) (hf: f.Separable)
    (hk: w303577 f ≤ k) (hs: w367886 f s.1 s.2.1) (F: Type) [Field F] [NumberField F] (B: ℝ)
    (hB: w643302 F (1 / ((w378798 k s: ℝ)+1)) B) :
    w958199 F f (1 / ((s.2.2: ℝ)+1)) (B+w199487 k s) := by
  induction k generalizing s f with
  | zero => exact w109493 hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have hL6: w717333 e H n ≤ w199487 (k+1) (e, H, n) := le_max_left _ _
    have hL7: w199487 k (w497665 (e, H, n))+w630223 (w394946 e) (w580644 e H) +
        w124985 (w394946 e) (w580644 e H+H) ≤ w199487 (k+1) (e, H, n) := le_max_right _ _
    have hL5: w293370 e H n ≤ w378798 (k+1) (e, H, n) := le_max_left _ _
    have hL2: w378798 k (w497665 (e, H, n)) ≤ w378798 (k+1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (w303577 f) with h0 | hpos
    · refine w818579 ?_ (w109493 (s := (e, H, n)) hf h0 hs _ hL5 F B hB)
      have: (w717333 e H n: ℝ) ≤ w199487 (k+1) (e, H, n) := by exact_mod_cast hL6
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, w736210, hN, hfG, hps, hgs, hL1⟩ := w577439 hf hpos hs
    have hH: 1 ≤ H := by obtain ⟨m, hm0, w701725, -⟩ := hs; omega
    have hL0: 1 ≤ w580644 e H := hH.trans (w057277 e H)
    have hfe: f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, w917482, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at w917482
    have hd: p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg: w643302 F (1 / ((w378798 k (w497665 (e, H, n)): ℝ)+1)) B := by
      refine w429269 (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have: (w378798 k (w497665 (e, H, n)): ℝ) ≤ w378798 (k+1) (e, H, n) := by
        exact_mod_cast hL2
      linarith
    have hlg := ih (w497665 (e, H, n)) g hg (by omega) (hgs.w671067 hL0) hBg
    have hε: 1 / (((w497665 (e, H, n)).2.2: ℝ)+1) ≤ (1 / ((n: ℝ)+1)) / p.natDegree := by
      have hd' : (p.natDegree: ℝ) ≤ e := by exact_mod_cast hd
      have hL11: (1: ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn: (0: ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [w497665]
      push_cast
      nlinarith
    have hL4: 1 / ((n: ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n: (0: ℝ) ≤ n)]
    have hL10: -log 2 ≤ B := w291459 F _ B (by positivity) hB
    have hL9 := w047427 hp1 hcomp w736210 hN hps hgs hL1 (by positivity) (Nat.cast_nonneg _) F B hL10
      (w800978 hε hlg)
    have hL3: w367886 G (w394946 e) (w580644 e H+H) := (hL1.w671067 hL0).mono le_rfl (by omega)
    have hfq: w367886 f (w394946 e) (w580644 e H+H) := hs.mono (w783794 e) (by omega)
    have hL8 := w264701 w736210 hfG hL3 hfq (by positivity) hL4 F _
      (by have: (0: ℝ) ≤ (w199487 k (w497665 (e, H, n)): ℝ)+w630223 (w394946 e) (w580644 e H) :=
            by positivity
          linarith) hL9
    refine w818579 ?_ hL8
    have: ((w199487 k (w497665 (e, H, n))+w630223 (w394946 e) (w580644 e H) +
        w124985 (w394946 e) (w580644 e H+H): ℕ): ℝ) ≤ w199487 (k+1) (e, H, n) := by
      exact_mod_cast hL7
    push_cast at this
    linarith
end Corollaries
end
end

/- P.M66118 · PolynomialValueRadicals.Corollaries6 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w365714 (e H n: ℕ): ℕ := w378798 e (e, H+1, n)
def w602439 (e H n: ℕ): ℕ := w199487 e (e, H+1, n)
theorem w745474: w385720 w365714 w602439 := by
  intro f hf H n hH F _ _ B hB
  have hQ: w367886 (f.map (Int.castRingHom ℚ)) f.natDegree (H+1) :=
    ((w876849 f hH).mono le_rfl (Nat.le_succ H)).w671067 (Nat.le_add_left 1 H)
  have hk: w303577 (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (w323470 hf).trans (natDegree_map_le)
  exact w719547 f.natDegree (f.natDegree, H+1, n) _ hf hk hQ F B hB
theorem w096101 {D C: ℕ → ℕ → ℕ → ℕ} (h: w385720 D C) (f: ℤ[X])
    (hf: (f.map (Int.castRingHom ℚ)).Separable): w734400 (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H: ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH: ∀ i, |f.coeff i| ≤ (H: ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi: i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n: ℝ)+1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact w800978 hn.le (h f hf H n hH F B hB)
end Corollaries
end
end

/- P.M52863 · PolynomialValueRadicals.Corollaries4 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
theorem w110834 {A: ℕ → ℕ → ℕ} (hA: ∀ d m: ℕ, RelativeAt d (1 / ((m: ℝ)+1)) (A d m)) :
    w295008 (w949699 w365714 w602439 A) :=
  w600890 w745474 hA
end Corollaries
end
end

/-! 通过迭代 Ackermann 函数控制消元过程中系数与次数的增长。 -/

/- P.M46665 · PolynomialValueRadicals.AckLtAckRight -/
section
namespace Arithmetic.LevelSeven.DegreeBounds
open Corollaries
theorem w336451 (m n k: ℕ): ack m (n+k) ≤ ack (m+k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))
theorem w080053 (m n b: ℕ): (ack m)^[n] b ≤ ack (m+1) (b+n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h
theorem w580046 {a b x y: ℕ} (ha: a ≤ x) (hb: b ≤ x) (hy: ack 4 (x+3) ≤ y) :
    a+b ≤ y ∧ a*b ≤ y ∧ a^b ≤ y := by
  have p: ∀ y, 2*2^y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q: ∀ y z, y ≤ z → 2^y ≤ ack 3 z := fun y z h => by
    have := p y; have: ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l: x ≤ 2^x := Nat.lt_two_pow_self.le
  have h1: x+x ≤ ack 3 x := by have := p x; omega
  have h2: x*x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3: a^b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4: ack 3 (ack 3 (ack 3 x)) ≤ y := (w080053 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega
theorem w710386 {a b x: ℕ} (m: ℕ) (ha: a ≤ x) (hb: b ≤ x) :
    a+b ≤ ack (m+7) x ∧ a*b ≤ ack (m+7) x ∧ a^b ≤ ack (m+7) x :=
  w580046 ha hb ((w336451 4 x 3).trans (ack_mono_left x (by omega)))
theorem w793718 (b: ℕ): (b+2)^(b+2) ≤ (ack 4)^[5] b := by
  refine (w580046 le_rfl le_rfl (ack_mono_right 4 (?_: _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega
structure Le (m j x a: ℕ): Prop where
  le: a ≤ (ack (m+7))^[j] x
variable {m i j x a b: ℕ}
theorem Le.v791119 {c: ℕ} (h: c ≤ ack (m+7) ((ack (m+7))^[j] x)): Le m (j+1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha: Le m j x a) (hb: Le m j x b): Le m (j+1) x (a+b) := .v791119 (w710386 m ha.le hb.le).1
theorem Le.mul (ha: Le m j x a) (hb: Le m j x b): Le m (j+1) x (a*b) := .v791119 (w710386 m ha.le hb.le).2.1
theorem Le.pow (ha: Le m j x a) (hb: Le m j x b): Le m (j+1) x (a^b) := .v791119 (w710386 m ha.le hb.le).2.2
theorem Le.v350253 {k: ℕ} (h: b ≤ ack k a) (hk: k ≤ m+7) (ha: Le m j x a): Le m (j+1) x b :=
  .v791119 (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha: Le m i x a) (h: i ≤ j): Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .v791119 (k.le.trans (lt_ack_right _ _).le)
theorem Le.algebraMapIdentity (h: a ≤ x): Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha: Le m j x a) (hb: Le m j x b): Le m j x (max a b) := ⟨max_le ha.le hb.le⟩
theorem v160903 {e H n: ℕ} (hx: 4 ≤ x) (he: Le 0 j x e) (hH: Le 0 j x H) (hn: Le 0 j x n) :
    (Le 0 (j+30) x (w394946 e) ∧ Le 0 (j+30) x (w580644 e H+H) ∧ Le 0 (j+30) x (e*(n+1))) ∧
    Le 0 (j+30) x (w293370 e H n) ∧ Le 0 (j+30) x (w717333 e H n) ∧
    Le 0 (j+30) x (w630223 e H) ∧ Le 0 (j+30) x (w124985 e H) := by
  have a: Le 0 (j+4) x (w948698 e H) := by unfold w948698; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have b: Le 0 (j+18) x (w664298 e H) := by
    unfold w664298; rw [w948698.eq_1 (2*e+1)]; unfold w068272 w863184 w599519; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have c: Le 0 (j+5) x (w813098 e H) := by unfold w813098; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have d: Le 0 (j+12) x (w423874 e H) := by unfold w423874; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  unfold w394946 w580644 w036827 w293370 w717333 w630223 w124985
    w558655 w859182 w429007 w418842
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
theorem w205574 (hx: 4 ≤ x) (k: ℕ): ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j+32*k+30) x (w378798 k (e, H, n)) ∧ Le 0 (j+32*k+30) x (w199487 k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (v160903 hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, w624511⟩, hL2, hL1, -⟩ := v160903 hx he hH hn
    have hL0: Le 0 (j+30) x (w580644 e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 hL0 w624511
    refine ⟨(hL2.mono (by omega)).max (t1.mono (by omega)), (hL1.mono (by omega)).max ?_⟩
    exact ((t2.add ((v160903 hx s1 hL0 w624511).2.2.2.1.mono (by omega))).add
      ((v160903 hx s1 s2 w624511).2.2.2.2.mono (by omega))).mono (by omega)
theorem w014367 {G K: ℕ → ℕ} (hG: ∀ b, G b ≤ ack 12 b) (hK: ∀ n, K n ≤ ack 4 (10+2^15*(n+2)))
    (hx: 84 ≤ x): Le 5 19 x (bound x ((x+3)^3) G (w452801 w365714 w602439 K)) ∧
      Le 5 19 x (2*v258725 ((x+3)^3)+2) := by
  have hn: Le 5 2 x ((x+3)^3) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  generalize (x+3)^3 = n at hn
  have h1: Le 5 6 x (v258725 n) := by unfold v258725; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h2: Le 5 4 x (w354734 n) := by unfold w354734; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h3: Le 5 6 x (G (w354734 n^4)) := .v350253 (hG _) le_rfl (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
  have h4: Le 5 7 x (w123713 n+1) := by unfold w123713; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h5: Le 5 7 x (2*v258725 n) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have hL3: Le 5 4 x (6*n^2) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h7: Le 5 16 x ((Finset.range (6*n^2+1)).sup fun d =>
      w452801 w365714 w602439 K d (w123713 n) (2*v258725 n)) := ⟨Finset.sup_le fun d hd => by
    have hd: Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans hL3.le⟩
    have hy: Le 5 7 x ((ack (5+7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := w205574 (Le.algebraMapIdentity (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5+7))^[7] x = y at hy a b
    have a: Le 5 9 x (w365714 d (w123713 n) (2*v258725 n)) := .v350253 (a.le.trans (w080053 _ _ _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
    have b: Le 5 9 x (w602439 d (w123713 n) (2*v258725 n)) := .v350253 (b.le.trans (w080053 _ _ _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
    have c: Le 5 13 x (K (w365714 d (w123713 n) (2*v258725 n))) := .v350253 (hK _) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
    refine Le.le ?_
    unfold w452801; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))⟩
  unfold bound w771071
  constructor <;> (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
theorem w460608 {G K: ℕ → ℕ} (hG: ∀ b, G b ≤ ack 12 b) (hK: ∀ n, K n ≤ ack 4 (10+2^15*(n+2)))
    (he: x = ack 12 8) {R k: ℕ} (hR: R ≠ 0) (hk: k ≤ 2*v258725 ((x+3)^3)+2) :
    bound x ((x+3)^3) G (w452801 w365714 w602439 K)*R^k ≤ (2*R)^ack 13 28 := by
  subst he
  have hx: 84 ≤ ack 12 8 := le_trans (by norm_num) (w710386 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := w014367 hG hK hx
  have c: (ack (5+7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (w080053 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))
end Arithmetic.LevelSeven.DegreeBounds
end

/- P.M53218 · PolynomialValueRadicals.NumberFieldBoxConditionCondition -/
section
namespace Arithmetic.LevelSeven.Field
open Corollaries Arithmetic.LevelSeven.DegreeBounds NumberField Height Module
def w534423: Prop := ∀ (F: Type) [Field F] [NumberField F] (s: Fin 4 → F), IsNondegenerateZeroSum s →
  (TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28*smallOrderWeight s+ack 13 (finrank ℚ F+28)*(1+Real.log |(discr F: ℝ)|)
variable {G: ℕ → ℕ} {A: ℕ → ℕ → ℕ} (hG: ∀ b, G b ≤ ack 12 b)
  (hA: ∀ d n, A d n ≤ ack 4 (9+2^(d+14)*(n+2)))
include hG hA
theorem w014367 {x y d: ℕ} (hx: 84 ≤ x) (hy: y ≤ x) (hd: d ≤ x): Le 5 19 x
    (bound x ((y+3)^3) d G (fun m => G m*(2*m+3)) (w949699 w365714 w602439 A)) := by
  have hn: Le 5 2 x ((y+3)^3) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  generalize (y+3)^3 = n at hn
  have h1: Le 5 6 x (v258725 n) := by unfold v258725; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h2: Le 5 4 x (w354734 n) := by unfold w354734; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h3: Le 5 6 x (G (w354734 n^4)) := .v350253 (hG _) le_rfl (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
  have h4: Le 5 7 x (w123713 n+1) := by unfold w123713; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h5: Le 5 7 x (2*v258725 n) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have hL0: Le 5 4 x (6*n^2) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have h7: Le 5 7 x (w771071 G n) := by unfold w771071; (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have w376869: Le 5 8 x (d*w771071 G n) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
  have hL1: Le 5 9 x (G (d*w771071 G n)) := .v350253 (hG _) le_rfl w376869
  have h0: Le 5 14 x ((Finset.range (6*n^2+1) ×ˢ Finset.range (d*w771071 G n+1)).sup fun p =>
      w949699 w365714 w602439 A p.1 (w123713 n) p.2 (2*v258725 n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he: Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans hL0.le⟩
    have hm: Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans w376869.le⟩
    have hz: Le 5 7 x ((ack (5+7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := w205574 (Le.algebraMapIdentity (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5+7))^[7] x = z at hz a b
    have a: Le 5 9 x (w365714 e (w123713 n) (2*v258725 n)) := .v350253 (a.le.trans (w080053 _ _ _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
    have b: Le 5 9 x (w602439 e (w123713 n) (2*v258725 n)) := .v350253 (b.le.trans (w080053 _ _ _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
    have c: Le 5 13 x (A m (w365714 e (w123713 n) (2*v258725 n))) := .v350253 (hA _ _) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
theorem w002182 {e: ℕ → ℕ} {C: ℕ → ℕ → ℕ} (he: e 3 = ack 12 8) (hC: ∀ d, C 3 d = ack 12 (d+8))
    (h: v534810 e C G (fun m => G m*(2*m+3)) (w949699 w365714 w602439 A)): w534423 := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx: 84 ≤ e 3 := (le_trans (by norm_num) (w710386 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up: ∀ d x, x = ack 12 (d+8) → (ack (5+7))^[19] x ≤ ack 13 (d+28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (w080053 12 20 _)
  have y: e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (DegreeBounds.w014367 hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (w014367 hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l: 0 ≤ Real.log |(discr F: ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))
end Arithmetic.LevelSeven.Field
end
