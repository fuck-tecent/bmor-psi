import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.NumericCertAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.NumericCertBounds

open scoped BigOperators Classical
open MeasureTheory intervalIntegral Chen1978.CertAux

namespace Chen1978

/-!
# Numerical Certification for Wu (2004) §7 Functional Inequality — Matrix & Dual Certificate

Imports the Wu (2004) §7 definitions, positivity/integrability theorems, and `PsiRow` / `sigma0`
lower bounds from `NumericCertBounds`, certifies lower bounds for the 9×9 operator matrix `A`,
and proves `H_22_ge_cert`.
-/

/-! ## Section 5: Certified Lower Bounds for the 9×9 Matrix `A_{i, j}` -/

private def termTPowLo (lo hi a b : Q) (kpow : ℤ) (cden : Q) (n : ℕ) : ℤ :=
  let u := Q.max lo a
  let v := Q.min hi b
  if Q.leBool v u then 0
  else kpow * (intLogAffTLo ⟨1, 1⟩ ⟨1, 1⟩ u v n).lo -
    ((ivLog cden).mul (logPos (v.num * u.den) (v.den * u.num))).hi

private def termTPowOk (lo hi a b : Q) (cden : Q) (n : ℕ) : Bool :=
  let u := Q.max lo a
  let v := Q.min hi b
  decide (0 < lo.den) && decide (0 < hi.den) && decide (0 < a.den) && decide (0 < b.den) &&
  Q.leBool lo hi &&
  if Q.leBool v u then true
  else affTOk ⟨1, 1⟩ ⟨1, 1⟩ u v n && qLogOk cden && logPosOk (v.num * u.den) (v.den * u.num)

private lemma termTPowLo_le {lo hi a b cden : Q} {kpow : ℕ} {n : ℕ}
    (hok : termTPowOk lo hi a b cden n = true) :
    (termTPowLo lo hi a b (kpow : ℤ) cden n : ℝ) / (FPScale : ℝ) ≤
      ∫ t in lo.val..hi.val, indIcc a.val b.val t * (Real.log ((t + 1) ^ kpow / cden.val) / t) := by
  simp only [termTPowOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hlod, hhid⟩, had⟩, hbd⟩, hlohi⟩, hbr⟩ := hok
  have hlohiR : lo.val ≤ hi.val := (Q.leBool_iff hlod hhid).mp hlohi
  unfold termTPowLo; dsimp only
  set u := Q.max lo a
  set v := Q.min hi b
  have hud : 0 < u.den := Q.max_den_pos hlod had
  have hvd : 0 < v.den := Q.min_den_pos hhid hbd
  have huv_max : u.val = max lo.val a.val := Q.max_val hlod had
  have huv_min : v.val = min hi.val b.val := Q.min_val hhid hbd
  rw [integral_indIcc_mul_eq hlohiR, ← huv_max, ← huv_min]
  by_cases hle : v.leBool u = true
  · simp only [hle, ↓reduceIte] at hbr ⊢
    have hvle : v.val ≤ u.val := (Q.leBool_iff hvd hud).mp hle
    simp only [Int.cast_zero, zero_div]
    split_ifs with hle2
    · rw [le_antisymm hle2 hvle, intervalIntegral.integral_same]
    · rfl
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    have hlt : u.val < v.val := lt_of_not_ge (fun h => hle ((Q.leBool_iff hvd hud).mpr h))
    simp only [hlt.le, ↓reduceIte]
    simp only [Bool.and_eq_true] at hbr
    obtain ⟨⟨haff, hc_ok⟩, hvu_ok⟩ := hbr
    have hu0 : 0 < u.val := by
      simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at haff
      exact div_pos (by exact_mod_cast haff.1.1.1.1.1.1.1.1.2) (by exact_mod_cast hud)
    have hc0 : 0 < cden.val := by
      simp only [qLogOk, logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hc_ok
      exact div_pos (by exact_mod_cast hc_ok.1.1.1) (by exact_mod_cast hc_ok.1.1.2)
    have hcongr : Set.EqOn (fun t : ℝ => Real.log ((t + 1) ^ kpow / cden.val) / t)
        (fun t => (kpow : ℝ) * (Real.log (1 * t + 1) / t) - Real.log cden.val * (1 / t))
        (Set.uIcc u.val v.val) := by
      intro t ht; rw [Set.uIcc_of_le hlt.le] at ht
      have ht1 : 0 < t + 1 := by linarith [ht.1]
      dsimp only
      rw [Real.log_div (pow_pos ht1 kpow).ne' hc0.ne', Real.log_pow]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint1 : IntervalIntegrable (fun t : ℝ => (kpow : ℝ) * (Real.log (1 * t + 1) / t)) volume u.val v.val := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hlt.le]
      exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.div
          (((contOn_const_mul 1 _).add continuousOn_const).log
            (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < 1 * x + 1 by linarith [hx.1])))
          continuousOn_id (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < x by linarith [hx.1])))
    have hint2 : IntervalIntegrable (fun t : ℝ => Real.log cden.val * (1 / t)) volume u.val v.val := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hlt.le]
      exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const continuousOn_id
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < x by linarith [hx.1])))
    rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_div_t hu0 hlt.le]
    have hlo_int := intLogAffTLo_le haff
    rw [show (⟨1, 1⟩ : Q).val = 1 by simp [Q.val]] at hlo_int
    have hLvu : (logPos (v.num * u.den) (v.den * u.num)).mem (Real.log (v.val / u.val)) := by
      have h := logPos_mem_of_ok hvu_ok
      have heq : ((v.num * u.den : ℤ) : ℝ) / ((v.den * u.num : ℤ) : ℝ) = v.val / u.val := by
        simp only [Q.val, Int.cast_mul, div_eq_mul_inv, mul_inv, inv_inv]; ring
      rwa [heq] at h
    have hprod := Ival.mul_mem (ivLog_mem_of_ok hc_ok) hLvu
    have hk_nn : (0 : ℝ) ≤ (kpow : ℝ) := by positivity
    have hmul_k := mul_le_mul_of_nonneg_left hlo_int hk_nn
    push_cast
    rw [sub_div, mul_div_assoc]
    linarith [hmul_k, hprod.2]

private def termTRatLo (lo hi a b cden dlin : Q) (n : ℕ) : ℤ :=
  let u := Q.max lo a
  let v := Q.min hi b
  if Q.leBool v u then 0
  else (intLogAffTLo ⟨1, 1⟩ ⟨1, 1⟩ u v n).lo -
    (intLogAffTHi ⟨-1, 1⟩ dlin u v n).hi -
    ((ivLog cden).mul (logPos (v.num * u.den) (v.den * u.num))).hi

private def termTRatOk (lo hi a b cden dlin : Q) (n : ℕ) : Bool :=
  let u := Q.max lo a
  let v := Q.min hi b
  decide (0 < lo.den) && decide (0 < hi.den) && decide (0 < a.den) && decide (0 < b.den) &&
  Q.leBool lo hi &&
  if Q.leBool v u then true
  else affTOk ⟨1, 1⟩ ⟨1, 1⟩ u v n && affTOk ⟨-1, 1⟩ dlin u v n &&
    qLogOk cden && logPosOk (v.num * u.den) (v.den * u.num)

private lemma termTRatLo_le {lo hi a b cden dlin : Q} {n : ℕ}
    (hok : termTRatOk lo hi a b cden dlin n = true) :
    (termTRatLo lo hi a b cden dlin n : ℝ) / (FPScale : ℝ) ≤
      ∫ t in lo.val..hi.val,
        indIcc a.val b.val t * (Real.log ((t + 1) / (cden.val * (dlin.val - t))) / t) := by
  simp only [termTRatOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hlod, hhid⟩, had⟩, hbd⟩, hlohi⟩, hbr⟩ := hok
  have hlohiR : lo.val ≤ hi.val := (Q.leBool_iff hlod hhid).mp hlohi
  unfold termTRatLo; dsimp only
  set u := Q.max lo a
  set v := Q.min hi b
  have hud : 0 < u.den := Q.max_den_pos hlod had
  have hvd : 0 < v.den := Q.min_den_pos hhid hbd
  have huv_max : u.val = max lo.val a.val := Q.max_val hlod had
  have huv_min : v.val = min hi.val b.val := Q.min_val hhid hbd
  rw [integral_indIcc_mul_eq hlohiR, ← huv_max, ← huv_min]
  by_cases hle : v.leBool u = true
  · simp only [hle, ↓reduceIte] at hbr ⊢
    have hvle : v.val ≤ u.val := (Q.leBool_iff hvd hud).mp hle
    simp only [Int.cast_zero, zero_div]
    split_ifs with hle2
    · rw [le_antisymm hle2 hvle, intervalIntegral.integral_same]
    · rfl
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    have hlt : u.val < v.val := lt_of_not_ge (fun h => hle ((Q.leBool_iff hvd hud).mpr h))
    simp only [hlt.le, ↓reduceIte]
    simp only [Bool.and_eq_true] at hbr
    obtain ⟨⟨⟨haff1, haff2⟩, hc_ok⟩, hvu_ok⟩ := hbr
    have hu0 : 0 < u.val := by
      simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at haff1
      exact div_pos (by exact_mod_cast haff1.1.1.1.1.1.1.1.1.2) (by exact_mod_cast hud)
    have hc0 : 0 < cden.val := by
      simp only [qLogOk, logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hc_ok
      exact div_pos (by exact_mod_cast hc_ok.1.1.1) (by exact_mod_cast hc_ok.1.1.2)
    have hd_pos : 0 < dlin.val - v.val := by
      simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at haff2
      have hdd : 0 < dlin.den := haff2.1.1.1.1.1.1.1.1.1.2
      have hfbn : 0 < ((Q.mk (-1) 1).mul v |>.add dlin).num := haff2.1.1.1.1.2
      have hfbd : 0 < ((Q.mk (-1) 1).mul v |>.add dlin).den :=
        Q.add_den_pos (Q.mul_den_pos (by decide) hvd) hdd
      have hv_pos : (0 : ℝ) < ((Q.mk (-1) 1).mul v |>.add dlin).val :=
        div_pos (by exact_mod_cast hfbn) (by exact_mod_cast hfbd)
      rw [Q.add_val (Q.mul_den_pos (by decide) hvd) hdd, Q.mul_val,
        show (⟨-1, 1⟩ : Q).val = -1 by simp [Q.val]] at hv_pos
      linarith
    have hcongr : Set.EqOn (fun t : ℝ => Real.log ((t + 1) / (cden.val * (dlin.val - t))) / t)
        (fun t => Real.log (1 * t + 1) / t - Real.log ((-1) * t + dlin.val) / t -
          Real.log cden.val * (1 / t)) (Set.uIcc u.val v.val) := by
      intro t ht; rw [Set.uIcc_of_le hlt.le] at ht
      have ht1 : 0 < t + 1 := by linarith [ht.1]
      have hdt : 0 < dlin.val - t := by linarith [ht.2]
      dsimp only
      rw [Real.log_div ht1.ne' (mul_pos hc0 hdt).ne', Real.log_mul hc0.ne' hdt.ne']
      rw [show (1 : ℝ) * t + 1 = t + 1 by ring, show (-1 : ℝ) * t + dlin.val = dlin.val - t by ring]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint1 : IntervalIntegrable (fun t : ℝ => Real.log (1 * t + 1) / t) volume u.val v.val := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hlt.le]
      exact ContinuousOn.div
        (((contOn_const_mul 1 _).add continuousOn_const).log
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < 1 * x + 1 by linarith [hx.1])))
        continuousOn_id (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < x by linarith [hx.1]))
    have hint2 : IntervalIntegrable (fun t : ℝ => Real.log ((-1) * t + dlin.val) / t) volume u.val v.val := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hlt.le]
      exact ContinuousOn.div
        (((contOn_const_mul (-1) _).add continuousOn_const).log
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (-1) * x + dlin.val by linarith [hx.2])))
        continuousOn_id (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < x by linarith [hx.1]))
    have hint3 : IntervalIntegrable (fun t : ℝ => Real.log cden.val * (1 / t)) volume u.val v.val := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hlt.le]
      exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.div continuousOn_const continuousOn_id
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < x by linarith [hx.1])))
    rw [intervalIntegral.integral_sub (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, integral_one_div_t hu0 hlt.le]
    have h1 := intLogAffTLo_le haff1
    have h2 := intLogAffTHi_ge haff2
    rw [show (⟨1, 1⟩ : Q).val = 1 by simp [Q.val]] at h1
    rw [show (⟨-1, 1⟩ : Q).val = -1 by simp [Q.val]] at h2
    have hLvu : (logPos (v.num * u.den) (v.den * u.num)).mem (Real.log (v.val / u.val)) := by
      have h := logPos_mem_of_ok hvu_ok
      have heq : ((v.num * u.den : ℤ) : ℝ) / ((v.den * u.num : ℤ) : ℝ) = v.val / u.val := by
        simp only [Q.val, Int.cast_mul, div_eq_mul_inv, mul_inv, inv_inv]; ring
      rwa [heq] at h
    have hprod := Ival.mul_mem (ivLog_mem_of_ok hc_ok) hLvu
    push_cast; rw [sub_div, sub_div]
    linarith [h1, h2, hprod.2]

private lemma lwt_logPos_mem {sp u v : Q}
    (hspd : 0 < sp.den) (hud : 0 < u.den) (hvd : 0 < v.den)
    (hok : logPosOk (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den)) = true) :
    (logPos (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den))).mem
      (Real.log (v.val * (sp.val - u.val) / (u.val * (sp.val - v.val)))) := by
  have h := logPos_mem_of_ok hok
  have h1 : (sp.den : ℝ) ≠ 0 := by exact_mod_cast hspd.ne'
  have h2 : (u.den : ℝ) ≠ 0 := by exact_mod_cast hud.ne'
  have h3 : (v.den : ℝ) ≠ 0 := by exact_mod_cast hvd.ne'
  have heq : ((v.num * (sp.num * u.den - u.num * sp.den) : ℤ) : ℝ) /
      ((u.num * (sp.num * v.den - v.num * sp.den) : ℤ) : ℝ) =
      v.val * (sp.val - u.val) / (u.val * (sp.val - v.val)) := by
    simp only [Q.val, Int.cast_mul, Int.cast_sub]; field_simp [h1, h2, h3]
  rwa [heq] at h

private lemma affQuad_basic_pos {sp p q u v : Q} {n : ℕ}
    (hok : affQuadOk sp p q u v n = true) :
    0 < u.val ∧ u.val < v.val ∧ v.val < sp.val ∧
      ∀ x ∈ Set.Icc u.val v.val, 0 < p.val * x + q.val := by
  simp only [affQuadOk, affTOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hud⟩, hvd⟩, hpd⟩, hqd⟩, hun⟩, huv⟩, _⟩, hfun⟩, hfvn⟩, _⟩, _⟩, _⟩, _⟩, hspd⟩, _⟩, hvsp⟩, _⟩, _⟩ := hok
  have hu0 : 0 < u.val := div_pos (by exact_mod_cast hun) (by exact_mod_cast hud)
  have huvR : u.val < v.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast hud) (by exact_mod_cast hvd)]
    exact_mod_cast huv
  have hvspR : v.val < sp.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast hvd) (by exact_mod_cast hspd)]
    exact_mod_cast hvsp
  have hfu0 : 0 < p.val * u.val + q.val := by
    have h : (0 : ℝ) < ((p.mul u).add q).val :=
      div_pos (by exact_mod_cast hfun) (by exact_mod_cast Q.add_den_pos (Q.mul_den_pos hpd hud) hqd)
    rwa [Q.add_val (Q.mul_den_pos hpd hud) hqd, Q.mul_val] at h
  have hfv0 : 0 < p.val * v.val + q.val := by
    have h : (0 : ℝ) < ((p.mul v).add q).val :=
      div_pos (by exact_mod_cast hfvn) (by exact_mod_cast Q.add_den_pos (Q.mul_den_pos hpd hvd) hqd)
    rwa [Q.add_val (Q.mul_den_pos hpd hvd) hqd, Q.mul_val] at h
  refine ⟨hu0, huvR, hvspR, fun x hx => ?_⟩
  rcases le_or_gt 0 p.val with hp | hp <;> nlinarith [hx.1, hx.2]

private lemma intervalIntegrable_log_aff_div_quad {sp p q u v : Q} {n : ℕ}
    (hok : affQuadOk sp p q u v n = true) :
    IntervalIntegrable (fun t => Real.log (p.val * t + q.val) / (t * (1 - t / sp.val)))
      volume u.val v.val := by
  have ⟨hu0, huv, hvsp, haff⟩ := affQuad_basic_pos hok
  have hsp0 : 0 < sp.val := lt_trans (lt_trans hu0 huv) hvsp
  apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
  exact ContinuousOn.div
    (((contOn_const_mul p.val _).add continuousOn_const).log
      (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (haff x hx)))
    (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp.val)))
    (fun x (hx : x ∈ Set.Icc _ _) => mul_ne_zero (ne_of_gt (show 0 < x by linarith [hx.1]))
      (ne_of_gt (sub_pos.mpr ((div_lt_one hsp0).mpr (by linarith [hx.2])))))

private lemma intervalIntegrable_const_div_quad {sp u v : ℝ} (c : ℝ)
    (hu0 : 0 < u) (huv : u ≤ v) (hvsp : v < sp) :
    IntervalIntegrable (fun t => c * (1 / (t * (1 - t / sp)))) volume u v := by
  have hsp0 : 0 < sp := lt_trans (lt_of_lt_of_le hu0 huv) hvsp
  apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv]
  exact ContinuousOn.mul continuousOn_const
    (ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp)))
      (fun x (hx : x ∈ Set.Icc _ _) => mul_ne_zero (ne_of_gt (show 0 < x by linarith [hx.1]))
        (ne_of_gt (sub_pos.mpr ((div_lt_one hsp0).mpr (by linarith [hx.2]))))))

private def termQT6Lo (lo hi a b sp k1 k3 : Q) (n : ℕ) : ℤ :=
  let u := Q.max lo a
  let v := Q.min hi b
  if Q.leBool v u then 0
  else
    let Lwt := logPos (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den))
    let q1 := (k1.mul sp).sub sp
    let q3 := (k3.mul sp).sub sp
    ((ivLog (sp.mul sp)).mul Lwt).lo -
      (intLogAffQuadHi sp k1.neg q1 u v n).hi -
      (intLogAffQuadHi sp k3.neg q3 u v n).hi

private def termQT6Ok (lo hi a b sp k1 k3 : Q) (n : ℕ) : Bool :=
  let u := Q.max lo a
  let v := Q.min hi b
  decide (0 < lo.den) && decide (0 < hi.den) && decide (0 < a.den) && decide (0 < b.den) &&
  decide (0 < sp.den) && decide (0 < sp.num) && decide (0 < k1.den) && decide (0 < k3.den) &&
  Q.leBool lo hi &&
  if Q.leBool v u then true
  else
    let q1 := (k1.mul sp).sub sp
    let q3 := (k3.mul sp).sub sp
    qLogOk (sp.mul sp) &&
    logPosOk (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den)) &&
    affQuadOk sp k1.neg q1 u v n && affQuadOk sp k3.neg q3 u v n

private lemma termQT6Lo_le {lo hi a b sp k1 k3 : Q} {n : ℕ}
    (hok : termQT6Ok lo hi a b sp k1 k3 n = true) :
    (termQT6Lo lo hi a b sp k1 k3 n : ℝ) / (FPScale : ℝ) ≤
      ∫ t in lo.val..hi.val, indIcc a.val b.val t *
        (Real.log (sp.val ^ 2 / ((k1.val * sp.val - sp.val - k1.val * t) *
          (k3.val * sp.val - sp.val - k3.val * t))) / (t * (1 - t / sp.val))) := by
  simp only [termQT6Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlod, hhid⟩, had⟩, hbd⟩, hspd⟩, hspn⟩, hk1d⟩, hk3d⟩, hlohi⟩, hbr⟩ := hok
  have hlohiR : lo.val ≤ hi.val := (Q.leBool_iff hlod hhid).mp hlohi
  unfold termQT6Lo; dsimp only
  set u := Q.max lo a
  set v := Q.min hi b
  have hud : 0 < u.den := Q.max_den_pos hlod had
  have hvd : 0 < v.den := Q.min_den_pos hhid hbd
  have huv_max : u.val = max lo.val a.val := Q.max_val hlod had
  have huv_min : v.val = min hi.val b.val := Q.min_val hhid hbd
  rw [integral_indIcc_mul_eq hlohiR, ← huv_max, ← huv_min]
  by_cases hle : v.leBool u = true
  · simp only [hle, ↓reduceIte] at hbr ⊢
    have hvle : v.val ≤ u.val := (Q.leBool_iff hvd hud).mp hle
    simp only [Int.cast_zero, zero_div]
    split_ifs with hle2
    · rw [le_antisymm hle2 hvle, intervalIntegral.integral_same]
    · rfl
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    have hlt : u.val < v.val := lt_of_not_ge (fun h => hle ((Q.leBool_iff hvd hud).mpr h))
    simp only [hlt.le, ↓reduceIte]
    simp only [Bool.and_eq_true] at hbr
    obtain ⟨⟨⟨hsp2_ok, hlwt_ok⟩, hq1_ok⟩, hq3_ok⟩ := hbr
    have ⟨hu0, _, hvsp, haff1⟩ := affQuad_basic_pos hq1_ok
    have ⟨_, _, _, haff3⟩ := affQuad_basic_pos hq3_ok
    have hsp0 : 0 < sp.val := div_pos (by exact_mod_cast hspn) (by exact_mod_cast hspd)
    set q1 := (k1.mul sp).sub sp
    set q3 := (k3.mul sp).sub sp
    have hq1_val : q1.val = k1.val * sp.val - sp.val := by
      rw [Q.sub_val (Q.mul_den_pos hk1d hspd) hspd, Q.mul_val]
    have hq3_val : q3.val = k3.val * sp.val - sp.val := by
      rw [Q.sub_val (Q.mul_den_pos hk3d hspd) hspd, Q.mul_val]
    have hcongr : Set.EqOn
        (fun t => Real.log (sp.val ^ 2 / ((k1.val * sp.val - sp.val - k1.val * t) *
          (k3.val * sp.val - sp.val - k3.val * t))) / (t * (1 - t / sp.val)))
        (fun t => Real.log (sp.val ^ 2) * (1 / (t * (1 - t / sp.val))) -
          Real.log (k1.neg.val * t + q1.val) / (t * (1 - t / sp.val)) -
          Real.log (k3.neg.val * t + q3.val) / (t * (1 - t / sp.val))) (Set.uIcc u.val v.val) := by
      intro t ht; rw [Set.uIcc_of_le hlt.le] at ht
      have h1 : k1.neg.val * t + q1.val = k1.val * sp.val - sp.val - k1.val * t := by
        rw [Q.neg_val, hq1_val]; ring
      have h3 : k3.neg.val * t + q3.val = k3.val * sp.val - sp.val - k3.val * t := by
        rw [Q.neg_val, hq3_val]; ring
      have hp1 : 0 < k1.val * sp.val - sp.val - k1.val * t := h1 ▸ haff1 t ht
      have hp3 : 0 < k3.val * sp.val - sp.val - k3.val * t := h3 ▸ haff3 t ht
      dsimp only
      rw [Real.log_div (pow_pos hsp0 2).ne' (mul_pos hp1 hp3).ne', Real.log_mul hp1.ne' hp3.ne', h1, h3]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint0 := intervalIntegrable_const_div_quad (Real.log (sp.val ^ 2)) hu0 hlt.le hvsp
    have hint1 := intervalIntegrable_log_aff_div_quad hq1_ok
    have hint3 := intervalIntegrable_log_aff_div_quad hq3_ok
    rw [intervalIntegral.integral_sub (hint0.sub hint1) hint3,
      intervalIntegral.integral_sub hint0 hint1,
      intervalIntegral.integral_const_mul, integral_one_div_quad hu0 hlt.le hvsp]
    have hsp2_mem : (ivLog (sp.mul sp)).mem (Real.log (sp.val ^ 2)) := by
      have h := ivLog_mem_of_ok hsp2_ok; rwa [Q.mul_val, ← sq] at h
    have hprod := Ival.mul_mem hsp2_mem (lwt_logPos_mem hspd hud hvd hlwt_ok)
    have h1 := intLogAffQuadHi_ge hq1_ok
    have h3 := intLogAffQuadHi_ge hq3_ok
    push_cast; rw [sub_div, sub_div]
    linarith [hprod.1, h1, h3]

private def termQT7Lo (lo hi a b sp k1 : Q) (n : ℕ) : ℤ :=
  let u := Q.max lo a
  let v := Q.min hi b
  if Q.leBool v u then 0
  else
    let Lwt := logPos (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den))
    let q1 := (k1.mul sp).sub sp
    ((ivLog sp).mul Lwt).lo +
      (intLogAffQuadLo sp ⟨-1, 1⟩ (sp.sub ⟨1, 1⟩) u v n).lo -
      (intLogAffQuadHi sp k1.neg q1 u v n).hi

private def termQT7Ok (lo hi a b sp k1 : Q) (n : ℕ) : Bool :=
  let u := Q.max lo a
  let v := Q.min hi b
  decide (0 < lo.den) && decide (0 < hi.den) && decide (0 < a.den) && decide (0 < b.den) &&
  decide (0 < sp.den) && decide (0 < sp.num) && decide (0 < k1.den) &&
  Q.leBool lo hi &&
  if Q.leBool v u then true
  else
    let q1 := (k1.mul sp).sub sp
    qLogOk sp &&
    logPosOk (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den)) &&
    affQuadOk sp ⟨-1, 1⟩ (sp.sub ⟨1, 1⟩) u v n && affQuadOk sp k1.neg q1 u v n

private lemma termQT7Lo_le {lo hi a b sp k1 : Q} {n : ℕ}
    (hok : termQT7Ok lo hi a b sp k1 n = true) :
    (termQT7Lo lo hi a b sp k1 n : ℝ) / (FPScale : ℝ) ≤
      ∫ t in lo.val..hi.val, indIcc a.val b.val t *
        (Real.log (sp.val * (sp.val - 1 - t) / (k1.val * sp.val - sp.val - k1.val * t)) /
          (t * (1 - t / sp.val))) := by
  simp only [termQT7Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlod, hhid⟩, had⟩, hbd⟩, hspd⟩, hspn⟩, hk1d⟩, hlohi⟩, hbr⟩ := hok
  have hlohiR : lo.val ≤ hi.val := (Q.leBool_iff hlod hhid).mp hlohi
  unfold termQT7Lo; dsimp only
  set u := Q.max lo a
  set v := Q.min hi b
  have hud : 0 < u.den := Q.max_den_pos hlod had
  have hvd : 0 < v.den := Q.min_den_pos hhid hbd
  have huv_max : u.val = max lo.val a.val := Q.max_val hlod had
  have huv_min : v.val = min hi.val b.val := Q.min_val hhid hbd
  rw [integral_indIcc_mul_eq hlohiR, ← huv_max, ← huv_min]
  by_cases hle : v.leBool u = true
  · simp only [hle, ↓reduceIte] at hbr ⊢
    have hvle : v.val ≤ u.val := (Q.leBool_iff hvd hud).mp hle
    simp only [Int.cast_zero, zero_div]
    split_ifs with hle2
    · rw [le_antisymm hle2 hvle, intervalIntegral.integral_same]
    · rfl
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    have hlt : u.val < v.val := lt_of_not_ge (fun h => hle ((Q.leBool_iff hvd hud).mpr h))
    simp only [hlt.le, ↓reduceIte]
    simp only [Bool.and_eq_true] at hbr
    obtain ⟨⟨⟨hsp_ok, hlwt_ok⟩, hnum_ok⟩, hden_ok⟩ := hbr
    have ⟨hu0, _, hvsp, haff_n⟩ := affQuad_basic_pos hnum_ok
    have ⟨_, _, _, haff_d⟩ := affQuad_basic_pos hden_ok
    have hsp0 : 0 < sp.val := div_pos (by exact_mod_cast hspn) (by exact_mod_cast hspd)
    set q1 := (k1.mul sp).sub sp
    have hq1_val : q1.val = k1.val * sp.val - sp.val := by
      rw [Q.sub_val (Q.mul_den_pos hk1d hspd) hspd, Q.mul_val]
    have hsp1_val : (sp.sub ⟨1, 1⟩).val = sp.val - 1 := by
      rw [Q.sub_val hspd (by decide)]; simp [Q.val]
    have hcongr : Set.EqOn
        (fun t => Real.log (sp.val * (sp.val - 1 - t) / (k1.val * sp.val - sp.val - k1.val * t)) /
          (t * (1 - t / sp.val)))
        (fun t => Real.log sp.val * (1 / (t * (1 - t / sp.val))) +
          Real.log ((⟨-1, 1⟩ : Q).val * t + (sp.sub ⟨1, 1⟩).val) / (t * (1 - t / sp.val)) -
          Real.log (k1.neg.val * t + q1.val) / (t * (1 - t / sp.val))) (Set.uIcc u.val v.val) := by
      intro t ht; rw [Set.uIcc_of_le hlt.le] at ht
      have hn : (⟨-1, 1⟩ : Q).val * t + (sp.sub ⟨1, 1⟩).val = sp.val - 1 - t := by
        rw [hsp1_val]; simp only [Q.val, Int.cast_neg, Int.cast_one, div_one]; ring
      have hd : k1.neg.val * t + q1.val = k1.val * sp.val - sp.val - k1.val * t := by
        rw [Q.neg_val, hq1_val]; ring
      have hpn : 0 < sp.val - 1 - t := hn ▸ haff_n t ht
      have hpd : 0 < k1.val * sp.val - sp.val - k1.val * t := hd ▸ haff_d t ht
      dsimp only
      rw [Real.log_div (mul_pos hsp0 hpn).ne' hpd.ne', Real.log_mul hsp0.ne' hpn.ne', hn, hd]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint0 := intervalIntegrable_const_div_quad (Real.log sp.val) hu0 hlt.le hvsp
    have hint1 := intervalIntegrable_log_aff_div_quad hnum_ok
    have hint2 := intervalIntegrable_log_aff_div_quad hden_ok
    rw [intervalIntegral.integral_sub (hint0.add hint1) hint2,
      intervalIntegral.integral_add hint0 hint1,
      intervalIntegral.integral_const_mul, integral_one_div_quad hu0 hlt.le hvsp]
    have hprod := Ival.mul_mem (ivLog_mem_of_ok hsp_ok) (lwt_logPos_mem hspd hud hvd hlwt_ok)
    have h1 := intLogAffQuadLo_le hnum_ok
    have h2 := intLogAffQuadHi_ge hden_ok
    push_cast; rw [sub_div, add_div]
    linarith [hprod.1, h1, h2]

private def termQT8Lo (lo hi a b sp k2 : Q) (n : ℕ) : ℤ :=
  let u := Q.max lo a
  let v := Q.min hi b
  if Q.leBool v u then 0
  else
    let Lwt := logPos (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den))
    let q2 := (k2.mul sp).sub sp
    ((ivLog sp).mul Lwt).lo - (intLogAffQuadHi sp k2.neg q2 u v n).hi

private def termQT8Ok (lo hi a b sp k2 : Q) (n : ℕ) : Bool :=
  let u := Q.max lo a
  let v := Q.min hi b
  decide (0 < lo.den) && decide (0 < hi.den) && decide (0 < a.den) && decide (0 < b.den) &&
  decide (0 < sp.den) && decide (0 < sp.num) && decide (0 < k2.den) &&
  Q.leBool lo hi &&
  if Q.leBool v u then true
  else
    let q2 := (k2.mul sp).sub sp
    qLogOk sp &&
    logPosOk (v.num * (sp.num * u.den - u.num * sp.den))
      (u.num * (sp.num * v.den - v.num * sp.den)) &&
    affQuadOk sp k2.neg q2 u v n

private lemma termQT8Lo_le {lo hi a b sp k2 : Q} {n : ℕ}
    (hok : termQT8Ok lo hi a b sp k2 n = true) :
    (termQT8Lo lo hi a b sp k2 n : ℝ) / (FPScale : ℝ) ≤
      ∫ t in lo.val..hi.val, indIcc a.val b.val t *
        (Real.log (sp.val / (k2.val * sp.val - sp.val - k2.val * t)) /
          (t * (1 - t / sp.val))) := by
  simp only [termQT8Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlod, hhid⟩, had⟩, hbd⟩, hspd⟩, hspn⟩, hk2d⟩, hlohi⟩, hbr⟩ := hok
  have hlohiR : lo.val ≤ hi.val := (Q.leBool_iff hlod hhid).mp hlohi
  unfold termQT8Lo; dsimp only
  set u := Q.max lo a
  set v := Q.min hi b
  have hud : 0 < u.den := Q.max_den_pos hlod had
  have hvd : 0 < v.den := Q.min_den_pos hhid hbd
  have huv_max : u.val = max lo.val a.val := Q.max_val hlod had
  have huv_min : v.val = min hi.val b.val := Q.min_val hhid hbd
  rw [integral_indIcc_mul_eq hlohiR, ← huv_max, ← huv_min]
  by_cases hle : v.leBool u = true
  · simp only [hle, ↓reduceIte] at hbr ⊢
    have hvle : v.val ≤ u.val := (Q.leBool_iff hvd hud).mp hle
    simp only [Int.cast_zero, zero_div]
    split_ifs with hle2
    · rw [le_antisymm hle2 hvle, intervalIntegral.integral_same]
    · rfl
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    have hlt : u.val < v.val := lt_of_not_ge (fun h => hle ((Q.leBool_iff hvd hud).mpr h))
    simp only [hlt.le, ↓reduceIte]
    simp only [Bool.and_eq_true] at hbr
    obtain ⟨⟨hsp_ok, hlwt_ok⟩, hden_ok⟩ := hbr
    have ⟨hu0, _, hvsp, haff_d⟩ := affQuad_basic_pos hden_ok
    have hsp0 : 0 < sp.val := div_pos (by exact_mod_cast hspn) (by exact_mod_cast hspd)
    set q2 := (k2.mul sp).sub sp
    have hq2_val : q2.val = k2.val * sp.val - sp.val := by
      rw [Q.sub_val (Q.mul_den_pos hk2d hspd) hspd, Q.mul_val]
    have hcongr : Set.EqOn
        (fun t => Real.log (sp.val / (k2.val * sp.val - sp.val - k2.val * t)) /
          (t * (1 - t / sp.val)))
        (fun t => Real.log sp.val * (1 / (t * (1 - t / sp.val))) -
          Real.log (k2.neg.val * t + q2.val) / (t * (1 - t / sp.val))) (Set.uIcc u.val v.val) := by
      intro t ht; rw [Set.uIcc_of_le hlt.le] at ht
      have hd : k2.neg.val * t + q2.val = k2.val * sp.val - sp.val - k2.val * t := by
        rw [Q.neg_val, hq2_val]; ring
      have hpd : 0 < k2.val * sp.val - sp.val - k2.val * t := hd ▸ haff_d t ht
      dsimp only
      rw [Real.log_div hsp0.ne' hpd.ne', hd]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hint0 := intervalIntegrable_const_div_quad (Real.log sp.val) hu0 hlt.le hvsp
    have hint2 := intervalIntegrable_log_aff_div_quad hden_ok
    rw [intervalIntegral.integral_sub hint0 hint2,
      intervalIntegral.integral_const_mul, integral_one_div_quad hu0 hlt.le hvsp]
    have hprod := Ival.mul_mem (ivLog_mem_of_ok hsp_ok) (lwt_logPos_mem hspd hud hvd hlwt_ok)
    have h2 := intLogAffQuadHi_ge hden_ok
    push_cast; rw [sub_div]
    linarith [hprod.1, h2]

private def termQT9Lo (lo hi a b sp : Q) (n : ℕ) : ℤ :=
  let u := Q.max lo a
  let v := Q.min hi b
  if Q.leBool v u then 0
  else (intLogAffQuadLo sp ⟨-1, 1⟩ (sp.sub ⟨1, 1⟩) u v n).lo

private def termQT9Ok (lo hi a b sp : Q) (n : ℕ) : Bool :=
  let u := Q.max lo a
  let v := Q.min hi b
  decide (0 < lo.den) && decide (0 < hi.den) && decide (0 < a.den) && decide (0 < b.den) &&
  decide (0 < sp.den) && Q.leBool lo hi &&
  if Q.leBool v u then true
  else affQuadOk sp ⟨-1, 1⟩ (sp.sub ⟨1, 1⟩) u v n

private lemma termQT9Lo_le {lo hi a b sp : Q} {n : ℕ}
    (hok : termQT9Ok lo hi a b sp n = true) :
    (termQT9Lo lo hi a b sp n : ℝ) / (FPScale : ℝ) ≤
      ∫ t in lo.val..hi.val, indIcc a.val b.val t *
        (Real.log (sp.val - 1 - t) / (t * (1 - t / sp.val))) := by
  simp only [termQT9Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hlod, hhid⟩, had⟩, hbd⟩, hspd⟩, hlohi⟩, hbr⟩ := hok
  have hlohiR : lo.val ≤ hi.val := (Q.leBool_iff hlod hhid).mp hlohi
  unfold termQT9Lo; dsimp only
  set u := Q.max lo a
  set v := Q.min hi b
  have hud : 0 < u.den := Q.max_den_pos hlod had
  have hvd : 0 < v.den := Q.min_den_pos hhid hbd
  have huv_max : u.val = max lo.val a.val := Q.max_val hlod had
  have huv_min : v.val = min hi.val b.val := Q.min_val hhid hbd
  rw [integral_indIcc_mul_eq hlohiR, ← huv_max, ← huv_min]
  by_cases hle : v.leBool u = true
  · simp only [hle, ↓reduceIte] at hbr ⊢
    have hvle : v.val ≤ u.val := (Q.leBool_iff hvd hud).mp hle
    simp only [Int.cast_zero, zero_div]
    split_ifs with hle2
    · rw [le_antisymm hle2 hvle, intervalIntegral.integral_same]
    · rfl
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
    have hlt : u.val < v.val := lt_of_not_ge (fun h => hle ((Q.leBool_iff hvd hud).mpr h))
    simp only [hlt.le, ↓reduceIte]
    have h1 := intLogAffQuadLo_le hbr
    have hsp1_val : (sp.sub ⟨1, 1⟩).val = sp.val - 1 := by
      rw [Q.sub_val hspd (by decide)]; simp [Q.val]
    have heq : (fun t : ℝ => Real.log ((⟨-1, 1⟩ : Q).val * t + (sp.sub ⟨1, 1⟩).val) / (t * (1 - t / sp.val))) =
        (fun t => Real.log (sp.val - 1 - t) / (t * (1 - t / sp.val))) := by
      ext t; rw [hsp1_val]; simp only [Q.val, Int.cast_neg, Int.cast_one, div_one]
      congr 2; ring
    rwa [heq] at h1

private def S_tab : ℕ → ℤ
  | 0 => 208860179
  | 1 => 42440066
  | 2 => 46094665
  | 3 => 49621303
  | 4 => 53017937
  | 5 => 56284531
  | 6 => 59422489
  | 7 => 62434246
  | 8 => 65322949
  | _ => 0

private lemma S_tab_le_S_lo (j : Fin 9) : S_tab j.val ≤ S_lo j.val := by
  fin_cases j <;> decide

private lemma S_tab_le (j : Fin 9) :
    (S_tab j.val : ℝ) / (FPScale : ℝ) ≤ ∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t :=
  (div_le_div_of_nonneg_right (by exact_mod_cast S_tab_le_S_lo j) FPScale_pos.le).trans (S_lo_le j)

private def Xi1CellLo (sN spN : ℤ) (j : ℕ) : ℤ :=
  let lo := sGridQ j
  let hi := sGridQ (j + 1)
  let n := if j = 0 then 2 else 1
  let a2 : Q := ⟨spN - 200, 100⟩
  let a3 : Q := ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩
  let P2 : Q := ⟨(sN - 100) * (spN - 100), 10000⟩
  let c0 := max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo
  let t0 := fdiv (max 0 (S_tab j) * c0) FPScale
  let t1 := termTPowLo lo hi a2 ⟨3, 1⟩ 2 P2 n
  let t2 := termTRatLo lo hi a3 a2 ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ n
  fdiv (t0 + t1 + t2) 2

private def Xi1CellOk (sN spN : ℤ) (j : ℕ) : Bool :=
  let lo := sGridQ j
  let hi := sGridQ (j + 1)
  let n := if j = 0 then 2 else 1
  let a2 : Q := ⟨spN - 200, 100⟩
  let a3 : Q := ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩
  let P2 : Q := ⟨(sN - 100) * (spN - 100), 10000⟩
  decide (100 < sN) && decide (300 ≤ spN) && decide (sN ≤ spN) &&
  decide ((sN - 100) * (spN - 100) ≤ 16 * 10000) &&
  decide (0 < spN * sN - 100 * spN - 100 * sN) &&
  logPosOk (16 * 10000) ((sN - 100) * (spN - 100)) &&
  termTPowOk lo hi a2 ⟨3, 1⟩ P2 n &&
  termTRatOk lo hi a3 a2 ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ n

private lemma Xi1CellLo_le {sN spN : ℤ} {j : Fin 9} (hok : Xi1CellOk sN spN j.val = true) :
    (Xi1CellLo sN spN j.val : ℝ) / (FPScale : ℝ) ≤
      ∫ t in sGrid j.val..sGrid (j.val + 1), Xi1_fn ((sN : ℝ) / 100) ((spN : ℝ) / 100) t := by
  simp only [Xi1CellOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hs1, hsp3⟩, hss'⟩, h16⟩, ha3_p⟩, hc0_ok⟩, ht1_ok⟩, ht2_ok⟩ := hok
  have hs1R : (1 : ℝ) < (sN : ℝ) / 100 := by
    have : (100 : ℝ) < (sN : ℝ) := by exact_mod_cast hs1
    linarith
  have hsp3R : (3 : ℝ) ≤ (spN : ℝ) / 100 := by
    have : (300 : ℝ) ≤ (spN : ℝ) := by exact_mod_cast hsp3
    linarith
  have hs0 : (sN : ℝ) ≠ 0 := by linarith
  have ha2_eq : (⟨spN - 200, 100⟩ : Q).val = (spN : ℝ) / 100 - 2 := by
    simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
  have ha3_eq : (⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ : Q).val =
      (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((sN : ℝ) / 100) - 1 := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hs0]
  have hP2_eq : (⟨(sN - 100) * (spN - 100), 10000⟩ : Q).val =
      ((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1) := by
    simp only [Q.val, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]; ring
  have hs_1_eq : (⟨sN - 100, 100⟩ : Q).val = (sN : ℝ) / 100 - 1 := by
    simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
  have hsp_1_eq : (⟨spN - 100, 100⟩ : Q).val = (spN : ℝ) / 100 - 1 := by
    simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
  have hlo_ge1 : 1 ≤ sGrid j.val := (sGrid_mem_Icc j.val).1
  have hhi_le3 : sGrid (j.val + 1) ≤ 3 := (sGrid_mem_Icc (j.val + 1)).2
  have hle_j := sGrid_le_succ j
  have ha3R : 0 < (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((sN : ℝ) / 100) - 1 := by
    rw [← ha3_eq]; exact div_pos (by exact_mod_cast ha3_p) (by exact_mod_cast (show 0 < 100 * sN by omega))
  have hsub : Set.uIcc (sGrid j.val) (sGrid (j.val + 1)) ⊆ Set.Icc (1 : ℝ) 3 := by
    rw [Set.uIcc_of_le hle_j]; intro t ht; exact ⟨hlo_ge1.trans ht.1, ht.2.trans hhi_le3⟩
  -- Split Xi1_fn integral into its 3 terms
  unfold Xi1_fn
  have hint0 : IntervalIntegrable
      (fun t => sigma0_fn t / (2 * t) * Real.log (16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))))
      volume (sGrid j.val) (sGrid (j.val + 1)) := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.mul
      (ContinuousOn.div (sigma0_fn_continuousOn.mono hsub) (contOn_const_mul 2 _)
        (fun x hx => ne_of_gt (show 0 < 2 * x by have := hsub hx; linarith [this.1])))
      continuousOn_const
  have hint1 : IntervalIntegrable
      (fun t => indIcc ((spN : ℝ) / 100 - 2) 3 t / (2 * t) *
        Real.log ((t + 1) ^ 2 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))))
      volume (sGrid j.val) (sGrid (j.val + 1)) :=
    intervalIntegrable_indIcc_div_mul (contOn_const_mul 2 _)
      (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < 2 * x by linarith [hx.1]))
      ((((contOn_add_const 1 _).pow 2).div_const _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt
          (show 0 < (x + 1) ^ 2 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1)) from
            div_pos (pow_pos (by linarith [hx.1]) 2) (mul_pos (by linarith) (by linarith)))))
  have hint2 : IntervalIntegrable
      (fun t => indIcc ((spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((sN : ℝ) / 100) - 1) ((spN : ℝ) / 100 - 2) t / (2 * t) *
        Real.log ((t + 1) / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1 - t))))
      volume (sGrid j.val) (sGrid (j.val + 1)) :=
    intervalIntegrable_indIcc_div_mul (contOn_const_mul 2 _)
      (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < 2 * x by linarith [hx.1]))
      ((ContinuousOn.div (contOn_add_const 1 _)
          (continuousOn_const.mul (contOn_const_sub ((spN : ℝ) / 100 - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt
            (show 0 < ((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1 - x) from
              mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt
          (show 0 < (x + 1) / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1 - x)) from
            div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
  rw [intervalIntegral.integral_add (hint0.add hint1) hint2,
    intervalIntegral.integral_add hint0 hint1]
  -- Bound each of the 3 integrals (after factoring 1/2 out)
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hb0 : (fdiv (max 0 (S_tab j.val) * max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo) FPScale : ℝ) / (FPScale : ℝ) ≤
      2 * ∫ t in sGrid j.val..sGrid (j.val + 1),
        sigma0_fn t / (2 * t) * Real.log (16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))) := by
    have heq : 2 * ∫ t in sGrid j.val..sGrid (j.val + 1),
        sigma0_fn t / (2 * t) * Real.log (16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))) =
        (∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t) *
          Real.log (16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      congr 1; ext t; ring
    rw [heq]
    have hSj_nn : 0 ≤ ∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t :=
      intervalIntegral.integral_nonneg hle_j (fun t ht =>
        div_nonneg (sigma0_fn_nonneg ⟨hlo_ge1.trans ht.1, ht.2.trans hhi_le3⟩) (by linarith [ht.1]))
    have hSlo_le : ((max 0 (S_tab j.val) : ℤ) : ℝ) / (FPScale : ℝ) ≤
        ∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t :=
      max_zero_div_le hSj_nn (S_tab_le j)
    have hc_mem := logPos_mem_of_ok hc0_ok
    have hc_eq : ((16 * 10000 : ℤ) : ℝ) / (((sN - 100) * (spN - 100) : ℤ) : ℝ) =
        16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1)) := by
      push_cast; field_simp [show (sN : ℝ) - 100 ≠ 0 by linarith, show (spN : ℝ) - 100 ≠ 0 by linarith]; ring
    rw [hc_eq] at hc_mem
    have hc_nn : 0 ≤ Real.log (16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))) := by
      apply Real.log_nonneg ((one_le_div (mul_pos (by linarith) (by linarith))).mpr _)
      have h16R : (((sN - 100) * (spN - 100) : ℤ) : ℝ) ≤ 16 * 10000 := by exact_mod_cast h16
      push_cast at h16R; linarith
    have hc_le : ((max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo : ℤ) : ℝ) / (FPScale : ℝ) ≤
        Real.log (16 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))) :=
      max_zero_div_le hc_nn hc_mem.1
    have hfd := fdiv_le (a := max 0 (S_tab j.val) * max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo) FPScale_int_pos
    calc _ ≤ ((max 0 (S_tab j.val) * max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo : ℤ) : ℝ) / (FPScale : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right hfd hS.le
      _ = (((max 0 (S_tab j.val) : ℤ) : ℝ) / (FPScale : ℝ)) *
          (((max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo : ℤ) : ℝ) / (FPScale : ℝ)) := by push_cast; ring
      _ ≤ _ := mul_le_mul hSlo_le hc_le (div_nonneg (by exact_mod_cast le_max_left _ _) hS.le) hSj_nn
  have hb1 : (termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨spN - 200, 100⟩ ⟨3, 1⟩ 2
        ⟨(sN - 100) * (spN - 100), 10000⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) ≤
      2 * ∫ t in sGrid j.val..sGrid (j.val + 1),
        indIcc ((spN : ℝ) / 100 - 2) 3 t / (2 * t) *
          Real.log ((t + 1) ^ 2 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1))) := by
    have h := termTPowLo_le (kpow := 2) ht1_ok
    rw [sGridQ_val, sGridQ_val, ha2_eq, hP2_eq, show (⟨3, 1⟩ : Q).val = 3 by simp [Q.val]] at h
    rw [← intervalIntegral.integral_const_mul]
    exact h.trans_eq (by congr 1; ext t; ring)
  have hb2 : (termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ ⟨spN - 200, 100⟩
        ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) ≤
      2 * ∫ t in sGrid j.val..sGrid (j.val + 1),
        indIcc ((spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((sN : ℝ) / 100) - 1) ((spN : ℝ) / 100 - 2) t / (2 * t) *
          Real.log ((t + 1) / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1 - t))) := by
    have h := termTRatLo_le ht2_ok
    rw [sGridQ_val, sGridQ_val, ha3_eq, ha2_eq, hs_1_eq, hsp_1_eq] at h
    rw [← intervalIntegral.integral_const_mul]
    exact h.trans_eq (by congr 1; ext t; ring)
  unfold Xi1CellLo; dsimp only
  set num := fdiv (max 0 (S_tab j.val) * max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo) FPScale +
    termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨spN - 200, 100⟩ ⟨3, 1⟩ 2
      ⟨(sN - 100) * (spN - 100), 10000⟩ (if j.val = 0 then 2 else 1) +
    termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ ⟨spN - 200, 100⟩
      ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1)
  have hfd := div_le_div_of_nonneg_right (fdiv_le (a := num) (b := 2) (by decide)) hS.le
  have hfd' : (fdiv num 2 : ℝ) / (FPScale : ℝ) ≤ (num : ℝ) / 2 / (FPScale : ℝ) := by simpa using hfd
  have hsplit : (num : ℝ) / 2 / (FPScale : ℝ) =
      ((fdiv (max 0 (S_tab j.val) * max 0 (logPos (16 * 10000) ((sN - 100) * (spN - 100))).lo) FPScale : ℝ) / (FPScale : ℝ) +
       (termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨spN - 200, 100⟩ ⟨3, 1⟩ 2
         ⟨(sN - 100) * (spN - 100), 10000⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
       (termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
         ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ ⟨spN - 200, 100⟩
         ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ)) / 2 := by
    simp only [num]; push_cast; ring
  linarith [hfd', hsplit, hb0, hb1, hb2]

private def Xi2CellLo (sN spN k1N k2N k3N : ℤ) (j : ℕ) : ℤ :=
  let lo := sGridQ j
  let hi := sGridQ (j + 1)
  let n := if j = 0 then 2 else 1
  let spQ : Q := ⟨spN, 100⟩
  let k1Q : Q := ⟨k1N, 100⟩
  let k2Q : Q := ⟨k2N, 100⟩
  let k3Q : Q := ⟨k3N, 100⟩
  let a1 : Q := ⟨k1N - 200, 100⟩
  let a2 : Q := ⟨spN - 200, 100⟩
  let a3 : Q := ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩
  let a5 : Q := ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩
  let a6 : Q := ⟨spN * k2N - 200 * spN, 100 * k2N⟩
  let a7 : Q := ⟨spN * k1N * k3N - 100 * spN * k3N - 100 * spN * k1N, 100 * k1N * k3N⟩
  let a8 : Q := ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
  let a9 : Q := ⟨k1N * k2N - 100 * k1N - 100 * k2N, 100 * k2N⟩
  let P5n := (sN - 100) * (spN - 100) * (k1N - 100) * (k2N - 100) * (k3N - 100)
  let P5 : Q := ⟨P5n, 10000000000⟩
  let c0 := max 0 (logPos (1024 * 10000000000) P5n).lo
  let t0 := fdiv (max 0 (S_tab j) * c0) FPScale
  let t1 := termTPowLo lo hi a2 ⟨3, 1⟩ 5 P5 n
  let t2 := termTRatLo lo hi a9 a1 ⟨k2N - 100, 100⟩ ⟨k1N - 100, 100⟩ n
  let t3 := termTRatLo lo hi a5 a2 ⟨k3N - 100, 100⟩ ⟨spN - 100, 100⟩ n
  let t4 := termTRatLo lo hi a3 a2 ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ n
  let t5 := termTPowLo lo hi a1 a2 2 ⟨(k1N - 100) * (k2N - 100), 10000⟩ n
  let t6 := termQT6Lo lo hi a7 a5 spQ k1Q k3Q n
  let t7 := termQT7Lo lo hi a5 a8 spQ k1Q n
  let t8 := termQT8Lo lo hi a6 a8 spQ k2Q n
  let t9 := termQT9Lo lo hi a8 a2 spQ n
  fdiv (t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9) 5

private def Xi2CellOk (sN spN k1N k2N k3N : ℤ) (j : ℕ) : Bool :=
  let lo := sGridQ j
  let hi := sGridQ (j + 1)
  let n := if j = 0 then 2 else 1
  let spQ : Q := ⟨spN, 100⟩
  let k1Q : Q := ⟨k1N, 100⟩
  let k2Q : Q := ⟨k2N, 100⟩
  let k3Q : Q := ⟨k3N, 100⟩
  let a1 : Q := ⟨k1N - 200, 100⟩
  let a2 : Q := ⟨spN - 200, 100⟩
  let a3 : Q := ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩
  let a5 : Q := ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩
  let a6 : Q := ⟨spN * k2N - 200 * spN, 100 * k2N⟩
  let a7 : Q := ⟨spN * k1N * k3N - 100 * spN * k3N - 100 * spN * k1N, 100 * k1N * k3N⟩
  let a8 : Q := ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
  let a9 : Q := ⟨k1N * k2N - 100 * k1N - 100 * k2N, 100 * k2N⟩
  let P5n := (sN - 100) * (spN - 100) * (k1N - 100) * (k2N - 100) * (k3N - 100)
  let P5 : Q := ⟨P5n, 10000000000⟩
  decide (100 < sN) && decide (sN ≤ k3N) && decide (k3N < k2N) && decide (k2N < k1N) &&
  decide (k1N < spN) && decide (300 < spN) && decide (P5n ≤ 1024 * 10000000000) &&
  decide (0 < a1.num) && decide (0 < a3.num) && decide (0 < a5.num) &&
  decide (0 < a6.num) && decide (0 < a7.num) && decide (0 < a8.num) && decide (0 < a9.num) &&
  Q.leBool a8 a2 &&
  logPosOk (1024 * 10000000000) P5n &&
  termTPowOk lo hi a2 ⟨3, 1⟩ P5 n &&
  termTRatOk lo hi a9 a1 ⟨k2N - 100, 100⟩ ⟨k1N - 100, 100⟩ n &&
  termTRatOk lo hi a5 a2 ⟨k3N - 100, 100⟩ ⟨spN - 100, 100⟩ n &&
  termTRatOk lo hi a3 a2 ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ n &&
  termTPowOk lo hi a1 a2 ⟨(k1N - 100) * (k2N - 100), 10000⟩ n &&
  termQT6Ok lo hi a7 a5 spQ k1Q k3Q n &&
  termQT7Ok lo hi a5 a8 spQ k1Q n &&
  termQT8Ok lo hi a6 a8 spQ k2Q n &&
  termQT9Ok lo hi a8 a2 spQ n

private lemma Xi2_fn_integral_split {s s' κ₁ κ₂ κ₃ a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hs1 : 1 < s) (hsk3 : s ≤ κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁) (hk1s : κ₁ < s')
    (hs'3 : 3 < s')
    (ha1 : 0 < κ₁ - 2) (ha6 : 0 < s' - 2 * s' / κ₂) (ha7 : 0 < s' - s' / κ₁ - s' / κ₃)
    (ha9 : 0 < κ₁ - κ₁ / κ₂ - 1) (ha3 : 0 < s' - s' / s - 1) (ha5 : 0 < s' - s' / κ₃ - 1)
    (ha8 : 0 < s' - s' / κ₁ - s' / κ₂) (ha8a2 : s' - s' / κ₁ - s' / κ₂ ≤ s' - 2) :
    5 * ∫ t in a..b, Xi2_fn s s' κ₁ κ₂ κ₃ t =
      (∫ t in a..b, sigma0_fn t / t) *
        Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) +
      (∫ t in a..b, indIcc (s' - 2) 3 t *
        (Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) / t)) +
      (∫ t in a..b, indIcc (κ₁ - κ₁ / κ₂ - 1) (κ₁ - 2) t *
        (Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) / t)) +
      (∫ t in a..b, indIcc (s' - s' / κ₃ - 1) (s' - 2) t *
        (Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))) / t)) +
      (∫ t in a..b, indIcc (s' - s' / s - 1) (s' - 2) t *
        (Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) / t)) +
      (∫ t in a..b, indIcc (κ₁ - 2) (s' - 2) t *
        (Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) / t)) +
      (∫ t in a..b, indIcc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1) t *
        (Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) / (t * (1 - t / s')))) +
      (∫ t in a..b, indIcc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂) t *
        (Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) / (t * (1 - t / s')))) +
      (∫ t in a..b, indIcc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂) t *
        (Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) / (t * (1 - t / s')))) +
      (∫ t in a..b, indIcc (s' - s' / κ₁ - s' / κ₂) (s' - 2) t *
        (Real.log (s' - 1 - t) / (t * (1 - t / s')))) := by
  have hs0 : 0 < s := by linarith
  have hk30 : 0 < κ₃ := by linarith
  have hk20 : 0 < κ₂ := by linarith
  have hk10 : 0 < κ₁ := by linarith
  have hsp0 : 0 < s' := by linarith
  have hsub : Set.uIcc a b ⊆ Set.Icc (1 : ℝ) 3 := by
    rw [Set.uIcc_of_le hab]; intro t ht; exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hdt : ∀ {α β : ℝ}, 0 < α → ContinuousOn (fun t : ℝ => t) (Set.Icc α β) ∧
      ∀ x ∈ Set.Icc α β, x ≠ 0 := fun hα => ⟨continuousOn_id, fun x hx => ne_of_gt (by linarith [hx.1])⟩
  have hdq : ∀ {α β : ℝ}, 0 < α → β < s' →
      ContinuousOn (fun t : ℝ => t * (1 - t / s')) (Set.Icc α β) ∧
      ∀ x ∈ Set.Icc α β, x * (1 - x / s') ≠ 0 := fun hα hβ =>
    ⟨continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const s')),
      fun x hx => mul_ne_zero (ne_of_gt (by linarith [hx.1]))
        (ne_of_gt (sub_pos.mpr ((div_lt_one hsp0).mpr (by linarith [hx.2]))))⟩
  have h0 : IntervalIntegrable
      (fun t => sigma0_fn t / t * Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1)))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.mul
      (ContinuousOn.div (sigma0_fn_continuousOn.mono hsub) continuousOn_id
        (fun x hx => ne_of_gt (show 0 < x by have := hsub hx; linarith [this.1])))
      continuousOn_const
  have h1 : IntervalIntegrable
      (fun t => indIcc (s' - 2) 3 t * (Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) / t)) volume a b := by
    have hP : 0 < (s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1) := by
      have : 0 < s - 1 := by linarith
      have : 0 < s' - 1 := by linarith
      have : 0 < κ₁ - 1 := by linarith
      have : 0 < κ₂ - 1 := by linarith
      have : 0 < κ₃ - 1 := by linarith
      positivity
    exact intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((((contOn_add_const 1 _).pow 5).div_const _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt
          (show 0 < (x + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1)) from
            div_pos (pow_pos (by linarith [hx.1]) 5) hP)))
      (hdt (by linarith)).1 (hdt (by linarith)).2)
  have h2 : IntervalIntegrable
      (fun t => indIcc (κ₁ - κ₁ / κ₂ - 1) (κ₁ - 2) t * (Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) / t)) volume a b :=
    intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((ContinuousOn.div (contOn_add_const 1 _) (continuousOn_const.mul (contOn_const_sub (κ₁ - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (κ₂ - 1) * (κ₁ - 1 - x) from mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((κ₂ - 1) * (κ₁ - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
      (hdt ha9).1 (hdt ha9).2)
  have h3 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₃ - 1) (s' - 2) t * (Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))) / t)) volume a b :=
    intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((ContinuousOn.div (contOn_add_const 1 _) (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (κ₃ - 1) * (s' - 1 - x) from mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((κ₃ - 1) * (s' - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
      (hdt ha5).1 (hdt ha5).2)
  have h4 : IntervalIntegrable
      (fun t => indIcc (s' - s' / s - 1) (s' - 2) t * (Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) / t)) volume a b :=
    intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((ContinuousOn.div (contOn_add_const 1 _) (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (s - 1) * (s' - 1 - x) from mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((s - 1) * (s' - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
      (hdt ha3).1 (hdt ha3).2)
  have h5 : IntervalIntegrable
      (fun t => indIcc (κ₁ - 2) (s' - 2) t * (Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) / t)) volume a b :=
    intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((((contOn_add_const 1 _).pow 2).div_const _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1)) from
          div_pos (pow_pos (by linarith [hx.1]) 2) (mul_pos (by linarith) (by linarith)))))
      (hdt ha1).1 (hdt ha1).2)
  have h6 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1) t *
        (Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) / (t * (1 - t / s')))) volume a b := by
    have hd_pos : ∀ x ∈ Set.Icc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1),
        0 < (κ₁ * s' - s' - κ₁ * x) * (κ₃ * s' - s' - κ₃ * x) := by
      intro x hx
      have hd3 : 0 < κ₃ * s' - s' - κ₃ * x := by
        have hid : κ₃ * s' - s' - κ₃ * x = κ₃ * ((s' - s' / κ₃ - 1) - x) + κ₃ := by
          field_simp [hk30.ne']; ring
        have hpos : 0 ≤ κ₃ * ((s' - s' / κ₃ - 1) - x) := mul_nonneg hk30.le (by linarith [hx.2])
        linarith
      have hx_lt : x < s' := by have : 0 < s' / κ₃ := div_pos hsp0 hk30; linarith [hx.2]
      have hd1 : 0 < κ₁ * s' - s' - κ₁ * x := by
        have hsub : (κ₁ * s' - s' - κ₁ * x) - (κ₃ * s' - s' - κ₃ * x) = (κ₁ - κ₃) * (s' - x) := by ring
        have hpos : 0 ≤ (κ₁ - κ₃) * (s' - x) := mul_nonneg (by linarith) (by linarith)
        linarith
      exact mul_pos hd1 hd3
    have hβ : s' - s' / κ₃ - 1 < s' := by have : 0 < s' / κ₃ := div_pos hsp0 hk30; linarith
    exact intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((ContinuousOn.div continuousOn_const
          ((contOn_lin_sub (κ₁ * s' - s') κ₁ _).mul (contOn_lin_sub (κ₃ * s' - s') κ₃ _))
          (fun x hx => ne_of_gt (hd_pos x hx))).log
        (fun x hx => ne_of_gt (show 0 < s' ^ 2 / ((κ₁ * s' - s' - κ₁ * x) * (κ₃ * s' - s' - κ₃ * x)) from
          div_pos (pow_pos hsp0 2) (hd_pos x hx))))
      (hdq ha7 hβ).1 (hdq ha7 hβ).2)
  have h7 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂) t *
        (Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) / (t * (1 - t / s')))) volume a b := by
    have hd1 : ∀ x ∈ Set.Icc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂), 0 < κ₁ * s' - s' - κ₁ * x := by
      intro x hx
      have hid : κ₁ * s' - s' - κ₁ * x = κ₁ * ((s' - s' / κ₁ - s' / κ₂) - x) + κ₁ * s' / κ₂ := by
        field_simp [hk10.ne', hk20.ne']; ring
      have h1 : 0 ≤ κ₁ * ((s' - s' / κ₁ - s' / κ₂) - x) := mul_nonneg hk10.le (by linarith [hx.2])
      have hpos : 0 < κ₁ * s' / κ₂ := div_pos (mul_pos hk10 hsp0) hk20
      linarith
    exact intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((ContinuousOn.div (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (contOn_lin_sub (κ₁ * s' - s') κ₁ _) (fun x hx => ne_of_gt (hd1 x hx))).log
        (fun x hx => ne_of_gt (show 0 < s' * (s' - 1 - x) / (κ₁ * s' - s' - κ₁ * x) from
          div_pos (mul_pos hsp0 (by linarith [hx.2])) (hd1 x hx))))
      (hdq ha5 (by linarith)).1 (hdq ha5 (by linarith)).2)
  have h8 : IntervalIntegrable
      (fun t => indIcc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂) t *
        (Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) / (t * (1 - t / s')))) volume a b := by
    have hd2 : ∀ x ∈ Set.Icc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂), 0 < κ₂ * s' - s' - κ₂ * x := by
      intro x hx
      have hid : κ₂ * s' - s' - κ₂ * x = κ₂ * ((s' - s' / κ₁ - s' / κ₂) - x) + κ₂ * s' / κ₁ := by
        field_simp [hk10.ne', hk20.ne']; ring
      have h1 : 0 ≤ κ₂ * ((s' - s' / κ₁ - s' / κ₂) - x) := mul_nonneg hk20.le (by linarith [hx.2])
      have hpos : 0 < κ₂ * s' / κ₁ := div_pos (mul_pos hk20 hsp0) hk10
      linarith
    exact intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((ContinuousOn.div continuousOn_const (contOn_lin_sub (κ₂ * s' - s') κ₂ _)
          (fun x hx => ne_of_gt (hd2 x hx))).log
        (fun x hx => ne_of_gt (show 0 < s' / (κ₂ * s' - s' - κ₂ * x) from div_pos hsp0 (hd2 x hx))))
      (hdq ha6 (by linarith)).1 (hdq ha6 (by linarith)).2)
  have h9 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₁ - s' / κ₂) (s' - 2) t *
        (Real.log (s' - 1 - t) / (t * (1 - t / s')))) volume a b :=
    intervalIntegrable_indIcc_mul (ContinuousOn.div
      ((contOn_const_sub (s' - 1) _).log (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < s' - 1 - x by linarith [hx.2])))
      (hdq ha8 (by linarith)).1 (hdq ha8 (by linarith)).2)
  rw [← intervalIntegral.integral_const_mul]
  have hfun : (fun t => 5 * Xi2_fn s s' κ₁ κ₂ κ₃ t) = fun t =>
      sigma0_fn t / t * Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) +
      indIcc (s' - 2) 3 t * (Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) / t) +
      indIcc (κ₁ - κ₁ / κ₂ - 1) (κ₁ - 2) t * (Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) / t) +
      indIcc (s' - s' / κ₃ - 1) (s' - 2) t * (Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))) / t) +
      indIcc (s' - s' / s - 1) (s' - 2) t * (Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) / t) +
      indIcc (κ₁ - 2) (s' - 2) t * (Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) / t) +
      indIcc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1) t *
        (Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) / (t * (1 - t / s'))) +
      indIcc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂) t *
        (Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) / (t * (1 - t / s'))) +
      indIcc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂) t *
        (Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) / (t * (1 - t / s'))) +
      indIcc (s' - s' / κ₁ - s' / κ₂) (s' - 2) t * (Real.log (s' - 1 - t) / (t * (1 - t / s'))) := by
    ext t; unfold Xi2_fn; dsimp only; simp only [mul_assoc (5 : ℝ), div_mul_eq_div_div]; ring
  rw [hfun,
    intervalIntegral.integral_add ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8) h9,
    intervalIntegral.integral_add (((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7) h8,
    intervalIntegral.integral_add ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6) h7,
    intervalIntegral.integral_add (((((h0.add h1).add h2).add h3).add h4).add h5) h6,
    intervalIntegral.integral_add ((((h0.add h1).add h2).add h3).add h4) h5,
    intervalIntegral.integral_add (((h0.add h1).add h2).add h3) h4,
    intervalIntegral.integral_add ((h0.add h1).add h2) h3,
    intervalIntegral.integral_add (h0.add h1) h2,
    intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_mul_const]

private lemma Xi2CellLo_le {sN spN k1N k2N k3N : ℤ} {j : Fin 9}
    (hok : Xi2CellOk sN spN k1N k2N k3N j.val = true) :
    (Xi2CellLo sN spN k1N k2N k3N j.val : ℝ) / (FPScale : ℝ) ≤
      ∫ t in sGrid j.val..sGrid (j.val + 1),
        Xi2_fn ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
          ((k2N : ℝ) / 100) ((k3N : ℝ) / 100) t := by
  simp only [Xi2CellOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hsk3⟩, hk32⟩, hk21⟩, hk1s⟩, hsp3⟩, h1024⟩,
    ha1p⟩, ha3p⟩, ha5p⟩, ha6p⟩, ha7p⟩, ha8p⟩, ha9p⟩, ha8a2⟩, hc0_ok⟩,
    ht1_ok⟩, ht2_ok⟩, ht3_ok⟩, ht4_ok⟩, ht5_ok⟩, ht6_ok⟩, ht7_ok⟩, ht8_ok⟩, ht9_ok⟩ := hok
  have hs1R : (1 : ℝ) < (sN : ℝ) / 100 := by
    have : (100 : ℝ) < (sN : ℝ) := by exact_mod_cast hs1
    linarith
  have hsk3R : (sN : ℝ) / 100 ≤ (k3N : ℝ) / 100 := by
    have : (sN : ℝ) ≤ (k3N : ℝ) := by exact_mod_cast hsk3
    linarith
  have hk32R : (k3N : ℝ) / 100 < (k2N : ℝ) / 100 := by
    have : (k3N : ℝ) < (k2N : ℝ) := by exact_mod_cast hk32
    linarith
  have hk21R : (k2N : ℝ) / 100 < (k1N : ℝ) / 100 := by
    have : (k2N : ℝ) < (k1N : ℝ) := by exact_mod_cast hk21
    linarith
  have hk1sR : (k1N : ℝ) / 100 < (spN : ℝ) / 100 := by
    have : (k1N : ℝ) < (spN : ℝ) := by exact_mod_cast hk1s
    linarith
  have hsp3R : (3 : ℝ) < (spN : ℝ) / 100 := by
    have : (300 : ℝ) < (spN : ℝ) := by exact_mod_cast hsp3
    linarith
  have hs0 : (sN : ℝ) ≠ 0 := by linarith
  have hk30 : (k3N : ℝ) ≠ 0 := by linarith
  have hk20 : (k2N : ℝ) ≠ 0 := by linarith
  have hk10 : (k1N : ℝ) ≠ 0 := by linarith
  have ha1_eq : (⟨k1N - 200, 100⟩ : Q).val = (k1N : ℝ) / 100 - 2 := by
    simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
  have ha2_eq : (⟨spN - 200, 100⟩ : Q).val = (spN : ℝ) / 100 - 2 := by
    simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
  have ha3_eq : (⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ : Q).val =
      (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((sN : ℝ) / 100) - 1 := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hs0]
  have ha5_eq : (⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩ : Q).val =
      (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((k3N : ℝ) / 100) - 1 := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hk30]
  have ha6_eq : (⟨spN * k2N - 200 * spN, 100 * k2N⟩ : Q).val =
      (spN : ℝ) / 100 - 2 * ((spN : ℝ) / 100) / ((k2N : ℝ) / 100) := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hk20]; ring
  have ha7_eq : (⟨spN * k1N * k3N - 100 * spN * k3N - 100 * spN * k1N, 100 * k1N * k3N⟩ : Q).val =
      (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((k1N : ℝ) / 100) - ((spN : ℝ) / 100) / ((k3N : ℝ) / 100) := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hk10, hk30]
  have ha8_eq : (⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩ : Q).val =
      (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((k1N : ℝ) / 100) - ((spN : ℝ) / 100) / ((k2N : ℝ) / 100) := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hk10, hk20]
  have ha9_eq : (⟨k1N * k2N - 100 * k1N - 100 * k2N, 100 * k2N⟩ : Q).val =
      (k1N : ℝ) / 100 - ((k1N : ℝ) / 100) / ((k2N : ℝ) / 100) - 1 := by
    simp only [Q.val, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; field_simp [hk20]
  have hP5_eq : (⟨(sN - 100) * (spN - 100) * (k1N - 100) * (k2N - 100) * (k3N - 100), 10000000000⟩ : Q).val =
      ((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1) * ((k1N : ℝ) / 100 - 1) *
        ((k2N : ℝ) / 100 - 1) * ((k3N : ℝ) / 100 - 1) := by
    simp only [Q.val, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]; ring
  have hP12_eq : (⟨(k1N - 100) * (k2N - 100), 10000⟩ : Q).val =
      ((k1N : ℝ) / 100 - 1) * ((k2N : ℝ) / 100 - 1) := by
    simp only [Q.val, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]; ring
  have hsub1 : ∀ xN : ℤ, (⟨xN - 100, 100⟩ : Q).val = (xN : ℝ) / 100 - 1 := fun xN => by
    simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
  have hcent : ∀ xN : ℤ, (⟨xN, 100⟩ : Q).val = (xN : ℝ) / 100 := fun _ => rfl
  have ha8a2R : (spN : ℝ) / 100 - ((spN : ℝ) / 100) / ((k1N : ℝ) / 100) - ((spN : ℝ) / 100) / ((k2N : ℝ) / 100) ≤
      (spN : ℝ) / 100 - 2 := by
    rw [← ha8_eq, ← ha2_eq]
    exact (Q.leBool_iff (by exact_mod_cast (show 0 < 100 * k1N * k2N by nlinarith)) (show (0 : ℤ) < 100 by decide)).mp ha8a2
  have hsplit := Xi2_fn_integral_split (sGrid_mem_Icc j.val).1 (sGrid_le_succ j) (sGrid_mem_Icc (j.val + 1)).2
    hs1R hsk3R hk32R hk21R hk1sR hsp3R
    (by rw [← ha1_eq]; exact div_pos (by exact_mod_cast ha1p) (by norm_num))
    (by rw [← ha6_eq]; exact div_pos (by exact_mod_cast ha6p) (by exact_mod_cast (show 0 < 100 * k2N by omega)))
    (by rw [← ha7_eq]; exact div_pos (by exact_mod_cast ha7p) (by exact_mod_cast (show 0 < 100 * k1N * k3N by nlinarith)))
    (by rw [← ha9_eq]; exact div_pos (by exact_mod_cast ha9p) (by exact_mod_cast (show 0 < 100 * k2N by omega)))
    (by rw [← ha3_eq]; exact div_pos (by exact_mod_cast ha3p) (by exact_mod_cast (show 0 < 100 * sN by omega)))
    (by rw [← ha5_eq]; exact div_pos (by exact_mod_cast ha5p) (by exact_mod_cast (show 0 < 100 * k3N by omega)))
    (by rw [← ha8_eq]; exact div_pos (by exact_mod_cast ha8p) (by exact_mod_cast (show 0 < 100 * k1N * k2N by nlinarith)))
    ha8a2R
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  set P5n := (sN - 100) * (spN - 100) * (k1N - 100) * (k2N - 100) * (k3N - 100)
  have hb0 : (fdiv (max 0 (S_tab j.val) * max 0 (logPos (1024 * 10000000000) P5n).lo) FPScale : ℝ) / (FPScale : ℝ) ≤
      (∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t) *
        Real.log (1024 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1) * ((k1N : ℝ) / 100 - 1) *
          ((k2N : ℝ) / 100 - 1) * ((k3N : ℝ) / 100 - 1))) := by
    have hSj_nn : 0 ≤ ∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t :=
      intervalIntegral.integral_nonneg (sGrid_le_succ j) (fun t ht =>
        div_nonneg (sigma0_fn_nonneg ⟨(sGrid_mem_Icc j.val).1.trans ht.1, ht.2.trans (sGrid_mem_Icc (j.val + 1)).2⟩)
          (by linarith [ht.1, (sGrid_mem_Icc j.val).1]))
    have hSlo_le : ((max 0 (S_tab j.val) : ℤ) : ℝ) / (FPScale : ℝ) ≤
        ∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t :=
      max_zero_div_le hSj_nn (S_tab_le j)
    have hc_mem := logPos_mem_of_ok hc0_ok
    have hc_eq : ((1024 * 10000000000 : ℤ) : ℝ) / (P5n : ℝ) =
        1024 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1) * ((k1N : ℝ) / 100 - 1) *
          ((k2N : ℝ) / 100 - 1) * ((k3N : ℝ) / 100 - 1)) := by
      simp only [P5n]; push_cast
      have hne : ((sN : ℝ) - 100) * ((spN : ℝ) - 100) * ((k1N : ℝ) - 100) *
          ((k2N : ℝ) - 100) * ((k3N : ℝ) - 100) ≠ 0 := by
        have : (0 : ℝ) < (sN : ℝ) - 100 := by linarith
        have : (0 : ℝ) < (spN : ℝ) - 100 := by linarith
        have : (0 : ℝ) < (k1N : ℝ) - 100 := by linarith
        have : (0 : ℝ) < (k2N : ℝ) - 100 := by linarith
        have : (0 : ℝ) < (k3N : ℝ) - 100 := by linarith
        positivity
      field_simp [hne]; ring
    rw [hc_eq] at hc_mem
    have hc_nn : 0 ≤ Real.log (1024 / (((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1) * ((k1N : ℝ) / 100 - 1) *
        ((k2N : ℝ) / 100 - 1) * ((k3N : ℝ) / 100 - 1))) := by
      have hP5p : 0 < ((sN : ℝ) / 100 - 1) * ((spN : ℝ) / 100 - 1) * ((k1N : ℝ) / 100 - 1) *
          ((k2N : ℝ) / 100 - 1) * ((k3N : ℝ) / 100 - 1) := by
        have : (0 : ℝ) < (sN : ℝ) / 100 - 1 := by linarith
        have : (0 : ℝ) < (spN : ℝ) / 100 - 1 := by linarith
        have : (0 : ℝ) < (k1N : ℝ) / 100 - 1 := by linarith
        have : (0 : ℝ) < (k2N : ℝ) / 100 - 1 := by linarith
        have : (0 : ℝ) < (k3N : ℝ) / 100 - 1 := by linarith
        positivity
      apply Real.log_nonneg ((one_le_div hP5p).mpr _)
      have hR : (P5n : ℝ) ≤ 1024 * 10000000000 := by exact_mod_cast h1024
      simp only [P5n] at hR; push_cast at hR; linarith
    have hc_le : ((max 0 (logPos (1024 * 10000000000) P5n).lo : ℤ) : ℝ) / (FPScale : ℝ) ≤ _ :=
      max_zero_div_le hc_nn hc_mem.1
    have hfd := fdiv_le (a := max 0 (S_tab j.val) * max 0 (logPos (1024 * 10000000000) P5n).lo) FPScale_int_pos
    calc _ ≤ ((max 0 (S_tab j.val) * max 0 (logPos (1024 * 10000000000) P5n).lo : ℤ) : ℝ) / (FPScale : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right hfd hS.le
      _ = (((max 0 (S_tab j.val) : ℤ) : ℝ) / (FPScale : ℝ)) *
          (((max 0 (logPos (1024 * 10000000000) P5n).lo : ℤ) : ℝ) / (FPScale : ℝ)) := by push_cast; ring
      _ ≤ _ := mul_le_mul hSlo_le hc_le (div_nonneg (by exact_mod_cast le_max_left _ _) hS.le) hSj_nn
  have hb1 := termTPowLo_le (kpow := 5) ht1_ok
  rw [sGridQ_val, sGridQ_val, ha2_eq, hP5_eq, show (⟨3, 1⟩ : Q).val = 3 by simp [Q.val]] at hb1
  have hb2 := termTRatLo_le ht2_ok
  rw [sGridQ_val, sGridQ_val, ha9_eq, ha1_eq, hsub1, hsub1] at hb2
  have hb3 := termTRatLo_le ht3_ok
  rw [sGridQ_val, sGridQ_val, ha5_eq, ha2_eq, hsub1, hsub1] at hb3
  have hb4 := termTRatLo_le ht4_ok
  rw [sGridQ_val, sGridQ_val, ha3_eq, ha2_eq, hsub1, hsub1] at hb4
  have hb5 := termTPowLo_le (kpow := 2) ht5_ok
  rw [sGridQ_val, sGridQ_val, ha1_eq, ha2_eq, hP12_eq] at hb5
  have hb6 := termQT6Lo_le ht6_ok
  rw [sGridQ_val, sGridQ_val, ha7_eq, ha5_eq, hcent, hcent, hcent] at hb6
  have hb7 := termQT7Lo_le ht7_ok
  rw [sGridQ_val, sGridQ_val, ha5_eq, ha8_eq, hcent, hcent] at hb7
  have hb8 := termQT8Lo_le ht8_ok
  rw [sGridQ_val, sGridQ_val, ha6_eq, ha8_eq, hcent, hcent] at hb8
  have hb9 := termQT9Lo_le ht9_ok
  rw [sGridQ_val, sGridQ_val, ha8_eq, ha2_eq, hcent] at hb9
  unfold Xi2CellLo; dsimp only
  set num := fdiv (max 0 (S_tab j.val) * max 0 (logPos (1024 * 10000000000) P5n).lo) FPScale +
    termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨spN - 200, 100⟩ ⟨3, 1⟩ 5
      ⟨P5n, 10000000000⟩ (if j.val = 0 then 2 else 1) +
    termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨k1N * k2N - 100 * k1N - 100 * k2N, 100 * k2N⟩ ⟨k1N - 200, 100⟩
      ⟨k2N - 100, 100⟩ ⟨k1N - 100, 100⟩ (if j.val = 0 then 2 else 1) +
    termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩ ⟨spN - 200, 100⟩
      ⟨k3N - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1) +
    termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ ⟨spN - 200, 100⟩
      ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1) +
    termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨k1N - 200, 100⟩ ⟨spN - 200, 100⟩ 2
      ⟨(k1N - 100) * (k2N - 100), 10000⟩ (if j.val = 0 then 2 else 1) +
    termQT6Lo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * k1N * k3N - 100 * spN * k3N - 100 * spN * k1N, 100 * k1N * k3N⟩
      ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩
      ⟨spN, 100⟩ ⟨k1N, 100⟩ ⟨k3N, 100⟩ (if j.val = 0 then 2 else 1) +
    termQT7Lo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩
      ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
      ⟨spN, 100⟩ ⟨k1N, 100⟩ (if j.val = 0 then 2 else 1) +
    termQT8Lo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * k2N - 200 * spN, 100 * k2N⟩
      ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
      ⟨spN, 100⟩ ⟨k2N, 100⟩ (if j.val = 0 then 2 else 1) +
    termQT9Lo (sGridQ j.val) (sGridQ (j.val + 1))
      ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
      ⟨spN - 200, 100⟩ ⟨spN, 100⟩ (if j.val = 0 then 2 else 1)
  have hfd := div_le_div_of_nonneg_right (fdiv_le (a := num) (b := 5) (by decide)) hS.le
  have hfd' : (fdiv num 5 : ℝ) / (FPScale : ℝ) ≤ (num : ℝ) / 5 / (FPScale : ℝ) := by simpa using hfd
  have hnum_div : (num : ℝ) / (FPScale : ℝ) =
      (fdiv (max 0 (S_tab j.val) * max 0 (logPos (1024 * 10000000000) P5n).lo) FPScale : ℝ) / (FPScale : ℝ) +
      (termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨spN - 200, 100⟩ ⟨3, 1⟩ 5
        ⟨P5n, 10000000000⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨k1N * k2N - 100 * k1N - 100 * k2N, 100 * k2N⟩ ⟨k1N - 200, 100⟩
        ⟨k2N - 100, 100⟩ ⟨k1N - 100, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩ ⟨spN - 200, 100⟩
        ⟨k3N - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termTRatLo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * sN - 100 * spN - 100 * sN, 100 * sN⟩ ⟨spN - 200, 100⟩
        ⟨sN - 100, 100⟩ ⟨spN - 100, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termTPowLo (sGridQ j.val) (sGridQ (j.val + 1)) ⟨k1N - 200, 100⟩ ⟨spN - 200, 100⟩ 2
        ⟨(k1N - 100) * (k2N - 100), 10000⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termQT6Lo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * k1N * k3N - 100 * spN * k3N - 100 * spN * k1N, 100 * k1N * k3N⟩
        ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩
        ⟨spN, 100⟩ ⟨k1N, 100⟩ ⟨k3N, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termQT7Lo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * k3N - 100 * spN - 100 * k3N, 100 * k3N⟩
        ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
        ⟨spN, 100⟩ ⟨k1N, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termQT8Lo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * k2N - 200 * spN, 100 * k2N⟩
        ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
        ⟨spN, 100⟩ ⟨k2N, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) +
      (termQT9Lo (sGridQ j.val) (sGridQ (j.val + 1))
        ⟨spN * k1N * k2N - 100 * spN * k2N - 100 * spN * k1N, 100 * k1N * k2N⟩
        ⟨spN - 200, 100⟩ ⟨spN, 100⟩ (if j.val = 0 then 2 else 1) : ℝ) / (FPScale : ℝ) := by
    simp only [num]; push_cast; ring
  have hnum_le : (num : ℝ) / (FPScale : ℝ) ≤
      5 * ∫ t in sGrid j.val..sGrid (j.val + 1),
        Xi2_fn ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
          ((k2N : ℝ) / 100) ((k3N : ℝ) / 100) t := by
    rw [hsplit, hnum_div]
    linarith [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  linarith [hfd', show (num : ℝ) / 5 / (FPScale : ℝ) = ((num : ℝ) / (FPScale : ℝ)) / 5 by ring, hnum_le]

private def A_lo (i j : ℕ) : ℤ :=
  match i with
  | 0 => Xi2CellLo 220 454 353 290 244 j
  | 1 => Xi2CellLo 230 450 354 288 243 j
  | 2 => Xi2CellLo 240 446 357 287 240 j
  | 3 => Xi2CellLo 250 412 356 291 250 j
  | 4 => Xi1CellLo 260 358 j
  | 5 => Xi1CellLo 270 347 j
  | 6 => Xi1CellLo 280 334 j
  | 7 => Xi1CellLo 290 319 j
  | _ => Xi1CellLo 300 300 j

private def rowCellOk (i j : ℕ) : Bool :=
  match i with
  | 0 => Xi2CellOk 220 454 353 290 244 j
  | 1 => Xi2CellOk 230 450 354 288 243 j
  | 2 => Xi2CellOk 240 446 357 287 240 j
  | 3 => Xi2CellOk 250 412 356 291 250 j
  | 4 => Xi1CellOk 260 358 j
  | 5 => Xi1CellOk 270 347 j
  | 6 => Xi1CellOk 280 334 j
  | 7 => Xi1CellOk 290 319 j
  | _ => Xi1CellOk 300 300 j

private lemma allCellsOk_true : allN (fun i => allN (fun j => rowCellOk i j) 9) 9 = true := by
  decide

private lemma A_lo_le (i j : Fin 9) :
    (A_lo i.val j.val : ℝ) / (FPScale : ℝ) ≤
      ∫ t in sGrid j.val..sGrid (j.val + 1), XiRow i t := by
  have hok : rowCellOk i.val j.val = true :=
    allN_iff.mp (allN_iff.mp allCellsOk_true i.val i.isLt) j.val j.isLt
  fin_cases i
  · simpa [A_lo, XiRow, show (220 : ℝ) / 100 = 22 / 10 by norm_num] using
      Xi2CellLo_le (sN := 220) (spN := 454) (k1N := 353) (k2N := 290) (k3N := 244) (j := j) hok
  · simpa [A_lo, XiRow, show (230 : ℝ) / 100 = 23 / 10 by norm_num] using
      Xi2CellLo_le (sN := 230) (spN := 450) (k1N := 354) (k2N := 288) (k3N := 243) (j := j) hok
  · simpa [A_lo, XiRow, show (240 : ℝ) / 100 = 24 / 10 by norm_num] using
      Xi2CellLo_le (sN := 240) (spN := 446) (k1N := 357) (k2N := 287) (k3N := 240) (j := j) hok
  · simpa [A_lo, XiRow, show (250 : ℝ) / 100 = 25 / 10 by norm_num] using
      Xi2CellLo_le (sN := 250) (spN := 412) (k1N := 356) (k2N := 291) (k3N := 250) (j := j) hok
  · simpa [A_lo, XiRow, show (260 : ℝ) / 100 = 26 / 10 by norm_num] using
      Xi1CellLo_le (sN := 260) (spN := 358) (j := j) hok
  · simpa [A_lo, XiRow, show (270 : ℝ) / 100 = 27 / 10 by norm_num] using
      Xi1CellLo_le (sN := 270) (spN := 347) (j := j) hok
  · simpa [A_lo, XiRow, show (280 : ℝ) / 100 = 28 / 10 by norm_num] using
      Xi1CellLo_le (sN := 280) (spN := 334) (j := j) hok
  · simpa [A_lo, XiRow, show (290 : ℝ) / 100 = 29 / 10 by norm_num] using
      Xi1CellLo_le (sN := 290) (spN := 319) (j := j) hok
  · simpa [A_lo, XiRow, show (300 : ℝ) / 100 = 3 by norm_num] using
      Xi1CellLo_le (sN := 300) (spN := 300) (j := j) hok

/-! ## Section 6: Dual LP Certificate and Main Theorem `H_22_ge_cert` -/

private def wRat : ℕ → ℤ
  | 0 => 12457
  | 1 => 404
  | 2 => 412
  | 3 => 417
  | 4 => 421
  | 5 => 427
  | 6 => 433
  | 7 => 438
  | 8 => 442
  | _ => 0

private lemma wRat_nonneg (i : Fin 9) : (0 : ℝ) ≤ (wRat i.val : ℝ) := by
  fin_cases i <;> simp [wRat]

private lemma dual_col_ok (j : Fin 9) :
    wRat j.val * FPScale - sumN (fun i => wRat i * A_lo i j.val) 9 ≤
      if j.val = 0 then 10000 * FPScale else 0 := by
  fin_cases j <;> decide

private lemma dual_obj_ok :
    210 * FPScale ≤ sumN (fun i => wRat i * Psi_lo i) 9 := by
  decide

theorem H_22_ge_cert (H : ℝ → ℝ)
    (hH_nn : ∀ t ∈ Set.Icc (1 : ℝ) 3, 0 ≤ H t)
    (hH_anti : AntitoneOn H (Set.Icc (1 : ℝ) 3))
    (hH_int : ∀ i : Fin 9, ∀ j : Fin 9,
      IntervalIntegrable (fun t => H t * XiRow i t) MeasureTheory.volume
        (sGrid j.val) (sGrid (j.val + 1)))
    (hrow : ∀ i : Fin 9, PsiRow i + ∫ t in (1 : ℝ)..(3 : ℝ), H t * XiRow i t ≤ H (sNode i)) :
    (210 : ℝ) / 10000 ≤ H (22 / 10) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hrow_disc : ∀ i : Fin 9,
      (Psi_lo i.val : ℝ) / (FPScale : ℝ) +
        ∑ j : Fin 9, H (sNode j) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ)) ≤ H (sNode i) := by
    intro i
    have hsplit : ∑ j : Fin 9, ∫ t in sGrid j.val..sGrid (j.val + 1), H t * XiRow i t =
        ∫ t in (1 : ℝ)..(3 : ℝ), H t * XiRow i t := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun t => H t * XiRow i t) (μ := volume) (a := sGrid) (n := 9)
        (fun k hk => hH_int i ⟨k, hk⟩)
      rw [show sGrid 0 = 1 by rfl, show sGrid 9 = 3 by rfl] at hsum
      rw [← hsum, Fin.sum_univ_eq_sum_range (fun k => ∫ t in sGrid k..sGrid (k + 1), H t * XiRow i t)]
    have hcell : ∀ j : Fin 9,
        H (sNode j) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ)) ≤
          ∫ t in sGrid j.val..sGrid (j.val + 1), H t * XiRow i t := by
      intro j
      have hle_j := sGrid_le_succ j
      have hlo_ge1 := (sGrid_mem_Icc j.val).1
      have hhi_le3 := (sGrid_mem_Icc (j.val + 1)).2
      have hstep1 : H (sNode j) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ)) ≤
          H (sNode j) * ∫ t in sGrid j.val..sGrid (j.val + 1), XiRow i t :=
        mul_le_mul_of_nonneg_left (A_lo_le i j) (hH_nn _ (sGrid_mem_Icc (j.val + 1)))
      have hstep2 : H (sNode j) * ∫ t in sGrid j.val..sGrid (j.val + 1), XiRow i t ≤
          ∫ t in sGrid j.val..sGrid (j.val + 1), H t * XiRow i t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hle_j
          ((XiRow_intervalIntegrable i hlo_ge1 hle_j hhi_le3).const_mul (H (sNode j)))
          (hH_int i j)
        intro t ht
        have ht_mem : t ∈ Set.Icc (1 : ℝ) 3 := ⟨hlo_ge1.trans ht.1, ht.2.trans hhi_le3⟩
        exact mul_le_mul_of_nonneg_right
          (hH_anti ht_mem (sGrid_mem_Icc (j.val + 1)) ht.2)
          (XiRow_nonneg i ht_mem)
      exact hstep1.trans hstep2
    have hsum_le : ∑ j : Fin 9, H (sNode j) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ)) ≤
        ∫ t in (1 : ℝ)..(3 : ℝ), H t * XiRow i t := by
      rw [← hsplit]; exact Finset.sum_le_sum (fun j _ => hcell j)
    linarith [Psi_lo_le i, hsum_le, hrow i]
  -- Weight each row by (wRat i : ℝ) / 10000 ≥ 0 and sum over i : Fin 9
  have hweighted :
      ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((Psi_lo i.val : ℝ) / (FPScale : ℝ)) +
        ∑ i : Fin 9, ∑ j : Fin 9,
          ((wRat i.val : ℝ) / 10000) * (H (sNode j) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) ≤
      ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * H (sNode i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hrow_disc i) (div_nonneg (wRat_nonneg i) (by norm_num))
  have hswap :
      ∑ i : Fin 9, ∑ j : Fin 9,
          ((wRat i.val : ℝ) / 10000) * (H (sNode j) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) =
      ∑ j : Fin 9, H (sNode j) *
          (∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hswap] at hweighted
  have hdiff :
      ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((Psi_lo i.val : ℝ) / (FPScale : ℝ)) ≤
      ∑ j : Fin 9, H (sNode j) *
        (((wRat j.val : ℝ) / 10000) -
          ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) := by
    have hrew : ∑ j : Fin 9, H (sNode j) *
          (((wRat j.val : ℝ) / 10000) -
            ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) =
        ∑ j : Fin 9, ((wRat j.val : ℝ) / 10000) * H (sNode j) -
        ∑ j : Fin 9, H (sNode j) *
          (∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    linarith
  have hrhs :
      ∑ j : Fin 9, H (sNode j) *
        (((wRat j.val : ℝ) / 10000) -
          ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) ≤
      H (22 / 10) := by
    have hcol : ∀ j : Fin 9,
        ((wRat j.val : ℝ) / 10000) -
          ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ)) ≤
        if j.val = 0 then (1 : ℝ) else 0 := by
      intro j
      have hok := dual_col_ok j
      rw [sumN_eq_finset_sum] at hok
      have hokR : ((wRat j.val * FPScale - ∑ i ∈ Finset.range 9, wRat i * A_lo i j.val : ℤ) : ℝ) ≤
          ((if j.val = 0 then 10000 * FPScale else 0 : ℤ) : ℝ) := by exact_mod_cast hok
      have hsum_eq : (∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) =
          ((∑ i ∈ Finset.range 9, wRat i * A_lo i j.val : ℤ) : ℝ) / (10000 * (FPScale : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => ((wRat i : ℝ) / 10000) * ((A_lo i j.val : ℝ) / (FPScale : ℝ)))]
        push_cast; rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum_eq]
      have h10kS : (0 : ℝ) < 10000 * (FPScale : ℝ) := by positivity
      have hlhs_eq : (wRat j.val : ℝ) / 10000 -
          ((∑ i ∈ Finset.range 9, wRat i * A_lo i j.val : ℤ) : ℝ) / (10000 * (FPScale : ℝ)) =
          ((wRat j.val * FPScale - ∑ i ∈ Finset.range 9, wRat i * A_lo i j.val : ℤ) : ℝ) /
            (10000 * (FPScale : ℝ)) := by
        push_cast; field_simp [hS.ne']
      rw [hlhs_eq, div_le_iff₀ h10kS]
      split_ifs at hokR ⊢
      · push_cast at hokR ⊢; linarith
      · push_cast at hokR ⊢; linarith
    have hsum_bound :
        ∑ j : Fin 9, H (sNode j) *
          (((wRat j.val : ℝ) / 10000) -
            ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((A_lo i.val j.val : ℝ) / (FPScale : ℝ))) ≤
        ∑ j : Fin 9, H (sNode j) * (if j.val = 0 then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hcol j) (hH_nn _ (sGrid_mem_Icc (j.val + 1))))
    have hcollapse : ∑ j : Fin 9, H (sNode j) * (if j.val = 0 then (1 : ℝ) else 0) = H (22 / 10) := by
      rw [Finset.sum_eq_single (0 : Fin 9)]
      · simp [sNode, sGrid]
      · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum_bound.trans_eq hcollapse
  have hlhs : (210 : ℝ) / 10000 ≤
      ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((Psi_lo i.val : ℝ) / (FPScale : ℝ)) := by
    have hok := dual_obj_ok
    rw [sumN_eq_finset_sum] at hok
    have hokR : ((210 * FPScale : ℤ) : ℝ) ≤
        ((∑ i ∈ Finset.range 9, wRat i * Psi_lo i : ℤ) : ℝ) := by exact_mod_cast hok
    have hsum_eq : ∑ i : Fin 9, ((wRat i.val : ℝ) / 10000) * ((Psi_lo i.val : ℝ) / (FPScale : ℝ)) =
        ((∑ i ∈ Finset.range 9, wRat i * Psi_lo i : ℤ) : ℝ) / (10000 * (FPScale : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((wRat i : ℝ) / 10000) * ((Psi_lo i : ℝ) / (FPScale : ℝ)))]
      push_cast; rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 10000 * (FPScale : ℝ))]
    push_cast at hokR ⊢; linarith
  exact (hlhs.trans hdiff).trans hrhs

end Chen1978
