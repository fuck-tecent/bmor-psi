import Mathlib
import Conjectures.Goldbach.GrhProgressionError

namespace LegendreRigidityAux

open Finset

noncomputable def beta (q d m : ℕ) : ℝ :=
  if m % q = 1 then
    ArithmeticFunction.vonMangoldt m *
      (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
  else 0

noncomputable def H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)

noncomputable def quadChar (d : ℕ) [Fact d.Prime] : DirichletCharacter ℂ d :=
  (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)

def auxPrimes (D : ℕ) : Finset ℕ :=
  (Finset.range (D + 1)).filter (fun d => d.Prime ∧ d % 18480 = 9239)

def resInd (d : ℕ) : ℝ :=
  if d % 18480 = 9239 then 1 else 0

theorem qr_one_mod_four {p d : ℕ} (hp : p.Prime) (hd : d.Prime)
    (hp4 : p % 4 = 1) (hd2 : d ≠ 2) :
    have : Fact p.Prime := ⟨hp⟩
    have : Fact d.Prime := ⟨hd⟩
    legendreSym d (p : ℤ) = legendreSym p (d : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact d.Prime := ⟨hd⟩
  exact legendreSym.quadratic_reciprocity_one_mod_four hp4 hd2

theorem exists_quad_neg_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    have : Fact q.Prime := ⟨hq⟩
    ∃ u : ℕ, u.Coprime q ∧ quadChar q (u : ZMod q) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hring : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hring
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx IsSquare.zero
  refine ⟨x.val, ?_, ?_⟩
  · apply (ZMod.isUnit_iff_coprime x.val q).mp
    rw [ZMod.natCast_zmod_val]
    exact IsUnit.mk0 x hx0
  · rw [ZMod.natCast_zmod_val]
    have hq1 : quadraticChar (ZMod q) x = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hx
    simp [quadChar, MulChar.ringHomComp_apply, hq1]

theorem grh_twisted_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨D, hD, hEstimate⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, GoldbachSmoothing.twistedCoefficient χ n *
    GoldbachSmoothing.cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * GoldbachSmoothing.kernel (X : ℝ) h 1
  let S : ℂ := GoldbachProgression.twistedVonMangoldt χ X
  let P : ℂ := GoldbachProgression.principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := GoldbachSmoothing.norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, GoldbachProgression.principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : GoldbachSmoothing.kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [GoldbachSmoothing.kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * GoldbachSmoothing.kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

theorem nonprime_mangoldt_le (D : ℕ) (hD : 2 ≤ D) :
    (∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
      ArithmeticFunction.vonMangoldt d) ≤ Real.sqrt (D : ℝ) * Real.log (D : ℝ) := by
  let K := (Finset.range (D + 1)).filter (fun d => ¬ d.Prime)
  let T := K.filter IsPrimePow
  let B := (Finset.Icc 1 (Nat.sqrt D)).filter Nat.Prime
  let E (r : ℕ) := Finset.Icc 1 (Nat.log r D)
  have repr {d : ℕ} (hd : d ∈ T) :
      d.minFac ∈ B ∧ ∃ a ∈ E d.minFac, d.minFac ^ a = d := by
    obtain ⟨hdK, hpp⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdR, hnotp⟩ := Finset.mem_filter.mp hdK
    obtain ⟨r, a, hr, ha, rfl⟩ := (isPrimePow_nat_iff d).1 hpp
    rw [Nat.pow_minFac ha.ne', hr.minFac_eq]
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      rw [ha1, pow_one] at hnotp
      exact hnotp hr
    have hdle : r ^ a ≤ D := by
      have := Finset.mem_range.mp hdR
      omega
    have hr2 : r ^ 2 ≤ D := (Nat.pow_le_pow_right hr.pos ha2).trans hdle
    have hrs : r ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by simpa only [sq] using hr2)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.one_le, hrs⟩, hr⟩,
      a, Finset.mem_Icc.mpr ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hr.one_lt hdle
  have fiber (r : ℕ) (hrB : r ∈ B) :
      (∑ d ∈ T.filter (fun d => d.minFac = r), ArithmeticFunction.vonMangoldt d) ≤
        Real.log (D : ℝ) := by
    have hrprime : r.Prime := (Finset.mem_filter.mp hrB).2
    have hsub : T.filter (fun d => d.minFac = r) ⊆ (E r).image (fun a => r ^ a) := by
      intro d hd
      obtain ⟨hdT, hbase⟩ := Finset.mem_filter.mp hd
      have hrep := (repr hdT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun d => d.minFac = r)).card ≤ Nat.log r D := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E, Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrprime.one_le)
    calc
      _ = ∑ _d ∈ T.filter (fun d => d.minFac = r), Real.log (r : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hdT, hbase⟩ := Finset.mem_filter.mp hd
        have hpp : IsPrimePow d := (Finset.mem_filter.mp hdT).2
        simp [ArithmeticFunction.vonMangoldt_apply, hpp, hbase]
      _ ≤ (Nat.log r D : ℝ) * Real.log (r : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((r : ℝ) ^ Nat.log r D) := (Real.log_pow _ _).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (by exact_mod_cast pow_pos hrprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self r (by omega))
  have hBcard : (B.card : ℝ) ≤ Real.sqrt (D : ℝ) := by
    have hc1 : B.card ≤ Nat.sqrt D := by
      have := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Icc 1 (Nat.sqrt D)))
      simpa [Nat.card_Icc] using this
    have hc2 : (Nat.sqrt D : ℝ) ≤ Real.sqrt (D : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' D)
    exact (show (B.card : ℝ) ≤ (Nat.sqrt D : ℝ) by exact_mod_cast hc1).trans hc2
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  change (∑ d ∈ K, ArithmeticFunction.vonMangoldt d) ≤ _
  calc
    _ = ∑ d ∈ T, ArithmeticFunction.vonMangoldt d := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (fun h => hout (Finset.mem_filter.mpr ⟨hd, h⟩)))
    _ = ∑ r ∈ B, ∑ d ∈ T.filter (fun d => d.minFac = r), ArithmeticFunction.vonMangoldt d :=
      (Finset.sum_fiberwise_of_maps_to (fun d hd => (repr hd).1) _).symm
    _ ≤ ∑ _r ∈ B, Real.log (D : ℝ) := Finset.sum_le_sum fiber
    _ = (B.card : ℝ) * Real.log (D : ℝ) := by simp
    _ ≤ Real.sqrt (D : ℝ) * Real.log (D : ℝ) := mul_le_mul_of_nonneg_right hBcard hlogD

theorem char_lift_nat {M P m : ℕ} [NeZero P]
    (h : M ∣ P) (χ : DirichletCharacter ℂ M) (hm : m.Coprime P) :
    DirichletCharacter.changeLevel h χ (m : ZMod P) = χ (m : ZMod M) := by
  simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' h
    (Nat.isCoprime_iff_coprime.mpr hm)

theorem char_zero_nat {M m : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (h : ¬ m.Coprime M) : χ (m : ZMod M) = 0 := by
  simpa only [Int.cast_natCast] using (χ.apply_eq_zero_iff (m : ℤ)).mpr
    (fun hc => h (Nat.isCoprime_iff_coprime.mp hc))

theorem resInd_fourier (d : ℕ) :
    (resInd d : ℂ) =
      (∑ ψ : DirichletCharacter ℂ 18480,
        ψ (((9239 : ℕ) : ZMod 18480)⁻¹) * ψ (d : ZMod 18480)) / (Nat.totient 18480 : ℂ) := by
  have hcop : (9239 : ℕ).Coprime 18480 := by norm_num
  have hφpos : 0 < Nat.totient 18480 := Nat.totient_pos.mpr (by norm_num)
  have hφ : (Nat.totient 18480 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφpos.ne'
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    ((ZMod.isUnit_iff_coprime 9239 18480).mpr hcop)]
  by_cases he : d % 18480 = 9239
  · have hm : Nat.ModEq 18480 d 9239 := by
      change d % 18480 = 9239 % 18480
      omega
    have hcast : ((9239 : ℕ) : ZMod 18480) = (d : ZMod 18480) :=
      ((ZMod.natCast_eq_natCast_iff d 9239 18480).mpr hm).symm
    simp only [resInd, he, ite_true, hcast, div_self hφ, Complex.ofReal_one]
  · have hcast : ((9239 : ℕ) : ZMod 18480) ≠ (d : ZMod 18480) := by
      intro h
      have hm : Nat.ModEq 18480 d 9239 :=
        (ZMod.natCast_eq_natCast_iff d 9239 18480).mp h.symm
      change d % 18480 = 9239 % 18480 at hm
      omega
    simp only [resInd, he, ite_false, hcast, zero_div, Complex.ofReal_zero]

theorem crt_coprime {a n m : ℕ} (hnm : Nat.ModEq a n m) (hm : m.Coprime a) :
    n.Coprime a := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] at hm ⊢
  rw [Nat.gcd_rec, (show n % a = m % a from hnm), ← Nat.gcd_rec]
  exact hm

theorem lifted_nonprincipal {R : ℕ} [NeZero R] (hcop : (18480 : ℕ).Coprime R)
    (η : DirichletCharacter ℂ R) (hu : ∃ u : ℕ, u.Coprime R ∧ η (u : ZMod R) = -1)
    (ψ : DirichletCharacter ℂ 18480) :
    have : NeZero (18480 * R) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne R)⟩
    DirichletCharacter.changeLevel (dvd_mul_right 18480 R) ψ *
      DirichletCharacter.changeLevel (dvd_mul_left R 18480) η ≠ 1 := by
  dsimp only
  have : NeZero (18480 * R) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne R)⟩
  obtain ⟨u, huR, huval⟩ := hu
  obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder hcop 1 u
  have hcop1 : n.Coprime 18480 := crt_coprime hn1 (Nat.coprime_one_left 18480)
  have hcop2 : n.Coprime R := crt_coprime hn2 huR
  have hcopP : n.Coprime (18480 * R) := hcop1.mul_right hcop2
  have hz1 : (n : ZMod 18480) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff n 1 18480).mpr hn1
  have hz2 : (n : ZMod R) = (u : ZMod R) :=
    (ZMod.natCast_eq_natCast_iff n u R).mpr hn2
  intro heq
  have he := congrArg (fun f : DirichletCharacter ℂ (18480 * R) => f (n : ZMod (18480 * R))) heq
  rw [MulChar.mul_apply, char_lift_nat _ _ hcopP, char_lift_nat _ _ hcopP,
    hz1, hz2, map_one, huval, one_mul,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n _).mpr hcopP)] at he
  norm_num at he

theorem twisted_auxPrimes_bound {C0 : ℝ} (_hC0 : 0 < C0)
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {R : ℕ} [NeZero R] (hcop : (18480 : ℕ).Coprime R)
    (η : DirichletCharacter ℂ R) (hu : ∃ u : ℕ, u.Coprime R ∧ η (u : ZMod R) = -1)
    (D : ℕ) (hD : 2 ≤ D) :
    ‖∑ d ∈ auxPrimes D, η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)‖ ≤
      (C0 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (R : ℝ) * (D : ℝ))) ^ 2 := by
  have : NeZero (18480 * R) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne R)⟩
  let Ψ (ψ : DirichletCharacter ℂ 18480) : DirichletCharacter ℂ (18480 * R) :=
    DirichletCharacter.changeLevel (dvd_mul_right 18480 R) ψ *
      DirichletCharacter.changeLevel (dvd_mul_left R 18480) η
  have hpoint (d : ℕ) :
      (resInd d : ℂ) * η (d : ZMod R) =
        (∑ ψ : DirichletCharacter ℂ 18480,
          ψ (((9239 : ℕ) : ZMod 18480)⁻¹) * (Ψ ψ) (d : ZMod (18480 * R))) /
          (Nat.totient 18480 : ℂ) := by
    by_cases hdP : d.Coprime (18480 * R)
    · rw [resInd_fourier d, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro ψ _
      rw [MulChar.mul_apply, char_lift_nat _ _ hdP, char_lift_nat _ _ hdP, mul_assoc]
    · have hzeroL : (resInd d : ℂ) * η (d : ZMod R) = 0 := by
        by_cases hd1 : d.Coprime 18480
        · have hdR : ¬ d.Coprime R := fun h => hdP (hd1.mul_right h)
          rw [char_zero_nat η hdR, mul_zero]
        · have hne : d % 18480 ≠ 9239 := by
            intro he
            apply hd1
            have hm : Nat.ModEq 18480 d 9239 := by change d % 18480 = 9239 % 18480; omega
            exact crt_coprime hm (by norm_num)
          simp [resInd, hne]
      rw [hzeroL]
      symm
      rw [div_eq_zero_iff]
      left
      apply Finset.sum_eq_zero
      intro ψ _
      rw [char_zero_nat (Ψ ψ) hdP, mul_zero]
  let L := Real.log (36960 * (R : ℝ) * (D : ℝ))
  have hR1 : (1 : ℝ) ≤ (R : ℝ) :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne R))
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hL1 : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have h4 : (4 : ℝ) ≤ 36960 * (R : ℝ) * (D : ℝ) := by nlinarith
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hfull :
      ‖∑ d ∈ Finset.range (D + 1),
          (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)‖ ≤
        C0 * Real.sqrt (D : ℝ) * L ^ 2 := by
    have hφnat : 0 < Nat.totient 18480 := Nat.totient_pos.mpr (by norm_num)
    have hφpos : (0 : ℝ) < (Nat.totient 18480 : ℝ) := by exact_mod_cast hφnat
    have hrew :
        (∑ d ∈ Finset.range (D + 1),
          (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) =
        (∑ ψ : DirichletCharacter ℂ 18480,
          ψ (((9239 : ℕ) : ZMod 18480)⁻¹) * GoldbachProgression.twistedVonMangoldt (Ψ ψ) D) /
          (Nat.totient 18480 : ℂ) := by
      simp_rw [hpoint, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      unfold GoldbachProgression.twistedVonMangoldt
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hrew, norm_div, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hφpos, div_le_iff₀ hφpos]
    calc
      ‖∑ ψ : DirichletCharacter ℂ 18480,
          ψ (((9239 : ℕ) : ZMod 18480)⁻¹) * GoldbachProgression.twistedVonMangoldt (Ψ ψ) D‖
        ≤ ∑ ψ : DirichletCharacter ℂ 18480,
            ‖ψ (((9239 : ℕ) : ZMod 18480)⁻¹) * GoldbachProgression.twistedVonMangoldt (Ψ ψ) D‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ψ : DirichletCharacter ℂ 18480, C0 * Real.sqrt (D : ℝ) * L ^ 2 := by
        apply Finset.sum_le_sum
        intro ψ _
        rw [norm_mul]
        have hn1 : ‖ψ (((9239 : ℕ) : ZMod 18480)⁻¹)‖ ≤ 1 := ψ.norm_le_one _
        have hnonp : Ψ ψ ≠ 1 := lifted_nonprincipal hcop η hu ψ
        have hpm : GoldbachProgression.principalMainTerm (Ψ ψ) D = 0 := by
          simp [GoldbachProgression.principalMainTerm, hnonp]
        have htw := hTw (18480 * R) (Ψ ψ) D hD
        rw [hpm, sub_zero] at htw
        have hlogeq : Real.log (2 * ((18480 * R : ℕ) : ℝ) * (D : ℝ)) = L := by
          dsimp [L]
          push_cast
          ring_nf
        rw [hlogeq] at htw
        exact (mul_le_mul hn1 htw (norm_nonneg _) zero_le_one).trans (by ring_nf; linarith)
      _ = C0 * Real.sqrt (D : ℝ) * L ^ 2 * (Nat.totient 18480 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        ring
  have hsplit :
      (∑ d ∈ Finset.range (D + 1),
        (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) =
      (∑ d ∈ auxPrimes D, η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) +
      (∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
        (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1)) Nat.Prime]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range (D + 1)).filter Nat.Prime) (fun d => d % 18480 = 9239)]
    have h2 : ∑ d ∈ ((Finset.range (D + 1)).filter Nat.Prime).filter (fun d => ¬ d % 18480 = 9239),
        (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hne := (Finset.mem_filter.mp hd).2
      simp [resInd, hne]
    rw [h2, add_zero, Finset.filter_filter]
    unfold auxPrimes
    apply Finset.sum_congr rfl
    intro d hd
    have he := (Finset.mem_filter.mp hd).2.2
    simp [resInd, he]
  have hnp :
      ‖∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
          (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)‖ ≤
        Real.sqrt (D : ℝ) * L ^ 2 := by
    calc
      _ ≤ ∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
            ‖(resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
            ArithmeticFunction.vonMangoldt d := by
        apply Finset.sum_le_sum
        intro d _
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hr1 : |resInd d| ≤ 1 := by unfold resInd; split_ifs <;> norm_num
        have hη1 : ‖η (d : ZMod R)‖ ≤ 1 := η.norm_le_one _
        have hm1 : |resInd d| * ‖η (d : ZMod R)‖ ≤ 1 := by
          calc |resInd d| * ‖η (d : ZMod R)‖ ≤ 1 * 1 :=
              mul_le_mul hr1 hη1 (norm_nonneg _) zero_le_one
            _ = 1 := mul_one 1
        exact (mul_le_mul_of_nonneg_right hm1 ArithmeticFunction.vonMangoldt_nonneg).trans
          (by linarith)
      _ ≤ Real.sqrt (D : ℝ) * Real.log (D : ℝ) := nonprime_mangoldt_le D hD
      _ ≤ Real.sqrt (D : ℝ) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
        have h1 : (1 : ℝ) ≤ 36960 * (R : ℝ) := by linarith
        have harg : (D : ℝ) ≤ 36960 * (R : ℝ) * (D : ℝ) :=
          le_mul_of_one_le_left hDpos.le h1
        have hlogle : Real.log (D : ℝ) ≤ L := Real.log_le_log hDpos harg
        have hLsq : L ≤ L ^ 2 := by
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * L := mul_le_mul_of_nonneg_left hL1 (zero_le_one.trans hL1)
            _ = L ^ 2 := (sq L).symm
        exact hlogle.trans hLsq
  have hsub :
      (∑ d ∈ auxPrimes D, η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) =
      (∑ d ∈ Finset.range (D + 1),
        (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) -
      (∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
        (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)) := by
    rw [hsplit]
    ring
  rw [hsub]
  calc
    _ ≤ ‖∑ d ∈ Finset.range (D + 1),
          (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)‖ +
        ‖∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
          (resInd d : ℂ) * η (d : ZMod R) * (ArithmeticFunction.vonMangoldt d : ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ C0 * Real.sqrt (D : ℝ) * L ^ 2 + Real.sqrt (D : ℝ) * L ^ 2 := add_le_add hfull hnp
    _ = (C0 + 1) * Real.sqrt (D : ℝ) * L ^ 2 := by ring

theorem untwisted_auxPrimes_bound {C1 : ℝ}
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C1 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (D : ℕ) (hD : 2 ≤ D) :
    |(∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
        (D : ℝ) / (Nat.totient 18480 : ℝ)| ≤
      (C1 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 := by
  have hap := hAP 18480 9239 D (by norm_num) (by norm_num) hD
  have hmod : 9239 % 18480 = 9239 := by norm_num
  have hlog : Real.log (2 * ((18480 : ℕ) : ℝ) * (D : ℝ)) = Real.log (36960 * (D : ℝ)) := by
    push_cast
    ring_nf
  rw [hmod, hlog] at hap
  let S_all := ∑ d ∈ (Finset.range (D + 1)).filter (fun d => d % 18480 = 9239),
    ArithmeticFunction.vonMangoldt d
  let S_np := ∑ d ∈ ((Finset.range (D + 1)).filter (fun d => d % 18480 = 9239)).filter
    (fun d => ¬ d.Prime), ArithmeticFunction.vonMangoldt d
  have hsplit : S_all = (∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) + S_np := by
    dsimp [S_all, S_np]
    rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
    congr 1
    rw [Finset.filter_filter]
    unfold auxPrimes
    exact Finset.sum_congr (Finset.filter_congr (fun d _ => and_comm)) (fun _ _ => rfl)
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hL1 : 1 ≤ Real.log (36960 * (D : ℝ)) := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hnp_le : S_np ≤ Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 := by
    have hsub : ((Finset.range (D + 1)).filter (fun d => d % 18480 = 9239)).filter
        (fun d => ¬ d.Prime) ⊆ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      exact Finset.mem_filter.mpr ⟨hd.1.1, hd.2⟩
    calc
      S_np ≤ ∑ d ∈ (Finset.range (D + 1)).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ Real.sqrt (D : ℝ) * Real.log (D : ℝ) := nonprime_mangoldt_le D hD
      _ ≤ Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hle : Real.log (D : ℝ) ≤ Real.log (36960 * (D : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        nlinarith
  have hnp_nn : 0 ≤ S_np :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have heq : (∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
      (D : ℝ) / (Nat.totient 18480 : ℝ) =
      (S_all - (D : ℝ) / (Nat.totient 18480 : ℝ)) - S_np := by
    linarith [hsplit]
  rw [heq]
  calc
    |(S_all - (D : ℝ) / (Nat.totient 18480 : ℝ)) - S_np|
      ≤ |S_all - (D : ℝ) / (Nat.totient 18480 : ℝ)| + |S_np| := abs_sub _ _
    _ ≤ C1 * Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 +
        Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 := by
      rw [abs_of_nonneg hnp_nn]
      exact add_le_add hap hnp_le
    _ = (C1 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 := by ring

theorem single_twist_bound {C0 : ℝ} (hC0 : 0 < C0)
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {p : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1) (D : ℕ) (hD : 2 ≤ D) :
    have : Fact p.Prime := ⟨hp⟩
    |∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d| ≤
      (C0 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (p : ℝ) * (D : ℝ))) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hcop : (18480 : ℕ).Coprime p := by
    rw [Nat.coprime_comm]
    exact crt_coprime (show Nat.ModEq 18480 p 1 by change p % 18480 = 1 % 18480; omega)
      (Nat.coprime_one_left 18480)
  have hb := twisted_auxPrimes_bound hC0 hTw hcop (quadChar p) (exists_quad_neg_one hp hp2) D hD
  have hcast :
      (∑ d ∈ auxPrimes D, quadChar p (d : ZMod p) * (ArithmeticFunction.vonMangoldt d : ℂ)) =
      ((∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro d _
    simp [quadChar, MulChar.ringHomComp_apply, legendreSym]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

theorem double_twist_bound {C0 : ℝ} (hC0 : 0 < C0)
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {p q : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1)
    (hq : q.Prime) (hpq_ne : q ≠ p) (hq_cop : q.Coprime 18480) (hq4 : q % 4 = 1)
    (D : ℕ) (hD : 2 ≤ D) :
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    |∑ d ∈ auxPrimes D,
        (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
          ArithmeticFunction.vonMangoldt d| ≤
      (C0 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * ((p * q : ℕ) : ℝ) * (D : ℝ))) ^ 2 := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hq2 : q ≠ 2 := by omega
  have hp_cop : (18480 : ℕ).Coprime p := by
    rw [Nat.coprime_comm]
    exact crt_coprime (show Nat.ModEq 18480 p 1 by change p % 18480 = 1 % 18480; omega)
      (Nat.coprime_one_left 18480)
  have hcop18 : (18480 : ℕ).Coprime (p * q) := hp_cop.mul_right hq_cop.symm
  have hpq_cop : p.Coprime q :=
    (hp.coprime_iff_not_dvd).mpr (fun hdvd => hpq_ne ((hq.dvd_iff_eq hp.ne_one).mp hdvd))
  let η : DirichletCharacter ℂ (p * q) :=
    DirichletCharacter.changeLevel (dvd_mul_right p q) (quadChar p) *
      DirichletCharacter.changeLevel (dvd_mul_left q p) (quadChar q)
  have hu : ∃ u : ℕ, u.Coprime (p * q) ∧ η (u : ZMod (p * q)) = -1 := by
    obtain ⟨u0, hu0q, hu0v⟩ := exists_quad_neg_one hq hq2
    obtain ⟨u, hup, huq⟩ := Nat.chineseRemainder hpq_cop 1 u0
    have hcp : u.Coprime p := crt_coprime hup (Nat.coprime_one_left p)
    have hcq : u.Coprime q := crt_coprime huq hu0q
    have hcpq : u.Coprime (p * q) := hcp.mul_right hcq
    have hz1 : (u : ZMod p) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff u 1 p).mpr hup
    have hz2 : (u : ZMod q) = (u0 : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff u u0 q).mpr huq
    refine ⟨u, hcpq, ?_⟩
    dsimp [η]
    rw [char_lift_nat _ _ hcpq, char_lift_nat _ _ hcpq,
      hz1, hz2, map_one, hu0v, one_mul]
  have hb := twisted_auxPrimes_bound hC0 hTw hcop18 η hu D hD
  have hcast :
      (∑ d ∈ auxPrimes D, η (d : ZMod (p * q)) * (ArithmeticFunction.vonMangoldt d : ℂ)) =
      ((∑ d ∈ auxPrimes D,
          (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨_, hdprime, hdmod⟩ := Finset.mem_filter.mp hd
    have hdp : d ≠ p := by omega
    have hdq : d ≠ q := by omega
    have hcd1 : d.Coprime p :=
      (hdprime.coprime_iff_not_dvd).mpr (fun h => hdp ((hp.dvd_iff_eq hdprime.ne_one).mp h).symm)
    have hcd2 : d.Coprime q :=
      (hdprime.coprime_iff_not_dvd).mpr (fun h => hdq ((hq.dvd_iff_eq hdprime.ne_one).mp h).symm)
    have hcd : d.Coprime (p * q) := hcd1.mul_right hcd2
    dsimp [η]
    rw [char_lift_nat _ _ hcd, char_lift_nat _ _ hcd]
    simp [quadChar, MulChar.ringHomComp_apply, legendreSym]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

theorem beta_eq_legendre {d m : ℕ} (hd : d.Prime) (hm : m % 18480 = 1) :
    have : Fact d.Prime := ⟨hd⟩
    beta 18480 d m =
      ArithmeticFunction.vonMangoldt m * (1 - (legendreSym d (m : ℤ) : ℝ)) := by
  dsimp only
  have : Fact d.Prime := ⟨hd⟩
  have square_iff : (∃ j ∈ Finset.range d, j ^ 2 % d = m % d) ↔ IsSquare (m : ZMod d) := by
    constructor
    · rintro ⟨j, _, hj⟩
      refine ⟨(j : ZMod d), ?_⟩
      have he := ((ZMod.natCast_eq_natCast_iff (j ^ 2) m d).mpr hj).symm
      rw [Nat.cast_pow, pow_two] at he
      exact he
    · rintro ⟨z, hz⟩
      refine ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩
      apply (ZMod.natCast_eq_natCast_iff (z.val ^ 2) m d).mp
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, ← hz]
  unfold beta
  simp only [hm, ite_true]
  by_cases hz : d ∣ m
  · have he : legendreSym d (m : ℤ) = 0 := by
      apply (legendreSym.eq_zero_iff d _).mpr
      simpa only [Int.cast_natCast] using (ZMod.natCast_eq_zero_iff m d).mpr hz
    simp [hz, he]
  · simp only [hz, ite_false]
    have hne : ((m : ℤ) : ZMod d) ≠ 0 := by
      simpa only [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff] using hz
    by_cases hs : IsSquare (m : ZMod d)
    · have he := (legendreSym.eq_one_iff d hne).mpr (by simpa only [Int.cast_natCast] using hs)
      have hsq_ex : ∃ j ∈ Finset.range d, j ^ 2 % d = m % d := square_iff.mpr hs
      simp only [hsq_ex, ite_true, he]
      push_cast
      ring
    · have he := (legendreSym.eq_neg_one_iff' (p := d) (a := m)).mpr hs
      have hns : ¬ ∃ j ∈ Finset.range d, j ^ 2 % d = m % d := fun h => hs (square_iff.mp h)
      simp only [hns, ite_false, he]
      push_cast
      ring

theorem legendreSym_pow (d : ℕ) [Fact d.Prime] (a : ℤ) (n : ℕ) :
    legendreSym d (a ^ n) = (legendreSym d a) ^ n := by
  simp only [legendreSym, Int.cast_pow, map_pow]

theorem abs_legendreSym_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    |(legendreSym p a : ℝ)| ≤ 1 := by
  by_cases h0 : (a : ZMod p) = 0
  · have hz : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr h0
    simp [hz]
  · have hsq : (legendreSym p a) ^ 2 = 1 := legendreSym.sq_one p h0
    have hsqR : ((legendreSym p a : ℝ)) ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [abs_nonneg (legendreSym p a : ℝ), sq_abs (legendreSym p a : ℝ)]

theorem odd_pow_base_mod_four {q r : ℕ} (hm : (q ^ (2 * r + 1)) % 18480 = 1) :
    q.Coprime 18480 ∧ q % 4 = 1 := by
  have hm_cop : (q ^ (2 * r + 1)).Coprime 18480 :=
    crt_coprime (show Nat.ModEq 18480 (q ^ (2 * r + 1)) 1 by
      change (q ^ (2 * r + 1)) % 18480 = 1 % 18480; omega)
      (Nat.coprime_one_left 18480)
  have hq_cop : q.Coprime 18480 := hm_cop.coprime_dvd_left (dvd_pow_self q (by omega))
  have hm4 : (q ^ (2 * r + 1)) % 4 = 1 := by
    have h := Nat.mod_mod_of_dvd (q ^ (2 * r + 1)) (by norm_num : 4 ∣ 18480)
    omega
  have hq_odd : q % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ q := ⟨q / 2, by omega⟩
    have h2' : 2 ∣ 18480 := by norm_num
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2 h2' hq_cop
  have hq4_cases : q % 4 = 1 ∨ q % 4 = 3 := by omega
  refine ⟨hq_cop, ?_⟩
  rcases hq4_cases with h1 | h3
  · exact h1
  · exfalso
    have hsq : (q ^ 2) % 4 = 1 := by
      calc (q ^ 2) % 4 = (3 ^ 2) % 4 := by rw [Nat.pow_mod, h3]
        _ = 1 := by norm_num
    have hpow : (q ^ (2 * r + 1)) % 4 = 3 := by
      calc (q ^ (2 * r + 1)) % 4
          = ((((q ^ 2) % 4) ^ r % 4) * (q % 4)) % 4 := by
            rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
        _ = ((1 ^ r % 4) * 3) % 4 := by rw [hsq, h3]
        _ = 3 := by rw [one_pow]; norm_num
    omega

noncomputable def innerSum (p : ℕ) [Fact p.Prime] (D m : ℕ) : ℝ :=
  ∑ d ∈ auxPrimes D,
    (-(legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) * beta 18480 d m

theorem innerSum_diag_eq {p : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1) (D r : ℕ) :
    have : Fact p.Prime := ⟨hp⟩
    innerSum p D (p ^ (2 * r + 1)) =
      Real.log (p : ℝ) *
        ((∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
          (∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d)) := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have hm_mod : (p ^ (2 * r + 1)) % 18480 = 1 := by
    rw [Nat.pow_mod, hp_mod, one_pow]
    norm_num
  have hp4 : p % 4 = 1 := by omega
  have hvm : ArithmeticFunction.vonMangoldt (p ^ (2 * r + 1)) = Real.log (p : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  unfold innerSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨_, hdprime, hdmod⟩ := Finset.mem_filter.mp hd
  have : Fact d.Prime := ⟨hdprime⟩
  have hd2 : d ≠ 2 := by omega
  have hdp : d ≠ p := by omega
  have hnot_p_dvd_d : ((d : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hdp ((hdprime.dvd_iff_eq hp.ne_one).mp h)
  have hsq : (legendreSym p (d : ℤ)) ^ 2 = 1 := legendreSym.sq_one p hnot_p_dvd_d
  have hqr : legendreSym d ((p ^ (2 * r + 1) : ℕ) : ℤ) = legendreSym p (d : ℤ) := by
    rw [Nat.cast_pow, legendreSym_pow, qr_one_mod_four hp hdprime hp4 hd2,
      pow_add, pow_mul, pow_one, hsq, one_pow, one_mul]
  rw [beta_eq_legendre hdprime hm_mod, hvm, hqr]
  have hsqR : ((legendreSym p (d : ℤ) : ℝ)) ^ 2 = 1 := by exact_mod_cast hsq
  linear_combination Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt d * hsqR

theorem innerSum_off_le {C0 : ℝ} (hC0 : 0 < C0)
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {p D m : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1) (hD : 2 ≤ D)
    (hm_le : m ≤ D ^ 5) (hoff : ¬ ∃ r : ℕ, m = p ^ (2 * r + 1)) :
    have : Fact p.Prime := ⟨hp⟩
    |innerSum p D m| ≤
      ArithmeticFunction.vonMangoldt m *
        (2 * (C0 + 1) * Real.sqrt (D : ℝ) *
          (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 + Real.log (D : ℝ)) := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  let B := 2 * (C0 + 1) * Real.sqrt (D : ℝ) *
    (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 + Real.log (D : ℝ)
  have hB_nn : 0 ≤ B := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg h1
    positivity
  by_cases hm_mod : m % 18480 = 1
  · by_cases hpp : IsPrimePow m
    · obtain ⟨q, e, hq, he, rfl⟩ := (isPrimePow_nat_iff m).1 hpp
      by_cases hev : Even e
      · obtain ⟨r, rfl⟩ := hev
        have hsingle : ∀ d ∈ auxPrimes D, d ≠ q →
            (-(legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) *
              beta 18480 d (q ^ (r + r)) = 0 := by
          intro d hd hne
          obtain ⟨_, hdprime, _⟩ := Finset.mem_filter.mp hd
          have hndvd : ¬ d ∣ q ^ (r + r) := fun h =>
            hne ((hq.dvd_iff_eq hdprime.ne_one).mp (hdprime.dvd_of_dvd_pow h)).symm
          have hsq : ∃ j ∈ Finset.range d, j ^ 2 % d = (q ^ (r + r)) % d := by
            refine ⟨(q ^ r) % d, Finset.mem_range.mpr (Nat.mod_lt _ hdprime.pos), ?_⟩
            have hpow : q ^ (r + r) = (q ^ r) ^ 2 := by ring
            rw [hpow, sq, sq, Nat.mul_mod ((q ^ r) % d), Nat.mod_mod, ← Nat.mul_mod]
          unfold beta
          simp only [hm_mod, ite_true, hndvd, ite_false, hsq, mul_zero]
        have hval : |innerSum p D (q ^ (r + r))| ≤
            ArithmeticFunction.vonMangoldt (q ^ (r + r)) * Real.log (D : ℝ) := by
          unfold innerSum
          by_cases hq_mem : q ∈ auxPrimes D
          · rw [Finset.sum_eq_single q (fun d hd hne => hsingle d hd hne)
              (fun hnot => False.elim (hnot hq_mem))]
            have hdvd : q ∣ q ^ (r + r) := dvd_pow_self q (by omega)
            unfold beta
            simp only [hm_mod, hdvd, ite_true, mul_one]
            rw [abs_mul, abs_mul, abs_neg,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hleg : |(legendreSym p (q : ℤ) : ℝ)| ≤ 1 := abs_legendreSym_le_one p (q : ℤ)
            have hqD : (q : ℝ) ≤ (D : ℝ) := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
              exact_mod_cast (show q ≤ D by omega)
            have hvm_le : ArithmeticFunction.vonMangoldt q ≤ Real.log (D : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast hq.pos) hqD)
            have h1 : |(legendreSym p (q : ℤ) : ℝ)| * ArithmeticFunction.vonMangoldt q ≤
                Real.log (D : ℝ) :=
              (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hleg).trans hvm_le
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
          · rw [Finset.sum_eq_zero (fun d hd => hsingle d hd (fun h => hq_mem (h ▸ hd))), abs_zero]
            exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega)))
        refine hval.trans (mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg)
        have : 0 ≤ 2 * (C0 + 1) * Real.sqrt (D : ℝ) *
            (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 := by positivity
        linarith
      · rw [Nat.not_even_iff_odd] at hev
        obtain ⟨r, rfl⟩ := hev
        have hqp_ne : q ≠ p := fun h => hoff ⟨r, by rw [h]⟩
        obtain ⟨hq_cop, hq4⟩ := odd_pow_base_mod_four hm_mod
        have : Fact q.Prime := ⟨hq⟩
        have hrew : innerSum p D (q ^ (2 * r + 1)) =
            ArithmeticFunction.vonMangoldt (q ^ (2 * r + 1)) *
              (-(∑ d ∈ auxPrimes D,
                  (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) +
                (∑ d ∈ auxPrimes D,
                  (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
                    ArithmeticFunction.vonMangoldt d)) := by
          unfold innerSum
          rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          obtain ⟨_, hdprime, hdmod⟩ := Finset.mem_filter.mp hd
          have : Fact d.Prime := ⟨hdprime⟩
          have hd2 : d ≠ 2 := by omega
          have hdq : d ≠ q := by omega
          have hnot_q_dvd_d : ((d : ℤ) : ZMod q) ≠ 0 := by
            rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
            exact fun h => hdq ((hdprime.dvd_iff_eq hq.ne_one).mp h)
          have hsq : (legendreSym q (d : ℤ)) ^ 2 = 1 := legendreSym.sq_one q hnot_q_dvd_d
          have hqr : legendreSym d ((q ^ (2 * r + 1) : ℕ) : ℤ) = legendreSym q (d : ℤ) := by
            rw [Nat.cast_pow, legendreSym_pow, qr_one_mod_four hq hdprime hq4 hd2,
              pow_add, pow_mul, pow_one, hsq, one_pow, one_mul]
          rw [beta_eq_legendre hdprime hm_mod, hqr]
          ring
        rw [hrew, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        have hb1 := single_twist_bound hC0 hTw hp hp_mod D hD
        have hb2 := double_twist_bound hC0 hTw hp hp_mod hq hqp_ne hq_cop hq4 D hD
        have hq_le : q ≤ D ^ 5 :=
          (Nat.le_self_pow (by omega : 2 * r + 1 ≠ 0) q).trans hm_le
        have hqR : (q : ℝ) ≤ (D : ℝ) ^ 5 := by exact_mod_cast hq_le
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
        have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hlog1 : Real.log (36960 * (p : ℝ) * (D : ℝ)) ≤
            Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6) := by
          apply Real.log_le_log (by positivity)
          have hd6 : (D : ℝ) ≤ (D : ℝ) ^ 6 := by
            exact_mod_cast Nat.le_self_pow (by norm_num : 6 ≠ 0) D
          calc
            36960 * (p : ℝ) * (D : ℝ) ≤ (36960 * (p : ℝ)) * (D : ℝ) ^ 6 :=
              mul_le_mul_of_nonneg_left hd6 (by positivity)
            _ = 36960 * (p : ℝ) * (D : ℝ) ^ 6 := by ring
        have hlog2 : Real.log (36960 * ((p * q : ℕ) : ℝ) * (D : ℝ)) ≤
            Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6) := by
          have hpq_pos : 0 < 36960 * ((p * q : ℕ) : ℝ) * (D : ℝ) := by
            push_cast
            positivity
          apply Real.log_le_log hpq_pos
          push_cast
          calc
            36960 * ((p : ℝ) * (q : ℝ)) * (D : ℝ)
              = (36960 * (p : ℝ) * (D : ℝ)) * (q : ℝ) := by ring
            _ ≤ (36960 * (p : ℝ) * (D : ℝ)) * (D : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left hqR (by positivity)
            _ = 36960 * (p : ℝ) * (D : ℝ) ^ 6 := by ring
        have hlog1_nn : 0 ≤ Real.log (36960 * (p : ℝ) * (D : ℝ)) :=
          Real.log_nonneg (by nlinarith)
        have hlog2_nn : 0 ≤ Real.log (36960 * ((p * q : ℕ) : ℝ) * (D : ℝ)) := by
          apply Real.log_nonneg
          have h1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) :=
            by exact_mod_cast Nat.mul_pos hp.pos hq.pos
          nlinarith
        have hsq1 : (Real.log (36960 * (p : ℝ) * (D : ℝ))) ^ 2 ≤
            (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 :=
          pow_le_pow_left₀ hlog1_nn hlog1 2
        have hsq2 : (Real.log (36960 * ((p * q : ℕ) : ℝ) * (D : ℝ))) ^ 2 ≤
            (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 :=
          pow_le_pow_left₀ hlog2_nn hlog2 2
        have hb1' : |∑ d ∈ auxPrimes D,
            (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d| ≤
            (C0 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 :=
          hb1.trans (mul_le_mul_of_nonneg_left hsq1 (by positivity))
        have hb2' : |∑ d ∈ auxPrimes D,
            (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
              ArithmeticFunction.vonMangoldt d| ≤
            (C0 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 :=
          hb2.trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
        have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by linarith)
        calc
          |-(∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) +
              (∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
                ArithmeticFunction.vonMangoldt d)|
            ≤ |∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d| +
              |∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
                ArithmeticFunction.vonMangoldt d| := by
              simpa only [abs_neg] using abs_add_le
                (-(∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d))
                (∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * (legendreSym q (d : ℤ) : ℝ) *
                  ArithmeticFunction.vonMangoldt d)
          _ ≤ B := by dsimp [B]; linarith
    · have hz : innerSum p D m = 0 := by
        unfold innerSum
        apply Finset.sum_eq_zero
        intro d _
        unfold beta
        simp only [hm_mod, ite_true, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp,
          zero_mul, mul_zero]
      rw [hz, abs_zero]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hB_nn
  · have hz : innerSum p D m = 0 := by
      unfold innerSum
      apply Finset.sum_eq_zero
      intro d _
      unfold beta
      simp only [hm_mod, ite_false, mul_zero]
    rw [hz, abs_zero]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hB_nn

theorem log_le_sixteen_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 16 * y ^ (1 / 16 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have h := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 16)
  linarith

theorem harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1 hk0)
      rw [Real.log_div hk1.ne' hk0.ne'] at hlog
      have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (((k + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast
        field_simp [hk0.ne']
        ring
      linarith
    linarith

theorem odd_powers_tail_le {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (((p ^ (2 * r + 1) : ℕ) : ℝ))⁻¹) ≤
      1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  let t (M : ℕ) : ℝ := (1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1))) * (1 - 1 / ((p : ℝ) ^ 2) ^ M)
  have heq (M : ℕ) :
      (∑ r ∈ Finset.Icc 1 M, (((p ^ (2 * r + 1) : ℕ) : ℝ))⁻¹) = t M := by
    induction M with
    | zero =>
      simp [t]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      dsimp [t]
      push_cast
      have hpk : ((p : ℝ) ^ 2) ^ k ≠ 0 := pow_ne_zero k (by positivity)
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, pow_add, pow_mul, ← one_div]
      field_simp [hp0.ne', hp2.ne', hpk]
      ring
  rw [heq N]
  dsimp [t]
  have hnn : 0 ≤ 1 / ((p : ℝ) ^ 2) ^ N := by positivity
  have hle1 : 1 - 1 / ((p : ℝ) ^ 2) ^ N ≤ 1 := by linarith
  calc
    (1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1))) * (1 - 1 / ((p : ℝ) ^ 2) ^ N)
      ≤ (1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1))) * 1 :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = 1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := mul_one _

theorem abs_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    |∑ a ∈ s, f a| ≤ ∑ a ∈ s, |f a| := by
  simpa only [Real.norm_eq_abs] using norm_sum_le s f

theorem exists_untwisted_auxPrimes_bound {C1 : ℝ}
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C1 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ D : ℕ, 2 ≤ D →
      |(∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) - c0 * (D : ℝ)| ≤
        (C1 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2 := by
  have hφnat : 0 < Nat.totient 18480 := Nat.totient_pos.mpr (by norm_num)
  refine ⟨1 / (Nat.totient 18480 : ℝ), div_pos one_pos (by exact_mod_cast hφnat), ?_⟩
  intro D hD
  have h := untwisted_auxPrimes_bound hAP D hD
  have heq : (D : ℝ) / (Nat.totient 18480 : ℝ) = (1 / (Nat.totient 18480 : ℝ)) * (D : ℝ) := by
    ring
  rwa [← heq]

theorem logD_ge_one {D : ℕ} (hD : 4 ≤ D) : 1 ≤ Real.log (D : ℝ) := by
  have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hlog2
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact hlog4.trans (Real.log_le_log (by norm_num) hDR)

theorem H_bounds {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 ≤ H x m ∧ H x m ≤ (m : ℝ)⁻¹ := by
  unfold H
  exact ⟨le_max_left _ _,
    max_le (inv_nonneg.mpr (Nat.cast_nonneg m)) (sub_le_self _ (inv_nonneg.mpr hx.le))⟩

def isDiag (p m : ℕ) : Prop := ∃ r : ℕ, m = p ^ (2 * r + 1)

def diagSet (p N : ℕ) [DecidablePred (isDiag p)] : Finset ℕ :=
  (Finset.Icc 1 N).filter (isDiag p)

def offSet (p N : ℕ) [DecidablePred (isDiag p)] : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => ¬ isDiag p m)

noncomputable def outerDoubleSum (w : ℕ → ℝ) (p : ℕ) [Fact p.Prime] (D : ℕ) : ℝ :=
  ∑ d ∈ auxPrimes D,
    (-(legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) *
      (∑ m ∈ Finset.Icc 1 (D ^ 5), (w m - 1) * beta 18480 d m * H ((D ^ 5 : ℕ) : ℝ) m)

theorem outerDoubleSum_eq_split (w : ℕ → ℝ) (p : ℕ) [Fact p.Prime] (D : ℕ)
    [DecidablePred (isDiag p)] :
    outerDoubleSum w p D =
      (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m) +
      (∑ m ∈ offSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m) := by
  have hswap : outerDoubleSum w p D =
      ∑ m ∈ Finset.Icc 1 (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m := by
    unfold outerDoubleSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    unfold innerSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hswap]
  unfold diagSet offSet
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (D ^ 5)) (isDiag p) _).symm

theorem outerDoubleSum_le (w : ℕ → ℝ) {K : ℝ} (hK : 0 < K)
    (hBound : ∀ d : ℕ, d.Prime → d % 18480 = 9239 →
      ∀ x : ℝ, 2 ≤ x →
        |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta 18480 d m * H x m| ≤
          K * (d : ℝ) ^ 2 / x ^ (3 / 4 : ℝ))
    (p : ℕ) [Fact p.Prime] {D : ℕ} (hD36 : 36960 ≤ D) :
    |outerDoubleSum w p D| ≤ 32 * K * (D : ℝ) ^ (3 / 4 : ℝ) := by
  have hD2 : 2 ≤ D := by omega
  have hDR : (36960 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD36
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by linarith
  let x : ℝ := ((D ^ 5 : ℕ) : ℝ)
  have hx_eq : x = (D : ℝ) ^ 5 := by dsimp [x]; push_cast; rfl
  have hx2 : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast (le_trans hD2 (Nat.le_self_pow (by norm_num : 5 ≠ 0) D))
  have hx_pos : 0 < x := by linarith
  have hfloor : ⌊x⌋₊ = D ^ 5 := Nat.floor_natCast (D ^ 5)
  have hlogD_rpow : Real.log (D : ℝ) ≤ 16 * (D : ℝ) ^ (1 / 16 : ℝ) :=
    log_le_sixteen_rpow hD1
  have hcard : ((auxPrimes D).card : ℝ) ≤ 2 * (D : ℝ) := by
    have hc : (auxPrimes D).card ≤ D + 1 :=
      (Finset.card_le_card (Finset.filter_subset _ (Finset.range (D + 1)))).trans (by simp)
    have hcR : ((auxPrimes D).card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hD3_le : (D : ℝ) ^ 3 ≤ x ^ (3 / 4 : ℝ) := by
    rw [hx_eq, ← Real.rpow_natCast (D : ℝ) 3, ← Real.rpow_natCast (D : ℝ) 5,
      ← Real.rpow_mul hD_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  unfold outerDoubleSum
  calc
    |∑ d ∈ auxPrimes D,
        (-(legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) *
          (∑ m ∈ Finset.Icc 1 (D ^ 5), (w m - 1) * beta 18480 d m * H x m)|
      ≤ ∑ d ∈ auxPrimes D,
          |(-(legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) *
            (∑ m ∈ Finset.Icc 1 (D ^ 5), (w m - 1) * beta 18480 d m * H x m)| :=
        abs_sum_le _ _
    _ ≤ ∑ _d ∈ auxPrimes D, Real.log (D : ℝ) * (K * (D : ℝ) ^ 2 / x ^ (3 / 4 : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd_rg, hd_pr, hd_md⟩ := Finset.mem_filter.mp hd
      have hd_le : (d : ℝ) ≤ (D : ℝ) :=
        by exact_mod_cast (show d ≤ D by have := Finset.mem_range.mp hd_rg; omega)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hleg : |(legendreSym p (d : ℤ) : ℝ)| ≤ 1 := abs_legendreSym_le_one p (d : ℤ)
      have hvm : ArithmeticFunction.vonMangoldt d ≤ Real.log (D : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hd_pr.pos) hd_le)
      have h1 : |(legendreSym p (d : ℤ) : ℝ)| * ArithmeticFunction.vonMangoldt d ≤
          Real.log (D : ℝ) :=
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hleg).trans hvm
      have hb := hBound d hd_pr hd_md x hx2
      rw [hfloor] at hb
      have hd2 : (d : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2
      have hb' : |∑ m ∈ Finset.Icc 1 (D ^ 5), (w m - 1) * beta 18480 d m * H x m| ≤
          K * (D : ℝ) ^ 2 / x ^ (3 / 4 : ℝ) :=
        hb.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd2 hK.le) (by positivity))
      exact mul_le_mul h1 hb' (abs_nonneg _) hlogD_nn
    _ = ((auxPrimes D).card : ℝ) * (Real.log (D : ℝ) * (K * (D : ℝ) ^ 2 / x ^ (3 / 4 : ℝ))) := by
      simp
    _ ≤ (2 * (D : ℝ)) * (Real.log (D : ℝ) * (K * (D : ℝ) ^ 2 / x ^ (3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * K * Real.log (D : ℝ) * ((D : ℝ) ^ 3 / x ^ (3 / 4 : ℝ)) := by ring
    _ ≤ 2 * K * Real.log (D : ℝ) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_one (by positivity)).mpr hD3_le
    _ = (2 * K) * Real.log (D : ℝ) := by ring
    _ ≤ (2 * K) * (16 * (D : ℝ) ^ (1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogD_rpow (by positivity)
    _ = 32 * K * (D : ℝ) ^ (1 / 16 : ℝ) := by ring
    _ ≤ 32 * K * (D : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
        (by positivity)

theorem offSet_sum_le {w : ℕ → ℝ} (hw_abs : ∀ m, |w m - 1| ≤ 1)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {p D : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1) (hD_min : max p 36960 ≤ D)
    [DecidablePred (isDiag p)] :
    have : Fact p.Prime := ⟨hp⟩
    |∑ m ∈ offSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m| ≤
      30 * (128 * (C0 + 1) + 1) * 65536 * (D : ℝ) ^ (3 / 4 : ℝ) := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have hDp : p ≤ D := (le_max_left p 36960).trans hD_min
  have hD36 : 36960 ≤ D := (le_max_right p 36960).trans hD_min
  have hD2 : 2 ≤ D := by omega
  have hDR : (36960 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD36
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpD : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDp
  have hN_cast : ((D ^ 5 : ℕ) : ℝ) = (D : ℝ) ^ 5 := by push_cast; rfl
  have hx_pos : (0 : ℝ) < ((D ^ 5 : ℕ) : ℝ) := by rw [hN_cast]; positivity
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := logD_ge_one (by omega)
  have hlogD_rpow : Real.log (D : ℝ) ≤ 16 * (D : ℝ) ^ (1 / 16 : ℝ) :=
    log_le_sixteen_rpow hD1
  have hlogD4 : (Real.log (D : ℝ)) ^ 4 ≤ 65536 * (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ (by linarith) hlogD_rpow 4
    have he : ((D : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
      norm_num
    rw [mul_pow, he] at h
    linarith
  have hsqrt_mul : Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD_pos]
    norm_num
  let B0 := 2 * (C0 + 1) * Real.sqrt (D : ℝ) *
    (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 + Real.log (D : ℝ)
  have hlog8 : Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6) ≤ 8 * Real.log (D : ℝ) := by
    have h36p : 36960 * (p : ℝ) ≤ (D : ℝ) * (D : ℝ) :=
      mul_le_mul hDR hpD (by positivity) hD_pos.le
    have hle8 : 36960 * (p : ℝ) * (D : ℝ) ^ 6 ≤ (D : ℝ) ^ 8 := by
      calc
        36960 * (p : ℝ) * (D : ℝ) ^ 6 ≤ ((D : ℝ) * (D : ℝ)) * (D : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right h36p (by positivity)
        _ = (D : ℝ) ^ 8 := by ring
    calc
      Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6) ≤ Real.log ((D : ℝ) ^ 8) :=
        Real.log_le_log (by positivity) hle8
      _ = 8 * Real.log (D : ℝ) := by rw [Real.log_pow]; norm_num
  have hB0_le : B0 ≤ (128 * (C0 + 1) + 1) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
    dsimp [B0]
    have hnn : 0 ≤ Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (by linarith : (1 : ℝ) ≤ 36960 * (p : ℝ)) (one_le_pow₀ hD1))
    have hsq : (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 ≤
        64 * (Real.log (D : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ hnn hlog8 2
      linarith
    have hsqrt1 : 1 ≤ Real.sqrt (D : ℝ) := Real.one_le_sqrt.mpr hD1
    have h1 : 2 * (C0 + 1) * Real.sqrt (D : ℝ) *
        (Real.log (36960 * (p : ℝ) * (D : ℝ) ^ 6)) ^ 2 ≤
        128 * (C0 + 1) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ 2 * (C0 + 1) * Real.sqrt (D : ℝ) by positivity)
      linarith
    have h2 : Real.log (D : ℝ) ≤ Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      have h1s : 1 ≤ Real.sqrt (D : ℝ) * Real.log (D : ℝ) :=
        one_le_mul_of_one_le_of_one_le hsqrt1 hlogD_ge1
      calc
        Real.log (D : ℝ) = 1 * Real.log (D : ℝ) := (one_mul _).symm
        _ ≤ (Real.sqrt (D : ℝ) * Real.log (D : ℝ)) * Real.log (D : ℝ) :=
          mul_le_mul_of_nonneg_right h1s (by linarith)
        _ = Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by ring
    linarith
  have hharm : (∑ m ∈ Finset.Icc 1 (D ^ 5), (m : ℝ)⁻¹) ≤ 6 * Real.log (D : ℝ) := by
    have hN1 : 1 ≤ D ^ 5 := Nat.one_le_pow 5 D (by omega)
    calc
      (∑ m ∈ Finset.Icc 1 (D ^ 5), (m : ℝ)⁻¹) ≤ 1 + Real.log ((D ^ 5 : ℕ) : ℝ) :=
        harmonic_le_one_add_log (D ^ 5) hN1
      _ = 1 + 5 * Real.log (D : ℝ) := by
        rw [hN_cast, Real.log_pow]
        norm_num
      _ ≤ 6 * Real.log (D : ℝ) := by linarith
  have hB0_nn : 0 ≤ B0 := by dsimp [B0]; positivity
  calc
    |∑ m ∈ offSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m|
      ≤ ∑ m ∈ offSet p (D ^ 5),
          |(w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m| := abs_sum_le _ _
    _ ≤ ∑ m ∈ offSet p (D ^ 5), (5 * Real.log (D : ℝ) * B0) * (m : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hmI, hmoff⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
      have hHb := H_bounds hx_pos m
      rw [abs_mul, abs_mul, abs_of_nonneg hHb.1]
      have hioff := innerSum_off_le hC0 hTw hp hp_mod hD2 hmN hmoff
      have hmR : (m : ℝ) ≤ (D : ℝ) ^ 5 := by
        rw [← hN_cast]
        exact_mod_cast hmN
      have hvm_le : ArithmeticFunction.vonMangoldt m ≤ 5 * Real.log (D : ℝ) := by
        calc
          ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log ((D : ℝ) ^ 5) :=
            Real.log_le_log (by exact_mod_cast hm1) hmR
          _ = 5 * Real.log (D : ℝ) := by rw [Real.log_pow]; norm_num
      have hi' : |innerSum p D m| ≤ 5 * Real.log (D : ℝ) * B0 :=
        hioff.trans (mul_le_mul_of_nonneg_right hvm_le hB0_nn)
      have hwh : |w m - 1| * H ((D ^ 5 : ℕ) : ℝ) m ≤ (m : ℝ)⁻¹ :=
        (mul_le_of_le_one_left hHb.1 (hw_abs m)).trans hHb.2
      calc
        (|w m - 1| * H ((D ^ 5 : ℕ) : ℝ) m) * |innerSum p D m|
          ≤ (m : ℝ)⁻¹ * (5 * Real.log (D : ℝ) * B0) :=
            mul_le_mul hwh hi' (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg m))
        _ = (5 * Real.log (D : ℝ) * B0) * (m : ℝ)⁻¹ := by ring
    _ ≤ ∑ m ∈ Finset.Icc 1 (D ^ 5), (5 * Real.log (D : ℝ) * B0) * (m : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (mul_nonneg (by linarith) hB0_nn)
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
    _ = (5 * Real.log (D : ℝ) * B0) * (∑ m ∈ Finset.Icc 1 (D ^ 5), (m : ℝ)⁻¹) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (5 * Real.log (D : ℝ) *
          ((128 * (C0 + 1) + 1) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2)) *
        (6 * Real.log (D : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hB0_le (by linarith)
      · exact hharm
      · exact Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      · positivity
    _ = 30 * (128 * (C0 + 1) + 1) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 4 := by ring
    _ ≤ 30 * (128 * (C0 + 1) + 1) * Real.sqrt (D : ℝ) * (65536 * (D : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogD4 (by positivity)
    _ = 30 * (128 * (C0 + 1) + 1) * 65536 *
          (Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 30 * (128 * (C0 + 1) + 1) * 65536 * (D : ℝ) ^ (3 / 4 : ℝ) := by rw [hsqrt_mul]

theorem ps_diff_lower {C0 C1 c0 CA : ℝ} (hC0 : 0 < C0) (hC1 : 0 < C1) (hc0 : 0 < c0)
    (hCA : (C1 + C0 + 2) * 2304 = CA)
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hUntw : ∀ D : ℕ, 2 ≤ D →
      |(∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) - c0 * (D : ℝ)| ≤
        (C1 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2)
    {p D : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1)
    (hD_min : max p 36960 ≤ D) (hD_large : (2 * CA / c0) ^ 4 ≤ (D : ℝ)) :
    have : Fact p.Prime := ⟨hp⟩
    (c0 / 2) * (D : ℝ) ≤
      (∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
        (∑ d ∈ auxPrimes D,
          (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have hDp : p ≤ D := (le_max_left p 36960).trans hD_min
  have hD36 : 36960 ≤ D := (le_max_right p 36960).trans hD_min
  have hD2 : 2 ≤ D := by omega
  have hDR : (36960 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD36
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpD : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDp
  have hlogD_ge1 : 1 ≤ Real.log (D : ℝ) := logD_ge_one (by omega)
  have hlogD_rpow : Real.log (D : ℝ) ≤ 16 * (D : ℝ) ^ (1 / 16 : ℝ) :=
    log_le_sixteen_rpow hD1
  have hlogD2 : (Real.log (D : ℝ)) ^ 2 ≤ 256 * (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ (by linarith) hlogD_rpow 2
    have he : ((D : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (D : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
      norm_num
    have hle : (D : ℝ) ^ (1 / 8 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    rw [mul_pow, he] at h
    linarith
  have hsqrt_mul : Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD_pos]
    norm_num
  have hu0 := hUntw D hD2
  have hs1 := single_twist_bound hC0 hTw hp hp_mod D hD2
  have hlog36 : Real.log (36960 * (D : ℝ)) ≤ 2 * Real.log (D : ℝ) := by
    have hle : 36960 * (D : ℝ) ≤ (D : ℝ) ^ 2 := by
      calc 36960 * (D : ℝ) ≤ (D : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hDR hD_pos.le
        _ = (D : ℝ) ^ 2 := (sq _).symm
    calc
      Real.log (36960 * (D : ℝ)) ≤ Real.log ((D : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (D : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog36p : Real.log (36960 * (p : ℝ) * (D : ℝ)) ≤ 3 * Real.log (D : ℝ) := by
    have hle : 36960 * (p : ℝ) * (D : ℝ) ≤ (D : ℝ) ^ 3 := by
      calc
        36960 * (p : ℝ) * (D : ℝ) ≤ ((D : ℝ) * (D : ℝ)) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hDR hpD (by positivity) hD_pos.le) hD_pos.le
        _ = (D : ℝ) ^ 3 := by ring
    calc
      Real.log (36960 * (p : ℝ) * (D : ℝ)) ≤ Real.log ((D : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hle
      _ = 3 * Real.log (D : ℝ) := by rw [Real.log_pow]; norm_num
  have hsq_u : (Real.log (36960 * (D : ℝ))) ^ 2 ≤ 4 * (Real.log (D : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog36 2
    linarith
  have hsq_s : (Real.log (36960 * (p : ℝ) * (D : ℝ))) ^ 2 ≤ 9 * (Real.log (D : ℝ)) ^ 2 := by
    have hnn := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 36960 * (p : ℝ)) hD1)
    have h := pow_le_pow_left₀ hnn hlog36p 2
    linarith
  have hP0_low : c0 * (D : ℝ) -
      (C1 + 1) * Real.sqrt (D : ℝ) * (4 * (Real.log (D : ℝ)) ^ 2) ≤
      ∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d := by
    have h1 := (abs_le.mp hu0).1
    have h2 := mul_le_mul_of_nonneg_left hsq_u
      (show 0 ≤ (C1 + 1) * Real.sqrt (D : ℝ) by positivity)
    linarith
  have hS1_up : (∑ d ∈ auxPrimes D,
      (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d) ≤
      (C0 + 1) * Real.sqrt (D : ℝ) * (9 * (Real.log (D : ℝ)) ^ 2) := by
    have h1 := le_abs_self
      (∑ d ∈ auxPrimes D, (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d)
    have h2 := mul_le_mul_of_nonneg_left hsq_s
      (show 0 ≤ (C0 + 1) * Real.sqrt (D : ℝ) by positivity)
    linarith [hs1]
  have herr : (C1 + 1) * Real.sqrt (D : ℝ) * (4 * (Real.log (D : ℝ)) ^ 2) +
      (C0 + 1) * Real.sqrt (D : ℝ) * (9 * (Real.log (D : ℝ)) ^ 2) ≤
      CA * (D : ℝ) ^ (3 / 4 : ℝ) := by
    have hX : 0 ≤ Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by positivity
    calc
      (C1 + 1) * Real.sqrt (D : ℝ) * (4 * (Real.log (D : ℝ)) ^ 2) +
          (C0 + 1) * Real.sqrt (D : ℝ) * (9 * (Real.log (D : ℝ)) ^ 2)
        = (4 * C1 + 9 * C0 + 13) * (Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) := by ring
      _ ≤ ((C1 + C0 + 2) * 9) * (Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = ((C1 + C0 + 2) * 9) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by ring
      _ ≤ ((C1 + C0 + 2) * 9) * Real.sqrt (D : ℝ) * (256 * (D : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogD2 (by positivity)
      _ = ((C1 + C0 + 2) * 2304) * (Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = CA * (D : ℝ) ^ (3 / 4 : ℝ) := by rw [hCA, hsqrt_mul]
  have hu_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hu3 : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (D : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hu4 : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (D : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hu_ge : 2 * CA / c0 ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 4 ≠ 0)
    rw [hu4] at hpow
    linarith
  have hCA_u : CA * (D : ℝ) ^ (3 / 4 : ℝ) ≤ (c0 / 2) * (D : ℝ) := by
    have h1 : CA ≤ (c0 / 2) * (D : ℝ) ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ hc0).mp hu_ge
      linarith
    calc
      CA * (D : ℝ) ^ (3 / 4 : ℝ)
        = CA * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by rw [← hu3]
      _ ≤ ((c0 / 2) * (D : ℝ) ^ (1 / 4 : ℝ)) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (c0 / 2) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = (c0 / 2) * (D : ℝ) := by rw [hu4]
  linarith

theorem pinch_at_D {w : ℕ → ℝ} (hw_abs : ∀ m, |w m - 1| ≤ 1)
    {K C0 C1 c0 CA CB : ℝ} (hK : 0 < K) (hC0 : 0 < C0) (hC1 : 0 < C1) (hc0 : 0 < c0)
    (hCA : (C1 + C0 + 2) * 2304 = CA)
    (hCB : 32 * K + 30 * (128 * (C0 + 1) + 1) * 65536 = CB)
    (hBound : ∀ d : ℕ, d.Prime → d % 18480 = 9239 →
      ∀ x : ℝ, 2 ≤ x →
        |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta 18480 d m * H x m| ≤
          K * (d : ℝ) ^ 2 / x ^ (3 / 4 : ℝ))
    (hTw : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖GoldbachProgression.twistedVonMangoldt χ X -
          GoldbachProgression.principalMainTerm χ X‖ ≤
        C0 * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hUntw : ∀ D : ℕ, 2 ≤ D →
      |(∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) - c0 * (D : ℝ)| ≤
        (C1 + 1) * Real.sqrt (D : ℝ) * (Real.log (36960 * (D : ℝ))) ^ 2)
    {p D : ℕ} (hp : p.Prime) (hp_mod : p % 18480 = 1)
    (hD_min : max p 36960 ≤ D) (hD_large : (2 * CA / c0) ^ 4 ≤ (D : ℝ))
    [DecidablePred (isDiag p)] :
    |w p - 1| - 1 / ((p : ℝ) ^ 2 - 1) ≤
      (p : ℝ) * (2 * CB / (Real.log (p : ℝ) * c0) + 1) / (D : ℝ) ^ (1 / 4 : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hDp : p ≤ D := (le_max_left p 36960).trans hD_min
  have hD36 : 36960 ≤ D := (le_max_right p 36960).trans hD_min
  have hDR : (36960 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD36
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by linarith
  have hp2_nat : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2_nat
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hCB_pos : 0 < CB := by rw [← hCB]; positivity
  have hu_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hu1 : 1 ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    calc (1 : ℝ) = (D : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hu3 : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (D : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hu4 : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (D : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hN_cast : ((D ^ 5 : ℕ) : ℝ) = (D : ℝ) ^ 5 := by push_cast; rfl
  have hx_pos : (0 : ℝ) < ((D ^ 5 : ℕ) : ℝ) := by rw [hN_cast]; positivity
  have hW_outer : |outerDoubleSum w p D| ≤ 32 * K * (D : ℝ) ^ (3 / 4 : ℝ) :=
    outerDoubleSum_le w hK hBound p hD36
  have hoff_bound :
      |∑ m ∈ offSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m| ≤
        30 * (128 * (C0 + 1) + 1) * 65536 * (D : ℝ) ^ (3 / 4 : ℝ) :=
    offSet_sum_le hw_abs hC0 hTw hp hp_mod hD_min
  have hPS_lower := ps_diff_lower hC0 hC1 hc0 hCA hTw hUntw hp hp_mod hD_min hD_large
  have hsplit_m := outerDoubleSum_eq_split w p D
  have hdiag_eq :
      (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m) =
        Real.log (p : ℝ) *
          ((∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
            (∑ d ∈ auxPrimes D,
              (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d)) *
          (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨_, r, rfl⟩ := Finset.mem_filter.mp hm
    rw [innerSum_diag_eq hp hp_mod D r]
    ring
  have hSd_upper :
      |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| ≤
        (2 * CB / (Real.log (p : ℝ) * c0)) / (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 :
        Real.log (p : ℝ) *
          ((∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
            (∑ d ∈ auxPrimes D,
              (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d)) *
          (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m) =
        outerDoubleSum w p D -
          (∑ m ∈ offSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m) := by
      linarith [hsplit_m, hdiag_eq]
    have hPS_nn := le_trans (show (0 : ℝ) ≤ (c0 / 2) * (D : ℝ) by positivity) hPS_lower
    have h2 :
        Real.log (p : ℝ) *
          ((∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
            (∑ d ∈ auxPrimes D,
              (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d)) *
          |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| ≤
        CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      have habs := congrArg abs h1
      rw [abs_mul, abs_mul, abs_of_pos hlogp, abs_of_nonneg hPS_nn] at habs
      rw [habs]
      calc
        |outerDoubleSum w p D -
            (∑ m ∈ offSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m)|
          ≤ |outerDoubleSum w p D| +
              |∑ m ∈ offSet p (D ^ 5),
                (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m * innerSum p D m| := abs_sub _ _
        _ ≤ 32 * K * (D : ℝ) ^ (3 / 4 : ℝ) +
            30 * (128 * (C0 + 1) + 1) * 65536 * (D : ℝ) ^ (3 / 4 : ℝ) :=
          (add_le_add hW_outer hoff_bound)
        _ = (32 * K + 30 * (128 * (C0 + 1) + 1) * 65536) * (D : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ = CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by rw [hCB, hu3]
    have hle :
        Real.log (p : ℝ) * ((c0 / 2) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ≤
          Real.log (p : ℝ) *
            ((∑ d ∈ auxPrimes D, ArithmeticFunction.vonMangoldt d) -
              (∑ d ∈ auxPrimes D,
                (legendreSym p (d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt d)) :=
      mul_le_mul_of_nonneg_left (by rwa [hu4]) hlogp.le
    have h3 :
        Real.log (p : ℝ) * (c0 / 2) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 *
          |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| ≤
        CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      calc
        Real.log (p : ℝ) * (c0 / 2) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 *
            |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m|
          = (Real.log (p : ℝ) * ((c0 / 2) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4)) *
              |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ ≤ CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := h2
    rw [div_div]
    apply (le_div_iff₀ (show 0 < Real.log (p : ℝ) * c0 * (D : ℝ) ^ (1 / 4 : ℝ) by positivity)).mpr
    have h4 :
        |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| *
          (Real.log (p : ℝ) * c0 * (D : ℝ) ^ (1 / 4 : ℝ)) *
          ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 ≤
        2 * CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      calc
        |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| *
            (Real.log (p : ℝ) * c0 * (D : ℝ) ^ (1 / 4 : ℝ)) *
            ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3
          = 2 * (Real.log (p : ℝ) * (c0 / 2) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 *
              |∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m|) := by ring
        _ ≤ 2 * (CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3) := by linarith
        _ = 2 * CB * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by ring
    exact le_of_mul_le_mul_right h4 (by positivity : 0 < ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 3)
  have hp_le_N : p ≤ D ^ 5 := hDp.trans (Nat.le_self_pow (by norm_num : 5 ≠ 0) D)
  have hp_mem : p ∈ diagSet p (D ^ 5) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le_N⟩, ⟨0, by simp⟩⟩
  have hSd_split :
      (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m) =
        (w p - 1) * H ((D ^ 5 : ℕ) : ℝ) p +
          ∑ m ∈ (diagSet p (D ^ 5)).erase p, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m := by
    calc
      (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m)
        = ∑ m ∈ insert p ((diagSet p (D ^ 5)).erase p), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m :=
          congrArg (fun s => ∑ m ∈ s, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m)
            (Finset.insert_erase hp_mem).symm
      _ = (w p - 1) * H ((D ^ 5 : ℕ) : ℝ) p +
            ∑ m ∈ (diagSet p (D ^ 5)).erase p, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m :=
          Finset.sum_insert (fun h => (Finset.mem_erase.mp h).1 rfl)
  have hH_at_p : H ((D ^ 5 : ℕ) : ℝ) p = (p : ℝ)⁻¹ - (((D ^ 5 : ℕ) : ℝ))⁻¹ := by
    unfold H
    have hpx : (p : ℝ) ≤ ((D ^ 5 : ℕ) : ℝ) := by exact_mod_cast hp_le_N
    exact max_eq_right (sub_nonneg.mpr (inv_anti₀ hp0 hpx))
  have htail_le :
      |∑ m ∈ (diagSet p (D ^ 5)).erase p, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| ≤
        1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := by
    have hsub : (diagSet p (D ^ 5)).erase p ⊆
        (Finset.Icc 1 (D ^ 5)).image (fun r => p ^ (2 * r + 1)) := by
      intro m hm
      obtain ⟨hm_ne, hm_diag⟩ := Finset.mem_erase.mp hm
      obtain ⟨hmI, r, rfl⟩ := Finset.mem_filter.mp hm_diag
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hm_ne
      have hrN : r ≤ D ^ 5 := by
        have hlt : 2 * r + 1 < p ^ (2 * r + 1) := Nat.lt_pow_self hp.one_lt
        have hmN := (Finset.mem_Icc.mp hmI).2
        omega
      exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hrN⟩, rfl⟩
    have hinj : Function.Injective (fun r : ℕ => p ^ (2 * r + 1)) := by
      intro r1 r2 heq
      have := Nat.pow_right_injective hp.two_le heq
      omega
    calc
      |∑ m ∈ (diagSet p (D ^ 5)).erase p, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m|
        ≤ ∑ m ∈ (diagSet p (D ^ 5)).erase p,
            |(w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m| := abs_sum_le _ _
      _ ≤ ∑ m ∈ (diagSet p (D ^ 5)).erase p, (m : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro m _
        have hHb := H_bounds hx_pos m
        rw [abs_mul, abs_of_nonneg hHb.1]
        exact (mul_le_of_le_one_left hHb.1 (hw_abs m)).trans hHb.2
      _ ≤ ∑ m ∈ (Finset.Icc 1 (D ^ 5)).image (fun r => p ^ (2 * r + 1)), (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ∑ r ∈ Finset.Icc 1 (D ^ 5), (((p ^ (2 * r + 1) : ℕ) : ℝ))⁻¹ :=
        Finset.sum_image (fun r1 _ r2 _ h => hinj h)
      _ ≤ 1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := odd_powers_tail_le hp2_nat (D ^ 5)
  have hx_inv_le : |(w p - 1) * (((D ^ 5 : ℕ) : ℝ))⁻¹| ≤ 1 / (D : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    have h1 : |w p - 1| * (((D ^ 5 : ℕ) : ℝ))⁻¹ ≤ (((D ^ 5 : ℕ) : ℝ))⁻¹ :=
      mul_le_of_le_one_left (inv_nonneg.mpr hx_pos.le) (hw_abs p)
    have hux : (D : ℝ) ^ (1 / 4 : ℝ) ≤ ((D ^ 5 : ℕ) : ℝ) := by
      have hu19 : 1 ≤ ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 19 := one_le_pow₀ hu1
      calc (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (D : ℝ) ^ (1 / 4 : ℝ) * ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 19 :=
          mul_le_mul_of_nonneg_left hu19 hu_pos.le
        _ = (((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ^ 5 := by ring
        _ = (D : ℝ) ^ 5 := by rw [hu4]
        _ = ((D ^ 5 : ℕ) : ℝ) := hN_cast.symm
    rw [one_div]
    exact h1.trans (inv_anti₀ hu_pos hux)
  have hmain_id : (w p - 1) * (p : ℝ)⁻¹ =
      (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m) +
        (w p - 1) * (((D ^ 5 : ℕ) : ℝ))⁻¹ -
        ∑ m ∈ (diagSet p (D ^ 5)).erase p, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m := by
    rw [hSd_split, hH_at_p]
    ring
  have hmain_abs : |w p - 1| * (p : ℝ)⁻¹ ≤
      (2 * CB / (Real.log (p : ℝ) * c0) + 1) / (D : ℝ) ^ (1 / 4 : ℝ) +
        1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := by
    have habs := congrArg abs hmain_id
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp0)] at habs
    have htri1 := abs_sub
      ((∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m) +
        (w p - 1) * (((D ^ 5 : ℕ) : ℝ))⁻¹)
      (∑ m ∈ (diagSet p (D ^ 5)).erase p, (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m)
    have htri2 := abs_add_le
      (∑ m ∈ diagSet p (D ^ 5), (w m - 1) * H ((D ^ 5 : ℕ) : ℝ) m)
      ((w p - 1) * (((D ^ 5 : ℕ) : ℝ))⁻¹)
    have hadd_div :
        (2 * CB / (Real.log (p : ℝ) * c0)) / (D : ℝ) ^ (1 / 4 : ℝ) +
          1 / (D : ℝ) ^ (1 / 4 : ℝ) =
        (2 * CB / (Real.log (p : ℝ) * c0) + 1) / (D : ℝ) ^ (1 / 4 : ℝ) :=
      (add_div _ _ _).symm
    linarith
  have hp2_pos : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmain_abs hp0.le
  have hlhs : (p : ℝ) * (|w p - 1| * (p : ℝ)⁻¹) = |w p - 1| := by
    field_simp [hp0.ne']
  have hrhs : (p : ℝ) *
      ((2 * CB / (Real.log (p : ℝ) * c0) + 1) / (D : ℝ) ^ (1 / 4 : ℝ) +
        1 / ((p : ℝ) * ((p : ℝ) ^ 2 - 1))) =
      (p : ℝ) * (2 * CB / (Real.log (p : ℝ) * c0) + 1) / (D : ℝ) ^ (1 / 4 : ℝ) +
        1 / ((p : ℝ) ^ 2 - 1) := by
    rw [mul_add]
    congr 1
    · ring
    · rw [mul_one_div, ← div_div, div_self hp0.ne']
  rw [hlhs, hrhs] at hmul
  linarith

end LegendreRigidityAux

open LegendreRigidityAux in
theorem Conjectures.Legendre.RedThetaUniformWeightPrimeRigidity : (by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ w : ℕ → ℝ, (∀ m, 0 ≤ w m ∧ w m ≤ 2) →
      (∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, d.Prime → d % 18480 = 9239 →
        ∀ x : ℝ, 2 ≤ x →
          |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta 18480 d m * H x m| ≤
            K * (d : ℝ)^2 / x ^ (3 / 4 : ℝ)) →
      ∀ p : ℕ, p.Prime → p % 18480 = 1 → |w p - 1| ≤ 1/((p : ℝ)^2-1)) := by
  classical
  dsimp only
  intro hGRH w hw ⟨K, hK, hBound⟩ p hp hp_mod
  obtain ⟨C0, hC0, hTw⟩ := grh_twisted_bound hGRH
  obtain ⟨C1, hC1, hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨c0, hc0, hUntw⟩ := exists_untwisted_auxPrimes_bound hAP
  have hw_abs : ∀ m, |w m - 1| ≤ 1 := by
    intro m
    rw [abs_le]
    obtain ⟨h0, h2⟩ := hw m
    constructor <;> linarith
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  obtain ⟨CA, hCA_eq⟩ : ∃ CA : ℝ, (C1 + C0 + 2) * 2304 = CA := ⟨_, rfl⟩
  obtain ⟨CB, hCB_eq⟩ : ∃ CB : ℝ, 32 * K + 30 * (128 * (C0 + 1) + 1) * 65536 = CB := ⟨_, rfl⟩
  have hCA_pos : 0 < CA := by rw [← hCA_eq]; positivity
  have hCB_pos : 0 < CB := by rw [← hCB_eq]; positivity
  by_contra! hgt
  obtain ⟨ε, hε_eq⟩ : ∃ ε : ℝ, |w p - 1| - 1 / ((p : ℝ) ^ 2 - 1) = ε := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [← hε_eq]; exact sub_pos.mpr hgt
  obtain ⟨K_num, hK_num_eq⟩ :
      ∃ K_num : ℝ, (p : ℝ) * (2 * CB / (Real.log (p : ℝ) * c0) + 1) = K_num := ⟨_, rfl⟩
  have hK_num : 0 < K_num := by rw [← hK_num_eq]; positivity
  obtain ⟨D0, hD0⟩ := exists_nat_gt (max ((2 * CA / c0) ^ 4) ((2 * K_num / ε) ^ 4))
  let D : ℕ := max (max p 36960) D0
  have hD_min : max p 36960 ≤ D := le_max_left _ _
  have hD0_le : (D0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_max_right (max p 36960) D0)
  have hM_lt : max ((2 * CA / c0) ^ 4) ((2 * K_num / ε) ^ 4) < (D : ℝ) :=
    hD0.trans_le hD0_le
  have hCA_le : (2 * CA / c0) ^ 4 ≤ (D : ℝ) := (le_max_left _ _).trans hM_lt.le
  have hK_lt : (2 * K_num / ε) ^ 4 < (D : ℝ) := (le_max_right _ _).trans_lt hM_lt
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 36960 ≤ D := (le_max_right p 36960).trans hD_min
    exact_mod_cast (show 0 < D by omega)
  have hu4 : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (D : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hu_gt : 2 * K_num / ε < (D : ℝ) ^ (1 / 4 : ℝ) := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (by positivity) hle 4
    rw [hu4] at hpow
    linarith
  have hdiv_lt : K_num / (D : ℝ) ^ (1 / 4 : ℝ) < ε / 2 := by
    have hu_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [div_lt_iff₀ hu_pos]
    have h1 := (div_lt_iff₀ hε).mp hu_gt
    linarith
  have hbd := pinch_at_D hw_abs hK hC0 hC1 hc0 hCA_eq hCB_eq hBound hTw hUntw hp hp_mod
    hD_min hCA_le
  rw [hε_eq, hK_num_eq] at hbd
  linarith
