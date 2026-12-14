import Mathlib
import Conjectures.Goldbach.GrhWindowsMajorPhase
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.RamanujanCoprimeMoebius

namespace Conjectures.Goldbach.GrhSubtractedArcsWeightedEnergy_aux
open MeasureTheory Finset Filter ArithmeticFunction
open scoped Classical
noncomputable section

def E (t : ℝ) := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
def S (X : ℕ) (x : ℝ) := ∑ j ∈ Icc 1 X, (vonMangoldt j : ℂ)*E (j*x)
def den (X : ℕ) := (Icc 1 X).filter (fun q => q^8 ≤ X)
def num (q : ℕ) := (Icc 0 q).filter (fun a => Nat.Coprime a q)
def mainTerm (X q : ℕ) (t : ℝ) :=
  ((moebius q : ℤ) : ℂ) / Nat.totient q * ∑ j ∈ Icc 1 X, E (j*t)
def M (X : ℕ) (R x : ℝ) := ∑ q ∈ den X, ∑ a ∈ num q,
  if |x - (a:ℝ)/q| ≤ R then mainTerm X q (x - (a:ℝ)/q) else 0
def major (X : ℕ) (R : ℝ) := {x : ℝ | ∃ q ∈ den X, ∃ a ∈ num q, |x - (a:ℝ)/q| ≤ R}
def unitI := Set.Icc (0:ℝ) 1

lemma denBounds {X q : ℕ} {P : ℝ} (hx : (X:ℝ) = P^16) (hq : q ∈ den X) :
    0 < (q:ℝ) ∧ (q:ℝ) ≤ P^2 := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  refine ⟨Nat.cast_pos.mpr (mem_Icc.mp h).1, ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (sq_nonneg P)
  rw [← pow_mul, show 2*8=16 by decide, ← hx]
  exact_mod_cast h'

lemma separated {X q r a b : ℕ} {P x : ℝ} (hp : 2 ≤ P) (hx : (X:ℝ) = P^16)
    (hq : q ∈ den X) (hr : r ∈ den X) (ha : a ∈ num q) (hb : b ∈ num r)
    (hu : |x - (a:ℝ)/q| ≤ 2/P^14) (hv : |x - (b:ℝ)/r| ≤ 2/P^14) :
    q = r ∧ a = b := by
  obtain ⟨hq0,hq'⟩ := denBounds hx hq
  obtain ⟨hr0,hr'⟩ := denBounds hx hr
  have hp0 : 0 < P := by linarith
  have ht : |(a:ℝ)/q - b/r| ≤ 4/P^14 := by
    rw [abs_sub_comm] at hu
    exact (abs_sub_le _ x _).trans ((add_le_add hu hv).trans_eq (by ring))
  have he : a*r = b*q := by
    rw [div_sub_div _ _ hq0.ne' hr0.ne', abs_div, abs_of_pos (mul_pos hq0 hr0)] at ht
    rw [mul_comm (q:ℝ) (b:ℝ)] at ht
    have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp ht
    have hlt : |(a:ℝ)*r - b*q| < 1 := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ P^14)
      refine hh.trans_lt ?_
      calc 4*((q:ℝ)*r) ≤ 4*(P^2*P^2) := by gcongr
           _ < P^10*(P^2*P^2) := by gcongr; exact lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^10) (by gcongr)
           _ = _ := by ring
    obtain ⟨h1,h2⟩ := abs_lt.mp hlt
    have h3 : a*r < b*q+1 := by exact_mod_cast (show (a:ℝ)*r < b*q+1 by linarith)
    have h4 : b*q < a*r+1 := by exact_mod_cast (show (b:ℝ)*q < a*r+1 by linarith)
    omega
  have hqr : q ∣ r := (mem_filter.mp ha).2.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := (mem_filter.mp hb).2.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (Nat.cast_pos.mp hq0) he⟩

lemma majorEq {X q a : ℕ} {P x : ℝ} (hp : 2 ≤ P) (hx : (X:ℝ) = P^16)
    (hq : q ∈ den X) (ha : a ∈ num q) (hu : |x - (a:ℝ)/q| ≤ 2/P^14) :
    M X (2/P^14) x = mainTerm X q (x - (a:ℝ)/q) := by
  unfold M
  rw [sum_eq_single_of_mem q hq, sum_eq_single_of_mem a ha, ite_eq_left hu]
  · intro b hb hba
    exact ite_eq_right fun h => hba (separated hp hx hq hq hb ha h hu).2
  · intro r hr hrq
    exact sum_eq_zero fun b hb => ite_eq_right fun h => hrq (separated hp hx hr hq hb ha h hu).1

lemma minorEq {X : ℕ} {R x : ℝ} (h : x ∉ major X R) : M X R x = 0 :=
  sum_eq_zero fun q hq => sum_eq_zero fun a ha => ite_eq_right fun h' => h ⟨q,hq,a,ha,h'⟩

lemma majorUnion (X : ℕ) (R : ℝ) : major X R =
    ⋃ q ∈ den X, ⋃ a ∈ num q, Metric.closedBall ((a:ℝ)/q) R := by
  ext x
  simp [major, Metric.mem_closedBall, Real.dist_eq]

lemma area {X : ℕ} {P : ℝ} (hp : 2 ≤ P) (hx : (X:ℝ) = P^16) :
    (volume.restrict unitI).real (major X (2/P^14)) ≤ 8/P^10 := by
  have hp0 : 0 < P := by linarith
  have hd : ((den X).card:ℝ) ≤ P^2 := by
    have hs : den X ⊆ Icc 1 ⌊P^2⌋₊ := by
      intro q h
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1, Nat.le_floor (denBounds hx h).2⟩
    have hh := card_le_card hs
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (sq_nonneg P))
  let μ := volume.restrict unitI
  have hball (u : ℝ) : μ.real (Metric.closedBall u (2/P^14)) ≤ 4/P^14 := by
    unfold μ
    rw [measureReal_restrict_apply measurableSet_closedBall]
    apply (measureReal_mono Set.inter_subset_left (measure_closedBall_lt_top.ne)).trans
    rw [Real.volume_real_closedBall (by positivity)]
    exact le_of_eq (by ring)
  rw [majorUnion]
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _q ∈ den X, (2*P^2)*(4/P^14) := by
      apply sum_le_sum
      intro q hq
      apply (measureReal_biUnion_finset_le _ _).trans
      have hn : ((num q).card:ℝ) ≤ 2*P^2 := by
        have hh : (num q).card ≤ q+1 := by
          simpa [num] using (card_filter_le (Icc 0 q) (fun a => Nat.Coprime a q))
        apply (Nat.cast_le.mpr hh).trans
        push_cast
        nlinarith [(denBounds hx hq).2]
      calc
        _ ≤ ∑ _a ∈ num q, 4/P^14 := sum_le_sum fun _ _ => hball _
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ P^2*((2*P^2)*(4/P^14)) := by rw [sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by field_simp; ring

lemma measurableM (X : ℕ) (R : ℝ) : Measurable (M X R) := by
  unfold M
  apply Finset.measurable_fun_sum
  intro q _
  apply Finset.measurable_fun_sum
  intro a _
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
  · unfold mainTerm E; fun_prop
  · exact measurable_const

lemma continuousS (X : ℕ) : Continuous (S X) := by unfold S E; fun_prop

-- The conversion of the rational numerator and the phase normalization follow
-- Conjectures.Goldbach.VinogradovThreePrimes, minor_approximant and uniformMinorSum.
lemma approx (B : ℕ) (hB : 0 < B) (t : ℝ) (ht : t ∈ unitI) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ 1 / ((q:ℝ)*((B:ℝ)+1)) := by
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs
  exact ⟨s.den,s.num.natAbs,s.pos,hd,hle,s.reduced,hs⟩

lemma minorEstimate :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℝ, 2 ≤ P → (X:ℝ) = P^16 →
      ∀ x ∈ unitI, x ∉ major X (2/P^14) →
      ‖S X x‖ ≤ 48600 * P^15 * Real.log X^4 := by
  filter_upwards [OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound] with X hv
  intro P hp hx t ht hm
  have hp1 : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  let B := ⌊P^14⌋₊
  have hB : 0 < B := Nat.floor_pos.mpr (one_le_pow₀ hp1)
  obtain ⟨q,a,hq,hBq,ha,hcop,hd⟩ := approx B hB t ht
  have hu : (q:ℝ) ≤ P^14 := (Nat.cast_le.mpr hBq).trans (Nat.floor_le (by positivity))
  have hqX : q ≤ X := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [hx]; exact hu.trans (pow_le_pow_right₀ hp1 (by decide))
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by positivity
  have hl : P^2 ≤ (q:ℝ) := by
    by_contra! hh
    apply hm
    have h8 : q^8 ≤ X := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_pow,hx,show P^16=(P^2)^8 by ring]
      gcongr
    refine ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hqX⟩,h8⟩,
      a,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ha⟩,hcop⟩,hd.trans ?_⟩
    have hf : P^14 < (B:ℝ)+1 := Nat.lt_floor_add_one _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hqr (by positivity : 0 ≤ (B:ℝ)+1)]
  have hd' : |t - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply hd.trans
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hBq).trans (le_add_of_nonneg_right zero_le_one)) hq0.le)
  have hvq := hv t (a:ℤ) q hq hcop.isCoprime (by simpa using hd') hqX
  have hs : S X t = OAI.Problem337.Vaughan.weightedSum
      (Ioc 0 X) (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) vonMangoldt := by
    unfold S E OAI.Problem337.Vaughan.weightedSum OAI.Problem337.VaughanBilinear.phase
    rw [show Icc 1 X = Ioc 0 X by ext; simp; omega]
    apply sum_congr rfl
    intro k _
    simp only [Real.fourierChar_apply, mul_comm t (k:ℝ)]
  have h1 : (X:ℝ)/Real.sqrt q ≤ P^15 := by
    have hs' := Real.sqrt_le_sqrt hl
    rw [Real.sqrt_sq hp0.le] at hs'
    rw [hx, div_le_iff₀ (by positivity)]
    calc P^16 = P^15*P := by ring
         _ ≤ _ := by gcongr
  have h2 : (X:ℝ)^(4/5:ℝ) ≤ P^15 := by
    rw [hx, ← Real.rpow_natCast_mul hp0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have h3 : Real.sqrt ((X:ℝ)*q) ≤ P^15 := by
    rw [Real.sqrt_le_iff, hx]
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ P^16)).trans_eq (by ring)⟩
  rw [hs]
  refine hvq.trans ?_
  unfold OAI.Problem337.Vaughan.approximationEnvelope
  calc
    _ ≤ 16200 * Real.log X^4 * (P^15+P^15+P^15) := by gcongr
    _ = _ := by ring

def GRH : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

lemma majorEstimate (hg : GRH) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X : ℕ) (P : ℝ), 2 ≤ X → 2 ≤ P → (X:ℝ) = P^16 →
      ∀ x ∈ major X (2/P^14), ‖S X x - M X (2/P^14) x‖ ≤ A * P^12 * Real.log X^2 := by
  obtain ⟨C,hC,H⟩ := Conjectures.Goldbach.GrhWindowsMajorPhase hg
  refine ⟨27*C,by positivity,?_⟩
  rintro X P hX hp hx x ⟨q,hq,a,ha,ht⟩
  rw [majorEq hp hx hq ha ht]
  obtain ⟨hq0,hq'⟩ := denBounds hx hq
  have hq1 : 0 < q := Nat.cast_pos.mp hq0
  have hc := (mem_filter.mp ha).2
  let t := x - (a:ℝ)/q
  have H' := H X q a t hX hq1 hc
  dsimp only at H'
  have hm := Conjectures.Goldbach.RamanujanCoprimeMoebius q a hq1 hc
  dsimp only at hm
  have he : (a:ℝ)/q+t=x := by unfold t; ring
  rw [hm,he] at H'
  refine H'.trans ?_
  have hp0 : 0 < P := by linarith
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hql : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hqX : (q:ℝ) ≤ X := Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hq).1).2
  have hs : Real.sqrt X = P^8 := by
    rw [hx, show P^16 = (P^8)^2 by ring,Real.sqrt_sq (by positivity)]
  have hl : Real.log (2*(q:ℝ)*X) ≤ 3*Real.log X := by
    have hb : 2*(q:ℝ)*X ≤ (X:ℝ)^3 := by rw [pow_succ,sq]; gcongr
    simpa using Real.log_le_log (by positivity) hb |>.trans_eq (Real.log_pow _ _)
  have hl0 : 0 ≤ Real.log (2*(q:ℝ)*X) :=
    Real.log_nonneg (by nlinarith [mul_le_mul hql hx2 (by norm_num) hq0.le])
  have ht' : 1+(X:ℝ)*|t| ≤ 3*P^2 := by
    rw [hx]
    calc 1+P^16*|t| ≤ 1+P^16*(2/P^14) := by gcongr
         _ = 1+2*P^2 := by field_simp
         _ ≤ _ := by nlinarith
  rw [hs]
  calc
    _ ≤ C*P^2*P^8*(3*Real.log X)^2*(3*P^2) := by gcongr
    _ = _ := by ring

lemma energy (X : ℕ) (hX : 1 ≤ X) :
    ∫ t in unitI, ‖S X t‖^2 ≤ 2*(X:ℝ)*Real.log X^2 := by
  have hs (t : ℝ) : S X t = ∑ k ∈ range (X+1), (vonMangoldt k : ℂ)*E (k*t) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le X),
      show Ioc 0 X = Icc 1 X by ext; simp; omega]
    simp [S]
  simp_rw [hs]
  rw [unitI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have he := Conjectures.Goldbach.ContinuousParseval X vonMangoldt
  unfold E
  refine he.le.trans ?_
  calc
    _ ≤ ∑ _k ∈ range (X+1), Real.log X^2 := by
      apply sum_le_sum
      intro k hk
      by_cases h : k = 0
      · simp [h, sq_nonneg]
      have hle : k ≤ X := Nat.le_of_lt_succ (mem_range.mp hk)
      exact pow_le_pow_left₀ vonMangoldt_nonneg
        (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hle))) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_range]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show X+1 ≤ 2*X by omega)

-- Adapted from the Fourier coefficient argument in
-- Conjectures.Goldbach.ExploreMinorArcL4FourierBesselTransfer.
lemma bessel (f : ℝ → ℂ) (hf : Measurable f)
    (hi : Integrable (fun x => ‖f x‖^2) (volume.restrict unitI)) (B : Finset ℤ) :
    (∑ n ∈ B, ‖∫ x in unitI, f x * E (-(n:ℝ)*x)‖^2) ≤ ∫ x in unitI, ‖f x‖^2 := by
  have hm : MemLp f 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hi
  have hcoef (k : ℤ) : fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f k =
      ∫ x in unitI, f x * E (-(k:ℝ)*x) := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul, unitI,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, E]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hb := sum_le_hasSum B (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖)
    (hasSum_sq_fourierCoeffOn zero_lt_one hm)
  simp only [hcoef, sub_zero, inv_one, one_smul] at hb
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hb
  exact hb

lemma transfer (X : ℕ) (hX : 1 ≤ X) (P : ℝ) (hp : 2 ≤ P) (hx : (X:ℝ) = P^16)
    (f : ℝ → ℂ) (hf : Measurable f) (D T : ℝ) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hb : ∀ x ∈ unitI, ‖f x‖^2 ≤ D * ‖S X x‖^2 +
      (major X (2/P^14)).indicator (fun _ => T) x) (B : Finset ℤ) :
    (∑ n ∈ B, ‖∫ x in unitI, f x * E (-(n:ℝ)*x)‖^2) ≤
      D * (2*(X:ℝ)*Real.log X^2) + 8/P^10*T := by
  let A := major X (2/P^14)
  have ha : MeasurableSet A := by
    unfold A
    rw [majorUnion]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_closedBall
  let μ := volume.restrict unitI
  have h1 : Integrable (fun x => D * ‖S X x‖^2) μ :=
    (((continuousS X).norm.pow 2).integrableOn_Icc).const_mul _
  have h2 : Integrable (A.indicator (fun _ => T)) μ := by
    have : IsFiniteMeasure μ := by unfold μ unitI; infer_instance
    exact (integrable_const _).indicator ha
  have h3 := h1.add h2
  have h4 : (fun x => ‖f x‖^2) ≤ᵐ[μ] (fun x => D * ‖S X x‖^2) + A.indicator (fun _ => T) :=
    (ae_restrict_mem (μ := volume) (show MeasurableSet unitI from measurableSet_Icc)).mono hb
  have hi : Integrable (fun x => ‖f x‖^2) μ :=
    h3.mono' (hf.norm.pow_const 2).aestronglyMeasurable (h4.mono fun x h => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f x‖)] using h)
  refine (bessel f hf hi B).trans ((integral_mono_ae hi h3 h4).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_indicator_const T ha, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (energy X hX) hD)
    (mul_le_mul_of_nonneg_right (area hp hx) hT)

lemma diffBound {s m : ℂ} {U : ℝ} (hu : ‖s-m‖ ≤ U) :
    ‖s^2-m^2‖^2 ≤ 8*U^2*‖s‖^2 + 2*U^4 := by
  have hu0 := (norm_nonneg _).trans hu
  have h : ‖s+m‖ ≤ 2*‖s‖ + U := by
    have hm := norm_sub_le s (s-m)
    rw [sub_sub_cancel] at hm
    linarith [norm_add_le s m]
  rw [sq_sub_sq, norm_mul]
  calc
    _ ≤ ((2*‖s‖+U)*U)^2 := by gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg ((2*‖s‖ - U)*U)]

lemma pointwise {X : ℕ} {P A : ℝ} (hp : 1 ≤ P) (hl : 1 ≤ Real.log X) (ha : 0 < A)
    (hmaj : ∀ x ∈ major X (2/P^14), ‖S X x - M X (2/P^14) x‖ ≤ A * P^12 * Real.log X^2)
    (hmin : ∀ x ∈ unitI, x ∉ major X (2/P^14) → ‖S X x‖ ≤ 48600 * P^15 * Real.log X^4)
    (w : ℝ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (x : ℝ) (hx : x ∈ unitI) :
    ‖w x * (S X x^2 - M X (2/P^14) x^2)‖^2 ≤
      ((8*A^2+48600^2)*P^30*Real.log X^8)*‖S X x‖^2 +
      (major X (2/P^14)).indicator (fun _ => 2*A^4*P^48*Real.log X^8) x := by
  rw [norm_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hw x)) 2)
  have hp0 : 0 < P := by linarith
  by_cases h : x ∈ major X (2/P^14)
  · rw [Set.indicator_of_mem h]
    apply (diffBound (hmaj x h)).trans
    apply add_le_add _ (le_of_eq (by ring))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ = 8*A^2*P^24*Real.log X^4 := by ring
      _ ≤ _ := by gcongr <;> linarith
  · rw [Set.indicator_of_notMem h, minorEq h, zero_pow (by decide : 2 ≠ 0), sub_zero,
      norm_pow, sq (‖S X x‖^2), add_zero]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hmin x hx h) 2).trans ?_
    calc
      _ = 48600^2*P^30*Real.log X^8 := by ring
      _ ≤ _ := by gcongr; nlinarith

lemma budget {P L A : ℝ} (hp : 2 ≤ P) (hl : 1 ≤ L) :
    ((8*A^2+48600^2)*P^30*L^8)*(2*P^16*L^2) + 8/P^10*(2*A^4*P^48*L^8) ≤
      (2*(8*A^2+48600^2)+16*A^4)*P^46*L^10 := by
  have hp1 : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  calc
    _ = 2*(8*A^2+48600^2)*P^46*L^10 + 16*A^4*P^38*L^8 := by field_simp; ring
    _ ≤ 2*(8*A^2+48600^2)*P^46*L^10 + 16*A^4*P^46*L^10 := by gcongr <;> norm_num
    _ = _ := by ring

end
end Conjectures.Goldbach.GrhSubtractedArcsWeightedEnergy_aux

open Conjectures.Goldbach.GrhSubtractedArcsWeightedEnergy_aux


theorem Conjectures.Goldbach.GrhSubtractedArcsWeightedEnergy : (by
  classical
  exact
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let S := fun x : ℝ => ∑ j ∈ Finset.Icc 1 X,
        (ArithmeticFunction.vonMangoldt j : ℂ)*e (j*x)
      let M := fun x : ℝ =>
        ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q^8 ≤ X),
        ∑ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          let β := x - (a:ℝ)/q
          if |β| ≤ 2/(X:ℝ)^(7/8:ℝ) then
            ((ArithmeticFunction.moebius q : ℤ) : ℂ) / Nat.totient q *
              ∑ j ∈ Finset.Icc 1 X, e (j*β)
          else 0
      ∀ w : ℝ → ℂ, Measurable w → (∀ x, ‖w x‖ ≤ 1) → ∀ B : Finset ℤ,
        (∑ n ∈ B, ‖∫ x in Set.Icc (0:ℝ) 1, w x * ((S x)^2-(M x)^2) *
          e (-(n:ℝ)*x)‖^2) ≤ C * (X:ℝ)^(23/8:ℝ)*Real.log X^10) := by
  classical
  intro hg
  obtain ⟨A,ha,hm⟩ := majorEstimate hg
  refine ⟨2*(8*A^2+48600^2)+16*A^4,by positivity,?_⟩
  apply Filter.eventually_atTop.mp
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [minorEstimate, Filter.eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp ht).eventually_ge_atTop 2]
    with X hmin hX hl hp
  let P := (X:ℝ)^(1/16:ℝ)
  change 2 ≤ P at hp
  change 1 ≤ Real.log X at hl
  have hp0 : 0 < P := by linarith
  have hx : (X:ℝ) = P^16 := by
    unfold P
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h14 : (X:ℝ)^(7/8:ℝ) = P^14 := by
    unfold P
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h46 : (X:ℝ)^(23/8:ℝ) = P^46 := by
    unfold P
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  dsimp only
  intro w hw hw' B
  change (∑ n ∈ B, ‖∫ x in unitI, w x * (S X x^2 - M X (2/(X:ℝ)^(7/8:ℝ)) x^2) *
    E (-(n:ℝ)*x)‖^2) ≤ _
  rw [h14,h46]
  let f := fun x => w x * (S X x^2 - M X (2/P^14) x^2)
  have hf : Measurable f :=
    hw.mul (((continuousS X).measurable.pow_const 2).sub ((measurableM X _).pow_const 2))
  have h := pointwise (by linarith : 1 ≤ P) hl ha (hm X P hX hp hx) (hmin P hp hx) w hw'
  refine (transfer X (by omega) P hp hx f hf _ _ ?_ ?_ h B).trans ?_
  · positivity
  · positivity
  · simpa only [← hx] using (budget (A := A) hp hl)
