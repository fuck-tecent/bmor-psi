import Mathlib
import Conjectures.Goldbach.CosetBdhCalibration

/-!
# Barban-Davenport-Halberstam-Gallagher (1966/1967) Variance Bound for Primes in APs

Proves the unconditional L2 variance bound for `vonMangoldt` in arithmetic progressions
over `1 <= q <= Q <= x` by combining the verified Siegel-Walfisz progression bound
(`GoldbachMajorArc.progression_error`, `OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le`)
and the verified separated additive large sieve and frequency-reduction lemmas
(`GoldbachBDH`, `GoldbachBDHSharp.OAI.Ostmann.separated_additive_sieve`,
`GoldbachEstermann.sum_inv_totient_le`) from `Conjectures.Goldbach.CosetBdhCalibration`,
summed across dyadic modulus blocks covering `T < q <= Q`.
-/

open Finset Filter
open scoped BigOperators Topology Classical

namespace Bdh1966Aux
noncomputable section

open GoldbachMajorArc GoldbachBDH GoldbachBDHSharp.OAI.Ostmann OAI.LargePrimeGaps

private def psiClass (N q r : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), ArithmeticFunction.vonMangoldt n

private def psiDev (x : ℝ) (q r : ℕ) : ℝ :=
  psiClass ⌊x⌋₊ q r - if r.Coprime q then x / (q.totient : ℝ) else 0

private def psiVar (x : ℝ) (q : ℕ) : ℝ :=
  ∑ r ∈ Finset.range q, (psiDev x q r) ^ 2

private def psiSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * α)

private def psiDiff (x : ℝ) (q a : ℕ) : ℂ :=
  psiSum ⌊x⌋₊ ((a : ℝ) / (q : ℝ)) - (x : ℂ) * unitMean q a

private def psiFreqEnergy (x : ℝ) (d : ℕ) : ℝ :=
  ∑ b ∈ GoldbachBDH.num d, ‖psiDiff x d b‖ ^ 2

private def psiSpectrum (N d : ℕ) : ℝ :=
  ∑ a ∈ GoldbachBDH.num d, ‖psiSum N ((a : ℝ) / (d : ℝ))‖ ^ 2

private def psiEnergy (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (ArithmeticFunction.vonMangoldt k) ^ 2

private lemma psiClass_eq_residuePrefix (N q r : ℕ) :
    psiClass N q r = residuePrefix ArithmeticFunction.vonMangoldt N q r := by
  unfold psiClass residuePrefix residueSlice
  rfl

private lemma psiClass_eq_range (N q r : ℕ) :
    psiClass N q r =
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => k % q = r),
        ArithmeticFunction.vonMangoldt k := by
  unfold psiClass
  have hsub : (Finset.Icc 1 N).filter (fun n => n % q = r) ⊆
      (Finset.range (N + 1)).filter (fun k => k % q = r) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  refine Finset.sum_subset hsub fun k hk hnot => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk hnot
  have hk0 : k = 0 := by omega
  subst hk0
  simp

private lemma psiTransform (x : ℝ) (q a : ℕ) (hq : 0 < q) :
    psiDiff x q a =
      ∑ r ∈ Finset.range q, (psiDev x q r : ℂ) * phase ((r : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hmass : psiSum ⌊x⌋₊ ((a : ℝ) / (q : ℝ)) =
      ∑ r ∈ Finset.range q,
        (psiClass ⌊x⌋₊ q r : ℂ) * phase ((r : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    unfold psiSum
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range q)
      (fun i (_ : i ∈ Finset.range (⌊x⌋₊ + 1)) => Finset.mem_range.mpr (Nat.mod_lt i hq))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [psiClass_eq_range, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hm := (Finset.mem_filter.mp hk).2
    rw [GoldbachBDH.phase_residue, GoldbachBDH.phase_residue, ← hm, ZMod.natCast_mod]
  have hmean : (x : ℂ) * unitMean q a =
      ∑ r ∈ Finset.range q,
        (((if r.Coprime q then x / (q.totient : ℝ) else 0) : ℝ) : ℂ) *
          phase ((r : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    unfold unitMean
    rw [show (x : ℂ) * ((∑ r ∈ (Finset.range q).filter (fun k => k.Coprime q),
          phase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) / (q.totient : ℂ)) =
        ((x : ℂ) / (q.totient : ℂ)) *
          (∑ r ∈ (Finset.range q).filter (fun k => k.Coprime q),
            phase ((r : ℝ) * ((a : ℝ) / (q : ℝ)))) by ring]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> push_cast <;> ring
  unfold psiDiff
  rw [hmass, hmean, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold psiDev
  push_cast
  ring

private lemma psiParseval (x : ℝ) (q : ℕ) (hq : 0 < q) :
    psiVar x q = (∑ a ∈ Finset.range q, ‖psiDiff x q a‖ ^ 2) / (q : ℝ) := by
  let Z := fun a : ℕ =>
    ∑ r ∈ Finset.range q, (psiDev x q r : ℂ) * phase ((a : ℝ) * (r : ℝ) / (q : ℝ))
  have he : (∑ a ∈ Finset.range q, ‖Z a‖ ^ 2) =
      (q : ℝ) * ∑ r ∈ Finset.range q, ‖(psiDev x q r : ℂ)‖ ^ 2 :=
    GoldbachBDH.parseval q (fun r => (psiDev x q r : ℂ))
  have hZ (a : ℕ) : Z a = psiDiff x q a := by
    rw [psiTransform x q a hq]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg ((psiDev x q r : ℂ) * ·) (congrArg phase (by ring))
  simp_rw [hZ] at he
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  apply (eq_div_iff (by exact_mod_cast hq.ne')).mpr
  rw [mul_comm]
  exact he.symm

private lemma psiFreq_reduce (x : ℝ) (d k b : ℕ) (hd : 0 < d) (hk : 0 < k) :
    psiDiff x (d * k) (b * k) = psiDiff x d b := by
  unfold psiDiff
  rw [GoldbachBDH.unitMean_lift d k b hd hk]
  congr 2
  push_cast
  field_simp

private lemma psiVar_reduced (x : ℝ) (q : ℕ) (hq : 0 < q) :
    psiVar x q = (∑ d ∈ q.divisors, psiFreqEnergy x d) / (q : ℝ) := by
  rw [psiParseval x q hq, GoldbachBDH.all_frequencies q hq]
  apply congrArg (· / (q : ℝ))
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold psiFreqEnergy
  refine Finset.sum_congr rfl fun b _ => ?_
  have hdq := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hk := Nat.div_pos (Nat.le_of_dvd hq hdq) hdpos
  have h := psiFreq_reduce x d (q / d) b hdpos hk
  rw [Nat.mul_div_cancel' hdq] at h
  rw [h]

private lemma psiVar_dyadic_total (x : ℝ) (R : ℕ) (hR : 0 < R) :
    (∑ q ∈ Finset.Ioc R (2 * R), psiVar x q) ≤
      ∑ d ∈ Finset.Icc 1 (2 * R), (2 / (d : ℝ)) * psiFreqEnergy x d := by
  calc
    _ = ∑ q ∈ Finset.Ioc R (2 * R), (∑ d ∈ q.divisors, psiFreqEnergy x d) / (q : ℝ) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      exact psiVar_reduced x q (hR.trans (Finset.mem_Ioc.mp hq).1)
    _ ≤ _ := GoldbachBDH.aggregate R hR _ (fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma psiSpectrum_nonneg (N d : ℕ) : 0 ≤ psiSpectrum N d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma psiEnergy_nonneg (N : ℕ) : 0 ≤ psiEnergy N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma psiBounded_spectrum (N Y : ℕ) (hY : 0 < Y) :
    (∑ d ∈ Finset.Icc 1 Y, psiSpectrum N d) ≤ ((N : ℝ) + 1 + (Y : ℝ) ^ 2) * psiEnergy N := by
  let pairs := (Finset.Icc 1 Y).sigma GoldbachBDH.num
  let x : pairs → ℝ := fun p => (p.val.2 : ℝ) / (p.val.1 : ℝ)
  let δ := 1 / (Y : ℝ) ^ 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hsep : CircleSeparated x δ := by
    rintro ⟨⟨d, a⟩, ha⟩ ⟨⟨e, b⟩, hb⟩ hne t
    obtain ⟨hd1, ha'⟩ := Finset.mem_sigma.mp ha
    obtain ⟨he1, hb'⟩ := Finset.mem_sigma.mp hb
    apply GoldbachBDH.farey_sep Y a b d e (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd1).2
      (Finset.mem_Icc.mp he1).1 (Finset.mem_Icc.mp he1).2
      (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 _ t
    by_contra hh
    push Not at hh
    obtain ⟨de, numEq⟩ := hh
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha').1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb').1)] at numEq
    subst e
    change a = b at numEq
    subst b
    exact hne rfl
  have hs := separated_additive_sieve x δ hd hsep (N + 1) 0
    (fun k => (ArithmeticFunction.vonMangoldt k.val : ℂ))
  have hphase (k : Fin (N + 1)) (p : pairs) :
      sieveHalfPhase (2 * (0 + (k.val : ℝ)) * x p) = phase ((k.val : ℝ) * x p) := by
    unfold sieveHalfPhase phase
    congr 2
    ring_nf
  simp_rw [hphase] at hs
  have hs1 (p : pairs) :
      (∑ k : Fin (N + 1), (ArithmeticFunction.vonMangoldt k.val : ℂ) * phase ((k.val : ℝ) * x p)) =
        psiSum N (x p) :=
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * x p)) (N + 1)
  simp_rw [hs1] at hs
  have he : (∑ k : Fin (N + 1), ‖(ArithmeticFunction.vonMangoldt k.val : ℂ)‖ ^ 2) = psiEnergy N := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ ^ 2)]
    simp [psiEnergy, Real.norm_eq_abs]
  rw [he] at hs
  have hconst : (((N + 1 : ℕ) : ℝ) + 1 / δ) = (N : ℝ) + 1 + (Y : ℝ) ^ 2 := by
    dsimp [δ]
    push_cast
    field_simp
  rw [hconst] at hs
  calc
    (∑ d ∈ Finset.Icc 1 Y, psiSpectrum N d) =
        ∑ p ∈ pairs, ‖psiSum N ((p.2 : ℝ) / (p.1 : ℝ))‖ ^ 2 := by
      dsimp [psiSpectrum, pairs]
      rw [Finset.sum_sigma']
    _ = ∑ p : pairs, ‖psiSum N (x p)‖ ^ 2 := (Finset.sum_attach pairs _).symm
    _ ≤ _ := hs

private lemma psiLow_frequency (x : ℝ) (d : ℕ) (hd : 0 < d) (B : ℝ) (_hB : 0 ≤ B)
    (hm : ∀ r < d, |psiDev x d r| ≤ B) :
    psiFreqEnergy x d ≤ (d : ℝ) ^ 3 * B ^ 2 := by
  have hf (a : ℕ) : ‖psiDiff x d a‖ ≤ (d : ℝ) * B := by
    rw [psiTransform x d a hd]
    calc
      _ ≤ ∑ r ∈ Finset.range d, ‖(psiDev x d r : ℂ) * phase ((r : ℝ) * ((a : ℝ) / (d : ℝ)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range d, B := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_mul,
          show ‖phase ((r : ℝ) * ((a : ℝ) / (d : ℝ)))‖ = 1 by
            exact Complex.norm_exp_ofReal_mul_I _,
          mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hm r (Finset.mem_range.mp hr)
      _ = (d : ℝ) * B := by simp
  calc
    psiFreqEnergy x d ≤ ∑ _a ∈ GoldbachBDH.num d, ((d : ℝ) * B) ^ 2 :=
      Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hf a) 2
    _ = (d.totient : ℝ) * ((d : ℝ) * B) ^ 2 := by simp [GoldbachBDH.num_card]
    _ ≤ (d : ℝ) * ((d : ℝ) * B) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast d.totient_le) (sq_nonneg _)
    _ = (d : ℝ) ^ 3 * B ^ 2 := by ring

private lemma psiHigh_frequency (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (hd : 0 < d) :
    psiFreqEnergy x d ≤ 2 * psiSpectrum ⌊x⌋₊ d + 2 * x ^ 2 / (d.totient : ℝ) := by
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  calc
    psiFreqEnergy x d ≤
        ∑ a ∈ GoldbachBDH.num d,
          (2 * ‖psiSum ⌊x⌋₊ ((a : ℝ) / (d : ℝ))‖ ^ 2 + 2 * (x / (d.totient : ℝ)) ^ 2) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h := norm_sub_le (psiSum ⌊x⌋₊ ((a : ℝ) / (d : ℝ))) ((x : ℂ) * unitMean d a)
      have hc := GoldbachMajorArc.norm_unitMean_le_inv_totient (Finset.mem_filter.mp ha).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at h
      have h' : ‖psiDiff x d a‖ ≤ ‖psiSum ⌊x⌋₊ ((a : ℝ) / (d : ℝ))‖ + x / (d.totient : ℝ) := by
        apply h.trans
        apply add_le_add_right
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hc hx
      have hz := pow_le_pow_left₀ (norm_nonneg _) h' 2
      nlinarith only [hz, sq_nonneg (‖psiSum ⌊x⌋₊ ((a : ℝ) / (d : ℝ))‖ - x / (d.totient : ℝ))]
    _ = 2 * psiSpectrum ⌊x⌋₊ d + 2 * x ^ 2 / (d.totient : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, GoldbachBDH.num_card,
        nsmul_eq_mul]
      unfold psiSpectrum
      field_simp

private lemma psiBlock_bound (x : ℝ) (hx : 0 ≤ x) (R T : ℕ) (hR : 0 < R) (hT : 0 < T)
    (htY : T ≤ 2 * R) (B : ℝ) (hB : 0 ≤ B)
    (hsmall : ∀ d ∈ Finset.Icc 1 T, ∀ r < d, |psiDev x d r| ≤ B) :
    (∑ q ∈ Finset.Ioc R (2 * R), psiVar x q) ≤
      2 * (T : ℝ) ^ 4 * B ^ 2 +
        4 * (((⌊x⌋₊ : ℝ) + 1) / (T : ℝ) + 2 * ((2 * R : ℕ) : ℝ)) * psiEnergy ⌊x⌋₊ +
        4 * x ^ 2 / (T : ℝ) * (1 + Real.log ((2 * R : ℕ) : ℝ)) ^ 2 := by
  let L := Finset.Icc 1 T
  let H := Finset.Ioc T (2 * R)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hE : 0 ≤ psiEnergy ⌊x⌋₊ := psiEnergy_nonneg ⌊x⌋₊
  have hlow : (∑ d ∈ L, (2 / (d : ℝ)) * psiFreqEnergy x d) ≤ 2 * (T : ℝ) ^ 4 * B ^ 2 := by
    calc
      _ ≤ ∑ _d ∈ L, 2 * ((T : ℝ) ^ 3 * B ^ 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have h2 : (2 : ℝ) / (d : ℝ) ≤ 2 := div_le_self (by norm_num) hdR
        have hs := psiLow_frequency x d (Finset.mem_Icc.mp hd).1 B hB (hsmall d hd)
        apply mul_le_mul h2 (hs.trans _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hd).2) 3)
          (sq_nonneg _)
      _ = 2 * (T : ℝ) ^ 4 * B ^ 2 := by simp [L, Nat.card_Icc]; ring
  have hhigh : (∑ d ∈ H, (2 / (d : ℝ)) * psiFreqEnergy x d) ≤
      4 * (((⌊x⌋₊ : ℝ) + 1) / (T : ℝ) + 2 * ((2 * R : ℕ) : ℝ)) * psiEnergy ⌊x⌋₊ +
        4 * x ^ 2 / (T : ℝ) * (1 + Real.log ((2 * R : ℕ) : ℝ)) ^ 2 := by
    have hS := GoldbachBDH.abel_bound T (2 * R) hT htY ((⌊x⌋₊ : ℝ) + 1) (psiEnergy ⌊x⌋₊) hE
      (psiSpectrum ⌊x⌋₊) (psiSpectrum_nonneg ⌊x⌋₊)
      (fun d hd => psiBounded_spectrum ⌊x⌋₊ d (hT.trans_le hd))
    have hsub : H ⊆ Finset.Icc 1 (2 * R) := by
      intro d hd
      exact Finset.mem_Icc.mpr ⟨hT.trans_le (Finset.mem_Ioc.mp hd).1.le, (Finset.mem_Ioc.mp hd).2⟩
    have hφ : (∑ d ∈ H, (1 : ℝ) / (d.totient : ℝ)) ≤ (1 + Real.log ((2 * R : ℕ) : ℝ)) ^ 2 := by
      apply le_trans _ (GoldbachEstermann.sum_inv_totient_le (2 * R))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    calc
      _ ≤ ∑ d ∈ H, (4 * (psiSpectrum ⌊x⌋₊ d / (d : ℝ)) +
            (4 * x ^ 2 / (T : ℝ)) * (1 / (d.totient : ℝ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdR : (T : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1.le
        have he := psiHigh_frequency x hx d (hT.trans (Finset.mem_Ioc.mp hd).1)
        have hweight := one_div_le_one_div_of_le hTr hdR
        calc
          _ ≤ (2 / (d : ℝ)) * (2 * psiSpectrum ⌊x⌋₊ d + 2 * x ^ 2 / (d.totient : ℝ)) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          _ = 4 * (psiSpectrum ⌊x⌋₊ d / (d : ℝ)) + (4 * x ^ 2 * (1 / (d.totient : ℝ))) * (1 / (d : ℝ)) := by
            ring
          _ ≤ 4 * (psiSpectrum ⌊x⌋₊ d / (d : ℝ)) + (4 * x ^ 2 * (1 / (d.totient : ℝ))) * (1 / (T : ℝ)) := by
            gcongr
          _ = 4 * (psiSpectrum ⌊x⌋₊ d / (d : ℝ)) + (4 * x ^ 2 / (T : ℝ)) * (1 / (d.totient : ℝ)) := by
            ring
      _ = 4 * (∑ d ∈ H, psiSpectrum ⌊x⌋₊ d / (d : ℝ)) +
          (4 * x ^ 2 / (T : ℝ)) * (∑ d ∈ H, 1 / (d.totient : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        nlinarith only [hS, hφ, mul_le_mul_of_nonneg_left hφ (show 0 ≤ 4 * x ^ 2 / (T : ℝ) by positivity)]
  have hunion : Finset.Icc 1 (2 * R) = L ∪ H := by
    ext d
    simp only [L, H, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdis : Disjoint L H :=
    Finset.disjoint_left.mpr fun d hd h => (Finset.mem_Ioc.mp h).1.not_ge (Finset.mem_Icc.mp hd).2
  apply (psiVar_dyadic_total x R hR).trans
  rw [hunion, Finset.sum_union hdis]
  linarith only [hlow, hhigh]

private lemma psiEnergy_le {x : ℝ} (hx : 3 ≤ x) (hlog_sqrt : Real.log x ≤ Real.sqrt x) :
    psiEnergy ⌊x⌋₊ ≤ 4 * x * Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hNpos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpt : ∀ k ∈ Finset.range (⌊x⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt k) ^ 2 ≤ ArithmeticFunction.vonMangoldt k * Real.log x := by
    intro k hk
    have hkN : k ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hkx : (k : ℝ) ≤ x := (by exact_mod_cast hkN : (k : ℝ) ≤ ⌊x⌋₊).trans hNle
      have hle : ArithmeticFunction.vonMangoldt k ≤ Real.log x :=
        (ArithmeticFunction.vonMangoldt_le_log (n := k)).trans (Real.log_le_log hkpos hkx)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
  have hsum_psi : (∑ k ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (⌊x⌋₊ : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
      intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
      omega
    symm
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    simp only [Finset.mem_Ioc, Finset.mem_range] at hk hnot
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  have hpsi_le : Chebyshev.psi (⌊x⌋₊ : ℝ) ≤ 4 * x := by
    have h1 := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hNpos)
    have h2 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg ⌊x⌋₊)
    have hlog4 : Real.log 4 ≤ 2 := by
      have hlog2 : Real.log 2 < 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (by norm_num)
          (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
      have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith
    have hsqrt_le : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hNle
    have hlogN_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) hNle
    have hlogN0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
    have hprod : Real.sqrt (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ x := by
      calc Real.sqrt (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)
          ≤ Real.sqrt x * Real.log x := mul_le_mul hsqrt_le hlogN_le hlogN0 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hlog_sqrt (Real.sqrt_nonneg _)
        _ = x := Real.mul_self_sqrt hx0
    have htheta_le : Chebyshev.theta (⌊x⌋₊ : ℝ) ≤ 2 * x := by
      calc Chebyshev.theta (⌊x⌋₊ : ℝ) ≤ Real.log 4 * (⌊x⌋₊ : ℝ) := h2
        _ ≤ 2 * x := mul_le_mul hlog4 hNle (Nat.cast_nonneg _) (by norm_num)
    linarith
  calc
    psiEnergy ⌊x⌋₊ ≤ ∑ k ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt k * Real.log x :=
      Finset.sum_le_sum hpt
    _ = Chebyshev.psi (⌊x⌋₊ : ℝ) * Real.log x := by rw [← Finset.sum_mul, hsum_psi]
    _ ≤ 4 * x * Real.log x := mul_le_mul_of_nonneg_right hpsi_le hlogx

private lemma target_inner_le_psiVar (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
      (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
          ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ)) ^ 2)) ≤
      psiVar x q := by
  have heq :
      (∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
        (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
            ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ)) ^ 2)) =
      ∑ r ∈ (Finset.range q).filter (fun r : ℕ => r.Coprime q), (psiDev x q r) ^ 2 := by
    refine Finset.sum_bij (fun a _ => a % q) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨haI, hacop⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hacop.gcd_eq_one
    · intro a ha b hb hab
      obtain ⟨haI, hacop⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, hbcop⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp haI
      obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp hbI
      by_cases hq1 : q = 1
      · omega
      · have halt : a < q := by
          rcases lt_or_eq_of_le haq with h | rfl
          · exact h
          · simp [Nat.coprime_self] at hacop
            omega
        have hblt : b < q := by
          rcases lt_or_eq_of_le hbq with h | rfl
          · exact h
          · simp [Nat.coprime_self] at hbcop
            omega
        change a % q = b % q at hab
        rwa [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at hab
    · intro r hr
      obtain ⟨hrR, hrcop⟩ := Finset.mem_filter.mp hr
      have hrlt : r < q := Finset.mem_range.mp hrR
      by_cases hr0 : r = 0
      · subst hr0
        have hq1 : q = 1 := by simpa using hrcop
        subst hq1
        exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_right 1⟩, rfl⟩
      · refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrcop⟩,
          Nat.mod_eq_of_lt hrlt⟩
    · intro a ha
      have hacop := (Finset.mem_filter.mp ha).2
      have hrcop : (a % q).Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hacop.gcd_eq_one
      unfold psiDev psiClass
      rw [ite_eq_left hrcop]
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

private lemma sum_geom_two_le (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), ((2 ^ j : ℕ) : ℝ)) ≤ 2 * ((2 ^ K : ℕ) : ℝ) := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith

private lemma natLog2_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hL := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have h2 := Real.log_two_gt_d9
  have h := Real.natLog_le_logb n 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  exact h.trans ((div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]))

private lemma bdh_main (A : ℝ) (hA : 0 < A) :
    ∃ C_bdh : ℝ, 0 < C_bdh ∧
      ∀ (x : ℝ) (Q : ℕ),
        3 ≤ x → 1 ≤ Q → (Q : ℝ) ≤ x →
        (∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
            (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
                ArithmeticFunction.vonMangoldt n) -
              x / (Nat.totient q : ℝ)) ^ 2)) ≤
          C_bdh * ((Q : ℝ) * x * Real.log x + (x ^ 2) / ((Real.log x) ^ A)) := by
  set B : ℝ := A + 4
  have hB : 0 < B := by dsimp [B]; linarith
  set A' : ℝ := 2 * B + A / 2 + 1
  have hA' : 0 < A' := by dsimp [A', B]; linarith
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := GoldbachMajorArc.progression_error A' B hA' hB
  have hev : ∀ᶠ x : ℝ in atTop,
      max 3 x₀ ≤ x ∧
      2 ≤ Real.log x ∧
      (Real.log x) ^ (B + 1 + A') ≤ x ∧
      (Real.log x) ^ (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (max 3 x₀),
       Real.tendsto_log_atTop.eventually_ge_atTop 2,
       eventually_log_rpow_le_rpow (B + 1 + A') (s := 1) (by norm_num),
       eventually_log_rpow_le_rpow (1 : ℝ) (s := 1 / 2) (by norm_num)]
      with x h1 h2 h3 h4
    exact ⟨h1, h2, by simpa [Real.rpow_one] using h3, h4⟩
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 hev
  set X₁ := max 3 x₁
  have hX₁3 : 3 ≤ X₁ := le_max_left _ _
  set C_large : ℝ := max 128 (7 * (M + 2) ^ 2 + 408)
  set C_small : ℝ := X₁ ^ 3 * (Real.log X₁ + 1) ^ 2
  set C_bdh : ℝ := max C_large C_small
  have hClarge_pos : 0 < C_large := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hCbdh_pos : 0 < C_bdh := lt_of_lt_of_le hClarge_pos (le_max_left _ _)
  refine ⟨C_bdh, hCbdh_pos, ?_⟩
  intro x Q hx3 hQ1 hQx
  have hx0 : 0 ≤ x := by linarith
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogx_gt1 : 1 < Real.log x := lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) hx3)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hrhs_base_pos : 0 ≤ (Q : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ A := by positivity
  by_cases hxbig : X₁ ≤ x
  · -- Large x regime: dyadic block decomposition with Siegel-Walfisz + separated additive large sieve
    obtain ⟨hx_max, hlog2, hlog_dom, hlog_sqrt_rp⟩ := hx₁ x ((le_max_right 3 x₁).trans hxbig)
    have hxx₀ : x₀ ≤ x := (le_max_right 3 x₀).trans hx_max
    have hlog_sqrt : Real.log x ≤ Real.sqrt x := by
      simpa [Real.rpow_one, Real.sqrt_eq_rpow] using hlog_sqrt_rp
    have hE_bd : psiEnergy ⌊x⌋₊ ≤ 4 * x * Real.log x := psiEnergy_le hx3 hlog_sqrt
    have hE_nn : 0 ≤ psiEnergy ⌊x⌋₊ := psiEnergy_nonneg ⌊x⌋₊
    set T : ℕ := ⌊(Real.log x) ^ B⌋₊
    have hLB_ge2 : (2 : ℝ) ≤ (Real.log x) ^ B := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [B]; linarith)
        _ ≤ (Real.log x) ^ B := Real.rpow_le_rpow (by norm_num) hlog2 hB.le
    have hTup : (T : ℝ) ≤ (Real.log x) ^ B := Nat.floor_le (by positivity)
    have hTlo : (Real.log x) ^ B / 2 ≤ (T : ℝ) := by
      have hlt : (Real.log x) ^ B < (T : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hTpos : 0 < T := by
      have : (0 : ℝ) < T := by linarith
      exact_mod_cast this
    have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
    set Berr : ℝ := (M + 2) * x * (Real.log x) ^ (-A')
    have hBerr_nn : 0 ≤ Berr := by dsimp [Berr]; positivity
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hnatlog_x : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
      have h1 := natLog2_le_two_log hN1
      have h2 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hx0)
      linarith
    have hsmall_dev : ∀ d ∈ Finset.Icc 1 T, ∀ r < d, |psiDev x d r| ≤ Berr := by
      intro d hd r hr
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdT : (d : ℝ) ≤ (Real.log x) ^ B :=
        (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ T).trans hTup
      have hlogd : Real.log (d : ℝ) ≤ (Real.log x) ^ B :=
        (Real.log_le_self (Nat.cast_nonneg d)).trans hdT
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdpos)
      have hcorr : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (d : ℝ) ≤ 2 * x * (Real.log x) ^ (-A') := by
        have h1 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (d : ℝ) ≤ 2 * (Real.log x) ^ (B + 1) := by
          calc (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (d : ℝ)
              ≤ (2 * Real.log x) * (Real.log x) ^ B :=
                mul_le_mul hnatlog_x hlogd hlogd_nn (by positivity)
            _ = 2 * ((Real.log x) ^ B * (Real.log x) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = 2 * (Real.log x) ^ (B + 1) := by rw [← Real.rpow_add hlogx_pos]
        have h2 : (Real.log x) ^ (B + 1) ≤ x * (Real.log x) ^ (-A') := by
          rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _),
            ← Real.rpow_add hlogx_pos]
          exact hlog_dom
        linarith
      by_cases hcop : r.Coprime d
      · have hsw := hSW x hxx₀ d r hdpos hdT hr hcop
        unfold psiDev
        rw [ite_eq_left hcop, psiClass_eq_residuePrefix]
        dsimp only [Berr]
        linarith
      · unfold psiDev
        have hpc_nn : 0 ≤ psiClass ⌊x⌋₊ d r :=
          Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        rw [ite_eq_right hcop, sub_zero, abs_of_nonneg hpc_nn]
        have hnon : psiClass ⌊x⌋₊ d r ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log (d : ℝ) := by
          rw [psiClass_eq_residuePrefix]
          unfold residuePrefix residueSlice
          have hs : (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => k % d = r) ⊆
              (Finset.Ioc 0 ⌊x⌋₊).filter (fun k => ¬ k.Coprime d) := by
            intro k hk
            obtain ⟨hkI, hkr⟩ := Finset.mem_filter.mp hk
            refine Finset.mem_filter.mpr ⟨hkI, fun hc => hcop ?_⟩
            rw [← hkr, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hc.gcd_eq_one
          exact (Finset.sum_le_sum_of_subset_of_nonneg hs
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
            (vonMangoldt_noncoprime_sum_le ⌊x⌋₊ hdpos)
        have hM_nn : 0 ≤ M * x * (Real.log x) ^ (-A') := by positivity
        dsimp only [Berr]
        linarith
    -- Reduce target sum to ∑ q ∈ Icc 1 Q, psiVar x q
    have hred :
        (∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
            (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
                ArithmeticFunction.vonMangoldt n) -
              x / (q.totient : ℝ)) ^ 2)) ≤
        ∑ q ∈ Finset.Icc 1 Q, psiVar x q :=
      Finset.sum_le_sum fun q hq => target_inner_le_psiVar x (Finset.mem_Icc.mp hq).1
    -- Split Icc 1 Q = Icc 1 (min Q T) ∪ Ioc T Q
    have hsplit_sum :
        (∑ q ∈ Finset.Icc 1 Q, psiVar x q) =
        (∑ q ∈ Finset.Icc 1 (min Q T), psiVar x q) + (∑ q ∈ Finset.Ioc T Q, psiVar x q) := by
      have hu : Finset.Icc 1 Q = Finset.Icc 1 (min Q T) ∪ Finset.Ioc T Q := by
        ext q
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hd : Disjoint (Finset.Icc 1 (min Q T)) (Finset.Ioc T Q) :=
        Finset.disjoint_left.mpr fun q h1 h2 => by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
          omega
      rw [hu, Finset.sum_union hd]
    -- Part 1: small moduli q ≤ min Q T
    have hpart_small :
        (∑ q ∈ Finset.Icc 1 (min Q T), psiVar x q) ≤
          (M + 2) ^ 2 * (x ^ 2 / (Real.log x) ^ A) := by
      have hterm : ∀ q ∈ Finset.Icc 1 (min Q T), psiVar x q ≤ (T : ℝ) * Berr ^ 2 := by
        intro q hq
        have hqI : q ∈ Finset.Icc 1 T := by
          have h := Finset.mem_Icc.mp hq
          exact Finset.mem_Icc.mpr ⟨h.1, h.2.trans (min_le_right _ _)⟩
        calc
          psiVar x q ≤ ∑ _r ∈ Finset.range q, Berr ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hsmall_dev q hqI r (Finset.mem_range.mp hr)) 2
            simpa [sq_abs] using h1
          _ = (q : ℝ) * Berr ^ 2 := by simp
          _ ≤ (T : ℝ) * Berr ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hqI).2) (sq_nonneg _)
      have hsum1 : (∑ q ∈ Finset.Icc 1 (min Q T), psiVar x q) ≤ (T : ℝ) ^ 2 * Berr ^ 2 := by
        calc
          _ ≤ ∑ _q ∈ Finset.Icc 1 (min Q T), ((T : ℝ) * Berr ^ 2) := Finset.sum_le_sum hterm
          _ = ((min Q T : ℕ) : ℝ) * ((T : ℝ) * Berr ^ 2) := by simp [Nat.card_Icc]
          _ ≤ (T : ℝ) * ((T : ℝ) * Berr ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right Q T) (by positivity)
          _ = (T : ℝ) ^ 2 * Berr ^ 2 := by ring
      refine hsum1.trans ?_
      have hT2 : (T : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * B) := by
        calc (T : ℝ) ^ 2 ≤ ((Real.log x) ^ B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTup 2
          _ = (Real.log x) ^ (B * (2 : ℕ)) := (Real.rpow_mul_natCast hlogx_pos.le B 2).symm
          _ = (Real.log x) ^ (2 * B) := by congr 1; push_cast; ring
      have hBerr2 : Berr ^ 2 = (M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(2 * A')) := by
        dsimp only [Berr]
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hlogx_pos.le (-A') 2]
        congr 2
        push_cast
        ring
      rw [hBerr2]
      calc
        (T : ℝ) ^ 2 * ((M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(2 * A'))) ≤
            (Real.log x) ^ (2 * B) * ((M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(2 * A'))) :=
          mul_le_mul_of_nonneg_right hT2 (by positivity)
        _ = (M + 2) ^ 2 * x ^ 2 * ((Real.log x) ^ (2 * B) * (Real.log x) ^ (-(2 * A'))) := by ring
        _ = (M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (2 * B - 2 * A') := by
          rw [← Real.rpow_add hlogx_pos]
          congr 2
        _ ≤ (M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-A) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [A', B]; linarith)
        _ = (M + 2) ^ 2 * (x ^ 2 / (Real.log x) ^ A) := by
          rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]
          ring
    -- Part 2: large moduli q ∈ Ioc T Q covered by dyadic blocks
    have hpart_large :
        (∑ q ∈ Finset.Ioc T Q, psiVar x q) ≤
          128 * (Q : ℝ) * x * Real.log x +
            (6 * (M + 2) ^ 2 + 408) * (x ^ 2 / (Real.log x) ^ A) := by
      set K := Nat.log 2 Q
      set J := (Finset.range (K + 1)).filter (fun j => T ≤ 2 * 2 ^ j)
      have hcov : Finset.Ioc T Q ⊆ J.biUnion (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)) := by
        intro q hq
        obtain ⟨hqT, hqQ⟩ := Finset.mem_Ioc.mp hq
        have hq2 : 2 ≤ q := by omega
        set j := Nat.log 2 (q - 1)
        have hjK : j ≤ K := Nat.log_mono_right (by omega)
        have hpow_le : 2 ^ j ≤ q - 1 := Nat.pow_log_le_self 2 (by omega)
        have hpow_lt : q - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q - 1)
        have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        rw [h2j] at hpow_lt
        refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have hsum_dyadic :
          (∑ q ∈ Finset.Ioc T Q, psiVar x q) ≤
            ∑ j ∈ J, ∑ q ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), psiVar x q := by
        calc
          (∑ q ∈ Finset.Ioc T Q, psiVar x q) ≤
              ∑ q ∈ J.biUnion (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)), psiVar x q :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ j ∈ J, ∑ q ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), psiVar x q := by
            refine Finset.sum_biUnion ?_
            intro j1 _ j2 _ hne
            change Disjoint (Finset.Ioc (2 ^ j1) (2 * 2 ^ j1)) (Finset.Ioc (2 ^ j2) (2 * 2 ^ j2))
            rw [Finset.disjoint_left]
            intro q hq1 hq2
            have h1 := Finset.mem_Ioc.mp hq1
            have h2 := Finset.mem_Ioc.mp hq2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : 2 * 2 ^ j1 ≤ 2 ^ j2 := by
                calc 2 * 2 ^ j1 = 2 ^ (j1 + 1) := by rw [pow_succ, mul_comm]
                  _ ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) hlt
              omega
            · have hle : 2 * 2 ^ j2 ≤ 2 ^ j1 := by
                calc 2 * 2 ^ j2 = 2 ^ (j2 + 1) := by rw [pow_succ, mul_comm]
                  _ ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) hgt
              omega
      have hJcard : (J.card : ℝ) ≤ 3 * Real.log x := by
        have hc1 : J.card ≤ K + 1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hK_le : (K : ℝ) ≤ 2 * Real.log x := by
          have h1 := natLog2_le_two_log hQ1
          have h2 : Real.log (Q : ℝ) ≤ Real.log x :=
            Real.log_le_log (by exact_mod_cast hQ1) hQx
          linarith
        have hc1R : (J.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hc1
        linarith
      have hgeom : (∑ j ∈ J, ((2 ^ j : ℕ) : ℝ)) ≤ 2 * (Q : ℝ) := by
        have hsub : J ⊆ Finset.range (K + 1) := Finset.filter_subset _ _
        have h2K : ((2 ^ K : ℕ) : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
        calc
          (∑ j ∈ J, ((2 ^ j : ℕ) : ℝ)) ≤ ∑ j ∈ Finset.range (K + 1), ((2 ^ j : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ 2 * ((2 ^ K : ℕ) : ℝ) := sum_geom_two_le K
          _ ≤ 2 * (Q : ℝ) := by linarith
      have hblock_each : ∀ j ∈ J,
          (∑ q ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), psiVar x q) ≤
            (2 * (M + 2) ^ 2 + 136) * (x ^ 2 / (Real.log x) ^ (A + 1)) +
              64 * ((2 ^ j : ℕ) : ℝ) * x * Real.log x := by
        intro j hj
        have hjR : j < K + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hT2j : T ≤ 2 * 2 ^ j := (Finset.mem_filter.mp hj).2
        have hRpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
        have hbl := psiBlock_bound x hx0 (2 ^ j) T hRpos hTpos hT2j Berr hBerr_nn hsmall_dev
        -- Term 1: 2 * T^4 * Berr^2 ≤ 2 * (M+2)^2 * x^2 / (log x)^(A+1)
        have ht1 : 2 * (T : ℝ) ^ 4 * Berr ^ 2 ≤
            2 * (M + 2) ^ 2 * (x ^ 2 / (Real.log x) ^ (A + 1)) := by
          have hT4 : (T : ℝ) ^ 4 ≤ (Real.log x) ^ (4 * B) := by
            calc (T : ℝ) ^ 4 ≤ ((Real.log x) ^ B) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTup 4
              _ = (Real.log x) ^ (B * (4 : ℕ)) := (Real.rpow_mul_natCast hlogx_pos.le B 4).symm
              _ = (Real.log x) ^ (4 * B) := by congr 1; push_cast; ring
          have hBerr2 : Berr ^ 2 = (M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(2 * A')) := by
            dsimp only [Berr]
            rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hlogx_pos.le (-A') 2]
            congr 2; push_cast; ring
          rw [hBerr2]
          calc
            2 * (T : ℝ) ^ 4 * ((M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(2 * A'))) ≤
                2 * (Real.log x) ^ (4 * B) * ((M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(2 * A'))) := by
              gcongr
            _ = 2 * (M + 2) ^ 2 * x ^ 2 * ((Real.log x) ^ (4 * B) * (Real.log x) ^ (-(2 * A'))) := by ring
            _ = 2 * (M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (4 * B - 2 * A') := by
              rw [← Real.rpow_add hlogx_pos]; congr 2
            _ ≤ 2 * (M + 2) ^ 2 * x ^ 2 * (Real.log x) ^ (-(A + 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [A', B]; linarith)
            _ = 2 * (M + 2) ^ 2 * (x ^ 2 / (Real.log x) ^ (A + 1)) := by
              rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]; ring
        -- Term 2a: 4 * ((⌊x⌋₊ + 1) / T) * psiEnergy ≤ 64 * x^2 / (log x)^(A+1)
        have hinvT : 1 / (T : ℝ) ≤ 2 / (Real.log x) ^ B := by
          rw [div_le_div_iff₀ hTr (Real.rpow_pos_of_pos hlogx_pos _)]
          linarith
        have ht2a : 4 * (((⌊x⌋₊ : ℝ) + 1) / (T : ℝ)) * psiEnergy ⌊x⌋₊ ≤
            64 * (x ^ 2 / (Real.log x) ^ (A + 1)) := by
          have hfl : (⌊x⌋₊ : ℝ) + 1 ≤ 2 * x := by
            have := Nat.floor_le hx0
            linarith
          have hdiv : ((⌊x⌋₊ : ℝ) + 1) / (T : ℝ) ≤ 4 * x / (Real.log x) ^ B := by
            rw [div_eq_mul_one_div]
            calc ((⌊x⌋₊ : ℝ) + 1) * (1 / (T : ℝ))
                ≤ (2 * x) * (2 / (Real.log x) ^ B) :=
                  mul_le_mul hfl hinvT (by positivity) (by positivity)
              _ = 4 * x / (Real.log x) ^ B := by ring
          calc
            4 * (((⌊x⌋₊ : ℝ) + 1) / (T : ℝ)) * psiEnergy ⌊x⌋₊ ≤
                4 * (4 * x / (Real.log x) ^ B) * (4 * x * Real.log x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hE_bd hE_nn (by positivity)
            _ = 64 * x ^ 2 * ((Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (-B)) := by
              rw [Real.rpow_one, Real.rpow_neg hlogx_pos.le]; ring
            _ = 64 * x ^ 2 * (Real.log x) ^ (1 - B) := by
              rw [← Real.rpow_add hlogx_pos]; congr 2
            _ ≤ 64 * x ^ 2 * (Real.log x) ^ (-(A + 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [B]; linarith)
            _ = 64 * (x ^ 2 / (Real.log x) ^ (A + 1)) := by
              rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]; ring
        -- Term 2b: 4 * (2 * (2 * 2^j)) * psiEnergy ≤ 64 * 2^j * x * log x
        have ht2b : 4 * (2 * ((2 * 2 ^ j : ℕ) : ℝ)) * psiEnergy ⌊x⌋₊ ≤
            64 * ((2 ^ j : ℕ) : ℝ) * x * Real.log x := by
          have hc : 4 * (2 * ((2 * 2 ^ j : ℕ) : ℝ)) = 16 * ((2 ^ j : ℕ) : ℝ) := by
            push_cast; ring
          rw [hc]
          calc
            16 * ((2 ^ j : ℕ) : ℝ) * psiEnergy ⌊x⌋₊ ≤
                16 * ((2 ^ j : ℕ) : ℝ) * (4 * x * Real.log x) :=
              mul_le_mul_of_nonneg_left hE_bd (by positivity)
            _ = 64 * ((2 ^ j : ℕ) : ℝ) * x * Real.log x := by ring
        -- Term 3: 4 * x^2 / T * (1 + log (2 * 2^j))^2 ≤ 72 * x^2 / (log x)^(A+1)
        have ht3 : 4 * x ^ 2 / (T : ℝ) * (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ 2 ≤
            72 * (x ^ 2 / (Real.log x) ^ (A + 1)) := by
          have h2jQ : ((2 * 2 ^ j : ℕ) : ℝ) ≤ 2 * x := by
            have hle1 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hle2 : 2 ^ K ≤ Q := Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
            have hleR : ((2 ^ j : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hle1.trans hle2
            push_cast at hleR ⊢
            linarith
          have hlog_2j : 1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ) ≤ 3 * Real.log x := by
            have hpos2j : (0 : ℝ) < ((2 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by norm_num) hRpos
            have hle_log : Real.log ((2 * 2 ^ j : ℕ) : ℝ) ≤ Real.log (2 * x) :=
              Real.log_le_log hpos2j h2jQ
            rw [Real.log_mul (by norm_num) (by linarith)] at hle_log
            have hlog2_lt1 : Real.log 2 < 1 := by
              rw [← Real.log_exp 1]
              exact Real.log_lt_log (by norm_num)
                (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
            linarith
          have hlog_nn : 0 ≤ 1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ) := by
            have h1 : (1 : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by
              exact_mod_cast (by have := hRpos; omega : 1 ≤ 2 * 2 ^ j)
            linarith [Real.log_nonneg h1]
          have hsq : (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
            calc (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ 2
                ≤ (3 * Real.log x) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_2j 2
              _ = 9 * (Real.log x) ^ 2 := by ring
          calc
            4 * x ^ 2 / (T : ℝ) * (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ 2
                = (4 * x ^ 2) * (1 / (T : ℝ)) * (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ 2 := by ring
            _ ≤ (4 * x ^ 2) * (2 / (Real.log x) ^ B) * (9 * (Real.log x) ^ 2) := by gcongr
            _ = 72 * x ^ 2 * ((Real.log x) ^ (2 : ℝ) * (Real.log x) ^ (-B)) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                Real.rpow_neg hlogx_pos.le]
              ring
            _ = 72 * x ^ 2 * (Real.log x) ^ (2 - B) := by
              rw [← Real.rpow_add hlogx_pos]; congr 2
            _ ≤ 72 * x ^ 2 * (Real.log x) ^ (-(A + 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp [B]; linarith)
            _ = 72 * (x ^ 2 / (Real.log x) ^ (A + 1)) := by
              rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv]; ring
        have hsplit2 :
            4 * (((⌊x⌋₊ : ℝ) + 1) / (T : ℝ) + 2 * ((2 * 2 ^ j : ℕ) : ℝ)) * psiEnergy ⌊x⌋₊ =
            4 * (((⌊x⌋₊ : ℝ) + 1) / (T : ℝ)) * psiEnergy ⌊x⌋₊ +
              4 * (2 * ((2 * 2 ^ j : ℕ) : ℝ)) * psiEnergy ⌊x⌋₊ := by ring
        linarith
      refine hsum_dyadic.trans ?_
      calc
        (∑ j ∈ J, ∑ q ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), psiVar x q) ≤
            ∑ j ∈ J, ((2 * (M + 2) ^ 2 + 136) * (x ^ 2 / (Real.log x) ^ (A + 1)) +
              64 * ((2 ^ j : ℕ) : ℝ) * x * Real.log x) :=
          Finset.sum_le_sum hblock_each
        _ = (J.card : ℝ) * ((2 * (M + 2) ^ 2 + 136) * (x ^ 2 / (Real.log x) ^ (A + 1))) +
            64 * (∑ j ∈ J, ((2 ^ j : ℕ) : ℝ)) * x * Real.log x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ (3 * Real.log x) * ((2 * (M + 2) ^ 2 + 136) * (x ^ 2 / (Real.log x) ^ (A + 1))) +
            64 * (2 * (Q : ℝ)) * x * Real.log x := by
          have h1 : (J.card : ℝ) * ((2 * (M + 2) ^ 2 + 136) * (x ^ 2 / (Real.log x) ^ (A + 1))) ≤
              (3 * Real.log x) * ((2 * (M + 2) ^ 2 + 136) * (x ^ 2 / (Real.log x) ^ (A + 1))) :=
            mul_le_mul_of_nonneg_right hJcard (by positivity)
          have h2 : 64 * (∑ j ∈ J, ((2 ^ j : ℕ) : ℝ)) * x * Real.log x ≤
              64 * (2 * (Q : ℝ)) * x * Real.log x := by
            have := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 64)
            have := mul_le_mul_of_nonneg_right this hx0
            exact mul_le_mul_of_nonneg_right this hlogx_pos.le
          linarith
        _ = 128 * (Q : ℝ) * x * Real.log x +
            (6 * (M + 2) ^ 2 + 408) * (x ^ 2 / (Real.log x) ^ A) := by
          have hrp : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
            rw [Real.rpow_add hlogx_pos, Real.rpow_one]
          rw [hrp]
          have hpow_ne : (Real.log x) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
          field_simp [hlogx_pos.ne', hpow_ne]
          ring
    -- Combine small and large parts
    have htotal :
        (∑ q ∈ Finset.Icc 1 Q, psiVar x q) ≤
          C_large * ((Q : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ A) := by
      have h128 : (128 : ℝ) ≤ C_large := le_max_left _ _
      have h7M : 7 * (M + 2) ^ 2 + 408 ≤ C_large := le_max_right _ _
      have hQterm : 128 * (Q : ℝ) * x * Real.log x ≤ C_large * ((Q : ℝ) * x * Real.log x) := by
        have : 0 ≤ (Q : ℝ) * x * Real.log x := by positivity
        nlinarith
      have hxterm : (7 * (M + 2) ^ 2 + 408) * (x ^ 2 / (Real.log x) ^ A) ≤
          C_large * (x ^ 2 / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_right h7M (by positivity)
      linarith
    have hCge : C_large ≤ C_bdh := le_max_left _ _
    exact (hred.trans htotal).trans (mul_le_mul_of_nonneg_right hCge hrhs_base_pos)
  · -- Small x regime: 3 ≤ x < X₁, elementary trivial bound
    have hxlt : x ≤ X₁ := le_of_not_ge hxbig
    have hlog_le : Real.log x ≤ Real.log X₁ := Real.log_le_log (by linarith) hxlt
    have hterm_small : ∀ q ∈ Finset.Icc 1 Q,
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
          (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
              ArithmeticFunction.vonMangoldt n) -
            x / (q.totient : ℝ)) ^ 2)) ≤
        X₁ ^ 3 * (Real.log X₁ + 1) ^ 2 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
      have hqX : (q : ℝ) ≤ X₁ := (by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans (hQx.trans hxlt)
      have hphi1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hinner : ∀ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
          (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
              ArithmeticFunction.vonMangoldt n) -
            x / (q.totient : ℝ)) ^ 2) ≤
          X₁ ^ 2 * (Real.log X₁ + 1) ^ 2 := by
        intro a _
        have hsum_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        have hsum_ub : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
            ArithmeticFunction.vonMangoldt n) ≤ x * Real.log x := by
          calc
            _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log x := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnI := Finset.mem_Icc.mp hn
              have hn_pos : (0 : ℝ) < n := by exact_mod_cast hnI.1
              have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hnI.2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0)
              exact (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans (Real.log_le_log hn_pos hnx)
            _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp [Nat.card_Icc]
            _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hlogx_pos.le
        have hdiv_ub : x / (q.totient : ℝ) ≤ x := div_le_self hx0 hphi1
        have hdiv_nn : 0 ≤ x / (q.totient : ℝ) := by positivity
        have habs : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
              ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ)| ≤
            X₁ * (Real.log X₁ + 1) := by
          have h1 : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
                ArithmeticFunction.vonMangoldt n) - x / (q.totient : ℝ)| ≤
              x * Real.log x + x := by
            rw [abs_le]
            constructor <;> linarith
          have h2 : x * Real.log x + x = x * (Real.log x + 1) := by ring
          rw [h2] at h1
          exact h1.trans (mul_le_mul hxlt (by linarith) (by linarith) (by linarith))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow] at hsq
        exact hsq
      have hcard : (((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)).card : ℝ) ≤ (q : ℝ) := by
        have hc : ((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)).card ≤ q := by
          calc _ ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
            _ = q := by simp [Nat.card_Icc]
        exact_mod_cast hc
      calc
        _ ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
              (X₁ ^ 2 * (Real.log X₁ + 1) ^ 2) := Finset.sum_le_sum hinner
        _ = (((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)).card : ℝ) *
              (X₁ ^ 2 * (Real.log X₁ + 1) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ X₁ * (X₁ ^ 2 * (Real.log X₁ + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (hcard.trans hqX) (by positivity)
        _ = X₁ ^ 3 * (Real.log X₁ + 1) ^ 2 := by ring
    have hsum_small :
        (∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
            (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
                ArithmeticFunction.vonMangoldt n) -
              x / (q.totient : ℝ)) ^ 2)) ≤
        C_small * (Q : ℝ) := by
      calc
        _ ≤ ∑ _q ∈ Finset.Icc 1 Q, C_small := Finset.sum_le_sum hterm_small
        _ = (Q : ℝ) * C_small := by simp [Nat.card_Icc]
        _ = C_small * (Q : ℝ) := by ring
    have hCsm_nn : 0 ≤ C_small := by dsimp [C_small]; positivity
    have h1_le_xlog : (1 : ℝ) ≤ x * Real.log x := by nlinarith
    have hQ_le : (Q : ℝ) ≤ (Q : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ A := by
      have h1 : (Q : ℝ) * 1 ≤ (Q : ℝ) * (x * Real.log x) :=
        mul_le_mul_of_nonneg_left h1_le_xlog (Nat.cast_nonneg Q)
      have h2 : 0 ≤ x ^ 2 / (Real.log x) ^ A := by positivity
      linarith
    calc
      _ ≤ C_small * (Q : ℝ) := hsum_small
      _ ≤ C_small * ((Q : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left hQ_le hCsm_nn
      _ ≤ C_bdh * ((Q : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_base_pos

end
end Bdh1966Aux

theorem Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C_bdh : ℝ, 0 < C_bdh ∧
    ∀ (x : ℝ) (Q : ℕ),
      3 ≤ x → 1 ≤ Q → (Q : ℝ) ≤ x →
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
          (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
              ArithmeticFunction.vonMangoldt n) -
            x / (Nat.totient q : ℝ)) ^ 2)) ≤
        C_bdh * ((Q : ℝ) * x * Real.log x + (x ^ 2) / ((Real.log x) ^ A))) := by
  intro A hA
  obtain ⟨C, hC, hbd⟩ := Bdh1966Aux.bdh_main A hA
  refine ⟨C, hC, fun x Q hx hQ hQx => ?_⟩
  convert hbd x Q hx hQ hQx using 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.filter_congr_decidable _ _ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_congr_decidable _ _ _]
