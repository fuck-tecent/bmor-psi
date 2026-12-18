import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Perron
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.TypeI

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
The orthogonality argument is adapted to arbitrary finite intervals and the conductor loss is scaled with k.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

open Finset
noncomputable section

set_option maxHeartbeats 1000000 in
lemma ap_unit_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M E a X H : ℕ), 1 ≤ M → 1 ≤ E → Nat.Coprime a M →
      1 ≤ H → X ≤ H → ∀ B : Fin k → Finset ℕ, Positive B → (∀ i, segment (B i)) →
      (∀ i, ∀ n ∈ B i, n ≤ H) →
      ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (coeff B n : ℂ)‖ ≤
        C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 2000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  obtain ⟨C, hC1, hchar⟩ := char_coeff_bound hGRH k hk
  refine ⟨C, hC1, fun M E a X H hM hE hcop hH hX B hB hs hb => ?_⟩
  have : NeZero M := ⟨by omega⟩
  have : NeZero E := ⟨by omega⟩
  have : NeZero (M * E) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hchar' (χ : DirichletCharacter ℂ M) :
      ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) *
        (coeff B n : ℂ)‖ ≤ C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 2000) *
          ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
    have h := hchar (M * E) H X hH hX (χ.changeLevel (dvd_mul_right M E)) B hB hs hb
    simpa only [GoldbachQuasiRh.q5y, Nat.cast_mul] using h
  have ha_unit : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr hcop
  have htot_pos : 0 < M.totient := Nat.totient_pos.mpr hM
  have htot_ne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  have hident : (M.totient : ℂ) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (coeff B n : ℂ)) =
      ∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ *
        ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (coeff B n : ℂ) := by
    have h1 : ∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ *
        ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (coeff B n : ℂ) =
        ∑ n ∈ Finset.Icc 1 X, (∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ * χ (n : ZMod M)) *
          ((if n.Coprime E then (1 : ℂ) else 0) * (coeff B n : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [h1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod M)]
    have hmod_iff : (a : ZMod M) = (n : ZMod M) ↔ n % M = a % M := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
      rfl
    by_cases hmod : n % M = a % M
    · have hzm : (a : ZMod M) = (n : ZMod M) := hmod_iff.mpr hmod
      by_cases hE' : n.Coprime E <;> simp [hmod, hzm, hE']
    · have hzm : (a : ZMod M) ≠ (n : ZMod M) := mt hmod_iff.mp hmod
      simp [hmod, hzm]
  have hcard_char : Fintype.card (DirichletCharacter ℂ M) = M.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
  have hnorm_rhs : ‖(M.totient : ℂ) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E), (coeff B n : ℂ))‖ ≤
      (M.totient : ℝ) * (C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 2000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100)) := by
    rw [hident]
    calc ‖∑ χ : DirichletCharacter ℂ M, χ (a : ZMod M)⁻¹ *
            ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (coeff B n : ℂ)‖
        ≤ ∑ χ : DirichletCharacter ℂ M, ‖χ (a : ZMod M)⁻¹ *
            ∑ n ∈ Finset.Icc 1 X, χ (n : ZMod M) * (if n.Coprime E then (1 : ℂ) else 0) * (coeff B n : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ M, C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 2000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_mul (χ.norm_le_one _) (hchar' χ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (M.totient : ℝ) * (C * ((M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 2000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_char, nsmul_eq_mul]
  rw [norm_mul, Complex.norm_natCast] at hnorm_rhs
  exact le_of_mul_le_mul_left hnorm_rhs (by exact_mod_cast htot_pos)

variable {k H X M a : ℕ}

lemma cancel_mod_mul (D u v M : ℕ) (hm : 1 ≤ M) :
    (D * u) % M = (D * v) % M ↔ u % (M / M.gcd D) = v % (M / M.gcd D) := by
  change Nat.ModEq M (D * u) (D * v) ↔ Nat.ModEq (M / M.gcd D) u v
  constructor
  · exact Nat.ModEq.cancel_left_div_gcd hm
  · intro h
    apply Nat.ModEq.of_dvd _ (h.mul_left' D)
    have hd := mul_dvd_mul (Nat.gcd_dvd_right M D) (dvd_refl (M / M.gcd D))
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left M D)] at hd

lemma ap_linear_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M D a X H : ℕ), 1 ≤ M → 1 ≤ H → X ≤ H →
      ∀ B : Fin k → Finset ℕ, Positive B → (∀ i, segment (B i)) →
        (∀ i, ∀ n ∈ B i, n ≤ H) →
      |∑ n ∈ (Icc 1 X).filter (fun n => (D * n) % M = a % M ∧ n.Coprime M), coeff B n| ≤
        C * (M : ℝ) ^ ((1 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  obtain ⟨C,hC,hu⟩ := ap_unit_bound hGRH k hk
  refine ⟨C,hC,?_⟩
  intro M D a X H hm hH hX B hB hs hb
  let S := (Icc 1 X).filter fun n => (D * n) % M = a % M ∧ n.Coprime M
  by_cases he : S.Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨_,heq,hvM⟩ := mem_filter.mp hv
    let N := M / M.gcd D
    have hNd : N ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hN := Nat.pos_of_dvd_of_pos hNd hm
    have hset : S = (Icc 1 X).filter (fun n => n % N = v % N ∧ n.Coprime M) := by
      refine filter_congr fun n _ => ?_
      rw [← heq, cancel_mod_mul D n v M hm]
    change |∑ n ∈ S, coeff B n| ≤ _
    rw [hset, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    refine (hu N M v X H hN hm (hvM.coprime_dvd_right hNd) hH hX B hB hs hb).trans ?_
    have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
    have hle : ((N : ℝ) * (M : ℝ)) ^ ((1 : ℝ) / 2000) ≤ (M : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hNM : (N : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hm hNd
      calc
        _ ≤ ((M : ℝ) * (M : ℝ)) ^ ((1 : ℝ) / 2000) := by gcongr
        _ = _ := by
          rw [Real.mul_rpow hm'.le hm'.le, ← Real.rpow_add hm']
          norm_num
    gcongr
  · change |∑ n ∈ S, coeff B n| ≤ _
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, abs_zero]
    positivity

def shrink (H : ℕ) (B : Fin k → Finset ℕ) (d : Fin k → ℕ) (i : Fin k) :=
  (Icc 1 H).filter fun n => d i * n ∈ B i

lemma shrink_pos (H : ℕ) (B : Fin k → Finset ℕ) (d : Fin k → ℕ) :
    Positive (shrink H B d) := fun _ _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1

lemma shrink_small (H : ℕ) (B : Fin k → Finset ℕ) (d : Fin k → ℕ) :
    ∀ i, ∀ n ∈ shrink H B d i, n ≤ H := fun _ _ hn => (mem_Icc.mp (mem_filter.mp hn).1).2

lemma shrink_segment (H : ℕ) (B : Fin k → Finset ℕ) (hs : ∀ i, segment (B i)) (d : Fin k → ℕ) :
    ∀ i, segment (shrink H B d i) := by
  intro i a ha b hb n han hnb
  obtain ⟨haI,hda⟩ := mem_filter.mp ha
  obtain ⟨hbI,hdb⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp haI).1.trans han, hnb.trans (mem_Icc.mp hbI).2⟩,
    hs i _ hda _ hdb _ (Nat.mul_le_mul_left _ han) (Nat.mul_le_mul_left _ hnb)⟩

def gcdT (M : ℕ) (m : Fin k → ℕ) (i : Fin k) := (m i).gcd M

def divBox (k M : ℕ) := choices (fun _ : Fin k => M.divisors)

lemma gcdT_mem (hm : 1 ≤ M) (m : Fin k → ℕ) : gcdT M m ∈ divBox k M :=
  mem_choices.mpr fun _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, Nat.ne_of_gt hm⟩

lemma coprime_remove_gcd {n M : ℕ} (hs : Squarefree n) :
    (n / n.gcd M).Coprime M := by
  have h := Nat.gcd_dvd_left n M
  have hc : (n.gcd M).Coprime (n / n.gcd M) :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' h])
  apply Nat.coprime_of_dvd
  intro p hp hpq hpm
  have hpg : p ∣ n.gcd M := Nat.dvd_gcd (hpq.trans (Nat.div_dvd_of_dvd h)) hpm
  exact hp.ne_one (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hpg hpq))

lemma valT_mul (d n : Fin k → ℕ) :
    valT (fun i => d i * n i) = valT d * valT n := prod_mul_distrib

lemma signT_mul (d n : Fin k → ℕ) (hd : d ∈ divBox k M) (hn : (valT n).Coprime M) :
    signT (fun i => d i * n i) = signT d * signT n := by
  unfold signT
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hdi : d i ∣ M := Nat.dvd_of_mem_divisors (mem_choices.mp hd i)
  have hcop := ((hn.coprime_dvd_left (dvd_valT n i)).coprime_dvd_right hdi).symm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]

/- With nonzero sign the quotient by each coordinate gcd is a unit.
   Within one such stratum the remaining product satisfies a linear congruence. -/
set_option maxHeartbeats 900000 in
lemma gcd_stratum (B : Fin k → Finset ℕ) (hB : Positive B) (hb : ∀ i, ∀ n ∈ B i, n ≤ H)
    (d : Fin k → ℕ) (hd : d ∈ divBox k M) (a X : ℕ) :
    ∑ m ∈ ((choices B).filter (fun m => valT m ∈
      (Icc 1 X).filter (fun n => n % M = a % M))).filter (fun m => gcdT M m = d), signT m =
      signT d * ∑ u ∈ (Icc 1 (X / valT d)).filter
        (fun u => valT d * u % M = a % M ∧ u.Coprime M), coeff (shrink H B d) u := by
  let S := ((choices B).filter (fun m => valT m ∈
      (Icc 1 X).filter (fun n => n % M = a % M))).filter (fun m => gcdT M m = d)
  let T := S.filter (fun m => ∀ i, (m i / d i).Coprime M)
  have heq : ∑ m ∈ T, signT m = ∑ m ∈ S, signT m := by
    refine sum_subset (filter_subset _ _) fun m hm hmt => ?_
    by_contra hn
    apply hmt
    refine mem_filter.mpr ⟨hm, fun i => ?_⟩
    have hi : (ArithmeticFunction.moebius (m i) : ℝ) ≠ 0 :=
      prod_ne_zero_iff.mp hn i (mem_univ i)
    have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
      (show ArithmeticFunction.moebius (m i) ≠ 0 by exact_mod_cast hi)
    rw [← (mem_filter.mp hm).2]
    exact coprime_remove_gcd hsq
  have hdpos (i) : 0 < d i := Nat.pos_of_mem_divisors (mem_choices.mp hd i)
  have hD : 0 < valT d := prod_pos fun i _ => hdpos i
  rw [← heq, sum_coeff_filter, mul_sum]
  symm
  refine sum_bij (fun n _ i => d i * n i) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnB,hnu⟩ := mem_filter.mp hn
    obtain ⟨hu,hmod,hcop⟩ := mem_filter.mp hnu
    have hcop' (i) : (n i).Coprime M := hcop.coprime_dvd_left (dvd_valT n i)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_choices.mpr ?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun i => (mem_filter.mp (mem_choices.mp hnB i)).2
    · rw [valT_mul]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hD (mem_Icc.mp hu).1,
        by simpa only [mul_comm (valT d)] using (Nat.le_div_iff_mul_le hD).mp (mem_Icc.mp hu).2⟩, hmod⟩
    · funext i
      exact ((hcop' i).gcd_mul_right_cancel (d i)).trans
        (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors (mem_choices.mp hd i)))
    · intro i
      rw [Nat.mul_div_cancel_left _ (hdpos i)]
      exact hcop' i
  · intro n _ n' _ he
    exact funext fun i => Nat.eq_of_mul_eq_mul_left (hdpos i) (congrFun he i)
  · intro m hm
    obtain ⟨hms,hcp⟩ := mem_filter.mp hm
    obtain ⟨hmf,hmd⟩ := mem_filter.mp hms
    obtain ⟨hmb,hmv⟩ := mem_filter.mp hmf
    have hdvd (i) : d i ∣ m i := by
      rw [← hmd]
      exact Nat.gcd_dvd_left _ _
    let n := fun i => m i / d i
    have he : (fun i => d i * n i) = m := funext fun i => Nat.mul_div_cancel' (hdvd i)
    have hv : valT d * valT n = valT m := by rw [← valT_mul, he]
    have hnb : n ∈ choices (shrink H B d) := by
      refine mem_choices.mpr fun i => mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd (hB i _ (mem_choices.mp hmb i)) (hdvd i)) (hdpos i)
      · exact (Nat.div_le_self _ _).trans (hb i _ (mem_choices.mp hmb i))
      · rw [show d i * n i = m i from congrFun he i]
        exact mem_choices.mp hmb i
    obtain ⟨hmX,hmM⟩ := mem_filter.mp hmv
    refine ⟨n, mem_filter.mpr ⟨hnb, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨valT_pos (shrink_pos H B d) hnb, ?_⟩, ?_, ?_⟩⟩, he⟩
    · rw [Nat.le_div_iff_mul_le hD, mul_comm, hv]
      exact (mem_Icc.mp hmX).2
    · rwa [hv]
    · exact Nat.Coprime.prod_left fun i _ => hcp i
  · intro n hn
    exact (signT_mul d n hd (mem_filter.mp (mem_filter.mp hn).2).2.2).symm

lemma ap_initial_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H X M a : ℕ), 1 ≤ H → X ≤ H → 1 ≤ M →
      ∀ B : Fin k → Finset ℕ, Positive B → (∀ i, segment (B i)) →
      (∀ i, ∀ n ∈ B i, n ≤ H) →
      |∑ n ∈ (Icc 1 X).filter (fun n => n % M = a % M), coeff B n| ≤
        C * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
  obtain ⟨C,hC,hlin⟩ := ap_linear_bound hGRH k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let e : ℝ := (1 / 1000) / (k : ℝ)
  obtain ⟨D,hD,hdiv⟩ := divisors_card_div_rpow_le e (by unfold e; positivity)
  refine ⟨D ^ k * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hC, ?_⟩
  intro H X M a hH hX hM B hB hs hb
  have hmp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hcard : ((divBox k M).card : ℝ) ≤ D ^ k * (M : ℝ) ^ ((1 : ℝ) / 1000) := by
    simp only [divBox, choices, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv M hM) k).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hmp.le, show e * k = 1 / 1000 from div_mul_cancel₀ _ hk'.ne']
  let S := (choices B).filter (fun m => valT m ∈ (Icc 1 X).filter (fun n => n % M = a % M))
  rw [sum_coeff_filter]
  have hmap : ∀ m ∈ S, gcdT M m ∈ divBox k M := fun m _ => gcdT_mem hM m
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ divBox k M, C * (M : ℝ) ^ ((1 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) := by
      refine sum_le_sum fun d hd => ?_
      rw [gcd_stratum B hB hb d hd a X, abs_mul]
      exact (mul_le_mul (abs_signT_le_one d)
        (hlin M (valT d) a (X / valT d) H hM hH ((Nat.div_le_self _ _).trans hX)
          (shrink H B d) (shrink_pos H B d) (shrink_segment H B hs d) (shrink_small H B d))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ D ^ k * (M : ℝ) ^ ((1 : ℝ) / 1000) *
        (C * (M : ℝ) ^ ((1 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [show (2 : ℝ) / 1000 = 1 / 1000 + 1 / 1000 by norm_num, Real.rpow_add hmp]
      ring

lemma segment_window (H : ℕ) (m Δ : ℝ) : segment (window H m Δ) := by
  intro a ha b hb n ha' hb'
  obtain ⟨⟨ha1,_⟩,ha2,_⟩ := mem_window.mp ha
  obtain ⟨⟨_,hb1⟩,_,hb2⟩ := mem_window.mp hb
  exact mem_window.mpr ⟨⟨ha1.trans ha',hb'.trans hb1⟩,ha2.trans (by exact_mod_cast ha'),
    le_trans (by exact_mod_cast hb') hb2⟩

lemma ap_windows (hGRH : GoldbachQuasiRh.q7f (1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ (Y : Fin k → ℝ) (Δ : ℝ),
      ∀ X ≤ H, APBound C H X (coeff (windows H Y Δ)) := by
  obtain ⟨C,hC,hap⟩ := ap_initial_bound hGRH k hk
  refine ⟨2 * C, by linarith, ?_⟩
  intro H hH Y Δ X hX M a hM
  let B := windows H Y Δ
  let T := fun N => (Icc 1 N).filter fun n => n % M = a % M
  have hb (N) (hN : N ≤ H) :
      |∑ n ∈ T N, coeff B n| ≤ C * (M : ℝ) ^ ((2 : ℝ) / 1000) * ((H : ℝ) + 1) ^ ((77 : ℝ) / 100) :=
    hap H N M a hH hN hM B (windows_pos _ _ _) (fun _ => segment_window _ _ _)
      fun _ _ hn => (mem_window.mp hn).1.2
  rcases eq_or_ne X 0 with rfl|h0
  · simp; positivity
  have ht : T (H-X) ⊆ T (H-1) := filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  have hset : (Ioo (H-X) H).filter (fun n => n % M = a % M) = T (H-1) \ T (H-X) := by
    ext n
    simp only [T, mem_sdiff, mem_filter, mem_Ioo, mem_Icc]
    omega
  rw [hset, eq_sub_of_add_eq (sum_sdiff ht (f := coeff B))]
  exact (abs_sub _ _).trans ((add_le_add (hb (H-1) (by omega)) (hb (H-X) (by omega))).trans_eq (by ring))

end
end ShiftedPrimeWindow
