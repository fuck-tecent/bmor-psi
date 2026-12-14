import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIDecorrelation
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIHybridSq
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMajorAndGenericMinor

/-!
Core infrastructure for Rank-2 simultaneous approximation (`B₁`) and major-arc splitting
in Maynard (2019) Base-10 Restricted Digits Type II estimates.

Contents:
1. 10-smooth / coprime-to-10 factorization `smooth10Part q * coprime10Part q = q`.
2. Major arc frequency sets `majorArcFreqs`, `majorArcFreqsSmooth10`, `majorArcFreqsCoprimeGt1`,
   `simulApproxPairs_eq_empty_of_disjoint_majorArcs`, and `major_arc_coprimeGt1_sum_le`.
3. Separation `≥ d / M^2` for distinct reduced fractions whose denominators share a factor `d`.
4. Multiplicity-weighted `L²` well-spaced bound `sum_F10_sq_multiplicity_le` and the
   single-`q` Cauchy-Schwarz `F10` bound `sum_arc_single_q_cs_le` (for `B₁` Case 2).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section Smooth10Factorization

/-- The 10-smooth part `2^{v₂(q)} * 5^{v₅(q)}` of a natural number `q`. -/
def smooth10Part (q : ℕ) : ℕ :=
  2 ^ (q.factorization 2) * 5 ^ (q.factorization 5)

/-- The coprime-to-10 part `q / smooth10Part q` of a natural number `q`. -/
def coprime10Part (q : ℕ) : ℕ :=
  q / smooth10Part q

lemma smooth10Part_pos (q : ℕ) : 1 ≤ smooth10Part q := by
  unfold smooth10Part
  exact Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)

lemma smooth10Part_dvd {q : ℕ} (_hq : 1 ≤ q) : smooth10Part q ∣ q := by
  unfold smooth10Part
  have hcop : Nat.Coprime (2 ^ q.factorization 2) (5 ^ q.factorization 5) :=
    (by decide : Nat.Coprime 2 5).pow _ _
  exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd q 2) (Nat.ordProj_dvd q 5)

lemma smooth10Part_mul_coprime10Part {q : ℕ} (hq : 1 ≤ q) :
    smooth10Part q * coprime10Part q = q :=
  Nat.mul_div_cancel' (smooth10Part_dvd hq)

lemma smooth10Part_le {q : ℕ} (hq : 1 ≤ q) : smooth10Part q ≤ q :=
  Nat.le_of_dvd (by omega) (smooth10Part_dvd hq)

lemma coprime10Part_pos {q : ℕ} (hq : 1 ≤ q) : 1 ≤ coprime10Part q := by
  have hmul := smooth10Part_mul_coprime10Part hq
  by_contra h0
  have hc0 : coprime10Part q = 0 := by omega
  rw [hc0, mul_zero] at hmul
  omega

lemma coprime10Part_coprime_ten {q : ℕ} (hq : 1 ≤ q) : Nat.Coprime (coprime10Part q) 10 := by
  have hmul := smooth10Part_mul_coprime10Part hq
  have hnot2 : ¬ (2 ∣ coprime10Part q) := by
    intro h2
    have hpow : 2 ^ (q.factorization 2 + 1) ∣ q := by
      rcases h2 with ⟨t, ht⟩
      refine ⟨5 ^ q.factorization 5 * t, ?_⟩
      calc q = smooth10Part q * coprime10Part q := hmul.symm
        _ = (2 ^ q.factorization 2 * 5 ^ q.factorization 5) * (2 * t) := by rw [ht]; rfl
        _ = 2 ^ (q.factorization 2 + 1) * (5 ^ q.factorization 5 * t) := by rw [pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
    omega
  have hnot5 : ¬ (5 ∣ coprime10Part q) := by
    intro h5
    have hpow : 5 ^ (q.factorization 5 + 1) ∣ q := by
      rcases h5 with ⟨t, ht⟩
      refine ⟨2 ^ q.factorization 2 * t, ?_⟩
      calc q = smooth10Part q * coprime10Part q := hmul.symm
        _ = (2 ^ q.factorization 2 * 5 ^ q.factorization 5) * (5 * t) := by rw [ht]; rfl
        _ = 5 ^ (q.factorization 5 + 1) * (2 ^ q.factorization 2 * t) := by rw [pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by omega)).mp hpow
    omega
  have hc2 : Nat.Coprime (coprime10Part q) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hc5 : Nat.Coprime (coprime10Part q) 5 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnot5).symm
  exact hc2.mul_right hc5

lemma smooth10Part_mul_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    smooth10Part (a * b) = smooth10Part a * smooth10Part b := by
  unfold smooth10Part
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Finsupp.add_apply,
    pow_add, pow_add]
  ring

lemma gcd_pow10_dvd_smooth10Part {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    Nat.gcd (10 ^ s) q ∣ smooth10Part q := by
  set g := Nat.gcd (10 ^ s) q
  have hg_dvd_10s : g ∣ 10 ^ s := Nat.gcd_dvd_left _ _
  have hg_dvd_q : g ∣ smooth10Part q * coprime10Part q := by
    rw [smooth10Part_mul_coprime10Part hq]
    exact Nat.gcd_dvd_right _ _
  have hcop10s : Nat.Coprime (coprime10Part q) (10 ^ s) :=
    (coprime10Part_coprime_ten hq).pow_right s
  have hcop_g : Nat.Coprime g (coprime10Part q) :=
    (Nat.Coprime.coprime_dvd_right hg_dvd_10s hcop10s).symm
  exact hcop_g.dvd_of_dvd_mul_right hg_dvd_q

lemma gcd_pow10_le_smooth10Part {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    Nat.gcd (10 ^ s) q ≤ smooth10Part q :=
  Nat.le_of_dvd (smooth10Part_pos q) (gcd_pow10_dvd_smooth10Part hq s)

end Smooth10Factorization

section MajorArcs

/-- Major-arc frequencies `a ∈ nonTenFreqs k` with a rational approximation `b / q`
(`1 ≤ q ≤ Q_maj`) within `Q_maj / (q * 10^k)`. -/
noncomputable def majorArcFreqs (k Q_maj : ℕ) : Finset ℕ := by
  classical
  exact (nonTenFreqs k).filter (fun a =>
    ∃ (q : ℕ) (b : ℤ), 1 ≤ q ∧ q ≤ Q_maj ∧
      |(a : ℝ) / ((10 ^ k : ℕ) : ℝ) - (b : ℝ) / (q : ℝ)| ≤
        (Q_maj : ℝ) / ((q : ℝ) * ((10 ^ k : ℕ) : ℝ)))

/-- 10-smooth major-arc frequencies (`coprime10Part q = 1`). -/
noncomputable def majorArcFreqsSmooth10 (k Q_maj : ℕ) : Finset ℕ := by
  classical
  exact (nonTenFreqs k).filter (fun a =>
    ∃ (q : ℕ) (b : ℤ), 1 ≤ q ∧ q ≤ Q_maj ∧ coprime10Part q = 1 ∧
      |(a : ℝ) / ((10 ^ k : ℕ) : ℝ) - (b : ℝ) / (q : ℝ)| ≤
        (Q_maj : ℝ) / ((q : ℝ) * ((10 ^ k : ℕ) : ℝ)))

/-- Non-10-smooth major-arc frequencies (`majorArcFreqs \ majorArcFreqsSmooth10`),
where every reduced denominator has `coprime10Part q' > 1`. -/
noncomputable def majorArcFreqsCoprimeGt1 (k Q_maj : ℕ) : Finset ℕ := by
  classical
  exact majorArcFreqs k Q_maj \ majorArcFreqsSmooth10 k Q_maj

/-- When `E' ⊆ nonTenFreqs k` is disjoint from `majorArcFreqs k Q_maj` and
`100 * 10^k / (N * K) ≤ Q_maj`, `simulApproxPairs (10^k) N K E'` is empty. -/
lemma simulApproxPairs_eq_empty_of_disjoint_majorArcs {k Q_maj : ℕ} {N K : ℝ}
    (hN : 0 < N) (hK : 0 < K)
    (hQle : 100 * ((10 ^ k : ℕ) : ℝ) / (N * K) ≤ (Q_maj : ℝ))
    (E' : Finset ℕ) (hE' : E' ⊆ nonTenFreqs k) (hdisj : Disjoint E' (majorArcFreqs k Q_maj)) :
    simulApproxPairs (10 ^ k) N K E' = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  unfold simulApproxPairs at hp
  rcases Finset.mem_filter.mp hp with ⟨hprod, q, b₁, _b₂, hq1, hq_le, hd1, _⟩
  have ha1 : p.1 ∈ E' := (Finset.mem_product.mp hprod).1
  have hq_nat : q ≤ Q_maj := by
    have : (q : ℝ) ≤ (Q_maj : ℝ) := hq_le.trans hQle
    exact_mod_cast this
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hXpos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
  have hdist_le : |(p.1 : ℝ) / ((10 ^ k : ℕ) : ℝ) - (b₁ : ℝ) / (q : ℝ)| ≤
      (Q_maj : ℝ) / ((q : ℝ) * ((10 ^ k : ℕ) : ℝ)) := by
    calc |(p.1 : ℝ) / ((10 ^ k : ℕ) : ℝ) - (b₁ : ℝ) / (q : ℝ)|
        ≤ 100 / (N * K * (q : ℝ)) := hd1
      _ = (100 * ((10 ^ k : ℕ) : ℝ) / (N * K)) / ((q : ℝ) * ((10 ^ k : ℕ) : ℝ)) := by
            field_simp [hN.ne', hK.ne', hqpos.ne', hXpos.ne']
      _ ≤ (Q_maj : ℝ) / ((q : ℝ) * ((10 ^ k : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hQle (by positivity)
  have hmem_maj : p.1 ∈ majorArcFreqs k Q_maj := by
    unfold majorArcFreqs
    exact Finset.mem_filter.mpr ⟨hE' ha1, q, b₁, hq1, hq_nat, hdist_le⟩
  exact Finset.disjoint_left.mp hdisj ha1 hmem_maj

/-- Any arc on `Finset.range Y` of radius `E / Y` contains at most `16 * E + 8` grid points. -/
lemma card_arcGridPts_le {Y E : ℕ} (hY : 1 ≤ Y) (θ : ℝ) :
    ((arcGridPts Y E θ).card : ℝ) ≤ 16 * (E : ℝ) + 8 := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hsep : ∀ b₁ ∈ Finset.range Y, ∀ b₂ ∈ Finset.range Y, b₁ ≠ b₂ →
      (1 : ℝ) / (Y : ℝ) ≤ distInt ((b₁ : ℝ) / (Y : ℝ) - (b₂ : ℝ) / (Y : ℝ)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have h1 : b₁ < Y := Finset.mem_range.mp hb₁
    have h2 : b₂ < Y := Finset.mem_range.mp hb₂
    let m : ℤ := round ((b₁ : ℝ) / (Y : ℝ) - (b₂ : ℝ) / (Y : ℝ))
    have hrew : (b₁ : ℝ) / (Y : ℝ) - (b₂ : ℝ) / (Y : ℝ) - (m : ℝ) =
        (((b₁ : ℤ) - (b₂ : ℤ) - m * (Y : ℤ) : ℤ) : ℝ) / (Y : ℝ) := by
      push_cast; field_simp [hYpos.ne']
    have hnz : (b₁ : ℤ) - (b₂ : ℤ) - m * (Y : ℤ) ≠ 0 := by
      intro hz
      have hdiv : (Y : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := ⟨m, by linarith⟩
      rcases hdiv with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra htnz
        have h1t : (1 : ℤ) ≤ |t| := Int.one_le_abs htnz
        have hYt : (Y : ℤ) ≤ |(Y : ℤ) * t| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hY)]; nlinarith
        rw [← ht] at hYt
        have hlt : |(b₁ : ℤ) - (b₂ : ℤ)| < (Y : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      rw [ht0, mul_zero] at ht
      exact hne (by omega)
    have habs1 : (1 : ℝ) ≤ |(((b₁ : ℤ) - (b₂ : ℤ) - m * (Y : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(b₁ : ℤ) - (b₂ : ℤ) - m * (Y : ℤ)| := Int.one_le_abs hnz
      exact_mod_cast this
    unfold distInt
    change |(b₁ : ℝ) / (Y : ℝ) - (b₂ : ℝ) / (Y : ℝ) - (m : ℝ)| ≥ (1 : ℝ) / (Y : ℝ)
    rw [hrew, abs_div, abs_of_pos hYpos]
    exact div_le_div_of_nonneg_right habs1 hYpos.le
  have hsym : arcGridPts Y E θ =
      (Finset.range Y).filter (fun (b : ℕ) => distInt (θ - (b : ℝ) / (Y : ℝ)) ≤ (E : ℝ) / (Y : ℝ)) := by
    unfold arcGridPts
    ext b
    simp only [Finset.mem_filter]
    have hneg : distInt (θ - (b : ℝ) / (Y : ℝ)) = distInt ((b : ℝ) / (Y : ℝ) - θ) := by
      rw [← distInt_neg, neg_sub]
    rw [hneg]
  rw [hsym]
  have hc := card_centers_near_point_le (E := E) hY (δ := (1 : ℝ) / (Y : ℝ)) (by positivity)
    (Finset.range Y) (fun b => (b : ℝ) / (Y : ℝ)) hsep θ
  have hsimp : 4 * (4 * (E : ℝ) / ((1 : ℝ) / (Y : ℝ) * (Y : ℝ)) + 2) = 16 * (E : ℝ) + 8 := by
    field_simp [hYpos.ne']; ring
  linarith

/-- Cardinality of `majorArcFreqs k Q_maj` is at most `24 * Q_maj^3`. -/
lemma card_majorArcFreqs_le {k Q_maj : ℕ} (hQ : 1 ≤ Q_maj) :
    ((majorArcFreqs k Q_maj).card : ℝ) ≤ 24 * (Q_maj : ℝ) ^ 3 := by
  classical
  set Y : ℕ := 10 ^ k
  have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hsub : majorArcFreqs k Q_maj ⊆
      (Finset.Icc 1 Q_maj).biUnion (fun q =>
        (Finset.range q).biUnion (fun r => arcGridPts Y Q_maj ((r : ℝ) / (q : ℝ)))) := by
    intro a ha
    unfold majorArcFreqs at ha
    rcases Finset.mem_filter.mp ha with ⟨ha_nt, q, b, hq1, hq_le, hdist⟩
    have ha_lt : a < Y := (Finset.mem_Ico.mp (nonTenFreqs_subset_Ico k ha_nt)).2
    have hqpos_int : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
    have hqpos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    set r : ℕ := (b % (q : ℤ)).toNat
    have hmod_nn : 0 ≤ b % (q : ℤ) := Int.emod_nonneg b hqpos_int.ne'
    have hmod_lt : b % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos b hqpos_int
    have hr_lt : r < q := by omega
    have hr_cast : (r : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hb_div : (b : ℝ) / (q : ℝ) = (r : ℝ) / (q : ℝ) + ((b / (q : ℤ) : ℤ) : ℝ) := by
      have hid : b = (q : ℤ) * (b / (q : ℤ)) + (r : ℤ) := by
        rw [hr_cast]; exact (Int.mul_ediv_add_emod b (q : ℤ)).symm
      have hidR : (b : ℝ) = (q : ℝ) * ((b / (q : ℤ) : ℤ) : ℝ) + (r : ℝ) := by exact_mod_cast hid
      rw [hidR]; field_simp [hqpos_real.ne']; ring
    have hdist_int : distInt ((a : ℝ) / (Y : ℝ) - (r : ℝ) / (q : ℝ)) ≤ (Q_maj : ℝ) / (Y : ℝ) := by
      have hrew : (a : ℝ) / (Y : ℝ) - (r : ℝ) / (q : ℝ) =
          ((a : ℝ) / (Y : ℝ) - (b : ℝ) / (q : ℝ)) + ((b / (q : ℤ) : ℤ) : ℝ) := by
        rw [hb_div]; ring
      rw [hrew, distInt_add_int]
      calc distInt ((a : ℝ) / (Y : ℝ) - (b : ℝ) / (q : ℝ))
          ≤ |(a : ℝ) / (Y : ℝ) - (b : ℝ) / (q : ℝ) - ((0 : ℤ) : ℝ)| :=
            distInt_le_abs_sub_int _ 0
        _ = |(a : ℝ) / (Y : ℝ) - (b : ℝ) / (q : ℝ)| := by simp
        _ ≤ (Q_maj : ℝ) / ((q : ℝ) * (Y : ℝ)) := hdist
        _ ≤ (Q_maj : ℝ) / (1 * (Y : ℝ)) := by
            have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = (Q_maj : ℝ) / (Y : ℝ) := by rw [one_mul]
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩,
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩⟩
    unfold arcGridPts
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hdist_int⟩
  have hcard_nat : (majorArcFreqs k Q_maj).card ≤
      ∑ q ∈ Finset.Icc 1 Q_maj, ∑ r ∈ Finset.range q, (arcGridPts Y Q_maj ((r : ℝ) / (q : ℝ))).card := by
    calc (majorArcFreqs k Q_maj).card
        ≤ ((Finset.Icc 1 Q_maj).biUnion (fun q =>
            (Finset.range q).biUnion (fun r => arcGridPts Y Q_maj ((r : ℝ) / (q : ℝ))))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Finset.Icc 1 Q_maj,
            ((Finset.range q).biUnion (fun r => arcGridPts Y Q_maj ((r : ℝ) / (q : ℝ)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Finset.Icc 1 Q_maj,
            ∑ r ∈ Finset.range q, (arcGridPts Y Q_maj ((r : ℝ) / (q : ℝ))).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hcard_R : ((majorArcFreqs k Q_maj).card : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 Q_maj, ∑ r ∈ Finset.range q,
        ((arcGridPts Y Q_maj ((r : ℝ) / (q : ℝ))).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hQge1 : (1 : ℝ) ≤ (Q_maj : ℝ) := by exact_mod_cast hQ
  calc ((majorArcFreqs k Q_maj).card : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q_maj, ∑ r ∈ Finset.range q, (16 * (Q_maj : ℝ) + 8) :=
        hcard_R.trans (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
          card_arcGridPts_le hY1 _)
    _ = ∑ q ∈ Finset.Icc 1 Q_maj, (q : ℝ) * (16 * (Q_maj : ℝ) + 8) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q_maj, (Q_maj : ℝ) * (24 * (Q_maj : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqle : (q : ℝ) ≤ (Q_maj : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
        have h16 : 16 * (Q_maj : ℝ) + 8 ≤ 24 * (Q_maj : ℝ) := by linarith
        exact mul_le_mul hqle h16 (by positivity) (by positivity)
    _ = (Q_maj : ℝ) * ((Q_maj : ℝ) * (24 * (Q_maj : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 24 * (Q_maj : ℝ) ^ 3 := by ring

/-- Super-polynomial decay of `F10` summed over all non-10-smooth major arcs
`majorArcFreqsCoprimeGt1 k Q_maj`. -/
theorem major_arc_coprimeGt1_sum_le {a₀ k Q_maj L : ℕ} (ha₀ : a₀ < 10)
    (hQ1 : 1 ≤ Q_maj) (hQ_lt : (Q_maj : ℝ) ≤ (10 : ℝ) ^ (k / 3))
    (hQ_L : (Q_maj : ℝ) ≤ (10 : ℝ) ^ L)
    (hdist_bd : (Q_maj : ℝ) / ((10 ^ k : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹) :
    ∑ a ∈ majorArcFreqsCoprimeGt1 k Q_maj,
        F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
      24 * (Q_maj : ℝ) ^ 3 * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
  classical
  have hpt : ∀ a ∈ majorArcFreqsCoprimeGt1 k Q_maj,
      F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
        Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
    intro a ha
    unfold majorArcFreqsCoprimeGt1 at ha
    rcases Finset.mem_sdiff.mp ha with ⟨hmaj, hnot_sm⟩
    unfold majorArcFreqs at hmaj
    rcases Finset.mem_filter.mp hmaj with ⟨ha_nt, q, b, hq1, hq_le, hdist⟩
    -- Reduce b / q to lowest terms r / q'
    set g : ℕ := Int.gcd b q
    have hg_pos : 1 ≤ g := by
      have : 0 < Int.gcd b q := Int.gcd_pos_of_ne_zero_right b (by omega)
      omega
    have hg_dvd_q : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right b q)
    have hg_dvd_b : (g : ℤ) ∣ b := Int.gcd_dvd_left b q
    set q' : ℕ := q / g
    set r : ℤ := b / (g : ℤ)
    have hq'_mul : g * q' = q := Nat.mul_div_cancel' hg_dvd_q
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) (by omega)
    have hq'_le : q' ≤ Q_maj := le_trans (Nat.div_le_self q g) hq_le
    have hr_mul : (g : ℤ) * r = b := Int.mul_ediv_cancel' hg_dvd_b
    have hfrac_eq : (r : ℝ) / (q' : ℝ) = (b : ℝ) / (q : ℝ) := by
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      have hq'R : (q' : ℝ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
      have hqR : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq'_mul.symm
      have hbR : (b : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hr_mul.symm
      rw [hqR, hbR]; field_simp [hgR, hq'R]
    have hcop_rq' : Int.gcd r q' = 1 := by
      set d := Int.gcd r q'
      have hd_dvd_r : (d : ℤ) ∣ r := Int.gcd_dvd_left r q'
      have hd_dvd_q' : d ∣ q' := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right r q')
      have hgd_dvd_b : ((g * d : ℕ) : ℤ) ∣ b := by
        rw [← hr_mul, Nat.cast_mul]; exact mul_dvd_mul_left (g : ℤ) hd_dvd_r
      have hgd_dvd_q : g * d ∣ q := by
        rw [← hq'_mul]; exact Nat.mul_dvd_mul_left g hd_dvd_q'
      have hgd_dvd_g : g * d ∣ g := Int.dvd_gcd hgd_dvd_b (Int.natCast_dvd_natCast.mpr hgd_dvd_q)
      have hle : g * d ≤ g := Nat.le_of_dvd (by omega) hgd_dvd_g
      have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_right r (by omega)
      nlinarith
    have hdist' : |(a : ℝ) / ((10 ^ k : ℕ) : ℝ) - (r : ℝ) / (q' : ℝ)| ≤
        (Q_maj : ℝ) / ((q' : ℝ) * ((10 ^ k : ℕ) : ℝ)) := by
      rw [hfrac_eq]
      refine hdist.trans ?_
      have hq'_le_q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q g
      have hq'_posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
      have hXpos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hq'_le_q hXpos.le)
    have hcop10_ne1 : coprime10Part q' ≠ 1 := by
      intro h1
      apply hnot_sm
      unfold majorArcFreqsSmooth10
      exact Finset.mem_filter.mpr ⟨ha_nt, q', r, hq'_pos, hq'_le, h1, hdist'⟩
    have hq1_gt1 : 1 < coprime10Part q' := by
      have := coprime10Part_pos hq'_pos; omega
    have hq2_pos : 0 < smooth10Part q' := smooth10Part_pos q'
    have hprod_eq : coprime10Part q' * smooth10Part q' = q' := by
      rw [mul_comm]; exact smooth10Part_mul_coprime10Part hq'_pos
    have hdist_decay :
        |(a : ℝ) / ((10 ^ k : ℕ) : ℝ) - (r : ℝ) / ((coprime10Part q' * smooth10Part q' : ℕ) : ℝ)| ≤
          (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹ := by
      rw [hprod_eq]
      refine hdist'.trans ?_
      have hq'ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
      have hXpos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
      calc (Q_maj : ℝ) / ((q' : ℝ) * ((10 ^ k : ℕ) : ℝ))
          ≤ (Q_maj : ℝ) / (1 * ((10 ^ k : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ = (Q_maj : ℝ) / ((10 ^ k : ℕ) : ℝ) := by rw [one_mul]
        _ ≤ (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹ := hdist_bd
    exact major_arc_F10_decay ha₀ hq1_gt1 hq2_pos (coprime10Part_coprime_ten hq'_pos)
      (by rw [← Nat.cast_mul, hprod_eq]; exact hcop_rq')
      (by rw [hprod_eq]; exact le_trans (by exact_mod_cast hq'_le) hQ_lt)
      (by rw [hprod_eq]; exact le_trans (by exact_mod_cast hq'_le) hQ_L)
      hdist_decay
  calc ∑ a ∈ majorArcFreqsCoprimeGt1 k Q_maj, F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ))
      ≤ ∑ _a ∈ majorArcFreqsCoprimeGt1 k Q_maj,
          Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := Finset.sum_le_sum hpt
    _ = ((majorArcFreqsCoprimeGt1 k Q_maj).card : ℝ) *
          Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((majorArcFreqs k Q_maj).card : ℝ) *
          Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
    _ ≤ 24 * (Q_maj : ℝ) ^ 3 * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) :=
        mul_le_mul_of_nonneg_right (card_majorArcFreqs_le hQ1) (Real.exp_nonneg _)

end MajorArcs

section FractionSeparation

/-- Distinct reduced fractions `b₁ / q₁` and `b₂ / q₂` (`0 ≤ bᵢ < qᵢ ≤ M`, `Nat.Coprime bᵢ qᵢ`)
whose denominators share a common factor `d ≥ 1` are separated mod 1 by at least `d / M^2`. -/
lemma reduced_frac_sep_of_dvd {d M q₁ q₂ b₁ b₂ : ℕ}
    (hd : 1 ≤ d) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq₁M : q₁ ≤ M) (hq₂M : q₂ ≤ M)
    (hd1 : d ∣ q₁) (hd2 : d ∣ q₂)
    (hb₁ : b₁ < q₁) (hb₂ : b₂ < q₂)
    (hc₁ : Nat.Coprime b₁ q₁) (hc₂ : Nat.Coprime b₂ q₂)
    (hne : (q₁, b₁) ≠ (q₂, b₂)) :
    (d : ℝ) / (M : ℝ) ^ 2 ≤ distInt ((b₁ : ℝ) / (q₁ : ℝ) - (b₂ : ℝ) / (q₂ : ℝ)) := by
  rcases hd1 with ⟨m₁, hm₁⟩
  rcases hd2 with ⟨m₂, hm₂⟩
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0
    have hm10 : m₁ = 0 := by omega
    rw [hm10, mul_zero] at hm₁
    omega
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra h0
    have hm20 : m₂ = 0 := by omega
    rw [hm20, mul_zero] at hm₂
    omega
  have hD_pos : (0 : ℝ) < ((d * m₁ * m₂ : ℕ) : ℝ) := by positivity
  let k_int : ℤ := round ((b₁ : ℝ) / (q₁ : ℝ) - (b₂ : ℝ) / (q₂ : ℝ))
  have hrew : (b₁ : ℝ) / (q₁ : ℝ) - (b₂ : ℝ) / (q₂ : ℝ) - (k_int : ℝ) =
      (((b₁ : ℤ) * (m₂ : ℤ) - (b₂ : ℤ) * (m₁ : ℤ) -
        k_int * ((d * m₁ * m₂ : ℕ) : ℤ) : ℤ) : ℝ) / ((d * m₁ * m₂ : ℕ) : ℝ) := by
    have hq1R : (q₁ : ℝ) = (d : ℝ) * (m₁ : ℝ) := by exact_mod_cast hm₁
    have hq2R : (q₂ : ℝ) = (d : ℝ) * (m₂ : ℝ) := by exact_mod_cast hm₂
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hm1ne : (m₁ : ℝ) ≠ 0 := by exact_mod_cast (show m₁ ≠ 0 by omega)
    have hm2ne : (m₂ : ℝ) ≠ 0 := by exact_mod_cast (show m₂ ≠ 0 by omega)
    rw [hq1R, hq2R]; push_cast; field_simp [hdne, hm1ne, hm2ne]
  have hnz : (b₁ : ℤ) * (m₂ : ℤ) - (b₂ : ℤ) * (m₁ : ℤ) - k_int * ((d * m₁ * m₂ : ℕ) : ℤ) ≠ 0 := by
    intro hz
    have hrat : (b₁ : ℝ) / (q₁ : ℝ) - (b₂ : ℝ) / (q₂ : ℝ) = (k_int : ℝ) := by
      have h0 : (b₁ : ℝ) / (q₁ : ℝ) - (b₂ : ℝ) / (q₂ : ℝ) - (k_int : ℝ) = 0 := by
        rw [hrew, hz]; simp
      linarith
    have h1lt : (b₁ : ℝ) / (q₁ : ℝ) < 1 := (div_lt_one (by exact_mod_cast hq₁)).mpr (by exact_mod_cast hb₁)
    have h2lt : (b₂ : ℝ) / (q₂ : ℝ) < 1 := (div_lt_one (by exact_mod_cast hq₂)).mpr (by exact_mod_cast hb₂)
    have h1nn : (0 : ℝ) ≤ (b₁ : ℝ) / (q₁ : ℝ) := by positivity
    have h2nn : (0 : ℝ) ≤ (b₂ : ℝ) / (q₂ : ℝ) := by positivity
    have hk0 : k_int = 0 := by
      have hlt1 : (k_int : ℝ) < 1 := by linarith
      have hgt1 : (-1 : ℝ) < (k_int : ℝ) := by linarith
      have h1Z : k_int < 1 := by exact_mod_cast hlt1
      have h2Z : -1 < k_int := by exact_mod_cast hgt1
      omega
    rw [hk0, zero_mul, sub_zero] at hz
    have heq_nat : b₁ * q₂ = b₂ * q₁ := by
      have heqm : b₁ * m₂ = b₂ * m₁ := by omega
      calc b₁ * q₂ = d * (b₁ * m₂) := by rw [hm₂]; ring
        _ = d * (b₂ * m₁) := by rw [heqm]
        _ = b₂ * q₁ := by rw [hm₁]; ring
    have hdvd12 : q₁ ∣ q₂ := hc₁.symm.dvd_of_dvd_mul_left ⟨b₂, by linarith⟩
    have hdvd21 : q₂ ∣ q₁ := hc₂.symm.dvd_of_dvd_mul_left ⟨b₁, by linarith⟩
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hdvd12 hdvd21
    rw [hqeq] at heq_nat
    have hbeq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right (by omega) heq_nat
    exact hne (Prod.ext hqeq hbeq)
  have habs1 : (1 : ℝ) ≤ |(((b₁ : ℤ) * (m₂ : ℤ) - (b₂ : ℤ) * (m₁ : ℤ) -
      k_int * ((d * m₁ * m₂ : ℕ) : ℤ) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |(b₁ : ℤ) * (m₂ : ℤ) - (b₂ : ℤ) * (m₁ : ℤ) -
        k_int * ((d * m₁ * m₂ : ℕ) : ℤ)| := Int.one_le_abs hnz
    exact_mod_cast this
  have hD_le : ((d * m₁ * m₂ : ℕ) : ℝ) * (d : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hnat : (d * m₁ * m₂) * d ≤ M ^ 2 := by
      calc (d * m₁ * m₂) * d = (d * m₁) * (d * m₂) := by ring
        _ = q₁ * q₂ := by rw [← hm₁, ← hm₂]
        _ ≤ M * M := Nat.mul_le_mul hq₁M hq₂M
        _ = M ^ 2 := (sq M).symm
    exact_mod_cast hnat
  unfold distInt
  change (d : ℝ) / (M : ℝ) ^ 2 ≤ |(b₁ : ℝ) / (q₁ : ℝ) - (b₂ : ℝ) / (q₂ : ℝ) - (k_int : ℝ)|
  rw [hrew, abs_div, abs_of_pos hD_pos]
  calc (d : ℝ) / (M : ℝ) ^ 2
      ≤ (d : ℝ) / (((d * m₁ * m₂ : ℕ) : ℝ) * (d : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD_le
    _ = 1 / ((d * m₁ * m₂ : ℕ) : ℝ) := by
        have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        field_simp [hdne, hD_pos.ne']
    _ ≤ |(((b₁ : ℤ) * (m₂ : ℤ) - (b₂ : ℤ) * (m₁ : ℤ) -
          k_int * ((d * m₁ * m₂ : ℕ) : ℤ) : ℤ) : ℝ)| / ((d * m₁ * m₂ : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right habs1 hD_pos.le

end FractionSeparation

section SingleQCauchySchwarz

/-- Multiplicity-weighted `L²` bound on `F10 a₀ s`: if each bin `[m / 10^s, (m+1) / 10^s)`
(`0 ≤ m < 10^s`) receives at most `M_bin` points `Int.fract (z i)`, then
`∑ i ∈ S, (F10 a₀ s (z i))^2 ≤ 3 * M_bin * (4 + 3 * s)^2 * (10 / 9)^s`. -/
lemma sum_F10_sq_multiplicity_le {ι : Type*} [DecidableEq ι] {a₀ s : ℕ}
    (ha₀ : a₀ < 10) (hs : 1 ≤ s) {M_bin : ℝ} (hM : 0 ≤ M_bin)
    (S : Finset ι) (z : ι → ℝ)
    (hbin : ∀ m ∈ Finset.range (10 ^ s),
      ((S.filter (fun i => Nat.floor (Int.fract (z i) * (10 : ℝ) ^ s) = m)).card : ℝ) ≤ M_bin) :
    ∑ i ∈ S, (F10 a₀ s (z i)) ^ 2 ≤
      3 * M_bin * (4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s := by
  classical
  set N : ℕ := 10 ^ s
  have hNpos : 0 < N := pow_pos (by norm_num) s
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have h10s : ((10 : ℝ) ^ s) = (N : ℝ) := by dsimp [N]; norm_cast
  let bin : ι → ℕ := fun i => Nat.floor (Int.fract (z i) * (10 : ℝ) ^ s)
  have hbin_lt : ∀ i ∈ S, bin i ∈ Finset.range N := by
    intro i _
    rw [Finset.mem_range]
    dsimp [bin]
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity)), h10s]
    exact (mul_lt_iff_lt_one_left hNposR).mpr (Int.fract_lt_one _)
  -- Partition S by bin i ∈ Finset.range N
  have hpart : ∑ i ∈ S, (F10 a₀ s (z i)) ^ 2 =
      ∑ m ∈ Finset.range N, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hbin_lt]
  -- Split Finset.range N into m < N - 1 with m % 2 = 0, m % 2 = 1, and m = N - 1
  have hN_ge2 : 2 ≤ N := by
    dsimp [N]
    calc 2 ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hrange_split :
      ∀ f : ℕ → ℝ,
        ∑ m ∈ Finset.range N, f m =
          (∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = 0), f m) +
          (∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = 1), f m) +
          f (N - 1) := by
    intro f
    have hsplit_last : ∑ m ∈ Finset.range N, f m =
        (∑ m ∈ Finset.range (N - 1), f m) + f (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    rw [hsplit_last]
    have hpar : ∑ m ∈ Finset.range (N - 1), f m =
        (∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = 0), f m) +
        (∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = 1), f m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N - 1)) (fun m => m % 2 = 0)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
    linarith
  -- Bound each parity class c ∈ {0, 1} by M_bin * (4 + 3*s)^2 * (10/9)^s
  have hclass_bd : ∀ c : ℕ,
      ∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = c),
        ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2 ≤
      M_bin * (4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s := by
    intro c
    set C0 := ((Finset.range (N - 1)).filter (fun m => m % 2 = c)).filter
      (fun m => (S.filter (fun i => bin i = m)).Nonempty)
    have hred :
        ∑ m ∈ (Finset.range (N - 1)).filter (fun m => m % 2 = c),
          ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2 =
        ∑ m ∈ C0, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2 := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hne
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    rw [hred]
    -- For each m ∈ C0, pick i_max m maximizing (F10 a₀ s (z i))^2
    let pickI : ∀ m ∈ C0, { i : ι // i ∈ S.filter (fun i => bin i = m) ∧
        ∀ j ∈ S.filter (fun j => bin j = m), (F10 a₀ s (z j)) ^ 2 ≤ (F10 a₀ s (z i)) ^ 2 } := by
      intro m hm
      have hne := (Finset.mem_filter.mp hm).2
      have hex := Finset.exists_max_image (S.filter (fun i => bin i = m))
        (fun i => (F10 a₀ s (z i)) ^ 2) hne
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let x : ℕ → ℝ := fun m => if hm : m ∈ C0 then z (pickI m hm).1 else 0
    have hsum_le : ∑ m ∈ C0, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2 ≤
        M_bin * ∑ m ∈ C0, (F10 a₀ s (x m)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_lt : m ∈ Finset.range N :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1; omega)
      have hcard_le := hbin m hm_lt
      calc ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2
          ≤ ∑ _i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (x m)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            dsimp [x]; simp only [hm, ↓reduceDIte]
            exact (pickI m hm).2.2 j hj
        _ = ((S.filter (fun i => bin i = m)).card : ℝ) * (F10 a₀ s (x m)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M_bin * (F10 a₀ s (x m)) ^ 2 := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    -- Points x m on C0 are 1 / 10^s separated because distinct m₁, m₂ ∈ C0 have |m₁ - m₂| ≥ 2
    -- and 0 ≤ m₁, m₂ ≤ N - 2!
    have hx_sep : ∀ m₁ ∈ C0, ∀ m₂ ∈ C0, m₁ ≠ m₂ →
        1 / (10 : ℝ) ^ s ≤ distInt (x m₁ - x m₂) := by
      intro m₁ hm₁ m₂ hm₂ hne
      have hm1_info := Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1
      have hm2_info := Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1
      have hm1_lt : m₁ < N - 1 := Finset.mem_range.mp hm1_info.1
      have hm2_lt : m₂ < N - 1 := Finset.mem_range.mp hm2_info.1
      have hbin1 : bin (pickI m₁ hm₁).1 = m₁ := (Finset.mem_filter.mp (pickI m₁ hm₁).2.1).2
      have hbin2 : bin (pickI m₂ hm₂).1 = m₂ := (Finset.mem_filter.mp (pickI m₂ hm₂).2.1).2
      have hfr1_lo : (m₁ : ℝ) / (N : ℝ) ≤ Int.fract (x m₁) := by
        dsimp [x]; simp only [hm₁, ↓reduceDIte]
        rw [div_le_iff₀ hNposR, ← h10s]
        have hfl := Nat.floor_le (mul_nonneg (Int.fract_nonneg (z (pickI m₁ hm₁).1)) (by positivity : 0 ≤ (10 : ℝ) ^ s))
        have hcast : ((bin (pickI m₁ hm₁).1 : ℕ) : ℝ) = (m₁ : ℝ) := by exact_mod_cast hbin1
        exact hcast ▸ hfl
      have hfr1_hi : Int.fract (x m₁) < ((m₁ : ℝ) + 1) / (N : ℝ) := by
        dsimp [x]; simp only [hm₁, ↓reduceDIte]
        rw [lt_div_iff₀ hNposR, ← h10s]
        have hfl := Nat.lt_floor_add_one (Int.fract (z (pickI m₁ hm₁).1) * (10 : ℝ) ^ s)
        have hcast : ((bin (pickI m₁ hm₁).1 : ℕ) : ℝ) = (m₁ : ℝ) := by exact_mod_cast hbin1
        dsimp [bin] at hcast; linarith
      have hfr2_lo : (m₂ : ℝ) / (N : ℝ) ≤ Int.fract (x m₂) := by
        dsimp [x]; simp only [hm₂, ↓reduceDIte]
        rw [div_le_iff₀ hNposR, ← h10s]
        have hfl := Nat.floor_le (mul_nonneg (Int.fract_nonneg (z (pickI m₂ hm₂).1)) (by positivity : 0 ≤ (10 : ℝ) ^ s))
        have hcast : ((bin (pickI m₂ hm₂).1 : ℕ) : ℝ) = (m₂ : ℝ) := by exact_mod_cast hbin2
        exact hcast ▸ hfl
      have hfr2_hi : Int.fract (x m₂) < ((m₂ : ℝ) + 1) / (N : ℝ) := by
        dsimp [x]; simp only [hm₂, ↓reduceDIte]
        rw [lt_div_iff₀ hNposR, ← h10s]
        have hfl := Nat.lt_floor_add_one (Int.fract (z (pickI m₂ hm₂).1) * (10 : ℝ) ^ s)
        have hcast : ((bin (pickI m₂ hm₂).1 : ℕ) : ℝ) = (m₂ : ℝ) := by exact_mod_cast hbin2
        dsimp [bin] at hcast; linarith
      -- distInt (x m₁ - x m₂) = distInt (fract (x m₁) - fract (x m₂))
      have hfr_eq : distInt (x m₁ - x m₂) = distInt (Int.fract (x m₁) - Int.fract (x m₂)) := by
        have hrew : x m₁ - x m₂ =
            (Int.fract (x m₁) - Int.fract (x m₂)) + ((⌊x m₁⌋ - ⌊x m₂⌋ : ℤ) : ℝ) := by
          simp only [Int.fract, Int.cast_sub]; ring
        rw [hrew, distInt_add_int]
      rw [hfr_eq, h10s]
      -- Since m₁ % 2 = m₂ % 2 and m₁ ≠ m₂, either m₁ + 2 ≤ m₂ or m₂ + 2 ≤ m₁;
      -- also m₁, m₂ ≤ N - 2, so |fract(x m₁) - fract(x m₂)| ∈ [1/N, 1 - 1/N].
      have hgap : (1 : ℝ) / (N : ℝ) ≤ |Int.fract (x m₁) - Int.fract (x m₂)| ∧
          |Int.fract (x m₁) - Int.fract (x m₂)| ≤ 1 - (1 : ℝ) / (N : ℝ) := by
        have hN_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have : 1 ≤ N := by omega
          exact Nat.cast_sub this
        have hhi_1 : Int.fract (x m₁) ≤ 1 - (1 : ℝ) / (N : ℝ) := by
          have : (m₁ : ℝ) + 1 ≤ (N : ℝ) - 1 := by
            have : m₁ + 1 ≤ N - 1 := by omega
            have hR : ((m₁ + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          calc Int.fract (x m₁) ≤ ((m₁ : ℝ) + 1) / (N : ℝ) := hfr1_hi.le
            _ ≤ ((N : ℝ) - 1) / (N : ℝ) := div_le_div_of_nonneg_right this hNposR.le
            _ = 1 - (1 : ℝ) / (N : ℝ) := by field_simp [hNposR.ne']
        have hhi_2 : Int.fract (x m₂) ≤ 1 - (1 : ℝ) / (N : ℝ) := by
          have : (m₂ : ℝ) + 1 ≤ (N : ℝ) - 1 := by
            have : m₂ + 1 ≤ N - 1 := by omega
            have hR : ((m₂ + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          calc Int.fract (x m₂) ≤ ((m₂ : ℝ) + 1) / (N : ℝ) := hfr2_hi.le
            _ ≤ ((N : ℝ) - 1) / (N : ℝ) := div_le_div_of_nonneg_right this hNposR.le
            _ = 1 - (1 : ℝ) / (N : ℝ) := by field_simp [hNposR.ne']
        have hupp : |Int.fract (x m₁) - Int.fract (x m₂)| ≤ 1 - (1 : ℝ) / (N : ℝ) := by
          rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (x m₁), Int.fract_nonneg (x m₂)]
        refine ⟨?_, hupp⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle2 : (m₁ : ℝ) + 2 ≤ (m₂ : ℝ) := by
            have : m₁ + 2 ≤ m₂ := by omega
            exact_mod_cast this
          have hdiff : (1 : ℝ) / (N : ℝ) ≤ Int.fract (x m₂) - Int.fract (x m₁) := by
            have h1 : ((m₁ : ℝ) + 1) / (N : ℝ) + (1 : ℝ) / (N : ℝ) ≤ (m₂ : ℝ) / (N : ℝ) := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le
            linarith
          have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hdiff
        · have hle2 : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by
            have : m₂ + 2 ≤ m₁ := by omega
            exact_mod_cast this
          have hdiff : (1 : ℝ) / (N : ℝ) ≤ Int.fract (x m₁) - Int.fract (x m₂) := by
            have h1 : ((m₂ : ℝ) + 1) / (N : ℝ) + (1 : ℝ) / (N : ℝ) ≤ (m₁ : ℝ) / (N : ℝ) := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hNposR.le
            linarith
          have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          rw [abs_of_nonneg (by linarith)]; exact hdiff
      -- If |d| ∈ [1/N, 1 - 1/N], then distInt d ≥ 1/N
      set d : ℝ := Int.fract (x m₁) - Int.fract (x m₂)
      let km : ℤ := round d
      unfold distInt
      change (1 : ℝ) / (N : ℝ) ≤ |d - (km : ℝ)|
      by_cases hk0 : km = 0
      · simp only [hk0, Int.cast_zero, sub_zero]; exact hgap.1
      · have hk1 : (1 : ℝ) ≤ |(km : ℝ)| := by
          have : (1 : ℤ) ≤ |km| := Int.one_le_abs hk0
          exact_mod_cast this
        have htri : |(km : ℝ)| - |d| ≤ |d - (km : ℝ)| := by
          have h := abs_add_le ((km : ℝ) - d) d
          rw [sub_add_cancel, abs_sub_comm] at h; linarith
        linarith [hgap.2]
    have hsq := sum_F10_sq_well_spaced_sharp ha₀ s C0 x hx_sep
    calc ∑ m ∈ C0, ∑ i ∈ S.filter (fun i => bin i = m), (F10 a₀ s (z i)) ^ 2
        ≤ M_bin * ∑ m ∈ C0, (F10 a₀ s (x m)) ^ 2 := hsum_le
      _ ≤ M_bin * ((4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s) :=
          mul_le_mul_of_nonneg_left hsq hM
      _ = M_bin * (4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s := by ring
  -- Last bin m = N - 1: each F10 ≤ 1, so sum ≤ M_bin ≤ M_bin * (4 + 3s)^2 * (10/9)^s
  have hlast_bd : ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ s (z i)) ^ 2 ≤
      M_bin * (4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s := by
    have hm_mem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have h1 : ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ s (z i)) ^ 2 ≤ M_bin := by
      calc ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ s (z i)) ^ 2
          ≤ ∑ _i ∈ S.filter (fun i => bin i = N - 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle1 : F10 a₀ s (z i) ≤ 1 := F10_le_one ha₀ s (z i)
            nlinarith [F10_nonneg a₀ s (z i)]
        _ = ((S.filter (fun i => bin i = N - 1)).card : ℝ) := by simp
        _ ≤ M_bin := hbin (N - 1) hm_mem
    have hge1_fac : (1 : ℝ) ≤ (4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s := by
      have h1a : (1 : ℝ) ≤ (4 + 3 * (s : ℝ)) ^ 2 := by
        have hsnn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith
      have h1b : (1 : ℝ) ≤ ((10 : ℝ) / 9) ^ s := one_le_pow₀ (by norm_num)
      nlinarith
    calc ∑ i ∈ S.filter (fun i => bin i = N - 1), (F10 a₀ s (z i)) ^ 2
        ≤ M_bin * 1 := by linarith
      _ ≤ M_bin * ((4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s) :=
          mul_le_mul_of_nonneg_left hge1_fac hM
      _ = M_bin * (4 + 3 * (s : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s := by ring
  rw [hpart, hrange_split]
  linarith [hclass_bd 0, hclass_bd 1, hlast_bd]

/-- **Single-`q` Cauchy-Schwarz `F10` bound (for `B₁` Case 2)**:
For `a₀ < 10`, `2 ≤ k`, `1 ≤ q`, `1 ≤ E_arc`, and `200 * q * E_arc < 10^k`,
summing `F10 a₀ k (a / 10^k)` over all `0 ≤ b < q` and `a ∈ arcGridPts (10^k) E_arc (b / q)`
gives an `L²`-sharpened bound tracking `smooth10Part q` explicitly. -/
theorem sum_arc_single_q_cs_le {a₀ k q E_arc : ℕ} (ha₀ : a₀ < 10)
    (hq : 1 ≤ q) (hE : 1 ≤ E_arc) (hsmall : 200 * q * E_arc < 10 ^ k) :
    ∑ b ∈ Finset.range q,
        ∑ a ∈ arcGridPts (10 ^ k) E_arc ((b : ℝ) / (q : ℝ)),
          F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
      120 * (4 + 3 * (k : ℝ)) ^ 2 * (E_arc : ℝ) ^ ((27 : ℝ) / 77) *
        (((10 ^ k : ℕ) : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) *
        Real.sqrt (6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / ((10 ^ k : ℕ) : ℝ) +
          8 * (smooth10Part q : ℝ)) := by
  classical
  set Y : ℕ := 10 ^ k
  have hYpos : (0 : ℝ) < (Y : ℝ) := by dsimp [Y]; positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hEpos : (0 : ℝ) < (E_arc : ℝ) := by exact_mod_cast hE
  set e₁ : ℕ := Nat.log 10 E_arc + 1
  set s₁ : ℕ := Nat.log 10 (2 * q) + 1
  have hE_lt_10e : E_arc < 10 ^ e₁ := Nat.lt_pow_succ_log_self (by norm_num) E_arc
  have h10e_le_10E : 10 ^ e₁ ≤ 10 * E_arc := by
    dsimp [e₁]; rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
  have h2q_lt_10s1 : 2 * q < 10 ^ s₁ := Nat.lt_pow_succ_log_self (by norm_num) (2 * q)
  have h10s1_le_20q : 10 ^ s₁ ≤ 20 * q := by
    dsimp [s₁]; rw [pow_succ, mul_comm]
    calc 10 * 10 ^ Nat.log 10 (2 * q) ≤ 10 * (2 * q) :=
          Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
      _ = 20 * q := by ring
  have hes_lt_k : e₁ + s₁ < k := by
    have hprod_lt : 10 ^ (e₁ + s₁) < 10 ^ k := by
      rw [pow_add]
      calc 10 ^ e₁ * 10 ^ s₁ ≤ (10 * E_arc) * (20 * q) := Nat.mul_le_mul h10e_le_10E h10s1_le_20q
        _ = 200 * q * E_arc := by ring
        _ < 10 ^ k := hsmall
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp hprod_lt
  set u₁ : ℕ := k - e₁
  set s₂ : ℕ := k - e₁ - s₁
  have hu₁_add : u₁ + e₁ = k := by omega
  have hs_add : s₁ + s₂ = u₁ := by omega
  have hs₂_ge1 : 1 ≤ s₂ := by omega
  have hs₁_ge1 : 1 ≤ s₁ := by dsimp [s₁]; omega
  -- Restrict to b ∈ Finset.range q with nonempty arcGridPts
  set S' : Finset ℕ := (Finset.range q).filter (fun (b : ℕ) => (arcGridPts Y E_arc ((b : ℝ) / (q : ℝ))).Nonempty)
  have hsum_S' :
      ∑ b ∈ Finset.range q, ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)),
          F10 a₀ k ((a : ℝ) / (Y : ℝ)) =
        ∑ b ∈ S', ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)),
          F10 a₀ k ((a : ℝ) / (Y : ℝ)) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hne
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  rw [hsum_S']
  -- Pick maximizer a_b ∈ arcGridPts Y E_arc (b / q) of F10 a₀ u₁ (a / Y)
  let pickA : ∀ b ∈ S', { a : ℕ // a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)) ∧
      ∀ a' ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)),
        F10 a₀ u₁ ((a' : ℝ) / (Y : ℝ)) ≤ F10 a₀ u₁ ((a : ℝ) / (Y : ℝ)) } := by
    intro b hb
    have hne := (Finset.mem_filter.mp hb).2
    have hex := Finset.exists_max_image (arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)))
      (fun a => F10 a₀ u₁ ((a : ℝ) / (Y : ℝ))) hne
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let y : ℕ → ℝ := fun b => if hb : b ∈ S' then ((pickA b hb).1 : ℝ) / (Y : ℝ) else 0
  have hy_arc : ∀ b (hb : b ∈ S'), distInt (y b - (b : ℝ) / (q : ℝ)) ≤ (E_arc : ℝ) / (Y : ℝ) := by
    intro b hb; dsimp [y]; simp only [hb, ↓reduceDIte]
    exact (Finset.mem_filter.mp (pickA b hb).2.1).2
  -- Suffix factor via sum_arcGridPts_F10_mod_pow10_le
  have hstep1 :
      ∑ b ∈ S', ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ)) ≤
        (60 * (E_arc : ℝ) ^ ((27 : ℝ) / 77)) * ∑ b ∈ S', F10 a₀ u₁ (y b) := by
    have h10e_rpow : ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77) ≤ 10 * (E_arc : ℝ) ^ ((27 : ℝ) / 77) := by
      have hle : ((10 ^ e₁ : ℕ) : ℝ) ≤ 10 * (E_arc : ℝ) := by exact_mod_cast h10e_le_10E
      calc ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)
          ≤ (10 * (E_arc : ℝ)) ^ ((27 : ℝ) / 77) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (10 : ℝ) ^ ((27 : ℝ) / 77) * (E_arc : ℝ) ^ ((27 : ℝ) / 77) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 10 * (E_arc : ℝ) ^ ((27 : ℝ) / 77) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (10 : ℝ) ^ ((27 : ℝ) / 77) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 10 := Real.rpow_one 10
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hpt : ∀ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)),
        F10 a₀ k ((a : ℝ) / (Y : ℝ)) ≤
          F10 a₀ u₁ (y b) * F10 a₀ e₁ ((a : ℝ) / ((10 ^ e₁ : ℕ) : ℝ)) := by
      intro a ha
      conv_lhs => rw [← hu₁_add, F10_add]
      have harg : (10 : ℝ) ^ u₁ * ((a : ℝ) / (Y : ℝ)) = (a : ℝ) / ((10 ^ e₁ : ℕ) : ℝ) := by
        dsimp [Y]; rw [← hu₁_add, pow_add]; push_cast
        have h10u : (10 : ℝ) ^ u₁ ≠ 0 := by positivity
        field_simp [h10u]
      rw [harg]
      refine mul_le_mul_of_nonneg_right ?_ (F10_nonneg a₀ e₁ _)
      dsimp [y]; simp only [hb, ↓reduceDIte]
      exact (pickA b hb).2.2 a ha
    calc ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ))
        ≤ F10 a₀ u₁ (y b) *
            ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)),
              F10 a₀ e₁ ((a : ℝ) / ((10 ^ e₁ : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ F10 a₀ u₁ (y b) * (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) :=
          mul_le_mul_of_nonneg_left
            (sum_arcGridPts_F10_mod_pow10_le ha₀ (by omega) hE_lt_10e _) (F10_nonneg a₀ u₁ _)
      _ ≤ F10 a₀ u₁ (y b) * (6 * (10 * (E_arc : ℝ) ^ ((27 : ℝ) / 77))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10e_rpow (by norm_num))
            (F10_nonneg a₀ u₁ _)
      _ = 60 * (E_arc : ℝ) ^ ((27 : ℝ) / 77) * F10 a₀ u₁ (y b) := by ring
  -- Cauchy-Schwarz on F10 a₀ u₁ (y b) = F10 a₀ s₁ (y b) * F10 a₀ s₂ (10^s₁ * y b)
  have hcs :
      ∑ b ∈ S', F10 a₀ u₁ (y b) ≤
        Real.sqrt (∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2) *
          Real.sqrt (∑ b ∈ S', (F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2) := by
    have hfac : ∑ b ∈ S', F10 a₀ u₁ (y b) =
        ∑ b ∈ S', F10 a₀ s₁ (y b) * F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hs_add, F10_add]
    rw [hfac, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S'
      (fun b => F10 a₀ s₁ (y b)) (fun b => F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b))
    have hnn : 0 ≤ ∑ b ∈ S', F10 a₀ s₁ (y b) * F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (F10_nonneg a₀ s₁ _) (F10_nonneg a₀ s₂ _)
    calc ∑ b ∈ S', F10 a₀ s₁ (y b) * F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)
        = Real.sqrt ((∑ b ∈ S', F10 a₀ s₁ (y b) * F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2) *
            (∑ b ∈ S', (F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2)) :=
          Real.sqrt_le_sqrt hsq
  -- Factor 1: y b are 1 / 10^s₁ separated
  have hy_sep : ∀ b₁ ∈ S', ∀ b₂ ∈ S', b₁ ≠ b₂ →
      1 / (10 : ℝ) ^ s₁ ≤ distInt (y b₁ - y b₂) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have h1 : b₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
    have h2 : b₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
    have hcenter : (1 : ℝ) / (q : ℝ) ≤ distInt ((b₁ : ℝ) / (q : ℝ) - (b₂ : ℝ) / (q : ℝ)) := by
      let m : ℤ := round ((b₁ : ℝ) / (q : ℝ) - (b₂ : ℝ) / (q : ℝ))
      have hrew : (b₁ : ℝ) / (q : ℝ) - (b₂ : ℝ) / (q : ℝ) - (m : ℝ) =
          (((b₁ : ℤ) - (b₂ : ℤ) - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
        push_cast; field_simp [hqpos.ne']
      have hnz : (b₁ : ℤ) - (b₂ : ℤ) - m * (q : ℤ) ≠ 0 := by
        intro hz
        have hm0 : m = 0 := by
          by_contra hmnz
          have h1m : (1 : ℤ) ≤ |m| := Int.one_le_abs hmnz
          have hqm : (q : ℤ) ≤ |m * (q : ℤ)| := by
            rw [abs_mul, abs_of_pos (show (0 : ℤ) < (q : ℤ) by exact_mod_cast hq)]; nlinarith
          have hlt : |(b₁ : ℤ) - (b₂ : ℤ)| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
          have heq : (b₁ : ℤ) - (b₂ : ℤ) = m * (q : ℤ) := by omega
          rw [← heq] at hqm; omega
        rw [hm0, zero_mul, sub_zero] at hz
        exact hne (by omega)
      have habs1 : (1 : ℝ) ≤ |(((b₁ : ℤ) - (b₂ : ℤ) - m * (q : ℤ) : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(b₁ : ℤ) - (b₂ : ℤ) - m * (q : ℤ)| := Int.one_le_abs hnz
        exact_mod_cast this
      unfold distInt
      change (1 : ℝ) / (q : ℝ) ≤ |(b₁ : ℝ) / (q : ℝ) - (b₂ : ℝ) / (q : ℝ) - (m : ℝ)|
      rw [hrew, abs_div, abs_of_pos hqpos]
      exact div_le_div_of_nonneg_right habs1 hqpos.le
    have htri : distInt ((b₁ : ℝ) / (q : ℝ) - (b₂ : ℝ) / (q : ℝ)) ≤
        distInt (y b₁ - (b₁ : ℝ) / (q : ℝ)) + distInt (y b₁ - y b₂) +
          distInt (y b₂ - (b₂ : ℝ) / (q : ℝ)) := by
      have hrew : (b₁ : ℝ) / (q : ℝ) - (b₂ : ℝ) / (q : ℝ) =
          -(y b₁ - (b₁ : ℝ) / (q : ℝ)) + ((y b₁ - y b₂) + (y b₂ - (b₂ : ℝ) / (q : ℝ))) := by ring
      rw [hrew]
      have h1t := distInt_triangle (-(y b₁ - (b₁ : ℝ) / (q : ℝ)))
        ((y b₁ - y b₂) + (y b₂ - (b₂ : ℝ) / (q : ℝ)))
      rw [distInt_neg] at h1t
      have h2t := distInt_triangle (y b₁ - y b₂) (y b₂ - (b₂ : ℝ) / (q : ℝ))
      linarith
    have h2EY : 2 * ((E_arc : ℝ) / (Y : ℝ)) ≤ 1 / (2 * (q : ℝ)) := by
      have hsmR : 200 * (q : ℝ) * (E_arc : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hsmall.le
      rw [mul_div_assoc', div_le_div_iff₀ hYpos (by positivity)]
      nlinarith
    have h10s1_inv : 1 / (10 : ℝ) ^ s₁ ≤ 1 / (2 * (q : ℝ)) := by
      have hlt : 2 * (q : ℝ) ≤ (10 : ℝ) ^ s₁ := by exact_mod_cast h2q_lt_10s1.le
      exact one_div_le_one_div_of_le (by positivity) hlt
    have hd1 := hy_arc b₁ hb₁
    have hd2 := hy_arc b₂ hb₂
    have hhalf : (1 : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
      field_simp [hqpos.ne']; ring
    linarith
  have hfac1 : ∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2 ≤
      (4 + 3 * (s₁ : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s₁ :=
    sum_F10_sq_well_spaced_sharp ha₀ s₁ S' y hy_sep
  -- Factor 2: bin multiplicity of z b = 10^s₁ * y b at scale 10^s₂
  set M_bin : ℝ := 6400 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) + 8 * (smooth10Part q : ℝ)
  have hM_nn : 0 ≤ M_bin := by dsimp [M_bin]; positivity
  have hbin_mult : ∀ m ∈ Finset.range (10 ^ s₂),
      ((S'.filter (fun b =>
        Nat.floor (Int.fract ((10 : ℝ) ^ s₁ * y b) * (10 : ℝ) ^ s₂) = m)).card : ℝ) ≤ M_bin := by
    intro m _
    set Bm := S'.filter (fun b =>
      Nat.floor (Int.fract ((10 : ℝ) ^ s₁ * y b) * (10 : ℝ) ^ s₂) = m)
    set g : ℕ := Nat.gcd (10 ^ s₁) q
    have hg_pos : 1 ≤ g := by
      have : 0 < Nat.gcd (10 ^ s₁) q := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right _ _
    have hg_dvd_10 : g ∣ 10 ^ s₁ := Nat.gcd_dvd_left _ _
    set q' : ℕ := q / g
    set m10 : ℕ := 10 ^ s₁ / g
    have hq'_mul : g * q' = q := Nat.mul_div_cancel' hg_dvd_q
    have hm10_mul : g * m10 = 10 ^ s₁ := Nat.mul_div_cancel' hg_dvd_10
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) (by omega)
    have hcop_m10 : Nat.Coprime m10 q' := Nat.coprime_div_gcd_div_gcd (by omega)
    -- Map b ↦ (m10 * b) % q' ∈ Finset.range q'
    set GoodC : Finset ℕ := (Finset.range q').filter (fun (c : ℕ) =>
      distInt ((c : ℝ) / (q' : ℝ) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) ≤
        (2 : ℝ) / ((10 ^ s₂ : ℕ) : ℝ))
    have hmaps : ∀ b ∈ Bm, (m10 * b) % q' ∈ GoodC := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbS', hfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      -- 1) distInt (10^s₁ * y b - m / 10^s₂) ≤ 1 / 10^s₂
      have h10s2_pos : (0 : ℝ) < ((10 ^ s₂ : ℕ) : ℝ) := by positivity
      have hfl_lo : (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) ≤ Int.fract ((10 : ℝ) ^ s₁ * y b) := by
        rw [div_le_iff₀ h10s2_pos, Nat.cast_pow, Nat.cast_ofNat, ← hfl]
        exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity))
      have hfl_hi : Int.fract ((10 : ℝ) ^ s₁ * y b) < ((m : ℝ) + 1) / ((10 ^ s₂ : ℕ) : ℝ) := by
        rw [lt_div_iff₀ h10s2_pos, Nat.cast_pow, Nat.cast_ofNat, ← hfl]
        exact Nat.lt_floor_add_one _
      have hd_bin : distInt ((10 : ℝ) ^ s₁ * y b - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) ≤
          1 / ((10 ^ s₂ : ℕ) : ℝ) := by
        have hrew : (10 : ℝ) ^ s₁ * y b - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) =
            (Int.fract ((10 : ℝ) ^ s₁ * y b) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) +
              ((⌊(10 : ℝ) ^ s₁ * y b⌋ : ℤ) : ℝ) := by
          simp only [Int.fract]; ring
        rw [hrew, distInt_add_int]
        calc distInt (Int.fract ((10 : ℝ) ^ s₁ * y b) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ))
            ≤ |Int.fract ((10 : ℝ) ^ s₁ * y b) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) - ((0 : ℤ) : ℝ)| :=
              distInt_le_abs_sub_int _ 0
          _ = Int.fract ((10 : ℝ) ^ s₁ * y b) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) := by
              rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith)]
          _ ≤ 1 / ((10 ^ s₂ : ℕ) : ℝ) := by
              have : ((m : ℝ) + 1) / ((10 ^ s₂ : ℕ) : ℝ) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) =
                  1 / ((10 ^ s₂ : ℕ) : ℝ) := by ring
              linarith
      -- 2) distInt (10^s₁ * y b - ((m10 * b) % q') / q') ≤ 1 / 10^s₂
      have hd_pert : distInt ((10 : ℝ) ^ s₁ * y b - (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ)) ≤
          1 / ((10 ^ s₂ : ℕ) : ℝ) := by
        have hq'posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
        have hgposR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        have hrat_eq : (10 : ℝ) ^ s₁ * ((b : ℝ) / (q : ℝ)) =
            (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ) + (((m10 * b) / q' : ℕ) : ℝ) := by
          have hdiv := (Nat.div_add_mod (m10 * b) q').symm
          have hdivR : (m10 : ℝ) * (b : ℝ) = (q' : ℝ) * (((m10 * b) / q' : ℕ) : ℝ) +
              (((m10 * b) % q' : ℕ) : ℝ) := by exact_mod_cast hdiv
          have hqR : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by exact_mod_cast hq'_mul.symm
          have h10R : (10 : ℝ) ^ s₁ = (g : ℝ) * (m10 : ℝ) := by exact_mod_cast hm10_mul.symm
          rw [hqR, h10R]
          have : (g : ℝ) * (m10 : ℝ) * ((b : ℝ) / ((g : ℝ) * (q' : ℝ))) =
              ((m10 : ℝ) * (b : ℝ)) / (q' : ℝ) := by field_simp [hgposR.ne', hq'posR.ne']
          rw [this, hdivR]; field_simp [hq'posR.ne']; ring
        set t_int : ℤ := round (y b - (b : ℝ) / (q : ℝ))
        have hdy : |y b - (b : ℝ) / (q : ℝ) - (t_int : ℝ)| ≤ (E_arc : ℝ) / (Y : ℝ) := hy_arc b hbS'
        have hrew : (10 : ℝ) ^ s₁ * y b - (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ) =
            (10 : ℝ) ^ s₁ * (y b - (b : ℝ) / (q : ℝ) - (t_int : ℝ)) +
              ((((10 ^ s₁ : ℕ) : ℤ) * t_int + (((m10 * b) / q' : ℕ) : ℤ) : ℤ) : ℝ) := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
          rw [Nat.cast_pow, Nat.cast_ofNat]
          linarith [hrat_eq]
        rw [hrew, distInt_add_int]
        calc distInt ((10 : ℝ) ^ s₁ * (y b - (b : ℝ) / (q : ℝ) - (t_int : ℝ)))
            ≤ |(10 : ℝ) ^ s₁ * (y b - (b : ℝ) / (q : ℝ) - (t_int : ℝ)) - ((0 : ℤ) : ℝ)| :=
              distInt_le_abs_sub_int _ 0
          _ = (10 : ℝ) ^ s₁ * |y b - (b : ℝ) / (q : ℝ) - (t_int : ℝ)| := by
              rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (by positivity)]
          _ ≤ (10 : ℝ) ^ s₁ * ((E_arc : ℝ) / (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left hdy (by positivity)
          _ ≤ (10 : ℝ) ^ s₁ * ((10 : ℝ) ^ e₁ / (Y : ℝ)) := by
              have hle : (E_arc : ℝ) ≤ (10 : ℝ) ^ e₁ := by exact_mod_cast hE_lt_10e.le
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hYpos.le) (by positivity)
          _ = 1 / ((10 ^ s₂ : ℕ) : ℝ) := by
              have hk_eq : s₁ + e₁ + s₂ = k := by omega
              have hYeq : (Y : ℝ) = (10 : ℝ) ^ s₁ * (10 : ℝ) ^ e₁ * ((10 ^ s₂ : ℕ) : ℝ) := by
                dsimp [Y]; rw [← hk_eq, pow_add, pow_add]; push_cast; ring
              rw [hYeq]
              have h1 : (10 : ℝ) ^ s₁ ≠ 0 := by positivity
              have h2 : (10 : ℝ) ^ e₁ ≠ 0 := by positivity
              have h3 : ((10 ^ s₂ : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h1, h2, h3]
      -- Triangle inequality
      have htri : distInt ((((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) ≤
          distInt ((10 : ℝ) ^ s₁ * y b - (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ)) +
            distInt ((10 : ℝ) ^ s₁ * y b - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) := by
        have hrew : (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ) - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) =
            -((10 : ℝ) ^ s₁ * y b - (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ)) +
              ((10 : ℝ) ^ s₁ * y b - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) := by ring
        rw [hrew]
        have ht := distInt_triangle (-((10 : ℝ) ^ s₁ * y b - (((m10 * b) % q' : ℕ) : ℝ) / (q' : ℝ)))
          ((10 : ℝ) ^ s₁ * y b - (m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ))
        rwa [distInt_neg] at ht
      have h2sum : 1 / ((10 ^ s₂ : ℕ) : ℝ) + 1 / ((10 ^ s₂ : ℕ) : ℝ) =
          (2 : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) := by ring
      linarith
    -- Each fiber over c ∈ GoodC has size ≤ g
    have hfiber_le : ∀ c ∈ GoodC,
        (Bm.filter (fun b => (m10 * b) % q' = c)).card ≤ g := by
      intro c _
      set Fb := Bm.filter (fun b => (m10 * b) % q' = c)
      have hinj : Set.InjOn (fun b => b / q') (Fb : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ hqeq
        have hmod1 : (m10 * b₁) % q' = c := (Finset.mem_filter.mp hb₁).2
        have hmod2 : (m10 * b₂) % q' = c := (Finset.mem_filter.mp hb₂).2
        have hcong : m10 * b₁ ≡ m10 * b₂ [MOD q'] := hmod1.trans hmod2.symm
        have hbcong : b₁ ≡ b₂ [MOD q'] := Nat.ModEq.cancel_left_of_coprime hcop_m10.symm hcong
        have h1 := Nat.div_add_mod b₁ q'
        have h2 := Nat.div_add_mod b₂ q'
        change b₁ / q' = b₂ / q' at hqeq
        change b₁ % q' = b₂ % q' at hbcong
        rw [hqeq, hbcong] at h1
        omega
      have hmaps_g : ∀ b ∈ Fb, b / q' ∈ Finset.range g := by
        intro b hb
        have hb_lt : b < q :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
        rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega), hq'_mul]
        exact hb_lt
      calc Fb.card ≤ (Finset.range g).card := Finset.card_le_card_of_injOn (fun b => b / q') hmaps_g hinj
        _ = g := Finset.card_range g
    -- Bound GoodC.card via card_centers_near_point_le
    have hGoodC_le : (GoodC.card : ℝ) ≤ 32 * (q' : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) + 8 := by
      have hq'posR : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
      have hsep_q' : ∀ c₁ ∈ Finset.range q', ∀ c₂ ∈ Finset.range q', c₁ ≠ c₂ →
          (1 : ℝ) / (q' : ℝ) ≤ distInt ((c₁ : ℝ) / (q' : ℝ) - (c₂ : ℝ) / (q' : ℝ)) := by
        intro c₁ hc₁ c₂ hc₂ hne
        have h1 : c₁ < q' := Finset.mem_range.mp hc₁
        have h2 : c₂ < q' := Finset.mem_range.mp hc₂
        let kt : ℤ := round ((c₁ : ℝ) / (q' : ℝ) - (c₂ : ℝ) / (q' : ℝ))
        have hrew : (c₁ : ℝ) / (q' : ℝ) - (c₂ : ℝ) / (q' : ℝ) - (kt : ℝ) =
            (((c₁ : ℤ) - (c₂ : ℤ) - kt * (q' : ℤ) : ℤ) : ℝ) / (q' : ℝ) := by
          push_cast; field_simp [hq'posR.ne']
        have hnz : (c₁ : ℤ) - (c₂ : ℤ) - kt * (q' : ℤ) ≠ 0 := by
          intro hz
          have hkt0 : kt = 0 := by
            by_contra hknz
            have h1k : (1 : ℤ) ≤ |kt| := Int.one_le_abs hknz
            have hqk : (q' : ℤ) ≤ |kt * (q' : ℤ)| := by
              rw [abs_mul, abs_of_pos (show (0 : ℤ) < (q' : ℤ) by exact_mod_cast hq'_pos)]; nlinarith
            have hlt : |(c₁ : ℤ) - (c₂ : ℤ)| < (q' : ℤ) := by rw [abs_lt]; constructor <;> omega
            have heq : (c₁ : ℤ) - (c₂ : ℤ) = kt * (q' : ℤ) := by omega
            rw [← heq] at hqk; omega
          rw [hkt0, zero_mul, sub_zero] at hz; exact hne (by omega)
        have habs1 : (1 : ℝ) ≤ |(((c₁ : ℤ) - (c₂ : ℤ) - kt * (q' : ℤ) : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |(c₁ : ℤ) - (c₂ : ℤ) - kt * (q' : ℤ)| := Int.one_le_abs hnz
          exact_mod_cast this
        unfold distInt
        change (1 : ℝ) / (q' : ℝ) ≤ |(c₁ : ℝ) / (q' : ℝ) - (c₂ : ℝ) / (q' : ℝ) - (kt : ℝ)|
        rw [hrew, abs_div, abs_of_pos hq'posR]
        exact div_le_div_of_nonneg_right habs1 hq'posR.le
      have hsym : GoodC = (Finset.range q').filter (fun (c : ℕ) =>
          distInt ((m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) - (c : ℝ) / (q' : ℝ)) ≤
            ((2 : ℕ) : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) := by
        dsimp [GoodC]; ext c; simp only [Finset.mem_filter]
        rw [← distInt_neg, neg_sub]
      rw [hsym]
      have hc := card_centers_near_point_le (Y := 10 ^ s₂) (E := 2)
        (Nat.one_le_pow s₂ 10 (by norm_num)) (δ := (1 : ℝ) / (q' : ℝ)) (by positivity)
        (Finset.range q') (fun c => (c : ℝ) / (q' : ℝ)) hsep_q' ((m : ℝ) / ((10 ^ s₂ : ℕ) : ℝ))
      have h10s2_ne : ((10 ^ s₂ : ℕ) : ℝ) ≠ 0 := by positivity
      have hsimp : 4 * (4 * ((2 : ℕ) : ℝ) / ((1 : ℝ) / (q' : ℝ) * ((10 ^ s₂ : ℕ) : ℝ)) + 2) =
          32 * (q' : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) + 8 := by
        push_cast; field_simp [hq'posR.ne', h10s2_ne]; ring
      linarith
    have hBm_card : Bm.card ≤ GoodC.card * g := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ c ∈ GoodC, (Bm.filter (fun b => (m10 * b) % q' = c)).card
          ≤ ∑ _c ∈ GoodC, g := Finset.sum_le_sum hfiber_le
        _ = GoodC.card * g := by rw [Finset.sum_const, smul_eq_mul]
    have hg_le_sm : (g : ℝ) ≤ (smooth10Part q : ℝ) := by
      exact_mod_cast gcd_pow10_le_smooth10Part hq s₁
    have hgq'_eq : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hq'_mul
    have h10s2_lo : (Y : ℝ) ≤ 200 * (q : ℝ) * (E_arc : ℝ) * ((10 ^ s₂ : ℕ) : ℝ) := by
      have hnat : Y ≤ 200 * q * E_arc * 10 ^ s₂ := by
        have hk_eq : e₁ + s₁ + s₂ = k := by omega
        dsimp [Y]; rw [← hk_eq, pow_add, pow_add]
        have h1 : 10 ^ e₁ * 10 ^ s₁ ≤ 200 * q * E_arc := by
          calc 10 ^ e₁ * 10 ^ s₁ ≤ (10 * E_arc) * (20 * q) := Nat.mul_le_mul h10e_le_10E h10s1_le_20q
            _ = 200 * q * E_arc := by ring
        exact Nat.mul_le_mul_right (10 ^ s₂) h1
      exact_mod_cast hnat
    have h10s2_pos : (0 : ℝ) < ((10 ^ s₂ : ℕ) : ℝ) := by positivity
    have hq_div_10s2 : (q : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) ≤ 200 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ) := by
      rw [div_le_div_iff₀ h10s2_pos hYpos]
      nlinarith
    calc (Bm.card : ℝ) ≤ (GoodC.card : ℝ) * (g : ℝ) := by exact_mod_cast hBm_card
      _ ≤ (32 * (q' : ℝ) / ((10 ^ s₂ : ℕ) : ℝ) + 8) * (g : ℝ) :=
          mul_le_mul_of_nonneg_right hGoodC_le (by positivity)
      _ = 32 * ((g : ℝ) * (q' : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) + 8 * (g : ℝ) := by ring
      _ = 32 * ((q : ℝ) / ((10 ^ s₂ : ℕ) : ℝ)) + 8 * (g : ℝ) := by rw [hgq'_eq]
      _ ≤ 32 * (200 * ((q : ℝ) ^ 2 * (E_arc : ℝ)) / (Y : ℝ)) + 8 * (smooth10Part q : ℝ) := by
          linarith
      _ = M_bin := by dsimp [M_bin]; ring
  have hfac2 := sum_F10_sq_multiplicity_le ha₀ hs₂_ge1 hM_nn S'
    (fun b => (10 : ℝ) ^ s₁ * y b) hbin_mult
  -- Combine Factor 1 and Factor 2
  have hsqrt_prod :
      Real.sqrt (∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2) *
        Real.sqrt (∑ b ∈ S', (F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2) ≤
      2 * (4 + 3 * (k : ℝ)) ^ 2 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) * Real.sqrt M_bin := by
    have hs1_le_k : (4 + 3 * (s₁ : ℝ)) ≤ 4 + 3 * (k : ℝ) := by
      have : (s₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show s₁ ≤ k by omega)
      linarith
    have hs2_le_k : (4 + 3 * (s₂ : ℝ)) ≤ 4 + 3 * (k : ℝ) := by
      have : (s₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show s₂ ≤ k by omega)
      linarith
    have hpow_comb : ((10 : ℝ) / 9) ^ s₁ * ((10 : ℝ) / 9) ^ s₂ ≤
        ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) := by
      rw [← pow_add, hs_add]
      have h1 := ten_div_nine_pow_le_rpow u₁
      have hu₁_le : ((10 ^ u₁ : ℕ) : ℝ) ≤ (Y : ℝ) / (E_arc : ℝ) := by
        rw [le_div_iff₀ hEpos]
        have hnat : 10 ^ u₁ * E_arc ≤ Y := by
          dsimp [Y]; rw [← hu₁_add, pow_add]
          exact Nat.mul_le_mul_left (10 ^ u₁) hE_lt_10e.le
        exact_mod_cast hnat
      calc ((10 : ℝ) / 9) ^ u₁ ≤ ((10 ^ u₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 21) := by
            simpa [Nat.cast_pow, Nat.cast_ofNat] using h1
        _ ≤ ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) :=
            Real.rpow_le_rpow (by positivity) hu₁_le (by norm_num)
    have hprod_le :
        (∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2) *
          (∑ b ∈ S', (F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2) ≤
        (2 * (4 + 3 * (k : ℝ)) ^ 2 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) * Real.sqrt M_bin) ^ 2 := by
      have hsq_rhs :
          (2 * (4 + 3 * (k : ℝ)) ^ 2 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) * Real.sqrt M_bin) ^ 2 =
          4 * (4 + 3 * (k : ℝ)) ^ 4 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) * M_bin := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM_nn]
        have hrp : (((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42)) ^ 2 =
            ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hrp]; ring
      rw [hsq_rhs]
      have h12 := mul_le_mul hfac1 hfac2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h4k : (4 + 3 * (s₁ : ℝ)) ^ 2 * (4 + 3 * (s₂ : ℝ)) ^ 2 ≤ (4 + 3 * (k : ℝ)) ^ 4 := by
        have h1 : (4 + 3 * (s₁ : ℝ)) ^ 2 ≤ (4 + 3 * (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hs1_le_k 2
        have h2 : (4 + 3 * (s₂ : ℝ)) ^ 2 ≤ (4 + 3 * (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hs2_le_k 2
        calc (4 + 3 * (s₁ : ℝ)) ^ 2 * (4 + 3 * (s₂ : ℝ)) ^ 2
            ≤ (4 + 3 * (k : ℝ)) ^ 2 * (4 + 3 * (k : ℝ)) ^ 2 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (4 + 3 * (k : ℝ)) ^ 4 := by ring
      calc (∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2) *
            (∑ b ∈ S', (F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2)
          ≤ ((4 + 3 * (s₁ : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s₁) *
              (3 * M_bin * (4 + 3 * (s₂ : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ s₂) := h12
        _ = 3 * ((4 + 3 * (s₁ : ℝ)) ^ 2 * (4 + 3 * (s₂ : ℝ)) ^ 2) *
              (((10 : ℝ) / 9) ^ s₁ * ((10 : ℝ) / 9) ^ s₂) * M_bin := by ring
        _ ≤ 3 * (4 + 3 * (k : ℝ)) ^ 4 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) * M_bin := by
            have hstep := mul_le_mul h4k hpow_comb (by positivity) (by positivity)
            have h3 := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 3)
            have h4 := mul_le_mul_of_nonneg_right h3 hM_nn
            linarith
        _ ≤ 4 * (4 + 3 * (k : ℝ)) ^ 4 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) * M_bin := by
            have hnn : 0 ≤ (4 + 3 * (k : ℝ)) ^ 4 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 21) * M_bin := by
              positivity
            linarith
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc Real.sqrt ((∑ b ∈ S', (F10 a₀ s₁ (y b)) ^ 2) *
            (∑ b ∈ S', (F10 a₀ s₂ ((10 : ℝ) ^ s₁ * y b)) ^ 2))
        ≤ Real.sqrt ((2 * (4 + 3 * (k : ℝ)) ^ 2 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) *
            Real.sqrt M_bin) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = 2 * (4 + 3 * (k : ℝ)) ^ 2 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) * Real.sqrt M_bin :=
          Real.sqrt_sq (by positivity)
  calc ∑ b ∈ S', ∑ a ∈ arcGridPts Y E_arc ((b : ℝ) / (q : ℝ)), F10 a₀ k ((a : ℝ) / (Y : ℝ))
      ≤ (60 * (E_arc : ℝ) ^ ((27 : ℝ) / 77)) * ∑ b ∈ S', F10 a₀ u₁ (y b) := hstep1
    _ ≤ (60 * (E_arc : ℝ) ^ ((27 : ℝ) / 77)) *
          (2 * (4 + 3 * (k : ℝ)) ^ 2 * ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) *
            Real.sqrt M_bin) :=
        mul_le_mul_of_nonneg_left (hcs.trans hsqrt_prod) (by positivity)
    _ = 120 * (4 + 3 * (k : ℝ)) ^ 2 * (E_arc : ℝ) ^ ((27 : ℝ) / 77) *
          ((Y : ℝ) / (E_arc : ℝ)) ^ ((1 : ℝ) / 42) * Real.sqrt M_bin := by ring

end SingleQCauchySchwarz

end Maynard2019PrimesMissingDecimalDigit
