import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart055

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.PhiBuchstab

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem buchstab_next_source_carrier (N d : ℕ) {q : ℕ} (hq : q.Prime) :
    sieveCarrier N (d * q) (d * N) q =
      sourceSieveCarrier N (d * q) ((d * q) * N) q := by
  have hprod : ordinarySievePrimeProduct ((d * q) * N) q =
      ordinarySievePrimeProduct (d * N) q := by
    unfold ordinarySievePrimeProduct
    rw [show (d * q) * N = q * (d * N) by ring,
      primeWindow_mul_of_prime_above (d * N) hq le_rfl]
  have hsel : Sifted (d * N) (d * q) q := by
    rw [sifted_mul_iff]
    refine ⟨fun r hr hc hz => siftedLE_of_dvd_modulus (dvd_mul_right d N) q
      r hr hc hz.le, ?_⟩
    intro r hr _ hrq hrd
    have heq : r = q := (Nat.dvd_prime hq).mp hrd |>.resolve_left hr.ne_one
    subst r
    exact (lt_irrefl (q : ℝ)) hrq
  have heq := sourceSieveCarrier_eq_ite N (d * q) (d * N) (q : ℝ)
  rw [ite_eq_left hsel] at heq
  rw [← heq]
  ext p
  simp only [sourceSieveCarrier, mem_filter, sifted_iff_product_coprime, hprod]

theorem source_buchstab_selected_modulus (N d : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    (sourceSieveCount N d (d * N) z : ℝ) =
      (sourceSieveCount N d (d * N) w : ℝ) +
        ∑ q ∈ primeWindow (d * N) z w,
          (sourceSieveCount N (d * q) ((d * q) * N) (q : ℝ) : ℝ) := by
  have h := goldbach_buchstab N d (d * N) hzw
  have hd (x : ℝ) : sieveCount N d (d * N) x = sourceSieveCount N d (d * N) x := by
    unfold sieveCount sourceSieveCount
    rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right d N)]
  rw [hd z, hd w] at h
  have hsum :
      (∑ q ∈ primeWindow (d * N) z w, sieveCount N (d * q) (d * N) q) =
        ∑ q ∈ primeWindow (d * N) z w,
          sourceSieveCount N (d * q) ((d * q) * N) q := by
    apply sum_congr rfl
    intro q hq
    unfold sieveCount sourceSieveCount
    rw [buchstab_next_source_carrier N d (mem_primeWindow.mp hq).1]
  rw [hsum] at h
  have he : sourceSieveCount N d (d * N) z =
      sourceSieveCount N d (d * N) w +
        ∑ q ∈ primeWindow (d * N) z w,
          sourceSieveCount N (d * q) ((d * q) * N) q := by omega
  exact_mod_cast he

theorem wuBoxPhi_buchstab {i N : ℕ} {δ s t : ℝ} (W : Fin i → Finset ℕ)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 ≤ (N : ℝ) ^ (1 / 2 - δ) / d)
    (hs : 0 < s) (hst : s ≤ t) :
    wuBoxPhi N δ W t = wuBoxPhi N δ W s +
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ q ∈ primeWindow (d * N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          (sourceSieveCount N (d * q) ((d * q) * N) q : ℝ) := by
  unfold wuBoxPhi convolutionSieveCount boxConvolutionSupport
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hcut : wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s :=
    rpow_le_rpow_of_exponent_le (hQ d hd) (one_div_le_one_div_of_le hs hst)
  rw [source_buchstab_selected_modulus N d hcut, mul_add]

theorem buchstab_shifted_parameter {Q q s t : ℝ}
    (hQ : 1 < Q) (hq : 1 < q) (hs : 0 < s) (ht : 0 < t)
    (hlo : Q ^ (1 / t) ≤ q) (hhi : q < Q ^ (1 / s)) :
    s - 1 < log (Q / q) / log q ∧ log (Q / q) / log q ≤ t - 1 := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < log q := log_pos hq
  have hl := log_le_log (rpow_pos_of_pos hQ0 _) hlo
  have hu := log_lt_log hq0 hhi
  rw [log_rpow hQ0] at hl hu
  have hlow : log Q / t ≤ log q := by simpa [div_eq_mul_inv, mul_comm] using hl
  have hhigh : log q < log Q / s := by simpa [div_eq_mul_inv, mul_comm] using hu
  have hlt : s < log Q / log q :=
    (lt_div_iff₀ hlogq).mpr (by nlinarith [(lt_div_iff₀ hs).mp hhigh])
  have hle : log Q / log q ≤ t :=
    (div_le_iff₀ hlogq).mpr (by nlinarith [(div_le_iff₀ ht).mp hlow])
  rw [log_div hQ0.ne' hq0.ne', sub_div, div_self hlogq.ne']
  constructor <;> linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaTerms

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def wuOmega1 (N d : ℕ) (δ t : ℝ) : ℝ :=
  2 * (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d t) : ℝ)

noncomputable def wuOmega2 (N d : ℕ) (δ s t : ℝ) : ℝ :=
  ∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
    (sourceSieveCount N (d * p) (d * N) (wuLocalCutoff N δ d t) : ℝ)

noncomputable def wuOmega3 (N d : ℕ) (δ s t : ℝ) : ℝ :=
  ∑ p₃ ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
    ∑ p₂ ∈ primeWindow N (wuLocalCutoff N δ d t) (p₃ : ℝ),
      ∑ p₁ ∈ primeWindow N (wuLocalCutoff N δ d t) (p₂ : ℝ),
        (sourceSieveCount N (d * p₁ * p₂ * p₃) (d * p₁ * N) (p₂ : ℝ) : ℝ)

noncomputable def wuOmega1Sum {i : ℕ} (N : ℕ) (δ t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * wuOmega1 N d δ t

noncomputable def wuOmega2Sum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * wuOmega2 N d δ s t

noncomputable def wuOmega3Sum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * wuOmega3 N d δ s t

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3Labels

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def omega3Quotient (N d p1 p2 p3 ell : ℕ) : ℕ :=
  (N - ell) / (d * p1 * p2 * p3)

def omega3Cofactor (d p1 p2 n : ℕ) : ℕ := d * n * p1 * p2

def Omega3Strengthened (N d p1 p2 n : ℕ) : Prop :=
  (p1 * p2).Coprime (d * N) ∧ n.Coprime (d * N) ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < p2 → q ≠ p1 → ¬q ∣ n

def Omega3BadD (N d ell : ℕ) : Prop := ¬d.Coprime ((N - ell) / d)

theorem omega3_prime_output_lt {N ell : ℕ} (hN : 4 ≤ N) (heven : Even N)
    (hell : ell.Prime) (hellN : ell ≤ N) : ell < N := by
  have hnp : ¬N.Prime := by
    intro hp
    have h2 : 2 ∣ N := even_iff_two_dvd.mp heven
    have : N = 2 := (Nat.dvd_prime hp).mp h2 |>.resolve_left (by decide) |>.symm
    omega
  exact lt_of_le_of_ne hellN (fun h => hnp (h ▸ hell))

theorem omega3_quotient_equation {N d p1 p2 p3 ell : ℕ}
    (hell : ell < N) (hdiv : d * p1 * p2 * p3 ∣ N - ell) :
    0 < omega3Quotient N d p1 p2 p3 ell ∧
      omega3Cofactor d p1 p2 (omega3Quotient N d p1 p2 p3 ell) * p3 = N - ell ∧
      ell = N - omega3Cofactor d p1 p2 (omega3Quotient N d p1 p2 p3 ell) * p3 ∧
      omega3Cofactor d p1 p2 (omega3Quotient N d p1 p2 p3 ell) * p3 ≤ N := by
  have hmul := Nat.mul_div_cancel' hdiv
  have heq : omega3Cofactor d p1 p2 (omega3Quotient N d p1 p2 p3 ell) * p3 =
      N - ell := by
    dsimp [omega3Cofactor, omega3Quotient]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hpos : 0 < omega3Quotient N d p1 p2 p3 ell := by
    by_contra h
    have hz : omega3Quotient N d p1 p2 p3 ell = 0 := by omega
    simp only [hz, omega3Cofactor, mul_zero, zero_mul] at heq
    omega
  refine ⟨hpos, heq, ?_, heq ▸ Nat.sub_le N ell⟩
  rw [heq, Nat.sub_sub_self hell.le]

theorem omega3_complement_div {N d p1 p2 p3 ell : ℕ}
    (hd : 0 < d) (hdiv : d * p1 * p2 * p3 ∣ N - ell) :
    (N - ell) / d = p1 * p2 * p3 * omega3Quotient N d p1 p2 p3 ell := by
  have h := Nat.mul_div_cancel' hdiv
  change d * p1 * p2 * p3 * omega3Quotient N d p1 p2 p3 ell = N - ell at h
  rw [← h]
  simpa only [mul_assoc] using
    Nat.mul_div_cancel_left (p1 * p2 * p3 * omega3Quotient N d p1 p2 p3 ell) hd

theorem omega3_quotient_coprime_of_output {N d p1 p2 p3 ell : ℕ}
    (hell : ell.Prime) (hellN : ell ≤ N) (hnot : ¬ell ∣ N)
    (hdiv : d * p1 * p2 * p3 ∣ N - ell) :
    (omega3Quotient N d p1 p2 p3 ell).Coprime N := by
  apply Nat.coprime_of_dvd
  intro q hq hqn hqN
  have hn : omega3Quotient N d p1 p2 p3 ell ∣ N - ell := by
    refine ⟨d * p1 * p2 * p3, ?_⟩
    exact (Nat.mul_div_cancel' hdiv).symm.trans (mul_comm _ _)
  have hqell : q ∣ ell := by
    have := Nat.dvd_sub hqN (hqn.trans hn)
    simpa only [Nat.sub_sub_self hellN] using this
  have he : q = ell := (Nat.dvd_prime hell).mp hqell |>.resolve_left hq.ne_one
  exact hnot (he ▸ hqN)

theorem omega3_strengthened_of_source {N d p1 p2 p3 ell : ℕ}
    (hd : 0 < d) (h1 : p1.Prime) (h1N : p1.Coprime N) (h2N : p2.Coprime N)
    (hell : ell.Prime) (hellN : ell ≤ N)
    (hdiv : d * p1 * p2 * p3 ∣ N - ell)
    (hsieve : Sifted (d * p1 * N) (N - ell) (p2 : ℝ))
    (hgoodd : ¬Omega3BadD N d ell) (hgoodN : ¬ell ∣ N) :
    Omega3Strengthened N d p1 p2 (omega3Quotient N d p1 p2 p3 ell) := by
  let n := omega3Quotient N d p1 p2 p3 ell
  have hdcomp : d.Coprime (p1 * p2 * p3 * n) := by
    have h : d.Coprime ((N - ell) / d) := by simpa [Omega3BadD] using hgoodd
    simpa only [omega3_complement_div hd hdiv] using h
  have hpaird : (p1 * p2).Coprime d :=
    (hdcomp.of_dvd_right (by exact ⟨p3 * n, by ring⟩)).symm
  have hnd : n.Coprime d :=
    (hdcomp.of_dvd_right (dvd_mul_left n (p1 * p2 * p3))).symm
  have hnN : n.Coprime N := omega3_quotient_coprime_of_output hell hellN hgoodN hdiv
  refine ⟨hpaird.mul_right (h1N.mul_left h2N), hnd.mul_right hnN, ?_⟩
  intro q hq hsmall hne hqn
  have hqd : q.Coprime d := hnd.of_dvd_left hqn
  have hqN : q.Coprime N := hnN.of_dvd_left hqn
  have hq1 : q.Coprime p1 := (Nat.coprime_primes hq h1).mpr hne
  apply hsieve q hq ((hqd.mul_right hq1).mul_right hqN) hsmall
  have hn : n ∣ N - ell := by
    refine ⟨d * p1 * p2 * p3, ?_⟩
    exact (Nat.mul_div_cancel' hdiv).symm.trans (mul_comm _ _)
  exact hqn.trans hn

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LabelsFibre

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3QuotientFibre (N d p1 p2 p3 : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun n =>
    0 < n ∧ omega3Cofactor d p1 p2 n * p3 ≤ N ∧
    (N - omega3Cofactor d p1 p2 n * p3).Prime ∧
    Sifted (d * p1 * N) (omega3Cofactor d p1 p2 n * p3) (p2 : ℝ)

noncomputable def omega3SwitchedFibre (N d p1 p2 p3 : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun n =>
    0 < n ∧ omega3Cofactor d p1 p2 n * p3 ≤ N ∧
    Omega3Strengthened N d p1 p2 n

theorem omega3_quotient_mem {N d p1 p2 p3 ell : ℕ}
    (hN : 4 ≤ N) (heven : Even N)
    (hell : ell ∈ sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)) :
    omega3Quotient N d p1 p2 p3 ell ∈ omega3QuotientFibre N d p1 p2 p3 := by
  obtain ⟨hbound, hp, hdiv, hs⟩ := mem_filter.mp hell
  have hlt := omega3_prime_output_lt hN heven hp (by simpa using mem_range.mp hbound)
  obtain ⟨hn, heq, hout, hsize⟩ := omega3_quotient_equation hlt hdiv
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hn, hsize, hout ▸ hp, ?_⟩
  · have := (Nat.div_le_self (N - ell) (d * p1 * p2 * p3)).trans (Nat.sub_le N ell)
    exact Nat.lt_succ_of_le this
  · rwa [heq]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3MultiplicityCofactor

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

abbrev Omega3CofactorMultiplicityLabel := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

def omega3CofactorSelected (a : Omega3CofactorMultiplicityLabel) : Fin 2 → ℕ :=
  ![a.2.2.1, a.2.1]

noncomputable def omega3CofactorMultiplicityCarrier {i : ℕ}
    (N e : ℕ) (W : Fin i → Finset ℕ) (z y : ℕ → ℝ) :
    Finset Omega3CofactorMultiplicityLabel :=
  (boxConvolutionSupport W).sigma fun d =>
    (primeWindow N (z d) (y d)).sigma fun p2 =>
      (primeWindow N (z d) (p2 : ℝ)).sigma fun p1 =>
        (range (N + 1)).filter fun n => 0 < n ∧ omega3Cofactor d p1 p2 n = e

theorem omega3_cofactor_quotient_unique {d p1 p2 n m e : ℕ}
    (he : 0 < e)
    (hn : omega3Cofactor d p1 p2 n = e)
    (hm : omega3Cofactor d p1 p2 m = e) : n = m := by
  have hn' : (d * p1 * p2) * n = e := by
    simpa only [omega3Cofactor, mul_assoc, mul_left_comm, mul_comm] using hn
  have hm' : (d * p1 * p2) * m = e := by
    simpa only [omega3Cofactor, mul_assoc, mul_left_comm, mul_comm] using hm
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (hn' ▸ he)) (hn'.trans hm'.symm)

theorem omega3_cofactor_labels_injOn {e : ℕ}
    (S : Finset Omega3CofactorMultiplicityLabel) (he : 0 < e)
    (hprod : ∀ a ∈ S, omega3Cofactor a.1 a.2.2.1 a.2.1 a.2.2.2 = e) :
    Set.InjOn (fun a => (a.1, omega3CofactorSelected a)) S := by
  rintro ⟨ad, a2, a1, an⟩ ha ⟨bd, b2, b1, bn⟩ hb heq
  have hd : ad = bd := congr_arg Prod.fst heq
  have ht := congr_arg Prod.snd heq
  have h1 : a1 = b1 := congr_fun ht 0
  have h2 : a2 = b2 := congr_fun ht 1
  subst bd; subst b1; subst b2
  have hn : an = bn := omega3_cofactor_quotient_unique he (hprod _ ha) (hprod _ hb)
  subst bn
  rfl

theorem omega3_concrete_cofactor_fibre_le {i k N e : ℕ} {η : ℝ}
    (W : Fin i → Finset ℕ) (S : Finset Omega3CofactorMultiplicityLabel)
    (hik : i ≤ k) (hN : 1 < N) (he : 0 < e) (heN : e ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ η ≤ (p : ℝ))
    (hprod : ∀ a ∈ S, omega3Cofactor a.1 a.2.2.1 a.2.1 a.2.2.2 = e)
    (ht : ∀ a ∈ S, ∀ j, (omega3CofactorSelected a j).Prime ∧
      (N : ℝ) ^ η ≤ (omega3CofactorSelected a j : ℝ)) :
    (∑ a ∈ S, (convolutionCoeff W a.1 : ℝ)) ≤ (max 1 (1 / η)) ^ (k + 2) := by
  refine omega3_cofactor_weighted_fibre_le W S Sigma.fst omega3CofactorSelected
    hik hN he heN hη hW (omega3_cofactor_labels_injOn S he hprod) ?_ ?_
  · intro a ha
    rw [← hprod a ha]
    exact ⟨a.2.2.2 * a.2.2.1 * a.2.1, by unfold omega3Cofactor; ring⟩
  · intro a ha j
    refine ⟨(ht a ha j).1, ?_, (ht a ha j).2⟩
    rw [← hprod a ha]
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
    · exact ⟨a.1 * a.2.2.2 * a.2.1, by
        change a.1 * a.2.2.2 * a.2.2.1 * a.2.1 = a.2.2.1 * (a.1 * a.2.2.2 * a.2.1)
        ring⟩
    · exact ⟨a.1 * a.2.2.2 * a.2.2.1, by
        change a.1 * a.2.2.2 * a.2.2.1 * a.2.1 = a.2.1 * (a.1 * a.2.2.2 * a.2.2.1)
        ring⟩

theorem omega3_cofactor_carrier_weight_le {i k N e : ℕ} {η : ℝ}
    (W : Fin i → Finset ℕ) (z y : ℕ → ℝ)
    (hik : i ≤ k) (hN : 1 < N) (he : 0 < e) (heN : e ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ η ≤ (p : ℝ))
    (hlow : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ η ≤ z d) :
    (∑ a ∈ omega3CofactorMultiplicityCarrier N e W z y,
      (convolutionCoeff W a.1 : ℝ)) ≤ (max 1 (1 / η)) ^ (k + 2) := by
  apply omega3_concrete_cofactor_fibre_le W _ hik hN he heN hη hW
  · intro a ha
    exact (mem_filter.mp (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp ha).2).2).2).2.2
  · intro a ha j
    obtain ⟨hd, hrest⟩ := mem_sigma.mp ha
    obtain ⟨h2, hrest⟩ := mem_sigma.mp hrest
    obtain ⟨h1, _⟩ := mem_sigma.mp hrest
    have hp1 := mem_primeWindow.mp h1
    have hp2 := mem_primeWindow.mp h2
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
    · exact ⟨hp1.1, (hlow _ hd).trans hp1.2.2.1⟩
    · exact ⟨hp2.1, (hlow _ hd).trans hp2.2.2.1⟩

theorem omega3_cofactor_subcarrier_weight_le {i k N e : ℕ} {η : ℝ}
    (W : Fin i → Finset ℕ) (z y : ℕ → ℝ)
    (S : Finset Omega3CofactorMultiplicityLabel)
    (hS : S ⊆ omega3CofactorMultiplicityCarrier N e W z y)
    (hik : i ≤ k) (hN : 1 < N) (he : 0 < e) (heN : e ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ η ≤ (p : ℝ))
    (hlow : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ η ≤ z d) :
    (∑ a ∈ S, (convolutionCoeff W a.1 : ℝ)) ≤ (max 1 (1 / η)) ^ (k + 2) :=
  (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.cast_nonneg _)).trans
    (omega3_cofactor_carrier_weight_le W z y hik hN he heN hη hW hlow)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SwitchingFibre

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3GoodOriginalFibre (N d p1 p2 p3 : ℕ) (Z : ℝ) : Finset ℕ :=
  (sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).filter
    fun ell => ¬Omega3BadD N d ell ∧ ¬ell ∣ N ∧ Z ≤ (ell : ℝ)

noncomputable def omega3SiftedSwitchedFibre (N d p1 p2 p3 : ℕ) (Z : ℝ) : Finset ℕ :=
  (omega3SwitchedFibre N d p1 p2 p3).filter
    fun n => Sifted N (N - omega3Cofactor d p1 p2 n * p3) Z

theorem omega3_good_original_injects {N d p1 p2 p3 : ℕ} {Z : ℝ}
    (hN : 4 ≤ N) (heven : Even N) (hd : 0 < d)
    (h1 : p1.Prime) (h1N : p1.Coprime N) (h2N : p2.Coprime N) :
    (omega3GoodOriginalFibre N d p1 p2 p3 Z).card ≤
      (omega3SiftedSwitchedFibre N d p1 p2 p3 Z).card := by
  apply card_le_card_of_injOn (omega3Quotient N d p1 p2 p3)
  · intro ell hell
    obtain ⟨hsrc, hgoodd, hgoodN, hlarge⟩ := mem_filter.mp hell
    obtain ⟨hb, hp, hdiv, hs⟩ := mem_filter.mp hsrc
    have hle : ell ≤ N := by simpa using mem_range.mp hb
    have hlt := omega3_prime_output_lt hN heven hp hle
    obtain ⟨hn, _, hout, hsize⟩ := omega3_quotient_equation hlt hdiv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hn, hsize, ?_⟩, ?_⟩
    · exact (mem_filter.mp (omega3_quotient_mem hN heven hsrc)).1
    · exact omega3_strengthened_of_source hd h1 h1N h2N hp hle hdiv hs hgoodd hgoodN
    · rw [← hout]
      exact sifted_prime_of_le hp hlarge
  · intro a ha b hb hab
    have ha' := mem_filter.mp (mem_filter.mp ha).1
    have hb' := mem_filter.mp (mem_filter.mp hb).1
    have hla := omega3_prime_output_lt hN heven ha'.2.1 (by
      simpa using mem_range.mp ha'.1)
    have hlb := omega3_prime_output_lt hN heven hb'.2.1 (by
      simpa using mem_range.mp hb'.1)
    rw [(omega3_quotient_equation hla ha'.2.2.1).2.2.1,
      (omega3_quotient_equation hlb hb'.2.2.1).2.2.1, hab]

noncomputable def omega3BadDFibre (N d p1 p2 p3 : ℕ) : Finset ℕ :=
  (sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).filter
    (Omega3BadD N d)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3Switching

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3LabelSum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ p3 ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∑ p2 ∈ primeWindow N (wuLocalCutoff N δ d t) (p3 : ℝ),
        ∑ p1 ∈ primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ), F d p1 p2 p3

noncomputable def omega3SwitchedSiftedCount {i : ℕ} (N : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  omega3LabelSum N δ s t W fun d p1 p2 p3 =>
    (omega3SiftedSwitchedFibre N d p1 p2 p3 Z).card

noncomputable def omega3BadDCount {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  omega3LabelSum N δ s t W fun d p1 p2 p3 => (omega3BadDFibre N d p1 p2 p3).card

theorem omega3LabelSum_add {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    omega3LabelSum N δ s t W (fun d p1 p2 p3 => F d p1 p2 p3 + G d p1 p2 p3) =
      omega3LabelSum N δ s t W F + omega3LabelSum N δ s t W G := by
  simp only [omega3LabelSum, sum_add_distrib, mul_add]

theorem omega3LabelSum_mono {i : ℕ} {N : ℕ} {δ s t : ℝ}
    {W : Fin i → Finset ℕ} {F G : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ d ∈ boxConvolutionSupport W,
      ∀ p3 ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∀ p2 ∈ primeWindow N (wuLocalCutoff N δ d t) (p3 : ℝ),
      ∀ p1 ∈ primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ),
        F d p1 p2 p3 ≤ G d p1 p2 p3) :
    omega3LabelSum N δ s t W F ≤ omega3LabelSum N δ s t W G := by
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p3 h3
  apply sum_le_sum
  intro p2 h2
  apply sum_le_sum
  intro p1 h1
  exact h d hd p3 h3 p2 h2 p1 h1

theorem wuOmega3Sum_eq_original_label_count {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) :
    wuOmega3Sum N δ s t W =
      omega3LabelSum N δ s t W fun d p1 p2 p3 =>
        (sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).card := by
  simp only [wuOmega3Sum, wuOmega3, omega3LabelSum, sourceSieveCount, Int.cast_natCast]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LabelsIndexed

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

abbrev Omega3Index := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def omega3SwitchedLabels {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : Finset Omega3Index :=
  (boxConvolutionSupport W).sigma fun d =>
    (primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)).sigma fun p3 =>
      (primeWindow N (wuLocalCutoff N δ d t) (p3 : ℝ)).sigma fun p2 =>
        (primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ)).sigma fun p1 =>
          omega3SwitchedFibre N d p1 p2 p3

def omega3IndexCofactor (a : Omega3Index) : ℕ :=
  omega3Cofactor a.1 a.2.2.2.1 a.2.2.1 a.2.2.2.2

def omega3IndexOutput (N : ℕ) (a : Omega3Index) : ℕ :=
  N - omega3IndexCofactor a * a.2.1

theorem mem_omega3SwitchedLabels {i N : ℕ} {δ s t : ℝ} {W : Fin i → Finset ℕ}
    {d p1 p2 p3 n : ℕ} :
    (⟨d, p3, p2, p1, n⟩ : Omega3Index) ∈ omega3SwitchedLabels N δ s t W ↔
      d ∈ boxConvolutionSupport W ∧
      p3 ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s) ∧
      p2 ∈ primeWindow N (wuLocalCutoff N δ d t) (p3 : ℝ) ∧
      p1 ∈ primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ) ∧
      n ∈ omega3SwitchedFibre N d p1 p2 p3 := by
  simp only [omega3SwitchedLabels, mem_sigma]

theorem omega3_switched_labels_sum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (f : Omega3Index → ℝ) :
    (∑ a ∈ omega3SwitchedLabels N δ s t W, (convolutionCoeff W a.1 : ℝ) * f a) =
      omega3LabelSum N δ s t W fun d p1 p2 p3 =>
        ∑ n ∈ omega3SwitchedFibre N d p1 p2 p3, f ⟨d, p3, p2, p1, n⟩ := by
  simp only [omega3SwitchedLabels, omega3LabelSum, sum_sigma, mul_sum]

theorem omega3_switched_sifted_eq_indexed_count {i : ℕ} (N : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) :
    omega3SwitchedSiftedCount N δ s t Z W =
      ∑ a ∈ (omega3SwitchedLabels N δ s t W).filter
        (fun a => Sifted N (omega3IndexOutput N a) Z), (convolutionCoeff W a.1 : ℝ) := by
  rw [sum_filter]
  have h := omega3_switched_labels_sum N δ s t W
    (fun a => if Sifted N (omega3IndexOutput N a) Z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  simp only [omega3SwitchedSiftedCount, omega3SiftedSwitchedFibre,
    omega3IndexOutput, omega3IndexCofactor, card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rfl

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LabelsCofactor

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

abbrev Omega3CofactorIndex := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

def omega3CofactorValue (c : Omega3CofactorIndex) : ℕ :=
  omega3Cofactor c.1 c.2.2.1 c.2.1 c.2.2.2

noncomputable def omega3CofactorLabels {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : Finset Omega3CofactorIndex :=
  (boxConvolutionSupport W).sigma fun d =>
    (primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)).sigma fun p2 =>
      (primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ)).sigma fun p1 =>
        (range (N + 1)).filter fun n =>
          0 < n ∧ omega3Cofactor d p1 p2 n * p2 ≤ N ∧ Omega3Strengthened N d p1 p2 n

noncomputable def omega3CofactorPrimeFibre (N : ℕ) (δ s : ℝ)
    (c : Omega3CofactorIndex) : Finset ℕ :=
  (primeWindow N (c.2.1 : ℝ) (wuLocalCutoff N δ c.1 s)).filter fun p3 =>
    c.2.1 < p3 ∧ omega3CofactorValue c * p3 ≤ N

def omega3SeparatePrime (a : Omega3Index) : Σ _ : Omega3CofactorIndex, ℕ :=
  ⟨⟨a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩, a.2.1⟩

def omega3RestorePrime (b : Σ _ : Omega3CofactorIndex, ℕ) : Omega3Index :=
  ⟨b.1.1, b.2, b.1.2.1, b.1.2.2.1, b.1.2.2.2⟩

theorem omega3_restore_separate (a : Omega3Index) :
    omega3RestorePrime (omega3SeparatePrime a) = a := by
  rcases a with ⟨d, p3, p2, p1, n⟩
  rfl

theorem omega3_separate_restore (b : Σ _ : Omega3CofactorIndex, ℕ) :
    omega3SeparatePrime (omega3RestorePrime b) = b := by
  rcases b with ⟨⟨d, p2, p1, n⟩, p3⟩
  rfl

theorem mem_omega3CofactorLabels {i N : ℕ} {δ s t : ℝ} {W : Fin i → Finset ℕ}
    {d p1 p2 n : ℕ} :
    (⟨d, p2, p1, n⟩ : Omega3CofactorIndex) ∈ omega3CofactorLabels N δ s t W ↔
      d ∈ boxConvolutionSupport W ∧
      p2 ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s) ∧
      p1 ∈ primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ) ∧
      n ≤ N ∧ 0 < n ∧ omega3Cofactor d p1 p2 n * p2 ≤ N ∧
      Omega3Strengthened N d p1 p2 n := by
  simp only [omega3CofactorLabels, mem_sigma, mem_filter, mem_range, Nat.lt_succ_iff]

theorem omega3_separate_prime_mem {i N : ℕ} {δ s t : ℝ} {W : Fin i → Finset ℕ}
    {a : Omega3Index} (ha : a ∈ omega3SwitchedLabels N δ s t W) :
    omega3SeparatePrime a ∈
      (omega3CofactorLabels N δ s t W).sigma (omega3CofactorPrimeFibre N δ s) := by
  rcases a with ⟨d, p3, p2, p1, n⟩
  obtain ⟨hd, h3, h2, h1, hn⟩ := mem_omega3SwitchedLabels.mp ha
  obtain ⟨hnN, hnpos, hsize, hgood⟩ := mem_filter.mp hn
  have h3' := mem_primeWindow.mp h3
  have h2' := mem_primeWindow.mp h2
  have h23 : p2 < p3 := by exact_mod_cast h2'.2.2.2
  apply mem_sigma.mpr
  constructor
  · apply mem_omega3CofactorLabels.mpr
    exact ⟨hd, mem_primeWindow.mpr ⟨h2'.1, h2'.2.1, h2'.2.2.1,
      h2'.2.2.2.trans h3'.2.2.2⟩, h1, Nat.le_of_lt_succ (mem_range.mp hnN),
      hnpos, (Nat.mul_le_mul_left _ h23.le).trans hsize, hgood⟩
  · apply mem_filter.mpr
    exact ⟨mem_primeWindow.mpr ⟨h3'.1, h3'.2.1, h2'.2.2.2.le, h3'.2.2.2⟩, h23, hsize⟩

theorem omega3_restore_prime_mem {i N : ℕ} {δ s t : ℝ} {W : Fin i → Finset ℕ}
    {b : Σ _ : Omega3CofactorIndex, ℕ}
    (hb : b ∈ (omega3CofactorLabels N δ s t W).sigma (omega3CofactorPrimeFibre N δ s)) :
    omega3RestorePrime b ∈ omega3SwitchedLabels N δ s t W := by
  rcases b with ⟨⟨d, p2, p1, n⟩, p3⟩
  obtain ⟨hc, h3⟩ := mem_sigma.mp hb
  obtain ⟨hd, h2, h1, hnN, hnpos, _, hgood⟩ := mem_omega3CofactorLabels.mp hc
  obtain ⟨h3, h23, hsize⟩ := mem_filter.mp h3
  have h3' := mem_primeWindow.mp h3
  have h2' := mem_primeWindow.mp h2
  have h23r : (p2 : ℝ) < p3 := by exact_mod_cast h23
  apply mem_omega3SwitchedLabels.mpr
  exact ⟨hd, mem_primeWindow.mpr ⟨h3'.1, h3'.2.1,
    h2'.2.2.1.trans h3'.2.2.1, h3'.2.2.2⟩,
    mem_primeWindow.mpr ⟨h2'.1, h2'.2.1, h2'.2.2.1, h23r⟩, h1,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnN), hnpos, hsize, hgood⟩⟩

theorem omega3_cofactor_first_sum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (f : Omega3Index → ℝ) :
    (∑ a ∈ omega3SwitchedLabels N δ s t W, (convolutionCoeff W a.1 : ℝ) * f a) =
      ∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
        ∑ p3 ∈ omega3CofactorPrimeFibre N δ s c, f (omega3RestorePrime ⟨c, p3⟩) := by
  rw [show (∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
      ∑ p3 ∈ omega3CofactorPrimeFibre N δ s c, f (omega3RestorePrime ⟨c, p3⟩)) =
      ∑ b ∈ (omega3CofactorLabels N δ s t W).sigma (omega3CofactorPrimeFibre N δ s),
        (convolutionCoeff W b.1.1 : ℝ) * f (omega3RestorePrime b) by
    simp only [sum_sigma, mul_sum]]
  apply sum_bij (fun a _ => omega3SeparatePrime a)
  · exact fun _ ha => omega3_separate_prime_mem ha
  · intro a _ b _ hab
    simpa only [omega3_restore_separate] using congrArg omega3RestorePrime hab
  · intro b hb
    exact ⟨omega3RestorePrime b, omega3_restore_prime_mem hb, omega3_separate_restore b⟩
  · intro a _
    simp only [omega3_restore_separate]
    rfl

theorem omega3_cofactor_label_fibres {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (f : Omega3CofactorIndex → ℝ) :
    (∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) * f c) =
      ∑ e ∈ (omega3CofactorLabels N δ s t W).image omega3CofactorValue,
        ∑ c ∈ (omega3CofactorLabels N δ s t W).filter (fun c => omega3CofactorValue c = e),
          (convolutionCoeff W c.1 : ℝ) * f c := by
  exact (sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem _ hc) _).symm

theorem omega3_switched_sifted_cofactor_first {i : ℕ} (N : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) :
    omega3SwitchedSiftedCount N δ s t Z W =
      ∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
        (((omega3CofactorPrimeFibre N δ s c).filter
          (fun p3 => Sifted N (N - omega3CofactorValue c * p3) Z)).card : ℝ) := by
  rw [omega3_switched_sifted_eq_indexed_count, sum_filter]
  have h := omega3_cofactor_first_sum N δ s t W
    (fun a => if Sifted N (omega3IndexOutput N a) Z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  change (∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
    ∑ p3 ∈ omega3CofactorPrimeFibre N δ s c,
      if Sifted N (N - omega3CofactorValue c * p3) Z then (1 : ℝ) else 0) = _
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ClosedEnlargement

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3CofactorPrimeFibreLE (N : ℕ) (δ s : ℝ)
    (c : Omega3CofactorIndex) : Finset ℕ :=
  (range (N + 1)).filter fun p =>
    p.Prime ∧ c.2.1 < p ∧ (p : ℝ) ≤ wuLocalCutoff N δ c.1 s ∧
      omega3CofactorValue c * p ≤ N

noncomputable def omega3SwitchedSiftedCountLE {i : ℕ} (N : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
    (((omega3CofactorPrimeFibreLE N δ s c).filter
      (fun p => Sifted N (N - omega3CofactorValue c * p) Z)).card : ℝ)

theorem omega3_prime_fibre_subset_closed {N : ℕ} {δ s : ℝ} {c : Omega3CofactorIndex}
    (he : 0 < omega3CofactorValue c) :
    omega3CofactorPrimeFibre N δ s c ⊆ omega3CofactorPrimeFibreLE N δ s c := by
  intro p hp
  obtain ⟨hp, hlow, hsize⟩ := mem_filter.mp hp
  have hp' := mem_primeWindow.mp hp
  have hpN : p ≤ N := (Nat.le_mul_of_pos_left p he).trans hsize
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpN),
    hp'.1, hlow, hp'.2.2.2.le, hsize⟩

theorem omega3_switched_sifted_le_closed {i : ℕ} (N : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    omega3SwitchedSiftedCount N δ s t Z W ≤ omega3SwitchedSiftedCountLE N δ s t Z W := by
  rw [omega3_switched_sifted_cofactor_first]
  apply sum_le_sum
  intro c hc
  rcases c with ⟨d, p2, p1, n⟩
  obtain ⟨hd', h2, h1, _, hn, _, _⟩ := mem_omega3CofactorLabels.mp hc
  have he : 0 < omega3CofactorValue ⟨d, p2, p1, n⟩ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hd d hd') hn) (mem_primeWindow.mp h1).1.pos)
      (mem_primeWindow.mp h2).1.pos
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (filter_subset_filter _ (omega3_prime_fibre_subset_closed he))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SieveDefinitions

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple

noncomputable def omega3SieveX {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ c ∈ omega3CofactorLabels N δ s t W,
    (convolutionCoeff W c.1 : ℝ) * (omega3CofactorPrimeFibreLE N δ s c).card

noncomputable def omega3SieveAPCount (N : ℕ) (δ s : ℝ)
    (c : Omega3CofactorIndex) (q : ℕ) : ℕ :=
  ((omega3CofactorPrimeFibreLE N δ s c).filter
    (fun p => Nat.ModEq q (omega3CofactorValue c * p) N)).card

noncomputable def omega3SieveDivisibleCount {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (q : ℕ) : ℝ :=
  ∑ c ∈ omega3CofactorLabels N δ s t W,
    (convolutionCoeff W c.1 : ℝ) *
      (((omega3CofactorPrimeFibreLE N δ s c).filter
        (fun p => q ∣ N - omega3CofactorValue c * p)).card : ℝ)

noncomputable def omega3SieveAPResidual {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (q : ℕ) : ℝ :=
  ∑ c ∈ (omega3CofactorLabels N δ s t W).filter
      (fun c => (omega3CofactorValue c).Coprime q),
    (convolutionCoeff W c.1 : ℝ) *
      ((omega3SieveAPCount N δ s c q : ℝ) -
        (omega3CofactorPrimeFibreLE N δ s c).card / (Nat.totient q : ℝ))

noncomputable def omega3SieveMissingMass {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (q : ℕ) : ℝ :=
  ∑ c ∈ (omega3CofactorLabels N δ s t W).filter
      (fun c => ¬ (omega3CofactorValue c).Coprime q),
    (convolutionCoeff W c.1 : ℝ) * (omega3CofactorPrimeFibreLE N δ s c).card

noncomputable def omega3SieveModuli (N D : ℕ) (Z : ℝ) : Finset ℕ :=
  (ordinarySievePrimeProduct N Z).divisors.filter (fun q => q < D)

noncomputable def omega3SieveR1 {i : ℕ} (N D : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    (3 : ℝ) ^ q.primeFactors.card * |omega3SieveAPResidual N δ s t W q|

noncomputable def omega3SieveR2 {i : ℕ} (N D : ℕ) (δ s t Z : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    ((3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) *
      omega3SieveMissingMass N δ s t W q

noncomputable def omega3SieveOutputWeight {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (b : ℕ) : ℝ :=
  ∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
    (((omega3CofactorPrimeFibreLE N δ s c).filter
      (fun p => N - omega3CofactorValue c * p = b)).card : ℝ)

noncomputable def omega3GoldbachBoundingSieve {i : ℕ}
    (N : ℕ) (he : Even N) (δ s t Z : ℝ) (W : Fin i → Finset ℕ) :
    BoundingSieve where
  support := range (N + 1)
  prodPrimes := ordinarySievePrimeProduct N Z
  prodPrimes_squarefree := ordinarySievePrimeProduct_squarefree _ _
  weights := omega3SieveOutputWeight N δ s t W
  weights_nonneg := fun _ => sum_nonneg fun _ _ => mul_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  totalMass := omega3SieveX N δ s t W
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ hp _ => goldbachNu_pos_of_prime hp
  nu_lt_one_of_prime := fun _ hp hd => goldbachNu_lt_one_of_prime hp
    (ordinarySievePrimeProduct_prime_gt_two he Z hp hd)

theorem omega3SieveX_nonneg {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : 0 ≤ omega3SieveX N δ s t W :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem omega3SieveMissingMass_nonneg {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (q : ℕ) : 0 ≤ omega3SieveMissingMass N δ s t W q :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem omega3SieveModuli_properties {N D q : ℕ} {Z : ℝ}
    (hq : q ∈ omega3SieveModuli N D Z) :
    0 < q ∧ Squarefree q ∧ q.Coprime N ∧ q < D := by
  obtain ⟨hq, hD⟩ := mem_filter.mp hq
  have hd := (Nat.mem_divisors.mp hq).1
  exact ⟨Nat.pos_of_mem_divisors hq,
    (ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd hd,
    (ordinarySievePrimeProduct_coprime N Z).of_dvd_left hd, hD⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XFiniteReorder

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def omega3XPrimes (N : ℕ) (δ s t : ℝ) (d : ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  ((primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) ×ˢ
    ((primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) ×ˢ
      (range (N + 1)))).filter fun p =>
        (p.1 : ℝ) < p.2.1 ∧ p.2.2.Prime ∧ p.2.1 < p.2.2 ∧
          (p.2.2 : ℝ) ≤ wuLocalCutoff N δ d s

theorem mem_omega3XPrimes {N d p1 p2 p3 : ℕ} {δ s t : ℝ} :
    (p1, p2, p3) ∈ omega3XPrimes N δ s t d ↔
      p2 ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s) ∧
      p1 ∈ primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ) ∧
      p3 ≤ N ∧ p3.Prime ∧ p2 < p3 ∧
      (p3 : ℝ) ≤ wuLocalCutoff N δ d s := by
  classical
  rw [omega3XPrimes, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  simp only [mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h12, hp3, h23, h3s⟩
    obtain ⟨hp1, hcop1, h1t, _⟩ := mem_primeWindow.mp h1
    exact ⟨h2, mem_primeWindow.mpr ⟨hp1, hcop1, h1t, h12⟩, h3, hp3, h23, h3s⟩
  · rintro ⟨h2, h1, h3, hp3, h23, h3s⟩
    obtain ⟨hp1, hcop1, h1t, h12⟩ := mem_primeWindow.mp h1
    exact ⟨⟨mem_primeWindow.mpr
      ⟨hp1, hcop1, h1t, h12.trans (mem_primeWindow.mp h2).2.2.2⟩, h2, h3⟩,
      h12, hp3, h23, h3s⟩

noncomputable def omega3XNCountFibre (N d p1 p2 p3 : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun n =>
    0 < n ∧ (d * p1 * p2 * p3) * n ≤ N ∧ Omega3Strengthened N d p1 p2 n

theorem mem_omega3XNCountFibre {N d p1 p2 p3 n : ℕ} :
    n ∈ omega3XNCountFibre N d p1 p2 p3 ↔
      n ≤ N ∧ 0 < n ∧ (d * p1 * p2 * p3) * n ≤ N ∧
        Omega3Strengthened N d p1 p2 n := by
  simp only [omega3XNCountFibre, mem_filter, mem_range, Nat.lt_succ_iff]

noncomputable def omega3XScale (N d p1 p2 p3 : ℕ) : ℝ :=
  (N : ℝ) / ((d : ℝ) * p1 * p2 * p3)

theorem omega3X_full_label_iff {i N d p1 p2 p3 n : ℕ} {δ s t : ℝ}
    {W : Fin i → Finset ℕ} :
    ((⟨d, p2, p1, n⟩ : Omega3CofactorIndex) ∈ omega3CofactorLabels N δ s t W ∧
      p3 ∈ omega3CofactorPrimeFibreLE N δ s ⟨d, p2, p1, n⟩) ↔
    d ∈ boxConvolutionSupport W ∧ (p1, p2, p3) ∈ omega3XPrimes N δ s t d ∧
      n ∈ omega3XNCountFibre N d p1 p2 p3 := by
  have heq : omega3Cofactor d p1 p2 n * p3 = (d * p1 * p2 * p3) * n := by
    unfold omega3Cofactor
    ring
  classical
  rw [mem_omega3CofactorLabels, omega3CofactorPrimeFibreLE, Finset.mem_filter,
    Finset.mem_range]
  simp only [Nat.lt_succ_iff, omega3CofactorValue,
    mem_omega3XPrimes, mem_omega3XNCountFibre]
  constructor
  · rintro ⟨⟨hd, h2, h1, hnN, hn, _, hg⟩, h3N, h3, h23, h3s, hsize⟩
    exact ⟨hd, ⟨h2, h1, h3N, h3, h23, h3s⟩, hnN, hn, heq ▸ hsize, hg⟩
  · rintro ⟨hd, ⟨h2, h1, h3N, h3, h23, h3s⟩, hnN, hn, hsize, hg⟩
    have hs : omega3Cofactor d p1 p2 n * p3 ≤ N := heq.symm ▸ hsize
    exact ⟨⟨hd, h2, h1, hnN, hn,
      (Nat.mul_le_mul_left _ h23.le).trans hs, hg⟩, h3N, h3, h23, h3s, hs⟩

theorem omega3X_full_label_sum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (f : Omega3CofactorIndex → ℕ → ℝ) :
    (∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
      ∑ p3 ∈ omega3CofactorPrimeFibreLE N δ s c, f c p3) =
    ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ p ∈ omega3XPrimes N δ s t d,
        ∑ n ∈ omega3XNCountFibre N d p.1 p.2.1 p.2.2,
          f ⟨d, p.2.1, p.1, n⟩ p.2.2 := by
  let A := (omega3CofactorLabels N δ s t W).sigma (omega3CofactorPrimeFibreLE N δ s)
  let B := (boxConvolutionSupport W).sigma fun d =>
    (omega3XPrimes N δ s t d).sigma fun p =>
      omega3XNCountFibre N d p.1 p.2.1 p.2.2
  change _ = ∑ d ∈ boxConvolutionSupport W, _
  rw [show (∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
      ∑ p3 ∈ omega3CofactorPrimeFibreLE N δ s c, f c p3) =
      ∑ a ∈ A, (convolutionCoeff W a.1.1 : ℝ) * f a.1 a.2 by
    simp only [A, sum_sigma, mul_sum]]
  rw [show (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ p ∈ omega3XPrimes N δ s t d,
        ∑ n ∈ omega3XNCountFibre N d p.1 p.2.1 p.2.2,
          f ⟨d, p.2.1, p.1, n⟩ p.2.2) =
      ∑ b ∈ B, (convolutionCoeff W b.1 : ℝ) *
        f ⟨b.1, b.2.1.2.1, b.2.1.1, b.2.2⟩ b.2.1.2.2 by
    simp only [B, sum_sigma, mul_sum]]
  apply sum_bij (fun a _ => ⟨a.1.1, (a.1.2.2.1, a.1.2.1, a.2), a.1.2.2.2⟩)
  · rintro ⟨⟨d, p2, p1, n⟩, p3⟩ ha
    simpa only [B, mem_sigma] using
      omega3X_full_label_iff.mp (mem_sigma.mp ha)
  · rintro ⟨⟨d, p2, p1, n⟩, p3⟩ _ ⟨⟨d', p2', p1', n'⟩, p3'⟩ _ he
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at he ⊢
    tauto
  · rintro ⟨d, ⟨p1, p2, p3⟩, n⟩ hb
    refine ⟨⟨⟨d, p2, p1, n⟩, p3⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    apply omega3X_full_label_iff.mpr
    simpa only [B, mem_sigma] using hb
  · intro a _
    rfl

theorem omega3SieveX_eq_prime_triple_sum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) :
    omega3SieveX N δ s t W =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ p ∈ omega3XPrimes N δ s t d,
          ((omega3XNCountFibre N d p.1 p.2.1 p.2.2).card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, omega3SieveX] using
    omega3X_full_label_sum N δ s t W (fun _ _ => 1)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SieveIdentity

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.LinearSieve

theorem omega3SieveAPCount_eq_divisible (N : ℕ) (δ s : ℝ)
    (c : Omega3CofactorIndex) (q : ℕ) :
    omega3SieveAPCount N δ s c q =
      ((omega3CofactorPrimeFibreLE N δ s c).filter
        (fun p => q ∣ N - omega3CofactorValue c * p)).card := by
  unfold omega3SieveAPCount
  congr 1
  apply filter_congr
  intro p hp
  exact Nat.modEq_iff_dvd' (mem_filter.mp hp).2.2.2.2

theorem omega3SieveAPCount_eq_zero_of_not_coprime {N q : ℕ} {δ s : ℝ}
    {c : Omega3CofactorIndex} (hq : q.Coprime N)
    (hc : ¬ (omega3CofactorValue c).Coprime q) :
    omega3SieveAPCount N δ s c q = 0 := by
  rw [omega3SieveAPCount_eq_divisible]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hdiv⟩ := mem_filter.mp hp
  have hsize := (mem_filter.mp hp).2.2.2.2
  have hgN : Nat.gcd (omega3CofactorValue c) q ∣ N := by
    have hsub := (Nat.gcd_dvd_right (omega3CofactorValue c) q).trans hdiv
    have hmul := (Nat.gcd_dvd_left (omega3CofactorValue c) q).trans
      (dvd_mul_right (omega3CofactorValue c) p)
    simpa only [Nat.sub_add_cancel hsize] using dvd_add hsub hmul
  have hg1 := Nat.dvd_gcd (Nat.gcd_dvd_right (omega3CofactorValue c) q) hgN
  rw [hq.gcd_eq_one] at hg1
  exact hc (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg1))

theorem omega3Sieve_density_remainder_identity {i N q : ℕ} (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (hq : q.Coprime N) :
    omega3SieveDivisibleCount N δ s t W q -
        omega3SieveX N δ s t W / (Nat.totient q : ℝ) =
      omega3SieveAPResidual N δ s t W q -
        omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ) := by
  unfold omega3SieveDivisibleCount omega3SieveX
    omega3SieveAPResidual omega3SieveMissingMass
  simp only [sum_filter, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [← omega3SieveAPCount_eq_divisible]
  by_cases hc : (omega3CofactorValue c).Coprime q
  · simp only [ite_eq_left hc, ite_eq_right (not_not.mpr hc), zero_div, sub_zero]
    ring
  · rw [omega3SieveAPCount_eq_zero_of_not_coprime hq hc]
    simp [hc]

theorem omega3SieveOutputWeight_test {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range (N + 1), omega3SieveOutputWeight N δ s t W b * f b) =
      ∑ c ∈ omega3CofactorLabels N δ s t W, (convolutionCoeff W c.1 : ℝ) *
        ∑ p ∈ omega3CofactorPrimeFibreLE N δ s c,
          f (N - omega3CofactorValue c * p) := by
  unfold omega3SieveOutputWeight
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hb : N - omega3CofactorValue c * p ∈ range (N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [sum_eq_single (N - omega3CofactorValue c * p)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · exact fun hn => (hn hb).elim

theorem omega3GoldbachBoundingSieve_multSum {i : ℕ} (N : ℕ) (he : Even N)
    (δ s t Z : ℝ) (W : Fin i → Finset ℕ) (q : ℕ) :
    (omega3GoldbachBoundingSieve N he δ s t Z W).multSum q =
      omega3SieveDivisibleCount N δ s t W q := by
  have h := omega3SieveOutputWeight_test N δ s t W
    (fun b => if q ∣ b then 1 else 0)
  simpa only [BoundingSieve.multSum, omega3GoldbachBoundingSieve,
    omega3SieveDivisibleCount, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero] using h

theorem omega3GoldbachBoundingSieve_siftedSum {i : ℕ} (N : ℕ) (he : Even N)
    (δ s t Z : ℝ) (W : Fin i → Finset ℕ) :
    (omega3GoldbachBoundingSieve N he δ s t Z W).siftedSum =
      omega3SwitchedSiftedCountLE N δ s t Z W := by
  have h := omega3SieveOutputWeight_test N δ s t W
    (fun b => if (ordinarySievePrimeProduct N Z).Coprime b then 1 else 0)
  simp only [BoundingSieve.siftedSum, omega3GoldbachBoundingSieve,
    omega3SwitchedSiftedCountLE, sifted_iff_product_coprime,
    card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  convert h using 1
  · apply sum_congr rfl
    intro b _
    by_cases hb : (ordinarySievePrimeProduct N Z).Coprime b
    · simp only [ite_eq_left hb, mul_one]
      exact ite_eq_left hb
    · simp only [ite_eq_right hb, mul_zero]
      exact ite_eq_right hb

theorem omega3GoldbachBoundingSieve_nu {i N q : ℕ} (he : Even N)
    (δ s t Z : ℝ) (W : Fin i → Finset ℕ)
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (omega3GoldbachBoundingSieve N he δ s t Z W).nu q =
      1 / (Nat.totient q : ℝ) :=
  goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd hq)

theorem omega3GoldbachBoundingSieve_rem {i N q : ℕ} (he : Even N)
    (δ s t Z : ℝ) (W : Fin i → Finset ℕ)
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (omega3GoldbachBoundingSieve N he δ s t Z W).rem q =
      omega3SieveAPResidual N δ s t W q -
        omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ) := by
  rw [BoundingSieve.rem, omega3GoldbachBoundingSieve_multSum,
    omega3GoldbachBoundingSieve_nu he δ s t Z W hq]
  change omega3SieveDivisibleCount N δ s t W q -
    (1 / (Nat.totient q : ℝ)) * omega3SieveX N δ s t W = _
  rw [one_div_mul_eq_div]
  exact omega3Sieve_density_remainder_identity δ s t W
    ((ordinarySievePrimeProduct_coprime N Z).of_dvd_left hq)

theorem omega3GoldbachBoundingSieve_mainSum {i : ℕ} (N D : ℕ) (he : Even N)
    (δ s t Z : ℝ) (W : Fin i → Finset ℕ) :
    (omega3GoldbachBoundingSieve N he δ s t Z W).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) =
        ordinaryRosserMainSum true N 1 D Z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  simp only [omega3GoldbachBoundingSieve, one_mul]
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd
      (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, ite_true, one_mul, div_eq_mul_inv]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SieveUpper

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open MathlibNt.SieveTheory.LinearSieve

open MathlibNt.SieveTheory.SwitchingPrinciple

theorem omega3GoldbachBoundingSieve_upperErrSum_le {i : ℕ}
    (N D : ℕ) (he : Even N) (δ s t Z : ℝ) (W : Fin i → Finset ℕ) :
    upperErrSum (omega3GoldbachBoundingSieve N he δ s t Z W) D
        (upperRosserWeight (ordinarySievePrimeProduct N Z) D) ≤
      omega3SieveR1 N D δ s t Z W + omega3SieveR2 N D δ s t Z W := by
  unfold upperErrSum omega3SieveR1 omega3SieveR2
  change (∑ q ∈ omega3SieveModuli N D Z, _) ≤ _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hd := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
  rw [omega3GoldbachBoundingSieve_rem he δ s t Z W hd]
  have hmissing : 0 ≤ omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ) :=
    div_nonneg (omega3SieveMissingMass_nonneg N δ s t W q) (Nat.cast_nonneg _)
  have habs :
      |omega3SieveAPResidual N δ s t W q -
        omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ)| ≤
      |omega3SieveAPResidual N δ s t W q| +
        omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ) := by
    simpa only [abs_of_nonneg hmissing] using
      abs_sub (omega3SieveAPResidual N δ s t W q)
        (omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ))
  have hw : |upperRosserWeight (ordinarySievePrimeProduct N Z) D q| ≤
      (3 : ℝ) ^ q.primeFactors.card :=
    (abs_upperRosserWeight_le_one _ _ _).trans (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (3 : ℝ) ^ q.primeFactors.card *
        (|omega3SieveAPResidual N δ s t W q| +
          omega3SieveMissingMass N δ s t W q / (Nat.totient q : ℝ)) :=
      mul_le_mul hw habs (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem omega3_switched_upper_finite {i N D : ℕ} (he : Even N)
    (δ s t Z : ℝ) (W : Fin i → Finset ℕ)
    (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    omega3SwitchedSiftedCountLE N δ s t Z W ≤
      omega3SieveX N δ s t W * ordinaryRosserMainSum true N 1 D Z +
        omega3SieveR1 N D δ s t Z W + omega3SieveR2 N D δ s t Z W := by
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct N Z).primeFactors, p < D := by
    rw [ordinarySievePrimeProduct_primeFactors]
    intro p hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hZ
  have hcert := upperRosserWeight_certificate (ordinarySievePrimeProduct_squarefree N Z)
    (ordinarySievePrimeProduct_pos N Z).ne' hD hprime
  have hfinite := siftedSum_le_mainSum_add_upperErrSum_upperRosser
    (S := omega3GoldbachBoundingSieve N he δ s t Z W) D hcert
  rw [omega3GoldbachBoundingSieve_siftedSum] at hfinite
  change omega3SwitchedSiftedCountLE N δ s t Z W ≤
    omega3SieveX N δ s t W *
      (omega3GoldbachBoundingSieve N he δ s t Z W).mainSum
        (upperRosserWeight (ordinarySievePrimeProduct N Z) D) +
      upperErrSum (omega3GoldbachBoundingSieve N he δ s t Z W) D
        (upperRosserWeight (ordinarySievePrimeProduct N Z) D) at hfinite
  rw [omega3GoldbachBoundingSieve_mainSum] at hfinite
  have herr := omega3GoldbachBoundingSieve_upperErrSum_le N D he δ s t Z W
  change omega3SwitchedSiftedCountLE N δ s t Z W ≤
    omega3SieveX N δ s t W * ordinaryRosserMainSum true N 1 D Z + _ at hfinite
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XFiniteRough

namespace Wu2008DoubleSieve

open Finset LiLiuPrereqBuchstab

open scoped Classical

noncomputable def omega3XPositiveMultiples (x : ℝ) (p : ℕ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter fun n => 0 < n ∧ (n : ℝ) ≤ x ∧ p ∣ n

theorem mem_omega3XPositiveMultiples {x : ℝ} {p n : ℕ} :
    n ∈ omega3XPositiveMultiples x p ↔ 0 < n ∧ (n : ℝ) ≤ x ∧ p ∣ n := by
  classical
  simp only [omega3XPositiveMultiples, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor h.2.1, h⟩⟩

theorem omega3XPositiveMultiples_card {x : ℝ} {p : ℕ}
    (hx : 0 ≤ x) (hp : 0 < p) :
    (omega3XPositiveMultiples x p).card = ⌊x / p⌋₊ := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hxp : 0 ≤ x / p := div_nonneg hx hpR.le
  have hc : (Icc 1 ⌊x / p⌋₊).card = (omega3XPositiveMultiples x p).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      obtain ⟨hm0, hmle⟩ := mem_Icc.mp hm
      have hmR : (m : ℝ) ≤ x / p := (Nat.le_floor_iff hxp).mp hmle
      apply mem_omega3XPositiveMultiples.mpr
      refine ⟨Nat.mul_pos hp hm0, ?_, dvd_mul_right p m⟩
      simpa only [Nat.cast_mul, mul_comm] using (le_div_iff₀ hpR).mp hmR
    · intro m₁ _ m₂ _ he
      exact Nat.eq_of_mul_eq_mul_left hp he
    · intro n hn
      obtain ⟨hn0, hnx, ⟨m, rfl⟩⟩ := mem_omega3XPositiveMultiples.mp hn
      have hm0 : 0 < m := Nat.pos_of_mul_pos_left hn0
      refine ⟨m, mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, rfl⟩
      apply (le_div_iff₀ hpR).mpr
      simpa only [Nat.cast_mul, mul_comm] using hnx
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc.symm

theorem omega3XScale_nonneg (N d p1 p2 p3 : ℕ) :
    0 ≤ omega3XScale N d p1 p2 p3 := by
  unfold omega3XScale
  positivity

theorem mem_omega3XNCountFibre_iff_real {N d p1 p2 p3 n : ℕ}
    (hd : 0 < d) (h1 : 0 < p1) (h2 : 0 < p2) (h3 : 0 < p3) :
    n ∈ omega3XNCountFibre N d p1 p2 p3 ↔
      0 < n ∧ (n : ℝ) ≤ omega3XScale N d p1 p2 p3 ∧
        Omega3Strengthened N d p1 p2 n := by
  have hprod : 0 < d * p1 * p2 * p3 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd h1) h2) h3
  have hprodR : (0 : ℝ) < (d : ℝ) * p1 * p2 * p3 := by
    exact_mod_cast hprod
  have hsize : (d * p1 * p2 * p3) * n ≤ N ↔
      (n : ℝ) ≤ omega3XScale N d p1 p2 p3 := by
    rw [omega3XScale, le_div_iff₀ hprodR]
    norm_cast
    rw [Nat.mul_comm n]
  rw [mem_omega3XNCountFibre]
  constructor
  · exact fun h => ⟨h.2.1, hsize.mp h.2.2.1, h.2.2.2⟩
  · rintro ⟨hn, hx, hg⟩
    have hs := hsize.mpr hx
    exact ⟨(Nat.le_mul_of_pos_left n hprod).trans hs, hn, hs, hg⟩

theorem omega3Strengthened_rough_of_not_dvd {N d p1 p2 n : ℕ}
    (hg : Omega3Strengthened N d p1 p2 n) (h1 : ¬p1 ∣ n) :
    Rough (p2 : ℝ) n := by
  apply rough_iff_no_small_prime.mpr
  intro q hq hq2 hqn
  by_cases he : q = p1
  · exact h1 (he ▸ hqn)
  · exact hg.2.2 q hq hq2 he hqn

theorem omega3XNCountFibre_split (N d p1 p2 p3 : ℕ) :
    (omega3XNCountFibre N d p1 p2 p3).card =
      ((omega3XNCountFibre N d p1 p2 p3).filter (fun n => ¬p1 ∣ n)).card +
      ((omega3XNCountFibre N d p1 p2 p3).filter (fun n => p1 ∣ n)).card := by
  classical
  rw [add_comm]
  exact (card_filter_add_card_filter_not (s := omega3XNCountFibre N d p1 p2 p3)
    (fun n => p1 ∣ n)).symm

theorem omega3XNCountFibre_nonmultiple_subset_rough {N d p1 p2 p3 : ℕ}
    (hd : 0 < d) (h1 : 0 < p1) (h2 : 0 < p2) (h3 : 0 < p3) :
    (omega3XNCountFibre N d p1 p2 p3).filter (fun n => ¬p1 ∣ n) ⊆
      roughNumbers (omega3XScale N d p1 p2 p3) p2 := by
  intro n hn
  obtain ⟨hn, hnot⟩ := mem_filter.mp hn
  obtain ⟨hn0, hnx, hg⟩ := (mem_omega3XNCountFibre_iff_real hd h1 h2 h3).mp hn
  exact mem_roughNumbers.mpr ⟨hn0, hnx, omega3Strengthened_rough_of_not_dvd hg hnot⟩

theorem omega3XNCountFibre_multiple_subset {N d p1 p2 p3 : ℕ}
    (hd : 0 < d) (h1 : 0 < p1) (h2 : 0 < p2) (h3 : 0 < p3) :
    (omega3XNCountFibre N d p1 p2 p3).filter (fun n => p1 ∣ n) ⊆
      omega3XPositiveMultiples (omega3XScale N d p1 p2 p3) p1 := by
  intro n hn
  obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
  obtain ⟨hn0, hnx, _⟩ := (mem_omega3XNCountFibre_iff_real hd h1 h2 h3).mp hn
  exact mem_omega3XPositiveMultiples.mpr ⟨hn0, hnx, hdiv⟩

theorem omega3XNCountFibre_card_le_rough_add_floor {N d p1 p2 p3 : ℕ}
    (hd : 0 < d) (h1 : 0 < p1) (h2 : 0 < p2) (h3 : 0 < p3) :
    (omega3XNCountFibre N d p1 p2 p3).card ≤
      roughCount (omega3XScale N d p1 p2 p3) p2 +
        ⌊omega3XScale N d p1 p2 p3 / p1⌋₊ := by
  rw [omega3XNCountFibre_split]
  apply Nat.add_le_add
  · exact card_le_card (omega3XNCountFibre_nonmultiple_subset_rough hd h1 h2 h3)
  · calc
      _ ≤ (omega3XPositiveMultiples (omega3XScale N d p1 p2 p3) p1).card :=
        card_le_card (omega3XNCountFibre_multiple_subset hd h1 h2 h3)
      _ = _ := omega3XPositiveMultiples_card (omega3XScale_nonneg N d p1 p2 p3) h1

noncomputable def omega3XRoughMajorant {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ p ∈ omega3XPrimes N δ s t d, (roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)

noncomputable def omega3XRepeatedMajorant {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ p ∈ omega3XPrimes N δ s t d, (⌊omega3XScale N d p.1 p.2.1 p.2.2 / p.1⌋₊ : ℝ)

theorem omega3SieveX_le_rough_add_repeated {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    omega3SieveX N δ s t W ≤
      omega3XRoughMajorant N δ s t W + omega3XRepeatedMajorant N δ s t W := by
  rw [omega3SieveX_eq_prime_triple_sum]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ p ∈ omega3XPrimes N δ s t d,
          ((roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ) +
            (⌊omega3XScale N d p.1 p.2.1 p.2.2 / p.1⌋₊ : ℝ)) := by
      apply sum_le_sum
      intro d hdmem
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      rintro ⟨p1, p2, p3⟩ hp
      obtain ⟨h2, h1, _, h3, _⟩ := mem_omega3XPrimes.mp hp
      exact_mod_cast omega3XNCountFibre_card_le_rough_add_floor
        (hd d hdmem) (mem_primeWindow.mp h1).1.pos (mem_primeWindow.mp h2).1.pos h3.pos
    _ = _ := by
      simp only [omega3XRoughMajorant, omega3XRepeatedMajorant, sum_add_distrib, mul_add]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3FiniteErrorSource

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

abbrev Omega3FiniteLabel := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def omega3FiniteLabels (N d : ℕ) (z y : ℝ) : Finset Omega3FiniteLabel :=
  (primeWindow N z y).sigma fun p3 =>
    (primeWindow N z (p3 : ℝ)).sigma fun p2 =>
      (primeWindow N z (p2 : ℝ)).sigma fun p1 =>
        sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)

def omega3FiniteOutput (a : Omega3FiniteLabel) : ℕ := a.2.2.2

def omega3FiniteTriple (a : Omega3FiniteLabel) : Fin 3 → ℕ :=
  ![a.2.2.1, a.2.1, a.1]

theorem omega3_finite_label_injective :
    Function.Injective (fun a => (omega3FiniteOutput a, omega3FiniteTriple a)) := by
  rintro ⟨a3, a2, a1, a0⟩ ⟨b3, b2, b1, b0⟩ heq
  have h0 : a0 = b0 := congr_arg Prod.fst heq
  have ht := congr_arg Prod.snd heq
  have h1 : a1 = b1 := congr_fun ht 0
  have h2 : a2 = b2 := congr_fun ht 1
  have h3 : a3 = b3 := congr_fun ht 2
  subst b0; subst b1; subst b2; subst b3
  rfl

theorem omega3_finite_filter_card (N d : ℕ) (z y : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (((omega3FiniteLabels N d z y).filter
      (fun a => P (omega3FiniteOutput a))).card : ℝ) =
    ∑ p3 ∈ primeWindow N z y,
      ∑ p2 ∈ primeWindow N z (p3 : ℝ),
        ∑ p1 ∈ primeWindow N z (p2 : ℝ),
          (((sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).filter
            P).card : ℝ) := by
  unfold omega3FiniteLabels
  rw [filter_sigma, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro p3 _
  rw [filter_sigma, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro p2 _
  rw [filter_sigma, card_sigma, Nat.cast_sum]
  rfl

theorem omega3_finite_label_source {N d : ℕ} {z y : ℝ} {a : Omega3FiniteLabel}
    (ha : a ∈ omega3FiniteLabels N d z y) :
    omega3FiniteOutput a ∈ sourceSieveCarrier N
      (d * a.2.2.1 * a.2.1 * a.1) (d * a.2.2.1 * N) (a.2.1 : ℝ) :=
  (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp ha).2).2).2

theorem omega3_finite_output_lt {N d : ℕ} {z y : ℝ}
    (hN : 4 ≤ N) (heven : Even N) {a : Omega3FiniteLabel}
    (ha : a ∈ omega3FiniteLabels N d z y) : omega3FiniteOutput a < N := by
  obtain ⟨hb, hp, _, _⟩ := mem_filter.mp (omega3_finite_label_source ha)
  exact omega3_prime_output_lt hN heven hp (by simpa using mem_range.mp hb)

theorem omega3_finite_label_divisor {N d : ℕ} {z y : ℝ} {a : Omega3FiniteLabel}
    (ha : a ∈ omega3FiniteLabels N d z y) : d ∣ N - omega3FiniteOutput a := by
  have hdiv := (mem_filter.mp (omega3_finite_label_source ha)).2.2.1
  exact (show d ∣ d * a.2.2.1 * a.2.1 * a.1 from
    ⟨a.2.2.1 * a.2.1 * a.1, by ring⟩).trans hdiv

theorem omega3_finite_triple_large {N d : ℕ} {z y η : ℝ}
    (hlow : (N : ℝ) ^ η ≤ z) {a : Omega3FiniteLabel}
    (ha : a ∈ omega3FiniteLabels N d z y) (j : Fin 3) :
    (omega3FiniteTriple a j).Prime ∧
      omega3FiniteTriple a j ∣ N - omega3FiniteOutput a ∧
      (N : ℝ) ^ η ≤ (omega3FiniteTriple a j : ℝ) := by
  obtain ⟨h3, hrest⟩ := mem_sigma.mp ha
  obtain ⟨h2, hrest⟩ := mem_sigma.mp hrest
  obtain ⟨h1, hout⟩ := mem_sigma.mp hrest
  have hdiv := (mem_filter.mp hout).2.2.1
  have hp1 := mem_primeWindow.mp h1
  have hp2 := mem_primeWindow.mp h2
  have hp3 := mem_primeWindow.mp h3
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) j
  · exact ⟨hp1.1, (show a.2.2.1 ∣ d * a.2.2.1 * a.2.1 * a.1 from
        ⟨d * a.2.1 * a.1, by ring⟩).trans hdiv, hlow.trans hp1.2.2.1⟩
  · exact ⟨hp2.1, (show a.2.1 ∣ d * a.2.2.1 * a.2.1 * a.1 from
        ⟨d * a.2.2.1 * a.1, by ring⟩).trans hdiv, hlow.trans hp2.2.2.1⟩
  · exact ⟨hp3.1, (dvd_mul_left a.1 (d * a.2.2.1 * a.2.1)).trans hdiv,
      hlow.trans hp3.2.2.1⟩

theorem omega3_source_filter_sum_le_outputs
    {N d : ℕ} {z y η : ℝ} (P : ℕ → Prop) [DecidablePred P] (E : Finset ℕ)
    (hN : 4 ≤ N) (heven : Even N) (hη : 0 < η)
    (hlow : (N : ℝ) ^ η ≤ z)
    (hPE : ∀ ell, ell.Prime → ell ≤ N → P ell → ell ∈ E) :
    (∑ p3 ∈ primeWindow N z y,
      ∑ p2 ∈ primeWindow N z (p3 : ℝ),
        ∑ p1 ∈ primeWindow N z (p2 : ℝ),
          (((sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).filter
            P).card : ℝ)) ≤ (1 / η) ^ 3 * (E.card : ℝ) := by
  rw [← omega3_finite_filter_card N d z y P]
  have hsub : (omega3FiniteLabels N d z y).filter (fun a => P (omega3FiniteOutput a)) ⊆
      (omega3FiniteLabels N d z y).filter (fun a => omega3FiniteOutput a ∈ E) := by
    intro a ha
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    have hs := mem_filter.mp (omega3_finite_label_source ha)
    exact mem_filter.mpr ⟨ha, hPE _ hs.2.1 (omega3_finite_output_lt hN heven ha).le hp⟩
  calc
    _ ≤ (((omega3FiniteLabels N d z y).filter
      (fun a => omega3FiniteOutput a ∈ E)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := omega3_labels_card_le_allowed_outputs _ _ _ E
      omega3_finite_label_injective.injOn (by omega) hη
      (fun _ ha => omega3_finite_output_lt hN heven ha)
      (fun _ ha => omega3_finite_triple_large hlow ha)

theorem omega3_source_badD_sum_le_power
    {N d : ℕ} {z y η : ℝ}
    (hN : 4 ≤ N) (heven : Even N) (hd : 0 < d) (hdN : d ≤ N) (hη : 0 < η)
    (hlow : (N : ℝ) ^ η ≤ z)
    (hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ)) :
    (∑ p3 ∈ primeWindow N z y,
      ∑ p2 ∈ primeWindow N z (p3 : ℝ),
        ∑ p1 ∈ primeWindow N z (p2 : ℝ),
          ((omega3BadDFibre N d p1 p2 p3).card : ℝ)) ≤
      (1 / η) ^ 4 * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
  unfold omega3BadDFibre
  rw [← omega3_finite_filter_card N d z y (Omega3BadD N d)]
  unfold Omega3BadD
  convert omega3_bad_labels_card_le_power (N := N) (d := d) (η := η) (r := 3)
    (omega3FiniteLabels N d z y)
    omega3FiniteOutput omega3FiniteTriple omega3_finite_label_injective.injOn
    (by omega) hd hdN hη hlarge (fun _ ha => omega3_finite_output_lt hN heven ha)
    (fun _ ha => omega3_finite_label_divisor ha)
    (fun _ ha => omega3_finite_triple_large hlow ha) using 1
  congr 2
  ext a
  simp only [mem_filter]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryCount

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

theorem reboxing_source_count_le_divisor {N d : ℕ} (M : ℕ) (z : ℝ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) :
    (sourceSieveCount N d M z : ℝ) ≤ (N : ℝ) / d := by
  have hcard : (sourceSieveCarrier N d M z).card ≤ (Ioc 0 (N / d)).card := by
    apply card_le_card_of_injOn (fun p => (N - p) / d)
    · intro p hp
      obtain ⟨hpN, hp, hdp, _⟩ := mem_filter.mp hp
      have hpN' : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hpN)
      have hn := complement_pos_of_even hN he hpN' hp
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdp) hd,
        Nat.div_le_div_right (Nat.sub_le N p)⟩
    · intro p hp q hq hpq
      obtain ⟨hpN, _, hdp, _⟩ := mem_filter.mp hp
      obtain ⟨hqN, _, hdq, _⟩ := mem_filter.mp hq
      have hpN' := Nat.lt_succ_iff.mp (mem_range.mp hpN)
      have hqN' := Nat.lt_succ_iff.mp (mem_range.mp hqN)
      have heq := congrArg (fun n : ℕ => d * n) hpq
      dsimp at heq
      rw [Nat.mul_div_cancel' hdp, Nat.mul_div_cancel' hdq] at heq
      omega
  have hh : (sourceSieveCarrier N d M z).card ≤ N / d := by simpa using hcard
  calc
    _ = ((sourceSieveCarrier N d M z).card : ℝ) := by simp [sourceSieveCount]
    _ ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hh
    _ ≤ _ := Nat.cast_div_le

noncomputable def reboxingBoundaryCount {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (Y Z : ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ p ∈ primeWindow N (Y d) (Z d),
      (sourceSieveCount N (d * p) (d * N) (p : ℝ) : ℝ)

theorem reboxingBoundaryCount_nonneg {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (Y Z : ℕ → ℝ) : 0 ≤ reboxingBoundaryCount N W Y Z := by
  unfold reboxingBoundaryCount
  apply sum_nonneg
  intro d _
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro p _
  simp only [sourceSieveCount, Int.cast_natCast]
  positivity

theorem reboxingBoundaryCount_le_mass {i N : ℕ} (W : Fin i → Finset ℕ)
    (Y Z : ℕ → ℝ) {B : ℝ} (hN : 4 ≤ N) (he : Even N)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hmass : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N (Y d) (Z d), (1 : ℝ) / p) ≤ B) :
    reboxingBoundaryCount N W Y Z ≤
      (N : ℝ) * B * boxConvolutionReciprocalMass W := by
  unfold reboxingBoundaryCount boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hmem
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd d hmem
  calc
    _ ≤ (convolutionCoeff W d : ℝ) *
        ∑ p ∈ primeWindow N (Y d) (Z d), (N : ℝ) / ((d : ℝ) * p) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro p hp
      simpa only [Nat.cast_mul] using reboxing_source_count_le_divisor (d * N) (p : ℝ)
        hN he (Nat.mul_pos (hd d hmem) (mem_primeWindow.mp hp).1.pos)
    _ = (convolutionCoeff W d : ℝ) * ((N : ℝ) / d) *
        ∑ p ∈ primeWindow N (Y d) (Z d), (1 : ℝ) / p := by
      simp_rw [show ∀ p : ℕ, (N : ℝ) / ((d : ℝ) * p) =
        ((N : ℝ) / d) * (1 / (p : ℝ)) by intro p; ring]
      rw [← mul_sum, mul_assoc]
    _ ≤ (convolutionCoeff W d : ℝ) * ((N : ℝ) / d) * B :=
      mul_le_mul_of_nonneg_left (hmass d hmem) (by positivity)
    _ = _ := by ring

theorem reboxingBoundaryCount_le_theta {i N : ℕ} {Q B : ℝ}
    (W : Fin i → Finset ℕ) (Y Z : ℕ → ℝ)
    (hN : 4 ≤ N) (he : Even N) (hB : 0 ≤ B)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 < Q / d ∧ Q / d ≤ N)
    (hmass : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N (Y d) (Z d), (1 : ℝ) / p) ≤
        B / log (N : ℝ) ^ (5 : ℕ)) :
    reboxingBoundaryCount N W Y Z ≤
      (B / (2 * liuUniversalProduct) / log (N : ℝ) ^ (3 : ℕ)) * boxTheta N Q W := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hU := liuUniversalProduct_pos
  have hfinite := reboxingBoundaryCount_le_mass W Y Z hN he hd hmass
  have hTheta := boxTheta_lower_of_support W hN hd hQ
  calc
    _ ≤ (N : ℝ) * (B / log (N : ℝ) ^ (5 : ℕ)) *
        boxConvolutionReciprocalMass W := hfinite
    _ = (B / (2 * liuUniversalProduct) / log (N : ℝ) ^ (3 : ℕ)) *
        (2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
          boxConvolutionReciprocalMass W) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hTheta (by positivity)

theorem reboxing_boundary_relative {α K ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Q : ℝ) (W : Fin i → Finset ℕ) (Y Z : ℕ → ℝ),
      (∀ d ∈ boxConvolutionSupport W, 0 < d) →
      (∀ d ∈ boxConvolutionSupport W, 1 < Q / d ∧ Q / d ≤ N) →
      (∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ α ≤ Y d ∧
        Y d ≤ Z d ∧ log (Z d / Y d) ≤ K / log (N : ℝ) ^ (4 : ℕ)) →
      reboxingBoundaryCount N W Y Z ≤ ε * boxTheta N Q W := by
  obtain ⟨T, hT⟩ := reboxing_short_prime_mass hα hK
  let B := 2 * K / α + 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hU := liuUniversalProduct_pos
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbudget : ∀ᶠ N : ℕ in atTop,
      B / (2 * liuUniversalProduct) / ε ≤ log (N : ℝ) ^ (3 : ℕ) :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hlogt).eventually
      (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (4 : ℕ), hbudget]
    with N hN hN4 hbud
  intro he i Q W Y Z hd hQ hw
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hm : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N (Y d) (Z d), (1 : ℝ) / p) ≤ B / log (N : ℝ) ^ (5 : ℕ) := by
    intro d hmem
    exact hT N hN (Y d) (Z d) (hw d hmem).1 (hw d hmem).2.1 (hw d hmem).2.2
  have hθ : 0 ≤ boxTheta N Q W := by
    apply le_trans _ (boxTheta_lower_of_support W hN4 hd hQ)
    apply mul_nonneg (by positivity)
    unfold boxConvolutionReciprocalMass
    exact sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
  have hpay : B / (2 * liuUniversalProduct) / log (N : ℝ) ^ (3 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ hε).1 hbud
    nlinarith
  exact (reboxingBoundaryCount_le_theta W Y Z hN4 he hB.le hd hQ hm).trans
    (mul_le_mul_of_nonneg_right hpay hθ)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3FiniteErrorWeighted

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem omega3_badDCount_le_reciprocal_mass {i N : ℕ} {δ s t η : ℝ}
    (W : Fin i → Finset ℕ) (hN : 4 ≤ N) (heven : Even N) (hη : 0 < η)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ d ≤ N)
    (hlow : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ η ≤ wuLocalCutoff N δ d t)
    (hlarge : ∀ d ∈ boxConvolutionSupport W,
      ∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ)) :
    omega3BadDCount N δ s t W ≤
      ((1 / η) ^ 4 * ((N : ℝ) / (N : ℝ) ^ η)) * boxConvolutionReciprocalMass W := by
  unfold omega3BadDCount omega3LabelSum boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hdS
  calc
    _ ≤ (convolutionCoeff W d : ℝ) *
        ((1 / η) ^ 4 * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) :=
      mul_le_mul_of_nonneg_left
        (omega3_source_badD_sum_le_power hN heven (hd d hdS).1 (hd d hdS).2 hη
          (hlow d hdS) (hlarge d hdS)) (Nat.cast_nonneg _)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SourceDensity

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open MathlibNt.SieveTheory.SingularSeries

theorem omega3_source_sqrt_tendsto {δ : ℝ} (hδhi : δ < 1 / 2) :
    Tendsto (fun N : ℕ => sqrt ((N : ℝ) ^ (1 / 2 - δ))) atTop atTop := by
  have heq : (fun N : ℕ => sqrt ((N : ℝ) ^ (1 / 2 - δ))) =
      (fun N : ℕ => (N : ℝ) ^ ((1 / 2 - δ) / 2)) := by
    funext N
    rw [sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  rw [heq]
  exact (tendsto_rpow_atTop (by linarith : 0 < (1 / 2 - δ) / 2)).comp
    tendsto_natCast_atTop_atTop

theorem omega3_source_rosser_density {δ ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ordinaryRosserMainSum true N 1 (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      ((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
        (8 / (1 - 2 * δ))) * wuSingularSeries N / log N := by
  obtain ⟨z0, hdensity⟩ := ordinaryRosser_upper_density_canonical hρ
  have hZTop := omega3_source_sqrt_tendsto hδhi
  have hlocal := hZTop.eventually
    (eventually_localSieveProduct_relative (2 / (1 / 2 - δ)) ρ
      (by
        have : 0 < 1 / 2 - δ := by linarith
        positivity) hρ)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (show ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧
      (sqrt ((N : ℝ) ^ (1 / 2 - δ)) ≥ max z0 3) ∧
      (∀ M : ℕ, 0 < M → Even M →
        (M : ℝ) ≤ (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ^ (2 / (1 / 2 - δ)) →
        |localSieveProduct M (sqrt ((N : ℝ) ^ (1 / 2 - δ))) /
          (2 * exp (-eulerMascheroniConstant) * wuSingularSeries M /
            log (sqrt ((N : ℝ) ^ (1 / 2 - δ)))) - 1| ≤ ρ) from
      (eventually_ge_atTop 4).and
        ((hZTop.eventually (eventually_ge_atTop (max z0 3))).and hlocal))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN heven
  obtain ⟨hN4, hZ, hloc⟩ := hT N ((le_max_right _ _).trans hN)
  have hgeom := omega3_source_sieve_geometry (show 2 ≤ N by omega) hδ hδhi
  have hlog : 0 < log (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := log_pos hgeom.2.1
  have hC : 0 < wuSingularSeries N := by
    rw [wuSingularSeries_eq_liu N (by omega)]
    exact liuUniversalProduct_pos.trans_le (liuUniversalProduct_le_liuSingularSeries N)
  have hmainpos :
      0 < 2 * exp (-eulerMascheroniConstant) * wuSingularSeries N /
        log (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by positivity
  have hlocalBound := (abs_le.mp
    (hloc N (by omega) heven (omega3_source_le_sqrt_power (by omega) hδhi).le)).2
  have hproduct :
      localSieveProduct N (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
        (1 + ρ) * (2 * exp (-eulerMascheroniConstant) * wuSingularSeries N /
          log (sqrt ((N : ℝ) ^ (1 / 2 - δ)))) := by
    apply (div_le_iff₀ hmainpos).mp
    linarith
  have hden := hdensity N 1 heven (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
    ((N : ℝ) ^ (1 / 2 - δ)) 2 ((le_max_left _ _).trans hZ)
    (by have := (le_max_right _ _).trans hZ; linarith) (by positivity)
    hgeom.2.2.2.2.2.2.2.symm (by norm_num) (by norm_num)
  have hF : jr1965F 2 = exp eulerMascheroniConstant := by
    rw [jr1965F_eq_of_le_three (by norm_num : (2 : ℝ) ≤ 3)]
    ring
  rw [hF, one_mul, ← localSievePrimes_eq_primeWindow, ← localSieveProduct] at hden
  calc
    _ ≤ (exp eulerMascheroniConstant + ρ) *
        localSieveProduct N (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := hden
    _ ≤ (exp eulerMascheroniConstant + ρ) *
        ((1 + ρ) * (2 * exp (-eulerMascheroniConstant) * wuSingularSeries N /
          log (sqrt ((N : ℝ) ^ (1 / 2 - δ))))) :=
      mul_le_mul_of_nonneg_left hproduct (by positivity)
    _ = _ := omega3_source_density_factor (by omega) hδhi

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SieveSource

namespace Wu2008DoubleSieve

open Finset Real

theorem omega3_switched_upper_source_finite {i N : ℕ} {δ : ℝ}
    (he : Even N) (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (s t : ℝ) (W : Fin i → Finset ℕ) :
    let Q := (N : ℝ) ^ (1 / 2 - δ)
    let Z := sqrt Q
    let D := ⌊Q⌋₊ + 1
    omega3SwitchedSiftedCountLE N δ s t Z W ≤
      omega3SieveX N δ s t W * ordinaryRosserMainSum true N 1 D Z +
        omega3SieveR1 N D δ s t Z W + omega3SieveR2 N D δ s t Z W := by
  have hg := omega3_source_sieve_geometry hN hδ hδhi
  exact omega3_switched_upper_finite he δ s t _ W hg.2.2.2.2.1 hg.2.2.2.2.2.1

theorem omega3_switched_upper_source_density {δ ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (s t : ℝ) (W : Fin i → Finset ℕ),
      let Q := (N : ℝ) ^ (1 / 2 - δ)
      let Z := sqrt Q
      let D := ⌊Q⌋₊ + 1
      omega3SwitchedSiftedCountLE N δ s t Z W ≤
        omega3SieveX N δ s t W *
          (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
            (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) +
          omega3SieveR1 N D δ s t Z W + omega3SieveR2 N D δ s t Z W := by
  obtain ⟨T, hT, hdensity⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨T, hT, ?_⟩
  intro N hN he i s t W
  have hfinite := omega3_switched_upper_source_finite he (by omega) hδ hδhi s t W
  have hmain := mul_le_mul_of_nonneg_left (hdensity N hN he)
    (omega3SieveX_nonneg N δ s t W)
  dsimp only at hfinite ⊢
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFAnalytic

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

open scoped Classical

namespace JR

end JR

noncomputable def jrHatDecayConstant : ℝ := Real.exp 2 * (1 + Real.exp 1)

theorem jrHatDecayConstant_pos : 0 < jrHatDecayConstant := by
  unfold jrHatDecayConstant
  positivity

private theorem wu1736_shift_difference_bound (g h : ℝ → ℝ)
    (hg : ∀ t : ℝ, 1 ≤ t →
      |g t - 1| ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * Real.exp 2 * Real.exp (-t))
    (hh : ∀ t : ℝ, 1 ≤ t →
      |h t - 1| ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * Real.exp 2 * Real.exp (-t))
    {s : ℝ} (hs : 2 ≤ s) :
    g s - h (s - 1) ≤
      MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
  have hg' := (abs_le.mp (hg s (by linarith))).2
  have hh' := (abs_le.mp (hh (s - 1) (by linarith))).1
  have he : MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
      MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) =
        MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
    rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
    unfold jrHatDecayConstant
    ring
  linarith

theorem jr_hat_mul_coordinate_le_exp (sign : ErrorSign) {s : ℝ} (hs : 2 ≤ s) :
    s * MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers.T sign s ≤
      jrHatDecayConstant * Real.exp (-s) := by
  have hc : 0 < MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant := by
    unfold MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant
    positivity
  have hs0 : 0 < s := by linarith
  have hplus := wu1736_shift_difference_bound MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f
    (fun _ ht => MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.abs_jr1965F_sub_one_le_exp ht)
    (fun _ ht => MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.abs_jr1965f_sub_one_le_exp ht) hs
  cases sign with
  | plus =>
      change s * MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965HatPlus s ≤ _
      rw [MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965HatPlus_eq (by linarith)]
      have heq : s * ((MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F s - MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f (s - 1)) /
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * s)) =
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F s - MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f (s - 1)) / MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant := by
        field_simp
      rw [heq]
      exact (div_le_iff₀ hc).mpr (hplus.trans_eq (mul_comm _ _))
  | minus =>
      change s * MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965HatMinus s ≤ _
      rw [MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965HatMinus_eq hs]
      have hF := (abs_le.mp (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.abs_jr1965F_sub_one_le_exp
        (show 1 ≤ s - 1 by linarith))).2
      have hf := (abs_le.mp (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.abs_jr1965f_sub_one_le_exp
        (show 1 ≤ s by linarith))).1
      have hn : MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F (s - 1) - MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f s ≤
          MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
        have he : MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) +
            MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * Real.exp 2 * Real.exp (-s) =
              MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
          rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
          unfold jrHatDecayConstant
          ring
        linarith
      have heq : s * ((MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F (s - 1) - MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f s) /
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant * s)) =
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F (s - 1) - MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f s) / MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965DelayConstant := by
        field_simp
      rw [heq]
      exact (div_le_iff₀ hc).mpr (hn.trans_eq (mul_comm _ _))

theorem jr_errorEnvelope_le_exp (N : ℕ) {R s : ℝ}
    (hs : 2 ≤ s) (hbudget : s ^ 13 ≤ Real.log R) :
    errorEnvelope MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers N R 12 s ≤
      Real.exp 1 * (jrHatDecayConstant * Real.exp (-s)) := by
  have ht : 0 ≤ s * MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers.T (ErrorSign.ofDepth N) s :=
    mul_nonneg (by linarith)
      (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatSourceContract.positive _ _ (by linarith)).le
  have he := moving_envelope_le_exp_one (by linarith : 0 < s) hbudget
  have hh := jr_hat_mul_coordinate_le_exp (ErrorSign.ofDepth N) hs
  unfold errorEnvelope Section13HatLayers.kappaHat
  norm_num only [sub_self, zero_add, Real.rpow_one]
  rw [show s ^ (12 : ℝ) = s ^ (12 : ℕ) from Real.rpow_natCast s 12, mul_assoc]
  exact (mul_le_mul_of_nonneg_right he ht).trans
    (mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le)

theorem exists_jr_finiteSourceLayer_exp_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (s : ℝ), 1 ≤ N → 2 ≤ s →
      s ∈ KappaOneModel.parityDomain 2 N →
      finiteSourceLayer 1 2 N s ≤ A * Real.exp (-s) := by
  obtain ⟨C, hC, h⟩ := finiteSourceLayer_le_uniform_mul_hat
    (lemma132_finiteLayerHatUniform_slack MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatSourceContract)
  refine ⟨C * jrHatDecayConstant, mul_pos (by linarith) jrHatDecayConstant_pos, ?_⟩
  intro N s hN hs hdom
  exact (h N s hN (by linarith) hdom).trans
    ((mul_le_mul_of_nonneg_left (jr_hat_mul_coordinate_le_exp _ hs)
      (by linarith : 0 ≤ C)).trans_eq (by ring))

theorem sourceParameters_twelve_third_five :
    SuzukiClaim145SourceParameters 12 (1 / 3) 5 := by
  constructor <;> norm_num

theorem exists_actualT_exp_bound :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N R : ℕ) (s : ℝ),
        2 ≤ K → HasDimensionOneLocalProductBound S K →
        1 ≤ N → 2 ≤ R → 2 ≤ s →
        s ∈ KappaOneModel.parityDomain 2 N →
        s ^ 13 ≤ Real.log (R : ℝ) →
        Real.exp 1 ≤ Real.log (R : ℝ) →
        2 ≤ ⌈(R : ℝ) ^ (1 / s)⌉₊ →
        suzukiActualT S N R ⌈(R : ℝ) ^ (1 / s)⌉₊ ≤
          suzukiVProduct S (⌈(R : ℝ) ^ (1 / s)⌉₊ : ℝ) *
            (A * Real.exp (-s) +
              B * Real.exp (Real.sqrt K) * Real.exp (-s) *
                (Real.log (R : ℝ)) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨Cmin, _hmin, hsource⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatSourceContract
      sourceParameters_twelve_third_five
  obtain ⟨_C145, _Clow, C, _h145, _hlow, hC, hsource⟩ := hsource Cmin le_rfl
  obtain ⟨A, hA, hlayer⟩ := exists_jr_finiteSourceLayer_exp_bound
  refine ⟨A, C * Real.exp 1 * jrHatDecayConstant, hA,
    mul_pos (mul_pos (by linarith) (Real.exp_pos 1)) jrHatDecayConstant_pos, ?_⟩
  intro S K N R s hK hlocal hN hR hs hdom hbudget hlog hz
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hsSigma : s ≤ sourceSigma (R : ℝ) 12 := by
    exact moving_range_of_power_budget hR0 (by linarith) hbudget hlog
  have hraw := hsource S K hK hlocal N hN R hR hR s hdom hsSigma hz
  have henv := jr_errorEnvelope_le_exp N hs hbudget
  have hlog0 : 0 ≤ (Real.log (R : ℝ)) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hlog).le _
  apply hraw.trans
  apply mul_le_mul_of_nonneg_left _ (suzukiVProduct_nonneg S _)
  apply add_le_add (hlayer N s hN hs hdom)
  calc
    C * Real.exp (Real.sqrt K) *
        errorEnvelope MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers N (R : ℝ) 12 s *
        (Real.log (R : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
      C * Real.exp (Real.sqrt K) *
        (Real.exp 1 * (jrHatDecayConstant * Real.exp (-s))) *
        (Real.log (R : ℝ)) ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left henv
          (mul_nonneg (by linarith) (Real.exp_pos _).le)) hlog0
    _ = _ := by ring

end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFCoarseDensitySource

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity

open MeasureTheory intervalIntegral Set

open SuzukiFiniteContinuousLayers

open JurkatRichert1965ChenGammaOneQOne

open scoped Classical BigOperators Interval

theorem sourceTPlus_eq_jr1965F_sub_one_initial {s : ℝ}
    (hs1 : 1 < s) (hs3 : s ≤ 3) :
    suzukiProposition118SourceTPlus s = jr1965F s - 1 := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract hs1 hs3
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract] at h
  rw [jr1965F_eq_of_le_three hs3]
  have hsne : s ≠ 0 := by linarith
  field_simp
  nlinarith

theorem sourceTMinus_eq_one_sub_jr1965f_initial {s : ℝ}
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    suzukiProposition118SourceTMinus s = 1 - jr1965f s := by
  have hrec := jr1965f_integral_recurrence (v := 2) le_rfl hs2
  have hint :
      (∫ t in (2 : ℝ)..s, jr1965F (t - 1)) =
        (2 * Real.exp Real.eulerMascheroniConstant) *
          ∫ t in (2 : ℝ)..s, (t - 1)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hs2] at ht
    change jr1965F (t - 1) =
      2 * Real.exp Real.eulerMascheroniConstant * (t - 1)⁻¹
    rw [jr1965F_eq_of_le_three (by linarith [ht.2])]
    exact div_eq_mul_inv _ _
  rw [jr1965f_initial le_rfl, mul_zero, zero_add, hint] at hrec
  have hsource :=
    one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract hs2 hs4
  unfold suzukiLowerSieveFactorFirstInterval at hsource
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract] at hsource
  have hsne : s ≠ 0 := by linarith
  field_simp at hsource
  simp only [one_div] at hsource
  nlinarith

private theorem wu1750_sourceParity_eq_jr1965_on_strip (n : ℕ) :
    ∀ s : ℝ, 2 ≤ s → s ≤ (n : ℝ) + 3 →
      suzukiProposition118SourceTPlus s = jr1965F s - 1 ∧
      suzukiProposition118SourceTMinus s = 1 - jr1965f s := by
  induction n with
  | zero =>
      intro s hs2 hs3
      constructor
      · exact sourceTPlus_eq_jr1965F_sub_one_initial (by linarith) (by simpa using hs3)
      · exact sourceTMinus_eq_one_sub_jr1965f_initial hs2 (by norm_num at hs3; linarith)
  | succ n ih =>
      intro s hs2 hsN
      by_cases hsold : s ≤ (n : ℝ) + 3
      · exact ih s hs2 hsold
      have hs3 : 3 ≤ s := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hshift : ∀ t ∈ Set.uIcc (3 : ℝ) s,
          suzukiProposition118SourceTPlus (t - 1) = jr1965F (t - 1) - 1 ∧
          suzukiProposition118SourceTMinus (t - 1) = 1 - jr1965f (t - 1) := by
        intro t ht
        rw [Set.uIcc_of_le hs3] at ht
        apply ih (t - 1) (by linarith [ht.1])
        push_cast at hsN
        linarith [ht.2]
      have hFint : IntervalIntegrable (fun t => jr1965F (t - 1)) volume 3 s := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        rw [Set.uIcc_of_le hs3] at ht
        change 0 < t - 1
        linarith [ht.1]
      have hfint : IntervalIntegrable (fun t => jr1965f (t - 1)) volume 3 s := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        rw [Set.uIcc_of_le hs3] at ht
        change 0 < t - 1
        linarith [ht.1]
      have hp := suzukiProposition118SourceTPlus_weighted_sub
        jr1965Section13HatSourceContract (x := 3) le_rfl hs3
      have hm := suzukiProposition118SourceTMinus_weighted_sub
        jr1965Section13HatSourceContract (x := 3) (by norm_num) hs3
      have hpi :
          (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTPlus (t - 1)) =
            (∫ t in (3 : ℝ)..s, jr1965F (t - 1)) - (s - 3) := by
        rw [intervalIntegral.integral_congr (fun t ht => (hshift t ht).1)]
        rw [intervalIntegral.integral_sub hFint intervalIntegrable_const]
        simp
      have hmi :
          (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTMinus (t - 1)) =
            (s - 3) - ∫ t in (3 : ℝ)..s, jr1965f (t - 1) := by
        rw [intervalIntegral.integral_congr (fun t ht => (hshift t ht).2)]
        rw [intervalIntegral.integral_sub intervalIntegrable_const hfint]
        simp
      rw [hmi, sourceTPlus_eq_jr1965F_sub_one_initial (s := 3)
        (by norm_num) (by norm_num)] at hp
      rw [hpi, sourceTMinus_eq_one_sub_jr1965f_initial (s := 3)
        (by norm_num) (by norm_num)] at hm
      have hF := jr1965F_integral_recurrence (v := 3) (by norm_num) hs3
      have hf := jr1965f_integral_recurrence (v := 3) (by norm_num) hs3
      constructor <;> nlinarith

theorem sourceParity_eq_jr1965 {s : ℝ} (hs : 2 ≤ s) :
    suzukiProposition118SourceTPlus s = jr1965F s - 1 ∧
    suzukiProposition118SourceTMinus s = 1 - jr1965f s :=
  wu1750_sourceParity_eq_jr1965_on_strip ⌈s⌉₊ s hs (by linarith [Nat.le_ceil s])

theorem finiteSourceLayer_odd_le_jr1965F_sub_one (m : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    finiteSourceLayer 1 2 (2 * m + 1) s ≤ jr1965F s - 1 := by
  rw [← (sourceParity_eq_jr1965 hs).1,
    finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
  unfold suzukiOddSourceUpperPartialSum suzukiProposition118SourceTPlus
  exact (summable_suzukiProposition118SourceTPlus_of_sourceContract
    jr1965Section13HatSourceContract (by linarith)).sum_le_tsum _
      (fun k _ => suzukiLayer_one_two_odd_nonneg (by linarith) k)

theorem finiteSourceLayer_even_le_one_sub_jr1965f (m : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    finiteSourceLayer 1 2 (2 * m) s ≤ 1 - jr1965f s := by
  rw [← (sourceParity_eq_jr1965 hs).2, finiteSourceLayer_two_mul_eq_sum_evenLayers]
  unfold suzukiProposition118SourceTMinus
  exact (summable_suzukiProposition118SourceTMinus_of_sourceContract
    jr1965Section13HatSourceContract hs).sum_le_tsum _
      (fun k _ => suzukiLayer_one_two_even_nonneg hs k)

end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity

end
