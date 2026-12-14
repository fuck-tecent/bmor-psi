import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book003Stickelberger

-- Catalan.FactorDescent
section
noncomputable section
namespace Catalan

open NumberField Catalan.Stickelberger

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def conjIdeal (P : Ideal (𝓞 K)) (a : (ZMod p)ˣ) : Ideal (𝓞 K) :=
  Ideal.map (integerAut K (σ p K a)⁻¹).toRingHom P

theorem conjIdeal_isPrime (P : Ideal (𝓞 K)) [P.IsPrime] (a : (ZMod p)ˣ) :
    (conjIdeal p K P a).IsPrime :=
  Ideal.map_isPrime_of_equiv (integerAut K (σ p K a)⁻¹)

theorem conjIdeal_ne_bot (P : Ideal (𝓞 K)) (hP0 : P ≠ ⊥) (a : (ZMod p)ˣ) :
    conjIdeal p K P a ≠ ⊥ := by
  intro h
  refine hP0 (le_bot_iff.mp fun x hx => ?_)
  have hmem : (integerAut K (σ p K a)⁻¹) x ∈ conjIdeal p K P a :=
    Ideal.mem_map_of_mem _ hx
  rw [h, Ideal.mem_bot] at hmem
  have := (integerAut K (σ p K a)⁻¹).injective (by simpa using hmem)
  simpa using this

open scoped Classical in

theorem ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP0 : P ≠ ⊥)
    (γ : 𝓞 K) (hγ : γ ≠ 0) (u : Kˣ) (hu : (u : K) = algebraMap (𝓞 K) K γ)
    (hall : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ →
      emultiplicity Q (Ideal.span {γ})
        = ∑ a ∈ Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K P a = Q),
            (((a : ZMod p).val : ℕ) : ℕ∞)) :
    ipow p K (idealUnit K P hP0) (pθ p K) = principalIdeal K u := by
  have hspan : (Ideal.span {γ} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hγ
  have hfac : Ideal.span {γ}
      = ∏ a : (ZMod p)ˣ, conjIdeal p K P a ^ ((a : ZMod p).val : ℕ) :=
    span_eq_prod_pow_of_emultiplicity_fiber Finset.univ (conjIdeal p K P)
      (fun a => ((a : ZMod p).val : ℕ)) hγ
      (fun a _ => conjIdeal_isPrime p K P a) (fun a _ => conjIdeal_ne_bot p K P hP0 a)
      (fun Q hQ hQ0 => hall Q hQ hQ0)
  have hJ : ∀ a : (ZMod p)ˣ, a ∈ (Finset.univ : Finset (ZMod p)ˣ) →
      ((idealAct K (σ p K a)⁻¹ (idealUnit K P hP0) : FracIdeal K))
        = ((conjIdeal p K P a : Ideal (𝓞 K)) : FracIdeal K) :=
    fun a _ => idealAct_idealUnit K (σ p K a)⁻¹ P hP0
  have hunits : idealUnit K (Ideal.span {γ}) hspan
      = ∏ a : (ZMod p)ˣ, (idealAct K (σ p K a)⁻¹ (idealUnit K P hP0))
          ^ ((a : ZMod p).val : ℕ) :=
    idealUnit_eq_prod_pow Finset.univ (conjIdeal p K P)
      (fun a => ((a : ZMod p).val : ℕ)) (Ideal.span {γ}) hspan hfac
      (fun a => idealAct K (σ p K a)⁻¹ (idealUnit K P hP0)) hJ
  rw [ipow_pθ_eq_prod p K (idealUnit K P hP0)]
  simp only [zpow_natCast]
  rw [← hunits, idealUnit_span_eq_principalIdeal γ u hu hspan]

theorem ipow_pθ_eq_principalIdeal_of_emultiplicity
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP0 : P ≠ ⊥)
    (γ : 𝓞 K) (hγ : γ ≠ 0) (u : Kˣ) (hu : (u : K) = algebraMap (𝓞 K) K γ)
    (hinj : ∀ a b : (ZMod p)ˣ, conjIdeal p K P a = conjIdeal p K P b → a = b)
    (hat : ∀ a : (ZMod p)ˣ, emultiplicity (conjIdeal p K P a) (Ideal.span {γ})
      = (((a : ZMod p).val : ℕ) : ℕ∞))
    (hout : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ →
      (∀ a : (ZMod p)ˣ, Q ≠ conjIdeal p K P a) →
      emultiplicity Q (Ideal.span {γ}) = 0) :
    ipow p K (idealUnit K P hP0) (pθ p K) = principalIdeal K u := by
  classical
  refine ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber p K P hP0 γ hγ u hu
    fun Q hQ hQ0 => ?_
  by_cases hmem : ∃ b : (ZMod p)ˣ, conjIdeal p K P b = Q
  · obtain ⟨b, hb⟩ := hmem
    have hfilter :
        (Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K P a = Q)) = {b} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj a b (h.trans hb.symm), fun h => h ▸ hb⟩
    rw [hfilter, Finset.sum_singleton, ← hb]
    exact hat b
  · have hne : ∀ a : (ZMod p)ˣ, Q ≠ conjIdeal p K P a :=
      fun a h => hmem ⟨a, h.symm⟩
    have hfilter :
        (Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K P a = Q)) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hne a h.symm
    rw [hfilter, Finset.sum_empty]
    exact hout Q hQ hQ0 hne

end Catalan
end
end


-- Catalan.Stickelberger.DigitResidue
section
open scoped BigOperators

namespace Catalan.Stickelberger

private lemma digitResidue_unroll (b m : ℕ) (r t : ℕ → ℕ)
    (hrec : ∀ i, b * r i = m * t i + r (i + 1)) (f : ℕ) :
    b ^ f * r 0 = m * (∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i)) + r f := by
  induction f with
  | zero => simp
  | succ f ih =>
      rw [Nat.pow_succ', mul_assoc, ih]
      rw [Nat.mul_add, hrec f]
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
      have hsum :
          (∑ i ∈ Finset.range f, t i * b ^ (f - i)) =
            ∑ i ∈ Finset.range f, (t i * b ^ (f - 1 - i)) * b := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < f := Finset.mem_range.mp hi
        have hsub : f - i = (f - 1 - i) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        ring
      rw [hsum]
      rw [← Finset.sum_mul]
      simp only [Nat.sub_self, pow_zero, one_mul]
      ring

private lemma digitResidue_sum_rev (f : ℕ) (g : Fin f → ℕ) :
    (List.ofFn (fun i : Fin f ↦ g (Fin.rev i))).sum = ∑ i : Fin f, g i := by
  rw [List.sum_ofFn]
  exact Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma digitResidue_ofDigits_ofFn (b f : ℕ) (g : Fin f → ℕ) :
    Nat.ofDigits b (List.ofFn g) = ∑ i : Fin f, g i * b ^ i.val := by
  induction f with
  | zero => simp
  | succ f ih =>
      rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
      rw [ih]
      simp only [Fin.val_zero, pow_zero, mul_one]
      have htail :
          (∑ i : Fin f, g i.succ * b ^ i.succ.val) =
            b * ∑ i : Fin f, g i.succ * b ^ i.val := by
        rw [Finset.mul_sum Finset.univ (fun i : Fin f ↦ g i.succ * b ^ i.val) b]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Fin.val_succ, Nat.pow_succ]
        ring
      rw [htail]

private lemma digitResidue_weight (b f : ℕ) (t : ℕ → ℕ) :
    (∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i)) =
      ∑ i : Fin f, t (Fin.rev i) * b ^ i.val := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ t i * b ^ (f - 1 - i)) f]
  exact Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
    (fun _ ↦ by simp) (fun i _ ↦ by
      simp only [Fin.rev_rev]
      congr 2
      dsimp [Fin.rev]
      omega)

private lemma digitResidue_sum_shift (f : ℕ) (r : ℕ → ℕ) (hcycle : r f = r 0) :
    (∑ i ∈ Finset.range f, r (i + 1)) = ∑ i ∈ Finset.range f, r i := by
  rw [Finset.sum_range, Finset.sum_range]
  have hs := Fin.sum_univ_succ (fun j : Fin (f + 1) ↦ r j.val)
  have hc := Fin.sum_univ_castSucc (fun j : Fin (f + 1) ↦ r j.val)
  have heq :
      r 0 + (∑ i : Fin f, r i.succ.val) =
        (∑ i : Fin f, r i.castSucc.val) + r f := by
    calc
      r 0 + (∑ i : Fin f, r i.succ.val) = ∑ j : Fin (f + 1), r j.val := by
        simpa only [Fin.val_zero, Fin.val_succ] using hs.symm
      _ = (∑ i : Fin f, r i.castSucc.val) + r f := by
        simpa only [Fin.val_castSucc, Fin.val_last] using hc
  simp only [Fin.val_castSucc, Fin.val_succ] at heq
  omega

private lemma digitResidue_sumrec (b m f : ℕ) (r t : ℕ → ℕ)
    (hrec : ∀ i, b * r i = m * t i + r (i + 1)) :
    b * (∑ i ∈ Finset.range f, r i) =
      m * (∑ i ∈ Finset.range f, t i) + ∑ i ∈ Finset.range f, r (i + 1) := by
  rw [Finset.mul_sum (Finset.range f) (fun i ↦ r i) b]
  rw [Finset.mul_sum (Finset.range f) (fun i ↦ t i) m]
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl]
  intro i hi
  exact hrec i

private lemma digitResidue_hmod (b m a i : ℕ) :
    (a * b ^ (i + 1)) % m = (b * ((a * b ^ i) % m)) % m := by
  calc
    (a * b ^ (i + 1)) % m = (a * b ^ i * b) % m := by
      rw [pow_succ']
      congr 1
      ring
    _ = ((a * b ^ i) % m * (b % m)) % m := by
      rw [Nat.mul_mod]
    _ = ((b % m) * ((a * b ^ i) % m)) % m := by
      congr 1
      ring
    _ = (b * ((a * b ^ i) % m)) % m := by
      symm
      simpa only [Nat.mod_mod] using Nat.mul_mod b ((a * b ^ i) % m) m

theorem mul_digitSum_eq_mul_sum_mod (b f m d a : ℕ)
    (hb : 1 < b) (hf : 0 < f) (hm : 1 < m)
    (hdm : d * m = b ^ f - 1) (ha : a < m) :
    m * (b.digits (d * a)).sum =
      (b - 1) * ∑ i ∈ Finset.range f, (a * b ^ i) % m := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < m := by omega
  let r : ℕ → ℕ := fun i ↦ (a * b ^ i) % m
  let t : ℕ → ℕ := fun i ↦ b * r i / m
  have hr_lt : ∀ i, r i < m := by
    intro i
    exact Nat.mod_lt _ hm0
  have hrec : ∀ i, b * r i = m * t i + r (i + 1) := by
    intro i
    dsimp [r, t]
    rw [digitResidue_hmod]
    have h := Nat.div_add_mod' (b * ((a * b ^ i) % m)) m
    nlinarith
  have hrf : r f = a := by
    dsimp [r]
    have hpow0 : 0 < b ^ f := Nat.pow_pos hb0
    have hpow : b ^ f = 1 + (b ^ f - 1) := by omega
    have hmul : a * b ^ f = a + m * (d * a) := by
      rw [hpow, Nat.mul_add, ← hdm]
      ring
    rw [hmul]
    have hcomm : m * (d * a) = (d * a) * m := by ring
    rw [hcomm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hunroll := digitResidue_unroll b m r t hrec f
  have hpow_d : b ^ f = 1 + d * m := by
    have hpow0 : 0 < b ^ f := Nat.pow_pos hb0
    have hpow : b ^ f = 1 + (b ^ f - 1) := by omega
    rw [hpow, ← hdm]
  have hexpand : d * a = ∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i) := by
    dsimp [r] at hunroll hrf
    rw [hrf] at hunroll
    rw [hpow_d] at hunroll
    simp [Nat.mod_eq_of_lt ha] at hunroll
    nlinarith [hunroll]
  have ht_lt : ∀ i, t i < b := by
    intro i
    apply (Nat.div_lt_iff_lt_mul hm0).2
    exact Nat.mul_lt_mul_of_pos_left (hr_lt i) (by omega)
  let L : List ℕ := List.ofFn (fun i : Fin f ↦ t (Fin.rev i))
  have hLlen : L.length = f := by
    simp [L]
  have hLmem : ∀ x ∈ L, x < b := by
    intro x hx
    change x ∈ List.ofFn (fun i : Fin f ↦ t (Fin.rev i)) at hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ht_lt (Fin.rev i)
  have hLnum : Nat.ofDigits b L = d * a := by
    have hnum := digitResidue_ofDigits_ofFn b f (fun i : Fin f ↦ t (Fin.rev i))
    dsimp [L]
    calc
      Nat.ofDigits b (List.ofFn (fun i : Fin f ↦ t (Fin.rev i))) =
          ∑ i : Fin f, t (Fin.rev i) * b ^ i.val := hnum
      _ = ∑ i ∈ Finset.range f, t i * b ^ (f - 1 - i) :=
        (digitResidue_weight b f t).symm
      _ = d * a := hexpand.symm
  have hLdigits : (b.digits (Nat.ofDigits b L)).sum = L.sum := by
    apply Nat.sum_digits_ofDigits_eq_sum hb
    exact ⟨hLlen, hLmem⟩
  have hdsum : (b.digits (d * a)).sum = ∑ i : Fin f, t i := by
    rw [← hLnum, hLdigits]
    simpa [L] using digitResidue_sum_rev f (fun i : Fin f ↦ t i)
  have hr0 : r 0 = a := by
    dsimp [r]
    simp [Nat.mod_eq_of_lt ha]
  have hshift :
      (∑ i ∈ Finset.range f, r (i + 1)) = ∑ i ∈ Finset.range f, r i := by
    apply digitResidue_sum_shift f r
    exact hrf.trans hr0.symm
  have hsumrec := digitResidue_sumrec b m f r t hrec
  have hsumrec' :
      b * (∑ i ∈ Finset.range f, r i) =
        m * (∑ i ∈ Finset.range f, t i) + ∑ i ∈ Finset.range f, r i := by
    rw [hshift] at hsumrec
    exact hsumrec
  have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hdsum_range :
      (b.digits (d * a)).sum = ∑ i ∈ Finset.range f, t i := by
    rw [hdsum, Fin.sum_univ_eq_sum_range]
  have hfinal :
      m * (∑ i ∈ Finset.range f, t i) =
        (b - 1) * (∑ i ∈ Finset.range f, r i) := by
    have hmul := congrArg (fun x ↦ x * (∑ i ∈ Finset.range f, r i)) hbsub
    have heq := hmul.trans hsumrec'
    nlinarith [heq]
  calc
    m * (b.digits (d * a)).sum = m * (∑ i ∈ Finset.range f, t i) := by rw [hdsum_range]
    _ = (b - 1) * (∑ i ∈ Finset.range f, r i) := hfinal
    _ = (b - 1) * ∑ i ∈ Finset.range f, (a * b ^ i) % m := by rfl

end Catalan.Stickelberger
end


-- Catalan.Stickelberger.Uniformizer
section
namespace Catalan.Stickelberger

open Ideal NumberField

theorem not_dvd_of_eq_pow_sub_one {ell f m : ℕ} (hell : 2 < ell) (hf : 0 < f)
    (hm : m = ell ^ f - 1) : ¬ ell ∣ m := by
  intro h
  have hpow : 1 ≤ ell ^ f := Nat.one_le_pow _ _ (by omega)
  have hdvd : ell ∣ ell ^ f := dvd_pow_self ell (by omega)
  have h1 : ell ∣ ell ^ f - (ell ^ f - 1) := Nat.dvd_sub hdvd (hm ▸ h)
  rw [show ell ^ f - (ell ^ f - 1) = 1 by omega] at h1
  have := Nat.le_of_dvd one_pos h1
  omega

section Main

variable (ell : ℕ) [Fact ell.Prime] (K : Type*) [Field K] [NumberField K]

theorem map_span_intCast_eq :
    (span {(ell : ℤ)}).map (algebraMap ℤ (𝓞 K)) = span {(ell : 𝓞 K)} := by
  rw [Ideal.map_span]
  simp

theorem span_natCast_ne_bot : (span {(ell : 𝓞 K)}) ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  simpa using (Fact.out : Nat.Prime ell).ne_zero

variable (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(ell : ℤ)})]

theorem natCast_mem_of_liesOver : (ell : 𝓞 K) ∈ P := by
  have h := P.over_def (span {(ell : ℤ)})
  have h2 : (ell : ℤ) ∈ Ideal.under ℤ P := by
    rw [← h]; exact Ideal.mem_span_singleton_self _
  simpa using h2

theorem span_natCast_le_of_liesOver : (span {(ell : 𝓞 K)}) ≤ P := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact natCast_mem_of_liesOver ell K P

theorem finiteMultiplicity_span_natCast :
    FiniteMultiplicity P (span {(ell : 𝓞 K)}) := by
  classical
  have hPbot : P ≠ ⊥ :=
    ne_bot_of_le_ne_bot (span_natCast_ne_bot ell K) (span_natCast_le_of_liesOver ell K P)
  exact finiteMultiplicity_of_emultiplicity_eq_natCast
    (UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hPbot inferInstance).irreducible
      (span_natCast_ne_bot ell K))

end Main

theorem multiplicity_span_natCast_eq (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    multiplicity P (Ideal.span {(ell : 𝓞 K)}) = ell - 1 := by
  have hmdvd : ¬ ell ∣ m := not_dvd_of_eq_pow_sub_one hell hf hm
  have hram : P.ramificationIdx ℤ = ell - 1 := by
    have h := IsCyclotomicExtension.Rat.ramificationIdx_eq (p := ell) (k := 0) (m := m) n K P
      (by rw [hn, pow_one]) hmdvd
    simpa using h
  rw [← map_span_intCast_eq ell K,
    ← IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(ell : ℤ)}) P
      (by rw [map_span_intCast_eq]; exact span_natCast_ne_bot ell K), hram]

theorem emultiplicity_span_natCast_eq (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    emultiplicity P (Ideal.span {(ell : 𝓞 K)}) = ((ell - 1 : ℕ) : ℕ∞) := by
  rw [(finiteMultiplicity_span_natCast ell K P).emultiplicity_eq_multiplicity,
    multiplicity_span_natCast_eq ell f m n K P hell hf hm hn]

theorem zeta_sub_one_mem_not_mem_sq (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m)
    {z : K} (hz : IsPrimitiveRoot z ell) :
    hz.toInteger - 1 ∈ P ∧ hz.toInteger - 1 ∉ P ^ 2 := by

  have hmul : multiplicity P (Ideal.span {(ell : 𝓞 K)}) = ell - 1 :=
    multiplicity_span_natCast_eq ell f m n K P hell hf hm hn
  have hfin : FiniteMultiplicity P (Ideal.span {(ell : 𝓞 K)}) :=
    finiteMultiplicity_span_natCast ell K P
  have hellP : (ell : 𝓞 K) ∈ P := natCast_mem_of_liesOver ell K P

  have hassoc : Associated ((hz.toInteger - 1) ^ (ell - 1)) (ell : 𝓞 K) :=
    IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime ell hz
  refine ⟨?_, ?_⟩
  ·
    have hpow : (hz.toInteger - 1) ^ (ell - 1) ∈ P := by
      obtain ⟨c, hc⟩ := hassoc.symm.dvd
      rw [hc]
      exact Ideal.mul_mem_right _ _ hellP
    exact (‹P.IsPrime›).mem_of_pow_mem _ hpow
  · intro hmem

    have h1 : (hz.toInteger - 1) ^ (ell - 1) ∈ P ^ (2 * (ell - 1)) := by
      rw [pow_mul]
      exact Ideal.pow_mem_pow hmem _
    have h2 : (ell : 𝓞 K) ∈ P ^ (2 * (ell - 1)) := by
      obtain ⟨c, hc⟩ := hassoc.dvd
      rw [hc]
      exact Ideal.mul_mem_right _ _ h1
    have h3 : (ell : 𝓞 K) ∈ P ^ ell :=
      Ideal.pow_le_pow_right (by omega) h2
    have h4 : P ^ ell ∣ Ideal.span {(ell : 𝓞 K)} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact h3
    exact (hfin.multiplicity_lt_iff_not_dvd.mp (by omega)) h4

end Catalan.Stickelberger
end


-- Catalan.Stickelberger.Transfer
section
noncomputable section
namespace Catalan.Stickelberger

open Ideal UniqueFactorizationMonoid IsCyclotomicExtension

abbrev cycloSub (p : ℕ) (L : Type*) [Field L] [Algebra ℚ L] :=
  Algebra.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}

theorem isCyclotomicExtension_tower (N p : ℕ) [NeZero p] (hN : N ≠ 0) (hdvd : p ∣ N)
    (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {N} ℚ L] :
    IsCyclotomicExtension {p} ℚ (cycloSub p L) ∧
      IsCyclotomicExtension {N} (cycloSub p L) L := by
  have hbig : IsCyclotomicExtension ({N} ∪ {p}) ℚ L :=
    of_union_of_dvd (n := p) ℚ L ⟨N, rfl, hN, hdvd⟩
  have hbig' : IsCyclotomicExtension (({p} : Set ℕ) ∪ {N}) ℚ L := by
    rwa [Set.union_comm]
  refine ⟨union_left ({p} : Set ℕ) (({p} : Set ℕ) ∪ {N}) ℚ L Set.subset_union_left, ?_⟩
  exact union_right ({p} : Set ℕ) ({N} : Set ℕ) ℚ L

theorem ramTransfer_map_le {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (q : Ideal A) (P : Ideal B) [P.LiesOver q] :
    Ideal.map (algebraMap A B) q ≤ P :=
  Ideal.map_le_of_le_comap (P.over_def q).le

theorem ramTransfer_emultiplicity_map_self {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] (q : Ideal A) (P : Ideal B)
    [P.IsPrime] [P.LiesOver q] (hmap : Ideal.map (algebraMap A B) q ≠ ⊥) :
    emultiplicity P (Ideal.map (algebraMap A B) q) = (P.ramificationIdx A : ℕ∞) := by
  have hP0 : P ≠ ⊥ := fun h => hmap (le_bot_iff.mp (h ▸ ramTransfer_map_le q P))
  have hmap0 : Ideal.map (algebraMap A B) q ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hmap
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count q P hmap,
    emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hP0 inferInstance).irreducible hmap0, normalize_eq]

theorem ramTransfer_emultiplicity_map_eq_zero {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] (q : Ideal A) (P : Ideal B)
    [hq : q.IsMaximal] [P.IsPrime] [P.LiesOver q] {q' : Ideal A} (hq' : q'.IsPrime)
    (hq'0 : q' ≠ ⊥) (hne : q' ≠ q) :
    emultiplicity P (Ideal.map (algebraMap A B) q') = 0 := by
  rw [emultiplicity_eq_zero]
  intro hdvd
  have hle : Ideal.map (algebraMap A B) q' ≤ P := Ideal.dvd_iff_le.mp hdvd
  have hsub : q' ≤ q := by
    rw [P.over_def q]
    intro x hx
    rw [Ideal.mem_under]
    exact hle (Ideal.mem_map_of_mem _ hx)
  exact hne ((hq'.isMaximal hq'0).eq_of_le hq.ne_top hsub)

theorem emultiplicity_map_eq_ramificationIdx_mul
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (q : Ideal A) (P : Ideal B) [q.IsMaximal] [P.IsMaximal] [P.LiesOver q]
    (hmap : Ideal.map (algebraMap A B) q ≠ ⊥)
    (I : Ideal A) (hI : I ≠ ⊥) :
    emultiplicity P (Ideal.map (algebraMap A B) I)
      = (P.ramificationIdx A : ℕ∞) * emultiplicity q I := by
  classical
  have hq0 : q ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hmap
    exact hmap rfl
  have hP0 : P ≠ ⊥ := fun h => hmap (le_bot_iff.mp (h ▸ ramTransfer_map_le q P))
  have hqprime : Prime q := Ideal.prime_of_isPrime hq0 inferInstance
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 inferInstance
  have hram : emultiplicity P (Ideal.map (algebraMap A B) q) = (P.ramificationIdx A : ℕ∞) :=
    ramTransfer_emultiplicity_map_self q P hmap

  have hprime_case : ∀ p : Ideal A, Prime p →
      emultiplicity P (Ideal.map (algebraMap A B) p)
        = (P.ramificationIdx A : ℕ∞) * emultiplicity q p := by
    intro p hp
    by_cases hpq : p = q
    · subst hpq
      have h1 : emultiplicity p p = 1 := by
        simpa using emultiplicity_pow_self_of_prime hp 1
      rw [hram, h1, mul_one]
    · have hp0 : p ≠ ⊥ := by simpa only [Ideal.zero_eq_bot] using hp.ne_zero
      rw [ramTransfer_emultiplicity_map_eq_zero q P (Ideal.isPrime_of_prime hp) hp0 hpq,
        emultiplicity_eq_zero_of_ne inferInstance (Ideal.isPrime_of_prime hp) hp0
          (Ne.symm hpq), mul_zero]

  have key : ∀ J : Ideal A, J ≠ 0 →
      emultiplicity P (Ideal.map (algebraMap A B) J)
        = (P.ramificationIdx A : ℕ∞) * emultiplicity q J := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => absurd rfl h
    | h₂ x hx =>
        intro _
        rw [Ideal.isUnit_iff] at hx
        subst hx
        rw [Ideal.map_top]
        simp only [← Ideal.one_eq_top, emultiplicity_of_one_right hPprime.not_isUnit,
          emultiplicity_of_one_right hqprime.not_isUnit, mul_zero]
    | h₃ a p ha hp ih =>
        intro _
        rw [Ideal.map_mul, emultiplicity_mul hPprime, emultiplicity_mul hqprime, mul_add,
          ih ha, hprime_case p hp]
  exact key I (by simpa only [Ideal.zero_eq_bot] using hI)

open NumberField in

theorem ramificationIdx_tower_eq (ell p f m N : ℕ) [Fact ell.Prime] [Fact p.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    [Algebra (𝓞 K) (𝓞 L)] [IsScalarTower ℤ (𝓞 K) (𝓞 L)] [Module.Flat (𝓞 K) (𝓞 L)]
    (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver (Ideal.span {(ell : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(ell : ℤ)})] [P.LiesOver q]
    (hell : 2 < ell) (hne : ell ≠ p) (hf : 0 < f)
    (hm : m = ell ^ f - 1) (hN : N = ell * m) :
    P.ramificationIdx (𝓞 K) = ell - 1 := by
  have hEllNotDvdP : ¬ell ∣ p := by
    intro hdiv
    apply hne
    exact (Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime ell)
      (Fact.out : Nat.Prime p)).mp hdiv
  have hmNotDvd : ¬ell ∣ m := not_dvd_of_eq_pow_sub_one hell hf hm
  have hPZ : P.ramificationIdx ℤ = ell - 1 := by
    have h := IsCyclotomicExtension.Rat.ramificationIdx_eq (p := ell) (k := 0) (m := m)
      N L P (by rw [hN, pow_one]) hmNotDvd
    simpa using h
  have hqZ : q.ramificationIdx ℤ = 1 := by
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ell K q hEllNotDvdP
  have htower : P.ramificationIdx ℤ =
      q.ramificationIdx ℤ * P.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower q P
  rw [hPZ, hqZ] at htower
  simpa using htower.symm

theorem isCyclotomicExtension_intermediateField (N p : ℕ) [NeZero p] (hN : N ≠ 0) (hdvd : p ∣ N)
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L] :
    IsCyclotomicExtension {p} ℚ
      (IntermediateField.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}) := by
  have hcyclo :
      IsCyclotomicExtension {p} ℚ
        (Algebra.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}) :=
    (isCyclotomicExtension_tower N p hN hdvd L).1
  have hadjoin :
      (IntermediateField.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1}).toSubalgebra =
        Algebra.adjoin ℚ {b : L | ∃ a ∈ ({p} : Set ℕ), a ≠ 0 ∧ b ^ a = 1} :=
    IntermediateField.adjoin_toSubalgebra _
  exact IsCyclotomicExtension.equiv ({p} : Set ℕ) ℚ _ (h := hcyclo)
    (Subalgebra.equivOfEq _ _ hadjoin.symm)

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Identify
section
noncomputable section
namespace Catalan.Stickelberger

theorem ringHom_apply_eq_pow_of_pow_eq_one {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [NeZero p] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    (σ : A →+* A) {b : ℕ} (hσζ : σ ζ = ζ ^ b)
    {x : A} (hx : x ^ p = 1) : σ x = x ^ b := by
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [← hi, map_pow, hσζ, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem ringHomComp_eq_pow_of_pow_eq_one
    {F A : Type*} [Field F] [Fintype F] [CommRing A] [IsDomain A]
    {p : ℕ} [NeZero p] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    (χ : MulChar F A) (hχp : ∀ u : Fˣ, (χ (u : F)) ^ p = 1)
    (σ : A →+* A) {b : ℕ} (hσζ : σ ζ = ζ ^ b) :
    χ.ringHomComp σ = χ ^ b := by
  ext u
  rw [MulChar.ringHomComp_apply, MulChar.pow_apply_coe]
  exact ringHom_apply_eq_pow_of_pow_eq_one hζ σ hσζ (hχp u)

theorem enat_eq_natCast_of_natCast_mul_eq {e k : ℕ} (he : e ≠ 0) {x : ℕ∞}
    (h : (e : ℕ∞) * x = ((e * k : ℕ) : ℕ∞)) : x = (k : ℕ∞) := by
  induction x using ENat.recTopCoe with
  | top =>
      rw [ENat.mul_top (by exact_mod_cast he)] at h
      exact absurd h.symm (ENat.natCast_ne_top (e * k))
  | coe n =>
      rw [← Nat.cast_mul] at h
      have hnat : e * n = e * k := by exact_mod_cast h
      rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) hnat]

theorem emultiplicity_eq_orbit_sum
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] (q : Ideal A) (P : Ideal B) [q.IsMaximal] [P.IsMaximal] [P.LiesOver q]
    (hmap : Ideal.map (algebraMap A B) q ≠ ⊥)
    (ell p f d b : ℕ) (hell : 1 < ell) (hp : 1 < p) (hf : 0 < f)
    (hdm : d * p = ell ^ f - 1) (hb : b < p)
    (hram : P.ramificationIdx A = ell - 1)
    (γ : A) (hγ : Ideal.span {γ} ≠ ⊥)
    (hup : emultiplicity P (Ideal.map (algebraMap A B) (Ideal.span {γ}))
        = ((p * (ell.digits (d * b)).sum : ℕ) : ℕ∞)) :
    emultiplicity q (Ideal.span {γ})
      = ((∑ i ∈ Finset.range f, (b * ell ^ i) % p : ℕ) : ℕ∞) := by

  have hscale := emultiplicity_map_eq_ramificationIdx_mul q P hmap (Ideal.span {γ}) hγ
  rw [hup, hram] at hscale

  have hdigit := mul_digitSum_eq_mul_sum_mod ell f p d b hell hf hp hdm hb
  rw [hdigit] at hscale

  exact enat_eq_natCast_of_natCast_mul_eq (by omega) hscale.symm

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.CyclotomicLift
section
noncomputable section
namespace Catalan

lemma cyclotomic_tower_mul (p ell : ℕ) [NeZero p] [NeZero ell]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hcop : p.Coprime ell) :
    IsCyclotomicExtension {p * ell} ℚ (CyclotomicField ell K) := by
  let E := CyclotomicField ell K
  let : IsCyclotomicExtension ({p} ∪ {ell}) ℚ E :=
    IsCyclotomicExtension.trans {p} {ell} ℚ K E (algebraMap K E).injective
  apply (IsCyclotomicExtension.iff_singleton (p * ell) ℚ E).mpr
  constructor
  · have hp := (IsCyclotomicExtension.zeta_spec p ℚ K).map_of_injective
      (algebraMap K E).injective
    have he := IsCyclotomicExtension.zeta_spec ell K E
    exact ⟨_, by simpa only [hcop.lcm_eq_mul] using
      hp.pow_mul_pow_lcm he (NeZero.ne _) (NeZero.ne _)⟩
  · intro x
    have hx := IsCyclotomicExtension.adjoin_roots (S := ({p} ∪ {ell})) (A := ℚ) x
    apply Algebra.adjoin_mono _ hx
    intro z hz
    rcases hz with ⟨n, hn, hn0, hz⟩
    simp only [Set.mem_union, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · simp only [Set.mem_ofPred_eq, pow_mul, hz, one_pow]
    · change z ^ (_ * _) = 1
      rw [mul_comm, pow_mul, hz, one_pow]

lemma exists_cyclotomic_lift (p ell : ℕ) [hp : Fact p.Prime] [NeZero ell]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hcop : p.Coprime ell) (a : (ZMod p)ˣ) :
    ∃ s : CyclotomicField ell K ≃+* CyclotomicField ell K,
      s (IsCyclotomicExtension.zeta ell K (CyclotomicField ell K)) =
        IsCyclotomicExtension.zeta ell K (CyclotomicField ell K) ∧
      ∀ x : K, s (algebraMap K (CyclotomicField ell K) x) =
        algebraMap K (CyclotomicField ell K) (σ p K a x) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let E := CyclotomicField ell K
  let : NumberField E := IsCyclotomicExtension.numberField {ell} K E
  let : IsCyclotomicExtension {p * ell} ℚ E := cyclotomic_tower_mul p ell K hcop
  let b := Nat.chineseRemainder hcop (a : ZMod p).val 1
  have hbp : b.val.Coprime p := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.1,
      ZMod.coprime_mod_iff_coprime]
    exact ZMod.val_coe_unit_coprime a
  have hbe : b.val.Coprime ell := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.2,
      ZMod.coprime_mod_iff_coprime]
    exact Nat.coprime_one_left ell
  let u : (ZMod (p * ell))ˣ := ZMod.unitOfCoprime b.val (hbp.mul_right hbe)
  let s := (IsCyclotomicExtension.Rat.galEquivZMod (p * ell) E).symm u
  have hs (x : E) (hx : x ^ (p * ell) = 1) : s x = x ^ b.val := by
    have hs := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      (p * ell) E s hx
    simp only [s, MulEquiv.apply_symm_apply, u, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast] at hs
    exact hs.trans (pow_eq_pow_mod b.val hx).symm
  have hroot := IsCyclotomicExtension.zeta_spec ell K E
  refine ⟨s.toRingEquiv, ?_, ?_⟩
  · change s _ = _
    rw [hs _ (by rw [mul_comm, pow_mul, hroot.pow_eq_one, one_pow]),
      pow_eq_pow_mod b.val hroot.pow_eq_one, b.prop.2,
      ← pow_eq_pow_mod 1 hroot.pow_eq_one, pow_one]
  · have heq : s.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K E) =
        (IsScalarTower.toAlgHom ℚ K E).comp (σ p K a).toAlgHom := by
      apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
      simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, IsScalarTower.toAlgHom_apply, σ_apply_ζ, map_pow]
      have hm : (algebraMap K E (ζ p K)) ^ p = 1 := by
        rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
      rw [hs _ (by rw [pow_mul, hm, one_pow]),
        pow_eq_pow_mod b.val hm, b.prop.1, ← pow_eq_pow_mod _ hm]
    intro x
    exact DFunLike.congr_fun heq x

lemma exists_cyclotomic_lift_of_ne (p ell : ℕ) [hp : Fact p.Prime]
    [he : Fact ell.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (hne : p ≠ ell) (a : (ZMod p)ˣ) :
    ∃ s : CyclotomicField ell K ≃+* CyclotomicField ell K,
      s (IsCyclotomicExtension.zeta ell K (CyclotomicField ell K)) =
        IsCyclotomicExtension.zeta ell K (CyclotomicField ell K) ∧
      ∀ x : K, s (algebraMap K (CyclotomicField ell K) x) =
        algebraMap K (CyclotomicField ell K) (σ p K a x) := by
  let : NeZero ell := ⟨he.out.ne_zero⟩
  exact exists_cyclotomic_lift p ell K ((Nat.coprime_primes hp.out he.out).mpr hne) a

theorem exists_cyclotomicTraceGaussSum_quotient_power
    (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod (ringChar F)) F]
    (hne : p ≠ ringChar F) (χ : MulChar F K) (hχ : χ ^ p = 1)
    (a : (ZMod p)ˣ) (Γ : K)
    (hΓ : cyclotomicTraceGaussSum χ ^ p =
      algebraMap K (CyclotomicField (ringChar F) K) Γ) :
    ∃ δ : Kˣ, (δ : K) ^ p = Γ ^ (a : ZMod p).val / σ p K a Γ := by
  let E := CyclotomicField (ringChar F) K
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let : IsGalois K E := IsCyclotomicExtension.isGalois {ringChar F} K E
  let : FiniteDimensional K E := IsCyclotomicExtension.finite_of_singleton (ringChar F) K E
  obtain ⟨s, hsζ, hslift⟩ := exists_cyclotomic_lift_of_ne p (ringChar F) K hne a
  obtain ⟨δ, _, hδ⟩ := exists_traceGaussSum_quotient_power χ hχ (ζ_spec p K)
    (IsCyclotomicExtension.zeta_spec (ringChar F) K E) (σ p K a).toRingEquiv s
    (a : ZMod p).val (σ_apply_ζ p K a) hsζ hslift Γ hΓ
  exact ⟨δ, hδ⟩

end Catalan
end
end


-- Catalan.Stickelberger.TowerLift
section
noncomputable section
namespace Catalan

 theorem exists_cyclotomic_tower_lift
    (p ell m N : ℕ) [Fact p.Prime] [NeZero ell] [NeZero m]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    (hN : N = ell * m) (hcop : ell.Coprime m) (hpm : p ∣ m)
    {z : L} (hz : IsPrimitiveRoot z ell) (a : (ZMod p)ˣ) :
    ∃ s : L ≃+* L, s z = z ∧
      ∀ x : K, s (algebraMap K L x) = algebraMap K L (σ p K a x) := by
  subst N
  have instLocal1 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨c, hc⟩ := ZMod.unitsMap_surjective hpm a
  have hcp : (c : ZMod m).val % p = (a : ZMod p).val := by
    have hc' := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hc
    rw [ZMod.unitsMap_val] at hc'
    simpa only [ZMod.cast_eq_val, ZMod.val_natCast] using congrArg ZMod.val hc'
  let b := Nat.chineseRemainder hcop 1 (c : ZMod m).val
  have hbe : b.val.Coprime ell := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.1,
      ZMod.coprime_mod_iff_coprime]
    exact Nat.coprime_one_left ell
  have hbm : b.val.Coprime m := by
    rw [← ZMod.coprime_mod_iff_coprime, b.prop.2,
      ZMod.coprime_mod_iff_coprime]
    exact ZMod.val_coe_unit_coprime c
  have hbp : b.val % p = (a : ZMod p).val := by
    calc
      b.val % p = (b.val % m) % p := (Nat.mod_mod_of_dvd b.val hpm).symm
      _ = ((c : ZMod m).val % m) % p := congrArg (· % p) b.prop.2
      _ = (c : ZMod m).val % p := Nat.mod_mod_of_dvd _ hpm
      _ = (a : ZMod p).val := hcp
  let u : (ZMod (ell * m))ˣ := ZMod.unitOfCoprime b.val (hbe.mul_right hbm)
  let s := (IsCyclotomicExtension.Rat.galEquivZMod (ell * m) L).symm u
  have hs (x : L) (hx : x ^ (ell * m) = 1) : s x = x ^ b.val := by
    have hs := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      (ell * m) L s hx
    simp only [s, MulEquiv.apply_symm_apply, u, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast] at hs
    exact hs.trans (pow_eq_pow_mod b.val hx).symm
  refine ⟨s.toRingEquiv, ?_, ?_⟩
  · change s z = z
    rw [hs _ (by rw [pow_mul, hz.pow_eq_one, one_pow]),
      pow_eq_pow_mod b.val hz.pow_eq_one, b.prop.1,
      ← pow_eq_pow_mod 1 hz.pow_eq_one, pow_one]
  · have heq : s.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K L) =
        (IsScalarTower.toAlgHom ℚ K L).comp (σ p K a).toAlgHom := by
      apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
      simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, IsScalarTower.toAlgHom_apply, σ_apply_ζ, map_pow]
      have hm : (algebraMap K L (ζ p K)) ^ p = 1 := by
        rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
      have hroot : (algebraMap K L (ζ p K)) ^ (ell * m) = 1 := by
        obtain ⟨k, hk⟩ := hpm
        rw [hk, ← mul_assoc, mul_comm ell p, mul_assoc, pow_mul, hm, one_pow]
      rw [hs _ hroot, pow_eq_pow_mod b.val hm, hbp]
    intro x
    exact DFunLike.congr_fun heq x

end Catalan
end
end


-- Catalan.Stickelberger.DigitValuation
section
namespace Catalan.Stickelberger

theorem digitSum_div (b n : ℕ) (hb : 1 < b) :
    (b.digits n).sum = n % b + (b.digits (n / b)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_eq_cons_digits_div hb hn, List.sum_cons]

theorem digitSum_complement (b f n : ℕ) (hb : 1 < b) (hn : n < b ^ f) :
    (b.digits n).sum + (b.digits (b ^ f - 1 - n)).sum = f * (b - 1) := by
  induction f generalizing n with
  | zero =>
      have : n = 0 := by simpa using hn
      simp [this]
  | succ f ih =>
      have hb0 : 0 < b := by omega
      have hpow : 0 < b ^ f := Nat.pow_pos hb0
      have hr : n % b < b := Nat.mod_lt n hb0
      have hq : n / b < b ^ f := by
        apply (Nat.div_lt_iff_lt_mul hb0).mpr
        simpa [Nat.pow_succ] using hn
      have hdecomp := Nat.mod_add_div n b
      have hc : b ^ (f + 1) - 1 - n =
          (b - 1 - n % b) + b * (b ^ f - 1 - n / b) := by
        rw [Nat.pow_succ]
        have hq' : n / b ≤ b ^ f - 1 := by omega
        have hr' : n % b ≤ b - 1 := by omega
        have hA := Nat.sub_add_cancel hq'
        have hB := Nat.sub_add_cancel hr'
        have hC := Nat.sub_add_cancel (show 1 ≤ b ^ f by omega)
        have hD := Nat.sub_add_cancel (show 1 ≤ b by omega)
        have hE := Nat.sub_add_cancel (show 1 ≤ b ^ f * b by nlinarith)
        have hF := Nat.sub_add_cancel (show n ≤ b ^ f * b - 1 by
          rw [Nat.pow_succ] at hn
          omega)
        nlinarith
      have hsmall : b - 1 - n % b < b := by omega
      rw [digitSum_div b n hb, digitSum_div b (b ^ (f + 1) - 1 - n) hb, hc]
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall,
        Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hsmall, zero_add]
      have hi := ih (n / b) hq
      rw [Nat.succ_mul]
      omega

theorem valuation_le_digitSum (v : ℕ → ℕ) (b : ℕ)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a) (n : ℕ) :
    v n ≤ (b.digits n).sum := by
  have hlinear : ∀ a, v a ≤ a := by
    intro a
    induction a with
    | zero => omega
    | succ a ih =>
        have := hadd a 1
        omega
  have hlist : ∀ ds : List ℕ, v (Nat.ofDigits b ds) ≤ ds.sum := by
    intro ds
    induction ds with
    | nil => simpa using hzero.le
    | cons d ds ih =>
        rw [Nat.ofDigits_cons, List.sum_cons]
        exact (hadd _ _).trans (Nat.add_le_add (hlinear d) (by simpa [hfrob] using ih))
  simpa only [Nat.ofDigits_digits] using hlist (b.digits n)

theorem valuation_eq_digitSum (v : ℕ → ℕ) (b f : ℕ) (hb : 1 < b)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a)
    (hpair : ∀ a, 0 < a → a < b ^ f - 1 →
      v a + v (b ^ f - 1 - a) = f * (b - 1))
    (n : ℕ) (hn : n < b ^ f - 1) :
    v n = (b.digits n).sum := by
  by_cases hn0 : n = 0
  · simp [hn0, hzero]
  · have h1 := valuation_le_digitSum v b hzero hone hadd hfrob n
    have h2 := valuation_le_digitSum v b hzero hone hadd hfrob (b ^ f - 1 - n)
    have h3 := digitSum_complement b f n hb (by omega)
    have h4 := hpair n (by omega) hn
    omega

theorem enatValuation_le_digitSum (v : ℕ → ℕ∞) (b : ℕ)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a) (n : ℕ) :
    v n ≤ ((b.digits n).sum : ℕ) := by
  have hlinear : ∀ a, v a ≤ (a : ℕ∞) := by
    intro a
    induction a with
    | zero => simpa using hzero.le
    | succ a ih =>
        exact (hadd a 1).trans (by simpa using add_le_add ih hone)
  have hlist : ∀ ds : List ℕ, v (Nat.ofDigits b ds) ≤ (ds.sum : ℕ∞) := by
    intro ds
    induction ds with
    | nil => simpa using hzero.le
    | cons d ds ih =>
        rw [Nat.ofDigits_cons, List.sum_cons, Nat.cast_add]
        exact (hadd _ _).trans (add_le_add (hlinear d) (by simpa [hfrob] using ih))
  simpa only [Nat.ofDigits_digits] using hlist (b.digits n)

theorem enatValuation_eq_digitSum (v : ℕ → ℕ∞) (b f : ℕ) (hb : 1 < b)
    (hzero : v 0 = 0) (hone : v 1 ≤ 1)
    (hadd : ∀ a c, v (a + c) ≤ v a + v c)
    (hfrob : ∀ a, v (b * a) = v a)
    (hpair : ∀ a, 0 < a → a < b ^ f - 1 →
      v a + v (b ^ f - 1 - a) = (f * (b - 1) : ℕ))
    (n : ℕ) (hn : n < b ^ f - 1) :
    v n = ((b.digits n).sum : ℕ) := by
  have hfinite : ∀ a, v a ≠ ⊤ := fun a ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (enatValuation_le_digitSum v b hzero hone hadd hfrob a)
  have hz : (v 0).toNat = 0 := by simp [hzero]
  have ho : (v 1).toNat ≤ 1 := ENat.toNat_le_of_le_natCast (by simpa using hone)
  have ha : ∀ a c, (v (a + c)).toNat ≤ (v a).toNat + (v c).toNat := by
    intro a c
    have h := ENat.toNat_le_toNat (hadd a c) (by simp [hfinite a, hfinite c])
    simpa only [ENat.toNat_add (hfinite a) (hfinite c)] using h
  have hf : ∀ a, (v (b * a)).toNat = (v a).toNat := fun a ↦ congrArg ENat.toNat (hfrob a)
  have hp : ∀ a, 0 < a → a < b ^ f - 1 →
      (v a).toNat + (v (b ^ f - 1 - a)).toNat = f * (b - 1) := by
    intro a ha hlt
    have h := congrArg ENat.toNat (hpair a ha hlt)
    simpa only [ENat.toNat_add (hfinite a) (hfinite _), ENat.toNat_natCast] using h
  have he := valuation_eq_digitSum (fun a ↦ (v a).toNat) b f hb hz ho ha hf hp n hn
  calc
    v n = ((v n).toNat : ℕ∞) := (ENat.natCast_toNat (hfinite n)).symm
    _ = ((b.digits n).sum : ℕ) := congrArg (fun a : ℕ ↦ (a : ℕ∞)) he

end Catalan.Stickelberger
end


-- Catalan.Stickelberger.LocalArith
section
namespace Catalan.Stickelberger

theorem orderOf_natCast_pow_sub_one (ell f : ℕ) (hell : 1 < ell) (hf : 0 < f) :
    orderOf ((ell : ZMod (ell ^ f - 1))) = f := by
  let m := ell ^ f - 1
  have hpow : ((ell : ZMod m) ^ f) = 1 := by
    calc
      ((ell : ZMod m) ^ f) = ((ell ^ f : ℕ) : ZMod m) := by
        rw [Nat.cast_pow]
      _ = (((ell ^ f - 1) + 1 : ℕ) : ZMod m) := by
        congr 1
        exact (Nat.sub_add_cancel (Nat.one_le_pow f ell (Nat.zero_lt_of_lt hell))).symm
      _ = 1 := by
        rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [show ell ^ f - 1 = m from rfl]
  refine (orderOf_eq_iff hf).2 ⟨hpow, ?_⟩
  intro j hj hjpos
  by_cases hfone : f = 1
  · omega
  have hf2 : 2 ≤ f := by omega
  have hpredpos : 0 < f - 1 := by omega
  have hAgt : 1 < ell ^ (f - 1) := Nat.one_lt_pow (by omega) hell
  have hAlt : ell ^ (f - 1) + 1 < ell ^ f := by
    calc
      ell ^ (f - 1) + 1 < ell ^ (f - 1) + ell ^ (f - 1) := by omega
      _ = ell ^ (f - 1) * 2 := by rw [Nat.mul_two]
      _ ≤ ell ^ (f - 1) * ell := by
        exact Nat.mul_le_mul_left _ (by omega)
      _ = ell ^ f := by
        rw [← Nat.pow_succ]
        congr 1
        omega
  have hjpred : j ≤ f - 1 := Nat.le_pred_of_lt hj
  have hAjle : ell ^ j ≤ ell ^ (f - 1) :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hell) hjpred
  have hAjlt : ell ^ j + 1 < ell ^ f :=
    (Nat.add_le_add_right hAjle 1).trans_lt hAlt
  have hjlt : ell ^ j < m := by
    dsimp [m]
    exact Nat.lt_sub_iff_add_lt.mpr hAjlt
  have hmgt : 1 < m := by
    dsimp [m]
    apply Nat.lt_sub_iff_add_lt.mpr
    have : 2 < ell ^ f := by omega
    omega
  have : Fact (1 < m) := ⟨hmgt⟩
  intro hpowj
  have hpowj' : ((ell ^ j : ℕ) : ZMod m) = 1 := by
    simpa only [Nat.cast_pow] using hpowj
  have hval := congrArg ZMod.val hpowj'
  rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_one] at hval
  exact (Nat.ne_of_gt (Nat.one_lt_pow (Nat.ne_of_gt hjpos) hell)) hval

theorem card_residue_of_cyclotomic (ell f m n : ℕ) [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [IsCyclotomicExtension {n} ℚ K]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    Nat.card (NumberField.RingOfIntegers K ⧸ P) = ell ^ f := by
  have hdivpow : ell ∣ ell ^ f := by
    exact dvd_pow_self ell (Nat.ne_of_gt hf)
  have hnotdvd : ¬ ell ∣ m := by
    intro h
    rw [hm] at h
    have hone : ell ∣ 1 := by
      have hpowpos : 0 < ell ^ f := Nat.pow_pos (by omega)
      have hsub : ell ^ f - (ell ^ f - 1) = 1 := by omega
      simpa [hsub] using (Nat.dvd_sub hdivpow h)
    have : ell = 1 := Nat.dvd_one.mp hone
    omega
  have hn' : n = ell ^ (0 + 1) * m := by
    simpa [pow_one] using hn
  have hin : P.inertiaDeg ℤ = orderOf ((ell : ZMod m)) :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq n (m := m) (p := ell) (k := 0) K P hn' hnotdvd
  have hnorm : ell ^ P.inertiaDeg ℤ = Ideal.absNorm P :=
    Ideal.pow_inertiaDeg ell P
  have habs : ell ^ f = Ideal.absNorm P := by
    have horder : orderOf ((ell : ZMod m)) = f := by
      rw [hm]
      exact orderOf_natCast_pow_sub_one ell f (by omega) hf
    rw [hin] at hnorm
    rw [horder] at hnorm
    exact hnorm
  have hcard : Ideal.absNorm P = Nat.card (NumberField.RingOfIntegers K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact hcard.symm.trans habs.symm

end Catalan.Stickelberger
end


-- Catalan.Stickelberger.WittTower
section
noncomputable section

namespace Catalan.Stickelberger

open WittVector

section

variable (ell : ℕ) [hp : Fact ell.Prime]
variable (F : Type*) [Field F] [Fintype F] [CharP F ell]

theorem wittVector_span_eq_maximalIdeal :
    Ideal.span {(ell : WittVector ell F)} = IsLocalRing.maximalIdeal (WittVector ell F) := by
  rw [← WittVector.ker_constantCoeff]
  exact IsLocalRing.ker_eq_maximalIdeal
    (WittVector.constantCoeff : WittVector ell F →+* F) (WittVector.constantCoeff_surjective ell)

end

theorem wittVector_henselianLocalRing (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    HenselianLocalRing (WittVector ell F) := by
  have hmax := wittVector_span_eq_maximalIdeal ell F
  refine { __ := (inferInstance : IsLocalRing (WittVector ell F)), is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  obtain ⟨a, ha₁, ha₂⟩ :=
    HenselianRing.is_henselian (I := Ideal.span {(ell : WittVector ell F)}) f hf a₀
      (by rw [hmax]; exact h₁) (h₂.map _)
  exact ⟨a, ha₁, by rwa [← hmax]⟩

theorem wittVector_isDedekindDomain (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    IsDedekindDomain (WittVector ell F) :=
  inferInstance

theorem wittVector_residue_hom (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    ∃ π : WittVector ell F →+* F, Function.Surjective π ∧
      ∀ a : WittVector ell F, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal (WittVector ell F) := by
  refine ⟨WittVector.constantCoeff, WittVector.constantCoeff_surjective ell, fun a => ?_⟩
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, wittVector_span_eq_maximalIdeal ell F]

theorem wittVector_constantCoeff_eq_ghostComponent_zero (ell : ℕ) [hp : Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] (a : WittVector ell F) :
    (WittVector.constantCoeff a : F) = WittVector.ghostComponent 0 a := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_zero]

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Tower
section
noncomputable section
namespace Catalan.Stickelberger

open Polynomial

theorem exists_isPrimitiveRoot_card_sub_one (F : Type*) [Field F] [Fintype F] :
    ∃ g : F, IsPrimitiveRoot g (Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hg' : orderOf g = Fintype.card F - 1 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using hg
  refine ⟨(g : F), ?_, ?_⟩
  · have h1 : g ^ (Fintype.card F - 1) = 1 := by rw [← hg']; exact pow_orderOf_eq_one g
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
  · intro l hl
    rw [← hg']
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hl

theorem exists_primitiveRoot_of_henselian
    {A : Type*} [CommRing A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A) :
    ∃ μ : A, IsPrimitiveRoot μ (Fintype.card F - 1) ∧
      IsPrimitiveRoot (π μ) (Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := exists_isPrimitiveRoot_card_sub_one F
  obtain ⟨a₀, ha₀⟩ := hπ g
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : Fintype.card F - 1 ≠ 0 := by omega

  have hgne : g ≠ 0 := hg.ne_zero hn
  have hcast : ((Fintype.card F - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub hcard.le, Nat.cast_one, Nat.cast_card_eq_zero, zero_sub]
  set n := Fintype.card F - 1 with hndef
  set f : A[X] := X ^ n - 1 with hfdef
  have hmonic : f.Monic := by
    have : f = X ^ n - C (1 : A) := by rw [hfdef, map_one]
    rw [this]; exact monic_X_pow_sub_C 1 hn
  have heval : f.eval a₀ ∈ IsLocalRing.maximalIdeal A := by
    apply (hker _).mp
    rw [hfdef]
    simp only [eval_sub, eval_pow, eval_X, eval_one, map_sub, map_pow, map_one, ha₀]
    rw [hg.pow_eq_one, sub_self]
  have hderiv : f.derivative.eval a₀ = (n : A) * a₀ ^ (n - 1) := by
    rw [hfdef]
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
      eval_C, eval_pow, eval_X]
  have hunit : IsUnit (f.derivative.eval a₀) := by
    rw [hderiv, ← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 := (hker _).mpr hmem
    rw [map_mul, map_pow, ha₀, map_natCast, hndef, hcast] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact one_ne_zero (neg_eq_zero.mp h)
    · exact hgne (pow_eq_zero_iff'.mp h).1
  obtain ⟨μ, hroot, hclose⟩ := HenselianLocalRing.is_henselian f hmonic a₀ heval hunit
  have hμpow : μ ^ n = 1 := by
    have := hroot
    rw [IsRoot, hfdef] at this
    simp only [eval_sub, eval_pow, eval_X, eval_one] at this
    exact sub_eq_zero.mp this
  have hπμ : π μ = g := by
    have h0 := (hker _).mpr hclose
    rw [map_sub, ha₀, sub_eq_zero] at h0
    exact h0
  refine ⟨μ, ⟨hμpow, ?_⟩, ?_⟩
  · intro l hl
    apply hg.dvd_of_pow_eq_one
    rw [← hπμ, ← map_pow, hl, map_one]
  · rw [hπμ]; exact hg

theorem exists_gaussFamily_emultiplicity_one_of_henselian
    {ell : ℕ} [Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    [CharP (A ⧸ (IsLocalRing.maximalIdeal A) ^ 2) ell]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A)
    (hF : 2 < Fintype.card F)
    {ζ : A} (hζ : ζ ^ ell = 1)
    (hmem : ζ - 1 ∈ IsLocalRing.maximalIdeal A)
    (hnot : ζ - 1 ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity (IsLocalRing.maximalIdeal A)
        (Ideal.span {gaussFamily τ hζ 1}) = 1 := by
  obtain ⟨μ, hμ, hfμ⟩ := exists_primitiveRoot_of_henselian π hπ hker
  exact exists_invTeichmuller_gaussFamily_emultiplicity_one
    (IsLocalRing.maximalIdeal A) π hπ hker hF hμ hfμ hζ hmem hnot

theorem natCast_mem_sq_of_primitiveRoot {A : Type*} [CommRing A] [IsDomain A]
    (I : Ideal A) {ell : ℕ} (hell : 2 < ell) {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hmem : ζ - 1 ∈ I) : (ell : A) ∈ I ^ 2 := by
  obtain ⟨z, -, hz⟩ := hζ.self_sub_one_pow_dvd_order hell
  rw [hz]
  exact Ideal.mul_mem_left _ z (Ideal.pow_mem_pow hmem 2)

theorem exists_gaussFamily_emultiplicity_one_of_primitiveRoot
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A)
    (hF : 2 < Fintype.card F) (hell : 2 < ell)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hmem : ζ - 1 ∈ IsLocalRing.maximalIdeal A)
    (hnot : ζ - 1 ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity (IsLocalRing.maximalIdeal A)
        (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1 := by
  have hItop : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hsqtop : (IsLocalRing.maximalIdeal A) ^ 2 ≠ ⊤ := fun h =>
    hItop (top_le_iff.mp (h.ge.trans (Ideal.pow_le_self two_ne_zero)))
  have : CharP (A ⧸ (IsLocalRing.maximalIdeal A) ^ 2) ell :=
    charP_quotient_pow_of_mem _ ell hp.out 2 hsqtop
      (natCast_mem_sq_of_primitiveRoot _ hell hζ hmem)
  exact exists_gaussFamily_emultiplicity_one_of_henselian π hπ hker hF hζ.pow_eq_one hmem hnot

theorem sub_one_mem_of_pow_eq_one
    {A : Type*} [CommRing A] (I : Ideal A)
    {F : Type*} [Field F] {ell : ℕ} [Fact ell.Prime] [CharP F ell]
    (π : A →+* F) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    {ζ : A} (hζ : ζ ^ ell = 1) : ζ - 1 ∈ I := by
  apply (hker _).mp
  rw [map_sub, map_one]
  have h : (π ζ - 1) ^ ell = 0 := by
    rw [sub_pow_char, one_pow, ← map_pow, hζ, map_one, sub_self]
  exact pow_eq_zero_iff (Fact.out : ell.Prime).ne_zero |>.mp h

theorem exists_gaussFamily_emultiplicity_one_of_uniformizer
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] [HenselianLocalRing A]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (hπ : Function.Surjective π)
    (hker : ∀ a : A, π a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A)
    (hF : 2 < Fintype.card F) (hell : 2 < ell)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hnot : ζ - 1 ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity (IsLocalRing.maximalIdeal A)
        (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1 :=
  exists_gaussFamily_emultiplicity_one_of_primitiveRoot π hπ hker hF hell hζ
    (sub_one_mem_of_pow_eq_one _ π hker hζ.pow_eq_one) hnot

namespace Witt

open WittVector

theorem exists_primitiveRoot_wittVector (ell : ℕ) [Fact ell.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F ell] :
    ∃ μ : WittVector ell F, IsPrimitiveRoot μ (Fintype.card F - 1) ∧
      IsPrimitiveRoot (WittVector.constantCoeff μ) (Fintype.card F - 1) := by
  have := wittVector_henselianLocalRing ell F
  have hpi : Function.Surjective (WittVector.constantCoeff : WittVector ell F →+* F) :=
    WittVector.constantCoeff_surjective ell
  have hker : ∀ a : WittVector ell F,
      WittVector.constantCoeff a = 0 ↔ a ∈ IsLocalRing.maximalIdeal (WittVector ell F) := by
    intro a
    rw [← RingHom.mem_ker, WittVector.ker_constantCoeff,
      wittVector_span_eq_maximalIdeal ell F]
  exact exists_primitiveRoot_of_henselian _ hpi hker

end Witt

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Local
section
noncomputable section
namespace Catalan.Stickelberger

theorem exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A] (I : Ideal A) (hItop : I ≠ ⊤)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (hπ : Function.Surjective π) (hker : ∀ a : A, π a = 0 ↔ a ∈ I)
    (hF : 2 < Fintype.card F) (hell : 2 < ell)
    {μ : A} (hμ : IsPrimitiveRoot μ (Fintype.card F - 1))
    (hfμ : IsPrimitiveRoot (π μ) (Fintype.card F - 1))
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell) (hnot : ζ - 1 ∉ I ^ 2) :
    ∃ τ : MulChar F A,
      (∀ x : F, (τ x) ^ Fintype.card F = τ x) ∧
      (∀ x : F, π (τ x) = x⁻¹) ∧ τ ≠ 1 ∧
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1 := by
  have hmem : ζ - 1 ∈ I := sub_one_mem_of_pow_eq_one I π hker hζ.pow_eq_one
  have hsqtop : I ^ 2 ≠ ⊤ := fun h =>
    hItop (top_le_iff.mp (h.ge.trans (Ideal.pow_le_self two_ne_zero)))
  have : CharP (A ⧸ I ^ 2) ell :=
    charP_quotient_pow_of_mem I ell hp.out 2 hsqtop
      (natCast_mem_sq_of_primitiveRoot I hell hζ hmem)
  exact exists_invTeichmuller_gaussFamily_emultiplicity_one I π hπ hker hF hμ hfμ
    hζ.pow_eq_one hmem hnot

open NumberField in

theorem cyclotomic_route_inputs
    (ell f m n : ℕ) [hp : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    Nat.card (𝓞 K ⧸ P) = ell ^ f ∧ (ell : 𝓞 K) ∈ P ∧ ¬ ell ∣ m ∧
      ∃ μ ζ : 𝓞 K, IsPrimitiveRoot μ m ∧ IsPrimitiveRoot ζ ell ∧
        ζ - 1 ∈ P ∧ ζ - 1 ∉ P ^ 2 := by
  have h3 : 3 ≤ ell ^ f := le_trans (by omega : 3 ≤ ell) (Nat.le_self_pow hf.ne' ell)
  have hm0 : 0 < m := by rw [hm]; omega
  have hn0 : 0 < n := by rw [hn]; positivity
  have : NeZero n := ⟨hn0.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero ell := ⟨hp.out.ne_zero⟩

  have hζn := IsCyclotomicExtension.zeta_spec n ℚ K
  have hμ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta n ℚ K) ^ ell) m := hζn.pow hn0 hn
  have hζ : IsPrimitiveRoot ((IsCyclotomicExtension.zeta n ℚ K) ^ m) ell :=
    hζn.pow hn0 (by rw [hn]; ring)
  obtain ⟨huni, hnot⟩ := zeta_sub_one_mem_not_mem_sq ell f m n K P hell hf hm hn hζ
  exact ⟨card_residue_of_cyclotomic ell f m n K P hell hf hm hn,
    natCast_mem_of_liesOver ell K P, not_dvd_of_eq_pow_sub_one hell hf hm,
    hμ.toInteger, hζ.toInteger, hμ.toInteger_isPrimitiveRoot,
    hζ.toInteger_isPrimitiveRoot, huni, hnot⟩

section Compose
open NumberField
noncomputable local instance localQuotientFieldLocal (R : Type*) [CommRing R] (J : Ideal R) [J.IsMaximal] :
    Field (R ⧸ J) := Ideal.Quotient.field J

noncomputable local instance localFiniteTypeLocal (T : Type*) [Finite T] : Fintype T := Fintype.ofFinite T

theorem exists_cyclotomic_gaussFamily_emultiplicity_one
    (ell f m n : ℕ) [hp : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [Algebra (ZMod ell) (𝓞 K ⧸ P)]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    ∃ (ζ : 𝓞 K) (hζ : ζ ^ ell = 1) (τ : MulChar (𝓞 K ⧸ P) (𝓞 K)),
      (∀ x : 𝓞 K ⧸ P, Ideal.Quotient.mk P (τ x) = x⁻¹) ∧
      emultiplicity P (Ideal.span {gaussFamily τ hζ 1}) = 1 := by
  obtain ⟨hcard, hmemP, hdvd, μ, ζ, hμ, hζ, huni, hnot⟩ :=
    cyclotomic_route_inputs ell f m n K P hell hf hm hn
  have : CharP (𝓞 K ⧸ P) ell :=
    charP_quotient_of_mem P ell hp.out (Ideal.IsPrime.ne_top inferInstance) hmemP
  have hcard' : Fintype.card (𝓞 K ⧸ P) = ell ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hsub : Fintype.card (𝓞 K ⧸ P) - 1 = m := by rw [hcard', hm]
  have hF : 2 < Fintype.card (𝓞 K ⧸ P) := by
    rw [hcard']
    exact lt_of_lt_of_le (by omega) (le_trans (by omega : 3 ≤ ell) (Nat.le_self_pow hf.ne' ell))
  have hker : ∀ a : 𝓞 K, Ideal.Quotient.mk P a = 0 ↔ a ∈ P := fun a =>
    Ideal.Quotient.eq_zero_iff_mem
  have hfμ : IsPrimitiveRoot (Ideal.Quotient.mk P μ) m := by
    have : NeZero m := ⟨by rw [hm]; have := Nat.le_self_pow hf.ne' ell; omega⟩
    exact isPrimitiveRoot_quotient_of_not_dvd P m ell hp.out hmemP hdvd hμ
  obtain ⟨τ, -, hred, -, hval⟩ :=
    exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal P
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective hker hF hell (hsub ▸ hμ) (hsub ▸ hfμ) hζ hnot
  exact ⟨ζ, hζ.pow_eq_one, τ, hred, hval⟩

end Compose

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.GaussIdentities
section
noncomputable section
open scoped BigOperators

namespace Catalan.Stickelberger

private lemma integralTraceAddChar_primitive {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    ((AddChar.zmodChar ell hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom).IsPrimitive := by
  letI : CharP F ell := (Algebra.charP_iff (ZMod ell) F ell).mp inferInstance
  have hchar : ringChar F = ell := ringChar.eq F ell
  subst ell
  apply AddChar.IsPrimitive.of_ne_one
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  apply AddChar.ne_one_iff.mpr
  refine ⟨a, fun hf => ha ?_⟩
  exact (AddChar.zmodChar_primitive_of_primitive_root (ringChar F) hζ).zmod_char_eq_one_iff
    (ringChar F) (Algebra.trace (ZMod (ringChar F)) F a) |>.mp hf

lemma integralTraceGaussSum_trace_frobenius {ell : ℕ} [Fact ell.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (x : F) :
    Algebra.trace (ZMod ell) F (x ^ ell) = Algebra.trace (ZMod ell) F x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    (Algebra.trace_eq_of_algEquiv
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod ell) F) x)

lemma integralTraceGaussSum_pow_bijective {ell : ℕ} [Fact ell.Prime]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell] :
    Function.Bijective (fun x : F => x ^ ell) := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod ell) F).bijective

theorem integralTraceGaussSum_one {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    integralTraceGaussSum (1 : MulChar F A) hζ.pow_eq_one = -1 := by
  let ψ : AddChar F A :=
    (AddChar.zmodChar ell hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom
  have hp : ψ.IsPrimitive := integralTraceAddChar_primitive hζ
  have hψ : ψ ≠ 1 := by
    simpa only [AddChar.mulShift_one] using hp one_ne_zero
  change gaussSum (1 : MulChar F A) ψ = -1
  exact gaussSum_one_left hψ

theorem integralTraceGaussSum_pow_char {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    [CommRing A] (χ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) :
    integralTraceGaussSum (χ ^ ell) hζ = integralTraceGaussSum χ hζ := by
  classical
  let ψ : AddChar F A :=
    (AddChar.zmodChar ell hζ).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom
  have hχpow (x : F) : (χ ^ ell) x = χ (x ^ ell) := by
    rw [χ.pow_apply' (Fact.out : ell.Prime).ne_zero, ← map_pow]
  have hψpow (x : F) : ψ (x ^ ell) = ψ x := by
    change ζ ^ (Algebra.trace (ZMod ell) F (x ^ ell)).val =
      ζ ^ (Algebra.trace (ZMod ell) F x).val
    rw [integralTraceGaussSum_trace_frobenius]
  have hbij : Function.Bijective (fun x : F => x ^ ell) :=
    integralTraceGaussSum_pow_bijective
  change (∑ x : F, (χ ^ ell) x * ψ x) = ∑ x : F, χ x * ψ x
  calc
    (∑ x : F, (χ ^ ell) x * ψ x) =
        ∑ x : F, χ (x ^ ell) * ψ (x ^ ell) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hχpow x, ← hψpow x]
    _ = ∑ x : F, χ x * ψ x :=
      Fintype.sum_bijective _ hbij _ _ (fun x => rfl)

theorem integralTraceGaussSum_mul_inv {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (χ : MulChar F A) (hχ : χ ≠ 1)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    integralTraceGaussSum χ hζ.pow_eq_one * integralTraceGaussSum χ⁻¹ hζ.pow_eq_one
      = χ (-1) * Fintype.card F := by
  let ψ : AddChar F A :=
    (AddChar.zmodChar ell hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod ell) F).toAddMonoidHom
  have hp : ψ.IsPrimitive := integralTraceAddChar_primitive hζ
  have hcore : gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * Fintype.card F := by
    rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ, mul_left_comm,
      gaussSum_mul_gaussSum_eq_card hχ hp, MulChar.inv_apply', inv_neg_one]
  simpa only [integralTraceGaussSum, ψ] using hcore

theorem integralTraceGaussSum_pow_mul_inv_pow
    {ell : ℕ} [Fact ell.Prime] {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (χ : MulChar F A) (hχ : χ ≠ 1)
    {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (p f : ℕ) (hcard : Fintype.card F = ell ^ f) (hχp : (χ (-1)) ^ p = 1) :
    (integralTraceGaussSum χ hζ.pow_eq_one) ^ p
        * (integralTraceGaussSum χ⁻¹ hζ.pow_eq_one) ^ p
      = (ell : A) ^ (f * p) := by
  have hcardpow : ((Fintype.card F : ℕ) : A) = (ell : A) ^ f := by
    rw [hcard, Nat.cast_pow]
  calc
    (integralTraceGaussSum χ hζ.pow_eq_one) ^ p
        * (integralTraceGaussSum χ⁻¹ hζ.pow_eq_one) ^ p =
        (integralTraceGaussSum χ hζ.pow_eq_one *
          integralTraceGaussSum χ⁻¹ hζ.pow_eq_one) ^ p := by
            rw [mul_pow]
    _ = (χ (-1) * Fintype.card F) ^ p := by
      rw [integralTraceGaussSum_mul_inv χ hχ hζ]
    _ = (χ (-1)) ^ p * ((Fintype.card F : ℕ) : A) ^ p := by
      rw [mul_pow]
    _ = ((Fintype.card F : ℕ) : A) ^ p := by
      rw [hχp, one_mul]
    _ = ((ell : A) ^ f) ^ p := by
      rw [hcardpow]
    _ = (ell : A) ^ (f * p) := by
      rw [pow_mul]

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.ValuesBridge
section
noncomputable section
namespace Catalan.Stickelberger

theorem integralTraceGaussSum_mul_jacobiSum {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (χ φ : MulChar F A) (hχφ : χ * φ ≠ 1)
    {ζ : A} (hζ : ζ ^ ell = 1) :
    integralTraceGaussSum (χ * φ) hζ * jacobiSum χ φ
      = integralTraceGaussSum χ hζ * integralTraceGaussSum φ hζ := by
  change gaussSum (χ * φ) _ * jacobiSum χ φ = gaussSum χ _ * gaussSum φ _
  exact jacobiSum_mul_nontrivial hχφ _

theorem gaussFamily_dvd_mul {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1)
    (a c : ℕ) (h : τ ^ (a + c) ≠ 1) :
    gaussFamily τ hζ (a + c) ∣ gaussFamily τ hζ a * gaussFamily τ hζ c := by
  have hne : τ ^ a * τ ^ c ≠ 1 := by
    simpa [pow_add] using h
  have hrel := integralTraceGaussSum_mul_jacobiSum (τ ^ a) (τ ^ c) hne hζ
  refine ⟨jacobiSum (τ ^ a) (τ ^ c), ?_⟩
  simpa [gaussFamily, pow_add] using hrel.symm

theorem gaussFamily_zero {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (τ : MulChar F A) {ζ : A} (hζ : IsPrimitiveRoot ζ ell) :
    gaussFamily τ hζ.pow_eq_one 0 = -1 := by
  simp only [gaussFamily, pow_zero]
  exact integralTraceGaussSum_one hζ

theorem gaussFamily_natCast_mul {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    [CommRing A] (τ : MulChar F A) {ζ : A} (hζ : ζ ^ ell = 1) (a : ℕ) :
    gaussFamily τ hζ (ell * a) = gaussFamily τ hζ a := by
  change integralTraceGaussSum (τ ^ (ell * a)) hζ =
    integralTraceGaussSum (τ ^ a) hζ
  rw [Nat.mul_comm, pow_mul]
  exact integralTraceGaussSum_pow_char (τ ^ a) hζ

theorem orderOf_eq_card_sub_one_of_inv_reduction
    {F A : Type*} [Field F] [Fintype F] [CommRing A] [IsDomain A]
    (f : A →+* F) (τ : MulChar F A)
    (hpow : ∀ x : F, (τ x) ^ Fintype.card F = τ x)
    (hred : ∀ x : F, f (τ x) = x⁻¹) :
    orderOf τ = Fintype.card F - 1 := by
  have hτne (x : F) (hx : x ≠ 0) : τ x ≠ 0 := by
    intro h
    have hz : x⁻¹ = 0 := by
      rw [← hred x, h, map_zero]
    exact (inv_ne_zero hx) hz
  have hpow_sub (x : F) (hx : x ≠ 0) :
      (τ x) ^ (Fintype.card F - 1) = 1 := by
    apply mul_right_cancel₀ (hτne x hx)
    rw [one_mul, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)]
    exact hpow x
  have hτorder : τ ^ (Fintype.card F - 1) = 1 := by
    apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact hpow_sub (x : F) (Units.ne_zero x)
  have hupper : orderOf τ ∣ Fintype.card F - 1 :=
    orderOf_dvd_of_pow_eq_one hτorder
  have hunitpow : ∀ x : Fˣ, x ^ orderOf τ = 1 := by
    intro x
    have hτval : (τ (x : F)) ^ orderOf τ = 1 := by
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using
        congrArg (fun χ : MulChar F A => χ (x : F)) (pow_orderOf_eq_one τ)
    have hinv : ((x : F)⁻¹) ^ orderOf τ = 1 := by
      simpa only [map_pow, hred, map_one] using congrArg f hτval
    have hxpow : (x : F) ^ orderOf τ = 1 := by
      simpa only [inv_pow, inv_inv, inv_one] using congrArg Inv.inv hinv
    exact Units.ext hxpow
  have hlower : Fintype.card F - 1 ∣ orderOf τ :=
    (FiniteField.forall_pow_eq_one_iff F (orderOf τ)).mp hunitpow
  exact Nat.dvd_antisymm hupper hlower

theorem gaussFamily_mul_complement {ell : ℕ} [Fact ell.Prime]
    {F A : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F]
    [CommRing A] [IsDomain A] (τ : MulChar F A) {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hord : orderOf τ = Fintype.card F - 1)
    (a : ℕ) (ha : 0 < a) (ha' : a < Fintype.card F - 1) :
    gaussFamily τ hζ.pow_eq_one a * gaussFamily τ hζ.pow_eq_one (Fintype.card F - 1 - a)
      = (τ ^ a) (-1) * (Fintype.card F : A) := by
  have hτorder : τ ^ (Fintype.card F - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one τ
  have hchar_ne : τ ^ a ≠ 1 := by
    intro hchar
    have hdvd : orderOf τ ∣ a := orderOf_dvd_of_pow_eq_one hchar
    rw [hord] at hdvd
    exact (Nat.not_dvd_of_pos_of_lt ha ha') hdvd
  have hprod : τ ^ a * τ ^ (Fintype.card F - 1 - a) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' ha'.le, hτorder]
  have hinv : τ ^ (Fintype.card F - 1 - a) = (τ ^ a)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  unfold gaussFamily
  rw [hinv]
  exact integralTraceGaussSum_mul_inv (τ ^ a) hchar_ne hζ

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Values
section
noncomputable section
namespace Catalan.Stickelberger

open Ideal

theorem gaussFamily_emultiplicity_eq_digitSum
    {ell : ℕ} [hp : Fact ell.Prime]
    {A : Type*} [CommRing A] [IsDedekindDomain A]
    (I : Ideal A) (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (π : A →+* F) (d : ℕ) (hcard : Fintype.card F = ell ^ d) (hell : 2 < ell)
    (τ : MulChar F A) {ζ : A} (hζ : IsPrimitiveRoot ζ ell)
    (hpow : ∀ x : F, (τ x) ^ Fintype.card F = τ x)
    (hred : ∀ x : F, π (τ x) = x⁻¹)
    (hone : emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one 1}) = 1)
    (hram : emultiplicity I (Ideal.span {(ell : A)}) = ((ell - 1 : ℕ) : ℕ∞))
    (a : ℕ) (ha : a < ell ^ d - 1) :
    emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one a})
      = ((ell.digits a).sum : ℕ∞) := by
  classical
  have hIprime : Prime I := Ideal.prime_of_isPrime hI0 hI
  have hsplit : ∀ x y : A, emultiplicity I (Ideal.span {x * y})
      = emultiplicity I (Ideal.span {x}) + emultiplicity I (Ideal.span {y}) := by
    intro x y
    rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hIprime]
  have hunit : ∀ x : A, IsUnit x → emultiplicity I (Ideal.span {x}) = 0 := by
    intro x hx
    rw [Ideal.span_singleton_eq_top.mpr hx]
    simpa using emultiplicity_of_one_right hIprime.not_isUnit
  have hdegen : ∀ k : ℕ, τ ^ k = 1 → gaussFamily τ hζ.pow_eq_one k = -1 := by
    intro k hk
    rw [gaussFamily, hk]
    exact integralTraceGaussSum_one hζ
  have hzero : emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one 0}) = 0 := by
    rw [gaussFamily_zero τ hζ]
    exact hunit _ isUnit_one.neg
  have hadd : ∀ b c : ℕ,
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (b + c)})
        ≤ emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one b})
          + emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one c}) := by
    intro b c
    by_cases hbc : τ ^ (b + c) = 1
    · rw [hdegen _ hbc, hunit _ isUnit_one.neg]
      exact zero_le
    · have hidvd : (Ideal.span {gaussFamily τ hζ.pow_eq_one (b + c)} : Ideal A) ∣
          Ideal.span {gaussFamily τ hζ.pow_eq_one b * gaussFamily τ hζ.pow_eq_one c} := by
        rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mem_span_singleton.mpr (gaussFamily_dvd_mul τ hζ.pow_eq_one b c hbc)
      calc emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (b + c)})
          ≤ emultiplicity I
              (Ideal.span {gaussFamily τ hζ.pow_eq_one b * gaussFamily τ hζ.pow_eq_one c}) :=
            emultiplicity_le_emultiplicity_of_dvd_right hidvd
        _ = _ := hsplit _ _
  have hfrob : ∀ k : ℕ,
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (ell * k)})
        = emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one k}) := by
    intro k
    rw [gaussFamily_natCast_mul τ hζ.pow_eq_one k]
  have hord : orderOf τ = Fintype.card F - 1 :=
    orderOf_eq_card_sub_one_of_inv_reduction π τ hpow hred
  have hpair : ∀ k : ℕ, 0 < k → k < ell ^ d - 1 →
      emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one k})
        + emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one (ell ^ d - 1 - k)})
        = ((d * (ell - 1) : ℕ) : ℕ∞) := by
    intro k hk0 hkd
    have hk' : k < Fintype.card F - 1 := by rw [hcard]; exact hkd
    have hsub : Fintype.card F - 1 - k = ell ^ d - 1 - k := by rw [hcard]
    have hprod := gaussFamily_mul_complement τ hζ hord k hk0 hk'
    rw [hsub] at hprod
    have hunitval : IsUnit ((τ ^ k) (-1) : A) := by
      refine isUnit_iff_exists_inv.mpr ⟨(τ ^ k) (-1), ?_⟩
      rw [← map_mul]
      simp
    have hcardpow : ((Fintype.card F : ℕ) : A) = (ell : A) ^ d := by
      rw [hcard, Nat.cast_pow]
    rw [← hsplit, hprod, hsplit, hunit _ hunitval, zero_add, hcardpow,
      ← Ideal.span_singleton_pow, emultiplicity_pow hIprime, hram, Nat.cast_mul]
  exact enatValuation_eq_digitSum
    (fun k => emultiplicity I (Ideal.span {gaussFamily τ hζ.pow_eq_one k})) ell d
    (by omega) hzero (le_of_eq hone) hadd hfrob hpair a ha

section Compose
open NumberField
noncomputable local instance localQuotientFieldValues (R : Type*) [CommRing R] (J : Ideal R) [J.IsMaximal] :
    Field (R ⧸ J) := Ideal.Quotient.field J

noncomputable local instance localFiniteTypeValues (T : Type*) [Finite T] : Fintype T := Fintype.ofFinite T

theorem exists_cyclotomic_gaussFamily_emultiplicity_eq_digitSum
    (ell f m n : ℕ) [hp : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    [Algebra (ZMod ell) (𝓞 K ⧸ P)]
    (hell : 2 < ell) (hf : 0 < f) (hm : m = ell ^ f - 1) (hn : n = ell * m) :
    ∃ (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ ell) (τ : MulChar (𝓞 K ⧸ P) (𝓞 K)),
      (∀ x : 𝓞 K ⧸ P, Ideal.Quotient.mk P (τ x) = x⁻¹) ∧
      ∀ a : ℕ, a < ell ^ f - 1 →
        emultiplicity P (Ideal.span {gaussFamily τ hζ.pow_eq_one a})
          = ((ell.digits a).sum : ℕ∞) := by
  obtain ⟨hcard, hmemP, hdvd, μ, ζ, hμ, hζ, huni, hnot⟩ :=
    cyclotomic_route_inputs ell f m n K P hell hf hm hn
  have : CharP (𝓞 K ⧸ P) ell :=
    charP_quotient_of_mem P ell hp.out (Ideal.IsPrime.ne_top inferInstance) hmemP
  have hcard' : Fintype.card (𝓞 K ⧸ P) = ell ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hsub : Fintype.card (𝓞 K ⧸ P) - 1 = m := by rw [hcard', hm]
  have hF : 2 < Fintype.card (𝓞 K ⧸ P) := by
    rw [hcard']
    exact lt_of_lt_of_le (by omega) (le_trans (by omega : 3 ≤ ell) (Nat.le_self_pow hf.ne' ell))
  have hker : ∀ a : 𝓞 K, Ideal.Quotient.mk P a = 0 ↔ a ∈ P := fun a =>
    Ideal.Quotient.eq_zero_iff_mem
  have hfμ : IsPrimitiveRoot (Ideal.Quotient.mk P μ) m := by
    have : NeZero m := ⟨by rw [hm]; have := Nat.le_self_pow hf.ne' ell; omega⟩
    exact isPrimitiveRoot_quotient_of_not_dvd P m ell hp.out hmemP hdvd hμ
  obtain ⟨τ, hpow, hred, -, hval⟩ :=
    exists_gaussFamily_emultiplicity_one_of_uniformizer_ideal P
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective hker hF hell (hsub ▸ hμ) (hsub ▸ hfμ) hζ hnot
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h] at hmemP
    have : (ell : 𝓞 K) = 0 := (Ideal.mem_bot).mp hmemP
    have hz : ((ell : ℕ) : 𝓞 K) = ((0 : ℕ) : 𝓞 K) := by simpa using this
    exact hp.out.ne_zero (Nat.cast_injective hz)
  have hram : emultiplicity P (Ideal.span {(ell : 𝓞 K)}) = ((ell - 1 : ℕ) : ℕ∞) :=
    emultiplicity_span_natCast_eq ell f m n K P hell hf hm hn
  refine ⟨ζ, hζ, τ, hred, fun a ha => ?_⟩
  exact gaussFamily_emultiplicity_eq_digitSum P inferInstance hP0
    (Ideal.Quotient.mk P) f hcard' hell τ hζ hpow hred hval hram a ha

end Compose

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.ConjugateValuation
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

 theorem emultiplicity_conjIdeal_eq_orbit_sum_of_gaussFamily
    (p ell f m N : ℕ) [Fact p.Prime] [Fact ell.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    (q : Ideal (𝓞 K)) [q.IsMaximal] [q.LiesOver (Ideal.span {(ell : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})] [P.LiesOver q]
    (hell : 2 < ell) (hne : ell ≠ p) (hf : 0 < f)
    (hm : m = ell ^ f - 1) (hN : N = ell * m) (hpm : p ∣ m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 K)) (hχp : χ ^ p = 1)
    (τ : MulChar F (𝓞 L))
    (hχτ : χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = τ ^ (m / p))
    {z : 𝓞 L} (hz : IsPrimitiveRoot z ell)
    (hval : ∀ a : ℕ, a < ell ^ f - 1 →
      emultiplicity P (Ideal.span {gaussFamily τ hz.pow_eq_one a}) = ((ell.digits a).sum : ℕ∞))
    (γ : 𝓞 K) (hγ0 : γ ≠ 0)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ =
      (integralTraceGaussSum (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one) ^ p)
    (b : (ZMod p)ˣ) :
    emultiplicity (Catalan.conjIdeal p K q b) (Ideal.span {γ}) =
      ((∑ i ∈ Finset.range f, ((b : ZMod p).val * ell ^ i) % p : ℕ) : ℕ∞) := by
  classical
  have hmpos : 0 < m := by
    have := Nat.le_self_pow hf.ne' ell
    omega
  have instLocal1 : NeZero m := ⟨hmpos.ne'⟩
  have hcop : ell.Coprime m :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : ell.Prime)).mpr
      (not_dvd_of_eq_pow_sub_one hell hf hm)
  have hzL : IsPrimitiveRoot (z : L) ell :=
    hz.map_of_injective (RingOfIntegers.coe_injective)
  obtain ⟨s, hsz, hs⟩ :=
    Catalan.exists_cyclotomic_tower_lift p ell m N K L hN hcop hpm hzL b
  let e := Catalan.integerAut K (Catalan.σ p K b)
  let sO := RingOfIntegers.mapRingEquiv s
  have hsOz : sO z = z := by
    apply RingOfIntegers.ext
    exact hsz
  have hsO (x : 𝓞 K) :
      sO (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) (𝓞 L) (e x) := by
    apply RingOfIntegers.ext
    exact hs (x : K)
  have hχs : (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))).ringHomComp sO.toRingHom =
      (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) ^ (b : ZMod p).val := by
    ext1 u
    simp only [MulChar.ringHomComp_apply, MulChar.pow_apply_coe]
    change sO (algebraMap (𝓞 K) (𝓞 L) (χ (u : F))) =
      (algebraMap (𝓞 K) (𝓞 L) (χ (u : F))) ^ (b : ZMod p).val
    rw [hsO, ← map_pow]
    congr 1
    apply RingOfIntegers.ext
    have hxu : (χ (u : F)) ^ p = 1 := by
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using
        congrArg (fun ψ : MulChar F (𝓞 K) => ψ (u : F)) hχp
    have hxK : (χ (u : F) : K) ^ p = 1 := by
      exact_mod_cast hxu
    change Catalan.σ p K b (χ (u : F) : K) = (χ (u : F) : K) ^ (b : ZMod p).val
    simpa only [Catalan.σ, MulEquiv.apply_symm_apply] using
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K
        (Catalan.σ p K b) hxK
  have hγimage : algebraMap (𝓞 K) (𝓞 L) (e γ) =
      gaussFamily τ hz.pow_eq_one (m / p * (b : ZMod p).val) ^ p := by
    have hn := integralTraceGaussSum_ringHom_of_fixed_root
      (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one sO.toRingHom hsOz
    change sO (integralTraceGaussSum _ hz.pow_eq_one) = _ at hn
    rw [← hsO, hγ, map_pow, hn, hχs, hχτ, ← pow_mul]
    rfl
  have hq0 : q ≠ ⊥ := by
    intro hq
    have hmemb := natCast_mem_of_liesOver ell K q
    rw [hq, Ideal.mem_bot] at hmemb
    exact (Fact.out : ell.Prime).ne_zero (by exact_mod_cast hmemb)
  have hP0 : P ≠ ⊥ := by
    intro hP
    have hmemb := natCast_mem_of_liesOver ell L P
    rw [hP, Ideal.mem_bot] at hmemb
    exact (Fact.out : ell.Prime).ne_zero (by exact_mod_cast hmemb)
  have hdm : m / p * p = ell ^ f - 1 := (Nat.div_mul_cancel hpm).trans hm
  have hdpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hmpos hpm)
    (Fact.out : p.Prime).pos
  have hb : (b : ZMod p).val < p := ZMod.val_lt _
  have hindex : m / p * (b : ZMod p).val < ell ^ f - 1 := by
    rw [← hdm]
    exact Nat.mul_lt_mul_of_pos_left hb hdpos
  have hspan : (Ideal.span {e γ} : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hγ0 (e.injective (h.trans (map_zero e).symm))
  have hup : emultiplicity P
      (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (Ideal.span {e γ})) =
      ((p * (ell.digits (m / p * (b : ZMod p).val)).sum : ℕ) : ℕ∞) := by
    rw [Ideal.map_span, Set.image_singleton, hγimage, ← Ideal.span_singleton_pow,
      emultiplicity_pow (Ideal.prime_of_isPrime hP0 inferInstance), hval _ hindex,
      Nat.cast_mul]
  have hdown := emultiplicity_eq_orbit_sum q P (Ideal.map_ne_bot_of_ne_bot hq0)
    ell p f (m / p) (b : ZMod p).val (by omega) (Fact.out : p.Prime).one_lt hf
    hdm hb (ramificationIdx_tower_eq ell p f m N K L q P hell hne hf hm hN)
    (e γ) hspan hup
  have hinv : (Catalan.integerAut K (Catalan.σ p K b)⁻¹) (e γ) = γ := by
    apply RingOfIntegers.ext
    exact (Catalan.σ p K b).symm_apply_apply (γ : K)
  have htransport := emultiplicity_ideal_map_span
    (Catalan.integerAut K (Catalan.σ p K b)⁻¹) q (e γ)
  rw [hinv] at htransport
  exact htransport.trans hdown

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Fiber
section
noncomputable section
namespace Catalan
open NumberField
open scoped BigOperators Pointwise

open scoped Classical in
theorem conjIdeal_fiber_sum_eq_orbit_sum
    (p ell : ℕ) [Fact p.Prime] [Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(ell : ℤ)})]
    (hcop : ell.Coprime p) (b : (ZMod p)ˣ) :
    (∑ a ∈ Finset.univ.filter (fun a : (ZMod p)ˣ =>
      conjIdeal p K P a = conjIdeal p K P b), (a : ZMod p).val) =
      ∑ i ∈ Finset.range (orderOf (ell : ZMod p)),
        ((b : ZMod p).val * ell ^ i) % p := by
  classical
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime ell hcop
  have hu : orderOf u = orderOf (ell : ZMod p) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  have hfiber (a : (ZMod p)ˣ) :
      conjIdeal p K P a = conjIdeal p K P b ↔ a * b⁻¹ ∈ Subgroup.zpowers u := by
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_stabilizer p K ell P hcop]
    rw [MulEquiv.mapSubgroup_apply]
    change _ ↔ a * b⁻¹ ∈ (MulAction.stabilizer (K ≃ₐ[ℚ] K) P).map
      (IsCyclotomicExtension.Rat.galEquivZMod p K).toMonoidHom
    rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff]
    change conjIdeal p K P a = conjIdeal p K P b ↔ σ p K (a * b⁻¹) • P = P
    rw [conjIdeal, conjIdeal, ← ideal_pointwise_smul_eq_map,
      ← ideal_pointwise_smul_eq_map, inv_smul_eq_iff, ← mul_smul]
    change P = (σ p K a * (σ p K b)⁻¹) • P ↔ σ p K (a * b⁻¹) • P = P
    have hinv : σ p K (b⁻¹) = (σ p K b)⁻¹ := by
      exact (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_inv b
    rw [σ_mul, hinv]
    exact eq_comm
  symm
  refine Finset.sum_bij (fun i _ => b * u ^ i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfiber]
    simp [mul_comm, mul_left_comm]
  · intro i hi j hj hij
    apply pow_injOn_Iio_orderOf (x := u)
    · simpa only [Set.mem_Iio, hu] using Finset.mem_range.mp hi
    · simpa only [Set.mem_Iio, hu] using Finset.mem_range.mp hj
    · exact mul_left_cancel hij
  · intro a ha
    have ha' := (hfiber a).mp (Finset.mem_filter.mp ha).2
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at ha'
    obtain ⟨i, hi, hai⟩ := ha'
    refine ⟨i, ?_, ?_⟩
    · simpa only [hu] using hi
    · rw [hai]
      simp
  · intro i hi
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, u]

end Catalan
end
end


-- Catalan.Stickelberger.GaloisCover
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

theorem exists_integerAut_map_eq_of_natCast_mem
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (ell : ℕ) (hell : ell.Prime)
    (P Q : Ideal (𝓞 K)) [P.IsMaximal] [Q.IsMaximal]
    (hP : (ell : 𝓞 K) ∈ P) (hQ : (ell : 𝓞 K) ∈ Q) :
    ∃ τ : K ≃ₐ[ℚ] K, Ideal.map (Catalan.integerAut K τ).toRingHom P = Q := by
  have : Fact (Nat.Prime ell) := ⟨hell⟩
  let p : Ideal ℤ := Ideal.span {(ell : ℤ)}
  have hpmax : p.IsMaximal := by
    exact Int.ideal_span_isMaximal_of_prime ell
  have hPprime : P.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
  have hQprime : Q.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : Q.IsMaximal)
  have : P.IsPrime := hPprime
  have : Q.IsPrime := hQprime
  have hp_le_P : p ≤ Ideal.under ℤ P := by
    rw [Ideal.span_le]
    intro x hx
    have hx' : x = (ell : ℤ) := by simpa only [Set.mem_singleton_iff] using hx
    subst x
    rw [Ideal.under_def]
    change algebraMap ℤ (𝓞 K) (ell : ℤ) ∈ P
    simpa only [map_natCast] using hP
  have hp_le_Q : p ≤ Ideal.under ℤ Q := by
    rw [Ideal.span_le]
    intro x hx
    have hx' : x = (ell : ℤ) := by simpa only [Set.mem_singleton_iff] using hx
    subst x
    rw [Ideal.under_def]
    change algebraMap ℤ (𝓞 K) (ell : ℤ) ∈ Q
    simpa only [map_natCast] using hQ
  have hPunder_prime : (Ideal.under ℤ P).IsPrime := hPprime.under ℤ P
  have hQunder_prime : (Ideal.under ℤ Q).IsPrime := hQprime.under ℤ Q
  have hp_eq_P : p = Ideal.under ℤ P := hpmax.eq_of_le hPunder_prime.ne_top hp_le_P
  have hp_eq_Q : p = Ideal.under ℤ Q := hpmax.eq_of_le hQunder_prime.ne_top hp_le_Q
  have : P.LiesOver p := (Ideal.liesOver_iff P p).2 hp_eq_P
  have : Q.LiesOver p := (Ideal.liesOver_iff Q p).2 hp_eq_Q
  obtain ⟨τ, hτ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup p P Q (G := K ≃ₐ[ℚ] K)
  refine ⟨τ, ?_⟩
  rw [← Catalan.ideal_pointwise_smul_eq_map K τ P]
  exact hτ

theorem emultiplicity_eq_zero_of_not_conj
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (ell k : ℕ) (hell : ell.Prime)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (ell : 𝓞 K) ∈ P)
    {γ γ' u : 𝓞 K} (hu : IsUnit u) (hprod : γ * γ' = u * (ell : 𝓞 K) ^ k)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    (hne : ∀ τ : K ≃ₐ[ℚ] K, Ideal.map (Catalan.integerAut K τ).toRingHom P ≠ Q) :
    emultiplicity Q (Ideal.span {γ}) = 0 := by
  have hQprime : Q.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : Q.IsMaximal)
  rw [emultiplicity_eq_zero]
  intro hdvd
  have hγQ : γ ∈ Q := by
    obtain ⟨X, hX⟩ := hdvd
    have hle : Ideal.span {γ} ≤ Q := by
      rw [hX]
      exact Ideal.mul_le_left
    exact hle (Ideal.mem_span_singleton_self γ)
  have hprodmem : u * (ell : 𝓞 K) ^ k ∈ Q :=
    hprod ▸ Ideal.mul_mem_right _ _ hγQ
  have hupow : (ell : 𝓞 K) ^ k ∈ Q := by
    obtain ⟨v, hv⟩ := hu
    have hmem : (v⁻¹ : (𝓞 K)ˣ) * (u * (ell : 𝓞 K) ^ k) ∈ Q :=
      Ideal.mul_mem_left _ _ hprodmem
    rwa [← hv, ← mul_assoc, Units.inv_mul, one_mul] at hmem
  have hellQ : (ell : 𝓞 K) ∈ Q := hQprime.mem_of_pow_mem k hupow
  obtain ⟨τ, hτ⟩ :=
    exists_integerAut_map_eq_of_natCast_mem K ell hell P Q hP hellQ
  exact hne τ hτ

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Hout
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

 theorem exists_descended_gaussSum_mul_eq
    (p ell f : ℕ) [NeZero p] [Fact ell.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    {ζK : K} (hζK : IsPrimitiveRoot ζK p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) (hχ : χ ≠ 1)
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell)
    (hcard : Fintype.card F = ell ^ f)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (γ : 𝓞 K)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p) :
    ∃ γ' : 𝓞 K, γ * γ' = (ell : 𝓞 K) ^ (f * p) := by
  have hχinvp : ∀ x : F, x ≠ 0 → ((χ⁻¹) x) ^ p = 1 := by
    intro x hx
    rw [MulChar.inv_apply']
    exact hχp x⁻¹ (inv_ne_zero hx)
  have hχK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = χ x := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simpa using (MulChar.map_zero χ).symm⟩
    · exact exists_ringOfIntegers_of_pow_eq_one p K L hζK (χ x) (hχp x hx)
  have hχinvK : ∀ x : F, ∃ y : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) y = (χ⁻¹) x := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simpa using (MulChar.map_zero (χ⁻¹)).symm⟩
    · exact exists_ringOfIntegers_of_pow_eq_one p K L hζK ((χ⁻¹) x) (hχinvp x hx)
  obtain ⟨γ', hγ'⟩ :=
    exists_ringOfIntegers_gaussSum_pow p ell K L (χ⁻¹) hζ
      (Fact.out : ell.Prime).one_lt hχinvp hχinvK
  have hminus : (χ (-1 : F)) ^ p = 1 := hχp (-1) (by simp)
  refine ⟨γ', ?_⟩
  apply (RingOfIntegers.algebraMap.injective K L)
  simpa only [map_mul, hγ, hγ', map_pow, map_natCast] using
    (integralTraceGaussSum_pow_mul_inv_pow (A := 𝓞 L) χ hχ hζ p f hcard hminus)

 theorem descended_gaussSum_emultiplicity_eq_zero_of_not_conj
    (p ell f : ℕ) [NeZero p] [Fact ell.Prime]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L] [IsGalois ℚ K]
    {ζK : K} (hζK : IsPrimitiveRoot ζK p)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 L)) (hχ : χ ≠ 1)
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ ell)
    (hcard : Fintype.card F = ell ^ f)
    (hχp : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (γ : 𝓞 K)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ = (integralTraceGaussSum χ hζ.pow_eq_one) ^ p)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : (ell : 𝓞 K) ∈ P)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    (hne : ∀ τ : K ≃ₐ[ℚ] K, Ideal.map (Catalan.integerAut K τ).toRingHom P ≠ Q) :
    emultiplicity Q (Ideal.span {γ}) = 0 := by
  obtain ⟨γ', hprod⟩ :=
    exists_descended_gaussSum_mul_eq p ell f K L hζK χ hχ hζ hcard hχp γ hγ
  exact emultiplicity_eq_zero_of_not_conj K ell (f * p) (Fact.out : ell.Prime)
    P hP (γ := γ) (γ' := γ') (u := 1) isUnit_one (by simpa using hprod) Q hne

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.IntegralQuotient
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

 theorem exists_integralGaussSum_quotient_power
    (p ell m N : ℕ) [Fact p.Prime] [Fact ell.Prime] [NeZero m]
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {N} ℚ L]
    (hN : N = ell * m) (hcop : ell.Coprime m) (hpm : p ∣ m)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod ell) F] [CharP F ell]
    (χ : MulChar F (𝓞 K)) (hχp : χ ^ p = 1)
    {z : 𝓞 L} (hz : IsPrimitiveRoot z ell)
    (γ : 𝓞 K)
    (hγ : algebraMap (𝓞 K) (𝓞 L) γ =
      (integralTraceGaussSum (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one) ^ p)
    (a : (ZMod p)ˣ) :
    ∃ δ : Kˣ, (δ : K) ^ p = (γ : K) ^ (a : ZMod p).val / Catalan.σ p K a (γ : K)
 := by
  have hell : ringChar F = ell := ringChar.eq F ell
  subst ell
  have instLocal1 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have instLocal2 : NeZero (ringChar F) := ⟨(Fact.out : (ringChar F).Prime).ne_zero⟩
  let χK : MulChar F K := χ.ringHomComp (algebraMap (𝓞 K) K)
  have hχK : χK ^ p = 1 := by
    simp only [χK, MulChar.ringHomComp_pow, hχp, MulChar.ringHomComp_one]
  have hzL : IsPrimitiveRoot (z : L) (ringChar F) :=
    hz.map_of_injective RingOfIntegers.coe_injective
  obtain ⟨s, hsz, hslift⟩ := Catalan.exists_cyclotomic_tower_lift
    p (ringChar F) m N K L hN hcop hpm hzL a
  have hsum : Catalan.traceGaussSum χK hzL.pow_eq_one =
      ((integralTraceGaussSum
        (χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))) hz.pow_eq_one : 𝓞 L) : L) := by
    simp [Catalan.traceGaussSum, integralTraceGaussSum, gaussSum,
      Catalan.traceAddChar, χK, AddChar.zmodChar_apply, ← IsScalarTower.algebraMap_apply]
  have hγL : Catalan.traceGaussSum χK hzL.pow_eq_one ^ p =
      algebraMap K L (γ : K) := by
    rw [hsum]
    have h := congrArg (algebraMap (𝓞 L) L) hγ
    simpa only [map_pow, ← IsScalarTower.algebraMap_apply] using h.symm
  obtain ⟨δ, _, hδ⟩ := Catalan.exists_traceGaussSum_quotient_power χK hχK
    (Catalan.ζ_spec p K) hzL (Catalan.σ p K a).toRingEquiv s
    (a : ZMod p).val (Catalan.σ_apply_ζ p K a) hsz hslift (γ : K) hγL
  exact ⟨δ, hδ⟩

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.PrimeGauss
section
noncomputable section
namespace Catalan.Stickelberger
open NumberField

theorem isCyclotomicExtension_base_tower_of_dvd
    (p N : ℕ) [NeZero p] (hN : N ≠ 0) (hdvd : p ∣ N)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N K) := by
  let L := CyclotomicField N K
  have h := IsCyclotomicExtension.trans {p} {N} ℚ K L (algebraMap K L).injective
  have hu : IsCyclotomicExtension (({N} : Set ℕ) ∪ {p}) ℚ L := by
    rwa [Set.union_comm]
  exact (IsCyclotomicExtension.iff_union_of_dvd (S := ({N} : Set ℕ)) (n := p) ℚ L ⟨N, rfl, hN, hdvd⟩).mpr hu

theorem exists_prime_gauss_witnesses (p ell : ℕ) [hp : Fact p.Prime] [hl : Fact ell.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : Ideal (𝓞 K)) [q.IsMaximal] [q.LiesOver (Ideal.span {(ell : ℤ)})]
    (hell : 2 < ell) (hne : ell ≠ p) (hq0 : q ≠ ⊥) :
    ∃ Γ : Kˣ, ipow p K (idealUnit K q hq0) (pθ p K) = principalIdeal K Γ ∧
      ∀ a : (ZMod p)ˣ, ∃ δ : Kˣ,
        δ ^ p = Γ ^ (a : ZMod p).val / elementAct K (σ p K a) Γ := by
  classical
  have instLocal1 : NeZero p := ⟨hp.out.ne_zero⟩
  have instLocal2 : NeZero ell := ⟨hl.out.ne_zero⟩
  have hcop : ell.Coprime p := (Nat.coprime_primes hl.out hp.out).mpr hne
  let f := orderOf (ell : ZMod p)
  have hf : 0 < f := by
    have hu : orderOf (ZMod.unitOfCoprime ell hcop) = f := by
      rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    rw [← hu]
    exact orderOf_pos _
  let m := ell ^ f - 1
  let N := ell * m
  have hm0 : m ≠ 0 := by
    have := Nat.one_lt_pow hf.ne' (by omega : 1 < ell)
    dsimp [m]; omega
  have instLocal3 : NeZero m := ⟨hm0⟩
  have hpm : p ∣ m := by
    have he : (ell : ZMod p) ^ f = 1 := pow_orderOf_eq_one _
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at he
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hl.out.pos)).mp he.symm
  have hN0 : N ≠ 0 := Nat.mul_ne_zero hl.out.ne_zero hm0
  let L := CyclotomicField N K
  have instLocal4 : IsCyclotomicExtension {N} ℚ L :=
    isCyclotomicExtension_base_tower_of_dvd p N hN0 (dvd_mul_of_dvd_right hpm ell) K
  have instLocal5 : IsGalois K L := IsCyclotomicExtension.isGalois {N} K L
  obtain ⟨P, hPmax, hPq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q
  have instLocal6 : P.IsMaximal := hPmax
  have instLocal7 : P.LiesOver q := hPq
  have instLocal8 : P.LiesOver (Ideal.span {(ell : ℤ)}) := Ideal.LiesOver.trans P q _
  have hmem := natCast_mem_of_liesOver ell L P
  let F := 𝓞 L ⧸ P
  let instLocal9 : Field F := Ideal.Quotient.field P
  let instLocal10 : Fintype F := Fintype.ofFinite F
  have instLocal11 : CharP F ell := charP_quotient_of_mem P ell hl.out (Ideal.IsMaximal.ne_top hPmax) hmem
  let instLocal12 : Algebra (ZMod ell) F := ZMod.algebra _ _
  have hcard : Fintype.card F = ell ^ f := by
    rw [← Nat.card_eq_fintype_card]
    exact card_residue_of_cyclotomic ell f m N L P hell hf rfl rfl
  obtain ⟨z, hz, τ, hred, hval⟩ :=
    exists_cyclotomic_gaussFamily_emultiplicity_eq_digitSum ell f m N L P hell hf rfl rfl
  have hdiv : p ∣ Fintype.card F - 1 := by rw [hcard]; exact hpm
  have hμ : IsPrimitiveRoot
      (Ideal.Quotient.mk P (algebraMap (𝓞 K) (𝓞 L) (Catalan.ζ_spec p K).toInteger)) p := by
    apply isPrimitiveRoot_quotient_of_not_dvd P p ell hl.out hmem
    · exact (Nat.Prime.coprime_iff_not_dvd hl.out).mp hcop
    · exact (Catalan.ζ_spec p K).toInteger_isPrimitiveRoot.map_of_injective
        (RingOfIntegers.algebraMap.injective K L)
  obtain ⟨χ, hχord, hχτ⟩ := exists_baseChar_eq_invTeichmuller_pow p K L
    (Ideal.Quotient.mk P) hdiv hμ τ hred
  have hχp : χ ^ p = 1 := hχord ▸ pow_orderOf_eq_one χ
  let χL := χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L))
  have hχLp : ∀ x : F, x ≠ 0 → (χL x) ^ p = 1 := by
    intro x hx
    have hu := DFunLike.congr_fun hχp x
    rw [χ.pow_apply' hp.out.ne_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at hu
    change (algebraMap (𝓞 K) (𝓞 L) (χ x)) ^ p = 1
    rw [← map_pow, hu, map_one]
  obtain ⟨γ, hγ⟩ := exists_ringOfIntegers_gaussSum_pow p ell K L χL hz hl.out.one_lt hχLp
    (fun x => ⟨χ x, rfl⟩)
  have hχLne : χL ≠ 1 := by
    intro he
    have hc : χ = 1 := MulChar.injective_ringHomComp
      (RingOfIntegers.algebraMap.injective K L) (by simpa [χL] using he)
    rw [hc, orderOf_one] at hχord
    exact hp.out.ne_one hχord.symm
  obtain ⟨γ', hprod⟩ := exists_descended_gaussSum_mul_eq p ell f K L
    (Catalan.ζ_spec p K) χL hχLne hz hcard hχLp γ hγ
  have hγ0 : γ ≠ 0 := by
    intro h
    have he := hprod
    rw [h, zero_mul] at he
    exact pow_ne_zero (f * p) (Nat.cast_ne_zero.mpr hl.out.ne_zero) he.symm
  have hχτ' : χ.ringHomComp (algebraMap (𝓞 K) (𝓞 L)) = τ ^ (m / p) := by
    have hc : Fintype.card (𝓞 L ⧸ P) = ell ^ f := hcard
    simpa only [hc] using hχτ
  have hat (b : (ZMod p)ˣ) :
      emultiplicity (conjIdeal p K q b) (Ideal.span {γ}) =
        ((∑ i ∈ Finset.range f, ((b : ZMod p).val * ell ^ i) % p : ℕ) : ℕ∞) :=
    emultiplicity_conjIdeal_eq_orbit_sum_of_gaussFamily p ell f m N K L q P
      hell hne hf rfl rfl hpm χ hχp τ hχτ' hz hval γ hγ0 hγ b
  have instLocal13 : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have hall : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ →
      emultiplicity Q (Ideal.span {γ}) =
        ∑ a ∈ Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K q a = Q),
          (((a : ZMod p).val : ℕ) : ℕ∞) := by
    intro Q hQ hQ0
    have : Q.IsMaximal := hQ.isMaximal hQ0
    by_cases hc : ∃ b : (ZMod p)ˣ, conjIdeal p K q b = Q
    · obtain ⟨b, rfl⟩ := hc
      rw [hat b, ← Nat.cast_sum]
      exact congrArg (fun n : ℕ => (n : ℕ∞))
        (conjIdeal_fiber_sum_eq_orbit_sum p ell K q hcop b).symm
    · have hneconj : ∀ t : K ≃ₐ[ℚ] K, Ideal.map (integerAut K t).toRingHom q ≠ Q := by
        intro t ht
        obtain ⟨a, ha⟩ := (σ_bijective p K).surjective t⁻¹
        apply hc
        refine ⟨a, ?_⟩
        simp only [conjIdeal, ha, inv_inv]
        exact ht
      have hzQ := emultiplicity_eq_zero_of_not_conj K ell (f * p) hl.out q
        (natCast_mem_of_liesOver ell K q) (u := 1) isUnit_one
        (by simpa only [one_mul] using hprod) Q hneconj
      rw [hzQ]
      have hempty : Finset.univ.filter (fun a : (ZMod p)ˣ => conjIdeal p K q a = Q) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro a _ ha
        exact hc ⟨a, ha⟩
      rw [hempty, Finset.sum_empty]
  let Γ : Kˣ := Units.mk0 (γ : K) (by exact_mod_cast hγ0)
  refine ⟨Γ, ipow_pθ_eq_principalIdeal_of_emultiplicity_fiber p K q hq0 γ hγ0 Γ rfl hall, ?_⟩
  intro a
  have hcopm : ell.Coprime m := (Nat.Prime.coprime_iff_not_dvd hl.out).mpr
    (not_dvd_of_eq_pow_sub_one hell hf rfl)
  obtain ⟨δ, hδ⟩ := exists_integralGaussSum_quotient_power p ell m N K L
    rfl hcopm hpm χ hχp hz γ hγ a
  refine ⟨δ, ?_⟩
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
  change (δ : K) ^ p = (γ : K) ^ (a : ZMod p).val / σ p K a (γ : K)
  exact hδ

end Catalan.Stickelberger
end
end


-- Catalan.Stickelberger.Annihilation
section
noncomputable section
namespace Catalan
open NumberField
open scoped nonZeroDivisors

theorem prime_stickelberger_generator
    (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (I : Ideal (𝓞 K)) (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    (haway : (2 * p : 𝓞 K) ∉ I) (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    ∃ δ : Kˣ, ipow p K (idealUnit K I hI0) (ΘS p K k) = principalIdeal K δ := by
  classical
  have hIprime : I.IsPrime := hI
  have hImax : I.IsMaximal := hI.isMaximal hI0
  obtain ⟨ell, n, hn, hmem, hell, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hellPrime : Fact ell.Prime := ⟨hell⟩
  have hne2 : ell ≠ 2 := by
    intro h
    rw [h, Nat.cast_ofNat] at hmem
    exact haway (I.mul_mem_right (p : 𝓞 K) hmem)
  have hne : ell ≠ p := by
    intro h
    rw [h] at hmem
    exact haway (I.mul_mem_left 2 hmem)
  have hgt : 2 < ell := lt_of_le_of_ne hell.two_le (Ne.symm hne2)
  have hOver : I.LiesOver (Ideal.span {(ell : ℤ)}) := by
    apply (Ideal.liesOver_span_iff hI.ne_top (Nat.prime_iff_prime_int.mp hell)).mpr
    simpa only [map_natCast] using hmem
  obtain ⟨Γ, hΓ, hquot⟩ := Stickelberger.exists_prime_gauss_witnesses p ell K I hgt hne hI0
  by_cases hkeq : k = p
  · exact ⟨Γ, by simpa only [hkeq, ΘS_p] using hΓ⟩
  · have hklt : k < p := lt_of_le_of_ne hkp hkeq
    have hcop : k.Coprime p := (hp.out.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt hk hklt) |>.symm
    let a : (ZMod p)ˣ := ZMod.unitOfCoprime k hcop
    have ha : (a : ZMod p).val = k := by simp [a, ZMod.val_natCast_of_lt hklt]
    obtain ⟨δ, hδ⟩ := hquot a
    exact ⟨δ, by simpa only [ha] using
      theta_principal_of_gauss_quotient p K (idealUnit K I hI0) a Γ δ hΓ hδ⟩

theorem stickelberger_annihilates
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (Θ : R p K) (hΘ : Θ ∈ stickSpan p K) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ γ : Kˣ, ipow p K J Θ = toPrincipalIdeal (𝓞 K) K γ := by
  exact stickelberger_from_primes_away_two_mul p K
    (fun I hI hI0 haway k hk hkp => prime_stickelberger_generator p K I hI hI0 haway k hk hkp)
    Θ hΘ J

end Catalan
end
end


-- Catalan.Wieferich.IdealGenerator
section
noncomputable section
open NumberField
open scoped nonZeroDivisors
namespace Catalan.A1e

lemma exists_unit_mul_of_principalIdeal_eq
    (K : Type*) [Field K] [NumberField K] (x y : Kˣ)
    (h : principalIdeal K x = principalIdeal K y) :
    ∃ e : (𝓞 K)ˣ, x = Units.map (algebraMap (𝓞 K) K).toMonoidHom e * y := by
  have hf : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by
    simpa only [principalIdeal, coe_toPrincipalIdeal] using
      congrArg (fun I : FracIdealUnit K => (I : FracIdeal K)) h.symm
  obtain ⟨e, he⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hf
  refine ⟨e, ?_⟩
  apply Units.ext
  change (x : K) = algebraMap (𝓞 K) K (e : 𝓞 K) * (y : K)
  change (e : 𝓞 K) • (y : K) = (x : K) at he
  rw [Algebra.smul_def] at he
  exact he.symm

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma lambda_stick_generator
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1)
    (T : R p K) (hT : T ∈ stickSpan p K) :
    ∃ (e : (𝓞 K)ˣ) (a : Kˣ),
      upow p K (lambdaUnit p K x hp2) T =
        Units.map (algebraMap (𝓞 K) K).toMonoidHom e * a ^ q := by
  obtain ⟨l, I, hl, hI⟩ := lambda_ideal_pow p q hp.out hq hp2 hq2 x y hx hy h K
  have hlunit : (lambdaUnit p K x hp2 : K) = (l : K) := by
    simpa only [lambdaUnit, Units.val_div_eq_div_val, xmζ, Units.val_mk0] using hl.symm
  have hl0 : l ≠ 0 := by
    intro hzero
    apply (lambdaUnit p K x hp2).ne_zero
    rw [hlunit, hzero]
    rfl
  have hspan0 : (Ideal.span {l} : Ideal (𝓞 K)) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by
    intro hzero
    apply hspan0
    rw [hI, hzero, ← Ideal.zero_eq_bot, zero_pow hq.ne_zero]
  let J := idealUnit K I hI0
  have hLambda : principalIdeal K (lambdaUnit p K x hp2) = J ^ q := by
    rw [← idealUnit_span_eq_principalIdeal l (lambdaUnit p K x hp2) hlunit hspan0]
    apply Units.ext
    simp only [coe_idealUnit, Units.val_pow_eq_pow_val, J]
    rw [hI]
    exact (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K).map_pow I q
  obtain ⟨a, ha⟩ := stickelberger_annihilates p K T hT J
  have heq : principalIdeal K (upow p K (lambdaUnit p K x hp2) T) =
      principalIdeal K (a ^ q) := by
    have hcompat : ipow p K (principalIdeal K (lambdaUnit p K x hp2)) T =
        principalIdeal K (upow p K (lambdaUnit p K x hp2) T) :=
      ipow_principalIdeal p K (lambdaUnit p K x hp2) T
    rw [← hcompat, hLambda, ← zpow_natCast J q, ipow_zpow, ha]
    simp only [zpow_natCast, map_pow]
  obtain ⟨e, he⟩ := exists_unit_mul_of_principalIdeal_eq K _ _ heq
  exact ⟨e, a, he⟩

end Catalan.A1e
end
end


-- Catalan.Wieferich.Minus
section
noncomputable section
open scoped ComplexConjugate
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma kummer_unit_quotient (hp2 : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ n : ℕ, 0 < n ∧
      ((u : K) / ι p K (u : K)) ^ n = 1 := by
  let f : (𝓞 K) →+* (𝓞 K) :=
    RingOfIntegers.mapRingHom (ι p K).toRingEquiv.toRingHom
  let v : (𝓞 K)ˣ := Units.map f.toMonoidHom u
  have hv : (v : K) = ι p K (u : K) := rfl
  have hc : ∀ φ : K →+* ℂ, φ (v : K) = conj (φ (u : K)) := by
    intro φ
    rw [hv]
    exact iota_on_embeddings p K hp2 φ (u : K)
  simpa only [hv] using kronecker_unit_pair u v hc

lemma minus_stick_qth
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1)
    (T : R p K) (hT : T ∈ stickSpan p K) :
    ∃ b : Kˣ, upow p K (xmζ p K x hp2) (minusPart p K T) = b ^ q := by
  obtain ⟨e, a, hgen⟩ := lambda_stick_generator p K q hq hp2 hq2 x y hx hy h T hT
  let d : Kˣ := Units.mk0 (1 - ζ p K)
    (sub_ne_zero.mpr ((ζ_spec p K).ne_one hp.out.one_lt).symm)
  let r₀ : Kˣ := d / actUnit p K (ι p K) d
  have hr₀ : r₀ ^ (2 * p) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    rw [minus_root_quotient p K d rfl]
    rw [(even_two_mul p).neg_pow, mul_comm 2 p, pow_mul, (ζ_spec p K).pow_eq_one, one_pow]
  let eK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom e
  let E : Kˣ := eK / actUnit p K (ι p K) eK
  have hEfin : ∃ n : ℕ, 0 < n ∧ E ^ n = 1 := by
    obtain ⟨n, hn, he⟩ := kummer_unit_quotient p K hp2 e
    refine ⟨n, hn, ?_⟩
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    dsimp only [E]
    rw [Units.val_div_eq_div_val]
    change ((e : K) / ι p K (e : K)) ^ n = 1
    exact he
  have hE : E ^ (2 * p) = 1 := torsion_order_bound p K hp2 E hEfin
  let r : Kˣ := upow p K r₀ T * E
  have hr : r ^ (2 * p) = 1 := by
    dsimp only [r]
    rw [mul_pow, upow_pow_eq_one p K r₀ T (2 * p) hr₀, hE, one_mul]
  have hcop : q.Coprime (2 * p) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      ((Nat.coprime_primes hq hp.out).mpr hpq.symm)
  obtain ⟨c, hc⟩ := qth_root_of_coprime r (2 * p) q hr hcop
  have hxunit : xmζ p K x hp2 = lambdaUnit p K x hp2 * d := by
    change xmζ p K x hp2 = (xmζ p K x hp2 / d) * d
    simp
  have hLambdaMinus : upow p K (lambdaUnit p K x hp2) (minusPart p K T) =
      E * (a / actUnit p K (ι p K) a) ^ q := by
    rw [upow_minusPart_eq, hgen, map_mul, map_pow]
    change (eK * a ^ q) / (actUnit p K (ι p K) eK * (actUnit p K (ι p K) a) ^ q) = _
    rw [mul_div_mul_comm, ← div_pow]
  refine ⟨c * (a / actUnit p K (ι p K) a), ?_⟩
  rw [hxunit, upow_base_mul, hLambdaMinus, upow_minusPart_base, mul_pow, hc]
  change E * (a / actUnit p K (ι p K) a) ^ q * upow p K r₀ T =
    (upow p K r₀ T * E) * (a / actUnit p K (ι p K) a) ^ q
  ac_rfl

end Catalan.A1e
end
end


-- Catalan.Stickelberger.MinusMihailescu
section
noncomputable section
open NumberField
namespace Catalan
variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [hq : Fact q.Prime]

omit hq in
lemma q_smul_mem_mihIdeal (x : ℤ) (hp2 : p ≠ 2) (T : R p K) :
    (q : ℤ) • T ∈ mihIdeal p K q x hp2 := by
  refine ⟨upow p K (xmζ p K x hp2) T, ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  exact (upowAddHom p K (xmζ p K x hp2)).map_nsmul q T

lemma θminus_mem_mihIdeal
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (k : ℕ) :
    θminus p K k ∈ mihIdeal p K q x hp2 := by
  have hpq : p ≠ q := by
    intro he
    subst q
    exact cassels_equal_exponents_false p hp.out hp2 x y hx hy h
  have hgen (j : ℕ) : ΘS p K j ∈ stickSpan p K :=
    Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  change ∃ b : Kˣ, upow p K (xmζ p K x hp2) (θminus p K k) = b ^ q
  rw [θminus_eq_minusPart]
  exact A1e.minus_stick_qth p K q hq.out hp2 hq2 hpq x y hx hy h _
    ((stickSpan p K).sub_mem (hgen _) (hgen _))

lemma small_minus_mem_mihAug
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hsmall : p = 3 ∨ p = 5 ∨ p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1 : R p K) ∈
      mihAug p K q x hp2 := by
  let e : R p K := MonoidAlgebra.single 1 1 - MonoidAlgebra.single (ι p K) 1
  let I := mihIdeal p K q x hp2
  have hθ (k : ℕ) : θminus p K k ∈ I :=
    θminus_mem_mihIdeal p K q hp2 hq2 x y hx hy h k
  have hhalve (h2 : (2 : ℤ) • e ∈ I) : e ∈ I := by
    have hq' : (q : ℤ) • e ∈ I := q_smul_mem_mihIdeal p K q x hp2 e
    obtain ⟨t, ht⟩ := hq.out.odd_of_ne_two hq2
    have hcast : (q : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    have hcoef : ((t : ℤ) + 1) * 2 - (q : ℤ) = 1 := by omega
    have hm := I.sub_mem (I.toAddSubgroup.zsmul_mem h2 ((t : ℤ) + 1)) hq'
    rw [smul_smul, ← sub_smul, hcoef, one_smul] at hm
    exact hm
  have he : e ∈ I := by
    rcases hsmall with hp3 | hp5 | hp7
    · have hm := hθ 1
      rw [θminus_small_three p K hp3] at hm
      simpa only [neg_neg] using I.neg_mem hm
    · have hm := I.add_mem (hθ 1) (hθ 2)
      rw [θminus_small_five p K hp5] at hm
      apply hhalve
      simpa only [neg_smul, neg_neg] using I.neg_mem hm
    · have hm := I.add_mem (hθ 2) (hθ 3)
      rw [θminus_small_seven p K hp7] at hm
      apply hhalve
      simpa only [neg_smul, neg_neg] using I.neg_mem hm
  refine ⟨he, ?_⟩
  simp only [weight_sub, weight_single, sub_self]

lemma small_conductor_aug_witness
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hsmall : p = 3 ∨ p = 5 ∨ p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    ∃ T : R p K, T ∈ mihAug p K q x hp2 ∧ T ≠ 0 ∧ size p K T = 2 := by
  exact ⟨_, small_minus_mem_mihAug p K q hp2 hq2 hsmall x y hx hy h,
    minus_element_ne_zero p K hp2, minus_element_size p K hp2⟩

end Catalan
end
end


-- Catalan.Counting.CoefficientBall
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime]

lemma thetaCombination_mem_mihIdeal
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (c : Fin ((p - 1) / 2) → ℤ) :
    thetaCombination p K c ∈ mihIdeal p K q x hp2 := by
  let I := mihIdeal p K q x hp2
  have hθ (i : Fin ((p - 1) / 2)) :
      θminus p K (i.val + 1) ∈ I := by
    exact θminus_mem_mihIdeal p K q hp2 hq2 x y hx hy h (i.val + 1)
  unfold thetaCombination
  induction (Finset.univ : Finset (Fin ((p - 1) / 2))) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact I.zero_mem
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply I.add_mem
      · exact I.toAddSubgroup.zsmul_mem (hθ i) (c i)
      · exact ih

lemma thetaCombination_mem_augBall
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (r : ℕ) (c : Fin ((p - 1) / 2) → ℤ)
    (hc : ∑ i, |c i| ≤ (r : ℤ)) :
    thetaCombination p K c ∈ augBall p K q x hp2 (((p : ℝ) - 1) * (r : ℝ)) := by
  refine ⟨thetaCombination_mem_mihIdeal p K q hp2 hq2 x y hx hy h c,
    thetaCombination_weight p K c, ?_⟩
  have hsize := thetaCombination_size p K c
  have hsizeR : (size p K (thetaCombination p K c) : ℝ) ≤
      ((((p : ℤ) - 1) * ∑ i, |c i| : ℤ) : ℝ) := by
    exact_mod_cast hsize
  have hcR : ((∑ i, |c i| : ℤ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hc
  have hpR : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have hpR0 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast ((Fact.out : p.Prime).one_lt.le)
    linarith
  have hprod :
      ((((p : ℤ) - 1) * ∑ i, |c i| : ℤ) : ℝ) ≤
        ((p : ℝ) - 1) * (r : ℝ) := by
    calc
      ((((p : ℤ) - 1) * ∑ i, |c i| : ℤ) : ℝ) =
          ((p : ℝ) - 1) * ((∑ i, |c i| : ℤ) : ℝ) := by norm_num
      _ ≤ ((p : ℝ) - 1) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hcR hpR
  exact hsizeR.trans hprod

lemma S_le_card_augBall
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (r : ℕ) :
    S ((p - 1) / 2) r ≤
      (augBall p K q x hp2 (((p : ℝ) - 1) * (r : ℝ))).ncard := by
  let C : Set (Fin ((p - 1) / 2) → ℤ) :=
    {c | ∑ i, |c i| ≤ (r : ℤ)}
  let A : Set (R p K) := augBall p K q x hp2 (((p : ℝ) - 1) * (r : ℝ))
  have hA : A.Finite := finite_aug_ball p K q x hp2 _
  have hC : C.Finite := LatticeCount.finite_lattice_ball ((p - 1) / 2) r
  change C.ncard ≤ A.ncard
  refine Set.ncard_le_ncard_of_injOn (thetaCombination p K) ?_ ?_ hA
  · intro c hc
    exact thetaCombination_mem_augBall p K q hp2 hq2 x y hx hy h r c hc
  · intro c hc d hd hcd
    exact thetaCombination_injective p K hcd

end Catalan
end
end


-- Catalan.Counting.QuotientBall
section
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime]

lemma S_le_card_augBall_quotient
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    S ((p - 1) / 2) (q / (p - 1) ^ 2) ≤
      (augBall p K q x hp2 ((q : ℝ) / ((p : ℝ) - 1))).ncard := by
  refine (S_le_card_augBall p K q hp2 hq2 x y hx hy h _).trans ?_
  apply Set.ncard_le_ncard ?_ (finite_aug_ball p K q x hp2 _)
  intro T hT
  exact ⟨hT.1, hT.2.1, hT.2.2.trans
    (quotient_radius_le p q (Fact.out : p.Prime).one_lt)⟩

lemma q_lt_four_sq_of_aug_card_upper
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp11 : 11 ≤ p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (hcard : (augBall p K q x hp2 ((q : ℝ) / ((p : ℝ) - 1))).ncard ≤ q) :
    q < 4 * (p - 1) ^ 2 := by
  exact q_lt_four_sq_of_lattice_upper p q Fact.out hp11
    ((S_le_card_augBall_quotient p K q hp2 hq2 x y hx hy h).trans hcard)

lemma q_lt_180_of_aug_card_upper
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp7 : p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (hcard : (augBall p K q x hp2 ((q : ℝ) / ((p : ℝ) - 1))).ncard ≤ q) :
    q < 180 := by
  have hs := (S_le_card_augBall_quotient p K q hp2 hq2 x y hx hy h).trans hcard
  rw [hp7] at hs
  norm_num at hs
  exact q_lt_180_of_lattice_upper q hs

lemma q_lt_144_of_aug_card_upper
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp5 : p = 5)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1)
    (hcard : (augBall p K q x hp2 ((q : ℝ) / ((p : ℝ) - 1))).ncard ≤ q) :
    q < 144 := by
  have hs := (S_le_card_augBall_quotient p K q hp2 hq2 x y hx hy h).trans hcard
  rw [hp5] at hs
  norm_num at hs
  exact q_lt_144_of_lattice_upper q hs

end Catalan
end
end


-- Catalan.Counting.SmallBall
section
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime]

lemma augBall_eq_singleton_of_lt_two
    (x : ℤ) (hp2 : p ≠ 2) (r : ℝ) (hr0 : 0 ≤ r) (hr2 : r < 2) :
    augBall p K q x hp2 r = {0} := by
  ext Θ
  constructor
  · intro hΘ
    exact Set.mem_singleton_iff.mpr
      (aug_size_lt_two p K Θ hΘ.2.1 (hΘ.2.2.trans_lt hr2))
  · intro hΘ
    have hΘ0 : Θ = 0 := Set.mem_singleton_iff.mp hΘ
    subst Θ
    exact ⟨(mihIdeal p K q x hp2).zero_mem, weight_zero p K,
      by simpa only [size_zero, Int.cast_zero] using hr0⟩

lemma card_aug_ball_le_of_q_eq_two
    (x : ℤ) (hp2 : p ≠ 2) (hq : q = 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (augBall p K q x hp2 ((2 - ε) * (q : ℝ) / ((p : ℝ) - 1))).ncard ≤ q := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hr0 : 0 ≤ (2 - ε) * (q : ℝ) / ((p : ℝ) - 1) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg q)) (by linarith)
  have hr2 : (2 - ε) * (q : ℝ) / ((p : ℝ) - 1) < 2 := by
    apply (div_lt_iff₀ (show 0 < (p : ℝ) - 1 by linarith)).mpr
    rw [hq]
    norm_num
    nlinarith
  rw [augBall_eq_singleton_of_lt_two p K q x hp2 _ hr0 hr2, Set.ncard_singleton, hq]
  norm_num

end Catalan
end
end


-- Catalan.Height.Basic
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

def logHeight (a : L) : ℝ :=
  (Module.finrank ℚ L : ℝ)⁻¹ *
    ((∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (max (w a) 1)) +
      ∑ᶠ v : FinitePlace L, Real.log (max (v a) 1))

lemma logHeight_eq_normalized (a : L) :
    logHeight a = (Module.finrank ℚ L : ℝ)⁻¹ * Height.logHeight₁ a := by
  unfold logHeight
  rw [NumberField.logHeight₁_eq]
  simp_rw [Real.posLog_eq_log_max_one (apply_nonneg _ _), max_comm]

lemma height_pow (a : L) (n : ℕ) :
    logHeight (a ^ n) = (n : ℝ) * logHeight a := by
  rw [logHeight_eq_normalized, logHeight_eq_normalized, Height.logHeight₁_pow]
  ring

lemma height_inv (a : L) : logHeight a⁻¹ = logHeight a := by
  rw [logHeight_eq_normalized, logHeight_eq_normalized, Height.logHeight₁_inv]

lemma height_sub_le (a b : L) :
    logHeight (a - b) ≤ logHeight a + logHeight b + Real.log 2 := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have h := Height.logHeight₁_sub_le a b
  rw [NumberField.totalWeight_eq_finrank] at h
  have hs := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)
  rw [logHeight_eq_normalized, logHeight_eq_normalized, logHeight_eq_normalized]
  calc
    (↑(Module.finrank ℚ L))⁻¹ * Height.logHeight₁ (a - b) ≤
        (↑(Module.finrank ℚ L))⁻¹ *
          (↑(Module.finrank ℚ L) * Real.log 2 + Height.logHeight₁ a +
            Height.logHeight₁ b) := hs
    _ = (↑(Module.finrank ℚ L))⁻¹ * Height.logHeight₁ a +
        (↑(Module.finrank ℚ L))⁻¹ * Height.logHeight₁ b + Real.log 2 := by
      field_simp
      ring

lemma height_div_le (a b : L) :
    logHeight (a / b) ≤ logHeight a + logHeight b := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have h := Height.logHeight₁_mul_le a b⁻¹
  rw [Height.logHeight₁_inv] at h
  rw [div_eq_mul_inv]
  have hs := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)
  rw [logHeight_eq_normalized, logHeight_eq_normalized, logHeight_eq_normalized]
  simpa [mul_add, mul_assoc, add_assoc] using hs

lemma height_one : logHeight (1 : L) = 0 := by
  rw [logHeight_eq_normalized, Height.logHeight₁_one]
  simp

lemma height_intCast (x : ℤ) (hx : x ≠ 0) :
    logHeight (x : L) = Real.log (|x| : ℝ) := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have hheight :
      Height.logHeight₁ (x : L) = (Module.finrank ℚ L : ℝ) * Real.log (|x| : ℝ) := by
    rw [NumberField.logHeight₁_eq]
    have hpos (w : InfinitePlace L) :
        (w (x : L)).posLog = Real.log (max (w (x : L)) 1) := by
      rw [Real.posLog_eq_log_max_one (apply_nonneg w (x : L)), max_comm]
    have hposf (v : FinitePlace L) :
        (v (x : L)).posLog = Real.log (max (v (x : L)) 1) := by
      rw [Real.posLog_eq_log_max_one (apply_nonneg v (x : L)), max_comm]
    simp_rw [hpos, hposf]
    have harch (w : InfinitePlace L) :
        (w.mult : ℝ) * Real.log (max (w (x : L)) 1) =
          (w.mult : ℝ) * Real.log (|x| : ℝ) := by
      have hcast : (1 : ℝ) ≤ (|x| : ℝ) := by
        exact_mod_cast Int.one_le_abs hx
      rw [NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs, max_eq_left hcast]
    have hfin (v : FinitePlace L) : Real.log (max (v (x : L)) 1) = 0 := by
      have hv : IsNonarchimedean (v : L → ℝ) := NumberField.FinitePlace.add_le v
      have hle : v (x : L) ≤ 1 :=
        hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
      rw [max_eq_right hle, Real.log_one]
    simp_rw [harch]
    rw [finsum_eq_zero_of_forall_eq_zero hfin]
    rw [← Finset.sum_mul]
    have hsum : (∑ w : InfinitePlace L, (w.mult : ℝ)) =
        (Module.finrank ℚ L : ℝ) := by
      rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
    rw [hsum]
    simp
  rw [logHeight_eq_normalized, hheight]
  field_simp

lemma height_root_unity (a : L) (n : ℕ) (hn : 0 < n) (ha : a ^ n = 1) :
    logHeight a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

end Catalan
end
end


-- Catalan.Height.Liouville
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

lemma height_liouville_complex (φ : L →+* ℂ)
    (hφ : (InfinitePlace.mk φ).IsComplex) (a : L) (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ L : ℝ) * logHeight a)) ≤ ‖φ a‖ ^ 2 := by
  classical
  have hlocal : ((InfinitePlace.mk φ).mult : ℝ) *
      Real.posLog ((InfinitePlace.mk φ) a⁻¹) ≤ Height.logHeight₁ a⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have harch : ((InfinitePlace.mk φ).mult : ℝ) *
        Real.posLog ((InfinitePlace.mk φ) a⁻¹) ≤
        ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w a⁻¹) :=
      Finset.single_le_sum (f := fun w : InfinitePlace L =>
        (w.mult : ℝ) * Real.posLog (w a⁻¹))
        (fun w _ => mul_nonneg (Nat.cast_nonneg w.mult) Real.posLog_nonneg)
        (Finset.mem_univ (InfinitePlace.mk φ))
    have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, Real.posLog (v a⁻¹) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    exact harch.trans (le_add_of_nonneg_right hfin)
  rw [hφ.mult_eq_two, Nat.cast_ofNat, InfinitePlace.apply, map_inv₀, norm_inv,
    Height.logHeight₁_inv] at hlocal
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L).ne'
  have hnormalize : (Module.finrank ℚ L : ℝ) * logHeight a = Height.logHeight₁ a := by
    rw [logHeight_eq_normalized, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hlog : Real.log (‖φ a‖⁻¹) ≤ Real.posLog (‖φ a‖⁻¹) := le_max_right _ _
  rw [Real.log_inv] at hlog
  have hlower : -((Module.finrank ℚ L : ℝ) * logHeight a) ≤
      2 * Real.log ‖φ a‖ := by
    rw [hnormalize]
    linarith
  have hφa : φ a ≠ 0 := by
    intro hz
    exact ha (φ.injective (hz.trans (map_zero φ).symm))
  have hnorm : 0 < ‖φ a‖ := norm_pos_iff.mpr hφa
  calc
    Real.exp (-((Module.finrank ℚ L : ℝ) * logHeight a)) ≤
        Real.exp (2 * Real.log ‖φ a‖) := Real.exp_le_exp.mpr hlower
    _ = (Real.exp (Real.log ‖φ a‖)) ^ 2 := by
      simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log ‖φ a‖) 2
    _ = ‖φ a‖ ^ 2 := by rw [Real.exp_log hnorm]

end Catalan
end
end


-- Catalan.Mihailescu.ExpBound
section
namespace Catalan

lemma expm1_seven_fifths (z : ℂ) (hz : ‖z‖ ≤ Real.pi / 5) :
    ‖Complex.exp z - 1‖ ≤ (7 / 5 : ℝ) * ‖z‖ := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr : ‖z‖ ≤ (63 / 100 : ℝ) := by
    have hpi := Real.pi_lt_d2
    linarith
  have hr1 : ‖z‖ ≤ 1 := by linarith
  have ht := Complex.exp_bound (x := z) hr1 (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hpoly : ‖z + z ^ 2 / 2 + z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 2 / 2 + ‖z‖ ^ 3 / 6 := by
    calc
      ‖z + z ^ 2 / 2 + z ^ 3 / 6‖ ≤ ‖z + z ^ 2 / 2‖ + ‖z ^ 3 / 6‖ :=
        norm_add_le _ _
      _ ≤ (‖z‖ + ‖z ^ 2 / 2‖) + ‖z ^ 3 / 6‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by norm_num [norm_div, norm_pow]
  have htotal : ‖Complex.exp z - 1‖ ≤
      ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ +
        ‖z + z ^ 2 / 2 + z ^ 3 / 6‖ := by
    have h := norm_add_le (Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6))
      (z + z ^ 2 / 2 + z ^ 3 / 6)
    convert h using 1
    congr 1
    ring
  have hpow (n : ℕ) : ‖z‖ ^ (n + 1) ≤ ‖z‖ * (63 / 100 : ℝ) ^ n := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr n) hr0
  have h2 := hpow 1
  have h3 := hpow 2
  have h4 := hpow 3
  norm_num at h2 h3 h4
  nlinarith

end Catalan
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.AdditiveEquiv
section
namespace LocalFieldTheory

noncomputable section

universe u

def additiveEquivOfMulEquiv {A B : Type u} [Group A] [Group B] (e : A ≃* B) :
    Additive A ≃+ Additive B where
  toFun := fun a => Additive.ofMul (e (Additive.toMul a))
  invFun := fun b => Additive.ofMul (e.symm (Additive.toMul b))
  left_inv := by
    intro a
    simp
  right_inv := by
    intro b
    simp
  map_add' := by
    intro a b
    ext
    exact e.map_mul _ _

end
end LocalFieldTheory
end

