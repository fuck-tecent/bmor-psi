import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.UnsignedPrimeMass
import Mathlib.Combinatorics.Pigeonhole
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCharacterReal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedKernelCharacter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelPoisson

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PrimeDivisorMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem prime_log_weight_le_one (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 1 ≤ s) :
    Real.log p / (p : ℝ) ^ s ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow := Real.self_le_rpow_of_one_le hp1 hs
  have hpows : 0 < (p : ℝ) ^ s := Real.rpow_pos_of_pos hp0 _
  apply (div_le_one hpows).mpr
  have hlog := Real.log_le_sub_one_of_pos hp0
  linarith


theorem prime_divisor_mass_bound (P : Finset ℕ) (D Y : ℕ) (s : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hD : 0 < D) (hY : 0 < Y) (hs : 1 ≤ s) :
    (∑ p ∈ P.filter (fun p => p ∣ D), Real.log p / (p : ℝ) ^ s) ≤
      Y + Real.log D / Y := by
  let A := P.filter fun p => p ∣ D
  let U := A.filter fun p => p ≤ Y
  let V := A.filter fun p => ¬ p ≤ Y
  have hsplit : (∑ p ∈ A, Real.log p / (p : ℝ) ^ s) =
      (∑ p ∈ U, Real.log p / (p : ℝ) ^ s) + ∑ p ∈ V, Real.log p / (p : ℝ) ^ s := by
    exact (Finset.sum_filter_add_sum_filter_not A (fun p => p ≤ Y) _).symm
  have hUsub : U ⊆ Finset.Icc 1 Y := by
    intro p hp
    obtain ⟨hpA, hpY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(hP p (Finset.mem_filter.mp hpA).1).one_lt.le, hpY⟩
  have hUcard : U.card ≤ Y := by
    have hc := Finset.card_le_card hUsub
    simpa using hc
  have hUsum : (∑ p ∈ U, Real.log p / (p : ℝ) ^ s) ≤ Y := by
    calc
      _ ≤ ∑ p ∈ U, (1 : ℝ) := Finset.sum_le_sum (by
        intro p hp
        exact prime_log_weight_le_one p (hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) s hs)
      _ = U.card := by simp
      _ ≤ Y := by exact_mod_cast hUcard
  have hVterm (p : ℕ) (hp : p ∈ V) : Real.log p / (p : ℝ) ^ s ≤ Real.log p / Y := by
    obtain ⟨hpA, hpY⟩ := Finset.mem_filter.mp hp
    have hprime := hP p (Finset.mem_filter.mp hpA).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    have hpow := Real.self_le_rpow_of_one_le hp1 hs
    have hYp0 : (Y : ℝ) ≤ p := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hpY))
    have hYp : (Y : ℝ) ≤ (p : ℝ) ^ s := hYp0.trans hpow
    exact div_le_div_of_nonneg_left (Real.log_nonneg hp1) (by exact_mod_cast hY) hYp
  have hVlog : (∑ p ∈ V, Real.log p) ≤ Real.log D :=
    sum_log_prime_divisors_le V hD
      (by intro p hp; exact hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (by intro p hp; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have hVsum : (∑ p ∈ V, Real.log p / (p : ℝ) ^ s) ≤ Real.log D / Y := by
    calc
      _ ≤ ∑ p ∈ V, Real.log p / Y := Finset.sum_le_sum hVterm
      _ = (∑ p ∈ V, Real.log p) / Y := by rw [Finset.sum_div]
      _ ≤ Real.log D / Y := div_le_div_of_nonneg_right hVlog (Nat.cast_nonneg Y)
  change (∑ p ∈ A, Real.log p / (p : ℝ) ^ s) ≤ _
  rw [hsplit]
  exact add_le_add hUsum hVsum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/UniformDenominatorLifts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem exists_uniform_denominator_lifts (P : Finset ℕ) {k : ℕ}
    (E : Finset (Fin k ↪ P)) (Amax H : ℕ) (hAmax : 0 < Amax) (t : ℕ → ℤ)
    (hlift : ∀ e ∈ E, ∃ a ∈ Finset.Icc 1 Amax,
      ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
        ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1) :
    ∃ a ∈ Finset.Icc 1 Amax, ∃ E' : Finset (Fin k ↪ P), E' ⊆ E ∧
      (E.card : ℝ) / Amax ≤ E'.card ∧
      ∀ e ∈ E', ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
        ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1 := by
  choose a ha h using fun e : E => hlift e.1 e.2
  let D := Finset.Icc 1 Amax
  let f : E → D := fun e => ⟨a e, ha e⟩
  let : Nonempty D := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hAmax⟩⟩⟩
  have hcard : Fintype.card D = Amax := by simp [D]
  have hcount : Fintype.card D • ((E.card : ℝ) / Amax) ≤ (Fintype.card E : ℝ) := by
    rw [hcard, nsmul_eq_mul, Fintype.card_coe]
    have hA0 : (Amax : ℝ) ≠ 0 := by exact_mod_cast hAmax.ne'
    rw [mul_div_cancel₀ _ hA0]
  obtain ⟨d, hd⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card f hcount
  let T := (Finset.univ : Finset E).filter fun e => f e = d
  let E' := T.image Subtype.val
  have hE' : E' ⊆ E := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact e'.2
  have hsize : (E.card : ℝ) / Amax ≤ (E'.card : ℝ) := by
    have hc : E'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [hc]
    exact hd
  refine ⟨d.1, d.2, E', hE', hsize, ?_⟩
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  have heq : a e' = d.1 := congrArg Subtype.val (Finset.mem_filter.mp he').2
  simpa only [heq] using h e'


theorem exists_commonCenter_of_bounded_denominators (P : Finset ℕ)
    (t : ℕ → ℤ) (k d K H Z Amax : ℕ) (hd : d ≤ k + 1)
    (A V : ℝ) (hA : 0 < A) (hV : 0 < V) (hZ : 0 < Z) (hAmax : 0 < Amax)
    (hprime : ∀ p ∈ P, p.Prime) (hap : ∀ p ∈ P, Amax < p)
    (hmin : ∀ p ∈ P, Z ≤ p) (hlog : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hbudget : Real.log (2 * (H : ℝ)) < (K + 1 : ℕ) * V)
    (hsmall : 2 * K * (P.card : ℝ) ≤ A ^ 2)
    (E : Finset (Fin (k + 1) ↪ P))
    (hlift : ∀ e ∈ E, ∃ a ∈ Finset.Icc 1 Amax,
      ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1),
        ∀ i, ((e i).1 : ℤ) ∣ n - (a : ℤ) * t (e i).1)
    (hpositive : 0 < (E.card : ℝ) / Amax -
      A ^ d * liftMomentUpper P.card (k + 1 - d) H Z) :
    ∃ a ∈ Finset.Icc 1 Amax,
      ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1), ∃ h : ℤ, ∃ m : ℕ,
        0 < m ∧ m ≤ Amax ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
        A ≤ ((matchingPrimes P a t n).card : ℝ) ∧
        (E.card : ℝ) / Amax - A ^ d * liftMomentUpper P.card (k + 1 - d) H Z ≤
          2 * P.card * ((matchingPrimes P a t n).card : ℝ) ^ k ∧
        ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
          let _ : Fact p.Prime := ⟨hprime p (Finset.mem_filter.mp hp).1⟩
          (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  obtain ⟨a, ha, E', _, hsize, hlift'⟩ :=
    exists_uniform_denominator_lifts P E Amax H hAmax t hlift
  have ha' := Finset.mem_Icc.mp ha
  have hpositive' : 0 < (E'.card : ℝ) -
      A ^ d * liftMomentUpper P.card (k + 1 - d) H Z := by linarith
  obtain ⟨n, hn, h, m, hm, hma, hcop, hbound, hlarge, hmoment, hcenters⟩ :=
    exists_commonCenter_of_tuple_lifts P a (by omega) t k d K H Z hd A V hA hV hZ
      hprime (fun p hp => ha'.2.trans_lt (hap p hp)) hmin hlog hbudget hsmall E' hlift' hpositive'
  exact ⟨a, ha, n, hn, h, m, hm, hma.trans ha'.2, hcop, hbound, hlarge,
    (by linarith), hcenters⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/ConductorKernelCandidates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical


def conductorKernelCandidates (q : ℕ) : Finset ℤ :=
  ((Finset.Icc 1 8).product quadraticSigns).image
    (fun z : ℕ × ℤ => z.2 * (q / z.1 : ℕ))

theorem conductorKernelCandidates_card (q : ℕ) :
    (conductorKernelCandidates q).card ≤ 32 := by
  calc
    _ ≤ ((Finset.Icc 1 8).product quadraticSigns).card := Finset.card_image_le
    _ = 32 := by norm_num [quadraticSigns]


theorem mem_conductorKernelCandidates (d : ℤ) (q N : ℕ)
    (hN : 0 < N) (hq : 0 < q) (hNq : N ∣ q) (hbound : q ≤ 8 * N)
    (hd : d.natAbs = N ∨ d.natAbs = 2 * N) :
    d ∈ conductorKernelCandidates q := by
  obtain ⟨k, hk⟩ := hNq
  have hkpos : 0 < k := by nlinarith
  have hk8 : k ≤ 8 := by nlinarith
  have hqN : q / k = N := by
    rw [hk, Nat.mul_div_cancel N hkpos]
  have hsign : (d.natAbs : ℤ) = d ∨ -(d.natAbs : ℤ) = d := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 d with hp | hn
    · exact Or.inl (abs_of_nonneg hp)
    · exact Or.inr (by rw [abs_of_nonpos hn, neg_neg])
  have hmem (c : ℤ) (hc : c ∈ quadraticSigns) (hcd : c * (N : ℤ) = d) :
      d ∈ conductorKernelCandidates q := by
    apply Finset.mem_image.mpr
    refine ⟨(k, c), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, hk8⟩, hc⟩, ?_⟩
    simpa only [hqN] using hcd
  rcases hd with hd | hd <;> rcases hsign with hs | hs
  · exact hmem 1 (by simp [quadraticSigns]) (by simpa [hd] using hs)
  · exact hmem (-1) (by simp [quadraticSigns]) (by simpa [hd] using hs)
  · exact hmem 2 (by simp [quadraticSigns]) (by simpa [hd] using hs)
  · exact hmem (-2) (by simp [quadraticSigns]) (by simpa [hd] using hs)

def largeConductorKernelCandidates (q : ℕ) : Finset ℤ :=
  (conductorKernelCandidates q).filter fun d => q ≤ 4 * d.natAbs

theorem largeConductorKernelCandidates_card (q : ℕ) :
    (largeConductorKernelCandidates q).card ≤ 32 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (conductorKernelCandidates_card q)

theorem mem_largeConductorKernelCandidates (d : ℤ) (q N : ℕ)
    (hN : 0 < N) (hq : 0 < q) (hNq : N ∣ q) (hbound : q ≤ 8 * N)
    (hd : d.natAbs = N ∨ d.natAbs = 2 * N) (hqd : q ≤ 4 * d.natAbs) :
    d ∈ largeConductorKernelCandidates q :=
  Finset.mem_filter.mpr ⟨mem_conductorKernelCandidates d q N hN hq hNq hbound hd, hqd⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/LargeKernelPopulationDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem eventual_large_kernel_population_decay (η ε a : ℝ)
    (hη : 0 < η) (hηU : η ≤ 1 / 1000) (_hε : 0 ≤ ε) (hεη : ε ≤ η / 100)
    (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℤ) (f : ℤ → ℤ) (root : ℤ → ℕ)
      (m : ℕ) (h : ℤ),
      0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
      ((S.image f).card : ℝ) ≤ Real.exp (3 * ε * L) →
      (∀ x ∈ S, f x * (root x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
      ((S.filter fun x => Real.exp (η * L) < |(f x : ℝ)|).card : ℝ) ≤
        a * Real.exp (L / 2) / L ^ 6 := by
  obtain ⟨C, hC, hbound⟩ := exists_large_kernel_discard_bound
  have hp := ((isLittleO_pow_exp_pos_mul_atTop 6 (show 0 < η / 4 by positivity)).const_mul_left
    (2 * C / a)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with L hpoly hL S f root m h hm hmU hred hcount hroot hspan
  have hLpos : 0 < L := by linarith
  have hb := hbound S f root m h (Real.exp L) (Real.exp (η * L)) hm
    (Real.exp_nonneg _) (Real.exp_pos _) hred hroot hspan
  have hmain : Real.sqrt (Real.exp L / Real.exp (η * L)) = Real.exp ((1 - η) * L / 2) := by
    rw [← Real.exp_sub]
    have he : Real.exp (L - η * L) = (Real.exp ((1 - η) * L / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    rw [he, Real.sqrt_sq (Real.exp_nonneg _)]
  have hmroot : Real.sqrt (m : ℝ) ≤ Real.exp (η * L / 2) := by
    have hh := Real.sqrt_le_sqrt hmU
    have he : Real.exp (η * L) = (Real.exp (η * L / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    rwa [he, Real.sqrt_sq (Real.exp_nonneg _)] at hh
  have hfirst : Real.exp (3 * ε * L) * Real.exp ((1 - η) * L / 2) ≤
      Real.exp ((1 / 2 - η / 4) * L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ η / 100 - ε by linarith) hLpos.le]
  have hsecond : Real.exp (3 * ε * L) * Real.exp (η * L / 2) ≤
      Real.exp ((1 / 2 - η / 4) * L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : 3 * ε + η / 2 ≤ 1 / 2 - η / 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hh hLpos.le]
  have hdecay : 2 * C * Real.exp ((1 / 2 - η / 4) * L) ≤ a * Real.exp (L / 2) / L ^ 6 := by
    have hp' : (2 * C / a) * L ^ 6 ≤ Real.exp (η / 4 * L) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * C / a) * L ^ 6),
        abs_of_pos (Real.exp_pos _), one_mul] using hpoly
    apply (le_div_iff₀ (pow_pos hLpos 6)).mpr
    have hp'' : 2 * C * L ^ 6 ≤ a * Real.exp (η / 4 * L) := by
      have hh : (2 * C * L ^ 6) / a ≤ Real.exp (η / 4 * L) := by
        simpa only [div_mul_eq_mul_div] using hp'
      nlinarith only [(div_le_iff₀ ha).mp hh]
    have hx := mul_le_mul_of_nonneg_right hp'' (Real.exp_nonneg ((1 / 2 - η / 4) * L))
    have he : Real.exp (η / 4 * L) * Real.exp ((1 / 2 - η / 4) * L) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ = (2 * C * L ^ 6) * Real.exp ((1 / 2 - η / 4) * L) := by ring
      _ ≤ (a * Real.exp (η / 4 * L)) * Real.exp ((1 / 2 - η / 4) * L) := hx
      _ = _ := by rw [mul_assoc, he]
  calc
    _ ≤ (S.image f).card * (C * (Real.sqrt (Real.exp L / Real.exp (η * L)) + Real.sqrt m)) := hb
    _ ≤ Real.exp (3 * ε * L) * (C * (Real.exp ((1 - η) * L / 2) + Real.exp (η * L / 2))) := by
      rw [hmain]
      exact mul_le_mul hcount (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmroot) hC.le)
        (by positivity) (by positivity)
    _ ≤ 2 * C * Real.exp ((1 / 2 - η / 4) * L) := by
      have hh₁ := mul_le_mul_of_nonneg_left hfirst hC.le
      have hh₂ := mul_le_mul_of_nonneg_left hsecond hC.le
      nlinarith only [hh₁, hh₂]
    _ ≤ _ := hdecay

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PopulatedKernelSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem small_kernel_fibers_card (S : Finset ℤ) (f : ℤ → ℤ) (Q : ℕ) :
    (S.filter fun x => (S.filter fun y => f y = f x).card < Q).card ≤
      (S.image f).card * Q := by
  let R := S.filter fun x => (S.filter fun y => f y = f x).card < Q
  have hsub : R ⊆ S := Finset.filter_subset _ _
  have hf (u : ℤ) (hu : u ∈ R.image f) :
      (R.filter fun x => f x = u).card ≤ Q := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
      (Nat.le_of_lt (Finset.mem_filter.mp hx).2)
  calc
    R.card = ∑ u ∈ R.image f, (R.filter fun x => f x = u).card :=
      Finset.card_eq_sum_card_image f R
    _ ≤ ∑ _u ∈ R.image f, Q := Finset.sum_le_sum hf
    _ = (R.image f).card * Q := by simp
    _ ≤ (S.image f).card * Q := Nat.mul_le_mul_right Q
      (Finset.card_le_card (Finset.image_subset_image hsub))

def populatedKernelPoints (S : Finset ℤ) (f : ℤ → ℤ) (A : ℤ → Prop)
    [DecidablePred A] (Q : ℕ) : Finset ℤ :=
  S.filter fun x => A (f x) ∧ Q ≤ (S.filter fun y => f y = f x).card

theorem populatedKernelPoints_subset (S : Finset ℤ) (f : ℤ → ℤ) (A : ℤ → Prop)
    [DecidablePred A] (Q : ℕ) : populatedKernelPoints S f A Q ⊆ S :=
  Finset.filter_subset _ _

theorem populatedKernelPoints_loss (S : Finset ℤ) (f : ℤ → ℤ) (A : ℤ → Prop)
    [DecidablePred A] (Q : ℕ) :
    S.card ≤ (populatedKernelPoints S f A Q).card +
      (S.filter fun x => ¬ A (f x)).card + (S.image f).card * Q := by
  let B := S.filter fun x => ¬ A (f x)
  let D := S.filter fun x => (S.filter fun y => f y = f x).card < Q
  have hcover : S ⊆ populatedKernelPoints S f A Q ∪ B ∪ D := by
    intro x hx
    by_cases ha : A (f x)
    · by_cases hq : Q ≤ (S.filter fun y => f y = f x).card
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hx, ha, hq⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ha⟩))
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard' := Finset.card_union_le (populatedKernelPoints S f A Q) B
  have hd := small_kernel_fibers_card S f Q
  dsimp only [B, D] at hcard hcard'
  omega

theorem populatedKernelPoints_fiber (S : Finset ℤ) (f : ℤ → ℤ) (A : ℤ → Prop)
    [DecidablePred A] (Q : ℕ) {u : ℤ} (hu : u ∈ (populatedKernelPoints S f A Q).image f) :
    A u ∧ Q ≤ (S.filter fun y => f y = u).card ∧
      ((populatedKernelPoints S f A Q).filter fun y => f y = u) =
        (S.filter fun y => f y = u) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hxS, ha, hq⟩ := Finset.mem_filter.mp hx
  refine ⟨ha, hq, ?_⟩
  ext y
  simp only [populatedKernelPoints, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hy, heq⟩
    exact ⟨⟨hy, by simpa only [heq] using ha, by simpa only [heq] using hq⟩, heq⟩

theorem exists_nonexceptional_endpoint_pair (S T : Finset ℤ) (f g : ℤ → ℤ)
    (E : ℤ → Prop) [DecidablePred E] (M : ℝ)
    (hbad : (((S.product T).filter fun z => E (f z.1 * g z.2)).card : ℝ) ≤ M)
    (hlarge : M < (S.card : ℝ) * T.card) :
    ∃ x ∈ S, ∃ y ∈ T, ¬ E (f x * g y) := by
  by_contra! hn
  have heq : (S.product T).filter (fun z => E (f z.1 * g z.2)) = S.product T := by
    apply Finset.filter_true_of_mem
    intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    exact hn z.1 hx z.2 hy
  rw [heq, Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul] at hbad
  exact (not_lt_of_ge hbad) hlarge


theorem exists_populated_kernel_pair (S T : Finset ℤ) (f g : ℤ → ℤ)
    (A B : ℤ → Prop) [DecidablePred A] [DecidablePred B] (Q : ℕ)
    (E : ℤ → Prop) [DecidablePred E] (M : ℝ)
    (hbad : (((S.product T).filter fun z => E (f z.1 * g z.2)).card : ℝ) ≤ M)
    (hlarge : M < ((populatedKernelPoints S f A Q).card : ℝ) *
      (populatedKernelPoints T g B Q).card) :
    ∃ u ∈ S.image f, ∃ v ∈ T.image g, A u ∧ B v ∧ ¬ E (u * v) ∧
      Q ≤ (S.filter fun x => f x = u).card ∧ Q ≤ (T.filter fun y => g y = v).card := by
  let U := populatedKernelPoints S f A Q
  let V := populatedKernelPoints T g B Q
  have hex : ∃ z ∈ U.product V, ¬ E (f z.1 * g z.2) := by
    by_contra! hn
    have hsub : U.product V ⊆ (S.product T).filter fun z => E (f z.1 * g z.2) := by
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨populatedKernelPoints_subset S f A Q hx, populatedKernelPoints_subset T g B Q hy⟩,
        hn z hz⟩
    have hc : (U.card : ℝ) * V.card ≤
        (((S.product T).filter fun z => E (f z.1 * g z.2)).card : ℝ) := by
      have hcN : U.card * V.card ≤
          ((S.product T).filter fun z => E (f z.1 * g z.2)).card := by
        simpa only [Finset.product_eq_sprod, Finset.card_product] using Finset.card_le_card hsub
      exact_mod_cast hcN
    exact (not_lt_of_ge (hc.trans hbad)) hlarge
  obtain ⟨⟨x, y⟩, hxy, hout⟩ := hex
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  have hfx := populatedKernelPoints_fiber S f A Q (Finset.mem_image_of_mem f hx)
  have hgy := populatedKernelPoints_fiber T g B Q (Finset.mem_image_of_mem g hy)
  exact ⟨f x, Finset.mem_image_of_mem f (populatedKernelPoints_subset S f A Q hx),
    g y, Finset.mem_image_of_mem g (populatedKernelPoints_subset T g B Q hy),
    hfx.1, hgy.1, hout, hfx.2.1, hgy.2.1⟩

end Ostmann

end OAI

end
