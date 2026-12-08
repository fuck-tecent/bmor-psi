import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2

/-
Polynomial congruence root-count bound and uniform singular-series tail bound
for P(m) = a m^2 + b m + c (a >= 1), adapted from
Conjectures.Goldbach.SingleNMajorMainAndSieveL2 and
Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh.
-/

open MeasureTheory Filter Topology
open scoped Real

namespace Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail

noncomputable section

def polyVal (a : ℕ) (b c : ℤ) (m : ℕ) : ℤ :=
  (a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c

def polyShiftK (a : ℕ) (b c : ℤ) (K m : ℕ) : ℕ :=
  ((K : ℤ) - polyVal a b c m).toNat

def singTerm (u r : ℕ) : ℝ :=
  if ¬ 2 ∣ r then
    2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
      (∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
        (if d ∣ u then (d : ℝ) else 0))
  else 0

/-! ### Polynomial congruence root count mod squarefree `d` -/

def polyRootCount (a : ℕ) (b c : ℤ) (K d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => (d : ℤ) ∣ polyVal a b c x - (K : ℤ))).card

private lemma polyRootCount_one (a : ℕ) (b c : ℤ) (K : ℕ) :
    polyRootCount a b c K 1 = 1 := by
  simp [polyRootCount]

private lemma polyRootCount_eq_zmod_card (a : ℕ) (b c : ℤ) (K d : ℕ) [NeZero d] :
    polyRootCount a b c K d =
      (Finset.univ.filter (fun x : ZMod d =>
        (a : ZMod d) * x ^ 2 + (b : ZMod d) * x + ((c - (K : ℤ) : ℤ) : ZMod d) = 0)).card := by
  unfold polyRootCount
  refine Finset.card_bij (fun x _ => (x : ZMod d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : ((polyVal a b c x - (K : ℤ) : ℤ) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd
    unfold polyVal at h0
    push_cast at h0 ⊢
    linear_combination h0
  · intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have h1 : x ≡ y [MOD d] := (ZMod.natCast_eq_natCast_iff x y d).mp hxy
    exact Nat.ModEq.eq_of_lt_of_lt h1 hx' hy'
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold polyVal
    push_cast at hy' ⊢
    rw [ZMod.natCast_zmod_val]
    linear_combination hy'

private lemma polyRootCount_prime_le_two_of_not_dvd (a : ℕ) (b c : ℤ) (K p : ℕ)
    (hp : p.Prime) (hndvd : ¬ p ∣ a) :
    polyRootCount a b c K p ≤ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [polyRootCount_eq_zmod_card]
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff a p).mp h0)
  set S := Finset.univ.filter (fun x : ZMod p =>
    (a : ZMod p) * x ^ 2 + (b : ZMod p) * x + ((c - (K : ℤ) : ℤ) : ZMod p) = 0)
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_eq : (a : ZMod p) * x₀ ^ 2 + (b : ZMod p) * x₀ + ((c - (K : ℤ) : ℤ) : ZMod p) = 0 :=
      (Finset.mem_filter.mp hx₀).2
    have hsub : S ⊆ ({x₀, -x₀ - (b : ZMod p) / (a : ZMod p)} : Finset (ZMod p)) := by
      intro x hx
      have hx_eq : (a : ZMod p) * x ^ 2 + (b : ZMod p) * x + ((c - (K : ℤ) : ℤ) : ZMod p) = 0 :=
        (Finset.mem_filter.mp hx).2
      have hfac : (x - x₀) * ((a : ZMod p) * (x + x₀) + (b : ZMod p)) = 0 := by
        linear_combination hx_eq - hx₀_eq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · have hx2 : x = -x₀ - (b : ZMod p) / (a : ZMod p) := by
          have : (a : ZMod p) * x = -((a : ZMod p) * x₀ + (b : ZMod p)) := by linear_combination h2
          field_simp [ha0]
          linear_combination this
        simp [hx2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma polyRootCount_prime_le_self (a : ℕ) (b c : ℤ) (K p : ℕ) :
    polyRootCount a b c K p ≤ p := by
  unfold polyRootCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private lemma polyRootCount_mul (a : ℕ) (b c : ℤ) (K d₁ d₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : d₁.Coprime d₂) :
    polyRootCount a b c K (d₁ * d₂) = polyRootCount a b c K d₁ * polyRootCount a b c K d₂ := by
  haveI : NeZero d₁ := ⟨hd₁.ne'⟩
  haveI : NeZero d₂ := ⟨hd₂.ne'⟩
  haveI : NeZero (d₁ * d₂) := ⟨(Nat.mul_pos hd₁ hd₂).ne'⟩
  rw [polyRootCount_eq_zmod_card, polyRootCount_eq_zmod_card, polyRootCount_eq_zmod_card,
    ← Finset.card_product]
  let eCR := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => eCR x) ?_ ?_ ?_
  · intro x hx
    have hxeq := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hmap := congrArg eCR hxeq
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_zero] at hmap
    exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩, ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
  · intro x _ y _ hxy; exact eCR.injective hxy
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨eCR.symm p, ?_, eCR.apply_symm_apply p⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply eCR.injective
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_zero, eCR.apply_symm_apply]
    exact Prod.ext hp.1.2 hp.2.2

private lemma polyRootCount_eq_prod_primes (a : ℕ) (b c : ℤ) (K d : ℕ)
    (hd0 : 0 < d) (hsq : Squarefree d) :
    polyRootCount a b c K d = ∏ p ∈ d.primeFactors, polyRootCount a b c K p := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  have hmain : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      polyRootCount a b c K (∏ p ∈ s, p) = ∏ p ∈ s, polyRootCount a b c K p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [polyRootCount_one]
    | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hall q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp : q.Prime := hs q hq
        exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
          hps ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd ▸ hq)
      have hprod_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
      rw [polyRootCount_mul a b c K p _ hp.pos hprod_pos hcop, ih hs]
  conv_lhs => rw [← hprod]
  exact hmain d.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma prod_primes_dvd_of_forall_dvd {a : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ a) :
    (∏ p ∈ s, p) ∣ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    rw [Finset.prod_insert hpt]
    have hp := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime ∧ q ∣ a := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ t, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp := (ht q hq).1
      exact hp.1.coprime_iff_not_dvd.mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp.1 hqp).mp hdvd ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih ht)

lemma polyRootCount_le_a_mul_two_pow (a : ℕ) (b c : ℤ) (ha : 1 ≤ a) (K d : ℕ)
    (hd0 : 0 < d) (hsq : Squarefree d) :
    polyRootCount a b c K d ≤ a * 2 ^ d.primeFactors.card := by
  rw [polyRootCount_eq_prod_primes a b c K d hd0 hsq]
  rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun p => p ∣ a)]
  have h1 : ∏ p ∈ d.primeFactors.filter (fun p => p ∣ a), polyRootCount a b c K p ≤ a := by
    calc ∏ p ∈ d.primeFactors.filter (fun p => p ∣ a), polyRootCount a b c K p
        ≤ ∏ p ∈ d.primeFactors.filter (fun p => p ∣ a), p :=
          Finset.prod_le_prod' fun p _ => polyRootCount_prime_le_self a b c K p
      _ ≤ a := Nat.le_of_dvd ha (prod_primes_dvd_of_forall_dvd fun p hp =>
          ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
  have h2 : ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ a), polyRootCount a b c K p ≤
      2 ^ d.primeFactors.card := by
    calc ∏ p ∈ d.primeFactors.filter (fun p => ¬ p ∣ a), polyRootCount a b c K p
        ≤ ∏ _p ∈ d.primeFactors.filter (fun p => ¬ p ∣ a), 2 :=
          Finset.prod_le_prod' fun p hp =>
            polyRootCount_prime_le_two_of_not_dvd a b c K p
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
      _ = 2 ^ (d.primeFactors.filter (fun p => ¬ p ∣ a)).card := Finset.prod_const 2
      _ ≤ 2 ^ d.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_filter_le _ _)
  exact Nat.mul_le_mul h1 h2

lemma card_Icc_poly_dvd_le (a : ℕ) (b c : ℤ) (ha : 1 ≤ a) (M K d : ℕ)
    (hd : 0 < d) (hsq : Squarefree d)
    (hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m) :
    ((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card ≤
      (M / d + 1) * (a * 2 ^ d.primeFactors.card) := by
  set R := (Finset.range d).filter (fun x => (d : ℤ) ∣ polyVal a b c x - (K : ℤ))
  have hsub : (Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m) ⊆
      R.biUnion (fun r => (Finset.Icc 1 M).filter (fun m => Nat.mod m d = Nat.mod r d)) := by
    intro m hm
    obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hm
    have hnonneg : 0 ≤ (K : ℤ) - polyVal a b c m := hpos m hIcc
    have hzdvd : (d : ℤ) ∣ polyVal a b c m - (K : ℤ) := by
      obtain ⟨t, ht⟩ := hdvd
      have hcast : ((polyShiftK a b c K m : ℕ) : ℤ) = (K : ℤ) - polyVal a b c m :=
        Int.toNat_of_nonneg hnonneg
      refine ⟨-(t : ℤ), ?_⟩
      have ht' : ((polyShiftK a b c K m : ℕ) : ℤ) = (d : ℤ) * (t : ℤ) := by exact_mod_cast ht
      linarith
    apply Finset.mem_biUnion.mpr
    refine ⟨Nat.mod m d, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt m hd), ?_⟩
      have hmr : (d : ℤ) ∣ (m : ℤ) - ((Nat.mod m d : ℕ) : ℤ) := by
        refine ⟨((m / d : ℕ) : ℤ), ?_⟩
        have hdm : d * (m / d) + Nat.mod m d = m := Nat.div_add_mod m d
        have hdmz : (d : ℤ) * ((m / d : ℕ) : ℤ) + ((Nat.mod m d : ℕ) : ℤ) = (m : ℤ) := by
          exact_mod_cast hdm
        linarith
      have hdiff : (d : ℤ) ∣ polyVal a b c m - polyVal a b c (Nat.mod m d) := by
        obtain ⟨q, hq⟩ := hmr
        refine ⟨q * ((a : ℤ) * ((m : ℤ) + ((Nat.mod m d : ℕ) : ℤ)) + b), ?_⟩
        unfold polyVal
        linear_combination ((a : ℤ) * ((m : ℤ) + ((Nat.mod m d : ℕ) : ℤ)) + b) * hq
      have hsub_dvd := dvd_sub hzdvd hdiff
      have hrew : (polyVal a b c m - (K : ℤ)) - (polyVal a b c m - polyVal a b c (Nat.mod m d)) =
          polyVal a b c (Nat.mod m d) - (K : ℤ) := by ring
      rwa [hrew] at hsub_dvd
    · rw [Finset.mem_filter]
      exact ⟨hIcc, (Nat.mod_mod m d).symm⟩
  calc ((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card
      ≤ (R.biUnion (fun r => (Finset.Icc 1 M).filter (fun m => Nat.mod m d = Nat.mod r d))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R, ((Finset.Icc 1 M).filter (fun m => Nat.mod m d = Nat.mod r d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R, (M / d + 1) := Finset.sum_le_sum fun r _ =>
        SingleNMajorMainAndSieveL2Aux.card_Icc_mod_eq_le M d r hd
    _ = R.card * (M / d + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (M / d + 1) * polyRootCount a b c K d := by rw [mul_comm]; rfl
    _ ≤ (M / d + 1) * (a * 2 ^ d.primeFactors.card) :=
        Nat.mul_le_mul_left _ (polyRootCount_le_a_mul_two_pow a b c ha K d hd hsq)

lemma card_Icc_poly_dvd_le_real (a : ℕ) (b c : ℤ) (ha : 1 ≤ a) (M K d : ℕ)
    (hd : 0 < d) (hdM : d ≤ M) (hsq : Squarefree d)
    (hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m) :
    (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ) ≤
      (a : ℝ) * (2 * (M : ℝ) * ((2 : ℝ) ^ d.primeFactors.card) / (d : ℝ)) := by
  have h1 : (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ) ≤
      ((M / d + 1 : ℕ) : ℝ) * ((a : ℝ) * ((2 : ℝ) ^ d.primeFactors.card)) := by
    exact_mod_cast card_Icc_poly_dvd_le a b c ha M K d hd hsq hpos
  have hdiv : ((M / d + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    rw [le_div_iff₀ hdR]
    have hnat : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    have h2 : (M / d + 1) * d ≤ 2 * M := by rw [Nat.add_mul, one_mul]; omega
    exact_mod_cast h2
  calc (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ)
      ≤ ((M / d + 1 : ℕ) : ℝ) * ((a : ℝ) * ((2 : ℝ) ^ d.primeFactors.card)) := h1
    _ ≤ (2 * (M : ℝ) / (d : ℝ)) * ((a : ℝ) * ((2 : ℝ) ^ d.primeFactors.card)) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = (a : ℝ) * (2 * (M : ℝ) * ((2 : ℝ) ^ d.primeFactors.card) / (d : ℝ)) := by ring


/-! ## Section 5: Exact Euler product convergence of the singular series -/

def C2_val : ℝ :=
  tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)

def S_gold_fn (v : ℕ) : ℝ :=
  2 * C2_val * Finset.prod (v.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))

private def oddPrimeFactor (u p : ℕ) : ℝ :=
  if p ∣ u then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

private def oddPrimes (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun p => p.Prime ∧ 2 < p)

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hag := hfg a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have htg : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih ht0 htg) (Finset.prod_nonneg ht0) (le_trans ha0 hag)

private lemma prod_le_one_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_real hf0 hf1

private lemma prod_one_add_eq_sum_powerset (s : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ s, (1 + f p) = ∑ S ∈ s.powerset, ∏ p ∈ S, f p := by
  have h := Finset.prod_add f (fun _ => (1 : ℝ)) s
  have h1 : ∏ p ∈ s, (1 + f p) = ∏ p ∈ s, (f p + 1) :=
    Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [h1, h]
  refine Finset.sum_congr rfl fun S _ => by simp

private lemma prod_one_add_le_exp_sum {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) :
    ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  exact prod_le_prod_real (fun p hp => by linarith [hf p hp]) (fun p _ => by linarith [Real.add_one_le_exp (f p)])

private lemma sum_inv_k_sqrt_k_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 * (1 - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have ihm := ih hm1
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
            2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set x : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
          set y : ℝ := Real.sqrt (m : ℝ)
          have hxpos : 0 < x := Real.sqrt_pos.mpr hm1pos
          have hypos : 0 < y := Real.sqrt_pos.mpr hmpos
          have hyx : y ≤ x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
          have hdiff : (x - y) * (x + y) = 1 := by
            have hx2 : x ^ 2 = (m : ℝ) + 1 := by dsimp only [x]; rw [Real.sq_sqrt hm1pos.le]; push_cast; ring
            have hy2 : y ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
            nlinarith
          have hxm : ((m + 1 : ℕ) : ℝ) * x = x ^ 3 := by
            have hx2 : x ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1pos.le
            nlinarith
          rw [hxm]
          have hrhs : 2 * (1 / y - 1 / x) = 2 * (x - y) / (x * y) := by field_simp [hxpos.ne', hypos.ne']
          rw [hrhs, div_le_div_iff₀ (pow_pos hxpos 3) (mul_pos hxpos hypos)]
          have hxy : y * (x + y) ≤ 2 * x ^ 2 := by nlinarith
          have h1 : 1 * (x * y) = x * y * ((x - y) * (x + y)) := by rw [hdiff, mul_one, one_mul]
          have h2 : 2 * (x - y) * x ^ 3 - x * y * ((x - y) * (x + y)) =
              x * (x - y) * (2 * x ^ 2 - y * (x + y)) := by ring
          nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hyx)]
        linarith
  by_cases hL : 1 ≤ L
  · have h := htel L hL
    have hnn : 0 ≤ 1 / Real.sqrt (L : ℝ) := by positivity
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0; simp

private lemma sum_sqrt_div_sub_one_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 4 := by
  let L := P.sup id
  have himg : P.image (fun p => p - 1) ⊆ Finset.Icc 2 L := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp3 : 3 ≤ p := (hP p hp).2
    have hpL : p ≤ L := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : 3 ≤ p₁ := (hP p₁ hp₁).2
    have h2 : 3 ≤ p₂ := (hP p₂ hp₂).2
    omega
  have hpt : ∀ p ∈ P, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
      2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) := by
    intro p hp
    have hp3 : 3 ≤ p := (hP p hp).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hp1]
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt ((p : ℝ) - 1) := by
      rw [show (2 : ℝ) * Real.sqrt ((p : ℝ) - 1) = Real.sqrt (4 * ((p : ℝ) - 1)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
      exact Real.sqrt_le_sqrt (by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith)
    have hsq : Real.sqrt ((p : ℝ) - 1) ^ 2 = (p : ℝ) - 1 := Real.sq_sqrt hpm1.le
    calc Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2
        ≤ (2 * Real.sqrt ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2 :=
          div_le_div_of_nonneg_right hsqrt_le (sq_nonneg _)
      _ = 2 * (1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by
          have hsne : Real.sqrt ((p : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hpm1).ne'
          field_simp [hpm1.ne', hsne]
          nlinarith [hsq]
  calc ∑ p ∈ P, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2
      ≤ ∑ p ∈ P, 2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ = 2 * ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_k_sqrt_k_le L) (by norm_num)
    _ = 4 := by norm_num

lemma totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt, Nat.totient_mul hcop,
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, ih ht]

private lemma ramanujan_sum_prod_primes (u : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, ((ArithmeticFunction.moebius ((∏ p ∈ s, p) / d) : ℤ) : ℝ) *
        (if d ∣ u then (d : ℝ) else 0) =
    ∏ p ∈ s, (if p ∣ u then (p : ℝ) - 1 else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    set m : ℕ := ∏ q ∈ t, q
    have hmpos : 0 < m := Finset.prod_pos fun q hq => (ht q hq).pos
    have hcop : p.Coprime m := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, mul_eq_zero, not_or]
      constructor
      · rintro ⟨hd, hp0, hm0⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨e, rfl⟩
          right
          refine ⟨e, ⟨?_, hm0⟩, rfl⟩
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        · left
          exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm0⟩
      · rintro (⟨hd, hm0⟩ | ⟨e, ⟨he, hm0⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd p, hp.ne_zero, hm0⟩
        · exact ⟨Nat.mul_dvd_mul_left p he, hp.ne_zero, hm0⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨e, _, rfl⟩
      have hpm : p ∣ m := dvd_trans ⟨e, rfl⟩ (Nat.dvd_of_mem_divisors hd1)
      exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hpm))
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hpart1 : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius ((p * m) / d) : ℤ) : ℝ) *
        (if d ∣ u then (d : ℝ) else 0) =
        -(∑ d ∈ m.divisors, ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) *
          (if d ∣ u then (d : ℝ) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hdiv : (p * m) / d = p * (m / d) := Nat.mul_div_assoc p hdm
      have hcop_d : p.Coprime (m / d) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdm)
      rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast; ring
    have hpart2 : ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius ((p * m) / (p * e)) : ℤ) : ℝ) *
        (if p * e ∣ u then ((p * e : ℕ) : ℝ) else 0) =
        (if p ∣ u then (p : ℝ) else 0) *
          (∑ e ∈ m.divisors, ((ArithmeticFunction.moebius (m / e) : ℤ) : ℝ) *
            (if e ∣ u then (e : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hem : e ∣ m := Nat.dvd_of_mem_divisors he
      have hcope : p.Coprime e := hcop.coprime_dvd_right hem
      rw [Nat.mul_div_mul_left m e hp.pos]
      have hdvd_iff : p * e ∣ u ↔ p ∣ u ∧ e ∣ u :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right p e) h, dvd_trans (dvd_mul_left e p) h⟩,
         fun ⟨hp', he'⟩ => hcope.mul_dvd_of_dvd_of_dvd hp' he'⟩
      by_cases hpu : p ∣ u <;> by_cases heu : e ∣ u
      · simp [hdvd_iff, hpu, heu]; ring
      · simp [hdvd_iff, hpu, heu]
      · simp [hdvd_iff, hpu, heu]
      · simp [hdvd_iff, hpu, heu]
    rw [hpart1, hpart2, ih ht]
    by_cases hpu : p ∣ u
    · simp [hpu]; ring
    · simp [hpu]

private lemma singTerm_eq_prod_primes (u r : ℕ) :
    singTerm u r =
      if ¬ 2 ∣ r ∧ Squarefree r then
        2 * ∏ p ∈ r.primeFactors, oddPrimeFactor u p
      else 0 := by
  by_cases hodd : ¬ 2 ∣ r
  · by_cases hsq : Squarefree r
    · rw [if_pos ⟨hodd, hsq⟩]
      unfold singTerm
      rw [if_pos hodd]
      have hreq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hpr : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
      have hmu : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have htot : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        conv_lhs => rw [← hreq]
        exact totient_prod_primes hpr
      have hram : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (if d ∣ u then (d : ℝ) else 0) =
          ∏ p ∈ r.primeFactors, (if p ∣ u then (p : ℝ) - 1 else -1) := by
        conv_lhs => rw [← hreq]
        exact ramanujan_sum_prod_primes u hpr
      rw [div_pow, hmu, htot, hram, ← Finset.prod_pow]
      have hmul : 2 * (1 / ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) ^ 2) *
          ∏ p ∈ r.primeFactors, (if p ∣ u then (p : ℝ) - 1 else -1) =
          2 * ∏ p ∈ r.primeFactors, ((if p ∣ u then (p : ℝ) - 1 else -1) / ((p : ℝ) - 1) ^ 2) := by
        rw [Finset.prod_div_distrib]; ring
      rw [hmul]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (hpr p hp).two_le
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      dsimp only [oddPrimeFactor]
      by_cases hpu : p ∣ u
      · rw [if_pos hpu, if_pos hpu]; field_simp [hpm1]
      · rw [if_neg hpu, if_neg hpu]; ring
    · rw [if_neg (fun h => hsq h.2)]
      unfold singTerm
      rw [if_pos hodd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  · rw [if_neg (fun h => hodd h.1)]
    unfold singTerm; rw [if_neg hodd]

private lemma odd_sqf_primeFactors_mem_oddPrimes {r Y : ℕ} (hrY : r ≤ Y)
    (hodd : ¬ 2 ∣ r) (hsq : Squarefree r) :
    r.primeFactors ∈ (oddPrimes Y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Y) := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hpne2 : p ≠ 2 := fun h => hodd (h ▸ hpdvd)
    have hp2lt : 2 < p := lt_of_le_of_ne hpr.two_le hpne2.symm
    have hrpos : 0 < r := Nat.pos_of_ne_zero hsq.ne_zero
    have hpY : p ≤ Y := le_trans (Nat.le_of_dvd hrpos hpdvd) hrY
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpY⟩, hpr, hp2lt⟩
  · rw [Nat.prod_primeFactors_of_squarefree hsq]; exact hrY

private lemma sum_singTerm_eq_powerset_filter (u Y : ℕ) :
    ∑ r ∈ Finset.Icc 1 Y, singTerm u r =
      2 * ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Y),
        ∏ p ∈ S, oddPrimeFactor u p := by
  have h1 : ∑ r ∈ Finset.Icc 1 Y, singTerm u r =
      ∑ r ∈ (Finset.Icc 1 Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r),
        2 * ∏ p ∈ r.primeFactors, oddPrimeFactor u p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => singTerm_eq_prod_primes u r
  rw [h1, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact odd_sqf_primeFactors_mem_oddPrimes (Finset.mem_Icc.mp hr'.1).2 hr'.2.1 hr'.2.2
  · intro r₁ hr₁ r₂ hr₂ heq
    have hsq1 : Squarefree r₁ := (Finset.mem_filter.mp hr₁).2.2
    have hsq2 : Squarefree r₂ := (Finset.mem_filter.mp hr₂).2.2
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hS.1 hp)).2.1
    have hgt2 : ∀ p ∈ S, 2 < p := fun p hp => (Finset.mem_filter.mp (hS.1 hp)).2.2
    refine ⟨∏ p ∈ S, p, ?_, SingleNMajorMainAndSieveL2Aux.primeFactors_prod_primes hpr⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Finset.prod_pos fun p hp => (hpr p hp).pos, hS.2⟩, ?_,
      SingleNMajorMainAndSieveL2Aux.squarefree_prod_primes hpr⟩
    intro h2dvd
    rw [SingleNMajorMainAndSieveL2Aux.prime_dvd_finset_prod_iff Nat.prime_two] at h2dvd
    rcases h2dvd with ⟨p, hpS, h2p⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hpr p hpS)).mp h2p
    have := hgt2 p hpS; omega
  · intro r _; rfl

private lemma tendsto_C2_prod :
    Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n,
      (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) atTop (𝓝 C2_val) := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0
  have hsum : Summable f := by
    have hdom : Summable (fun p : ℕ => (4 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    refine Summable.of_norm_bounded hdom fun p => ?_
    dsimp only [f]
    by_cases hp : Nat.Prime p ∧ 2 < p
    · rw [if_pos hp, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2)]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h1 : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by linarith
      have hpm1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
      rw [mul_one_div, div_le_div_iff₀ hpm1 hp2]
      nlinarith
    · rw [if_neg hp, norm_zero]; positivity
  have hmult : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
    have heq : (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) =
        (fun p : ℕ => 1 + f p) := by
      ext p; dsimp only [f]; by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [hp, sub_eq_add_neg]
    rw [heq]
    exact Real.multipliable_one_add_of_summable hsum
  exact hmult.hasProd.tendsto_prod_nat

lemma tendsto_singular_trunc_sum {u : ℕ} (hu : 1 ≤ u) :
    Tendsto (fun Y : ℕ => ∑ r ∈ Finset.Icc 1 Y, singTerm u r) atTop (𝓝 (S_gold_fn (2 * u))) := by
  have hprime_2u : (2 * u).primeFactors.filter (fun p => 2 < p) =
      u.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, hu0⟩, h2p⟩
      refine ⟨⟨hp, ?_, hu0⟩, h2p⟩
      exact (hp.dvd_mul.mp hdvd).resolve_left fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
    · rintro ⟨⟨hp, hdvd, hu0⟩, h2p⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by norm_num, hu0⟩, h2p⟩
  -- For Y ≥ u, 2 * ∏_{p ∈ oddPrimes Y} (1 + oddPrimeFactor u p) matches the Euler product
  have hprod_eq : ∀ Y : ℕ, u ≤ Y →
      2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) =
      2 * (∏ p ∈ Finset.range (Y + 1), (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) *
        (∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro Y hYu
    rw [hprime_2u]
    have hsplit : ∀ p ∈ oddPrimes Y,
        1 + oddPrimeFactor u p =
        (1 - 1 / ((p : ℝ) - 1) ^ 2) * (if p ∣ u then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      dsimp only [oddPrimeFactor]
      by_cases hpu : p ∣ u
      · simp only [hpu, ite_true]; field_simp [h1, h2]; ring
      · simp only [hpu, ite_false]; ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have hA : ∏ p ∈ oddPrimes Y, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        ∏ p ∈ Finset.range (Y + 1), (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p; simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hle⟩, hpr, hgt⟩; exact ⟨by omega, hpr, hgt⟩
      · rintro ⟨hlt, hpr, hgt⟩; exact ⟨⟨by omega, by omega⟩, hpr, hgt⟩
    have hB : ∏ p ∈ oddPrimes Y, (if p ∣ u then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
        ∏ p ∈ u.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨_, hp, h2p⟩, hpu⟩; exact ⟨⟨hp, hpu, by omega⟩, h2p⟩
      · rintro ⟨⟨hp, hpu, _⟩, h2p⟩
        have hple : p ≤ u := Nat.le_of_dvd (by omega) hpu
        exact ⟨⟨⟨by omega, le_trans hple hYu⟩, hp, h2p⟩, hpu⟩
    rw [hA, hB]; ring
  -- Euler product tends to S_gold_fn (2 * u)
  have htend_prod : Tendsto (fun Y : ℕ => 2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p))
      atTop (𝓝 (S_gold_fn (2 * u))) := by
    have h1 : Tendsto (fun Y : ℕ =>
        2 * (∏ p ∈ Finset.range (Y + 1), (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) *
          (∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)))
        atTop (𝓝 (S_gold_fn (2 * u))) := by
      unfold S_gold_fn
      exact ((tendsto_C2_prod.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul_const _
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop u] with Y hYu
    exact (hprod_eq Y hYu).symm
  -- Difference between Euler product and truncated sum tends to 0
  set Cu : ℝ := ∑ p ∈ u.primeFactors, Real.sqrt (p : ℝ)
  have hdiff_le : ∀ Y : ℕ, 1 ≤ Y →
      |2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) - ∑ r ∈ Finset.Icc 1 Y, singTerm u r| ≤
        (2 * Real.exp (Cu + 4)) / Real.sqrt (Y : ℝ) := by
    intro Y hY1
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
    have hexpand : ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) =
        ∑ S ∈ (oddPrimes Y).powerset, ∏ p ∈ S, oddPrimeFactor u p :=
      prod_one_add_eq_sum_powerset (oddPrimes Y) (oddPrimeFactor u)
    rw [sum_singTerm_eq_powerset_filter, hexpand, ← mul_sub]
    have hsplit : ∑ S ∈ (oddPrimes Y).powerset, ∏ p ∈ S, oddPrimeFactor u p -
        ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Y), ∏ p ∈ S, oddPrimeFactor u p =
        ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), ∏ p ∈ S, oddPrimeFactor u p := by
      have hpart := Finset.sum_filter_add_sum_filter_not (oddPrimes Y).powerset
        (fun S => ∏ p ∈ S, p ≤ Y) (fun S => ∏ p ∈ S, oddPrimeFactor u p)
      have heq : (oddPrimes Y).powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Y) =
          (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p) := by
        ext S; simp only [Finset.mem_filter, not_le]
      rw [heq] at hpart; linarith
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htail : |∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p),
        ∏ p ∈ S, oddPrimeFactor u p| ≤ Real.exp (Cu + 4) / Real.sqrt (Y : ℝ) := by
      have hrank : ∀ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p),
          |∏ p ∈ S, oddPrimeFactor u p| ≤
            (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) := by
        intro S hS
        have hYlt : (Y : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
        have hsq_prod : Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
          rw [Nat.cast_prod]
          exact Real.sqrt_prod S (fun p _ => Nat.cast_nonneg p)
        have h1le : 1 ≤ (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, Real.sqrt (p : ℝ) := by
          rw [← hsq_prod, one_div_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hYpos)]
          exact Real.sqrt_le_sqrt hYlt.le
        rw [Finset.abs_prod, Finset.prod_mul_distrib]
        calc ∏ p ∈ S, |oddPrimeFactor u p|
            = (∏ p ∈ S, |oddPrimeFactor u p|) * 1 := (mul_one _).symm
          _ ≤ (∏ p ∈ S, |oddPrimeFactor u p|) * ((1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, Real.sqrt (p : ℝ)) :=
              mul_le_mul_of_nonneg_left h1le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          _ = (1 / Real.sqrt (Y : ℝ)) * ((∏ p ∈ S, |oddPrimeFactor u p|) * ∏ p ∈ S, Real.sqrt (p : ℝ)) := by ring
      have hsum_exp : ∑ p ∈ oddPrimes Y, |oddPrimeFactor u p| * Real.sqrt (p : ℝ) ≤ Cu + 4 := by
        have hsplit_p := Finset.sum_filter_add_sum_filter_not (oddPrimes Y) (fun p => p ∣ u)
          (fun p => |oddPrimeFactor u p| * Real.sqrt (p : ℝ))
        have hpartA : ∑ p ∈ (oddPrimes Y).filter (fun p => p ∣ u),
            |oddPrimeFactor u p| * Real.sqrt (p : ℝ) ≤ Cu := by
          have hsub : (oddPrimes Y).filter (fun p => p ∣ u) ⊆ u.primeFactors := by
            intro p hp
            rw [Finset.mem_filter] at hp
            exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp.1).2.1, hp.2, by omega⟩
          calc ∑ p ∈ (oddPrimes Y).filter (fun p => p ∣ u), |oddPrimeFactor u p| * Real.sqrt (p : ℝ)
              ≤ ∑ p ∈ (oddPrimes Y).filter (fun p => p ∣ u), Real.sqrt (p : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpu : p ∣ u := (Finset.mem_filter.mp hp).2
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
                dsimp only [oddPrimeFactor]; rw [if_pos hpu]
                rw [abs_of_pos (div_pos one_pos (by linarith))]
                have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                nlinarith [Real.sqrt_nonneg (p : ℝ)]
            _ ≤ ∑ p ∈ u.primeFactors, Real.sqrt (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.sqrt_nonneg _
        have hpartB : ∑ p ∈ (oddPrimes Y).filter (fun p => ¬ p ∣ u),
            |oddPrimeFactor u p| * Real.sqrt (p : ℝ) ≤ 4 := by
          have heqB : ∑ p ∈ (oddPrimes Y).filter (fun p => ¬ p ∣ u),
              |oddPrimeFactor u p| * Real.sqrt (p : ℝ) =
              ∑ p ∈ (oddPrimes Y).filter (fun p => ¬ p ∣ u), Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hnpu : ¬ p ∣ u := (Finset.mem_filter.mp hp).2
            dsimp only [oddPrimeFactor]; simp only [hnpu, ite_false, abs_neg]
            rw [abs_of_nonneg (by positivity)]; ring
          rw [heqB]
          exact sum_sqrt_div_sub_one_sq_le _ fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        linarith
      calc |∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), ∏ p ∈ S, oddPrimeFactor u p|
          ≤ ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), |∏ p ∈ S, oddPrimeFactor u p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p),
              (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) :=
            Finset.sum_le_sum hrank
        _ ≤ ∑ S ∈ (oddPrimes Y).powerset,
              (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        _ = (1 / Real.sqrt (Y : ℝ)) * ∑ S ∈ (oddPrimes Y).powerset,
              ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) := by rw [← Finset.mul_sum]
        _ = (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ oddPrimes Y, (1 + |oddPrimeFactor u p| * Real.sqrt (p : ℝ)) := by
            congr 1; exact (prod_one_add_eq_sum_powerset (oddPrimes Y) _).symm
        _ ≤ (1 / Real.sqrt (Y : ℝ)) * Real.exp (∑ p ∈ oddPrimes Y, |oddPrimeFactor u p| * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
        _ ≤ (1 / Real.sqrt (Y : ℝ)) * Real.exp (Cu + 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) (by positivity)
        _ = Real.exp (Cu + 4) / Real.sqrt (Y : ℝ) := by ring
    calc 2 * |∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), ∏ p ∈ S, oddPrimeFactor u p|
        ≤ 2 * (Real.exp (Cu + 4) / Real.sqrt (Y : ℝ)) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = (2 * Real.exp (Cu + 4)) / Real.sqrt (Y : ℝ) := by ring
  have hdiff_zero : Tendsto (fun Y : ℕ =>
      2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) - ∑ r ∈ Finset.Icc 1 Y, singTerm u r)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun Y : ℕ => (2 * Real.exp (Cu + 4)) / Real.sqrt (Y : ℝ)) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun Y : ℕ => Real.sqrt (Y : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h0 : Tendsto (fun Y : ℕ => (2 * Real.exp (Cu + 4)) * (Real.sqrt (Y : ℝ))⁻¹) atTop (𝓝 ((2 * Real.exp (Cu + 4)) * 0)) :=
        (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 * Real.exp (Cu + 4))
      simpa only [div_eq_mul_inv, mul_zero] using h0
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 1] with Y hY1
    exact hdiff_le Y hY1
  have hrew : (fun Y : ℕ => ∑ r ∈ Finset.Icc 1 Y, singTerm u r) =
      (fun Y : ℕ => (2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p)) -
        (2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) - ∑ r ∈ Finset.Icc 1 Y, singTerm u r)) := by
    ext Y; ring
  rw [hrew]
  simpa only [sub_zero] using htend_prod.sub hdiff_zero


/-! ## Section 6: Uniform finite-`Y` singular-series tail bound -/

private lemma sum_inv_k_fourth_root_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) ≤ 4 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) ≤
        4 * (1 - 1 / Real.sqrt (Real.sqrt (n : ℝ))) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have ihm := ih hm1
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))) ≤
            4 * (1 / Real.sqrt (Real.sqrt (m : ℝ)) - 1 / Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set x : ℝ := Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))
          set y : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
          have hxpos : 0 < x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm1pos)
          have hypos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hmpos)
          have hyx : y ≤ x := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))
          have hx2 : x ^ 2 = Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
          have hy2 : y ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
          have hx4 : x ^ 4 = (m : ℝ) + 1 := by
            have : x ^ 4 = (x ^ 2) ^ 2 := by ring
            rw [this, hx2, Real.sq_sqrt hm1pos.le]; push_cast; ring
          have hy4 : y ^ 4 = (m : ℝ) := by
            have : y ^ 4 = (y ^ 2) ^ 2 := by ring
            rw [this, hy2, Real.sq_sqrt hmpos.le]
          have hdiff : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = 1 := by
            have : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = x ^ 4 - y ^ 4 := by ring
            linarith
          have hxm : ((m + 1 : ℕ) : ℝ) * x = x ^ 5 := by
            have hm1cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hm1cast, ← hx4]; ring
          rw [hxm]
          have hrhs : 4 * (1 / y - 1 / x) = 4 * (x - y) / (x * y) := by field_simp [hxpos.ne', hypos.ne']
          rw [hrhs, div_le_div_iff₀ (pow_pos hxpos 5) (mul_pos hxpos hypos)]
          have hbound1 : (x + y) * (x ^ 2 + y ^ 2) ≤ 4 * x ^ 3 := by
            have h1 : x + y ≤ 2 * x := by linarith
            have h2 : x ^ 2 + y ^ 2 ≤ 2 * x ^ 2 := by nlinarith
            nlinarith
          have hbound2 : y * ((x + y) * (x ^ 2 + y ^ 2)) ≤ 4 * x ^ 4 := by
            have hnn : 0 ≤ (x + y) * (x ^ 2 + y ^ 2) := by positivity
            calc y * ((x + y) * (x ^ 2 + y ^ 2))
                ≤ x * (4 * x ^ 3) := mul_le_mul hyx hbound1 hnn hxpos.le
              _ = 4 * x ^ 4 := by ring
          have h1 : 1 * (x * y) = x * (x - y) * (y * ((x + y) * (x ^ 2 + y ^ 2))) := by
            calc 1 * (x * y) = ((x - y) * ((x + y) * (x ^ 2 + y ^ 2))) * (x * y) := by rw [hdiff]
              _ = x * (x - y) * (y * ((x + y) * (x ^ 2 + y ^ 2))) := by ring
          have h2 : 4 * (x - y) * x ^ 5 = x * (x - y) * (4 * x ^ 4) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hbound2 (mul_nonneg hxpos.le (sub_nonneg.mpr hyx))
        linarith
  by_cases hL : 1 ≤ L
  · have h := htel L hL
    have hnn : 0 ≤ 1 / Real.sqrt (Real.sqrt (L : ℝ)) := by positivity
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0; simp

private lemma sum_two_div_fourth_root_sub_one_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1)) ≤ 8 := by
  let L := P.sup id
  have himg : P.image (fun p => p - 1) ⊆ Finset.Icc 2 L := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp3 : 3 ≤ p := (hP p hp).2
    have hpL : p ≤ L := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : 3 ≤ p₁ := (hP p₁ hp₁).2
    have h2 : 3 ≤ p₂ := (hP p₂ hp₂).2
    omega
  have hpt : ∀ p ∈ P, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1)) ≤
      2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p - 1 : ℕ) : ℝ)))) := by
    intro p hp
    have hp3 : 3 ≤ p := (hP p hp).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hp1]
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hfr : Real.sqrt (Real.sqrt ((p : ℝ) - 1)) ≤ Real.sqrt (Real.sqrt (p : ℝ)) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
    calc (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))
        ≤ (2 : ℝ) / (Real.sqrt (Real.sqrt ((p : ℝ) - 1)) * ((p : ℝ) - 1)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hfr hpm1.le
      _ = 2 * (1 / (((p : ℝ) - 1) * Real.sqrt (Real.sqrt ((p : ℝ) - 1)))) := by ring
  calc ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ P, 2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p - 1 : ℕ) : ℝ)))) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p - 1 : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum]
    _ = 2 * ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left (sum_inv_k_fourth_root_le L) (by norm_num)
    _ = 8 := by norm_num

private lemma sum_two_div_sqrt_sub_one_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
  let L := P.sup id
  have himg : P.image (fun p => p - 1) ⊆ Finset.Icc 2 L := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp3 : 3 ≤ p := (hP p hp).2
    have hpL : p ≤ L := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : 3 ≤ p₁ := (hP p₁ hp₁).2
    have h2 : 3 ≤ p₂ := (hP p₂ hp₂).2
    omega
  have hpt : ∀ p ∈ P, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
      2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) := by
    intro p hp
    have hp3 : 3 ≤ p := (hP p hp).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hp1]
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsr : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 : ℝ) / (Real.sqrt ((p : ℝ) - 1) * ((p : ℝ) - 1)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hsr hpm1.le
      _ = 2 * (1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by ring
  calc ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ P, 2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ = 2 * ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_k_sqrt_k_le L) (by norm_num)
    _ = 4 := by norm_num

private lemma sum_inv_k_mul_k_sub_one_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
  have htel : ∀ n : ℕ, a ≤ n →
      ∑ k ∈ Finset.Icc (a + 1) n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hma : m < a
      · have hmeq : m + 1 = a := by omega
        rw [hmeq]; simp
      · have hage : a ≤ m := by omega
        have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp
        rw [hsplit, Finset.sum_insert hnot, ih hage]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hsub]
        field_simp [hmpos.ne', hm1pos.ne']; push_cast; ring
  by_cases hab : a ≤ b
  · rw [htel b hab]
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity

private lemma prod_q_div_q_sub_one_le (s : Finset ℕ) (hs : ∀ q ∈ s, 2 ≤ q) :
    ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) ≤ (s.card : ℝ) + 1 := by
  classical
  have haux : ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n → (∀ q ∈ t, 2 ≤ q) →
      ∏ q ∈ t, ((q : ℝ) / ((q : ℝ) - 1)) ≤ (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      intro t hcard _
      rw [Finset.card_eq_zero.mp hcard]; simp
    | succ k ih =>
      intro t hcard ht
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      set q := t.max' hne
      have hqmem : q ∈ t := Finset.max'_mem t hne
      have hsub : t ⊆ Finset.Icc 2 q := fun x hx =>
        Finset.mem_Icc.mpr ⟨ht x hx, Finset.le_max' t x hx⟩
      have hcard_le : t.card ≤ (Finset.Icc 2 q).card := Finset.card_le_card hsub
      have hIcc_card : (Finset.Icc 2 q).card = q - 1 := by
        rw [Nat.card_Icc]; have := ht q hqmem; omega
      have hq_ge : k + 2 ≤ q := by omega
      have herase_card : (t.erase q).card = k := by
        rw [Finset.card_erase_of_mem hqmem, hcard]; omega
      have hih := ih (t.erase q) herase_card (fun x hx => ht x (Finset.mem_of_mem_erase hx))
      have hq_step : (q : ℝ) / ((q : ℝ) - 1) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
        have hqR : (k : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast hq_ge
        have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ h1 h2]; nlinarith
      rw [← Finset.mul_prod_erase t _ hqmem]
      have hprod_nn : 0 ≤ ∏ x ∈ t.erase q, ((x : ℝ) / ((x : ℝ) - 1)) :=
        Finset.prod_nonneg fun x hx => by
          have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast ht x (Finset.mem_of_mem_erase hx)
          exact div_nonneg (by linarith) (by linarith)
      calc ((q : ℝ) / ((q : ℝ) - 1)) * ∏ x ∈ t.erase q, ((x : ℝ) / ((x : ℝ) - 1))
          ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
            mul_le_mul hq_step hih hprod_nn (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) + 1 := by
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1]; push_cast; ring
  exact haux s.card s rfl hs

private lemma primeFactors_card_le_two_log {u N : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) :
    (u.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h2pow : 2 ^ u.primeFactors.card ≤ u := by
    calc 2 ^ u.primeFactors.card
        = ∏ _p ∈ u.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ u.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ u := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd u)
  have h2powN : ((2 : ℝ) ^ u.primeFactors.card) ≤ (N : ℝ) := by
    exact_mod_cast le_trans h2pow huN
  have hlog_le : (u.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u.primeFactors.card) h2powN
    rwa [Real.log_pow] at h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  nlinarith

lemma S_gold_fn_le {u N : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) (hN10 : 10 ≤ N) :
    0 ≤ S_gold_fn (2 * u) ∧ S_gold_fn (2 * u) ≤ 6 * Real.log (N : ℝ) := by
  have hC2_bounds : 0 ≤ C2_val ∧ C2_val ≤ 1 := by
    have hge : ∀ n : ℕ, 0 ≤ ∏ p ∈ Finset.range n,
        (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
      intro n
      refine Finset.prod_nonneg fun p _ => ?_
      by_cases hp : Nat.Prime p ∧ 2 < p
      · rw [if_pos hp]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
        linarith
      · rw [if_neg hp]; norm_num
    have hle : ∀ n : ℕ, ∏ p ∈ Finset.range n,
        (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) ≤ 1 := by
      intro n
      refine prod_le_one_real (fun p _ => ?_) (fun p _ => ?_)
      · by_cases hp : Nat.Prime p ∧ 2 < p
        · rw [if_pos hp]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
          linarith
        · rw [if_neg hp]; norm_num
      · by_cases hp : Nat.Prime p ∧ 2 < p
        · rw [if_pos hp]
          have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith
        · rw [if_neg hp]
    exact ⟨ge_of_tendsto tendsto_C2_prod (Filter.Eventually.of_forall hge),
           le_of_tendsto tendsto_C2_prod (Filter.Eventually.of_forall hle)⟩
  have hprime_2u : (2 * u).primeFactors.filter (fun p => 2 < p) =
      u.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, hu0⟩, h2p⟩
      refine ⟨⟨hp, ?_, hu0⟩, h2p⟩
      exact (hp.dvd_mul.mp hdvd).resolve_left fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
    · rintro ⟨⟨hp, hdvd, hu0⟩, h2p⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by norm_num, hu0⟩, h2p⟩
  have hprod_nn : 0 ≤ ∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
  have hprod_le : ∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      3 * Real.log (N : ℝ) := by
    rw [hprime_2u]
    let S := u.primeFactors.filter (fun p => 2 < p)
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 : 3 ≤ p₁ := (Finset.mem_filter.mp hp₁).2
      have h2 : 3 ≤ p₂ := (Finset.mem_filter.mp hp₂).2
      omega
    have hrew : ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        ∏ q ∈ S.image (fun p : ℕ => p - 1), ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
      have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [h1]; ring
    rw [hrew]
    have hbound := prod_q_div_q_sub_one_le (S.image (fun p => p - 1)) fun q hq => by
      rw [Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2; omega
    have hcard : ((S.image (fun p => p - 1)).card : ℝ) ≤ (u.primeFactors.card : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp 1 ≤ (N : ℝ) := by
        have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
        linarith [Real.exp_one_lt_d9]
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hcard_log := primeFactors_card_le_two_log hu1 huN
    linarith
  unfold S_gold_fn
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hC2_bounds.1) hprod_nn
  · calc 2 * C2_val * ∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ 2 * 1 * (3 * Real.log (N : ℝ)) :=
          mul_le_mul (by linarith) hprod_le hprod_nn (by norm_num)
      _ = 6 * Real.log (N : ℝ) := by ring

private lemma sqf_divisor_in_interval {g M : ℕ} (hsq : Squarefree g) (hM1 : 1 ≤ M)
    (hgM : M < g) (hsmall : ∀ p ∈ g.primeFactors, p ^ 2 ≤ M) :
    ∃ d : ℕ, d ∣ g ∧ d ≤ M ∧ M ^ 2 < d ^ 3 := by
  classical
  let bigP := g.primeFactors.filter (fun p => M < p ^ 3)
  by_cases htwo : 2 ≤ bigP.card
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < bigP.card)
    have hp1' := Finset.mem_filter.mp hp₁
    have hp2' := Finset.mem_filter.mp hp₂
    have hpr1 : p₁.Prime := Nat.prime_of_mem_primeFactors hp1'.1
    have hpr2 : p₂.Prime := Nat.prime_of_mem_primeFactors hp2'.1
    have hd1 : p₁ ∣ g := Nat.dvd_of_mem_primeFactors hp1'.1
    have hd2 : p₂ ∣ g := Nat.dvd_of_mem_primeFactors hp2'.1
    have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hpr1 hpr2).mpr hne
    refine ⟨p₁ * p₂, hcop.mul_dvd_of_dvd_of_dvd hd1 hd2, ?_, ?_⟩
    · have hsq1 : p₁ ^ 2 ≤ M := hsmall p₁ hp1'.1
      have hsq2 : p₂ ^ 2 ≤ M := hsmall p₂ hp2'.1
      have hprod_sq : (p₁ * p₂) ^ 2 ≤ M ^ 2 := by
        calc (p₁ * p₂) ^ 2 = p₁ ^ 2 * p₂ ^ 2 := by ring
          _ ≤ M * M := Nat.mul_le_mul hsq1 hsq2
          _ = M ^ 2 := by ring
      nlinarith
    · calc M ^ 2 = M * M := by ring
        _ < p₁ ^ 3 * p₂ ^ 3 := Nat.mul_lt_mul_of_lt_of_lt hp1'.2 hp2'.2
        _ = (p₁ * p₂) ^ 3 := by ring
  · have hle1 : bigP.card ≤ 1 := by omega
    let a : ℕ := ∏ p ∈ bigP, p
    have ha_dvd : a ∣ g := by
      have hsub : bigP ⊆ g.primeFactors := Finset.filter_subset _ _
      exact dvd_trans (Finset.prod_dvd_prod_of_subset bigP g.primeFactors id hsub) (Nat.prod_primeFactors_dvd g)
    have ha_le : a ≤ M := by
      by_cases hemp : bigP = ∅
      · dsimp only [a]; rw [hemp]; simpa using hM1
      · have hcard1 : bigP.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp); omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
        dsimp only [a]; rw [hp_eq, Finset.prod_singleton]
        have hpmem : p ∈ g.primeFactors := (Finset.mem_filter.mp (hp_eq ▸ Finset.mem_singleton_self p)).1
        have hpsq : p ^ 2 ≤ M := hsmall p hpmem
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hpmem).one_le
        nlinarith
    set b : ℕ := g / a
    have hgab : a * b = g := Nat.mul_div_cancel' ha_dvd
    have ha_pos : 0 < a := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hb_pos : 0 < b := by
      by_contra h0; push Not at h0
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero h0
      rw [hb0, mul_zero] at hgab
      have : 0 < g := by omega
      omega
    have hcop_ab : a.Coprime b := by
      have hsq_ab : Squarefree (a * b) := hgab.symm ▸ hsq
      exact (Nat.squarefree_mul_iff.mp hsq_ab).1
    have hb_small : ∀ p : ℕ, p.Prime → p ∣ b → p ^ 3 ≤ M := by
      intro p hp hpb
      have hpg : p ∣ g := dvd_trans hpb (hgab ▸ dvd_mul_left b a)
      have hpmem : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, hsq.ne_zero⟩
      by_contra hbig; push Not at hbig
      have hpbig : p ∈ bigP := Finset.mem_filter.mpr ⟨hpmem, hbig⟩
      have hpa : p ∣ a := Finset.dvd_prod_of_mem id hpbig
      exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    let S := b.divisors.filter (fun d' => a * d' ≤ M)
    have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd b, hb_pos.ne'⟩, by simpa using ha_le⟩
    have hSne : S.Nonempty := ⟨1, h1S⟩
    set d' := S.max' hSne
    have hd'S : d' ∈ S := Finset.max'_mem S hSne
    have hd'b : d' ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd'S).1
    have had'M : a * d' ≤ M := (Finset.mem_filter.mp hd'S).2
    have hd'_lt_b : d' < b := by
      have hd'le : d' ≤ b := Nat.le_of_dvd hb_pos hd'b
      by_contra hge; have hdeq : d' = b := by omega
      rw [hdeq, hgab] at had'M; omega
    have hq_ne1 : b / d' ≠ 1 := by
      intro h1
      have hmul : d' * (b / d') = b := Nat.mul_div_cancel' hd'b
      rw [h1, mul_one] at hmul; omega
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hdp_dvd_b : d' * p ∣ b := by
      have hmul := Nat.mul_dvd_mul_left d' hpdiv
      rwa [Nat.mul_div_cancel' hd'b] at hmul
    have hpb : p ∣ b := dvd_trans (dvd_mul_left p d') hdp_dvd_b
    have hp3 : p ^ 3 ≤ M := hb_small p hp hpb
    have hmax_gt : M < a * (d' * p) := by
      by_contra hle; push Not at hle
      have hmem : d' * p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdp_dvd_b, hb_pos.ne'⟩, hle⟩
      have hle_max : d' * p ≤ d' := Finset.le_max' S (d' * p) hmem
      have hd'pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'b hb_pos
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    refine ⟨a * d', dvd_trans (Nat.mul_dvd_mul_left a hd'b) (hgab ▸ dvd_refl g), had'M, ?_⟩
    have hmul_gt : M < (a * d') * p := by simpa [mul_assoc] using hmax_gt
    have hcube1 : M ^ 3 < ((a * d') * p) ^ 3 := Nat.pow_lt_pow_left hmul_gt (by norm_num)
    have hcube2 : ((a * d') * p) ^ 3 ≤ (a * d') ^ 3 * M := by
      calc ((a * d') * p) ^ 3 = (a * d') ^ 3 * p ^ 3 := by ring
        _ ≤ (a * d') ^ 3 * M := Nat.mul_le_mul_left _ hp3
    have hM3 : M ^ 2 * M < (a * d') ^ 3 * M := by
      calc M ^ 2 * M = M ^ 3 := by ring
        _ < (a * d') ^ 3 * M := lt_of_lt_of_le hcube1 hcube2
    exact Nat.lt_of_mul_lt_mul_right hM3

private lemma abs_singTerm_factor {u r : ℕ} (hodd : ¬ 2 ∣ r) (hsq : Squarefree r) :
    let g := Nat.gcd r u
    let t := r / g
    g ∣ u ∧ r = g * t ∧ g.Coprime t ∧ ¬ 2 ∣ g ∧ Squarefree g ∧ ¬ 2 ∣ t ∧ Squarefree t ∧
      |singTerm u r| = 2 * (1 / (Nat.totient g : ℝ)) * (1 / (Nat.totient t : ℝ) ^ 2) := by
  intro g t
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r u
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_right r u
  have hr_eq : r = g * t := (Nat.mul_div_cancel' hg_dvd_r).symm
  have hsq_gt : Squarefree (g * t) := hr_eq ▸ hsq
  have hcop : g.Coprime t := (Nat.squarefree_mul_iff.mp hsq_gt).1
  have hsq_g : Squarefree g := (Nat.squarefree_mul_iff.mp hsq_gt).2.1
  have hsq_t : Squarefree t := (Nat.squarefree_mul_iff.mp hsq_gt).2.2
  have hodd_g : ¬ 2 ∣ g := fun h => hodd (dvd_trans h hg_dvd_r)
  have hodd_t : ¬ 2 ∣ t := fun h => hodd (dvd_trans h (hr_eq ▸ dvd_mul_left t g))
  refine ⟨hg_dvd_u, hr_eq, hcop, hodd_g, hsq_g, hodd_t, hsq_t, ?_⟩
  rw [singTerm_eq_prod_primes u r, if_pos ⟨hodd, hsq⟩]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Finset.abs_prod]
  have hpf : r.primeFactors = g.primeFactors ∪ t.primeFactors := by
    rw [hr_eq]; exact Nat.primeFactors_mul hsq_g.ne_zero hsq_t.ne_zero
  have hdisj : Disjoint g.primeFactors t.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpg hpt
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpg
    exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpg) (Nat.dvd_of_mem_primeFactors hpt))
  rw [hpf, Finset.prod_union hdisj]
  have hprod_g : ∏ p ∈ g.primeFactors, |oddPrimeFactor u p| = 1 / (Nat.totient g : ℝ) := by
    have h1 : ∏ p ∈ g.primeFactors, |oddPrimeFactor u p| = ∏ p ∈ g.primeFactors, (1 / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpu : p ∣ u := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hg_dvd_u
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp only [oddPrimeFactor]; simp only [hpu, ite_true]
      exact abs_of_pos (div_pos one_pos (by linarith))
    rw [h1, Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_g]
    exact (totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  have hprod_t : ∏ p ∈ t.primeFactors, |oddPrimeFactor u p| = 1 / (Nat.totient t : ℝ) ^ 2 := by
    have h1 : ∏ p ∈ t.primeFactors, |oddPrimeFactor u p| = ∏ p ∈ t.primeFactors, (1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnpu : ¬ p ∣ u := by
        intro hpu
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpt : p ∣ t := Nat.dvd_of_mem_primeFactors hp
        have hpr_dvd : p ∣ r := dvd_trans hpt (hr_eq ▸ dvd_mul_left t g)
        have hpg : p ∣ g := Nat.dvd_gcd hpr_dvd hpu
        exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpg hpt)
      dsimp only [oddPrimeFactor]; simp only [hnpu, ite_false, abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [h1, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
    congr 1; congr 1
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_t]
    exact (totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [hprod_g, hprod_t]; ring

private lemma sum_odd_sqf_dvd_inv_totient_le {u d : ℕ} (hu : 1 ≤ u) (hdu : d ∣ u)
    (hd_odd : ¬ 2 ∣ d) (hd_sq : Squarefree d) :
    ∑ g ∈ (u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
        (1 : ℝ) / (Nat.totient g : ℝ) ≤
      (1 / (Nat.totient d : ℝ)) * ((u.primeFactors.card : ℝ) + 1) := by
  let S_u := u.primeFactors.filter (fun p => 2 < p)
  have hstep : ∀ g ∈ (u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
      (1 : ℝ) / (Nat.totient g : ℝ) =
        (1 / (Nat.totient d : ℝ)) * (∏ p ∈ (g / d).primeFactors, (1 / ((p : ℝ) - 1))) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hgd : g = d * (g / d) := (Nat.mul_div_cancel' hg'.2.2.2).symm
    have hsq_dh : Squarefree (d * (g / d)) := hgd ▸ hg'.2.2.1
    have hcop : d.Coprime (g / d) := (Nat.squarefree_mul_iff.mp hsq_dh).1
    have hsq_h : Squarefree (g / d) := (Nat.squarefree_mul_iff.mp hsq_dh).2.2
    have htot_g : (Nat.totient g : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (g / d) : ℝ) := by
      conv_lhs => rw [hgd]
      rw [Nat.totient_mul hcop, Nat.cast_mul]
    have htot_h : (Nat.totient (g / d) : ℝ) = ∏ p ∈ (g / d).primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_h]
      exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
    rw [htot_g, htot_h, Finset.prod_div_distrib, Finset.prod_const_one]; ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_inj : ∑ g ∈ (u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
      (∏ p ∈ (g / d).primeFactors, (1 / ((p : ℝ) - 1))) ≤
      ∑ T ∈ S_u.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
    have hinj : Set.InjOn (fun g => (g / d).primeFactors)
        (((u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g) : Finset ℕ) : Set ℕ) := by
      intro g₁ hg₁ g₂ hg₂ heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp hg₁
      have h2 := Finset.mem_filter.mp hg₂
      have hsq1 : Squarefree (g₁ / d) := (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' h1.2.2.2).symm ▸ h1.2.2.1)).2.2
      have hsq2 : Squarefree (g₂ / d) := (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' h2.2.2.2).symm ▸ h2.2.2.1)).2.2
      have hdiv_eq : g₁ / d = g₂ / d := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
      rw [← Nat.mul_div_cancel' h1.2.2.2, ← Nat.mul_div_cancel' h2.2.2.2, hdiv_eq]
    have himg : ((u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g)).image
        (fun g => (g / d).primeFactors) ⊆ S_u.powerset := by
      intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨g, hg, rfl⟩
      have hg' := Finset.mem_filter.mp hg
      rw [Finset.mem_powerset]
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ g / d := Nat.dvd_of_mem_primeFactors hp
      have hpg : p ∣ g := dvd_trans hpd (Nat.div_dvd_of_dvd hg'.2.2.2)
      have hpu : p ∣ u := dvd_trans hpg (Nat.dvd_of_mem_divisors hg'.1)
      have hpne2 : p ≠ 2 := fun h => hg'.2.1 (h ▸ hpg)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu, by omega⟩, lt_of_le_of_ne hpr.two_le hpne2.symm⟩
    rw [← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (1 / ((p : ℝ) - 1))) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun T hT _ =>
      Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
        exact div_nonneg zero_le_one (by linarith)
  have hexpand : ∑ T ∈ S_u.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 1)) =
      ∏ p ∈ S_u, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← prod_one_add_eq_sum_powerset S_u (fun p : ℕ => 1 / ((p : ℝ) - 1))]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hprod_le := prod_q_div_q_sub_one_le S_u fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hcard : (S_u.card : ℝ) ≤ (u.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  linarith

private lemma sum_odd_sqf_prod_le {Y : ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ oddPrimes Y, 0 ≤ f p) :
    ∑ t ∈ (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t),
        (∏ p ∈ t.primeFactors, f p) ≤
      Real.exp (∑ p ∈ oddPrimes Y, f p) := by
  have hinj : Set.InjOn (fun t : ℕ => t.primeFactors)
      (((Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t) : Finset ℕ) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp ht₁).2.2
    have h2 := (Finset.mem_filter.mp ht₂).2.2
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
  have himg : ((Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)).image
      (fun t => t.primeFactors) ⊆ (oddPrimes Y).powerset := by
    intro S hS
    rw [Finset.mem_image] at hS
    rcases hS with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht
    exact (Finset.mem_filter.mp (odd_sqf_primeFactors_mem_oddPrimes
      (Finset.mem_Icc.mp ht'.1).2 ht'.2.1 ht'.2.2)).1
  calc ∑ t ∈ (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t), (∏ p ∈ t.primeFactors, f p)
      = ∑ S ∈ ((Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)).image (fun t => t.primeFactors),
          ∏ p ∈ S, f p := (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, f p) hinj).symm
    _ ≤ ∑ S ∈ (oddPrimes Y).powerset, ∏ p ∈ S, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun S hS _ =>
          Finset.prod_nonneg fun p hp => hf p (Finset.mem_powerset.mp hS hp)
    _ = ∏ p ∈ oddPrimes Y, (1 + f p) := (prod_one_add_eq_sum_powerset (oddPrimes Y) f).symm
    _ ≤ Real.exp (∑ p ∈ oddPrimes Y, f p) := prod_one_add_le_exp_sum hf



lemma C2_val_pos : 0 < C2_val := by
  unfold C2_val
  have hsumm : Summable (fun p : ℕ =>
      Real.log (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) := by
    have hbase : Summable (fun p : ℕ => if 2 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
      have h1 : Summable (fun n : ℕ => (2 : ℝ) / ((n : ℝ)) ^ 2) := by
        simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (2 : ℝ)
      have hshift : Summable (fun p : ℕ => (2 : ℝ) / ((p - 1 : ℕ) : ℝ) ^ 2) := by
        refine (summable_nat_add_iff 1).mp ?_
        simpa using h1
      refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_) hshift
      split_ifs with hp
      · have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
        rw [hcast]
      · positivity
    refine Summable.of_norm_bounded (g := fun p : ℕ => if 2 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) hbase ?_
    intro p
    rw [Real.norm_eq_abs]
    split_ifs with h1 h2
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2
      have hu : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
        have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
      have hle1 : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith
      rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1)]
      have hlog_lb := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos]
        set t : ℝ := 1 / ((p : ℝ) - 1) ^ 2
        have ht0 : 0 ≤ t := by positivity
        have hrew : (2 / ((p : ℝ) - 1) ^ 2 + 1) * (1 - 1 / ((p : ℝ) - 1) ^ 2) = (2 * t + 1) * (1 - t) := by
          dsimp only [t]; ring
        rw [hrew]
        nlinarith [hu, ht0]
      linarith
    · exfalso; exact h2 (by omega)
    · simp; positivity
    · simp
  have hpos_each : ∀ p : ℕ, 0 < (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
    intro p; split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by nlinarith : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)]; nlinarith
      linarith
    · norm_num
  have hmul : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
    have hexp := hsumm.hasSum.rexp
    have hfun : (Real.exp ∘ fun p : ℕ => Real.log (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) =
        (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
      ext p; exact Real.exp_log (hpos_each p)
    rw [hfun] at hexp
    exact hexp.multipliable
  have hval : tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) =
      Real.exp (∑' p : ℕ, Real.log (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) := by
    have hexp := hsumm.hasSum.rexp
    have hfun : (Real.exp ∘ fun p : ℕ => Real.log (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) =
        (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
      ext p; exact Real.exp_log (hpos_each p)
    rw [hfun] at hexp
    exact hexp.tprod_eq
  rw [hval]
  exact Real.exp_pos _

lemma S_gold_fn_ge_two_C2 (v : ℕ) : 2 * C2_val ≤ S_gold_fn v := by
  unfold S_gold_fn
  have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ v.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h := prod_le_prod_real (s := v.primeFactors.filter (fun p => 2 < p))
      (f := fun _ => (1 : ℝ)) (g := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
      (fun _ _ => zero_le_one) (fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        rw [one_le_div (by linarith)]
        linarith)
    simpa using h
  have h2C2 : 0 ≤ 2 * C2_val := by linarith [C2_val_pos]
  nlinarith



private lemma singular_tail_caseA_bound {a M R₀ K Y : ℕ} {b c : ℤ} (ha : 1 ≤ a) (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀)
    (hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m) (hYR₀ : R₀ ≤ Y) :
    ∑ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (polyShiftK a b c K m) ≤ M),
        |singTerm (polyShiftK a b c K m) r| ≤
      4 * (a : ℝ) * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  let oddSqfM := (Finset.Icc 1 M).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g)
  let oddSqfY := (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)
  have hper_m : ∀ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (polyShiftK a b c K m) ≤ M),
        |singTerm (polyShiftK a b c K m) r| ≤
      (2 / Real.sqrt (R₀ : ℝ)) *
        (∑ g ∈ oddSqfM.filter (fun g => g ∣ polyShiftK a b c K m), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) *
        (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) := by
    intro m _
    let u := polyShiftK a b c K m
    let Rs := (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r u ≤ M)
    let Gt := (oddSqfM.filter (fun g => g ∣ u)) ×ˢ oddSqfY
    have hinj : Set.InjOn (fun r => (Nat.gcd r u, r / Nat.gcd r u)) (Rs : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      have h1 : Nat.gcd r₁ u = Nat.gcd r₂ u := congrArg Prod.fst heq
      have h2 : r₁ / Nat.gcd r₁ u = r₂ / Nat.gcd r₂ u := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ u),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ u), h2, h1]
    have himg : Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)) ⊆ Gt := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨r, hr, rfl⟩
      have hr' := Finset.mem_filter.mp hr
      have hrIoc := Finset.mem_Ioc.mp hr'.1
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      have hgpos : 1 ≤ Nat.gcd r u := Nat.pos_of_ne_zero hfac.2.2.2.2.1.ne_zero
      have htpos : 1 ≤ r / Nat.gcd r u := Nat.pos_of_ne_zero hfac.2.2.2.2.2.2.1.ne_zero
      have htY : r / Nat.gcd r u ≤ Y := le_trans (Nat.div_le_self r _) hrIoc.2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgpos, hr'.2.2.2⟩, hfac.2.2.2.1, hfac.2.2.2.2.1⟩, hfac.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htpos, htY⟩, hfac.2.2.2.2.2.1, hfac.2.2.2.2.2.2.1⟩⟩
    have hpt : ∀ r ∈ Rs, |singTerm u r| ≤
        (2 / Real.sqrt (R₀ : ℝ)) *
          ((Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
           (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrR₀ : (R₀ : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr'.1).1
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      rw [hfac.2.2.2.2.2.2.2]
      have hsqrt_gt : 1 ≤ Real.sqrt (r : ℝ) / Real.sqrt (R₀ : ℝ) := by
        rw [one_le_div (Real.sqrt_pos.mpr hR₀pos)]; exact Real.sqrt_le_sqrt hrR₀.le
      have hsqrt_mul : Real.sqrt (r : ℝ) = Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) * Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) := by
        have hrc : (r : ℝ) = ((Nat.gcd r u : ℕ) : ℝ) * ((r / Nat.gcd r u : ℕ) : ℝ) := by
          exact_mod_cast hfac.2.1
        rw [hrc, Real.sqrt_mul (Nat.cast_nonneg _)]
      calc 2 * (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)
          = (2 * (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) * 1 := (mul_one _).symm
        _ ≤ (2 * (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) *
              (Real.sqrt (r : ℝ) / Real.sqrt (R₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_gt (by positivity)
        _ = (2 / Real.sqrt (R₀ : ℝ)) *
              ((Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
               (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) := by
            rw [hsqrt_mul]; ring
    calc ∑ r ∈ Rs, |singTerm u r|
        ≤ ∑ r ∈ Rs, (2 / Real.sqrt (R₀ : ℝ)) *
            ((Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
             (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 / Real.sqrt (R₀ : ℝ)) *
            ∑ r ∈ Rs, (Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
              (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (2 / Real.sqrt (R₀ : ℝ)) *
            ∑ p ∈ Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)),
              (Real.sqrt (p.1 : ℝ) / (Nat.totient p.1 : ℝ)) * (Real.sqrt (p.2 : ℝ) / (Nat.totient p.2 : ℝ) ^ 2) := by
          rw [Finset.sum_image hinj]
      _ ≤ (2 / Real.sqrt (R₀ : ℝ)) *
            ∑ p ∈ Gt, (Real.sqrt (p.1 : ℝ) / (Nat.totient p.1 : ℝ)) *
              (Real.sqrt (p.2 : ℝ) / (Nat.totient p.2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by positivity)
      _ = (2 / Real.sqrt (R₀ : ℝ)) *
            (∑ g ∈ oddSqfM.filter (fun g => g ∣ u), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) *
            (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) := by
          dsimp only [Gt]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, mul_assoc]
  -- Bound ∑ t ∈ oddSqfY, √t / φ(t)^2 ≤ exp 4
  have hsum_t : ∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤ Real.exp 4 := by
    have hrew : ∀ t ∈ oddSqfY,
        Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 =
          ∏ p ∈ t.primeFactors, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      intro t ht
      have hsq : Squarefree t := (Finset.mem_filter.mp ht).2.2
      have hprod_t : (t : ℝ) = ∏ p ∈ t.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      have hsqrt_t : Real.sqrt (t : ℝ) = ∏ p ∈ t.primeFactors, Real.sqrt (p : ℝ) := by
        rw [hprod_t]; exact Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _
      have htot_t : (Nat.totient t : ℝ) = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
      rw [hsqrt_t, htot_t, ← Finset.prod_pow, Finset.prod_div_distrib]
    rw [Finset.sum_congr rfl hrew]
    exact (sum_odd_sqf_prod_le (Y := Y) (f := fun p => Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2)
      (fun _ _ => by positivity)).trans (Real.exp_le_exp.mpr (sum_sqrt_div_sub_one_sq_le _ fun p hp => (Finset.mem_filter.mp hp).2))
  -- Swap sum over m and g ∈ oddSqfM
  have hsum_mg : ∑ m ∈ Finset.Icc 1 M,
      ∑ g ∈ oddSqfM.filter (fun g => g ∣ polyShiftK a b c K m), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ) ≤
      2 * (a : ℝ) * (M : ℝ) * Real.exp 4 := by
    have hswap : ∑ m ∈ Finset.Icc 1 M,
        ∑ g ∈ oddSqfM.filter (fun g => g ∣ polyShiftK a b c K m), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ) =
        ∑ g ∈ oddSqfM,
          (((Finset.Icc 1 M).filter (fun m => g ∣ polyShiftK a b c K m)).card : ℝ) *
            (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hterm_g : ∀ g ∈ oddSqfM,
        (((Finset.Icc 1 M).filter (fun m => g ∣ polyShiftK a b c K m)).card : ℝ) *
          (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) ≤
        (2 * (a : ℝ) * (M : ℝ)) * ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
      intro g hg
      have hg' := Finset.mem_filter.mp hg
      have hgIcc := Finset.mem_Icc.mp hg'.1
      have hsq : Squarefree g := hg'.2.2
      have hcard := card_Icc_poly_dvd_le_real a b c ha M K g
        (by omega) hgIcc.2 hsq hpos
      have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgIcc.1
      have hprod_g : (2 : ℝ) ^ g.primeFactors.card * Real.sqrt (g : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) =
          ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
        have h1 : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        have hsqrt : Real.sqrt (g : ℝ) = ∏ p ∈ g.primeFactors, Real.sqrt (p : ℝ) := by
          rw [h1]; exact Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _
        have htot : (Nat.totient g : ℝ) = ∏ p ∈ g.primeFactors, ((p : ℝ) - 1) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
        have h2pow : (2 : ℝ) ^ g.primeFactors.card = ∏ _p ∈ g.primeFactors, (2 : ℝ) := by
          rw [Finset.prod_const]
        have hg_sq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hgpos.le
        have hsr_ne : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← h2pow, ← hsqrt, ← htot]
        have htot_ne : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hgIcc.1).ne'
        field_simp [hsr_ne, htot_ne]
        rw [sq, hg_sq]
      calc (((Finset.Icc 1 M).filter (fun m => g ∣ polyShiftK a b c K m)).card : ℝ) *
              (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ))
          ≤ ((a : ℝ) * (2 * (M : ℝ) * (2 : ℝ) ^ g.primeFactors.card / (g : ℝ))) *
              (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 * (a : ℝ) * (M : ℝ)) * ((2 : ℝ) ^ g.primeFactors.card * Real.sqrt (g : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ))) := by
            ring
        _ = (2 * (a : ℝ) * (M : ℝ)) * ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
            rw [hprod_g]
    calc ∑ g ∈ oddSqfM, (((Finset.Icc 1 M).filter (fun m => g ∣ polyShiftK a b c K m)).card : ℝ) *
            (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ))
        ≤ ∑ g ∈ oddSqfM, (2 * (a : ℝ) * (M : ℝ)) * ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hterm_g
      _ = (2 * (a : ℝ) * (M : ℝ)) * ∑ g ∈ oddSqfM, ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (a : ℝ) * (M : ℝ)) * Real.exp (∑ p ∈ oddPrimes M, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_odd_sqf_prod_le fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
            exact div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (by positivity)
      _ ≤ (2 * (a : ℝ) * (M : ℝ)) * Real.exp 4 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_two_div_sqrt_sub_one_le _ fun p hp => (Finset.mem_filter.mp hp).2)) (by positivity)
      _ = 2 * (a : ℝ) * (M : ℝ) * Real.exp 4 := by ring
  calc ∑ m ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (polyShiftK a b c K m) ≤ M),
          |singTerm (polyShiftK a b c K m) r|
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (2 / Real.sqrt (R₀ : ℝ)) *
            (∑ g ∈ oddSqfM.filter (fun g => g ∣ polyShiftK a b c K m), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) *
            (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) :=
        Finset.sum_le_sum hper_m
    _ = (2 / Real.sqrt (R₀ : ℝ)) * (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ g ∈ oddSqfM.filter (fun g => g ∣ polyShiftK a b c K m), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (2 / Real.sqrt (R₀ : ℝ)) * Real.exp 4 * (2 * (a : ℝ) * (M : ℝ) * Real.exp 4) := by
        have h1 : (2 / Real.sqrt (R₀ : ℝ)) * (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) ≤
            (2 / Real.sqrt (R₀ : ℝ)) * Real.exp 4 :=
          mul_le_mul_of_nonneg_left hsum_t (by positivity)
        exact mul_le_mul h1 hsum_mg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 4 * (a : ℝ) * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
        have h8 : Real.exp 4 * Real.exp 4 = Real.exp 8 := by rw [← Real.exp_add]; norm_num
        calc (2 / Real.sqrt (R₀ : ℝ)) * Real.exp 4 * (2 * (a : ℝ) * (M : ℝ) * Real.exp 4)
            = 4 * (a : ℝ) * (Real.exp 4 * Real.exp 4) * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by ring
          _ = 4 * (a : ℝ) * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by rw [h8]

private lemma singular_tail_caseB_bound {a N M R₀ K Y : ℕ} {b c : ℤ} (ha : 1 ≤ a) (hN10 : 10 ≤ N) (hM1 : 1 ≤ M)
    (hU : ∀ m ∈ Finset.Icc 1 M, 1 ≤ (K : ℤ) - polyVal a b c m ∧ (K : ℤ) - polyVal a b c m ≤ (N : ℤ)) :
    ∑ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (polyShiftK a b c K m)),
        |singTerm (polyShiftK a b c K m) r| ≤
      (a : ℝ) * (12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by
  have hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m := fun m hm => by linarith [(hU m hm).1]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let oddSqfY := (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)
  -- Sum over t ∈ oddSqfY of 1 / φ(t)^2 ≤ exp 4
  have hsum_t : ∑ t ∈ oddSqfY, (1 : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤ Real.exp 4 := by
    have hle : ∑ t ∈ oddSqfY, (1 : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤
        ∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have hsr : 1 ≤ Real.sqrt (t : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
      exact div_le_div_of_nonneg_right hsr (sq_nonneg _)
    have hrew : ∀ t ∈ oddSqfY,
        Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 =
          ∏ p ∈ t.primeFactors, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      intro t ht
      have hsq : Squarefree t := (Finset.mem_filter.mp ht).2.2
      have hprod_t : (t : ℝ) = ∏ p ∈ t.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      have hsqrt_t : Real.sqrt (t : ℝ) = ∏ p ∈ t.primeFactors, Real.sqrt (p : ℝ) := by
        rw [hprod_t]; exact Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _
      have htot_t : (Nat.totient t : ℝ) = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
      rw [hsqrt_t, htot_t, ← Finset.prod_pow, Finset.prod_div_distrib]
    have hbound : ∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤ Real.exp 4 := by
      rw [Finset.sum_congr rfl hrew]
      exact (sum_odd_sqf_prod_le (Y := Y)
        (f := fun p => Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) (fun _ _ => by positivity)).trans
        (Real.exp_le_exp.mpr (sum_sqrt_div_sub_one_sq_le _ fun p hp => (Finset.mem_filter.mp hp).2))
    exact hle.trans hbound
  -- Reduce sum over r to 2 * exp 4 * ∑ m, ∑_{g | u, odd sqf, g > M} 1/φ(g)
  have hred_m : ∀ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (polyShiftK a b c K m)),
        |singTerm (polyShiftK a b c K m) r| ≤
      2 * Real.exp 4 *
        ∑ g ∈ ((polyShiftK a b c K m).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
          (1 : ℝ) / (Nat.totient g : ℝ) := by
    intro m hm
    let u := polyShiftK a b c K m
    have hu1 : 1 ≤ u := by
      have h1 := (hU m hm).1
      dsimp only [u, polyShiftK]; omega
    let Rs := (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r u)
    let Gs := u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g)
    have hinj : Set.InjOn (fun r => (Nat.gcd r u, r / Nat.gcd r u)) (Rs : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      have h1 : Nat.gcd r₁ u = Nat.gcd r₂ u := congrArg Prod.fst heq
      have h2 : r₁ / Nat.gcd r₁ u = r₂ / Nat.gcd r₂ u := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ u),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ u), h2, h1]
    have himg : Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)) ⊆ Gs ×ˢ oddSqfY := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨r, hr, rfl⟩
      have hr' := Finset.mem_filter.mp hr
      have hrIoc := Finset.mem_Ioc.mp hr'.1
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      have htpos : 1 ≤ r / Nat.gcd r u := Nat.pos_of_ne_zero hfac.2.2.2.2.2.2.1.ne_zero
      have htY : r / Nat.gcd r u ≤ Y := le_trans (Nat.div_le_self r _) hrIoc.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac.1, by omega⟩, hfac.2.2.2.1, hfac.2.2.2.2.1, hr'.2.2.2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htpos, htY⟩, hfac.2.2.2.2.2.1, hfac.2.2.2.2.2.2.1⟩⟩
    have hpt : ∀ r ∈ Rs, |singTerm u r| =
        2 * ((1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      rw [hfac.2.2.2.2.2.2.2]; ring
    calc ∑ r ∈ Rs, |singTerm u r|
        = 2 * ∑ r ∈ Rs, (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2) := by
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      _ = 2 * ∑ p ∈ Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)),
            (1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ) ^ 2) := by
          rw [Finset.sum_image hinj]
      _ ≤ 2 * ∑ p ∈ Gs ×ˢ oddSqfY, (1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
      _ = 2 * (∑ t ∈ oddSqfY, (1 : ℝ) / (Nat.totient t : ℝ) ^ 2) *
            ∑ g ∈ Gs, (1 : ℝ) / (Nat.totient g : ℝ) := by
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; ring
      _ ≤ 2 * Real.exp 4 * ∑ g ∈ Gs, (1 : ℝ) / (Nat.totient g : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_t (by norm_num))
            (Finset.sum_nonneg fun _ _ => by positivity)
  -- For each m, split Gs into three covering families B1 (p > M), B2 (√M < p ≤ M), B3 (d ≤ M, M^2 < d^3)
  let B2_set := (oddPrimes M).filter (fun p => M < p ^ 2)
  let B3_set := ((Finset.Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d ∧ M ^ 2 < d ^ 3))
  have hcover_m : ∀ m ∈ Finset.Icc 1 M,
      ∑ g ∈ ((polyShiftK a b c K m).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
        (1 : ℝ) / (Nat.totient g : ℝ) ≤
      6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      (3 * Real.log (N : ℝ)) * (∑ p ∈ B2_set.filter (fun p => p ∣ polyShiftK a b c K m), (1 : ℝ) / ((p : ℝ) - 1)) +
      (3 * Real.log (N : ℝ)) * (∑ d ∈ B3_set.filter (fun d => d ∣ polyShiftK a b c K m), (1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro m hm
    let u := polyShiftK a b c K m
    have hu1 : 1 ≤ u := by
      have h1 := (hU m hm).1
      dsimp only [u, polyShiftK]; omega
    have huN : u ≤ N := by
      have h2 := (hU m hm).2
      dsimp only [u, polyShiftK]; omega
    have hu_card3 : (u.primeFactors.card : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by
      linarith [primeFactors_card_le_two_log hu1 huN]
    let Gs := u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g)
    let P1 := u.primeFactors.filter (fun p => 2 < p ∧ M < p)
    let P2 := B2_set.filter (fun p => p ∣ u)
    let D3 := B3_set.filter (fun d => d ∣ u)
    let cov1 := P1.biUnion fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g)
    let cov2 := P2.biUnion fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g)
    let cov3 := D3.biUnion fun d => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g)
    have hsub : Gs ⊆ cov1 ∪ (cov2 ∪ cov3) := by
      intro g hg
      have hg' := Finset.mem_filter.mp hg
      have hgu : g ∣ u := Nat.dvd_of_mem_divisors hg'.1
      have hg_odd : ¬ 2 ∣ g := hg'.2.1
      have hg_sq : Squarefree g := hg'.2.2.1
      have hgM : M < g := hg'.2.2.2
      by_cases hbig : ∃ p ∈ g.primeFactors, M < p ^ 2
      · rcases hbig with ⟨p, hp, hp2M⟩
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hp
        have hpu : p ∣ u := dvd_trans hpg hgu
        have hp2lt : 2 < p := lt_of_le_of_ne hpr.two_le (fun h : 2 = p => hg_odd (h.symm ▸ hpg))
        by_cases hpM : M < p
        · apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu, by omega⟩, hp2lt, hpM⟩,
            Finset.mem_filter.mpr ⟨hg'.1, hg_odd, hg_sq, hpg⟩⟩
        · apply Finset.mem_union_right; apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpr, hp2lt⟩, hp2M⟩, hpu⟩,
            Finset.mem_filter.mpr ⟨hg'.1, hg_odd, hg_sq, hpg⟩⟩
      · push Not at hbig
        obtain ⟨d, hdg, hdM, hd3⟩ := sqf_divisor_in_interval hg_sq hM1 hgM hbig
        have hdu : d ∣ u := dvd_trans hdg hgu
        have hd_odd : ¬ 2 ∣ d := fun h => hg_odd (dvd_trans h hdg)
        have hd_sq : Squarefree d := hg_sq.squarefree_of_dvd hdg
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd_sq.ne_zero
        apply Finset.mem_union_right; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨d,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdM⟩, hd_odd, hd_sq, hd3⟩, hdu⟩,
          Finset.mem_filter.mpr ⟨hg'.1, hg_odd, hg_sq, hdg⟩⟩
    have hcov1 : ∑ g ∈ cov1, (1 : ℝ) / (Nat.totient g : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
      have h1 := SingleNMajorMainAndSieveL2Aux.sum_biUnion_le_of_nonneg (s := P1)
        (t := fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g))
        (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
      have h2 : ∀ p ∈ P1, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g),
          (1 : ℝ) / (Nat.totient g : ℝ) ≤ (3 * Real.log (N : ℝ)) / (M : ℝ) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
        have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp'.1
        have hpodd : ¬ 2 ∣ p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h; omega
        have hb := sum_odd_sqf_dvd_inv_totient_le hu1 hpu hpodd hpr.squarefree
        have htot_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
        have hinv : 1 / (Nat.totient p : ℝ) ≤ 1 / (M : ℝ) := by
          rw [htot_p]
          refine div_le_div_of_nonneg_left zero_le_one hMpos ?_
          have : M + 1 ≤ p := hp'.2.2
          have : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
          linarith
        calc ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g), (1 : ℝ) / (Nat.totient g : ℝ)
            ≤ (1 / (Nat.totient p : ℝ)) * ((u.primeFactors.card : ℝ) + 1) := hb
          _ ≤ (1 / (M : ℝ)) * (3 * Real.log (N : ℝ)) :=
              mul_le_mul hinv hu_card3 (by positivity) (by positivity)
          _ = (3 * Real.log (N : ℝ)) / (M : ℝ) := by ring
      have hP1_card : (P1.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have hsubP : P1 ⊆ u.primeFactors := Finset.filter_subset _ _
        exact le_trans (by exact_mod_cast Finset.card_le_card hsubP) (primeFactors_card_le_two_log hu1 huN)
      calc ∑ g ∈ cov1, (1 : ℝ) / (Nat.totient g : ℝ)
          ≤ ∑ p ∈ P1, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g),
              (1 : ℝ) / (Nat.totient g : ℝ) := h1
        _ ≤ ∑ _p ∈ P1, (3 * Real.log (N : ℝ)) / (M : ℝ) := Finset.sum_le_sum h2
        _ = (P1.card : ℝ) * ((3 * Real.log (N : ℝ)) / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.log (N : ℝ)) * ((3 * Real.log (N : ℝ)) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hP1_card (by positivity)
        _ = 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by ring
    have hcov2 : ∑ g ∈ cov2, (1 : ℝ) / (Nat.totient g : ℝ) ≤
        (3 * Real.log (N : ℝ)) * ∑ p ∈ P2, (1 : ℝ) / ((p : ℝ) - 1) := by
      have h1 := SingleNMajorMainAndSieveL2Aux.sum_biUnion_le_of_nonneg (s := P2)
        (t := fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g))
        (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
      have h2 : ∀ p ∈ P2, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g),
          (1 : ℝ) / (Nat.totient g : ℝ) ≤ (3 * Real.log (N : ℝ)) * ((1 : ℝ) / ((p : ℝ) - 1)) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpr_info := (Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1).2
        have hpodd : ¬ 2 ∣ p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr_info.1).mp h; omega
        have hb := sum_odd_sqf_dvd_inv_totient_le hu1 hp'.2 hpodd hpr_info.1.squarefree
        have htot_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.totient_prime hpr_info.1, Nat.cast_sub hpr_info.1.one_le, Nat.cast_one]
        rw [htot_p] at hb
        calc ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g), (1 : ℝ) / (Nat.totient g : ℝ)
            ≤ (1 / ((p : ℝ) - 1)) * ((u.primeFactors.card : ℝ) + 1) := hb
          _ ≤ (1 / ((p : ℝ) - 1)) * (3 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_card3 (by
                have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr_info.2
                exact div_nonneg zero_le_one (by linarith))
          _ = (3 * Real.log (N : ℝ)) * (1 / ((p : ℝ) - 1)) := mul_comm _ _
      exact h1.trans ((Finset.sum_le_sum h2).trans_eq (Finset.mul_sum _ _ _).symm)
    have hcov3 : ∑ g ∈ cov3, (1 : ℝ) / (Nat.totient g : ℝ) ≤
        (3 * Real.log (N : ℝ)) * ∑ d ∈ D3, (1 : ℝ) / (Nat.totient d : ℝ) := by
      have h1 := SingleNMajorMainAndSieveL2Aux.sum_biUnion_le_of_nonneg (s := D3)
        (t := fun d => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g))
        (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
      have h2 : ∀ d ∈ D3, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
          (1 : ℝ) / (Nat.totient g : ℝ) ≤ (3 * Real.log (N : ℝ)) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
        intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hdB := Finset.mem_filter.mp hd'.1
        have hb := sum_odd_sqf_dvd_inv_totient_le hu1 hd'.2 hdB.2.1 hdB.2.2.1
        calc ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g), (1 : ℝ) / (Nat.totient g : ℝ)
            ≤ (1 / (Nat.totient d : ℝ)) * ((u.primeFactors.card : ℝ) + 1) := hb
          _ ≤ (1 / (Nat.totient d : ℝ)) * (3 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_card3 (by positivity)
          _ = (3 * Real.log (N : ℝ)) * (1 / (Nat.totient d : ℝ)) := mul_comm _ _
      exact h1.trans ((Finset.sum_le_sum h2).trans_eq (Finset.mul_sum _ _ _).symm)
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ))
      hsub fun _ _ _ => by positivity
    have hu12 := SingleNMajorMainAndSieveL2Aux.sum_union_le_of_nonneg (s := cov1) (t := cov2 ∪ cov3)
      (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
    have hu23 := SingleNMajorMainAndSieveL2Aux.sum_union_le_of_nonneg (s := cov2) (t := cov3)
      (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
    linarith
  -- Bound the three summed-over-m parts:
  -- Part B1: ∑_{m=1}^M 6 (log N)^2 / M = 6 (log N)^2
  have hB1 : ∑ _m ∈ Finset.Icc 1 M, 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) = 6 * (Real.log (N : ℝ)) ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hMpos.ne']
  -- Part B2: ∑ m, ∑_{p ∈ B2, p | K - m^2} 1/(p-1) ≤ 8 √M
  have hB2 : ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ B2_set.filter (fun p => p ∣ polyShiftK a b c K m), (1 : ℝ) / ((p : ℝ) - 1) ≤
      8 * (a : ℝ) * Real.sqrt (M : ℝ) := by
    have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ B2_set.filter (fun p => p ∣ polyShiftK a b c K m), (1 : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ B2_set, (((Finset.Icc 1 M).filter (fun m => p ∣ polyShiftK a b c K m)).card : ℝ) * (1 / ((p : ℝ) - 1)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hL1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.mpr hM1
    have hsub_Icc : B2_set ⊆ Finset.Icc (Nat.sqrt M + 1) M := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp'.1).1).2
      have hgt : Nat.sqrt M < p := by
        by_contra hle; push Not at hle
        have hsq1 : p ^ 2 ≤ (Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hle 2
        have hsq2 : (Nat.sqrt M) ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, hpM⟩
    have hpt : ∀ p ∈ B2_set,
        (((Finset.Icc 1 M).filter (fun m => p ∣ polyShiftK a b c K m)).card : ℝ) * (1 / ((p : ℝ) - 1)) ≤
        (4 * (a : ℝ) * (M : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_op := Finset.mem_filter.mp hp'.1
      have hpr : p.Prime := hp_op.2.1
      have hpIcc := Finset.mem_Icc.mp hp_op.1
      have hcard := card_Icc_poly_dvd_le_real a b c ha M K p
        hpr.pos hpIcc.2 hpr.squarefree hpos
      rw [hpr.primeFactors, Finset.card_singleton, pow_one] at hcard
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_op.2.2
      calc (((Finset.Icc 1 M).filter (fun m => p ∣ polyShiftK a b c K m)).card : ℝ) * (1 / ((p : ℝ) - 1))
          ≤ ((a : ℝ) * (2 * (M : ℝ) * 2 / (p : ℝ))) * (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one (by linarith))
        _ = (4 * (a : ℝ) * (M : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]; ring
    have hinv_sqrt : (1 : ℝ) / (Nat.sqrt M : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by
      have hLpos : (0 : ℝ) < (Nat.sqrt M : ℝ) := by exact_mod_cast hL1
      have hlt : M < (Nat.sqrt M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
      have hltR : (M : ℝ) < ((Nat.sqrt M : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsr : Real.sqrt (M : ℝ) ≤ (Nat.sqrt M : ℝ) + 1 := by
        have h1 := Real.sqrt_le_sqrt hltR.le
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hLge1 : (1 : ℝ) ≤ (Nat.sqrt M : ℝ) := by exact_mod_cast hL1
      rw [div_le_div_iff₀ hLpos (Real.sqrt_pos.mpr hMpos)]
      nlinarith
    calc ∑ p ∈ B2_set, (((Finset.Icc 1 M).filter (fun m => p ∣ polyShiftK a b c K m)).card : ℝ) * (1 / ((p : ℝ) - 1))
        ≤ ∑ p ∈ B2_set, (4 * (a : ℝ) * (M : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := Finset.sum_le_sum hpt
      _ = (4 * (a : ℝ) * (M : ℝ)) * ∑ p ∈ B2_set, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [← Finset.mul_sum]
      _ ≤ (4 * (a : ℝ) * (M : ℝ)) * ∑ k ∈ Finset.Icc (Nat.sqrt M + 1) M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
              have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))) (by positivity)
      _ ≤ (4 * (a : ℝ) * (M : ℝ)) * (1 / (Nat.sqrt M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_k_mul_k_sub_one_le (Nat.sqrt M) M hL1) (by positivity)
      _ ≤ (4 * (a : ℝ) * (M : ℝ)) * (2 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
      _ = 8 * (a : ℝ) * Real.sqrt (M : ℝ) := by
          have hsqM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
          have hsne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
          field_simp [hsne]; nlinarith [hsqM]
  -- Part B3: ∑ m, ∑_{d ∈ B3, d | K - m^2} 1/φ(d) ≤ 2 * exp 8 * √M
  have hB3 : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ B3_set.filter (fun d => d ∣ polyShiftK a b c K m), (1 : ℝ) / (Nat.totient d : ℝ) ≤
      2 * (a : ℝ) * Real.exp 8 * Real.sqrt (M : ℝ) := by
    have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ B3_set.filter (fun d => d ∣ polyShiftK a b c K m), (1 : ℝ) / (Nat.totient d : ℝ) =
        ∑ d ∈ B3_set, (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ) * (1 / (Nat.totient d : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hpt : ∀ d ∈ B3_set,
        (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ) * (1 / (Nat.totient d : ℝ)) ≤
        (2 * (a : ℝ) * Real.sqrt (M : ℝ)) *
          ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hdIcc := Finset.mem_Icc.mp hd'.1
      have hsq : Squarefree d := hd'.2.2.1
      have hd3 : M ^ 2 < d ^ 3 := hd'.2.2.2
      have hcard := card_Icc_poly_dvd_le_real a b c ha M K d
        (by omega) hdIcc.2 hsq hpos
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdIcc.1
      have hfr_le : Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)) ≤ (d : ℝ) := by
        have hM2d3 : (M : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by exact_mod_cast hd3.le
        have hpow4 : (Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) ^ 4 ≤ (d : ℝ) ^ 4 := by
          have h1 : (Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) ^ 4 =
              (Real.sqrt (M : ℝ) ^ 2) ^ 2 * ((Real.sqrt (Real.sqrt (d : ℝ)) ^ 2) ^ 2) := by ring
          rw [h1, Real.sq_sqrt hMpos.le, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hdpos.le]
          calc (M : ℝ) ^ 2 * (d : ℝ) ≤ (d : ℝ) ^ 3 * (d : ℝ) := mul_le_mul_of_nonneg_right hM2d3 hdpos.le
            _ = (d : ℝ) ^ 4 := by ring
        have hnn1 : 0 ≤ Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)) := by positivity
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt hdpos.le (by norm_num : 4 ≠ 0)
        linarith
      have hM_div_d : (M : ℝ) / (d : ℝ) ≤ Real.sqrt (M : ℝ) / Real.sqrt (Real.sqrt (d : ℝ)) := by
        rw [div_le_div_iff₀ hdpos (by positivity)]
        have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
        calc (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))
            = Real.sqrt (M : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) := by rw [← mul_assoc, hsqM]
          _ ≤ Real.sqrt (M : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hfr_le (Real.sqrt_nonneg _)
      have hprod_d : (2 : ℝ) ^ d.primeFactors.card / (Real.sqrt (Real.sqrt (d : ℝ)) * (Nat.totient d : ℝ)) =
          ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
        have h1 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        have hfr_d : Real.sqrt (Real.sqrt (d : ℝ)) = ∏ p ∈ d.primeFactors, Real.sqrt (Real.sqrt (p : ℝ)) := by
          rw [h1, Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _, Real.sqrt_prod _ fun _ _ => Real.sqrt_nonneg _]
        have htot : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
        have h2pow : (2 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
          rw [Finset.prod_const]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← h2pow, ← hfr_d, ← htot]
      calc (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ) * (1 / (Nat.totient d : ℝ))
          ≤ ((a : ℝ) * (2 * (M : ℝ) * (2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) * (1 / (Nat.totient d : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 * (a : ℝ)) * ((M : ℝ) / (d : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by ring
        _ ≤ (2 * (a : ℝ)) * (Real.sqrt (M : ℝ) / Real.sqrt (Real.sqrt (d : ℝ))) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_div_d (by positivity)) (by positivity)
        _ = (2 * (a : ℝ) * Real.sqrt (M : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (Real.sqrt (Real.sqrt (d : ℝ)) * (Nat.totient d : ℝ))) := by
            ring
        _ = (2 * (a : ℝ) * Real.sqrt (M : ℝ)) * ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
            rw [hprod_d]
    have hsubM : B3_set ⊆ (Finset.Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hd'.1, hd'.2.1, hd'.2.2.1⟩
    calc ∑ d ∈ B3_set, (((Finset.Icc 1 M).filter (fun m => d ∣ polyShiftK a b c K m)).card : ℝ) * (1 / (Nat.totient d : ℝ))
        ≤ ∑ d ∈ B3_set, (2 * (a : ℝ) * Real.sqrt (M : ℝ)) *
            ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hpt
      _ = (2 * (a : ℝ) * Real.sqrt (M : ℝ)) * ∑ d ∈ B3_set,
            ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (a : ℝ) * Real.sqrt (M : ℝ)) * ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
            ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ =>
            Finset.prod_nonneg fun p hp => by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (by positivity)
      _ ≤ (2 * (a : ℝ) * Real.sqrt (M : ℝ)) * Real.exp (∑ p ∈ oddPrimes M, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_odd_sqf_prod_le fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
            exact div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (by positivity)
      _ ≤ (2 * (a : ℝ) * Real.sqrt (M : ℝ)) * Real.exp 8 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_two_div_fourth_root_sub_one_le _ fun p hp => (Finset.mem_filter.mp hp).2)) (by positivity)
      _ = 2 * (a : ℝ) * Real.exp 8 * Real.sqrt (M : ℝ) := by ring
  -- Combine all three parts
  have hsum_G : ∑ m ∈ Finset.Icc 1 M,
      ∑ g ∈ ((polyShiftK a b c K m).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
        (1 : ℝ) / (Nat.totient g : ℝ) ≤
      (a : ℝ) * (6 * (Real.log (N : ℝ)) ^ 2 +
        24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by
    calc ∑ m ∈ Finset.Icc 1 M, _
        ≤ ∑ m ∈ Finset.Icc 1 M,
            (6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
             (3 * Real.log (N : ℝ)) * (∑ p ∈ B2_set.filter (fun p => p ∣ polyShiftK a b c K m), (1 : ℝ) / ((p : ℝ) - 1)) +
             (3 * Real.log (N : ℝ)) * (∑ d ∈ B3_set.filter (fun d => d ∣ polyShiftK a b c K m), (1 : ℝ) / (Nat.totient d : ℝ))) :=
          Finset.sum_le_sum hcover_m
      _ = (∑ _m ∈ Finset.Icc 1 M, 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) +
          (3 * Real.log (N : ℝ)) * (∑ m ∈ Finset.Icc 1 M, ∑ p ∈ B2_set.filter (fun p => p ∣ polyShiftK a b c K m), (1 : ℝ) / ((p : ℝ) - 1)) +
          (3 * Real.log (N : ℝ)) * (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ B3_set.filter (fun d => d ∣ polyShiftK a b c K m), (1 : ℝ) / (Nat.totient d : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (a : ℝ) * (6 * (Real.log (N : ℝ)) ^ 2) +
          (3 * Real.log (N : ℝ)) * (8 * (a : ℝ) * Real.sqrt (M : ℝ)) +
          (3 * Real.log (N : ℝ)) * (2 * (a : ℝ) * Real.exp 8 * Real.sqrt (M : ℝ)) := by
          rw [hB1]
          have h1 : 6 * (Real.log (N : ℝ)) ^ 2 ≤ (a : ℝ) * (6 * (Real.log (N : ℝ)) ^ 2) := by
            nlinarith [ha1, sq_nonneg (Real.log (N : ℝ))]
          have h2 := mul_le_mul_of_nonneg_left hB2 (by linarith : 0 ≤ 3 * Real.log (N : ℝ))
          have h3 := mul_le_mul_of_nonneg_left hB3 (by linarith : 0 ≤ 3 * Real.log (N : ℝ))
          linarith
      _ = (a : ℝ) * (6 * (Real.log (N : ℝ)) ^ 2 + 24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
          6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by ring
  calc ∑ m ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (polyShiftK a b c K m)),
          |singTerm (polyShiftK a b c K m) r|
      ≤ ∑ m ∈ Finset.Icc 1 M,
          2 * Real.exp 4 * ∑ g ∈ ((polyShiftK a b c K m).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
            (1 : ℝ) / (Nat.totient g : ℝ) := Finset.sum_le_sum hred_m
    _ = (2 * Real.exp 4) * ∑ m ∈ Finset.Icc 1 M,
          ∑ g ∈ ((polyShiftK a b c K m).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
            (1 : ℝ) / (Nat.totient g : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * Real.exp 4) * ((a : ℝ) * (6 * (Real.log (N : ℝ)) ^ 2 + 24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
          6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_G (by positivity)
    _ = (a : ℝ) * (12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by
        have h12 : Real.exp 4 * Real.exp 8 = Real.exp 12 := by rw [← Real.exp_add]; norm_num
        calc (2 * Real.exp 4) * ((a : ℝ) * (6 * (Real.log (N : ℝ)) ^ 2 + 24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
              6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)))
            = (a : ℝ) * (12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
              48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
              12 * (Real.exp 4 * Real.exp 8) * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by ring
          _ = _ := by rw [h12]

theorem poly_singular_tail_bound {a : ℕ} {b c : ℤ} (ha : 1 ≤ a)
    {φ : ℝ → ℝ} {Kφ0 : ℝ} (hKφ0 : 0 ≤ Kφ0)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN10 : 10 ≤ N) (hKeq : N = 2 * K) (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀)
    (hU : ∀ m ∈ Finset.Icc 1 M, 1 ≤ (K : ℤ) - polyVal a b c m ∧ (K : ℤ) - polyVal a b c m ≤ (N : ℤ)) :
    |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c K m) r) -
          S_gold_fn (((N : ℤ) - 2 * polyVal a b c m).toNat))| ≤
      (a : ℝ) * Kφ0 * (4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
        12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by
  have hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c m := fun m hm => by linarith [(hU m hm).1]
  set B : ℝ := (a : ℝ) * Kφ0 * (4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
      12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
      48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
      12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ))
  have hfin : ∀ Y : ℕ, R₀ ≤ Y →
      |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c K m) r) -
          (∑ r ∈ Finset.Icc 1 Y, singTerm (polyShiftK a b c K m) r))| ≤ B := by
    intro Y hYR₀
    have hIcc_split : ∀ u : ℕ,
        (∑ r ∈ Finset.Icc 1 R₀, singTerm u r) - (∑ r ∈ Finset.Icc 1 Y, singTerm u r) =
        -(∑ r ∈ Finset.Ioc R₀ Y, singTerm u r) := by
      intro u
      have hdisj : Disjoint (Finset.Icc 1 R₀) (Finset.Ioc R₀ Y) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have hunion : Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ Y = Finset.Icc 1 Y := by
        ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hsum := Finset.sum_union hdisj (f := singTerm u)
      rw [hunion] at hsum; linarith
    have hsplit_r : ∀ m ∈ Finset.Icc 1 M,
        ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (polyShiftK a b c K m) r| =
        (∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (polyShiftK a b c K m) ≤ M),
          |singTerm (polyShiftK a b c K m) r|) +
        (∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (polyShiftK a b c K m)),
          |singTerm (polyShiftK a b c K m) r|) := by
      intro m _
      have h0 : ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (polyShiftK a b c K m) r| =
          ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r), |singTerm (polyShiftK a b c K m) r| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : ¬ 2 ∣ r ∧ Squarefree r
        · rw [if_pos h]
        · rw [if_neg h, singTerm_eq_prod_primes, if_neg h, abs_zero]
      rw [h0]
      have hp := Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r))
        (fun r => Nat.gcd r (polyShiftK a b c K m) ≤ M) (fun r => |singTerm (polyShiftK a b c K m) r|)
      rw [← hp]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter, not_le]; tauto
    have hA := singular_tail_caseA_bound ha hM1 hR₀ hpos hYR₀
    have hB := singular_tail_caseB_bound (R₀ := R₀) (Y := Y) ha hN10 hM1 hU
    calc |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c K m) r) -
              (∑ r ∈ Finset.Icc 1 Y, singTerm (polyShiftK a b c K m) r))|
        ≤ ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) *
            ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c K m) r) -
              (∑ r ∈ Finset.Icc 1 Y, singTerm (polyShiftK a b c K m) r))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, Kφ0 * ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (polyShiftK a b c K m) r| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [hIcc_split, abs_mul, abs_neg]
          exact mul_le_mul (hφbdd _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hKφ0
      _ = Kφ0 * ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (polyShiftK a b c K m) r| := by
          rw [← Finset.mul_sum]
      _ = Kφ0 * ((∑ m ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.Ioc R₀ Y).filter
            (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (polyShiftK a b c K m) ≤ M), |singTerm (polyShiftK a b c K m) r|) +
          (∑ m ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.Ioc R₀ Y).filter
            (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (polyShiftK a b c K m)), |singTerm (polyShiftK a b c K m) r|)) := by
          rw [Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib]
      _ ≤ B := by
          dsimp only [B]
          have hsumAB :
              (∑ m ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.Ioc R₀ Y).filter
                (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (polyShiftK a b c K m) ≤ M), |singTerm (polyShiftK a b c K m) r|) +
              (∑ m ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.Ioc R₀ Y).filter
                (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (polyShiftK a b c K m)), |singTerm (polyShiftK a b c K m) r|) ≤
              (a : ℝ) * (4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
                12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
                48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
                12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by
            have hA' : 4 * (a : ℝ) * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) =
                (a : ℝ) * (4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ)) := by ring
            linarith
          have hm := mul_le_mul_of_nonneg_left hsumAB hKφ0
          linarith
  have htend_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ),
      (∀ m ∈ s, Tendsto (fun Y => f m Y) atTop (𝓝 (g m))) →
      Tendsto (fun Y => ∑ m ∈ s, f m Y) atTop (𝓝 (∑ m ∈ s, g m)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp [tendsto_const_nhds]
    | @insert a t hat ih =>
      intro f g hfg
      have heq : (fun Y => ∑ m ∈ insert a t, f m Y) = (fun Y => f a Y + ∑ m ∈ t, f m Y) := by
        ext Y; exact Finset.sum_insert hat
      rw [heq, Finset.sum_insert hat]
      exact (hfg a (Finset.mem_insert_self a t)).add
        (ih f g fun m hm => hfg m (Finset.mem_insert_of_mem hm))
  have htend : Tendsto (fun Y : ℕ =>
      |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c K m) r) -
          (∑ r ∈ Finset.Icc 1 Y, singTerm (polyShiftK a b c K m) r))|)
      atTop (𝓝 |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c K m) r) - S_gold_fn (((N : ℤ) - 2 * polyVal a b c m).toNat))|) := by
    refine Filter.Tendsto.abs ?_
    refine htend_sum _ _ _ fun m hm => ?_
    have hu1 : 1 ≤ polyShiftK a b c K m := by
      have h1 := (hU m hm).1; dsimp only [polyShiftK]; omega
    have h2u : 2 * polyShiftK a b c K m = ((N : ℤ) - 2 * polyVal a b c m).toNat := by
      have h1 := (hU m hm).1; dsimp only [polyShiftK]; omega
    have ht := tendsto_singular_trunc_sum hu1
    rw [h2u] at ht
    exact (tendsto_const_nhds.sub ht).const_mul _
  exact le_of_tendsto htend (Filter.eventually_ge_atTop R₀ |>.mono hfin)


end

end Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail
