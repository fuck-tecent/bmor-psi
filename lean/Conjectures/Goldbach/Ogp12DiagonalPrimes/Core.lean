import Conjectures.Goldbach.Ogp12DiagonalWeighted.Endpoint
import Conjectures.Goldbach.Ogp12DiagonalWeighted.LocalDensity
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Progressions

namespace Conjectures.Goldbach.Ogp12DiagonalPrimes_aux

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset Filter ArithmeticFunction MeasureTheory Topology
noncomputable section

def pairCount (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ :=
  (((pairs a b y q c).filter (fun z => z.1.Prime ∧ (normSq a b z).Prime)).card : ℝ)

def primeMass (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ :=
  pairCount a b y q c / 2

def primeIntegral (a b : ℕ) (y : ℝ) : ℝ :=
  (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
    let w := (a : ℝ) * u ^ 2 + b * v ^ 2
    if 3 ≤ w ∧ w ≤ y then 1 / (Real.log u * Real.log w) else 0) / 2

def primeMain (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ := density a b q c * primeIntegral a b y

def primeErr (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ := |primeMass a b y q c - primeMain a b y q c|

def unweightedWeight (a b : ℕ) (z : ℕ × ℤ) : ℝ :=
  if z.1.Prime then vonMangoldt (normSq a b z) else 0

def unweightedMass (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ pairs a b y q c, unweightedWeight a b z

def deweightedWeight (a b : ℕ) (z : ℕ × ℤ) : ℝ :=
  if z.1.Prime then vonMangoldt (normSq a b z) / Real.log (normSq a b z) else 0

def deweightedMass (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ pairs a b y q c, deweightedWeight a b z

def unweightedIntegral (a b : ℕ) (y : ℝ) : ℝ :=
  ∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
    if (a : ℝ) * u ^ 2 + b * v ^ 2 ≤ y then 1 / Real.log u else 0

def unweightedMain (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ := density a b q c * unweightedIntegral a b y

def unweightedErr (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ :=
  |unweightedMass a b y q c - unweightedMain a b y q c|

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  exact one_le_log_three.trans (Real.log_le_log (by norm_num) (by norm_num))

lemma inv_log_two_le_two : 1 / Real.log 2 ≤ 2 := by
  rw [div_le_iff₀ (by linarith [half_le_log_two])]
  linarith [half_le_log_two]

lemma pairCount_nonneg (a b : ℕ) (y : ℝ) (q c : ℕ) : 0 ≤ pairCount a b y q c :=
  Nat.cast_nonneg _

lemma primeMass_nonneg (a b : ℕ) (y : ℝ) (q c : ℕ) : 0 ≤ primeMass a b y q c :=
  div_nonneg (pairCount_nonneg a b y q c) (by norm_num)

lemma pairs_mono (a b : ℕ) {s t : ℝ} (hst : s ≤ t) (q c : ℕ) :
    pairs a b s q c ⊆ pairs a b t q c := by
  intro z hz
  have hfl : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  have hfli : (⌊s⌋₊ : ℤ) ≤ (⌊t⌋₊ : ℤ) := Int.ofNat_le.mpr hfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_pairs.mp hz
  exact mem_pairs.mpr ⟨h1, h2.trans hfl, (neg_le_neg hfli).trans h3, h4.trans hfli,
    h5.trans hfl, h6⟩

theorem pairCount_mono (a b q c : ℕ) : Monotone (fun y => pairCount a b y q c) := by
  intro s t hst
  unfold pairCount
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (pairs_mono a b hst q c)))

theorem primeMass_mono (a b q c : ℕ) : Monotone (fun y => primeMass a b y q c) := by
  intro s t hst
  unfold primeMass
  exact div_le_div_of_nonneg_right (pairCount_mono a b q c hst) (by norm_num)

lemma primeMass_zero {a b : ℕ} (ha : 0 < a) (q c : ℕ) : primeMass a b 0 q c = 0 := by
  have h : pairs a b 0 q c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    simpa using normSq_mem ha hz
  simp [primeMass, pairCount, h]

lemma primeMass_le_pairCount (a b : ℕ) (y : ℝ) (q c : ℕ) :
    primeMass a b y q c ≤ pairCount a b y q c := by
  unfold primeMass
  have h := pairCount_nonneg a b y q c
  linarith

lemma unweightedWeight_nonneg (a b : ℕ) (z : ℕ × ℤ) : 0 ≤ unweightedWeight a b z := by
  unfold unweightedWeight
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

lemma unweightedWeight_le_two_weight (a b : ℕ) (z : ℕ × ℤ) :
    unweightedWeight a b z ≤ 2 * weight a b z := by
  unfold unweightedWeight weight
  split
  next hp =>
    rw [vonMangoldt_apply_prime hp]
    have hl : (1 / 2 : ℝ) ≤ Real.log z.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hp.two_le))
    nlinarith [vonMangoldt_nonneg (n := normSq a b z)]
  next => exact mul_nonneg (by norm_num) (weight_nonneg a b z)

lemma unweightedMass_nonneg (a b : ℕ) (y : ℝ) (q c : ℕ) : 0 ≤ unweightedMass a b y q c :=
  sum_nonneg fun z _ => unweightedWeight_nonneg a b z

lemma unweightedMass_mono (a b q c : ℕ) : Monotone (fun y => unweightedMass a b y q c) := by
  intro s t hst
  exact sum_le_sum_of_subset_of_nonneg (pairs_mono a b hst q c)
    (fun z _ _ => unweightedWeight_nonneg a b z)

lemma unweightedMass_le_two_mass (a b : ℕ) (y : ℝ) (q c : ℕ) :
    unweightedMass a b y q c ≤ 2 * mass a b y q c := by
  rw [unweightedMass, mass, mul_sum]
  exact sum_le_sum fun z _ => unweightedWeight_le_two_weight a b z

lemma four_le_normSq_of_prime {a b : ℕ} (ha : 0 < a) {z : ℕ × ℤ} (hp : z.1.Prime) :
    4 ≤ normSq a b z := by
  rw [normSq_eq]
  have h2 : 2 ≤ z.1 := hp.two_le
  have h4 : 4 ≤ a * z.1 ^ 2 := by nlinarith
  omega

lemma pairCount_le_two_mass {a b : ℕ} (ha : 0 < a) (y : ℝ) (q c : ℕ) :
    pairCount a b y q c ≤ 2 * mass a b y q c := by
  rw [pairCount, show (((pairs a b y q c).filter
        (fun z => z.1.Prime ∧ (normSq a b z).Prime)).card : ℝ) =
      ∑ _z ∈ (pairs a b y q c).filter (fun z => z.1.Prime ∧ (normSq a b z).Prime), (1 : ℝ) by simp,
    mass, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun z => z.1.Prime ∧ (normSq a b z).Prime) (pairs a b y q c))
    (fun z _ _ => mul_nonneg (by norm_num) (weight_nonneg a b z)))
  refine sum_le_sum fun z hz => ?_
  obtain ⟨_, hp1, hp2⟩ := mem_filter.mp hz
  rw [weight, vonMangoldt_apply_prime hp1, vonMangoldt_apply_prime hp2]
  have hl1 : (1 / 2 : ℝ) ≤ Real.log z.1 :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hp1.two_le))
  have hge4 : 4 ≤ normSq a b z := four_le_normSq_of_prime ha hp1
  have hl2 : (1 : ℝ) ≤ Real.log (normSq a b z) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hge4))
  nlinarith

lemma primeMass_le_two_mass {a b : ℕ} (ha : 0 < a) (y : ℝ) (q c : ℕ) :
    primeMass a b y q c ≤ 2 * mass a b y q c :=
  (primeMass_le_pairCount a b y q c).trans (pairCount_le_two_mass ha y q c)

lemma deweightedWeight_nonneg {a b : ℕ} (ha : 0 < a) (z : ℕ × ℤ) :
    0 ≤ deweightedWeight a b z := by
  unfold deweightedWeight
  split
  next hp =>
    have hge4 : 4 ≤ normSq a b z := four_le_normSq_of_prime ha hp
    have hl : 0 ≤ Real.log (normSq a b z) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    exact div_nonneg vonMangoldt_nonneg hl
  next => exact le_rfl

lemma deweightedWeight_eq_one_of_prime {a b : ℕ} (ha : 0 < a) {z : ℕ × ℤ}
    (h1 : z.1.Prime) (h2 : (normSq a b z).Prime) :
    deweightedWeight a b z = 1 := by
  rw [deweightedWeight, ite_eq_left h1, vonMangoldt_apply_prime h2]
  have hge4 : 4 ≤ normSq a b z := four_le_normSq_of_prime ha h1
  have hl : (1 : ℝ) ≤ Real.log (normSq a b z) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hge4))
  exact div_self (by linarith)

lemma deweightedWeight_le_four_weight {a b : ℕ} (ha : 0 < a) (z : ℕ × ℤ) :
    deweightedWeight a b z ≤ 4 * weight a b z := by
  unfold deweightedWeight weight
  split
  next hp =>
    rw [vonMangoldt_apply_prime hp]
    have hge4 : 4 ≤ normSq a b z := four_le_normSq_of_prime ha hp
    have hl1 : (1 / 2 : ℝ) ≤ Real.log z.1 :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hp.two_le))
    have hl2 : (1 : ℝ) ≤ Real.log (normSq a b z) :=
      one_le_log_four.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hge4))
    have hdiv : vonMangoldt (normSq a b z) / Real.log (normSq a b z) ≤ vonMangoldt (normSq a b z) :=
      div_le_self vonMangoldt_nonneg hl2
    nlinarith [vonMangoldt_nonneg (n := normSq a b z)]
  next => exact mul_nonneg (by norm_num) (weight_nonneg a b z)

theorem deweightedMass_sub_pairCount_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |deweightedMass a b X q c - pairCount a b X q c| ≤ 128 * Real.log X ^ 3 * Real.sqrt X := by
  let S := (pairs a b X q c).filter (fun z => z.1.Prime ∧ (normSq a b z).Prime)
  have hs : S ⊆ pairs a b X q c := filter_subset _ _
  have hpair : pairCount a b X q c = ∑ z ∈ S, deweightedWeight a b z := by
    rw [pairCount, show (S.card : ℝ) = ∑ _z ∈ S, (1 : ℝ) by simp]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hz
    exact (deweightedWeight_eq_one_of_prime ha h1 h2).symm
  rw [deweightedMass, hpair, ← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => deweightedWeight_nonneg ha z)]
  let R := (pairs a b X q c \ S).filter (fun z => deweightedWeight a b z ≠ 0)
  have hsupp : ∑ z ∈ pairs a b X q c \ S, deweightedWeight a b z =
      ∑ z ∈ R, deweightedWeight a b z := by
    symm
    exact sum_subset (filter_subset _ _) fun z hz hne => by simpa [R, hz] using hne
  have hm : ∀ z ∈ R, normSq a b z ∈ powers ⌊X⌋₊ := by
    intro z hz
    obtain ⟨hz, hdw⟩ := mem_filter.mp hz
    obtain ⟨hp, hnot⟩ := mem_sdiff.mp hz
    have h1 : z.1.Prime := by
      by_contra h
      exact hdw (by simp [deweightedWeight, h])
    have hv : vonMangoldt (normSq a b z) ≠ 0 := by
      intro h
      exact hdw (by simp [deweightedWeight, h1, h])
    have h2 : ¬ (normSq a b z).Prime := fun h => hnot (mem_filter.mpr ⟨hp, h1, h⟩)
    exact mem_filter.mpr ⟨normSq_mem ha hp, vonMangoldt_ne_zero_iff.mp hv, h2⟩
  rw [hsupp]
  calc
    _ ≤ ∑ z ∈ R, 4 * weight a b z := sum_le_sum fun z _ => deweightedWeight_le_four_weight ha z
    _ = 4 * ∑ z ∈ R, weight a b z := (mul_sum _ _ _).symm
    _ ≤ 4 * (((powers ⌊X⌋₊).card : ℝ) * (16 * Real.log X ^ 2)) :=
      mul_le_mul_of_nonneg_left (mass_on_norms ha hb (by linarith) (filter_subset _ _) hm)
        (by norm_num)
    _ ≤ 4 * ((Real.sqrt X * (2 * Real.log X)) * (16 * Real.log X ^ 2)) := by
      have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
        (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
      gcongr
    _ = _ := by ring

-- Moments, mesh, and weight-splitting helpers shared with Assembly.lean

lemma mainTerm_eq_mul (a b : ℕ) (y : ℝ) (q c : ℕ) :
    mainTerm a b y q c = density a b q c * (Real.pi / (2 * Real.sqrt ((a : ℝ) * b))) * y := by
  unfold mainTerm area
  ring

lemma mass_mono (a b q c : ℕ) : Monotone (fun y => mass a b y q c) := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg (pairs_mono a b hxy q c)
    (fun z _ _ => weight_nonneg a b z)

lemma mass_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (c : ℕ) :
    mass a b X q c ≤ 32 * (Real.log X) ^ 2 * X / q := by
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q
  have ht : T.card ≤ ⌊X⌋₊ / q + 1 := by
    rw [← card_range (⌊X⌋₊ / q + 1)]
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      have hr := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      change n / q = m / q at he
      have h := Nat.div_add_mod n q
      rw [he, hr, Nat.div_add_mod] at h
      exact h.symm
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht' : (T.card : ℝ) ≤ X / q + X / q := by
    refine (Nat.cast_le.mpr ht).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.floor_le (by linarith)) hq'.le)) ((one_le_div hq').mpr hqX)
  have hnorm : ∀ z ∈ pairs a b X q c, normSq a b z ∈ T :=
    fun _ hz => mem_filter.mpr ⟨normSq_mem ha hz, (mem_pairs.mp hz).2.2.2.2.2⟩
  refine (mass_on_norms ha hb hX (filter_subset _ _) hnorm).trans ?_
  refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 16 * Real.log X ^ 2)).trans_eq ?_
  ring

lemma main_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    0 ≤ mainTerm a b X q c := by
  rw [mainTerm_eq_mul]
  have := density_nonneg ha hb hab hq c
  positivity

lemma main_mono {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {q : ℕ} (hq : 1 ≤ q) (c : ℕ) : Monotone (fun y => mainTerm a b y q c) := by
  intro x y h
  simp only [mainTerm_eq_mul]
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (density_nonneg ha hb hab hq c) (by positivity))

def total (a b : ℕ) (X : ℝ) (q c : ℕ) : ℝ :=
  mass a b X q c + mainTerm a b X q c

lemma total_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) :
    0 ≤ total a b X q c := by
  exact add_nonneg (mass_nonneg _ _ _ _ _) (main_nonneg ha hb hab hX hq c)

def majorantConst (a b : ℕ) : ℝ :=
  32 + psi a b 1 * (Real.pi / (2 * Real.sqrt ((a : ℝ) * b)))

lemma majorantConst_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    0 < majorantConst a b := by
  have := (psi_one ha hb hab).1
  unfold majorantConst
  positivity

lemma total_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) {q : ℕ}
    (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (c : ℕ) :
    total a b X q c ≤ majorantConst a b * Real.log X ^ 2 * X * (tau q ^ 4 / q) := by
  have ht := one_le_tau hq
  have hψ := (psi_one ha hb hab).1
  have hx : 0 < X := by linarith
  have ht' : 0 < tau q := by linarith
  have hπ := Real.pi_pos
  have hl' : 0 < Real.log X := by linarith
  have hrad : 0 < Real.pi / (2 * Real.sqrt ((a : ℝ) * b)) := by positivity
  rw [total, mainTerm_eq_mul, majorantConst, add_mul, add_mul, add_mul]
  refine add_le_add ((mass_le ha hb hX hq hqX c).trans ?_) ?_
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
      (by positivity)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (density_le ha hb hab hq c)
      hrad.le) hx.le).trans ?_
    calc
      _ = psi a b 1 * (Real.pi / (2 * Real.sqrt ((a : ℝ) * b))) * 1 * X * (tau q ^ 4 / q) := by
        ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hL

lemma weighted_total {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ Real.log X)
    (C : ℝ) (k : ℕ) (hk : C + 4 ≤ k) (N : ℕ) (hN : 1 ≤ N) (hNX : (N : ℝ) ≤ X)
    (c : ℕ → ℕ) :
    ∑ q ∈ Icc 1 N, tau q ^ C * total a b X q (c q) ≤
      majorantConst a b * Real.log X ^ 2 * X * (1 + Real.log X) ^ (2 ^ k : ℕ) := by
  have hx : 0 < X := by linarith
  have hc := majorantConst_pos ha hb hab
  have hl : 0 < Real.log X := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ majorantConst a b * Real.log X ^ 2 * X * ∑ q ∈ Icc 1 N, tau q ^ k / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq, hqN⟩ := mem_Icc.mp hq
      have ht := one_le_tau hq
      have ht' : 0 < tau q := by linarith
      refine (mul_le_mul_of_nonneg_left
        (total_le ha hb hab hX hL hq ((Nat.cast_le.mpr hqN).trans hNX) (c q))
        (by positivity : 0 ≤ tau q ^ C)).trans ?_
      rw [mul_left_comm, ← mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_add ht', Real.rpow_natCast, Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le ht hk
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (harmonic_majorant hN k).trans (pow_le_pow_left₀
        (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
        (by linarith [Real.log_le_log hn hNX]) _)

theorem moments {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (C : ℝ) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ Icc 1 N, tau q ^ C * total a b X q (c q) ≤ X * Real.log X ^ k := by
  let d := ⌈C + 4⌉₊
  let m := 2 ^ d
  refine ⟨1 + 2 + m, ?_⟩
  filter_upwards [eventually_ge_atTop 1, log_large 1, log_large (majorantConst a b * 2 ^ m)]
    with X hx hl hlarge
  intro N hN hNX c
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hc := majorantConst_pos ha hb hab
  refine (weighted_total ha hb hab hx hl C d (Nat.le_ceil _) N hN hNX c).trans ?_
  calc
    _ ≤ majorantConst a b * Real.log X ^ 2 * X * (2 * Real.log X) ^ m := by gcongr; linarith
    _ = X * (majorantConst a b * 2 ^ m) * Real.log X ^ 2 * Real.log X ^ m := by rw [mul_pow]; ring
    _ ≤ X * Real.log X * Real.log X ^ 2 * Real.log X ^ m := by gcongr
    _ = _ := by rw [pow_add, pow_add, pow_one]; ring

theorem total_moment {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ Icc 1 N, total a b X q (c q) ≤ X * Real.log X ^ k := by
  simpa only [Real.rpow_zero, one_mul] using moments ha hb hab 0

lemma modulus_range {X θ : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    1 ≤ ⌊X ^ θ⌋₊ ∧ (⌊X ^ θ⌋₊ : ℝ) ≤ X := by
  have h := Real.one_le_rpow hX hθ
  exact ⟨Nat.le_floor (by simpa using h), (Nat.floor_le (zero_le_one.trans h)).trans
    ((Real.rpow_le_rpow_of_exponent_le hX hθ').trans_eq (Real.rpow_one X))⟩

def node (X : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * X / N

lemma node_range {X : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N)
    {i : ℕ} (hi : i ∈ range (N + 1)) :
    node X N i = 0 ∨ X / N ≤ node X N i ∧ node X N i ≤ X := by
  rcases i.eq_zero_or_pos with rfl | hi'
  · left; simp [node]
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  right
  constructor
  · exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hi')) hn'.le
  · rw [node, div_le_iff₀ hn', mul_comm X]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hx.le

lemma node_cover {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X)
    {N : ℕ} (hn : 1 ≤ N) :
    ∃ i ∈ range (N + 1), ∃ j ∈ range (N + 1),
      node X N i ≤ y ∧ y ≤ node X N j ∧ node X N j - node X N i ≤ X / N := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  let r := y * N / X
  have hr : 0 ≤ r := by unfold r; positivity
  have hrN : r ≤ N := (div_le_iff₀ hx).mpr (by rw [mul_comm (N : ℝ)]; gcongr)
  have hl := Nat.floor_le hr
  have hu := Nat.le_ceil r
  refine ⟨⌊r⌋₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hl.trans hrN))),
    ⌈r⌉₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr hrN)), ?_, ?_, ?_⟩
  · rw [node, div_le_iff₀ hn']
    exact (le_div_iff₀ hx).mp hl
  · rw [node, le_div_iff₀ hn']
    exact (div_le_iff₀ hx).mp hu
  · rw [node, node, ← sub_div, ← sub_mul]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_of_le_one_left hx.le
    have hh : ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := Nat.ceil_le.mpr (by
      push_cast; exact (Nat.lt_floor_add_one r).le)
    have hr' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at hr'
    linarith

lemma mesh_algebra {X L N : ℝ} (hx : 0 < X) (hl : 7 ≤ L) (k j m : ℕ)
    (hm : m = k + j + 1) (hn : L ^ m ≤ N) (hn' : N + 1 ≤ 3 * L ^ m) :
    2 * ((N + 1) * (X / L ^ (m + j + 1))) + X * L ^ k / N ≤ X / L ^ j := by
  have hl' : 0 < L := by linarith
  calc
    _ ≤ 2 * ((3 * L ^ m) * (X / L ^ (m + j + 1))) + X * L ^ k / L ^ m := by gcongr
    _ = 7 * X / L ^ (j + 1) := by
      rw [Nat.add_assoc m, pow_add L m, hm, Nat.add_assoc k, pow_add L k]
      field_simp
      ring
    _ ≤ _ := by rw [pow_succ]; field_simp; linarith

lemma split_weight {w e b T : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) (hb : e ≤ b) (ht : 0 < T) :
    w * e ≤ T * e + w ^ 2 * b / T := by
  have hb' := he.trans hb
  rcases le_total w T with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h he) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ht).mpr ?_)
    rw [mul_right_comm, sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h hw) hb he (by positivity)

end
end Conjectures.Goldbach.Ogp12DiagonalPrimes_aux
